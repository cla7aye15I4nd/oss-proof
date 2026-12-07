# curl CLI 全路径内存安全审计笔记

- **审计对象**：`curl` 命令行工具源码（`build/upstream/curl/src/` 及 `src/toolx/`，共 **43 个 `.c` 文件**、20,674 LOC，及对应头文件与 `lib/` 契约实现）
- **基线版本**：git commit `a5b460f3b7256f208ecdaa696fe5376b6e1f3de6`（`LIBCURL_VERSION "8.23.1-DEV"`，与 `lakefile.toml` 中 `[upstream.curl]` 一致）
- **审计方法**：按执行路径分 7 组逐行阅读全部 43 个模块源码，对全部可疑点回溯调用链与 libcurl 契约排除误报；对每个模块明确记录**路径、信任边界、内存生命周期、“为何不会有内存 Bug”的不变量依据**以及**已确认问题的根因与防御性修复方案**。
- **范围说明**：本文档仅包含静态源码路径分析、具体数据流追踪、不变量证明与防御性补丁建议，不包含崩溃 PoC 输入或利用脚本。

---

## 0. 具体数据流与源码调用链追踪（重点 CLI 可达发现）

> 下述每一条数据流均按 `入口参数/输入源 -> 精确文件:行号 -> 关键变量状态迁移 -> 违规/失效点` 逐跳展开，便于人工或独立审计器逐行核真。

### F-01：跨分配器域非法 `free`（`tool_findfile.c` → `config2setopts.c`）
```text
[源] 环境/家目录 ~/.ssh/known_hosts 存在，SSH 已编译，未设 --insecure / --knownhosts
  -> src/tool_main.c:197       operate(argc, argv)
  -> src/tool_operate.c:2591   run_all_transfers() -> serial_transfers()/parallel_transfers()
  -> src/tool_operate.c:1538   create_single() -> config2setopts(config, per, curl, share)
  -> src/config2setopts.c:1244 protocol_setopts() -> ssh_setopts()
  -> src/config2setopts.c:231  found = findfile(".ssh/known_hosts", FALSE)
  -> src/tool_findfile.c:70-79 checkhome():
       c = curl_maprintf(...)           // [libcurl 堆分配]
       path = curlx_strdup(c)           // [tool 堆分配，返回 path]
       curl_free(c)                     // 释放 libcurl 堆临时串
       return path                      // 返回 tool 堆指针
  -> src/config2setopts.c:233  known = curlx_strdup(found)
  -> src/config2setopts.c:234  curl_free(found)   // [违规点] 将 tool 堆指针交给 libcurl 释放器
       (在 CURL_DEBUG_GLOBAL_MEM: tool_cfgable.c:298 回退 offsetof(struct extramem, mem) 后 free)
```

### F-02 / F-03：`tool_mime` 释放、构树及 `--libcurl` 代码生成无界递归栈溢出
```text
[源] CLI 参数 -F / --form-string 或 -K 配置文件（单行上限 10 MiB，行数无上限）
  -> src/tool_getparam.c:2858  opt_string() -> formparse(nextarg, &config->mimeroot, &config->mimecurrent, ...)
  -> src/tool_formparse.c:852-864  嵌套 "-F =(" 每次调用 tool_mime_new_parts(*mimecurrent) 挂入 subparts（无深度上限）
  -> src/tool_formparse.c:873-977  单条逗号分隔 @file 或重复 -F 每次 tool_mime_new() 头插 prev（无兄弟数上限）
  [路径 A — 构树期互递归]
    -> src/config2setopts.c:920   setopt_post() -> tool2curlmime(curl, config->mimeroot, &config->mimepost)
    -> src/tool_formparse.c:359   tool2curlmime() -> tool2curlparts(curl, m->subparts, *mime)
    -> src/tool_formparse.c:296   case TOOLMIME_PARTS: tool2curlmime(curl, node, &submime)  // [违规点] 无深度上限互递归
  [路径 B — --libcurl 线性递归]
    -> src/config2setopts.c:922   my_setopt_mimepost() -> tool_setopt.c:tool_setopt_mimepost()
    -> src/tool_setopt.c:415-416  libcurl_generate_mime_part(): if(part->prev) libcurl_generate_mime_part(..., part->prev, ...)
                                  // [违规点] 兄弟链表线性递归（深度可达 MAX_FORMPARTS = 100000）
  [路径 C — 退出释放双重非尾递归]
    -> src/tool_main.c:200        globalconf_free() -> config_free() -> free_config_fields()
    -> src/tool_cfgable.c:173     tool_mime_free(config->mimeroot)
    -> src/tool_formparse.c:179-190:
         if(mime->subparts) tool_mime_free(mime->subparts);   // [违规点] 非尾递归
         if(mime->prev)     tool_mime_free(mime->prev);       // [违规点] 非尾递归（后续还有 curlx_safefree/free）
```

### F-04：OpenVMS `vms_cond[]` 全局数组越界读（T1 远端错误码可达）
```text
[源] OpenVMS DCL 环境，远端服务器导致 libcurl 返回任意 CURLcode ∈ [85, 101]（如 CURLE_HTTP2_STREAM=92, CURLE_HTTP3=95, CURLE_PROXY=97, CURLE_TOO_LARGE=100）
  -> src/tool_main.c:197       result = operate(argc, argv)          // result ∈ [85, 101]
  -> src/tool_main.c:209       vms_special_exit(result, vms_show)
  -> src/tool_vms.c:94         is_vms_shell() == 1 (DCL) -> 不走 decc$__posix_exit
  -> src/tool_vms.c:99         if(code > CURL_LAST)                  // include/curl/curl.h:649 CURL_LAST == 102 -> FALSE
  -> src/tool_vms.c:103        vms_code = vms_cond[code] | vms_show  // [违规点] projects/vms/curlmsg_vms.h:40-127 仅 85 项 (0..84)
```

### F-05：Windows `-T .` 后台读线程数据竞争与句柄并发关闭
```text
[源] Windows CLI 上传 -T .
  -> src/tool_operate.c:1253   check_stdin_upload() -> win32_stdin_read_thread()
  -> src/tool_doswin.c:922-945 DuplicateHandle -> tdata.stdin_handle; accept -> tdata.socket_w; CreateThread(win_stdin_thread_func)
  -> src/tool_doswin.c:977     atexit(&cleanup_tdata_sync)
  [并发执行]
    - 工作线程 tool_doswin.c:721,725,738,741 未持 tdata.crit_sect 直接读 tdata.stdin_handle 与 tdata.socket_w
    - 主线程退出 tool_doswin.c:691-704 cleanup_tdata_sync() 持锁 CloseHandle(tdata.stdin_handle)=NULL; sclose(tdata.socket_w)=BAD
    // [违规点] 无锁并发读写 + 另一线程活动期间关闭 OS 句柄/socket
```

### F-06：并行进度条整数除零（`SIGFPE`）与浮点转有符号整数溢出 UB
```text
[源] -Z 并行模式，远端响应字节与 Content-Length 经 xferinfo_cb() 汇总至 per->dlnow / per->dltotal / all_dlalready
  -> src/tool_operate.c:2125   parallel_transfers() -> progress_meter()
  -> src/tool_progress.c:202-216 累加 all_dlnow（含已完成无 Content-Length 传输的 all_dlalready）与 all_dltotal（仅活跃传输）
  -> src/tool_progress.c:217-221:
       条件: dlknown == TRUE && 0 < all_dltotal < 100 && all_dlnow >= CURL_OFF_T_MAX / 100
       表达式: all_dlnow / (all_dltotal / 100)  // [违规点 A] all_dltotal / 100 == 0 -> 整数除零 SIGFPE（ulpercen 对称）
  -> src/tool_progress.c:258-261:
       deltams = 1 (或 0 自增为 1), dl > CURL_OFF_T_MAX / 1000（或 64 位 dl == CURL_OFF_T_MAX 舍入为 2^63）
       dls = (curl_off_t)((double)dl / ((double)deltams / 1000.0))  // [违规点 B] 浮点转有符号整数溢出 UB
```

### F-07：`file2memory_range()` 有符号整数溢出 UB 与范围读取终止失效
```text
[源] CLI/配置 --variable name[start-end]@file，start ∈ [CURL_OFF_T_MAX - 4095, CURL_OFF_T_MAX]，file 可 fseek 且可读出数据
  -> src/tool_getparam.c:2728  setvariable(nextarg)
  -> src/var.c:425-437         curlx_str_number 解析 startoffset, endoffset (上限 CURL_OFF_T_MAX, 验 startoffset <= endoffset)
  -> src/var.c:459             file2memory_range(&content, &clen, file, startoffset, endoffset)
  -> src/tool_paramhlp.c:130-132 curlx_fseek(file, starto, SEEK_SET) 成功 -> offset = starto
  -> src/tool_paramhlp.c:145   nread = fread(buffer, 1, 4096, file) -> n_add = nread
  -> src/tool_paramhlp.c:170   if((curl_off_t)(n_add + offset) > endo)
                               // [违规点 A] 64 位回绕为负跳过截断；32 位有符号加法直接 UB
  -> src/tool_paramhlp.c:176   offset += n_add
                               // [违规点 B] 有符号整数溢出 UB（即便 endo == CURL_OFF_T_MAX 截断仍溢出）
  -> src/tool_paramhlp.c:177   if(offset > endo) break; // 回绕为负条件为 FALSE，绕过范围上限继续读至 MAX_FILE2MEMORY
```

### F-08：`outtime()` 未校验 `-w '%time{...}'` 格式串直传 `strftime()`
```text
[源] CLI 参数 -w '%time{...}' 含非标准 %X 或末尾孤立 '%'
  -> src/tool_operate.c:836    post_per_transfer() -> ourWriteOut(config, per, result)
  -> src/tool_writeout.c:760   outtime(ptr, stream)
  -> src/tool_writeout.c:590-597 default: / else 将未知 '%X' 或末尾 '%' 原样追加至 format dynbuf
  -> src/tool_writeout.c:607   strftime(output, sizeof(output), curlx_dyn_ptr(&format), &utc)
                               // [违规点] ISO C99 §7.27.3.5p6 UB；Windows MSVC UCRT 触发 _invalid_parameter 中止进程
```

### F-09：`-Z` 并行模式提前销毁共享 `config->mimepost`
```text
[源] CLI 参数 -Z -F ... URL1 URL2（同一 OperationConfig 下多个 URL）
  -> src/tool_operate.c:1640-1685 add_parallel_transfers():
       传输 1 入队: curl_multi_add_handle(multi, per1->curl)  // per1->curl 持有 config->mimepost
       前瞻创建传输 2: create_transfer() -> create_single() -> config2setopts(config, per2, curl2, share)
  -> src/config2setopts.c:914-924 setopt_post() case TOOL_HTTPREQ_MIMEPOST:
       curl_mime_free(config->mimepost);   // [违规点] 释放传输 1 正在使用的 curl_mime（lib/mime.c:1107 unbind 避免裸 UAF 但破坏传输 1 载荷）
       tool2curlmime(curl2, config->mimeroot, &config->mimepost);
```

### F-10：`-Z` 并行模式非致命失败后执行半初始化 `per_transfer` 与 `all_added` 失步
```text
[源] -Z 并行（无 --fail-early），3+ URL，后续传输在 create_single() 后半段返回非致命错误（如 CURLE_READ_ERROR/WRITE_ERROR/TOO_LARGE/URL_MALFORMAT）
  -> src/tool_operate.c:1954   check_finished() -> add_parallel_transfers() (:2007)
  -> src/tool_operate.c:1672   curl_multi_add_handle(multi, perA->curl)   // perA 已加入 multi，但 all_added 尚未 ++
  -> src/tool_operate.c:1682   前瞻 create_transfer() -> create_single():
       :1457 add_per_transfer(&perB)       // perB 链入全局 transfers (added=FALSE, skip=FALSE)
       :1538 config2setopts() 中途报错早返 // [违规点 A] 未从 transfers 摘除 perB，perB 缺失后续 TLS/CA/proto setopt
  -> src/tool_operate.c:1688   add_parallel_transfers() 早返 result       // [违规点 B] 跳过 :1692 all_added++
  -> src/tool_operate.c:2016   非致命且 !fail_early -> s->wrapitup 保持 FALSE
  -> 下次 perA 完成时:
       :1977 all_added--                   // [违规点 C] all_added 下溢/失步
       :2007 add_parallel_transfers() 扫描 transfers 找到未标记的半初始化 perB 并调用 curl_multi_add_handle(multi, perB->curl) 执行
```

### F-11 / F-12 / F-13 / F-14 / F-15：悬垂栈指针、Win32 双关 socket 与确定性泄漏数据流
- **F-11（悬垂栈指针）**：`tool_operate.c:1421` 栈分配 `etag_first` → `:1466` 拷贝至 `per->etag_save` → `:1536` `setup_header_cb(..., &etag_first)` → `:1287` `hdrcbdata->etag_save = &etag_first` → `create_single()` 返回后悬垂。
- **F-12（Win32 双关 socket）**：`tool_operate.c:1253` `-T .` 存 socket 至 `per->infd` → 重试前 `post_per_transfer()` `:798` `sclose(per->infd)` 未重置 → `:819` 返回重试 → `pre_transfer()` `:253` 跳过重开 → `tool_cb_rea.c:109` 读已关句柄 → 下次 `post_per_transfer()` 二次 `sclose()`。
- **F-13（`--skip-existing` + `-C` 泄漏）**：`tool_operate.c:1173` 置 `per->skip = TRUE` → 落入 `:1199` `curlx_fopen(per->outfile, "ab")` 置 `outs->stream = file; outs->fopened = TRUE;` → `post_per_transfer()` `:806` `if(!per->skip)` 跳过 `:829` `post_close_output()` → 泄漏 `FILE *`。
- **F-14（早返 `etag_save` 泄漏）**：`tool_operate.c:1451` 打开 `etag_first.stream` → `:1466` 拷贝进 `per->etag_save` → `:1470` `SetHTTPrequest(PUT)` 冲突返回 `CURLE_FAILED_INIT`（早于 `:1476-1477` 赋值 `per->config`/`per->curl`）→ `run_all_transfers()` `:2435` 调 `post_per_transfer()` → `:792` `if(!per->curl || !config) return result;` 跳过 `:846` `curlx_fclose(per->etag_save.stream)`。
- **F-15（`parse_ech` 泄漏）**：`tool_getparam.c:1255` 或首次 `:1285` 设置 `config->ech_config` → 再次 `--ech ecl:@file` 进入 `:1285` 直接 `config->ech_config = curlx_strdup(tmp)` 覆盖旧堆指针未 `curlx_free()`。

---

## 1. 全局执行路径与信任边界总图

```mermaid
flowchart TD
    Main["tool_main.c: main() / wmain()"] --> Init["tool_stderr.c / tool_doswin.c: win32_init() / tool_cfgable.c: globalconf_init()"]
    Init --> LibInfo["tool_libinfo.c: get_libcurl_info()"]
    LibInfo --> Op["tool_operate.c: operate()"]

    Op --> Cfg["tool_parsecfg.c: parseconfig() + tool_findfile.c: findfile()"]
    Op --> Args["tool_getparam.c: parse_args() -> getparameter()"]
    Cfg --> Args
    Args --> ParamHlp["tool_paramhlp.c: file2string / file2memory_range / proto2num / str2*"]
    Args --> Var["var.c: setvariable() / varexpand()"]
    Args --> Form["tool_formparse.c: formparse()"]
    Args --> Help["tool_help.c / tool_listhelp.c"]

    Op --> SSLSLoad["tool_ssls.c: tool_ssls_load()"]
    Op --> GetArgs["tool_paramhlp.c: get_args() -> tool_getpass.c: getpass_r()"]
    Op --> RunAll["tool_operate.c: run_all_transfers()"]

    RunAll --> Create["create_transfer() -> transfer_per_config() -> single_transfer() -> create_single()"]
    Create --> Glob["tool_urlglob.c: glob_url / glob_next_url / glob_match_url"]
    Create --> OperHlp["tool_operhlp.c: add_file_name_to_url / get_url_file_name"]
    Create --> DirHie["tool_dirhie.c: create_dir_hierarchy()"]
    Create --> Setopts["config2setopts.c: config2setopts()"]
    Setopts --> IPFS["tool_ipfs.c: ipfs_url_rewrite()"]
    Setopts --> MimeConv["tool_formparse.c: tool2curlmime()"]
    Setopts --> ToolSetopt["tool_setopt.c -> tool_easysrc.c (--libcurl)"]

    RunAll --> Serial["serial_transfers()"]
    RunAll --> Parallel["parallel_transfers() + tool_progress.c: progress_meter()"]

    Serial --> Callbacks["libcurl 执行期回调 (T1 远端不可信输入)"]
    Parallel --> Callbacks
    Callbacks --> CbHdr["tool_cb_hdr.c: tool_header_cb()"]
    Callbacks --> CbWrt["tool_cb_wrt.c: tool_write_cb()"]
    Callbacks --> CbDbg["tool_cb_dbg.c: tool_debug_cb()"]
    Callbacks --> CbPrg["tool_cb_prg.c: tool_progress_cb()"]
    Callbacks --> CbRea["tool_cb_rea.c: tool_read_cb()"]
    Callbacks --> CbSee["tool_cb_see.c: tool_seek_cb()"]
    Callbacks --> CbSoc["tool_cb_soc.c: tool_socket_open_mptcp_cb()"]
    CbHdr --> Sanitize["tool_doswin.c: sanitize_file_name() [Win32/MSDOS]"]

    Callbacks --> Post["tool_operate.c: post_per_transfer()"]
    Post --> Xattr["tool_xattr.c: fwrite_xattr()"]
    Post --> Filetime["tool_filetime.c: setfiletime()"]
    Post --> WriteOut["tool_writeout.c / tool_writeout_json.c: ourWriteOut()"]
    Post --> Retry["retrycheck() / retry_sleep()"]
    Post --> Del["del_per_transfer()"]

    RunAll --> SSLSSave["tool_ssls.c: tool_ssls_save()"]
    SSLSSave --> EasyDump["tool_easysrc.c: dumpeasysrc()"]
    EasyDump --> Cleanup["varcleanup() -> globalconf_free() -> tool_vms.c: vms_special_exit()"]
```

### 信任边界分类

| 边界代号 | 输入来源 | 主要入口模块 |
| --- | --- | --- |
| **T1（远端网络/对端）** | HTTP 响应头/体、`Content-Disposition`/`Location`/`ETag`/`Content-Length`/`Last-Modified`/`Retry-After`、TLS 证书链、libcurl 返回的 `CURLcode` | `tool_cb_hdr.c`, `tool_cb_wrt.c`, `tool_cb_dbg.c`, `tool_cb_prg.c`, `tool_progress.c`, `tool_writeout.c`, `tool_writeout_json.c`, `tool_filetime.c`, `tool_xattr.c`, `tool_operate.c`, `tool_doswin.c`, `tool_vms.c` |
| **T2（外部文件/环境变量）** | `.curlrc` / `-K` 配置文件、`--ssl-sessions` 文件、`-H @file` / `-d @file` / `--variable @file` / `--ech ecl:@file`、`HOME`/`CURL_HOME`/`IPFS_GATEWAY`/`COLUMNS`/`VTE_VERSION` | `tool_parsecfg.c`, `tool_findfile.c`, `tool_paramhlp.c`, `var.c`, `tool_ssls.c`, `tool_ipfs.c`, `terminal.c`, `tool_formparse.c` |
| **T3（CLI 参数与模板）** | `argv[]`、URL glob 表达式、`-F` 表单定义、`-w` 格式串、`--expand-*` 变量模板 | `tool_getparam.c`, `tool_urlglob.c`, `tool_formparse.c`, `var.c`, `tool_writeout.c`, `tool_help.c` |
| **T4（内部状态与跨堆边界）** | tool 堆 (`curlx_*`) vs libcurl 堆 (`curl_*`)、`OperationConfig` 与 `per_transfer` 生命周期、`dynbuf` 容量/错误处理约定 | `tool_cfgable.c`, `tool_operate.c`, `config2setopts.c`, `tool_setopt.c`, `tool_operhlp.c`, `slist_wc.c` |

---

## 2. 全部模块审计状态索引（43 / 43）

> 后续跟踪上游更新或克隆新仓库时，可按此表逐行核对已变更文件。

| 组 | 文件 | LOC | 信任边界 | 结论 | 关联发现 |
| --- | --- | ---: | --- | --- | --- |
| G1 | `src/tool_main.c` | 221 | T2/T3 | 安全（仅 `CURL_MEMDEBUG` Debug 断言边界） | — |
| G1 | `src/tool_cfgable.c` | 389 | T4 | 安全（错误路径可补清理） | — |
| G1 | `src/tool_util.c` | 157 | T2/T4 | 安全 | — |
| G1 | `src/toolx/tool_time.c` | 61 | T4 | 安全 | — |
| G1 | `src/slist_wc.c` | 65 | T4 | 安全（需调用方在 `NULL` 时释放旧链表） | — |
| G1 | `src/terminal.c` | 90 | T2 | 安全 | — |
| G1 | `src/tool_stderr.c` | 69 | T3 | 安全（`freopen` 失败属标准 C 边界） | — |
| G1 | `src/tool_msgs.c` | 137 | T1/T2/T3 | 安全（`curl_mvsnprintf` 返回实际写入长度） | — |
| G1 | `src/tool_helpers.c` | 123 | T3/T4 | 安全 | — |
| G1 | `src/tool_libinfo.c` | 205 | T4 | 安全 | — |
| G2 | `src/tool_getparam.c` | 3,219 | T2/T3 | 发现内存泄漏 | **F-15** |
| G2 | `src/tool_paramhlp.c` | 739 | T2/T3 | 发现有符号溢出 UB 与范围绕过 | **F-07** |
| G2 | `src/tool_parsecfg.c` | 410 | T2 | 发现 `lineno` 有符号 `int` 溢出 UB | **F-22** |
| G2 | `src/var.c` | 496 | T2/T3 | Debug `DEBUGASSERT` 中止 + 清理/C99 加固项 | **F-22, H-05** |
| G2 | `src/tool_findfile.c` | 150 | T2/T4 | 发现跨堆分配器不匹配（与 `config2setopts.c` 联合触发） | **F-01** |
| G2 | `src/tool_getpass.c` | 197 | T2 | 当前调用方安全，API 层缺 `buflen==0` 防护 | **H-06** |
| G3 | `src/tool_urlglob.c` | 819 | T2/T3 | 非 GCC/Clang 回退分支有符号乘法溢出 UB | **F-18** |
| G3 | `src/tool_formparse.c` | 991 | T2/T3 | 发现两处无界递归栈溢出 | **F-02, F-03** |
| G3 | `src/tool_ipfs.c` | 250 | T2/T3 | 安全（错误路径与 `ferror` 可加固） | **H-08** |
| G4 | `src/tool_operate.c` | 2,619 | T1/T3/T4 | 发现并行状态机失步、悬垂栈指针、多处 FD 泄漏、Win32 双关 socket、libuv 缺陷 | **F-10, F-11, F-12, F-13, F-14, F-21, H-02** |
| G4 | `src/config2setopts.c` | 1,258 | T2/T3/T4 | 发现跨堆 `curl_free` 堆损坏、`-Z` 下提前销毁 `mimepost` | **F-01, F-09** |
| G4 | `src/tool_setopt.c` | 724 | T3/T4 | 发现线性递归栈溢出、`c_escape` 容量差 1、函数指针 `va_arg` UB | **F-03, F-17, F-20** |
| G4 | `src/tool_operhlp.c` | 245 | T3/T4 | 安全（游标悬垂与早返出参可加固） | **H-02** |
| G5 | `src/tool_cb_hdr.c` | 536 | **T1** | 安全（依赖 libcurl 响应头 NUL 终止与 `cb >= 1` 契约） | — |
| G5 | `src/tool_cb_wrt.c` | 405 | **T1** | 安全 | — |
| G5 | `src/tool_cb_dbg.c` | 280 | **T1** | 安全 | — |
| G5 | `src/tool_cb_prg.c` | 245 | **T1** | 安全（`fly()` 索引严格数学证明不越界） | — |
| G5 | `src/tool_cb_rea.c` | 186 | T2/T4 | 内存安全（存在 `uploadedsofar` 未递增逻辑缺口） | **H-08** |
| G5 | `src/tool_cb_see.c` | 85 | T4 | 安全 | — |
| G5 | `src/tool_cb_soc.c` | 57 | T4 | 安全 | — |
| G6 | `src/tool_writeout.c` | 886 | **T1**/T3 | 发现未校验 `strftime()` 格式串 UB（Win32 中止）+ 潜在 `separator` 边界 | **F-08, H-03** |
| G6 | `src/tool_writeout_json.c` | 238 | **T1**/T3 | 安全（依赖 libcurl `headerout[1]` 别名） | **H-04** |
| G6 | `src/tool_progress.c` | 328 | **T1** | 发现除零 `SIGFPE` 与浮点转整数溢出 UB | **F-06** |
| G6 | `src/tool_ssls.c` | 213 | T2/T4 | 内存安全（存在 `ISBLANK(*line)` 笔误与 `NULL` `%s`  hygiene） | **H-07** |
| G6 | `src/tool_dirhie.c` | 147 | T2/T3 | 安全（Win32 驱动器盘符逻辑小边界） | — |
| G6 | `src/tool_filetime.c` | 151 | **T1**/T2 | Windows `getfiletime` 有符号左移入符号位 UB | **F-19** |
| G6 | `src/tool_xattr.c` | 189 | **T1**/T3 | 安全 | — |
| G7 | `src/tool_doswin.c` | 999 | **T1**/T2 | Windows 线程数据竞争与句柄并发关闭 UB；MSDOS `HAVE_BASENAME` 隐患 | **F-05, F-16** |
| G7 | `src/tool_easysrc.c` | 268 | T3/T4 | 安全 | — |
| G7 | `src/tool_help.c` | 413 | T2/T3 | 当前不可触发，但 `rbuf[40]` 仅余 3–4 字节且无运行期边界保护 | **H-01** |
| G7 | `src/tool_listhelp.c` | 895 | 静态常量 | 安全 | — |
| G7 | `src/curlinfo.c` | 305 | 无外部输入 | 安全 | — |
| G7 | `src/tool_vms.c` | 214 | **T1**/T2 | 发现 OpenVMS 全局数组 `vms_cond[]` 越界读 | **F-04** |

---

## 3. 已确认发现与防御加固清单

### A 类：高/中危内存安全缺陷、堆损坏、栈溢出、越界读、数据竞争与明确崩溃

#### F-01：跨分配器域非法 `free` / 堆损坏（High）
- **位置**：`src/tool_findfile.c:76-89` + `src/config2setopts.c:231-236`
- **执行路径**：`operate()` → `run_all_transfers()` → `create_single()` → `config2setopts()` → `protocol_setopts()` → `ssh_setopts()` → `findfile(".ssh/known_hosts", FALSE)` → `checkhome()`
- **根因**：`checkhome()` 使用 tool 侧分配器 `curlx_strdup(c)` 拷贝路径并释放临时 `curl_maprintf` 缓冲区 `c`；但 `findfile()` 注释错误声称 `"It must be freed with curl_free()"`。`tool_parsecfg.c:99,336` 正确使用 `curlx_free()`，而 `config2setopts.c:233-234` 却对 `found` 调用了 `curl_free(found)`（libcurl 分配器）。
- **前置条件**：编译启用 SSH、未传 `--insecure` 且未指定 `--knownhosts`、搜索路径下存在 `.ssh/known_hosts`，且 libcurl 与 curl 工具使用不同分配器（例如 `CURL_DEBUG_GLOBAL_MEM` 测试构建、`curl_global_init_mem` 自定义分配器，或 Windows 下不同 CRT 堆）。
- **影响**：在 `CURL_DEBUG_GLOBAL_MEM` 下，`custom_free()`（`tool_cfgable.c:298`）将指针向前偏移 `offsetof(struct extramem, mem)` 后调用 `free()`，直接触发非法释放与堆损坏；在分离 CRT 堆下造成堆损坏。
- **修复建议**：将 `config2setopts.c:231-237` 简化为直接接管 `known = findfile(".ssh/known_hosts", FALSE);`（去掉多余 `curlx_strdup` 与错误的 `curl_free`），并修正 `tool_findfile.c:88-89` 注释为 `curlx_free()`。

#### F-02：`tool_mime_free()` 双重无界非尾递归栈溢出（High）
- **位置**：`src/tool_formparse.c:176-191`、`src/tool_formparse.c:812-991`
- **执行路径**：`getparameter()` → `formparse()`（构建 `struct tool_mime` 树）→ 退出时 `globalconf_free()` → `config_free()` → `free_config_fields()` → `tool_mime_free(config->mimeroot)`
- **根因**：`tool_mime_free()` 同时递归 `mime->subparts` 和 `mime->prev`，且在递归返回后还要执行多次 `curlx_safefree` / `curl_slist_free_all` / `curlx_free`，两者均为**非尾递归**。同时 `formparse()` 对兄弟节点数（单条 `-F name=@a,b,c,...` 逗号列表或配置文件多行）和嵌套深度（重复 `-F "=("`）均不做上限控制。`lib/mime.c:1099-1130` 的 `curl_mime_free()` 已改为迭代，而 tool 侧未改。
- **影响**：即便兄弟数低于 `MAX_FORMPARTS`（100,000），在 Windows（1 MiB 栈）或 musl（128 KiB 栈）上已足以栈溢出；在 8 MiB Linux 栈上几十万兄弟节点或深嵌套同样确定性触发 `SIGSEGV`（且在退出清理必经路径上，即使传输早早失败也会触发）。
- **修复建议**：将 `tool_mime_free()` 改为 O(1) 栈空间的迭代释放循环（将 `subparts` 链拼接到 `prev` 工作链表头，与 `lib/mime.c:1100-1130` 思路一致）。

#### F-03：`tool2curlmime()` / `tool2curlparts()` 与 `libcurl_generate_mime_part()` 无界递归栈溢出（High / Medium-High）
- **位置**：`src/tool_formparse.c:253-365`、`src/tool_setopt.c:403-416`
- **执行路径**：
  1. `config2setopts()` → `setopt_post()` → `tool2curlmime()` ↔ `tool2curlparts()`（每个 `TOOLMIME_PARTS` 嵌套层互递归 2 帧）
  2. 启用 `--libcurl` 时：`tool_setopt_mimepost()` → `libcurl_generate_mime()` → `libcurl_generate_mime_part()`（按 `part->prev` 线性递归）
- **根因**：`formparse()` 未限制 `-F "=("` 嵌套深度，libcurl 的 `MAX_MIME_LEVELS = 40` 在 `curl_mime_init`/`curl_mime_subparts` 阶段未校验；同时 `libcurl_generate_mime_part()` 遗留了对 `part->prev` 的线性递归（而 `tool2curlparts()` 已改为数组迭代以支持 `MAX_FORMPARTS = 100000`）。
- **影响**：深度嵌套的 `-F "=("` 导致构树期栈溢出；启用 `--libcurl` 时大量 `-F` 项直接导致代码生成期栈溢出。
- **修复建议**：在 `formparse()` 与 `tool2curlmime()`/`tool2curlparts()` 中统一强制最大嵌套深度（如 `MAX_MIME_LEVELS = 40`）；将 `libcurl_generate_mime_part()` 改为数组迭代遍历 `prev` 链表。

#### F-04：OpenVMS `vms_cond[]` 全局数组越界读（High — OpenVMS，远端 T1 可触发）
- **位置**：`src/tool_vms.c:99-104` + `projects/vms/curlmsg_vms.h:40-127` + `include/curl/curl.h:649`
- **执行路径**：`main()` → `operate()`（返回远端触发的 `CURLcode`）→ `vms_special_exit(result, vms_show)`
- **根因**：`vms_cond[]` 仅定义 **85 个元素**（下标 `0..84`），但 `tool_vms.c:99` 用 `if(code > CURL_LAST)` 检查边界（`CURL_LAST == 102`），且未检查 `code < 0`。
- **前置条件**：OpenVMS 构建、默认 DCL shell（或 `__CRTL_VER < 70000000`），且传输返回 `85..101` 范围内的任意 17 个合法 `CURLcode`（如 `CURLE_HTTP2_STREAM` (92)、`CURLE_HTTP3` (95)、`CURLE_PROXY` (97)、`CURLE_TOO_LARGE` (100)、`CURLE_CHUNK_FAILED` (88)、`CURLE_SSL_PINNEDPUBKEYNOTMATCH` (90) 等）。
- **影响**：越界读取 `vms_cond[]` 之后最多 17 个 `long`（68 字节，若 `code == 102` 则 18 个），将只读段邻接数据泄露为进程退出码或触发段错误。此外 `tool_vms.h:46` 的 `VMS_STS` 宏存在 `< 3`（应为 `<< 3`）笔误。
- **修复建议**：改用 `if((code < 0) || ((size_t)code >= CURL_ARRAYSIZE(vms_cond))) vms_code = CURL_CURL_LAST | vms_show;`，并补齐 `projects/vms/curlmsg_vms.h` 至 `CURL_LAST`（同时修复第 124–125 行混用 `CURLE_*` 常量的问题及 `VMS_STS` 的 `<< 3`）。

#### F-05：Windows `win_stdin_thread_func` 数据竞争与句柄并发关闭 UB（High — Windows）
- **位置**：`src/tool_doswin.c:691-748, 939-977`
- **执行路径**：`setup_transfer_upload()` → `check_stdin_upload()` → `win32_stdin_read_thread()`（创建分离线程 `win_stdin_thread_func` 并注册 `atexit(&cleanup_tdata_sync)`）
- **根因**：后台线程在 `ReadFile(tdata.stdin_handle, ...)`、`swrite(tdata.socket_w, ...)`、`shutdown(tdata.socket_w, ...)`、`sread(tdata.socket_w, ...)` 期间完全不持有 `tdata.crit_sect`，而主线程退出时 `atexit` 回调 `cleanup_tdata_sync()` 在持锁后直接关闭并清零 `tdata.stdin_handle` 和 `tdata.socket_w`。
- **影响**：C 内存模型数据竞争 UB，以及 Windows 下在另一线程正在使用句柄/socket 时并发关闭句柄的未定义行为（可能误关已被 OS 复用的句柄）。
- **修复建议**：保留 `stdin_thread` 句柄，在退出清理阶段先通知关闭（如 `shutdown(socket_r, SD_BOTH)` / `CancelSynchronousIo`）并 `WaitForSingleObject` 等待线程退出后再关闭句柄，或由工作线程独占本地句柄副本并在自身退出时清理。

#### F-06：并行进度条整数除零（`SIGFPE`）与浮点转有符号整数溢出 UB（High / Medium）
- **位置**：`src/tool_progress.c:217-227, 260-261`
- **执行路径**：`parallel_transfers()` → `progress_meter()`
- **根因**：
  1. **除零**：`all_dlnow < (CURL_OFF_T_MAX / 100) ? (all_dlnow * 100 / all_dltotal) : (all_dlnow / (all_dltotal / 100))`（以及对称的 `all_ulnow`/`all_ultotal`）。当 `dlknown == TRUE`、`0 < all_dltotal < 100` 且 `all_dlnow >= CURL_OFF_T_MAX / 100`（例如先前无 `Content-Length` 的传输已累计大量字节到 `all_dlalready`，当前活跃传输服务器返回 `Content-Length: 50`）时，`all_dltotal / 100 == 0` 触发整数除零（32 位 `curl_off_t` 构建仅需 ~21.5 MB）。
  2. **浮点转有符号整数溢出 UB**：第 260–261 行 `dls = (curl_off_t)((double)dl / ((double)deltams / 1000.0))` 未做上限钳制；当 `deltams == 1` 且 `dl > CURL_OFF_T_MAX / 1000`（32 位约 2.14 MB），或 64 位下 `dl == CURL_OFF_T_MAX`（`(double)INT64_MAX` 舍入为 `2^63`）且 `deltams <= 1000` 时，转换为 `curl_off_t` 触发 C99 §6.3.1.4p1 UB。
  3. **负 `deltams`**：第 258 行 `if(!deltams) deltams++;` 未拦截非单调时钟回拨导致的 `deltams < 0`。
- **修复建议**：百分比计算参照 `lib/progress.c:547-554`（`pgrs_est_percent`）按 `all_dltotal` 大小分支并在 `all_dlnow >= all_dltotal` 时饱和；速率计算改用 `lib/progress.c:448-459` 的整数算法或先钳制 `double` 到 `[0.0, (double)(CURL_OFF_T_MAX - 1024)]`；将 `if(!deltams)` 改为 `if(deltams <= 0) deltams = 1;`。

#### F-07：`file2memory_range()` 有符号整数溢出 UB 与范围终止绕过（High）
- **位置**：`src/tool_paramhlp.c:170-178`
- **执行路径**：`getparameter("--variable", ...)` → `setvariable("name[start-end]@file")` → `file2memory_range()`
- **根因**：当 `starto` 距 `CURL_OFF_T_MAX` 不足 4096 字节且文件在 `starto` 处可 `fseek` 并读出数据（如 `/dev/zero` 或稀疏文件）时：
  - 第 170 行 `(curl_off_t)(n_add + offset) > endo` 在 64 位下转为负数绕过截断、在 32 位下直接触发有符号加法溢出 UB；
  - 第 176 行 `offset += n_add` 发生有符号溢出 UB（即便 `n_add` 正确截断至 `endo == CURL_OFF_T_MAX`，加完仍为 `CURL_OFF_T_MAX + 1`）；
  - 第 177 行 `if(offset > endo) break;` 因回绕为负而失效，循环持续读取直至触及 `MAX_FILE2MEMORY`（16 GiB）。
  - 此外函数本身未校验 `starto < 0 || starto > endo`（目前靠 `var.c:435` 兜底，否则第 171 行 `endo - offset + 1` 会下溢并在 `curlx_dyn_addn` 中越界读 4096 字节栈缓冲区）。
- **修复建议**：入口检查 `starto < 0` 与 `starto > endo`；循环内用无溢出减法 `curl_off_t remain = endo - offset;` 比较 `(curl_off_t)(n_add - 1) >= remain`，触及区间末尾时直接 `done = TRUE` 并在写入后 `break` 而不再执行 `offset += n_add`。

#### F-08：`outtime()` 未校验格式串直传 `strftime()`（High — ISO C UB / Windows 中止）
- **位置**：`src/tool_writeout.c:590-608`
- **执行路径**：`post_per_transfer()` → `ourWriteOut()` → `outtime()`（处理 `-w '%time{...}'`）
- **根因**：未知 `%X` 走 `default:` 原样追加到 `format`，输入末尾孤立 `%` 在第 597 行原样追加到 `format`，随后第 607 行直接交给 `strftime()`。
- **影响**：ISO C99/C11 §7.27.3.5p6 未定义行为；在 Windows MSVC UCRT 下非法 `strftime` 指示符会触发 `_invalid_parameter` 处理器直接终止进程。
- **修复建议**：对 `strftime` 转换说明符实施白名单校验，遇到不支持的 `%X` 或末尾孤立 `%` 时转义为字面量（`%%`）或报错拒绝。

#### F-09：`-Z` 并行模式下提前销毁共享 `config->mimepost`（High）
- **位置**：`src/config2setopts.c:914-924` + `src/tool_operate.c:1682`
- **执行路径**：`parallel_transfers()` → `add_parallel_transfers()` → 为同 `OperationConfig` 的第 2 个 URL 调用 `create_transfer()` → `config2setopts()` → `setopt_post()`
- **根因**：`curl_mime *mimepost` 存放在共享的 `struct OperationConfig` 上而非每个 `struct per_transfer` 上。当第 2 个并行传输进入 `setopt_post()` 时，`curl_mime_free(config->mimepost)` 立刻释放第 1 个排队/传输中句柄正在使用的 `curl_mime`。尽管 libcurl `lib/mime.c:1107` 的 `mime_subparts_unbind()` 将旧句柄重置为 `MIMEKIND_NONE` 避免了裸堆 UAF，但违反了 `CURLOPT_MIMEPOST` 生命周期契约并破坏在途传输的表单载荷（同时 `TOOLMIME_STDIN` 回调还共享可变的 `node->curpos`）。
- **修复建议**：将 `curl_mime *mimepost` 移至 `struct per_transfer`，在 `del_per_transfer()` 中于 `curl_easy_cleanup(per->curl)` 之后释放。

#### F-10：`-Z` 并行模式下失败的半初始化 `per_transfer` 被继续执行及 `all_added` 下溢失步（Medium-High）
- **位置**：`src/tool_operate.c:1457, 1486-1540, 1640-1695, 1997-2018`
- **执行路径**：`check_finished()` → `add_parallel_transfers()` → `curl_multi_add_handle(multi, perA->curl)` → 前瞻调用 `create_transfer()` → `create_single()` 为 `perB` 分配并挂入 `transfers` 后在 `setup_headerfile`/`setup_outfile`/`setup_transfer_upload`/`append2query`/`config2setopts` 返回非致命错误（如 `CURLE_READ_ERROR`/`CURLE_WRITE_ERROR`/`CURLE_TOO_LARGE`/`CURLE_URL_MALFORMAT`）
- **根因**：
  1. `create_single()` 在第 1457 行就将 `perB` 链入全局 `transfers`，但后续出错早返时未将其摘链释放。
  2. `add_parallel_transfers()` 在 `curl_multi_add_handle(perA)` 之后、执行 `all_added++`（第 1692 行）之前调用前瞻 `create_transfer()`，出错时第 1688 行直接返回，导致已加入 `multi` 的 `perA` 未计入 `all_added`，待 `perA` 完成时 `all_added--`（第 1977 行）失步/下溢。
  3. 非致命错误且无 `--fail-early` 时 `s->wrapitup` 仍为 `FALSE`，下一轮 `add_parallel_transfers()` 扫描 `transfers` 会把半初始化的 `perB` 加入 `multi` 并发起网络请求（此时若失败发生在 `config2setopts()` 中途，已设置 `CURLOPT_URL` 但缺失后续 `ssl_ca_setopts`/`ssl_setopts`/`misc_setopts` 等安全选项）。
- **修复建议**：`create_single()` 仅在全部设置成功后挂入 `transfers`（或任何错误分支统一摘链销毁 `per`）；`all_added++` 紧跟 `curl_multi_add_handle()` 成功之后执行。

---

### B 类：已确认的资源/内存泄漏、休眠悬垂指针、双关句柄与次级 UB

| ID | 级别 | 位置 | 根因与影响 | 修复建议 |
| --- | --- | --- | --- | --- |
| **F-11** | Medium-High（当前休眠） | `src/tool_operate.c:1421, 1466, 1536` | `create_single()` 将栈局部变量 `&etag_first`（而非 `&per->etag_save`）存入 `per->hdrcbdata.etag_save`，函数返回后即成悬垂栈指针。当前因 `tool_cb_hdr.c:469` 直接读 `per->etag_save.stream` 未解引用而休眠。 | 第 1536 行改为传入 `&per->etag_save`（或移除未使用的 `hdrcbdata.etag_save` 字段）。 |
| **F-12** | Medium（Win32） | `src/tool_operate.c:795-804, 816-821` | Windows 使用 `-T .` 且发生重试时，`post_per_transfer()` 在 `retrycheck()` 之前执行 `sclose(per->infd)` 且未清零 `per->infd`；重试时不再重新打开，导致读取已关闭 socket 并在下次完成时二次 `sclose()`（`-Z` 下可能误关复用句柄）。 | 将 `_WIN32` `sclose(per->infd)` 移至重试早返之后，并重置 `per->infd = STDIN_FILENO`。 |
| **F-13** | Medium | `src/tool_operate.c:806-856, 1168-1208` | `--skip-existing` 与 `-C -`（已有非空文件）或 `-C <N>` 联用时，`setup_outfile()` 设置 `per->skip = TRUE` 后仍落入 `curlx_fopen(per->outfile, "ab")` 打开 `outs->stream`，但 `post_per_transfer()` 因 `if(!per->skip)` 跳过 `post_close_output()`，确定性泄漏 `FILE *` / FD。 | `per->skip = TRUE` 后在 `setup_outfile()` 提前返回；且 `post_per_transfer()` 无条件关闭已打开的 `outs->stream`。 |
| **F-14** | Medium | `src/tool_operate.c:792-793, 1466-1474, 2185-2191` | `create_single()` 复制已打开的 `etag_first` 到 `per->etag_save` 后，若 `SetHTTPrequest(PUT)` 或 `curlx_strdup` 失败，在设置 `per->curl`/`per->config` 前早返；`post_per_transfer()` 在第 792 行因 `!per->curl \|\| !config` 提前返回，泄漏 `etag_save.stream`（`DEBUGBUILD` `test_duphandle` OOM 路径同理泄漏全部流与缓冲区）。 | `post_per_transfer()` 仅将依赖 `per->curl`/`config` 的步骤置于 `if(per->curl && config)` 内，流关闭与堆释放无条件执行。 |
| **F-15** | Medium | `src/tool_getparam.c:1275-1289` | `parse_ech()` 处理 `--ech ecl:@file` 时直接 `config->ech_config = curlx_strdup(tmp)` 覆盖旧值导致内存泄漏；且 0 字节文件使 `tmpcfg == NULL` 传入 `curl_maprintf("ecl:%s", tmpcfg)` 生成 `"ecl:(nil)"`。 | 校验 `!tmpcfg` 后改用 `getstr(&config->ech_config, tmp, DENY_BLANK)` 并释放 `tmp`。 |
| **F-16** | Medium（MSDOS） | `src/tool_doswin.c:361, 406, 417-428` + `lib/curl_setup.h:1574` | `curl_setup.h` 仅对 `_WIN32` 取消定义 `HAVE_BASENAME`，未涵盖 `MSDOS`。若 DJGPP 启用 `HAVE_BASENAME`，POSIX `basename(buffer)` 可能返回静态/只读区指针，导致 `rename_if_reserved_dos()` 的 `memmove` 越界写或写只读区。 | 将 `lib/curl_setup.h:1574` 改为 `defined(_WIN32) \|\| defined(MSDOS)`。 |
| **F-17** | Medium | `src/tool_setopt.c:187, 192-196, 229` | `c_escape()` 将 `dynbuf` 上限设为 `(4 * 2000) + 3 = 8003`，漏算 `dyn_nappend()` 所需的 `+ 1` NUL 字节。超过 2000 字节且前 2000 字节全为 4 字节转义的串需要 8004 字节，误报 `CURLE_OUT_OF_MEMORY`（不越界）。 | 上限改为 `(4 * MAX_STRING_LENGTH_OUTPUT) + 3 + 1`。 |
| **F-18** | Low-Medium | `src/tool_urlglob.c:82-84` | `multiply()` 在非 GCC/Clang 回退分支先计算有符号 `*amount * with` 再用 `sum / with != *amount` 校验，构成 ISO C 有符号溢出 UB（GCC ≥ 5.1 / Clang ≥ 8 走 `__builtin_mul_overflow` 安全）。 | 统一使用 `if(*amount > CURL_OFF_T_MAX / with) return 1;`。 |
| **F-19** | Medium（Win32） | `src/tool_filetime.c:50-51` | Windows `getfiletime()` 执行 `((curl_off_t)ft.dwHighDateTime) << 32`，若文件无符号 `FILETIME` 最高位为 1 则左移入有符号数符号位，构成 C99 §6.5.7p4 UB。 | 使用 `uint64_t` 拼装并做无符号下溢/上溢检查后再转 `curl_off_t`。 |
| **F-20** | Low（严格 C99） | `src/tool_setopt.c:663-690` | `tool_setopt_ptr()` 通过 `va_arg(arg, void *)` 取出函数指针回调并传给变参 `curl_easy_setopt()`，违反严格 ISO C99 函数指针与对象指针互转规则（主流平坦 ABI 正常，但影响严格验证模型）。 | 为函数指针选项拆出独立宏 `my_setopt_func`，直传函数指针给 `curl_easy_setopt`。 |
| **F-21** | Low（`DEBUGBUILD && USE_LIBUV`） | `src/tool_operate.c:1788, 1857-1943` | `create_context()` 未对 `curlx_malloc()` 判空即解引用；`parallel_event()` 返回前未 `uv_close` 栈上 `uv.timeout` 且未排空异步关闭回调。 | 补 `NULL` 检查，并在退出前 `uv_close` + 排空事件循环。 |
| **F-22** | Low（Debug/极限输入） | `src/var.c:151`、`src/tool_parsecfg.c:394` | (1) `varfunc()` `:b64` 未先校验 `clen <= CURL_MAX_BASE64_INPUT`（16 MB），在 Debug 构建对大文件变量触发 `DEBUGASSERT` 中止（Release 安全返回 `CURLE_TOO_LARGE`）；(2) `my_get_line()` 中 `(*lineno)++` 超过 `INT_MAX` 行产生有符号 `int` 溢出 UB。 | `var.c:151` 前显式判 `clen > CURL_MAX_BASE64_INPUT`；`lineno` 改为 `size_t` 或饱和递增。 |

---

### C 类：防御加固与脆弱边界（当前不可触发，防止后续演进引入漏洞）

- **H-01（`tool_help.h:39`、`tool_help.c:164-205, 279-290`）**：`struct scan_ctx` 中 `rbuf[40]` 比 `tool_help()` 的 `cmdbuf[80]` 小一半，`inithelpscan()` 仅用 `DEBUGASSERT(flen < 40)` 且未校验 `len > 0`（为 0 时 `len - 1` 下溢）。逐项审计 `aliases[]` 全部 287 个选项后确认当前最长输出为 `\n    --no-proxy-ssl-auto-client-cert`（36 字节），**暂不可触发，但仅剩 3–4 字节安全余量**。建议将 `rbuf` 扩容至 `>= 80` 并改为运行期校验 `1 <= len <= sizeof(rbuf)`。
- **H-02（`tool_operhlp.c:32-49`、`tool_operate.c:323-331`、`tool_operhlp.c:193-196`）**：`clean_getout()` 释放 `url_list` 后未清空 `url_last`/`url_get`/`url_out`/`url_ul` 与 `num_urls`；`single_transfer_cleanup()` 未清空 `state->urlnode` 及 `urlidx`/`urlnum`/`upidx`/`upnum`；`get_url_file_name()` 在 `if(!uh)` 早返前未初始化 `*filename = NULL`。建议统一在清理与入口处归零。
- **H-03（`tool_writeout.c:624-648`）**：`separator()` 对 `*sep == '\\'` 未检查 `seplen >= 2` 直接读 `sep[1]` 并 `seplen -= 2`（当前靠唯一调用方 `output_header()` 保证 `end[-1] != '\\'` 不可达）。建议改为 `if((*sep == '\\') && (seplen >= 2))`。
- **H-04（`tool_writeout_json.c:200-236`）**：`headerJSON()` 在重复头 `header->index > 0` 时未更新 `prev`，当前不死循环完全依赖 libcurl 内部复用 `&data->state.headerout[1]` 同一地址。建议将逗号标记与迭代器指针解耦，每轮无条件更新 `prev`。
- **H-05（`var.c:37-46, 99, 303, 315`、`var.h:32`）**：`varcleanup()` 未置 `global->variables = NULL`；`struct tool_var` 使用 C89 `char name[1]` 结构体 hack（触发 `-fsanitize=bounds`）；`FUNC_TRIM` `while(ISSPACE(*c))` 隐式依赖 NUL 终止而非 `while(len && ISSPACE(*c))`；`varexpand()` 第 303/315 行错误返回依赖调用方释放 `out`。
- **H-06（`tool_getpass.c:64, 70, 75, 100-109, 177`）**：三套 `getpass_r()` 均缺 `if(!buffer || !buflen) return NULL;`（当前唯一调用方传 2048 字节）；VMS `iosb$w_bcnt` 为有符号 `short`（`buflen > 32768` 时会变负）；Win32 退格有意触发 `size_t` 减法回绕（合法但触发无符号溢出检查）。
- **H-07（`tool_ssls.c:99, 160-181`）**：第 99 行尾部空白裁剪误写为 `ISBLANK(*line)`（应为 `ISBLANK(*end)`，不越界但裁剪错误）；第 181 行 `warnf("%s", session_key)` 在导入会话时 `session_key` 可为 `NULL`（靠 `curl_mvsnprintf` 输出 `"(nil)"` 未崩）；第 164/173 行未防 0 字节 `fwrite(NULL, 1, 0)`。
- **H-08（`tool_ipfs.c:78-85, 209-218`、`tool_cb_rea.c:80, 140`、`tool_getparam.c:639`）**：`ipfs_url_rewrite()` 应在替换串分配成功后再释放 `*url`，`ipfs_gateway()` 应检查 `ferror(gfile)`；`tool_cb_rea.c` 中 `per->uploadedsofar` 从未递增（逻辑缺口，内存安全）；`cleanarg()` 应加 `if(len)` 避免对 `""` 字面量调用 `memset(str, '*', 0)`。

---

## 4. 逐路径、逐模块详细审计笔记与“为何无内存 Bug”论证

---

### 第 1 组：入口、全局配置生命周期与核心工具模块（10 个文件，1,517 LOC）

#### 1.1 `src/tool_main.c`（221 LOC）
- **路径与边界**：程序入口 `main()` / `wmain()` → `tool_init_stderr()` → `[Win32] win32_init()` → `main_checkfds()` → 忽略 `SIGPIPE` → `memory_tracking_init()` → `globalconf_init()` → `operate(argc, argv)` → `globalconf_free()` → 退出。
- **为何无内存 Bug**：
  - `main_checkfds()` 仅做 `fcntl`/`open("/dev/null")` 循环，无内存缓冲。
  - `memory_tracking_init()`（仅 `CURL_MEMDEBUG`）中 `curlx_strcopy(fname, sizeof(fname), env, strlen(env))` 经核对 `lib/curlx/strcopy.c:44-49`，在 `slen >= dsize` 时不拷贝而置 `dest[0] = 0`（Release 安全，Debug 仅触发 `DEBUGASSERT`），随后 `curl_free(env)` 匹配 `curl_getenv()`。
  - `globalconf_free()` 仅在 `globalconf_init()` 成功时调用，不存在未初始化释放。

#### 1.2 `src/tool_cfgable.c`（389 LOC）& `tool_cfgable.h`（366 LOC）
- **路径与边界**：`globalconf_init()`、`config_alloc()`、`config_free()`、`free_config_fields()`、`globalconf_free()`，外加 `CURL_DEBUG_GLOBAL_MEM` 自定义检测分配器。
- **为何无内存 Bug**：
  - `config_alloc()` 使用 `curlx_calloc(1, sizeof(struct OperationConfig))` 全零初始化，并 `curlx_dyn_init(&config->postdata, MAX_FILE2MEMORY)`。
  - 逐字段核对 `tool_cfgable.h:53-164` 所有指针字段与 `free_config_fields()`：`config->postfields` 与 `config->httpgetfields` 经全仓核对确认为指向 `config->postdata` / `config->query` 的**借用别名**（非独立堆分配），不释放正是为避免双重释放；其余全部独立分配字段均以 `curlx_safefree` / `curl_slist_free_all` / `curl_mime_free` / `tool_mime_free` 释放。
  - 敏感字段 `key_passwd`、`proxy_key_passwd`、`oauth_bearer` 在释放前调用 `curlx_strzero()`。
  - 释放顺序严格保证：`globalconf_free()` 先 `curl_global_cleanup()`，再 `free_globalconfig()`，最后逆序释放 `OperationConfig` 链表；`free_config_fields()` 先 `curl_mime_free(config->mimepost)` 再 `tool_mime_free(config->mimeroot)`。
  - `CURL_DEBUG_GLOBAL_MEM` 的 `struct extramem` 头部为 `sizeof(size_t)`，而 `sizeof(struct extramem)` 比 `offsetof(struct extramem, mem)` 至少多 8 字节，因此 `custom_strdup` 分配 `len + sizeof(struct extramem)` 写 `p[len] = 0` 不会越界。
  - *(注：`globalconf_init` 在 `get_libcurl_info()` 失败分支未调 `curl_global_cleanup()` 且未清空 `global->first`，因 `main()` 直接退出不触发 UAF。)*

#### 1.3 `src/tool_util.c`（157 LOC）& `src/toolx/tool_time.c`（61 LOC）
- **路径**：`tvrealnow()`、`struplocompare()`、`struplocompare4sort()`、`toolx_ftruncate_*()`、Windows `tool_execpath()`、`toolx_localtime()`。
- **为何无内存 Bug**：
  - `struplocompare()` 显式处理 `NULL` 指针。
  - Windows `tool_execpath()` 严格检查 `len > 0 && len < sizeof(filebuffer)` 与 `fn_len >= sizeof(filebuffer)`；`lastdirchar` 必落在 `filebuffer[0..510]`，故 `remaining >= 2`，`strlen(filename) < remaining - 1` 保证 `DIR_CHAR + filename + '\0'` 严格不超 `remaining`，且再经 `curl_msnprintf(..., remaining, ...)` 兜底。
  - `toolx_localtime()` 仅写入调用方提供的 `struct tm *store`，无堆分配或数组索引。

#### 1.4 `src/slist_wc.c`（65 LOC）
- **路径**：带尾指针缓存的 `curl_slist` 包装器，仅被 `tool_cb_hdr.c:250` 和 `tool_easysrc.c:110` 调用。
- **为何无内存 Bug**：`slist_wc_append()` 首次分配 `struct slist_wc` 失败时主动 `curl_slist_free_all(new_item)`；追加失败时返回 `NULL` 不破坏原链表，且全仓两个调用方均用临时变量接收并在返回 `NULL` 时完整释放原链表。

#### 1.5 `src/terminal.c`（90 LOC）
- **路径**：`get_terminal_columns()` 读取 `COLUMNS` 环境变量或 `ioctl(TIOCGSIZE/TIOCGWINSZ)` / Win32 Console API。
- **为何无内存 Bug**：`curl_getenv("COLUMNS")` 必配对 `curl_free(colp)`；数值经 `curlx_str_number(..., 10000)` 和 `0 <= cols < 10000` 钳制，返回值恒在 `[1, 10000]`（未知时为 79）。

#### 1.6 `src/tool_stderr.c`（69 LOC）
- **路径**：`tool_init_stderr()`、`tool_set_stderr_file()`（`--stderr`）。
- **为何无内存 Bug**：无堆分配、无栈缓冲区，仅 `fopen`/`fclose`/`freopen` 重定向 `tool_stderr`。

#### 1.7 `src/tool_msgs.c`（137 LOC）
- **路径**：`voutf()`、`notef()`、`warnf()`、`helpf()`、`errorf()`。
- **为何无内存 Bug**：
  - 经核对 `lib/mprintf.c:1222-1272`，`curl_mvsnprintf(buffer, 1024, ...)` 返回的是**实际写入字节数**（上限 `1023` 且保证 `buffer[len] == '\0'`，且永不返回负值），不会像标准 C99 `vsnprintf` 那样返回超长预期长度导致越界读。
  - `width = termw > prefw ? termw - prefw : SIZE_MAX` 保证 `width >= 1`；进入 `if(len > width)` 时必有 `1 <= width < len <= 1023`，故 `cut = width - 1` 与 `cut + 1 <= len` 绝不下溢或越界，且 `len` 严格递减至 0。
  - 所有格式串受 `CURL_PRINTF` 编译期检查保护。

#### 1.8 `src/tool_helpers.c`（123 LOC）
- **路径**：`param2text()`、`SetHTTPrequest()`、`customrequest_helper()`。
- **为何无内存 Bug**：纯静态字符串表查找；`reqname[]` 与 `dflt[]` 均有 6 项，精确对应 `HttpReq` 枚举值 `0..5`，无动态内存。

#### 1.9 `src/tool_libinfo.c`（205 LOC）
- **路径**：`get_libcurl_info()`、`proto_token()`。
- **为何无内存 Bug**：`fnames[CURL_ARRAYSIZE(maybe_feature)]` 共 31 槽位，`maybe_feature` 含 30 个有效项 + 1 个 `NULL` 哨兵，最多写 30 项 + 末尾 `NULL` 绝不越界；`proto_token()` 先判 `!proto` 再扫描以 `NULL` 结尾的 `built_in_protos` 静态数组。

---

### 第 2 组：CLI 参数解析、配置文件解析与变量展开（6 个文件，5,211 LOC）

#### 2.1 `src/tool_getparam.c`（3,219 LOC）& `tool_getparam.h`
- **路径与边界**：`parse_args()` → `getparameter()` → 287 项 `aliases[]` 二分查找 / `singles[96]` 短选项表 → 6 类 `opt_*` 分发及 20+ 专项解析器（`parse_cert_parameter`, `GetSizeParameter`, `data_urlencode`, `set_data`, `set_rate`, `parse_ech`, `parse_url`, `parse_header`, `parse_writeout` 等）。
- **为何主体无内存 Bug**：
  - 核对全部 287 条 `aliases[]` 和 31 条 `tos_entries[]` 严格按 ASCII 排序，最长选项名 26 字节（`= MAX_OPTION_LEN`）。
  - `findshortopt()` 用 `(letter >= 127) || (letter <= ' ')` 将索引严格限制在 `singles[1..94]`（有符号/无符号 `char` 均安全）。
  - `parse_cert_parameter()` 分配 `param_length + 1`，每步写入字节数 `<=` 消耗字节数；`replace_url_encoded_space_by_plus()` 与 `has_leading_unicode()` 依赖短路 `&&` 遇 `'\0'` 即停；`GetSizeParameter()` 和 `set_rate()` 在乘法/加法前均有完整无溢出除法检验；`--config` 递归通过 `max_recursive`（初始 `CONFIG_MAX_LEVELS = 5`）严格限制栈深 `<= 6`；`--expand-*` 仅用于长选项，保证 `nextalloc` 不会与短选项集群冲突，且错误路径统一在 `error:` 释放。
- **已确认缺陷**：**F-15**（`parse_ech()` 覆盖 `config->ech_config` 泄漏及空文件传 `NULL` 给 `curl_maprintf`）；次级 hygiene **H-08**（`cleanarg()` 0 字节 `memset`）。

#### 2.2 `src/tool_paramhlp.c`（739 LOC）& `tool_paramhlp.h`
- **路径与边界**：`new_getout()`、`file2string()`、`file2memory_range()`、`file2memory()`、`str2num()`/`oct2nummax()`/`str2unum*()`/`secs2ms()`/`str2offset()`、`proto2num()`、`checkpasswd()`/`get_args()`、`add2list()`。
- **为何其余函数无内存 Bug**：
  - `file2string()` / `memcrlf()` 每轮至少推进 1 字节并写入上限为 `MAX_FILE2MEMORY` 的 `dynbuf`。
  - `secs2ms()` 维持 `fracs < 10^len` 不变量，循环必终止于 `1 <= len <= 9`，`digs[len - 1]` 严格在 `[0..8]` 内且 `secs <= LONG_MAX/1000 - 1` 无溢出。
  - `str2num()` 限制 `num <= LONG_MAX`，取负永不溢出 `LONG_MIN`。
  - `proto2num()` 运行期检查 `proto_count > MAX_PROTOS`，保证 `protoset[MAX_PROTOS + 1]` 永不越界。
  - `checkpasswd()` 用 `dynbuf`（上限 100 KiB）拼装凭据，仅在成功后替换并释放旧 `*userpwd`。
- **已确认缺陷**：**F-07**（`file2memory_range()` 有符号整数溢出 UB 及字节范围终止失效）。

#### 2.3 `src/tool_parsecfg.c`（410 LOC）& `tool_parsecfg.h`
- **路径与边界**：`parseconfig()`（`.curlrc` 与 `-K`）、`open_config_file()`、`unslashquote()`、`extract_param()`、`my_get_line()`、`get_line()`。
- **为何主体无内存 Bug**：
  - `buf` 与 `pbuf` 均为栈上独立 `dynbuf`（上限 `MAX_CONFIG_LINE_LENGTH = 10 MiB`），递归 `-K` 互不干扰；每次循环 `getparameter()` 后重新加载 `config = global->last` 防止 `--next` 后写旧节点。
  - `unslashquote()` 遇末尾孤立 `\` 时 `case '\0': continue;` 立即终止循环不越过 NUL。
  - `my_get_line()` 仅在 `!*error && curlx_dyn_len(buf) > 0` 时返回 `TRUE`，向全部 5 处调用方提供非空、NUL 终止保证。
- **已确认缺陷**：**F-22**（`my_get_line()` 中 `(*lineno)++` 超过 `INT_MAX` 行时有符号 `int` 溢出 UB）。

#### 2.4 `src/var.c`（496 LOC）& `var.h`
- **路径与边界**：`setvariable()`（`--variable`）、`varexpand()`（`--expand-*`）、`varfunc()`（`:trim`/`:json`/`:url`/`:b64`/`:64dec`）、`varcleanup()`。
- **为何主体无内存 Bug**：
  - `varexpand()` 中 `envp` 指向 `"{{"`、`clp = strstr(envp, "}}")`，保证 `clp >= envp + 2`；`name[MAX_VAR_LEN]` 先验 `1 <= nlen < 128` 再拷贝。
  - `FUNCMATCH` 短路 `&&` 保证仅在前 `len` 字节全匹配非 NUL 时才读 `ptr[len]`；函数循环每轮推进后必停在 `:` 或 `}`。
  - `=value` 字节范围切片先验 `0 <= startoffset <= endoffset`，`clen == 0` 走 `startoffset >= clen` 分支不减 1；`:url` 先判 `clen > INT_MAX` 再转 `(int)clen`；`curlx_memdup0(NULL, 0)` 经核对 `lib/curlx/strdup.c:90` 安全返回 `""`。
- **已确认缺陷 / 加固项**：**F-22**（Debug 构建 `:b64` 未校验 `CURL_MAX_BASE64_INPUT` 触发 `DEBUGASSERT`）、**H-05**（`varcleanup` 未清零全局头指针、`char name[1]`、`FUNC_TRIM` 隐式依赖 NUL）。

#### 2.5 `src/tool_findfile.c`（150 LOC）& `tool_findfile.h`
- **路径与边界**：`findfile()` → `checkhome()`（遍历 `CURL_HOME`/`XDG_CONFIG_HOME`/`HOME`/`USERPROFILE`/`APPDATA` 与 `getpwuid`）。
- **为何模块内部操作安全**：入口检查 `!fname[0]` 保证 `&fname[1]` 合法；所有临时 `curl_getenv`/`curl_maprintf` 均在函数内配对 `curl_free()`，所有打开的 `fd` 立即 `curlx_close()`。
- **已确认缺陷**：**F-01**（返回 `curlx_strdup` tool 堆指针但文档误写 `curl_free()`，导致 `config2setopts.c:234` 跨堆非法释放）。

#### 2.6 `src/tool_getpass.c`（197 LOC）& `tool_getpass.h`
- **路径与边界**：`getpass_r()`（VMS / Win32 / POSIX 三分支），全仓唯一调用方 `checkpasswd()` 传入 2048 字节栈缓冲。
- **为何当前调用路径无内存 Bug**：无堆分配；POSIX 读 `buflen - 1` 字节并钳制负返回，仅 `fd != STDIN_FILENO` 时关闭 `/dev/tty`；Win32 与 VMS 在 `buflen == 2048` 下均严格在 `[0..2047]` 写入并 NUL 终止。
- **防御加固项**：**H-06**（补 `buflen == 0` 入口检查、VMS 改为 `unsigned short iosb$w_bcnt`、消除 Win32 退格回绕）。

---

### 第 3 组：URL Globbing、表单解析与 IPFS 重写（3 个文件，2,060 LOC）

#### 3.1 `src/tool_urlglob.c`（819 LOC）& `tool_urlglob.h`
- **路径与边界**：`glob_url()`、`glob_next_url()`、`glob_match_url()`、`glob_cleanup()`，被 `tool_operate.c` 用于 `-T`、`--url` 与 `-o` 模板展开。
- **为何主体无内存 Bug**：
  - `add_glob()` 将模式段数上限锁在 `pnum <= 255`；`glob_set()` 将集合元素数锁在 `100000`；`glob->buf` 上限 10 MiB、`glob_match_url()` 上限 1 MiB；全迭代无递归。
  - `peek_ipv6()` 检查 `hlen >= MAX_IP6LEN`（128）后再 `memcpy` 并关闭 `CURLU`。
  - 数值范围 `GLOB_NUM` 显式校验 `step_n >= 1`、`min_n <= max_n`、`step_n <= max_n - min_n` 及 `CURL_OFF_T_MAX - step_n >= max_n`，确保迭代加法 `idx + step` 与计数 `+ 1` 绝不溢出。
  - 仅在解析成功后递增 `pnum`，且 `glob_cleanup()` 严格释放 `0..pnum-1`。
- **已确认缺陷**：**F-18**（`multiply()` 非 GCC/Clang 回退分支有符号乘法溢出 UB；另 `add_glob()` 应在校验与 `realloc` 成功后再更新 `palloc`，`glob_cleanup()` 应清零 `pnum`/`error`/`pos`）。

#### 3.2 `src/tool_formparse.c`（991 LOC）& `tool_formparse.h`
- **路径与边界**：`formparse()`（`-F`/`--form-string` 构建 `tool_mime` 树）、`tool2curlmime()`/`tool2curlparts()`（转为 `curl_mime`）、`tool_mime_stdin_read/seek()`、`tool_mime_free()`。
- **为何堆缓冲区操作无越界/泄漏**：
  - 每个 `tool_mime` 节点一创建即挂入 `*mimeroot` 树，部分失败不泄漏；释放顺序保证 `curl_mime_free()` 先于 `tool_mime_free()`。
  - 分配器域清晰：`tool_mime` 与字符串全走 `curlx_*`，`headers` 链表全走 `curl_*`（`take_ownership = 0` 不被 libcurl 误释放）。
  - `contents` 原地词法切分与转义满足 `ptr2 <= ptr <= end`，`read_field_headers()` `dynbuf` 限 8192 字节，内存回退 `stdin` 回调经 `bytesleft` 钳制。
- **已确认缺陷**：**F-02**（`tool_mime_free()` 双重无界非尾递归栈溢出）、**F-03**（`tool2curlmime()` ↔ `tool2curlparts()` 无界互递归栈溢出）。*(另：局部 `uztoso()` 用位掩码而非饱和转换，应换用 `curlx_uztoso()`；`param_headers()` 出错释放后应置 `*pheaders = NULL`。)*

#### 3.3 `src/tool_ipfs.c`（250 LOC）& `tool_ipfs.h`
- **路径与边界**：`ipfs_url_rewrite()` ← `config2setopts.c:180`（处理 `ipfs://`/`ipns://`），经 `ipfs_gateway()` 读取环境变量或 `$IPFS_PATH/gateway` 文件（上限 `MAX_GATEWAY_URL_LEN = 10000`）。
- **为何无内存 Bug**：无定长栈缓冲、无递归；所有局部指针初始化为 `NULL` 并经统一 `clean:`/`fail:` 出口按对应分配器（`curlx_free` vs `curl_free`）释放；输出 `*url` 显式经 `curlx_strdup(cloneurl)` 转回 tool 堆；`inputpath[0] == '/'` 保证 `inputpath[1]` 在界内。
- **防御加固项**：**H-08**（应在新串分配成功后再释放 `*url`，补充 `ferror(gfile)` 检查并删除冗余 `curlx_strdup`）。

---

### 第 4 组：传输核心调度、选项映射与 `--libcurl` 代码生成（4 个文件，4,846 LOC）

#### 4.1 `src/tool_operate.c`（2,619 LOC）& `tool_operate.h`
- **路径与边界**：CLI 主调度核心（`operate()` → `run_all_transfers()` → `serial_transfers()` / `parallel_transfers()` → `create_transfer()` / `create_single()` → `pre_transfer()` → `post_per_transfer()` / `retrycheck()` → `del_per_transfer()`），直接衔接 T1（HTTP 状态码、`ETag`、`Retry-After`、`Content-Disposition` 文件名、远端时间）与 T4（`transfers` 双向链表、`FILE *` / FD / `CURL` / `CURLM` / `CURLSH` 生命周期）。
- **为何核心数据面安全**：
  - `per_transfer` 全零分配，严格以 `outs->alloc_filename` 区分借用的 `per->outfile` 与 `-J`/`--no-clobber` 独立分配的 `outs->filename`，杜绝双重释放。
  - 远端 `Retry-After` 与断点续传字节数计算均带有防溢出检查（`retry_sleep` 上限校验、`is_outfile_auto_resumable` `CURL_OFF_T_MAX - outs->init` 检查）。
  - 全文件始终遵守 `curl_free()` 释放 libcurl 串、`curlx_free()` 释放 tool 串的规则；`CURLSH` 与 `OperationConfig` 严格晚于所有 `CURL *` 释放。
- **已确认缺陷**：**F-10**（`-Z` 失败的半初始化 `per` 滞留被执行 + `all_added` 下溢）、**F-11**（`hdrcbdata.etag_save` 悬垂栈指针）、**F-12**（Win32 `-T .` 重试双关 `infd` socket）、**F-13**（`--skip-existing` + `-C` `FILE *` 泄漏）、**F-14**（早返路径 `etag_save`/`outs`/`heads` `FILE *` 泄漏）、**F-21**（`DEBUGBUILD && USE_LIBUV` 未判空 `malloc` 与栈 `uv_timer_t` 生命周期）、**H-02**（`single_transfer_cleanup()` 未清空 `State` 游标）。

#### 4.2 `src/config2setopts.c`（1,258 LOC）& `config2setopts.h`
- **路径与边界**：`config2setopts()` 将 `OperationConfig` 各项转化为 `curl_easy_setopt` 调用（含 `sockopt_callback()`）。
- **为何绝大多数选项安全**：核对全部 `CURLOPT_*` 借用/拷贝语义——除 `CURLOPT_POSTFIELDS` 与 `CURLOPT_MIMEPOST` 及 `curl_slist *` 外，所有字符串均由 libcurl `Curl_setstropt` 深拷贝；`CURLOPT_POSTFIELDS` 与全部 `slist` 挂在 `OperationConfig` 上且解析后只读、晚于所有传输释放；临时 `dynbuf`（`cookies`、`k`）与 `hexdata`/`schemep`/`uh` 在每条退出路径上均释放。
- **已确认缺陷**：**F-01**（`ssh_setopts()` 对 `findfile()` 的 tool 堆结果调用 `curl_free()` 导致跨堆非法释放）、**F-09**（`setopt_post()` 在 `-Z` 并行模式下对共享 `config->mimepost` 调用 `curl_mime_free()` 破坏在途传输）。

#### 4.3 `src/tool_setopt.c`（724 LOC）& `tool_setopt.h`
- **路径与边界**：所有 `tool_setopt_*()` 包装函数及 `--libcurl` 代码生成辅助（`c_escape()`, `libcurl_generate_slist()`, `libcurl_generate_mime*()`）。
- **为何主体无越界/泄漏**：全部名称映射表以 `NVEND` 哨兵终止；每次 `c_escape()` 分配均在 `easysrc_addf()` 后立即 `curlx_free()`；`c_escape()` 对含内嵌 NUL 的 `CURLOPT_POSTFIELDS` 正确走八进制/十六进制转义，且 `s[1]` 前置 `len > 1` 检查；`preamble[80]` 全走 `curl_msnprintf(..., sizeof(preamble), ...)`。
- **已确认缺陷**：**F-03**（`libcurl_generate_mime_part()` 按 `part->prev` 线性递归栈溢出）、**F-17**（`c_escape()` `dynbuf` 上限漏算 `+ 1` NUL 字节）、**F-20**（`tool_setopt_ptr()` 函数指针经 `va_arg(..., void *)` 传递的严格 C99 UB）。

#### 4.4 `src/tool_operhlp.c`（245 LOC）& `tool_operhlp.h`
- **路径与边界**：`clean_getout()`、`output_expected()`、`stdin_upload()`、`add_file_name_to_url()`、`get_url_file_name()`（仅处理 CLI/glob 产生的 `per->url` 和 `per->uploadfile`，不直接接触远端重定向 URL）。
- **为何无内存 Bug**：`add_file_name_to_url()` 与 `get_url_file_name()` 均采用 `CURLU` 解析并在 `out:` 集中按匹配分配器释放；尾部斜杠剥离受 `end > path` 保护；Win32/MSDOS 清洗失败时 `curlx_safefree(*filename)` 清空悬垂指针。
- **防御加固项**：**H-02**（`clean_getout()` 清空游标指针，`get_url_file_name()` 先置 `*filename = NULL`）。

---

### 第 5 组：网络面向运行时回调（7 个文件，1,534 LOC — T1 最高暴露面）

> **本组直接接收远端服务器字节，但逐行核对与 libcurl 契约后，全部 7 个文件均未发现可触发的内存安全 Bug。**

#### 5.1 `src/tool_cb_hdr.c`（536 LOC）
- **路径与边界**：`tool_header_cb()` ← `CURLOPT_HEADERFUNCTION`（处理远端 HTTP/RTSP/FILE 响应头），调用 `save_etag()`、`content_disposition()` → `parse_filename()` → `set_filename()`、`buffer_header()`、`tool_write_headers()`、`write_linked_location()`。
- **为何无内存 Bug（已核对 libcurl 契约）**：
  - 经核对 `lib/cw-out.c:255`、`lib/http.c:4102`、`lib/http2.c:1768`、`lib/vquic/cf-ngtcp2.c:314`、`lib/http_chunks.c:259`：libcurl 传给 `CURLOPT_HEADERFUNCTION` 的 HTTP 头**始终满足 `cb >= 1` 且 `ptr[cb] == '\0'`（均来自 `dynbuf`）**。
  - 因此：`ptr[0]`（第 444 行）必合法；`checkprefix("etag:", str)`（第 471 行）绝不越过 NUL；`curlx_str_passblanks(&p)`（第 333、369 行）必在 `<= end` 停下，即使 `p == end` 时 `len = 0`，`parse_filename(p, 0, ';')` 经 `curlx_memdup0` 返回 `""` 后即释放并返回 `NULL`。
  - `save_etag()` 第 275 行 `while(ISSPACE(*eot)) eot--;` 必在 `str[4] == ':'`（非空白）处停止，永不越过缓冲区起始位置。
  - `parse_filename()` 在复制的 NUL 终止副本内做 `strchr`/`strrchr`/`memmove`，剥离 `/` 与 `\` 并拒绝空名、`.`、`..`。
  - `write_linked_location()` 所有 `CURLU`/串均在 `locdone:` 按匹配分配器释放；`CURLINFO_SCHEME` 在 `lib/getinfo.c:200` 无条件写入 `*param_charp`，不会读未初始化栈变量。

#### 5.2 `src/tool_cb_wrt.c`（405 LOC）
- **路径与边界**：`tool_write_cb()` ← `CURLOPT_WRITEFUNCTION`、`tool_create_output_file()`、`clobber_name()`、Windows `win_console()`。
- **为何无内存 Bug**：
  - `--no-clobber`（`CLOBBER_NEVER`）的 `fbuffer` 上限 `1025` 字节；若 `clobber_name()` 超限，`dyn_nappend` 自动释放 `fbuffer` 无泄漏，成功时所有权转给 `newfile` → `outs->filename`（置 `alloc_filename = TRUE`），失败时第 147 行 `curlx_free(newfile)`。
  - Windows `win_console()` 的 `outs->utf8seq[5]` 最多写下标 `0..3`，下标 `4` 恒为 NUL；`global->term.buf` 按 `MultiByteToWideChar` 返回值动态 `curlx_realloc`（`bytes <= CURL_MAX_WRITE_SIZE` 不溢出）并在 `free_globalconfig()` 释放。

#### 5.3 `src/tool_cb_dbg.c`（280 LOC）
- **路径与边界**：`tool_debug_cb()` ← `CURLOPT_DEBUGFUNCTION`、`dump()`、`log_line_start()`、`hms_for_sec()`。
- **为何无内存 Bug**：
  - `s_infotype[7]` 仅在 `switch(type)` 明确匹配 `0..6` 后索引。
  - `global->trace_dump` 在 `-v` 路径由 `tool_getparam.c:1557` 设为 `"%"`，非 `NULL`。
  - `dump()` 中 `i += (c + 2 - width)` 在 `size_t` 无符号算术下模回绕完全良定义，随后外层 `i += width` 精确落到 `i + c + 2 <= size`，每次字节读取均有 `< size` 保护。
  - `CURLINFO_HEADER_OUT` 循环受 `if(size > 0)` 保护，循环结束时 `st <= i == size - 1`，`fwrite` 长度严格在界内；`timebuf[20]`、`idsbuf[60]`、`hms_buf[12]` 全走 `curl_msnprintf`。

#### 5.4 `src/tool_cb_prg.c`（245 LOC）
- **路径与边界**：`tool_progress_cb()` ← `CURLOPT_XFERINFOFUNCTION`（串行进度条）、`fly()`、`update_width()`、`progressbarinit()`。
- **为何无内存 Bug（严格数学不变量）**：
  - `update_width()` 始终将 `bar->width` 约束在 `[20, 400]`，故 `check = bar->width - 2 ∈ [18, 398]`。
  - `fly()` 中 `sinus[]` 最大值为 `999999`，令 `q = floor(1000000 / check) >= 2512`，余数 `r < check <= 398 < q`，则 `floor(999999 / q) = check + floor((r - 1) / q) <= check`，因此 `pos <= check + 1 = bar->width - 1 < 401`，**严格不越界且不破坏 `buf[bar->width + 1] = '\0'`**。
  - 即使终端突然缩窄，`bar->bar` 上界恒为 `MAX_BARLENGTH - 6 = 394`，`memcpy(&buf[bar->bar + 1], "-=O=-", 5)` 最多写至 `buf[399]`，仍在 `buf[402]` 内部。
  - 百分比条中 `point >= 0`（负数 `initial_size` 单独处理），`frac ∈ [0.0, 1.0]`，`num <= 393 <= MAX_BARLENGTH (400)`，`line[401]` 与 `format[40]` 严格不越界。

#### 5.5 `src/tool_cb_rea.c`（186 LOC）、`src/tool_cb_see.c`（85 LOC）、`src/tool_cb_soc.c`（57 LOC）
- **为何无内存 Bug**：
  - `tool_cb_rea.c`：无动态内存或自建缓冲区，`read`/`sread` 直接使用 libcurl 提供的 `buffer`（长度 `sz * nmemb`），返回非负 `size_t`；*(仅记录逻辑缺口 H-08：`per->uploadedsofar` 从未更新)*。
  - `tool_cb_see.c`：纯 `curl_lseek` 封装，32 位 `off_t` 分段循环每次步进 `step >= 1` 严格收敛至 0。
  - `tool_cb_soc.c`：仅读取 libcurl 提供的非空 `struct curl_sockaddr *addr` 并发起 `socket()` 系统调用。

---

### 第 6 组：Write-Out、并行进度、SSL 会话缓存与文件系统操作（7 个文件，2,270 LOC）

#### 6.1 `src/tool_writeout.c`（886 LOC）& `tool_writeout.h`
- **路径与边界**：`ourWriteOut()`（`post_per_transfer()` 末尾调用），将 T1 远端响应头、证书链、重定向 URL、`Content-Type` 与本地统计按 `-w` 格式串输出。
- **为何其余路径无内存 Bug**：全部远端字符串走 `fputs()` 或 `jsonWriteString()`（无格式串注入）；`variables[]` 严格排序且所有 38 个 `CURLINFO_*` 指针类型经 `lib/getinfo.c` 逐一核对一致；栈缓冲 `output[256]`、`hname[256]`、`fname[512]` 均先验长度；`stream` 关闭严格受 `fclose_stream` 控制无泄漏或双关。
- **已确认缺陷 / 加固项**：**F-08**（`outtime()` 未校验格式串直传 `strftime()`）、**H-03**（`separator()` 缺 `seplen >= 2` 保护）。

#### 6.2 `src/tool_writeout_json.c`（238 LOC）& `tool_writeout_json.h`
- **路径与边界**：`ourWriteOutJSON()`、`headerJSON()`、`jsonWriteString()`、`jsonquoted()`，直接转义 T1 远端任意字节。
- **为何无内存 Bug**：
  - `utf8len()` 先验 `(size_t)(end - i) < n` 再读 `i[1..n-1]`，杜绝多字节截断越界读。
  - `jsonescape()` 每次最多写 `JSON_ESC_MAX`（6）字节并严格推进输入指针；`jsonWriteString()` 维持归纳不变量 `len <= sizeof(buf) - 6`（122），满则刷出清零，零堆分配安全处理任意长度远端输入。
- **防御加固项**：**H-04**（`headerJSON()` 解耦 `prev` 更新与逗号标记，消除对 libcurl `headerout[1]` 复用的隐式依赖）。

#### 6.3 `src/tool_progress.c`（328 LOC）& `tool_progress.h`
- **路径与边界**：`-Z` 并行模式总进度条 `xferinfo_cb()`、`progress_meter()`、`progress_finalize()`、`progress_reset_retry()`。
- **为何缓冲区无越界**：零堆分配；`timebuf()` 与 `max5data()` 全走 `curlx_strcopy`/`curl_msnprintf`；`speedstore[10]` 下标严格按 `SPEEDCNT` 回绕。
- **已确认缺陷**：**F-06**（`all_dltotal / 100` 除零 `SIGFPE`、浮点转有符号整数溢出 UB、未防负 `deltams`）。

#### 6.4 `src/tool_ssls.c`（213 LOC）& `tool_ssls.h`
- **路径与边界**：`tool_ssls_load()` / `tool_ssls_save()` / `tool_ssls_exp()`（解析外部 `--ssl-sessions` 文件，单行上限 64 KiB）。
- **为何无内存 Bug**：所有 `shmac`/`sdata`/`enc`（均来自 tool 侧 `curlx_base64_*`）在每轮循环头部与统一 `out:` 出口以 `curlx_safefree` 释放，`CURL *` 与 `FILE *` 无条件关闭；`end = line + strlen(line) - 1` 因 `line = c + 1` 必不越过 `buf` 起点且受 `end > line` 保护。
- **防御加固项**：**H-07**（修复第 99 行 `ISBLANK(*line)` → `ISBLANK(*end)`、对 `session_key == NULL` 做空判断与 0 字节 `fwrite` 防护）。

#### 6.5 `src/tool_dirhie.c`（147 LOC）& `tool_dirhie.h`
- **路径与边界**：`create_dir_hierarchy()`（`--create-dirs`）。
- **为何无内存 Bug**：`dirbuf` 上限为 `strlen(outfile) + 1`，循环总追加字节严格 `< outlen`；每轮先跳过全部前导分隔符再 `strcspn`，若 `len == 0` 必达 `'\0'` 跳出，故 `len >= 1` 恒成立，指针严格单调前进且 `dirbuf` 非空；OOM 时 `dyn_nappend` 自动释放。

#### 6.6 `src/tool_filetime.c`（151 LOC）& `tool_filetime.h`
- **路径与边界**：`getfiletime()`（`-z`）、`setfiletime()`（`-R`，接收 T1 远端 `CURLINFO_FILETIME_T`）。
- **为何 `setfiletime()` 无内存 Bug**：Windows 路径先将远端 `filetime` 钳制至 `[-6857222400, 910670515199]`，保证换算结果恒在 `(0, INT64_MAX]` 内无溢出；句柄在所有路径正确 `CloseHandle`。
- **已确认缺陷**：**F-19**（Windows `getfiletime()` 有符号 `curl_off_t << 32` 左移入符号位 UB）。

#### 6.7 `src/tool_xattr.c`（189 LOC）& `tool_xattr.h`
- **路径与边界**：`fwrite_xattr()`、`stripcredentials()`（`--xattr`，写入远端 `Content-Type`/`Referer` 与脱敏 URL）。
- **为何无内存 Bug**：所有分配器严格配对（`curl_url_cleanup`、`curl_free`、Windows `_fullpath` 配系统 `free()`、`curlx_fclose`）；所有输出走 `fputs`/`fsetxattr` 无格式串风险；错误路径零泄漏。

---

### 第 7 组：平台适配、帮助信息与代码生成（6 个文件，3,094 LOC）

#### 7.1 `src/tool_doswin.c`（999 LOC）& `tool_doswin.h`
- **路径与边界**：全文件仅在 `_WIN32 || MSDOS` 下编译（**Unix 不编译也不调用**）。包含 `sanitize_file_name()`（接收 T1 远端 `Content-Disposition` / URL 文件名）、`msdosify()`、`rename_if_reserved_dos()`、`FindWin32CACert()`、`win32_init()`、`win32_stdin_read_thread()`。
- **为何路径清洗主体无越界**：
  - `sanitize_file_name()` 尾部裁剪从 `&target[len]` 先减再读并止于 `target`，中间结果每次替换均释放旧 `target`。
  - `prefix_reserved()` 仅在确认前 3 字节非 NUL 后才读 `p[3]`，仅在 `up[3] == 0xc2` 时才读 `up[4]`。
  - `rename_if_reserved_dos()` 预分配 `len + 3` 恰好容纳最多 2 轮加 `'_'`（MSDOS 第 3 轮显式校验 `len == bufsize - 1`）。
  - `msdosify()` 全程维持 `d < dlimit` 不变量（`"++"` 扩成 `"plus"` 会导致 `d[dot_idx - idx] = '_'` 错改前文字符，但因 `d - dos_name >= idx > dot_idx >= 0` 已数学证明必落在 `dos_name` 内部，属逻辑错而非越界）。
- **已确认缺陷**：**F-05**（Windows `win_stdin_thread_func` 数据竞争与句柄并发关闭 UB）、**F-16**（MSDOS 启用 `HAVE_BASENAME` 时 `rename_if_reserved_dos()` 潜在写静态/越界风险）。

#### 7.2 `src/tool_easysrc.c`（268 LOC）& `tool_easysrc.h`
- **路径与边界**：`--libcurl` 输出缓存管理（5 个全局 `slist_wc`）。
- **为何无内存 Bug**：`easysrc_add()` 递归深度受 `easysrc_pending_reset` 清零限制为 1；`easysrc_perform()` 遍历 `easysrc_toohard` 时若 OOM 触发 `easysrc_free()`，第 164 行 `if(result) break;` 在求值 `ptr->next` 之前立即退出且 `easysrc_toohard` 已置 `NULL`，避免 UAF 与双重释放；`dumpeasysrc()` 始终调用 `easysrc_free()`。

#### 7.3 `src/tool_help.c`（413 LOC）、`src/tool_listhelp.c`（895 LOC）、`src/curlinfo.c`（305 LOC）
- **为何安全**：
  - `tool_listhelp.c` 为纯静态常量表（278 项 + 末尾 `{ NULL, NULL, 0 }` 哨兵），`curlinfo.c` 为无外部输入的静态测试工具，二者均无内存风险。
  - `tool_help.c` 中 `print_category()` 经逐值验证对 `cols = 1, 2, 3, >=4` 均无无符号下溢；`helpscan()` 每次写入 `obuf[160]` 前显式检查 `ctx->olen == sizeof(ctx->obuf)`；`tool_version_info()` 与 `tool_list_engines()` 的分配与 `NULL` 路径完整受护。
- **脆弱边界**：**H-01**（`rbuf[40]` 仅靠 `DEBUGASSERT` 保护，当前最长选项 36 字节，仅剩 3–4 字节余量）。

#### 7.4 `src/tool_vms.c`（214 LOC）& `tool_vms.h`
- **路径与边界**：仅 `#ifdef __VMS` 编译，含 `is_vms_shell()`、`vms_special_exit()`、`decc_init()`。
- **为何其余函数安全**：`is_vms_shell()` 判空 `getenv("SHELL")`；`decc_init()` 仅遍历以 `NULL` 结尾的 3 项静态表。
- **已确认缺陷**：**F-04**（`vms_special_exit()` 越界读取仅 85 项的 `vms_cond[]` 全局数组）。

---

## 5. 共性根因总结与后续增量扫描清单

本次全路径审计表明，curl CLI 面向远端字节的核心热路径（`tool_cb_*.c`、`tool_writeout_json.c`、`tool_dirhie.c`、`tool_xattr.c`）防御扎实，**真正出问题集中在以下 6 类系统性薄弱环节**，后续扫描新版本或同类 C 项目时应优先定向排查：

1. **双分配器域混用（`curlx_*` vs `curl_*`）**：凡跨 tool/lib 边界传递堆指针（如 **F-01** `findfile`），必须在接口契约、注释与所有调用方三处统一核对分配器来源。
2. **遗留递归遍历树/链表**：当解析器放开节点数量或嵌套深度时，清理或序列化函数若未同步改为迭代（**F-02** `tool_mime_free`、**F-03** `tool2curlmime` / `libcurl_generate_mime_part`），极易产生确定性栈溢出。
3. **共享配置状态与并发多传输生命周期冲突**：从串行演进到 `-Z` 并行后，挂在 `OperationConfig` 上的可变状态（**F-09** `config->mimepost`）和延迟摘链的 `per_transfer`（**F-10**）会引发跨传输破坏与计数器失步。
4. **错误路径资源清理与状态早返**：构造期先挂资源/打开 `FILE *` 后才绑定宿主指针或检查前置条件，导致统一清理函数误判跳过（**F-13, F-14, F-15**）或提前关闭仍在重试/线程使用的句柄（**F-05, F-12**）。
5. **64/32 位 `curl_off_t` 有符号算术、除零与类型转换**：在边界接近 `CURL_OFF_T_MAX` 或 32 位 `curl_off_t` 构建时暴露（**F-06, F-07, F-18, F-19, F-22**），建议一律改用无溢出前验条件（如 `a > MAX - b`、`a > MAX / b`）和无符号中间类型。
6. **低频平台分支与外部 libc 契约漂移**：OpenVMS 错误码表与 `CURL_LAST` 失步（**F-04**）、MSDOS `HAVE_BASENAME` 宏遗漏（**F-16**）、Windows UCRT 对 `strftime()` 非法格式串直接中止进程（**F-08**）。
