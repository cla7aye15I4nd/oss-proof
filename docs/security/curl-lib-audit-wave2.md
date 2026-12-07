# curl `lib/` 协议层内存安全审计笔记 — 第 2 批（URL / MIME / 传输管线 / `vauth` / `vdns` / `vquic` / `vssh`）

- **覆盖范围**：`build/upstream/curl/lib/` 第 2 批共 **51 个 `.c` 文件（43,868 LOC）**
  - **P4（URL / MIME / 表单 / 凭据 / 客户端读写管线，15 文件 / 14,271 LOC）**：`url.c`, `urlapi.c`, `mime.c`, `formdata.c`, `escape.c`, `idn.c`, `netrc.c`, `creds.c`, `cw-out.c`, `cw-pause.c`, `transfer.c`, `request.c`, `sendf.c`, `bufq.c`, `bufref.c`
  - **P5（`vauth` / SASL / GSSAPI / SSPI，14 文件 / 5,727 LOC）**：`curl_sasl.c`, `curl_gssapi.c`, `curl_sspi.c`, `vauth/{vauth,cleartext,cram,digest,digest_sspi,gsasl,krb5_gssapi,krb5_sspi,oauth2,spnego_gssapi,spnego_sspi}.c`
  - **P6（`vdns` / DoH / HTTPSRR / 解析后端，10 文件 / 6,973 LOC）**：`vdns/{doh,httpsrr,hostip,hostip4,hostip6,dnscache,cf-dns,asyn-base,asyn-ares,asyn-thrdd}.c`
  - **P8（`vquic` / HTTP3 / Capsule / `vssh`，12 文件 / 16,897 LOC）**：`vquic/{vquic,vquic-tls,cf-ngtcp2,cf-ngtcp2-cmn,cf-ngtcp2-proxy,cf-quiche,ngtcp2_shim,capsule,cf-capsule}.c`, `vssh/{vssh,libssh2,libssh}.c`
- **基线版本**：`build/upstream/curl` commit `a5b460f3b7256f208ecdaa696fe5376b6e1f3de6`（`8.23.1-DEV`）
- **方法与边界**：纯静态逐路径源码审计、具体数据流追踪、安全不变量论证与防御性补丁建议，不含崩溃 PoC 或利用脚本。

---

## 0. 具体数据流与源码调用链追踪（第 2 批重点 CLI 可达发现）

### L2-01：`vdns/asyn-ares.c` → `cf-socket.c:807` 空指针解引用 & OOM 负缓存投毒（`USE_RESOLV_ARES`）
```text
[源] CLI curl --interface <hostname> <url>（c-ares 构建），c-ares 返回 ARES_SUCCESS 但 async_ares_node2addr() 因 OOM 或过滤返回 NULL
  -> lib/cf-socket.c:805        bindlocal() -> Curl_resolv_blocking(data, ..., &h)
  -> lib/vdns/asyn-ares.c:514   async_ares_A_cb() / :541 async_ares_AAAA_cb():
       async_ares_node2addr() 在 :460-464 OOM 返回 NULL，但回调仍置 ares->ares_status = ARES_SUCCESS, ares->result = CURLE_OK
  -> lib/vdns/asyn-ares.c:262-272 Curl_async_take_result():
       未检查 (async->ai_A || async->ai_AAAA)（对比 doh.c:1211 与 asyn-thrdd.c:905 均有检查）
       直接调用 Curl_dnsc_mk_addr2() 返回非 NULL 的 Curl_dns_entry，但 dns->addr == NULL，且返回 CURLE_OK
  -> lib/cf-socket.c:807        int h_af = h->addr->ai_family;  // [违规点] 空指针解引用崩溃
  -> (普通请求路径 hostip.c:1112-1116 则将此空条目写入 dnscache 形成本地 OOM 负缓存投毒)
```

### L2-02：`vquic/cf-ngtcp2-proxy.c` HTTP/3 代理 `407` 认证重试断言崩溃与旧流污染
```text
[源] CLI curl --proxy https://proxy:port --proxy-http3 --proxy-user u:p --proxy-anyauth https://target/，远端 H3 代理返回 407 + Proxy-Authenticate
  -> 首次 CONNECT: cf_h3_proxy_submit() -> Curl_cf_ngtcp2_h3_stream_setup() (cf-ngtcp2-cmn.c:1933)
       在 ctx->streams[data->mid] 存入 stream (id = 0)
  -> 代理返回 407: cf_h3_proxy_inspect_response() (cf-ngtcp2-proxy.c:1064-1066)
       Curl_http_proxy_inspect_tunnel_response() -> PROXY_INSPECT_AUTH_RETRY
       -> h3_tunnel_go_state(H3_TUNNEL_INIT) -> h3_tunnel_stream_reset() (:93-102):
          仅置 ts->stream = NULL，未调 Curl_cf_ngtcp2_h3_stream_done() 从 ctx->streams 移除旧 stream!
  -> cf_h3_proxy_tunnel() (:1123): 误设 ctx->connected = TRUE，随后 :1137 while(ts->state == H3_TUNNEL_INIT) 立即重入 cf_h3_proxy_submit()
  -> Curl_cf_ngtcp2_h3_stream_setup() (:1939) 在 ctx->streams 查到旧 stream (id == 0) 并返回
  -> cf-ngtcp2-proxy.c:926      DEBUGASSERT(stream->id == -1)   // [违规点] Debug 立即中止；Release 覆盖 id 复用脏字段且旧流未关
```

### L2-03：`vssh/libssh.c` `sshc->sftp_dir` 与 `sshc->quote_attrs` 确定性句柄/堆泄漏（远端 / CLI 可达）
```text
[路径 A — sftp_dir 远端触发必漏]
  [源] CLI curl sftp://host/dir/（或双 URL 复用），远端 SFTP 返回无名项 (:480) / readdir 错误 (:540) / 坏符号链接 (:556,:565) / >2048B 链接目标 (:586)
  -> lib/vssh/libssh.c:453      myssh_in_SFTP_READDIR_INIT() 打开 sshc->sftp_dir = sftp_opendir(...)
  -> 出错转移至 SSH_SFTP_CLOSE -> myssh_in_SFTP_CLOSE() (:1334-1368) / SFTP_SHUTDOWN (:1370) / SESSION_DISCONNECT (:1832) / sshc_cleanup (:1937):
       上述 4 个清理函数均未调用 sftp_closedir(sshc->sftp_dir)（仅正常完成路径 :635 myssh_in_SFTP_READDIR_DONE 调用）
       // [违规点 A] 每次目录列举出错/中止必然泄漏 sftp_dir 堆与远端句柄；连接复用时 :453 直接覆盖

[路径 B — quote_attrs 多条属性命令必漏]
  [源] CLI curl -Q "chmod 644 /a" -Q "chmod 600 /b" sftp://host/file
  -> 第 1 条命令: myssh_in_SFTP_QUOTE_STAT() (:1747) 分配 sshc->quote_attrs = sftp_stat(...)；SETSTAT/NEXT_QUOTE (:1702) 未释放
  -> 第 2 条命令: myssh_in_SFTP_QUOTE() (:1614) 执行 sshc->quote_attrs = NULL; // [违规点 B] 未 sftp_attributes_free 即置空，使 :1745 释放逻辑失效
```

### L2-04：`vssh/libssh2.c` `sshc->sftp_handle` 连接复用覆盖泄漏 + 断开超时整会话泄漏
```text
[路径 A — sftp_handle 连接复用泄漏]
  [源] CLI curl sftp://host/u1 sftp://host/u2，远端在 u1 触发非法 filesize (>=2^63, :1289) 或坏 symlink (:2258) / readdir 错 (:1414)
  -> lib/vssh/libssh2.c:3169    ssh_statemachine() 遇 result != CURLE_OK 立刻退出，跳过 SSH_SFTP_CLOSE
  -> lib/multi.c:2319,2668      以 premature = FALSE 调 multi_done() -> sftp_done() (:3874) 因 if(!status) 为 FALSE 跳过关闭 sftp_handle
  -> 连接按 PROTOPT_CONN_REUSE 归还空闲池 -> u2 复用 sshc 在 :997/:2218/:2404 直接覆盖 sshc->sftp_handle // [违规点 A] 泄漏 LIBSSH2_SFTP_HANDLE

[路径 B — 断开超时全会话泄漏]
  [源] CLI curl sftp://host/file 或 scp://host/file，远端在断开阶段卡住 TCP 窗口
  -> sftp_disconnect() -> ssh_block_statemach(..., TRUE) 在 :3261 超时 1000ms 跳出
  -> sshc_cleanup(sshc, data, TRUE) (:2541-2591): 非阻塞下 libssh2_sftp_close/channel_free/sftp_shutdown/session_free 返回 EAGAIN 不释放对象，
     但 :2551,:2564,:2577,:2590 因 block==TRUE 无条件清空指针 // [违规点 B] 整棵 LIBSSH2_SESSION/SFTP/CHANNEL 堆泄漏
```

### L2-05：`vauth/gsasl.c` + `curl_sasl.c` SCRAM 降级重试泄漏 `Gsasl` 上下文与含明文密码会话
```text
[源] CLI curl -u user:pass imap://host/（或 pop3/smtp/ldap，USE_GSASL 构建），远端通告 SCRAM-SHA-256 + SCRAM-SHA-1 并回非法 SCRAM-SHA-256 挑战
  -> lib/curl_sasl.c:350        Curl_sasl_start() -> sasl_choose_gsasl() -> Curl_auth_gsasl_is_supported("SCRAM-SHA-256")
       设置 gsasl->ctx = ctx1, gsasl->client = client1（并存入 AUTHID/PASSWORD）
  -> 收到非法挑战 -> Curl_sasl_continue() 转 SASL_CANCEL (:714-721)
       清除 SCRAM-SHA-256 位后直接再调 Curl_sasl_start()，未调 Curl_auth_gsasl_cleanup()!
  -> lib/vauth/gsasl.c:45-58    Curl_auth_gsasl_is_supported("SCRAM-SHA-1") 在同一 struct gsasldata 上直接覆盖 gsasl->ctx / gsasl->client
       // [违规点] 泄漏 ctx1 与含明文密码的 client1（且若 client2 失败，gsasl->client 残留孤儿 client1）
```

### L2-06：`vauth/digest_sspi.c`、`krb5_sspi.c`、`spnego_sspi.c` Windows SSPI 句柄错型与零句柄销毁
```text
[A — digest_sspi.c:198, 568]
  Windows SSPI HTTP Digest / SASL DIGEST-MD5 -> InitializeSecurityContext 返回 SEC_I_COMPLETE_NEEDED/AND_CONTINUE
  -> CompleteAuthToken(&credentials, &resp_desc)  // [违规点] 误将 PCredHandle 传作 PCtxtHandle（应传 &context / digest->http_context）且忽略返回值

[B — krb5_sspi.c:163, 202-212, 433-436 & spnego_sspi.c:184, 248-256, 337-366]
  在 InitializeSecurityContext 之前 calloc 全零 context 指针 -> 首次成功/失败路径将未初始化全零 CtxtHandle 传给 DeleteSecurityContext 或 phContext；
  krb5_sspi.c 在 SEC_I_COMPLETE_* 分支返回错误时泄漏已创建的局部 context 句柄
```

### L2-07：`vdns/doh.c` OOM 与 `Curl_multi_add_handle` 错误掩盖返回 `CURLE_OK`
```text
[路径 A — doh.c:490-495] CLI curl --doh-url <url> --ech true https://host:8443/
  -> curl_maprintf("_%u._https.%s", ...) OOM -> goto error;（result 仍为 CURLE_OK!）
  -> Curl_doh_cleanup() 置 async->doh = NULL 后返回 CURLE_OK -> hostip.c:439 误派发至未初始化的非 DoH 后端

[路径 B — doh.c:402-406] CLI curl --doh-url <url> <target>
  -> doh_probe_run(): Curl_multi_add_handle(multi, doh) 失败 -> goto error;（result 仍为 CURLE_OK!）
  -> 关闭 doh 句柄返回 CURLE_OK -> Curl_doh() 仍递增 async->queries_ongoing++ -> 解析永久挂起至超时
```

### L2-08：`curl_sasl.c:80-102` + `openldap.c:808-813` 远端未知 SASL 机制触发未初始化栈变量读 UB
```text
[源] CLI curl ldap://host/...（USE_OPENLDAP），远端 LDAP RootDSE 返回任意未知 supportedSASLMechanisms 名称
  -> lib/openldap.c:808         size_t llen;（未初始化栈变量）
  -> lib/openldap.c:809         mech = Curl_sasl_decode_mech(bvals[i].bv_val, bvals[i].bv_len, &llen)
       lib/curl_sasl.c:80-102 未匹配时不写 *llen 直接返回 0
  -> lib/openldap.c:812         if(bvals[i].bv_len == llen)  // [违规点] 未先判 mech != 0 即读取未初始化栈变量 llen (ISO C UB)
```

### L2-09：`mime.c:2021-2043` CLI `-F` 上传小缓冲 EOF 永久挂起 & `mime.c:1615-1660` 有符号溢出 UB
```text
[路径 A — CLI 可达挂起] CLI curl --limit-rate ... -F ...（或 sendbuf 剩余 <= 4 字节时到达 EOF）
  -> lib/mime.c:2021-2043 cr_mime_read() 当 blen <= 4 时调 Curl_mime_read() 遇 EOF 返回 nread = 0
  -> 仍进入 if(nread <= sizeof(tmp))，写入 0 字节到 tmpbuf -> Curl_bufq_cread() 返回 CURLE_AGAIN
  -> 锁死 ctx->errored = TRUE; error_result = CURLE_AGAIN -> request.c:470 忽略 CURLE_AGAIN 导致上传永久卡死

[路径 B — 有符号溢出 UB] mime.c:1634, 1655-1657
  -> multipart_size() / mime_size() 对多段/超大稀疏文件 curl_off_t 直接累加无溢出保护（对比 encoder_base64_size 有上限检查）
```

### L2-10：`vssh/vssh.c:158-197` 远端空 `homedir` 触发 `npath` `dynbuf` 泄漏 & `vquic/cf-quiche.c` 超时 UB / `SSL *` 泄漏
- **`vssh.c:158-197`**：`curl sftp://host/~/` 远端 `REALPATH "."` 返回 `""` → `curlx_dyn_add(&npath, "")` 分配 32B 缓冲（`leng == 0`）→ `:189 if(curlx_dyn_len(&npath))` 为 FALSE → `:196` 返回 `working_path` 未调用 `curlx_dyn_free(&npath)` 泄漏 32B。
- **`cf-quiche.c:876-880`**：`uint64_t`（无定时器时为 `UINT64_MAX`）赋给有符号 `int64_t timeout_ns` → 0ms 忙等，且大值下 `timeout_ns += 1000000` 触发有符号 64 位溢出 UB；`:138` 在 `qconn == NULL` 时仍将 `ctx->tls.ossl.ssl = NULL`，在 `cf_quiche_ctx_open` 失败路径泄漏 `SSL *`。

---

## 1. 第 2 批全部发现总表

| ID | 严重级别 | 文件与行号 | 类型 | CLI 可达？ | 摘要 |
| --- | --- | --- | --- | --- | --- |
| **L2-01** | **High** | `vdns/asyn-ares.c:262-272, 514-545` → `cf-socket.c:807` | **空指针解引用 + OOM 负缓存投毒** | **是**（c-ares 构建 `--interface <host>`） | `async_ares_node2addr()` 返回 `NULL` 时仍以 `ARES_SUCCESS` 创建 `dns->addr == NULL` 条目，`bindlocal()` 解引用 `h->addr->ai_family`。 |
| **L2-02** | **High** | `vquic/cf-ngtcp2-proxy.c:93-102, 926, 1064-1066, 1123, 1137` | **Debug 断言中止 + 脏 `h3_stream_ctx` 复用/流泄漏** | **是**（`--proxy-http3 --proxy-anyauth` + 代理回 `407`） | `407` 重试未调 `Curl_cf_ngtcp2_h3_stream_done()`，重入触发 `DEBUGASSERT(stream->id == -1)` 及旧流泄漏。 |
| **L2-03** | **High** | `vssh/libssh.c:453, 480-597, 635, 1334-1396, 1614, 1745-1747, 1832-1993` | **确定性 `sftp_dir` / `quote_attrs` / `readdir_linkPath` / `sftp_*_aio` 泄漏与悬垂 AIO 引用** | **是**（`sftp://host/dir/` 远端报错；多条 `-Q chmod/chown`；libssh > 0.11 AIO 中止） | `sftp_dir` 仅正常完成关闭，异常必漏；`:1614` 置空 `quote_attrs` 绕过释放必漏；`SFTP_AIO_FREE` 漏于 `SFTP_CLOSE`/`SESSION_DISCONNECT`/`sshc_cleanup`。 |
| **L2-04** | **High** | `vssh/libssh2.c:997, 1289-1323, 2258, 2541-2591, 3261, 3874` | **`sftp_handle` 连接复用覆盖泄漏 + 断开超时整会话泄漏** | **是**（双 SFTP URL 远端报错；远端断开卡窗） | `DO`/`DOING` 出错 `premature=FALSE` 连接回池覆盖旧 `sftp_handle`；非阻塞断开超时 `EAGAIN` 下直接清指针泄漏整个 `LIBSSH2_SESSION`。 |
| **L2-05** | **High** | `vauth/gsasl.c:39-59` + `curl_sasl.c:345-382, 523-526, 714-721` | **远端触发 `Gsasl` 上下文与含密码会话泄漏** | **是**（`USE_GSASL` IMAP/POP3/SMTP/LDAP） | `SCRAM-SHA-256` 失败降级 `SCRAM-SHA-1` 时 `SASL_CANCEL` 未调 `Curl_auth_gsasl_cleanup()`，直接覆盖泄漏原会话。 |
| **L2-06** | **Medium-High（Win32 SSPI）** | `vauth/digest_sspi.c:198, 568`、`vauth/krb5_sspi.c:163, 202-212, 433`、`vauth/spnego_sspi.c:184, 248-256, 337-366` | **错传 `PCredHandle` 给 `CompleteAuthToken` + 销毁/传递全零未初始化 `CtxtHandle` + 句柄泄漏** | **是**（Windows SSPI 构建 HTTP Digest/Negotiate/SASL） | `digest_sspi` 传 `&credentials` 而非 `&context`；`krb5_sspi`/`spnego_sspi` 对未初始化零句柄调 `DeleteSecurityContext`/`phContext`。 |
| **L2-07** | **Medium-High** | `vdns/doh.c:402-406, 490-495` | **OOM 与 `Curl_multi_add_handle` 失败误返 `CURLE_OK`** | **是**（`--doh-url`，尤其配 `--ech` 非 443 端口） | 错误分支漏设 `result`，导致 `async->doh == NULL` 错派发或 `queries_ongoing` 永不归零挂起。 |
| **L2-08** | **Medium（ISO C UB）** | `curl_sasl.c:80-102` + `openldap.c:808-813` | **远端未知 SASL 机制致未初始化栈变量读 UB** | **是**（`USE_OPENLDAP` LDAP SASL） | `Curl_sasl_decode_mech` 失配不初始化 `*len`，`openldap.c:812` 未判 `mech != 0` 即读未初始化 `llen`。 |
| **L2-09** | **Medium** | `mime.c:1615-1660, 2021-2043` | **有符号 64 位溢出 UB + CLI `-F` 小缓冲 EOF 永久挂起** | **是**（`--limit-rate -F` 挂起；超大稀疏文件溢出） | `cr_mime_read` `blen <= 4` EOF 锁死 `CURLE_AGAIN`；`mime_size`/`multipart_size` 无溢出检查。 |
| **L2-10** | **Medium** | `vssh/vssh.c:158-197`、`vquic/cf-quiche.c:134-147, 876-880` | **远端空 `homedir` 泄漏 `npath`；quiche 超时溢出 UB 与 `SSL *` 泄漏** | **是**（`sftp://host/~/`；`--http3` quiche 构建） | 见数据流 L2-10。 |
| **L2-11** | **Medium（Cat. D / API）** | `url.c:348, 351`、`formdata.c:386, 479-518, 806`、`mime.c:748-978`、`sendf.c:896` | **不兼容函数指针强转 UB；legacy `formdata` 类型混淆/负长度越界读；`mime` 回调越界返回写溢出** | 函数指针强转覆盖全部默认 CLI 传输；其余为 libcurl API | `(curl_write_callback)fwrite` / `(curl_read_callback)fread` 属 C99 §6.3.2.3/8 UB；`formdata` `BUFFERPTR`/`STREAM` 漏判 `value` 且负 `NAMELENGTH` 越界读；`read_part_content` 漏判 `sz > bufsize`。 |
| **L2-12** | **Low-Medium** | `vquic/vquic.c:277, 288, 782`、`vquic/cf-ngtcp2-cmn.c:1635-1667`、`url.c:2276-2293`、`vauth/digest.c:487, 585-743`、`vdns/doh.c:943-1005`、`vdns/httpsrr.c:188-214, 272-321`、`urlapi.c:980, 1024`、`vssh/libssh.c:156, 208, 703` | **`cmsghdr` 对齐 UB + `gsolen=0`；`file://` `cpool_add` 失败仍挂接；Digest `spn` 泄漏与解析失败残余状态；HTTPS-RR 嵌 NUL 校验绕过与多 RR 合并；`dedotdotify` 依赖 NUL 的解引用序；`libssh` 哈希长度错返回 `SSH_OK`** | 多数 CLI 可达（`urlapi.c` 当前被 NUL 掩盖） | 详见各模块说明。 |

---

## 2. 按模块逐路径审计与“为何无内存 Bug”论证（51 / 51 文件）

### 组 P4：URL / MIME / 凭据 / 读写管线（15 文件，14,271 LOC）
- **`url.c`（2,577 LOC）**：引用计数不可变 `Curl_creds`/`Curl_peer`、连接复用不缓存原始 `conn->origin` 指针、`Curl_conn_meta_set` OOM 自动调析构；**确认缺陷**：**L2-11**（`:348, 351` `fwrite`/`fread` 不兼容函数指针强转）、**L2-12**（`:2276-2293` `file://` 路径 `Curl_cpool_add` 失败仍无条件 `Curl_attach_connection`）。*(另 `:283` HSTS 清理已在 `patches/curl.patch` 7/9 修复。)*
- **`urlapi.c`（2,400 LOC）**：入口硬限制 `CURL_MAX_INPUT_LENGTH`（8 MB）、原子替换 `parseurl_and_replace()`、IPv6/IPv4 边界严格、SWAR `badoctets()` 对齐安全；**防御加固**：`dedotdotify()`（`:980, 1024`）应先判 `blen`/`dlen` 再解引用（当前被 NUL 终止掩盖，非活崩溃）。
- **`mime.c`（2,344 LOC）**：`curl_mime_free()` 迭代拆树无栈溢出、`MAX_MIME_LEVELS = 40` 限递归与环检测、`escape_string()` 受 8 MB 限；**确认缺陷**：**L2-09**（`:2021-2043` `blen <= 4` EOF 挂起、`:1615-1660` 尺寸有符号溢出 UB）、**L2-11**（`:748` `read_part_content()` 缺 `sz > bufsize` 校验，仅影响违规应用回调）。
- **`formdata.c`（878 LOC，仅 legacy libcurl API）**：**确认缺陷 L2-11**（`:479-518` `BUFFERPTR`/`STREAM` 漏检已有 `curr->value` 致类型混淆越界读；`:386, 499` 负 `NAMELENGTH`/`BUFFERLENGTH` 负转无符号致 `memchr(..., SIZE_MAX)` 越界读；`:806` `(curl_read_callback)fread` 强转）。
- **`escape.c`（377 LOC）— 安全**：`SIZE_MAX / 16` 防 `len * 3 + 1` 溢出、`uint8_t` 索引 256 项十六进制表、`alloc > 2` 护 `%XX` 前瞻、`INT_MAX` 护 `outlength`。
- **`idn.c`（388 LOC）— 安全**：`USE_LIBIDN2` 经 `curlx_strdup` + `idn2_free` 统一分配器域并拒绝空串，Apple/Win32 后端定长栈缓冲有容量校验。
- **`netrc.c`（701 LOC）— 内存安全**：行 16 KiB / 文件 128 KiB / token 4 KiB 三级 `dynbuf` 硬上限、`Curl_get_line()` 永不留 NULL；仅记录 `\r ` 语法容错与 Win32 `home == NULL` 格式化 `"(nil)"` 两个非崩溃逻辑瑕疵。
- **`creds.c`（195 LOC）— 安全**：每字段 `<= 8 MB` 单块打包分配（`<= 40 MB` 无溢出）、不可变引用计数、`unlink` 前 `curlx_memzero` 清零（建议将 `Curl_creds_unlink` 挪到成功后再交换以消除潜在别名风险）。
- **`cw-out.c`（505 LOC）& `cw-pause.c`（228 LOC）— 内存安全**：64 MiB `DYN_PAUSE_BUFFER` 上限、`CURL_CBAPI_START` + `!Curl_api_is_in_callback` 禁重入；`cw-out.c:412` 直接写失败漏 `goto out`（未置 `ctx->errored`，非内存泄漏），`cw-pause.c:54` 建议 `CURLMAX(buflen, 1)`。
- **`transfer.c`（888 LOC）& `request.c`（502 LOC）— 内存安全**：借用固定 `xfer_buf`、`curlx_sotouz_range` 钳制防溢出、`CONN_MAX_RETRIES = 5`；次级加固：`transfer.c:308` 判 `if(xfer_buf)` 再 release、`request.c:146, 174` 补 `curlx_safefree(req->location)`。
- **`sendf.c`（1,510 LOC）、`bufq.c`、`bufref.c` — 内存安全**：除 `sendf.c:896` `(curl_read_callback)fread` 强转（**L2-11**）外，writer/reader 链与 chunked `bufq` 池所有权及长度守恒无越界。

### 组 P5：`vauth` / SASL / GSSAPI / SSPI（14 文件，5,727 LOC）
- **`curl_sasl.c`** & **`vauth/gsasl.c`**：状态机受 16 位掩码限制最多 10 次降级、64 KiB pingpong 限制；**确认缺陷**：**L2-05**（`SCRAM-SHA-256`→`SCRAM-SHA-1` 降级或 `maxirlen` 丢弃 IR 泄漏 `Gsasl` 上下文及含明文密码会话）、**L2-08**（`Curl_sasl_decode_mech` 失配不初始化 `*len`，令 `openldap.c:812` 读未初始化栈变量 UB）。
- **`vauth/digest.c`**：所有栈缓冲（1024/128/64/33/65 B）与 `dynbuf`（2048/4096 B）严格限长，无远端越界；**确认缺陷 L2-12**：`:487-488` MD5 后端报错泄漏 `spn`；`:585-743` 解析失败不调 `Curl_auth_digest_cleanup()` 残留未校验 `digest->algorithm` 供后续请求无引号拼接。
- **`vauth/digest_sspi.c`、`vauth/krb5_sspi.c`、`vauth/spnego_sspi.c`**：输出缓冲按 `cbMaxToken` 分配无越界；**确认缺陷 L2-06**：`digest_sspi:198, 568` 错传 `&credentials` 给 `CompleteAuthToken`；`krb5_sspi:163, 202-212, 433` 与 `spnego_sspi:184, 248-256, 337-366` 传递/销毁全零未初始化 `CtxtHandle` 并存在 `SEC_I_COMPLETE_*` 泄漏。
- **`curl_gssapi.c`**：生产包装安全；`DEBUGBUILD` `CURL_GSS_STUB`（`:245-287`）续传错误路径释放调用方 `*context` 致双重释放并泄漏 `target_desc`。
- **`curl_sspi.c`、`vauth/vauth.c`、`vauth/cleartext.c`、`vauth/cram.c`、`vauth/krb5_gssapi.c`、`vauth/oauth2.c`、`vauth/spnego_gssapi.c` — 安全**：经逐行核对（含 `curlx_memzero(NULL)`、`Curl_HMAC_final`、`Curl_conn_meta_set` OOM 析构、`spnego_gssapi` 通道绑定清理）均无内存漏洞。

### 组 P6：`vdns` / DoH / HTTPSRR（10 文件，6,973 LOC）
- **`vdns/doh.c`（1,291 LOC）**：响应体硬限 `DYN_DOH_RESPONSE = 3000`、`doh_skipqname()` 绝不跟随压缩指针（杜绝压缩指针死循环）、HTTPS-RR 名称拒 `clen > 63` 并严格校验 `rem`、`probe_mid` 索引代替裸指针防清理 UAF；**确认缺陷**：**L2-07**（`:402-406` 与 `:490-495` 失败误返 `CURLE_OK`）、**L2-12**（`:943-1005` 嵌 NUL 绕过 `junkscan()` 逻辑校验；`:132` 空串下溢仅单测可达，CLI 被 `peer_create` 拦住）。
- **`vdns/httpsrr.c`（325 LOC）**：ALPN 最多 3 种非零协议受 `MAX_HTTPSRR_ALPNS = 4` 严格保护、各 SvcParam 键值先验长度与对齐；**次级缺陷 L2-12**：`:191-213` 重复键 OOM 后未清 `*_len`；`:272-321` `Curl_httpsrr_from_ares` 跨多条 HTTPS RR 合并字段。
- **`vdns/asyn-ares.c`（788 LOC）**：`CARES_MAX_ADDRS = 256`、`ai_addrlen >= ss_size` 校验、先 `ares_destroy` 再释放 `async`；**确认缺陷 L2-01**（`:262-272, 514-545` → `cf-socket.c:807` `--interface` 空指针解引用及 OOM 负缓存投毒）。
- **`vdns/asyn-thrdd.c`（945 LOC）— 内存安全**：已改为值语义消息传递（工作线程永不触碰 `Curl_easy`/`Curl_multi`），`tpool->lock` 与引用计数严格保护 `quick_exit` 分离线程不产生 UAF；仅记录非内存缺陷（`async_rr_init` 缺 `sock_state_cb`、`Curl_async_await` 缺超时检查、瞬态 HTTPS-RR 错被负缓存）。
- **`vdns/hostip.c`、`hostip4.c`、`hostip6.c`、`dnscache.c`、`cf-dns.c`、`asyn-base.c` — 内存安全**：锁保护引用计数缓存、单所有权 `async` 转移与 `CF_CTRL_DATA_DONE` 提前解绑无 UAF/泄漏；仅记同步 `USE_ALARM_TIMEOUT` 构建 `hostip.c:932` `alarm(0)` 窗口及 `asyn-base.c:89, 150` `ares_socket_t`/`int bitmask` 移植性加固。

### 组 P8：`vquic` / HTTP3 / Capsule / `vssh`（12 文件，16,897 LOC）
- **`vquic/cf-ngtcp2-proxy.c`（1,308 LOC）**：**确认缺陷 L2-02**（`407` 认证重试未清理旧流致 `DEBUGASSERT(stream->id == -1)` 中止与旧流污染；另 `:946` 提交失败漏关流、未设 `max_field_section_size`）。
- **`vquic/cf-quiche.c`（1,725 LOC）**：头部受 `MAX_HTTP_RESP_HEADER_SIZE` 限且禁 CRLF/NUL；**确认缺陷 L2-10**（`:876-880` `UINT64_MAX` 转有符号 `int64_t` 忙等 + 有符号溢出 UB；`:138` 失败路径泄漏 `SSL *`）。
- **`vquic/vquic.c`（1,368 LOC）& `vquic/cf-ngtcp2-cmn.c`（2,185 LOC）**：GRO 切片与 `cmsg_len` 边界正确；**确认缺陷 L2-12**（`vquic.c:277, 782` `msg_ctrl` 缺 `cmsghdr` 对齐 UB；`cf-ngtcp2-cmn.c:1635-1667` `buflen >= send_quantum` 提前 break 传 `gsolen = 0` 给 `UDP_SEGMENT` 或拆碎 PMTUD 包；`:1980` `CLOSE_ONLY` 路径残留 `stream_user_data`）。
- **`vquic/vquic-tls.c`、`cf-ngtcp2.c`、`ngtcp2_shim.c`、`capsule.c`、`cf-capsule.c` — 内存安全**：`capsule.c` varint 严格 1/2/4/8 字节与 `SIZE_MAX - offset` 防溢出；`cf-ngtcp2.c` 所有头经 100 KiB `scratch` 且 `(mid, xfer_id)` 防复句柄 UAF（建议 `cf-ngtcp2.c:500` 补 `max_field_section_size` 上限）。
- **`vssh/vssh.c`（458 LOC）**：**确认缺陷 L2-10**（`:158-197` 远端空 `homedir` + `/~/` 泄漏 32B `npath`；另 `:317` `Curl_ssh_range` 建议入口加 `filesize < 0` 保护）。
- **`vssh/libssh2.c`（4,055 LOC）**：`CURL_PATH_MAX + 1` 缓冲与 `dynbuf` 防越界、`ssh_attach` 刷新 `libssh2_session_abstract` 防悬垂 `data`；**确认缺陷 L2-04**（`sftp_handle` DO/DOING 失败后复用覆盖泄漏；断开超时 `EAGAIN` 泄漏整棵 `LIBSSH2_SESSION`；另 `:2147` `statvfs` 错误泄漏 `quote_path1`、`:1100` 上传续传 `infilesize` 负下溢）。
- **`vssh/libssh.c`（3,292 LOC）**：`readdir_buf` 限 2048 B 防越界；**确认缺陷 L2-03**（`sftp_dir` 异常必漏、`quote_attrs` 2+ 条 `chmod`/`chown` 必漏、`readdir_linkPath`/`readdir_tmp` 坏符号链接复用泄漏、`sftp_*_aio` 未先释放即关 `sftp_file`；另 `:156, 208` 哈希长度不符漏置 `SSH_ERROR` 误放行主机密钥，`:703` `statvfs` 出错漏 `return` 继续执行后续命令）。
