# curl 全库（`src/` + `lib/`）内存安全审计总索引

- **审计范围**：`build/upstream/curl/` 全部 **237 / 237 个 `.c` 文件**（~176,459 LOC，100% 覆盖 `src/` CLI 前端与 `lib/` 全部协议/TLS/核心/基础库）。
- **基线版本**：git commit `a5b460f3b7256f208ecdaa696fe5376b6e1f3de6`（`LIBCURL_VERSION "8.23.1-DEV"`，对应 [`lakefile.toml`](file:///home/moe/oss-proof/lakefile.toml) `[upstream.curl]`）。
- **既有补丁去重**：仓库 [`patches/curl.patch`](file:///home/moe/oss-proof/patches/curl.patch) 已包含的 9 项补丁（`strequal.c`、`hash.c`、`mprintf.c` 精度/宽度、`multi.c` 定时器、`conncache.c`/`curl_share.c` UNSHARE、`setopt.c` cookies/HSTS/COPYPOSTFIELDS、`formdata.c` `CURLFORM_FILECONTENT`）均已排除，下文仅汇总**全新发现**。
- **方法与边界**：全量静态源码路径追踪 + 逐跳具体数据流核真 + 安全模块不变量证明 + 防御性补丁建议（不包含任何崩溃 PoC 或利用脚本）。

---

## 1. 分卷审计文档导航（237 / 237 文件全覆盖）

| 卷次 | 文档链接 | 覆盖模块 | 文件数 | 代码规模 | 核心产出 |
|---|---|---|---:|---:|---|
| **总卷（CLI 前端）** | [curl-cli-memory-audit.md](file:///home/moe/oss-proof/docs/security/curl-cli-memory-audit.md) | `src/` 全部 CLI + `src/toolx/` | **43** | 20,674 LOC | `F-01`–`F-22`（含 `F-01`–`F-15` 逐行数据流）、`H-01`–`H-08`、全 43 文件安全不变量 |
| **lib/ Wave 1** | [curl-lib-audit-wave1.md](file:///home/moe/oss-proof/docs/security/curl-lib-audit-wave1.md) | HTTP 核心、HTTP 认证/代理、FTP/邮件/Pingpong、RTSP/Telnet/TFTP/DICT/Gopher/MQTT/FILE/LDAP | **41** | 48,567 LOC | `L1-01`–`L1-12`（含 `L1-01`–`L1-11` 逐行数据流）、全 41 文件安全不变量 |
| **lib/ Wave 2** | [curl-lib-audit-wave2.md](file:///home/moe/oss-proof/docs/security/curl-lib-audit-wave2.md) | URL/MIME/Formdata/Transfer、`vauth`/SASL/GSSAPI/SSPI、`vdns`/DoH/HTTPSRR、`vquic`/HTTP3/`vssh` | **51** | 43,868 LOC | `L2-01`–`L2-12`（含 `L2-01`–`L2-10` 逐行数据流）、全 51 文件安全不变量 |
| **lib/ Wave 3** | [curl-lib-audit-wave3.md](file:///home/moe/oss-proof/docs/security/curl-lib-audit-wave3.md) | `vtls/` 全部 TLS 后端（OpenSSL/GnuTLS/mbedTLS/wolfSSL/rustls/Schannel/Apple）、核心引擎/过滤器、`curlx/` 与基础原语 | **102** | ~63,350 LOC | `L3-01`–`L3-15`（逐行数据流）、全 102 文件安全不变量 |
| **合计** | — | **全仓库 C 源码** | **237** | **~176,459 LOC** | **零遗漏覆盖** |

---

## 2. 上游补丁优先级分级总表（按“CLI 可达性 + 源码自证确定性”）

> **提补丁防误报原则**：Tier 1 与 Tier 2 条目全部为**“单看几行源码即可 100% 证明存在缺陷、无需依赖复杂竞态假设、修补改动极小且零副作用”**的问题，最适合直接整理为上游 PR 或 `patches/curl.patch` 增量补丁。

### Tier 1：最高优先 — 明确内存破坏 / UAF / 越界 / 双关闭 / 空指针解引用 / 崩溃（全部 CLI 可达）

| 编号 | 所在文件与行号 | 缺陷类型 | CLI 触发路径分类 | 详情出处 |
|---|---|---|---|---|
| **L3-01** | `lib/vtls/openssl.c:1040,1179,1690,1759,1827,2009` | **`OSSL_LIB_CTX` 堆 UAF** + `OSSL_PROVIDER` 覆盖泄漏 | **CLI 本地直接可达**（默认 OpenSSL 3.x，`--engine default --cert-type ENG --cert pkcs11:...`） | [Wave 3](file:///home/moe/oss-proof/docs/security/curl-lib-audit-wave3.md) |
| **L3-02** | `lib/curlx/win32-fopen.c:196,215` | **`wcscpy_s` 堆越界写**（MSVC `_DEBUG` 16B/8B）/ Annex K 违规 | **Windows CLI 本地直接可达**（任意 `>260` 字节文件路径） | [Wave 3](file:///home/moe/oss-proof/docs/security/curl-lib-audit-wave3.md) |
| **F-01** | `src/tool_findfile.c:76` -> `src/config2setopts.c:234` | **跨分配器域非法 `free`**（`curlx_strdup` 交给 `curl_free`） | **CLI 本地直接可达**（SSH 构建 + 存在 `~/.ssh/known_hosts`） | [CLI 报告](file:///home/moe/oss-proof/docs/security/curl-cli-memory-audit.md) |
| **F-02 / F-03** | `src/tool_formparse.c:179-190,253-365`, `src/tool_setopt.c:415` | **无界非尾递归栈溢出**（`tool_mime_free`/`tool2curlmime`/`--libcurl`） | **CLI 本地直接可达**（`-F`/`-K` 深度嵌套或大兄弟链） | [CLI 报告](file:///home/moe/oss-proof/docs/security/curl-cli-memory-audit.md) |
| **L2-01** | `lib/vdns/asyn-ares.c:262-272,514-545` -> `cf-socket.c:807` | **空指针解引用崩溃**（`h->addr->ai_family`）+ OOM 负缓存污染 | **CLI 直接可达**（c-ares 构建 + `--interface <host>`） | [Wave 2](file:///home/moe/oss-proof/docs/security/curl-lib-audit-wave2.md) |
| **L1-01** | `lib/pingpong.c:181-215,391-393` + `lib/ftp.c:716,3507,3763` | **堆 UAF 读（信息泄露）/ `DEBUGASSERT` 崩溃**（复用连接悬空 `pp->sendthis`） | **CLI 远端可达**（FTP/FTPS 多传输复用连接 + 超时/中断） | [Wave 1](file:///home/moe/oss-proof/docs/security/curl-lib-audit-wave1.md) |
| **L1-02 / L1-03** | `lib/openldap.c:447-462,563-565,1060-1066` | **无条件 FD 双关闭 + 提前 `shutdown` + 叠层 TLS 描述符与条件堆 UAF** | **CLI 直接可达**（OpenLDAP 构建 `ldaps://` 或 STARTTLS `ldap://`） | [Wave 1](file:///home/moe/oss-proof/docs/security/curl-lib-audit-wave1.md) |
| **L3-03** | `lib/vtls/wolfssl.c:398,406-425,437` | **有符号负错误码无符号回绕 -> ~4 GiB 分配 / 堆越界读** | **CLI 远端可达**（wolfSSL 会话缓存） | [Wave 3](file:///home/moe/oss-proof/docs/security/curl-lib-audit-wave3.md) |
| **L3-04** | `lib/vtls/openssl.c:4169-4171` | **堆越界读**（`%s` 格式化无 NUL 保证的 BoringSSL/AWS-LC ECH `outer`） | **CLI 远端可达**（BoringSSL/AWS-LC + `-v --ech`） | [Wave 3](file:///home/moe/oss-proof/docs/security/curl-lib-audit-wave3.md) |
| **L2-02** | `lib/vquic/cf-ngtcp2-proxy.c:93-102,926,1064,1123,1137` | **`DEBUGASSERT` 崩溃 + 陈旧 `h3_stream_ctx` 复用 / 流泄漏** | **CLI 代理可达**（HTTP/3 代理返回 `407` 认证重试） | [Wave 2](file:///home/moe/oss-proof/docs/security/curl-lib-audit-wave2.md) |
| **F-04** | `src/tool_vms.c:99-104` | **全局数组越界读**（`vms_cond[85]` vs `CURL_LAST == 102`） | **OpenVMS CLI 远端可达**（错误码 `85..101`） | [CLI 报告](file:///home/moe/oss-proof/docs/security/curl-cli-memory-audit.md) |
| **F-05** | `src/tool_doswin.c:691-748,939-977` | **无锁数据竞争与跨线程并发关闭 OS 句柄/socket UB** | **Windows CLI 本地可达**（`-T .`） | [CLI 报告](file:///home/moe/oss-proof/docs/security/curl-cli-memory-audit.md) |
| **F-06** | `src/tool_progress.c:217-227,258-261` | **整数除零 `SIGFPE`**（`all_dltotal / 100 == 0`）+ 浮点转有符号溢出 UB | **CLI 远端可达**（`-Z` 并行模式） | [CLI 报告](file:///home/moe/oss-proof/docs/security/curl-cli-memory-audit.md) |
| **F-08** | `src/tool_writeout.c:590-608` | **非法格式串直传 `strftime()` UB**（Windows UCRT 中止进程） | **CLI 本地直接可达**（`-w '%time{...}'`） | [CLI 报告](file:///home/moe/oss-proof/docs/security/curl-cli-memory-audit.md) |
| **F-09 / F-10** | `src/config2setopts.c:914-924`, `src/tool_operate.c:1457-1695` | **`-Z` 并行提前销毁共享 `config->mimepost` + 半初始化传输执行与计数失步** | **CLI 本地直接可达**（`-Z -F ... URL1 URL2`） | [CLI 报告](file:///home/moe/oss-proof/docs/security/curl-cli-memory-audit.md) |
| **L1-05** | `lib/http1.c:146-149,166` | **`strncmp` 越过无 NUL 切片 `parser->line_len` 读 + `hv_len` 差一** | **CLI 远端可达**（HTTP/1 状态行解析） | [Wave 1](file:///home/moe/oss-proof/docs/security/curl-lib-audit-wave1.md) |
| **L2-08** | `lib/curl_sasl.c:80-102` + `lib/openldap.c:808-813` | **未初始化栈变量 `llen` 读取 UB** | **CLI 远端可达**（LDAP 服务器通告未知 SASL 机制） | [Wave 2](file:///home/moe/oss-proof/docs/security/curl-lib-audit-wave2.md) |

### Tier 2：高确定性内存/句柄泄漏、有符号溢出/严格 UB、DoS 与错误路径破坏（CLI 直接/远端可达）

| 编号 | 所在文件与行号 | 缺陷类型 | CLI 触发路径 | 详情出处 |
|---|---|---|---|---|
| **L3-05** | `lib/vtls/gtls.c:1425,1458-1462` | **有符号 `int` 溢出 UB + 无限循环 DoS** | GnuTLS `curl --cert-status [-k]` 遇畸形 stapled OCSP | [Wave 3](file:///home/moe/oss-proof/docs/security/curl-lib-audit-wave3.md) |
| **L3-08** | `lib/vtls/schannel.c:1374-1440,2739,839-864,955,965` | **远端触发 SSPI 堆泄漏 + NULL 解引用 UB + 未获取句柄释放 + ALPN 严格别名 UB** | Windows Schannel HTTPS 握手失败 / `CURLINFO_TLS_SSL_PTR` | [Wave 3](file:///home/moe/oss-proof/docs/security/curl-lib-audit-wave3.md) |
| **L3-09** | `lib/vtls/openssl.c:2598,2603-2619` | `i2d_SSL_SESSION()` `-1` 回绕为 `SIZE_MAX` | OpenSSL 会话票据保存 | [Wave 3](file:///home/moe/oss-proof/docs/security/curl-lib-audit-wave3.md) |
| **L3-10** | `lib/vtls/vtls.c:278-316` | **`Curl_ssl_init_certinfo(data, 0)` 确定性堆泄漏** | `curl -w ...`（rustls/mbedTLS/Schannel 0 证书） | [Wave 3](file:///home/moe/oss-proof/docs/security/curl-lib-audit-wave3.md) |
| **L3-11** | `lib/vtls/gtls.c:1139-1164,754`, `vtls_scache.c:430-433` | 双重初始化覆盖泄漏 + 未检二次序列化 + 漏释 `quic_tp` | GnuTLS 会话复用 / FTPS / HTTP/3 | [Wave 3](file:///home/moe/oss-proof/docs/security/curl-lib-audit-wave3.md) |
| **L1-04** | `lib/cookie.c:1393,1406` | **`qsort()` 比较器违反严格弱序 ISO C UB**（相等/自比较返回 `-1`） | 含多条 Cookie 的任意 HTTP 会话 | [Wave 1](file:///home/moe/oss-proof/docs/security/curl-lib-audit-wave1.md) |
| **L1-06** | `lib/socks_gssapi.c:61-91,560-594` | 远端代理触发 `gss_ctx_id_t` 泄漏 + `while(!msg_ctx)` 逻辑反转死循环 | SOCKS5 + GSSAPI 代理 | [Wave 1](file:///home/moe/oss-proof/docs/security/curl-lib-audit-wave1.md) |
| **L2-03 / L2-04** | `lib/vssh/libssh.c`, `lib/vssh/libssh2.c` | 确定性 `sftp_dir`/`quote_attrs`/`sftp_handle`/`LIBSSH2_SESSION` 泄漏与悬空 `aio->file` | `sftp://` / `-Q` quote 命令 / 超时断开 | [Wave 2](file:///home/moe/oss-proof/docs/security/curl-lib-audit-wave2.md) |
| **L2-05 / L2-06** | `lib/vauth/gsasl.c:39-59`, `digest_sspi.c:198,568`, `krb5/spnego_sspi.c` | 远端触发 `Gsasl` 含密码会话泄漏；Win32 SSPI 错传 `PCredHandle` 与删除未初始化句柄 | SCRAM 回退 / Windows SSPI 认证 | [Wave 2](file:///home/moe/oss-proof/docs/security/curl-lib-audit-wave2.md) |
| **F-07** | `src/tool_paramhlp.c:170-178` | 有符号整数溢出 UB 与范围读终止失效 | `--variable name[start-end]@file` | [CLI 报告](file:///home/moe/oss-proof/docs/security/curl-cli-memory-audit.md) |
| **F-11–F-15** | `src/tool_operate.c`, `src/tool_getparam.c:1285` | 休眠悬空栈指针 `&etag_first`、Win32 `-T .` 重试双关、`--skip-existing`+`-C`/`etag_save`/`--ech` 泄漏 | 对应 CLI 选项组合 | [CLI 报告](file:///home/moe/oss-proof/docs/security/curl-cli-memory-audit.md) |
| **L1-07/08/10/11** | `ftp.c:1214`, `imap.c:2020`, `socks_sspi.c:484`, `http_chunks.c:247`, `http_aws_sigv4/httpsig.c` | 主动 FTP 枚举回绕挂起、IMAP 漏 `connclose`、SSPI 零句柄清理、错误掩盖 | FTP / IMAP / SOCKS-SSPI / HTTP | [Wave 1](file:///home/moe/oss-proof/docs/security/curl-lib-audit-wave1.md) |
| **L2-07/09/10/11** | `vdns/doh.c:402,490`, `mime.c:2021`, `vssh/vssh.c:158`, `vquic/cf-quiche.c:138,876` | DoH OOM 返 `OK`、`-F` 小缓冲 EOF 挂起与 `mime_size` 溢出、空 `homedir` 泄漏、quiche `SSL*` 泄漏 | DoH / `-F` / SFTP / quiche HTTP/3 | [Wave 2](file:///home/moe/oss-proof/docs/security/curl-lib-audit-wave2.md) |

### Tier 3：libcurl 公共 API 生命周期缺陷 & 形式化验证原语契约加固（非 CLI 单命令直接触发，但 100% 源码真实）

| 编号 | 所在文件与行号 | 缺陷类型 | 影响范围 | 详情出处 |
|---|---|---|---|---|
| **L3-06** | `lib/multi.c:3082-3097`, `lib/conncache.c:207` | `curl_multi_cleanup` 未分离重附 `CONNECT_ONLY` 连接（`DEBUGASSERT` 崩溃 / fd+TLS 泄漏 / 悬空 `attached_multi`）与漏清 `MEV_POLLSET` | libcurl `CURLM` + `CONNECT_ONLY` | [Wave 3](file:///home/moe/oss-proof/docs/security/curl-lib-audit-wave3.md) |
| **L3-07** | `lib/conncache.c:885-922` | `Curl_cpool_upkeep` 断言崩溃 + 共享池未过滤 `CONN_INUSE` 导致跨线程并发 I/O 竞态 | libcurl `curl_easy_upkeep` + `CURL_LOCK_DATA_CONNECT` | [Wave 3](file:///home/moe/oss-proof/docs/security/curl-lib-audit-wave3.md) |
| **L3-12** | `lib/thrdpool.c:124-146,358-386,438` | `QUICK_EXIT` 未唤醒空闲线程、丢唤醒竞态、`Curl_thrdpool_await_idle` 超时倒置 | libcurl 异步 DNS 线程池 | [Wave 3](file:///home/moe/oss-proof/docs/security/curl-lib-audit-wave3.md) |
| **L3-13** | `lib/mprintf.c:551-563,46,683,689` | 位置参数联合体类型混淆 / 32 位未初始化栈读 + `*donep` `INT_MAX` 有符号溢出 UB | libcurl `curl_m*printf` API | [Wave 3](file:///home/moe/oss-proof/docs/security/curl-lib-audit-wave3.md) |
| **L3-14** | `wolfssl.c:2226`, `multi.c:543,311`, `easy.c:1183`, `keylog.c:34-65`, `mbedtls.c:861,1017` | `WC_RNG` 泄漏、悬空 `data->psl`、`wsa_event` 泄漏、`easy_reset` 未分离 `conn`、多线程 `SSLKEYLOGFILE` 竞态、`-DMBEDTLS_DEBUG` UAF | libcurl API / 多线程 / 特定构建 | [Wave 3](file:///home/moe/oss-proof/docs/security/curl-lib-audit-wave3.md) |
| **L3-15** | `x509asn1.c:592`, `curl_addrinfo.c:480`, `cipher_suite.c:553`, `dynbuf.c:72,290`, `ratelimit.c:233,262`, `uint-spbset.c:289`, `apple.c:261` 等 | 严格 C99 越界指针算术/整数溢出 UB、切片边界缺失、原语空指针与回绕契约缺陷 | 形式化验证模型与底层库契约 | [Wave 3](file:///home/moe/oss-proof/docs/security/curl-lib-audit-wave3.md) |

---

## 3. 全库“为何绝大部分核心热路径安全”的共性工程不变量

在全部 237 个文件中，面向不可信网络字节的大多数热路径经逐行审阅均未发现高危内存破坏，其结构性安全依托于 6 条关键不变量：
1. **统一 `dynbuf` 限长与失败自清理机制**：HTTP/1/2/3、DNS、TLS、X.509、命令行解析等绝大部分动态增长均通过 `curlx_dyn_init(&buf, toobig)` 施加硬上限，且 `dyn_nappend()` 失败自动释放底层缓冲。
2. **协议解码状态机与定长 `bufq` 队列隔离**：`http2.c`、`cf-h2-proxy.c`、`cf-ngtcp2.c`、`tool_cb_*.c`、`vtls_spack.c`、`x509asn1.c` 核心解析与传输采用显式长度游标与固定块大小 `bufq`，阻断无界内存膨胀与裸指针越界。
3. **API 入口魔数校验与回调只读锁 (`api.c`)**：`CURL_EAPI_ENTER` / `CURL_MAPI_ENTER` / `CURL_CBAPI_START` 阻断重入销毁与非法句柄传入。
4. **连接过滤器链 (`cfilters.c`) 断链后析构与重试上限 (`cf-setup.c`)**：销毁前清 `cf->next = NULL`、代理重建限 5 次、Happy Eyeballs 并发限 6 条。
5. **证书/选项入口硬上限**：`Curl_setstropt`/`Curl_setblobopt` 统一限 8 MiB，证书链统一限 100 张（`MAX_ALLOWED_CERT_AMOUNT`），`mprintf` 限 128 参数/段。
6. **真缺陷集中分布的薄弱地带**：跨堆域分配器边界（`F-01`）、递归深度未限（`F-02/03`）、隐式回退破坏对象析构序（`L3-01`）、有符号/无符号错误码混用（`L3-03/09`）、状态机异常/取消/复用后残留指针（`L1-01`, `L2-02`, `L3-06/07`）以及平台专属 API 契约细节（`L3-02`, `L3-08`, `F-04/05/08`）。
