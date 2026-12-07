# curl `lib/` 协议层内存安全审计笔记 — 第 1 批（HTTP / 代理 / FTP / 邮件 / 二进制与传统协议）

- **覆盖范围**：`build/upstream/curl/lib/` 第 1 批共 **41 个 `.c` 文件（48,567 LOC）**
  - **P1（HTTP 核心与解析，12 文件 / 17,280 LOC）**：`http.c`, `http1.c`, `http2.c`, `http_chunks.c`, `content_encoding.c`, `dynhds.c`, `headers.c`, `cookie.c`, `altsvc.c`, `hsts.c`, `ws.c`, `parsedate.c`
  - **P2（HTTP 认证、代理与过滤链，13 文件 / 9,974 LOC）**：`http_digest.c`, `http_negotiate.c`, `http_aws_sigv4.c`, `http_httpsig.c`, `http_proxy.c`, `cf-h1-proxy.c`, `cf-h2-proxy.c`, `cf-haproxy.c`, `cf-https-connect.c`, `proxy.c`, `socks.c`, `socks_gssapi.c`, `socks_sspi.c`
  - **P3a（FTP / 邮件与 pingpong，6 文件 / 12,390 LOC）**：`ftp.c`, `ftplistparser.c`, `pingpong.c`, `imap.c`, `pop3.c`, `smtp.c`
  - **P3b（RTSP / Telnet / TFTP / DICT / Gopher / MQTT / FILE / LDAP，10 文件 / 8,923 LOC）**：`rtsp.c`, `telnet.c`, `tftp.c`, `dict.c`, `gopher.c`, `mqtt.c`, `file.c`, `fileinfo.c`, `ldap.c`, `openldap.c`
- **基线版本**：`build/upstream/curl` commit `a5b460f3b7256f208ecdaa696fe5376b6e1f3de6`（`8.23.1-DEV`）
- **方法与边界**：纯静态逐路径分析、具体数据流追踪、调用链前后置条件核对与防御性补丁建议，不含崩溃 PoC 或利用脚本。

---

## 0. 具体数据流与源码调用链追踪（第 1 批重点发现）

### L1-01：`pingpong.c` + `ftp.c` 连接复用期 `pp->sendthis` 堆 UAF 读（T1 远端 + CLI `-Q` 可达）
```text
[源] CLI 多 URL/--next + -Q "-CMD1" -Q "-CMD2" (CMD2 > 64 KiB 或发送报错)；远端 FTP 流水线回 "226...\r\n200...\r\n" 并 TCP rwnd=0 节流
  -> 传输 1 结束: lib/multi.c -> ftp_done() (lib/ftp.c:3763-3764)
       未检查 conn->bits.close，直接调用 ftp_sendquote(data, ftpc, data->set.a.postquote)
  -> 第 1 条命令 CMD1:
       lib/ftp.c:3507     Curl_pp_sendf() -> Curl_pp_vsendf() (lib/pingpong.c:209-222)
                          pp_send() 返回 CURLE_AGAIN -> pp->sendthis = pp->sendbuf.bufr; pp->sendleft > 0
       lib/ftp.c:3510     getftpresponse():
         lib/ftp.c:716-720  Curl_pp_flushsend() 返回 CURLE_OK，但 pp->sendleft 仍 > 0（未 continue 等待 flush 结束）
         lib/ftp.c:722      ftp_readresp() 消费已缓存的 "200 OK\r\n" 并返回 CURLE_OK（此时 pp->sendleft 仍 > 0！）
  -> 第 2 条命令 CMD2:
       lib/ftp.c:3507     Curl_pp_sendf() -> Curl_pp_vsendf() (lib/pingpong.c:181-214):
         [Debug 构建]     pingpong.c:181 DEBUGASSERT(pp->sendleft == 0) 直接中止
         [Release 构建]   pingpong.c:196 curlx_dyn_vaddf(&pp->sendbuf, ...) 超 DYN_PINGPPONG_CMD (64 KiB)
                          -> lib/curlx/dynbuf.c:83 curlx_dyn_free(&pp->sendbuf) 释放 sendbuf.bufr
                          -> pingpong.c:198 return CURLE_TOO_LARGE（未清 pp->sendthis / pp->sendleft！）
                          (或 realloc 搬迁 sendbuf 后 pp_send 在 :214 返回错误，同样遗留悬垂 pp->sendthis)
  -> 返回连接池:
       lib/ftp.c:3764-3766 ftp_done() 返回非 CURLE_OK 但未调用 connclose(data->conn)
       lib/multi.c:607-642, 756 multi_conn_should_close() 不看 ftp_done 返回值，将连接归还空闲池 CPOOL_DO_IDLE
  -> 传输 2 复用该连接 (如 -I ftp://host/ 同目录):
       ftp_perform() -> ftp_statemach() -> ftp_pp_statemachine() (lib/ftp.c:3161):
         if(pp->sendleft) return Curl_pp_flushsend(data, pp);
       -> lib/pingpong.c:391-393 pp_send(pp, data, pp->sendthis + pp->sendsize - pp->sendleft, ...)
                                 // [违规点] 解引用已释放堆内存 pp->sendthis 并发送给远端服务器
```

### L1-02 / L1-03：`openldap.c` 无条件 FD 双重关闭与 `oldap_disconnect` 失败后堆 UAF
```text
[源] CLI curl ldaps://host/... 或 curl --ssl ldap://host/... (USE_OPENLDAP + USE_SSL)
  -> lib/openldap.c:680-704 oldap_connect():
       dupfd = dup(conn->chain.sock); li->dupfd = dupfd;
       ldap_init_fd(dupfd, LDAP_PROTO_TCP, hosturl, &li->ld)
         // OpenLDAP 内部设置 sb->sb_fd = dupfd 并注册 ber_sockbuf_io_tcp 于 sb->sb_iod
  -> lib/openldap.c:563-565 oldap_ssl_connect():
       ber_sockbuf_add_io(sb, &ldapsb_tls, LBER_SBIOD_LEVEL_TRANSPORT, data)
         // 头插 ldapsb_tls，未调用 ber_sockbuf_remove_io(ber_sockbuf_io_tcp) 且未清除 sb->sb_fd
  -> lib/openldap.c:1095    oldap_do(): 再次 ber_sockbuf_add_io(..., data) 堆叠第 2 个 ldapsb_tls 节点
  [路径 A — L1-02 每次关闭必达]
    -> lib/openldap.c:1061  oldap_disconnect(): 再次 ber_sockbuf_add_io(..., data) 堆叠第 3 个节点
    -> lib/openldap.c:1065  ldap_unbind_ext(li->ld, NULL, NULL) -> liblber ber_int_sb_close(sb):
         节点 1..3: ldapsb_tls_close() (openldap.c:455) sclose(li->dupfd); li->dupfd = BAD; return 0
         底层节点:  ber_sockbuf_io_tcp.sbi_close (sb_stream_close) 读取未清空的 sb->sb_fd == 原 dupfd
                   -> 执行 shutdown(dupfd, SHUT_RDWR) + 第二次 close(dupfd)  // [违规点 A] FD 双重关闭
  [路径 B — L1-03 条件性堆 UAF]
    -> lib/openldap.c:1061-1062 若 ber_sockbuf_add_io() OOM，返回 CURLE_FAILED_INIT 未解绑 li->ld
    -> lib/cshutdn.c:107-110 忽略返回值并标 shutdown_handler = TRUE；若 TLS 异步关闭未完成，conn 入队 multi->cshutdn
    -> easy 句柄释放后，Curl_conn_free() -> oldap_conn_dtor() (:604) -> ldap_unbind_ext()
       -> 回调残留节点 ldapsb_tls_{write,close} 解引用 sbiod_pvt (已释放的 Curl_easy *) // [违规点 B] 堆 UAF
```

### L1-04：`cookie.c` `qsort()` 比较器违反严格弱序（T1 远端 `Set-Cookie` + CLI `-b`/`-c` 可达）
```text
[源] CLI -b "" / -b jar / -c jar 接收远端 >= 2 条 Set-Cookie
  [路径 A — 发送请求筛选]
    -> lib/http.c:http_cookies() -> lib/cookie.c:1534 Curl_cookie_getlist():
       qsort(array, matches, sizeof(struct Cookie *), cookie_sort)
    -> lib/cookie.c:1393 cookie_sort(p1, p2):
       return (c2->creationtime > c1->creationtime) ? 1 : -1;
       // [违规点] 当 p1 == p2（或 creationtime 相等）时返回 -1 != 0，违反严格弱序 (ISO C §7.22.5.2 UB)
  [路径 B — 落盘写出]
    -> Curl_flush_cookies() -> lib/cookie.c:1717 cookie_output():
       qsort(array, nvalid, sizeof(struct Cookie *), cookie_sort_ct)
    -> lib/cookie.c:1406 cookie_sort_ct(p1, p2):
       return (c2->creationtime > c1->creationtime) ? 1 : -1;  // [违规点] 同上
```

### L1-05：`http1.c` `start_req()` 对非 NUL 终止切片调用 `strncmp()`
```text
[源] CLI --http2 / --http3 搭配含 '\n' 的 -X 自定义方法
  -> lib/setopt.c:2309    CURLOPT_CUSTOMREQUEST 未拒绝 '\n'
  -> lib/http.c:2745      序列化 HTTP/1.1 请求行 -> lib/request.c:374 写入 bufq
  -> lib/http2.c:2143     Curl_h1_req_parse_read(buf, buflen, ...) -> next_line() -> detect_line()
                          遇第一个 '\n' 切出零拷贝切片 (parser->line, parser->line_len < strlen(custom_method))，不写 NUL
  -> lib/http1.c:146-148  start_req():
       !strncmp(custom_method, parser->line, strlen(custom_method))
       // [违规点] 未校验 strlen(custom_method) <= parser->line_len，越过 line_len 读取 buf 后续/复用块陈旧字节
```

### L1-06：`socks_gssapi.c` 远端代理触发 `gss_ctx_id_t` 泄漏与 `check_gss_err()` 泄漏/死循环
```text
[源] CLI -x socks5://proxy:1080（url.c:388 默认 socks5auth 含 CURLAUTH_GSSAPI），远端代理选 auth_mode = 1
  -> lib/socks.c:1080 -> lib/socks_gssapi.c:567 Curl_SOCKS5_gssapi_negotiate():
       :578 栈局部变量 gss_ctx_id_t gss_context = GSS_C_NO_CONTEXT;
  [路径 A — 上下文泄漏]
    -> :589 socks5_gss_negotiate_enc() 接收代理返回的保护级别 socksreq[0] != 0（1=integrity / 2=confidentiality）
    -> :561 if(socksreq[0] == 0) Curl_gss_delete_sec_context(...)  // FALSE，不释放！
    -> :594 返回 CURLE_OK，栈上 gss_context 丢失泄漏 -> socks.c:1150 报错中止
  [路径 B — 错误路径泄漏与死循环]
    -> 代理发错误 GSS token -> GSS_ERROR(major_status) -> check_gss_err() (lib/socks_gssapi.c:53-96):
       :61 / :78 while(!msg_ctx) 逻辑与 RFC 2744 相反（出错且 msg_ctx==0 时死循环）
       :68-69 / :85-86 curlx_dyn_addn() 失败直接 return 1，跳过 gss_release_buffer(&min_stat, &status_string) 泄漏
```

### L1-07 / L1-08 / L1-10 / L1-11：状态机与句柄生命周期关键路径
- **L1-07（`ftp.c` 主动模式枚举回绕）**：`--ftp-port "[::1]" --no-eprt` 连 IPv4 FTP → `ftp_port_send_command()` (`ftp.c:1214-1285`) 跳过 `EPRT` 与 `PORT`，循环终态 `fcmd == DONE (2)` 存入 `ftpc->count1` 并入 `FTP_PORT` → 远端回非 2xx → `ftp_state_port_resp()` (`:2383-2392`) `fcmd++` 变 `3 != DONE` 递归重入 `ftp_port_send_command()` → `for(; fcmd != DONE; fcmd++)` 从 `3` 绕满 32 位。
- **L1-08（`imap.c` 复用连接断言崩溃）**：`-T` IMAP `APPEND` 完成后进入 `imap_done()` (`imap.c:2032-2040`) → `Curl_pp_sendf("")` 产生 `pp->sendleft == 2` → `imap_block_statemach()` 超时/失败返回 `result` 且未调 `connclose(conn)` → `multi_done()` 回池 → 下一传输复用调 `imap_sendf()` → `pingpong.c:181` 触发 `DEBUGASSERT(pp->sendleft == 0)`。
- **L1-10（`socks_sspi.c` 释放未获取零句柄）**：Win32 SSPI `-x socks5://` → `socks_sspi.c:484-485` `memset(&cred_handle, 0)` / `memset(&sspi_context, 0)` → `socks5_sspi_setup()` 失败跳 `error:` (`:528-529`) 无条件调 `DeleteSecurityContext` / `FreeCredentialsHandle`。
- **L1-11（错误掩盖）**：`http_aws_sigv4.c:542-563`（`sort_headers`/`merge_duplicate_headers` 将 `result` 置为 `CURLE_OK` 后，`:551-562` `if(curlx_dyn_add(...)) goto fail;` 未赋 `result`，返回 `CURLE_OK` + NULL `dynbuf`）；`http_chunks.c:247-251`（`cf-h1-proxy.c:462` `Curl_httpchunk_reset` 保留非 NULL `bufr`，下次 `CHUNK_TRAILER` 判 `if(tr)` 误把空 trailer 当 header 送入 `Curl_verify_header`）。

---

## 1. 第 1 批核心发现汇总表（已源码交叉核对）

| ID | 严重级别 | 文件与行号 | 问题类型 | `curl` CLI 可达？ | 摘要 |
| --- | --- | --- | --- | --- | --- |
| **L1-01** | **High** | `lib/pingpong.c:181-215, 391-393` + `lib/ftp.c:716-722, 3507-3511, 3763-3766` | **堆 UAF 读（堆信息泄露至远端） / `DEBUGASSERT` 崩溃** | **是**（多 URL/`--next` + `-Q "-..."` + 远端 FTP 流水线 `226`+`200` 及 TCP `rwnd` 节流） | `getftpresponse()` 在 `pp->sendleft > 0` 时未等 flush 完成即读取缓存回复，令 `ftp_sendquote()` 二次进入 `Curl_pp_vsendf()`，若超 64 KiB 或发送报错则释放/重分配 `sendbuf` 却不清除 `pp->sendthis`/`pp->sendleft`；且 `ftp_done()` 失败不调 `connclose()`，连接放回连接池后下一次请求 `Curl_pp_flushsend()` 读取已释放堆内存发往远端。 |
| **L1-02** | **High** | `lib/openldap.c:447-462, 563-565, 697-704, 1060-1066` | **无条件 FD 双重关闭 + 共享 socket 提前 `shutdown()`** | **是**（所有 `curl ldaps://...` 或 `curl --ssl ldap://...`） | `oldap_ssl_connect()` 向 `sb->sb_iod` 头插 `ldapsb_tls` 却未移除 `ber_sockbuf_io_tcp` 也未清空 `sb->sb_fd`；`ldap_unbind_ext()` 调用 `ber_int_sb_close()` 先由 `ldapsb_tls_close()` `sclose(dupfd)`，随后 `sb_stream_close()` 对同一个 `dupfd` 再次执行 `shutdown(SHUT_RDWR)` 与 `close()`（多线程下可误关其他线程新分配的 FD）。 |
| **L1-03** | **Medium-High** | `lib/openldap.c:564, 598-608, 1060-1066, 1095` | **重复堆叠 `ldapsb_tls` 描述符 + `oldap_disconnect` 失败后堆 UAF** | 条件触发（`ber_sockbuf_add_io` OOM + 异步 TLS 关闭 + 销毁 easy 句柄） | 单次 LDAPS 传输 3 次调用 `ber_sockbuf_add_io()` 均未移除旧节点，残留 `sbiod_pvt = easy`；若 `oldap_disconnect()` 在 `:1062` 早返未 `ldap_unbind_ext`，连接随后在 `oldap_conn_dtor()` 解绑时通过已释放的 `Curl_easy *` 触发堆 UAF。 |
| **L1-04** | **High（ISO C UB）** | `lib/cookie.c:1393, 1406` | **`qsort()` 比较器违反严格弱序（自比较返回 `-1`，可致 `qsort` 越界）** | **是**（`-b`/`-c` 接收 `>= 2` 个 `Set-Cookie`） | `cookie_sort()` 与 `cookie_sort_ct()` 在 `c1->creationtime == c2->creationtime`（含 `p1 == p2` 自比较）时返回 `-1` 而非 `0`，违反 ISO C §7.22.5.2，Hoare 分区 `qsort` 实现可能越界。 |
| **L1-05** | **Medium-High** | `lib/http1.c:146-149, 166` | **非 NUL 终止切片 `strncmp` 越界/陈旧字节读 + `hv_len` 差 1** | CLI 配置触发（`--http2`/`--http3` + `-X` 含 `\n`） | `start_req()` 在未保证 `strlen(custom_method) <= parser->line_len` 的情况下对零拷贝未终止切片 `parser->line` 调用 `strncmp()`，可越过 `line_len` 读复用 `bufq` 残留数据或块尾；且第 166 行 `hv_len = parser->line_len - i` 多计 1 字节。 |
| **L1-06** | **Medium-High** | `lib/socks_gssapi.c:61-91, 560-564, 578-594` | **远端代理触发 `gss_ctx_id_t` 安全上下文泄漏 + `check_gss_err()` 泄漏与死循环** | **是**（`curl -x socks5://...`，默认开启 `CURLAUTH_GSSAPI`） | (a) 代理返回任意非零加密级别（`socksreq[0] != 0`，RFC 1961 常态）时不释放栈局部 `gss_context` 直接泄漏；(b) `check_gss_err()` 在 `curlx_dyn_addn` 失败时泄漏 `status_string`，且 `while(!msg_ctx)` 与 RFC 2744 相反，失败时死循环；(c) `int gss_enc` 拷贝 1 字节在大端架构读到 `0x00`，且第 432 行 `gss_w_token.length` 截断至 `unsigned short` 未判 `> 0xffff`。 |
| **L1-07** | **Medium** | `lib/ftp.c:1214-1285, 2377-2398` | **枚举回绕 UB / `2^32` 次循环 CPU 挂起** | **是**（`--ftp-port "[::1]" --no-eprt` 连 IPv4 FTP + 远端非 2xx） | `ftp_port_send_command()` 未发送命令却存 `count1 = DONE (2)` 进入 `FTP_PORT`；收到错误回复后 `fcmd++` 变为 `3` 跳过 `fcmd == DONE`，重入 `for(; fcmd != DONE; fcmd++)` 从 `3` 绕满 32 位整数。 |
| **L1-08** | **Medium** | `lib/imap.c:2020-2043` | **`imap_done()` 失败缺 `connclose()` 致 `DEBUGASSERT(pp->sendleft == 0)` 崩溃/错乱连接复用** | **是**（`-T` IMAP `APPEND` + `--next` 复用连接） | `APPEND_FINAL` 发送/超时或 `FETCH_FINAL` 失败未标关闭连接，连接回池后带 `pp->sendleft > 0` 被下次传输复用触发 `Curl_pp_vsendf()` 断言崩溃或协议错乱。 |
| **L1-09** | **Medium（libcurl API）** | `lib/telnet.c:871, 881, 988-1015` | **回调重入 `CURLOPT_TELNETOPTIONS` 导致堆 UAF 读** | 否（libcurl 回调重入 `setopt`） | `check_telnet_options()` 借用 `data->set.a.telnet_options` 内部指针给 `tn->subopt_ttype`/`subopt_xdisploc`；回调中重设选项会释放原 `Curl_frzn_strs`，随后远端 `IAC SB TTYPE/XDISPLOC` 触发堆 UAF 并将堆内容发给远端。另 `:1442` 未判 `data->state.in == NULL` 即 `fileno()`，`:1514` 未校验 `READFUNCTION` 返回值 `<= 4096`。 |
| **L1-10** | **Medium（Win32 SSPI）** | `lib/socks_sspi.c:484-496, 508, 525-532` | **对未获取的零化 SSPI 句柄调用释放 + `!UNICODE` 未判空 `sUserName`** | **是**（Win32 SSPI `-x socks5://...` 失败路径） | `error:` 对未获取且未 `SecInvalidateHandle` 的全零句柄无条件调 `DeleteSecurityContext` / `FreeCredentialsHandle`；第 508 行 `!UNICODE` 下 `curlx_strdup(names.sUserName)` 未判空。 |
| **L1-11** | **Medium（错误掩盖/状态机）** | `lib/http_chunks.c:247, 251`、`lib/http_aws_sigv4.c:542-567, 815-824, 1181`、`lib/http_httpsig.c:650-660` | **Chunker 复用误判 trailer / OOM 误返回 `CURLE_OK` 与 NULL 格式化 `"(nil)"`** | **是**（HTTP/1.1 代理 407 重试；`--aws-sigv4` + `-L` 重定向 `?=bar` 或 OOM；`--httpsig-*` OOM） | `CHUNK_TRAILER` 查 `dyn_ptr` 而非 `dyn_len` 导致复用 chunker 时把无 trailer 响应误报失败；`http_aws_sigv4.c` 与 `http_httpsig.c` 多处 `goto fail` 未设 `result` 误返 `CURLE_OK`，空 query key 输出 `"(nil)=bar"`（幸好 `mprintf.c:985` 防止 NULL 崩溃）。 |
| **L1-12** | **Low（条件/辅助缺陷）** | `lib/http2.c:731-732`, `lib/smtp.c:1732-1760, 1956`, `lib/file.c:361-363, 415`, `lib/ldap.c:634-636`, `lib/openldap.c:715-717, 879` | **孤儿流项 / 缺 `connclose()` 与小泄漏 / 不配对 `ulbuf_release` / Debug 宏空指针解引用** | 部分（`file.c`, `smtp.c`, `DEBUG_LDAP`/`CURL_OPENLDAP_DEBUG` 宏构建） | `h2_duphandle()` 向 `UINT32_MAX` 插孤儿 `h2_stream_ctx`；`smtp_done()` 忽略 `premature` 且错误缺 `connclose()`，`smtp_easy_dtor()` 漏释 `custom`；`file_upload()` 借用失败仍调 `Curl_multi_xfer_ulbuf_release`；`DEBUG_LDAP`/`CURL_OPENLDAP_DEBUG` 宏构建未判 `getenv()==NULL` 直接崩溃；`openldap.c:879` `ber_bvfree` 后未置空 `servercred`。 |

---

## 2. 按协议组与模块逐路径审计详情（41 / 41 文件）

### 组 P1：HTTP 核心与解析（12 文件，17,280 LOC）

1. **`lib/http.c`（4,985 LOC）— 主体安全（记录 5 项次级 hygiene）**
   - **路径与边界**：所有 `http(s)://`/`ws(s)://`/HTTP 代理的请求构建、状态行与响应头解析（`http_rw_hd` / `http_parse_headers`）、101 协议升级、重定向（`Curl_http_follow`）。
   - **为何无远程内存破坏 Bug**：`data->state.headerb` 受 `CURL_MAX_HTTP_HEADER`（100 KiB）硬限制，请求缓冲受 `DYN_HTTP_REQUEST`（1 MiB）限制；`Curl_bump_headersize()` 限制单响应 300 KiB、总计 6 MiB 防止无符号回绕；`Curl_verify_header()` 拒绝 NUL 与裸 CR；`http_rw_hd()` 在调 `http_on_response()` 前先拷贝末行到栈 `last_header` 并重置 `headerb` 避免升级重入别名；1xx 与双 101 升级路径全部受控。
   - **次级加固项**：(1) `:1956` 对未闭合 `[` 自定义 `Host:` 的 `memmove` 少移 1 字节未带 NUL（仍 NUL 终止，无越界）；(2) `:3701` `hdlen - 2` 应防 `hdlen < 2` 下溢；(3) `:3378` `date - current` 隐含假设系统时钟 `current >= 0`；(4) `:4603, 4724, 4891` `Curl_dynhds_init(..., 0)` 与 `:4909` `Curl_http_resp_free` 递归改迭代；(5) `request.c:146, 174` 应在 `Curl_req_hard_reset`/`Curl_req_free` 补 `curlx_safefree(req->location)`。

2. **`lib/http1.c`（350 LOC）— 发现 L1-05**
   - **路径与边界**：将 curl 自身拼出的 HTTP/1.1 请求解析为 `struct httpreq` 供 H2/H3 转换（非远端响应解析器）。
   - **安全不变量**：`target` 拷贝进栈 `tmp[8192]` 前检查 `target_len >= sizeof(tmp)`；`scratch` `dynbuf` 受 `DYN_HTTP_REQUEST` 限制。
   - **确认缺陷（L1-05）**：`start_req()`（`:146-149`）对非 NUL 终止零拷贝切片 `parser->line` 直接执行 `strncmp(custom_method, parser->line, strlen(custom_method))` 而未校验 `strlen(custom_method) <= parser->line_len`，`-X` 含 `\n` 时触发越界/残留读；`:166` `hv_len = parser->line_len - i` 多计 1 字节。修复：校验 `cm_len < parser->line_len && parser->line[cm_len] == ' '` 后 `memcmp`。

3. **`lib/http2.c`（3,021 LOC）— 发现 L1-12（仅 libcurl `PUSHFUNCTION`，CLI 不可达）**
   - **路径与边界**：ALPN `h2` / `--http2*`，所有远端 H2 帧经 `nghttp2_session_mem_recv()` 进入 `on_header`/`on_data_chunk_recv`/`on_stream_frame`。
   - **为何 CLI 远端路径无内存 Bug**：流/连接缓冲池有明确上限（10 MiB 窗口、`scratch` 100 KiB、`resp_trailers` 5000 条/1 MiB、`dbuf` 64 KiB、`push_headers <= 2000`）；`http2_data_done()` 在释放 `stream` 前先清 `nghttp2` `stream_user_data`；`cf_h2_get_stream_xfer()` 同时校验 `stream->mid != UINT32_MAX` 与 `data->id == stream->xfer_id` 杜绝 `mid` 复用 UAF；`Curl_nghttp2_fr_print()` 严格截断 GOAWAY 数据。
   - **确认缺陷**：`h2_duphandle()`（`:731-732`）在 `second->mid` 仍为 `UINT32_MAX` 时提前调 `http2_data_setup()` 留下孤儿流项（删除该两行即可）。

4. **`lib/http_chunks.c`（693 LOC）— 发现 L1-11（协议状态机错乱，无内存破坏）**
   - **为何无内存 Bug**：`hexbuffer[18]` 严检 `hexindex >= CHUNK_MAXNUM_LEN`；`curlx_str_hex` 限 `CURL_OFF_T_MAX`；`piece = CURLMIN(blen, datasize)` 防下溢；`ch->trailer` 上限 `DYN_H1_TRAILER`（4096 B）且经 `Curl_verify_header()` 与 `Curl_bump_headersize()` 校验。
   - **确认缺陷**：`CHUNK_TRAILER`（`:247, 251`）判 `tr != NULL` 而非 `curlx_dyn_len(&ch->trailer) > 0`，经 `Curl_httpchunk_reset()` 复用 chunker 后在无 trailer 的 chunked 响应上误报 `CURLE_WEIRD_SERVER_REPLY`。

5. **`lib/content_encoding.c`（943 LOC）— 安全**
   - **为何无内存 Bug**：每级解码器固定 16 KiB 输出缓冲；`MAX_ENCODE_STACK = 5` 限制叠层与递归深度；`CURL_CW_FLAG_BLOWUP` 自动挂载暂停缓冲（64 MiB）且每 1 MiB 检查超时防压缩炸弹；`exit_zlib`/`br`/`zds` 状态枚举防止双重销毁；`find_unencode_writer()` 依赖 `ncasecompare` 遇 NUL 即停不会越界读 `ce->name[len]`。*(注：`:242` `inflateReset2` 失败分支过时注释可删，实际不可达。)*

6. **`lib/dynhds.c`（485 LOC）— 安全**
   - **为何无内存 Bug**：`uint32_t` 长度采用减法防溢出比较；`entry_new()` 显式校验 `SIZE_MAX - namelen - valuelen < sizeof(*e) + 2` 后单块分配；扩容上限锚定 `max_entries`；失败自动回滚。*(hygiene：`:465` 改 `curlx_calloc(dynhds->hds_len, sizeof(nghttp2_nv))`。)*

7. **`lib/headers.c`（513 LOC）— 安全**
   - **为何无内存 Bug**：硬上限 `MAX_HTTP_RESP_HEADER_COUNT = 5000`；单头受 100 KiB 限制；单块分配 `Curl_header_store`；`namevalue()` 严格以 `end > header` 限界；`nextheader_compare()` 严格满足全序。*(hygiene：`:348` 前补 `if(!hlen) return ...`。)*

8. **`lib/cookie.c`（1,859 LOC）— 发现 L1-04**
   - **为何解析层无溢出**：`Set-Cookie:` 受 `MAX_COOKIE_LINE (5000)`、`MAX_NAME (4096)`、`MAX_DATE_LENGTH (80)`、`MAX_SET_COOKIE_AMOUNT (50)`、`MAX_COOKIE_SEND_AMOUNT (150)` 严格约束；`is_public_suffix()` 与 `host_is_ipnum()` 栈拷贝均有长度前置检查。
   - **确认缺陷（L1-04）**：`cookie_sort()`（`:1393`）与 `cookie_sort_ct()`（`:1406`）在 `creationtime` 相等（含自比较）时返回 `-1` 而非 `0`，构成 `qsort()` ISO C UB。修复：相等时返回 `0`。

9. **`lib/altsvc.c`（801 LOC）& 10. `lib/hsts.c`（683 LOC）— 安全**
   - **为何无内存 Bug**：行长 4095、主机名 2048、日期 17（拷贝入 `dbuf[18]`）、总条目硬上限（Alt-Svc 5000 / HSTS 10000，超限 FIFO 淘汰）、最大有效期 2 年；单块分配与原子临时文件写入均正确清理；`hsts_check()` 尾部匹配严格校验 `ntail < hlen`。*(hygiene：时钟 `< 0` 防护。)*

11. **`lib/ws.c`（2,242 LOC）— CLI 路径安全**
    - **为何无内存 Bug**：RFC 6455 帧头 `head[10]` 与控制帧 125 字节上限严格校验；拒绝服务端掩码帧与最高位为 1 的 64 位长度（防 `<< 56` 有符号溢出）；`ws_auto_pong()` 拷贝前双重校验 `payload_len <= 125` 与剩余长度；掩码异或经 `memcpy` 到 `uint64_t` 无未对齐/严格别名 UB；`struct websocket` 托管于连接元数据析构函数。*(仅 libcurl `CONNECT_ONLY` 回调内调 `curl_ws_recv()` 存在 `data->conn == NULL` 边缘路径，CLI 不可达。)*

12. **`lib/parsedate.c`（705 LOC）— 安全**
    - **为何无内存 Bug**：纯无状态栈解析器，零堆分配；最多 6 段、单词上限 10 字节、数字上限 8 位；所有指针递增均短路判 NUL；`ISALPHA` 为纯 ASCII 范围判断，保证 `daysuffix[0..6]`、`tzone[0..25]`、`cumulative_days[0..11]` 永不越界；64 位日历算术无溢出。

---

### 组 P2：HTTP 认证、代理与连接过滤链（13 文件，9,974 LOC）

13. **`lib/http_digest.c`（179 LOC）— 安全**
    - **为何无内存 Bug**：`checkprefix("Digest", header)` 短路保证 `header[6]` 在界内；`digest_flush_stale()` 正确维护 `peer`/`creds` 引用计数并在换源时清理旧字段；代理路径经调用方保证 `http_proxy.peer != NULL`。

14. **`lib/http_negotiate.c`（295 LOC）— 主体安全（1 项潜在防御加固）**
    - **为何无内存 Bug**：调用方保证 `"Negotiate"` 前缀；`neg_ctx` 托管于连接元数据；Schannel `sslContext` 借用指针在底层释放前必先置空。
    - **加固项**：`:129-137` 若未来有 TLS 后端在 `Curl_ssl_get_channel_binding()` 部分填充后报错，应补 `curlx_dyn_free(&neg_ctx->channel_binding_data)`（当前 OpenSSL 实现无泄漏）。

15. **`lib/http_aws_sigv4.c`（1,282 LOC）— 发现 L1-11（错误掩盖与 NULL 格式化，非崩溃）**
    - **为何无缓冲区溢出**：`MAX_SIGV4_LEN = 64`、`MAX_QUERY_COMPONENTS = 128` 与 100 KiB `dynbuf` 上限保护所有栈与堆缓冲；`trim_headers()` 原地压缩满足 `store <= value`。
    - **确认缺陷**：`make_headers()`（`:551-563`）与 `sign_and_set_auth_headers()`（`:1181`）在失败 `goto fail` 前未重新赋值 `result`，误返 `CURLE_OK`；`canon_query()` 空 key（如重定向到 `?=bar`）将 `NULL` 传入 `curlx_dyn_addf` 输出 `"(nil)=bar"`。

16. **`lib/http_httpsig.c`（686 LOC）— 发现 L1-11（错误掩盖与尾空白逻辑）**
    - **为何无内存 Bug**：十六进制密钥解码限制 `<= 8 MiB` 且逐字节验 `ISXDIGIT`；6 个 `dynbuf` 全限 100 KiB；组件数组限 16；退出前 `curlx_memzero` 清零密钥与原始签名。
    - **确认缺陷**：`:659` `if(!auth_headers) goto fail;` 漏设 `result = CURLE_OUT_OF_MEMORY`；`:395` 遇尾空白未更新 `p = p2`。

17. **`lib/http_proxy.c`（684 LOC）— 安全**
    - **为何无内存 Bug**：IPv6 冒号转义精确按 `hlen * 3 + 1` 分配；`!strncmp(..., "?1", 2)` 短路护 `[2]`；`CF_TYPE_SETUP` 过滤器建连后自动移除并解绑引用计数 `peer`/`tunnel_peer`。

18. **`lib/cf-h1-proxy.c`（988 LOC）— 主体安全（死代码隐患）**
    - **为何无内存 Bug**：`rcvbuf` 限 16 KiB、`request_data` 限 1 MiB、`Content-Length` 经 `curlx_str_numblanks` 防负/溢出；隧道建立后 `cf_tunnel_free()` 置空 `pctx->ts`，后续回调均判空。
    - **隐患**：死代码 `tunnel_init()`（`:124-147`）遗留未初始化的 `ts->dest = NULL`，且 `PROTOPT_NOTCPPROXY` 检查被 `Curl_cf_h1_proxy_insert_after()` 绕过，建议移入插入函数并删除 `tunnel_init()`。

19. **`lib/cf-h2-proxy.c`（1,518 LOC）— 主体安全（1 项解引用序瑕疵）**
    - **为何无内存 Bug**：`inbufq`/`tunnel.recvbuf` 限 10 MiB、`tunnel.sendbuf` 限 128 KiB；407 重试 `tunnel_stream_reset()` 拒绝旧流残余帧；`CF_DATA_SAVE`/`RESTORE` 完整配对；日志 `curl_mvsnprintf` 返回 `<= 254`。
    - **瑕疵**：`cf_h2_proxy_is_alive()`（`:1407-1408`）先 `CF_DATA_SAVE` 解引用 `cf->ctx` 再判 `if(ctx)`，应调换顺序。

20. **`lib/cf-haproxy.c`（240 LOC）— 安全**
    - **为何无内存 Bug**：不解析任何远端数据；输出 `dynbuf` 限 2048 B；建连后自动销毁。

21. **`lib/cf-https-connect.c`（829 LOC）— 主体安全（潜在 shutdown 挂起）**
    - **为何无内存 Bug**：固定 2 槽 `ballers[2]`；HTTPS-RR ALPN 经白名单 `switch` 过滤；胜出方合并后 `CF_TYPE_SETUP` 自动释放败者链。
    - **瑕疵**：`cf_hc_shutdown()`（`:606-620`）跳过未启动/已失败 baller 时未置 `b->shutdown = TRUE`（当前被 `cshutdn.c:123` 掩盖）。

22. **`lib/proxy.c`（692 LOC）— 安全**
    - **为何无内存 Bug**：IPv4/IPv6 CIDR 掩码移位严格处于 `[1..31]` / `[1..7]` 且 `bytes < 16`；`checkip[128]` 与 `name_buf[20]` 均有长度校验；HTTP→SOCKS 代理结构体所有权转移后 `memset` 清零杜绝双重解绑。

23. **`lib/socks.c`（1,446 LOC）— 内存安全（存在 7 字节回包协议失步）**
    - **为何无内存 Bug**：所有用户名/密码/主机名严格限制 `<= 255` 字节；1 KiB `iobuf` 容纳全部 7–262 字节回包；`lookup[*sx_code]` 经无符号 `< 9` 保护；错误与析构统一解绑 `peer`/`dest`/`creds`。
    - **非内存缺陷**：`socks5_recv_resp1()`（`:934`）要求至少 8 字节，若代理返回合法 RFC 1928 的 7 字节回复（`ATYP=3, LEN=0`）会多吞 1 字节隧道首包导致流失步或超时。

24. **`lib/socks_gssapi.c`（601 LOC）— 发现 L1-06**
    - **为何无越界破坏**：远端 16 位令牌长度限制在 `[1, 65535]`，解密保护级别严格校验 `length == 1` 后写入 `socksreq[4]`。
    - **确认缺陷（L1-06）**：`socksreq[0] != 0` 时泄漏局部 `gss_context`；`check_gss_err()` `dyn_addn` 失败泄漏 `status_string` 且 `while(!msg_ctx)` 反向死循环；`int gss_enc` 大端截断缺陷及 `:432` 未验 `length > 0xffff`。

25. **`lib/socks_sspi.c`（534 LOC）— 发现 L1-10**
    - **为何无越界破坏**：令牌上限 64 KiB、`etbuf_size <= 0xffff`、解密保护级别验 `cbBuffer == 1`，成功路径正确释放 SSPI 上下文。
    - **确认缺陷（L1-10）**：失败 `error:` 路径对零化未获取的 SSPI 句柄调用 `DeleteSecurityContext`/`FreeCredentialsHandle`；`:508` `!UNICODE` 路径未对 `names.sUserName` 判空。

---

### 组 P3a：FTP、目录解析、Pingpong 与邮件协议（6 文件，12,390 LOC）

26. **`lib/pingpong.c`（428 LOC）— 发现 L1-01（核心根因）**
    - **为何接收路径安全**：收发 `dynbuf` 硬限 64 KiB（`DYN_PINGPPONG_CMD`）；拒绝响应中内嵌 NUL 字节；`Curl_pp_disconnect()` 幂等清零。
    - **确认缺陷（L1-01）**：`Curl_pp_vsendf()` 仅用 `DEBUGASSERT` 检查 `pp->sendleft == 0`，且错误早返（`:198, 203, 214`）不清空 `pp->sendthis`/`pp->sendleft`，当 `ftp.c` 违约重入时产生堆 UAF 悬垂指针。

27. **`lib/ftp.c`（4,770 LOC）— 发现 L1-01（高危堆 UAF 读）与 L1-07（枚举回绕）**
    - **为何其余解析安全**：目录深度上限 1000、`PWD` 上限 1000 B、`PASV`/`EPSV`/`SIZE`/`MDTM` 均在 NUL 终止缓冲内短路读取；`resume_from` 不可能为 `CURL_OFF_T_MIN`；`ftp_port_parse_string` 与 `target` 缓冲区长度严格受控。
    - **确认缺陷**：**L1-01**（`getftpresponse` 未等 flush + `ftp_done` 失败未 `connclose()` → 连接复用后 `Curl_pp_flushsend()` 将已释放堆字节发给远端 FTP 服务器）、**L1-07**（主动模式 `PORT`/`EPRT` 枚举 `fcmd` 回绕挂起）；另 `:652` 先取 `&ftpc->pp` 再判 `!ftpc`，`:3327` 忽略 `ftp_state_pwd()` 错误码。

28. **`lib/ftplistparser.c`（1,119 LOC）— 安全（仅 libcurl `CURLOPT_WILDCARDMATCH`，Release CLI 不可达）**
    - **为何无内存 Bug**：单行上限 10,000 B、总条目上限 100,000；所有子状态保持 `item_offset + item_length == dyn_len` 不变量；`mem[10] = 0` 与 `mem[offset + len - 4] = 0` 经状态转移前置保证绝不下溢或越界；`offsets` 无跨行脏偏移。

29. **`lib/imap.c`（2,331 LOC）— 发现 L1-08**
    - **为何解析与字面量安全**：`FETCH`/`LIST` 字面量溢出处理正确清零 `nfinal`、钳制 `chunk` 并校验 `CURL_OFF_T_MAX - size < len`；`imap_atom` 限 2000 B；`STARTTLS` 禁止 `pp->overflow` 流水线注入。
    - **确认缺陷（L1-08）**：`imap_done()`（`:2020-2043`）在 `APPEND_FINAL`/`FETCH_FINAL` 失败时不调 `connclose(conn)`，遗留 `pp->sendleft > 0` 进入连接池触发断言崩溃或状态错乱；另 `:937` `APPEND` 空 `flags` 吞掉 OOM。

30. **`lib/pop3.c`（1,720 LOC）— 内存安全（1 项远端 EOB 挂起逻辑缺陷）**
    - **为何无内存 Bug**：`APOP` 时间戳严限 `pp->nfinal` 内提取；MD5 始终调用 `Curl_MD5_final()` 释放上下文；`pop3_write()` `last <= i < nread` 且 `eob <= 5 == POP3_EOB_LEN` 永不越界。
    - **非内存缺陷**：`pop3_write()`（`:1094-1192`）仅在循环结束后检查 `eob == 5`，若服务器同包在 `\r\n.\r\n` 后多发字节会错过 EOB 挂起至超时。

31. **`lib/smtp.c`（2,022 LOC）— 发现 L1-12**
    - **为何发送/解析安全**：`cr_eob_read()` 保持 `n_eob ∈ [0..2]` 并验 `infilesize == CURL_OFF_T_MAX`；`smtp_parse_address()` 拒绝 `\r`/`\n` 防命令注入；`smtp_endofresp()` 先验 `len >= 4`。
    - **确认缺陷（L1-12）**：`smtp_done()`（`:1732, 1742-1760`）忽略 `premature` 且 `SMTP_POSTDATA` 失败缺 `connclose()`；`smtp_easy_dtor()`（`:1956`）漏释放 `smtp->custom`。

---

### 组 P3b：RTSP / Telnet / TFTP / DICT / Gopher / MQTT / FILE / LDAP（10 文件，8,923 LOC）

32. **`lib/rtsp.c`（1,080 LOC）— 安全**
    - **为何无内存 Bug**：RTP 帧长 `4..65539 <= MAX_RTP_BUFFERSIZE (1 MB)`；0 字节负载在 `RTP_PARSE_LEN` 直派发防 `needed` 下溢；通道位图 `rtp_channel_mask[32]` 索引严格 `[0..31]` 与 `[0..7]`；`skip_len <= *pconsumed` 成立；`pick_method()` 严检枚举范围。

33. **`lib/telnet.c`（1,586 LOC）— 发现 L1-09（仅 libcurl API，CLI 不可达）**
    - **为何远端报文解析安全**：逐字节 `unsigned char` 索引 256 项状态表；`CURL_SB_ACCUM` 限 512 B 且 `CURL_TS_SE` 保证 `subpointer - 2` 不下溢；`suboption()` 栈 `temp[2048]` 严格验余量；`printsub()` 全分支有长度前置检查。
    - **确认缺陷（L1-09）**：`check_telnet_options()` 借用 `CURLOPT_TELNETOPTIONS` 内部指针，回调重入 `setopt` 可致远端触发堆 UAF；另 `telnet_do` 缺 `CURL_CBAPI` 保护、未验 `READFUNCTION` 返回 `<= 4096` 与 `data->state.in != NULL`。

34. **`lib/tftp.c`（1,364 LOC）— 安全**
    - **为何无内存 Bug**：`rpacket`/`spacket` 按 `max(requested_blksize, 512) + 4` 分配，OACK 解析严格保证 `8 <= blksize <= requested_blksize` 绝不越界写；`rbytes < 4` 先拒绝；`tftp_option_get()` 用 `memchr` 验双 NUL；`ERROR` 文本先验 NUL 终止；禁用连接复用。

35. **`lib/dict.c`（326 LOC）& 36. `lib/gopher.c`（244 LOC）— 安全**
    - **为何无内存 Bug**：均不解析远端响应（全委托 `transfer.c`）；URL 路径经 `REJECT_CTRL`/`REJECT_ZERO` + `memchr` 拒绝 CRLF 注入；`dict` 词转义 `dynbuf` 限 10,000 B；`gopher` `newp += 2` 先验 `strlen > 2`；所有堆分配单出口清理。

37. **`lib/mqtt.c`（1,091 LOC）— 安全**
    - **为何无内存 Bug**：变长剩余长度严格限制 `<= 4` 字节（`<= 0xFFFFFFF`）且 `pkt_hd[4]` 绝不越界；控制包先验精确 `remaining_length`（CONNACK=2、SUBACK=3）；PUBLISH 流式读入 4 KiB 栈缓冲且 `npacket -= nread` 不下溢；发包长度全有溢出检验，凭据释放前 `curlx_memzero` 清零；禁用连接复用。

38. **`lib/file.c`（773 LOC）— 发现 L1-12（低危）**
    - **为何路径与范围读写安全**：无网络输入；拒绝路径内嵌 NUL；`resume_from` 由 `setopt.c`/`curl_range.c` 限制 `>= -CURL_OFF_T_MAX` 永不为 `CURL_OFF_T_MIN`；读循环严格按 `xfer_blen - 1` 留 NUL 位。
    - **确认缺陷（L1-12）**：`file_upload()`（`:361-363, 415`）在 `Curl_multi_xfer_ulbuf_borrow` 失败时仍跳 `out:` 调用 `Curl_multi_xfer_ulbuf_release(data, NULL)`，错误清除 `xfer_ulbuf_borrowed` 标志（`!data->multi` 时解引用 NULL）。

39. **`lib/fileinfo.c`（44 LOC）— 安全**
    - **为何无内存 Bug**：仅由 `ftplistparser.c` 调用，分配后紧接 `curlx_dyn_init()`，销毁先判 `!finfo`。

40. **`lib/ldap.c`（1,006 LOC）— 默认构建安全（发现 L1-12 仅 `-DDEBUG_LDAP`）**
    - **为何默认构建无内存 Bug**：BER 解码由底层 SDK 负责；LDIF 格式化先判长度且拒绝非打印属性名；全部 SDK 对象（`ber`/`ldapmsg`/`ludp`/`server`/`dn`/`attribute`/`vals`）在所有分支成对释放。
    - **确认缺陷**：`-DDEBUG_LDAP` 构建下 `CURL_TRACE` 未设置时 `:636` 传 `NULL` 给 `curlx_str_number()` 崩溃。

41. **`lib/openldap.c`（1,409 LOC）— 发现 L1-02（高危双关 FD）、L1-03（堆 UAF）、L1-12（调试空指针与悬垂 `servercred`）**
    - **为何 BER 解析部分安全**：`LBER_SB_OPT_SET_MAX_INCOMING` 限制 256 KiB；自动排空非请求通知；`bv_val`/`bv_len` 不假设 NUL 终止；错误分支正确释放 `bvals`/`ber`/`msg`。
    - **确认缺陷**：**L1-02**（所有 `ldaps://` / STARTTLS `ldap://` 必触发 `dupfd` 双重关闭及共享 socket 提前 `shutdown(SHUT_RDWR)`）、**L1-03**（重复叠装 `ldapsb_tls` 且 `oldap_disconnect` 失败后在 `oldap_conn_dtor` 对已释放 `Curl_easy *` 堆 UAF）、**L1-12**（`CURL_OPENLDAP_DEBUG` 宏构建空指针崩溃，以及 `:879` `ber_bvfree(li->servercred)` 后未置 `NULL`）。
