# curl `lib/` 全路径内存安全审计笔记 — Wave 3（TLS 后端 / 核心引擎 / 连接过滤器 / 基础库与 `curlx`）

- **审计对象**：`build/upstream/curl/lib/` 第三批（收尾批次），覆盖 **4 大子系统、102 个 `.c` 文件**（~63,350 LOC）：
  - **Batch P7a — TLS 核心与 OpenSSL**（9 文件）：`vtls/{vtls,vtls_config,vtls_scache,vtls_spack,x509asn1,hostcheck,cipher_suite,keylog,openssl}.c`
  - **Batch P7b — 其余 TLS 后端**（7 文件）：`vtls/{gtls,mbedtls,wolfssl,rustls,schannel,schannel_verify,apple}.c`
  - **Batch P9a — 核心引擎与连接过滤器**（23 文件）：`multi.c`, `multi_ev.c`, `multi_ntfy.c`, `easy.c`, `easygetopt.c`, `easyoptions.c`, `setopt.c`, `getinfo.c`, `connect.c`, `conncache.c`, `cfilters.c`, `cshutdn.c`, `cf-ip-happy.c`, `cf-recvbuf.c`, `cf-setup.c`, `cf-socket.c`, `protocol.c`, `peer.c`, `progress.c`, `curl_share.c`, `select.c`, `socketpair.c`, `mprintf.c`
  - **Batch P9b — 基础原语、数据结构、加密、线程池与 `curlx`**（63 文件）：`lib/` 其余 44 个支撑文件 + `lib/curlx/` 全部 19 个文件
- **基线版本**：git commit `a5b460f3b7256f208ecdaa696fe5376b6e1f3de6`（`LIBCURL_VERSION "8.23.1-DEV"`，与 `lakefile.toml` 中 `[upstream.curl]` 一致）。
- **已排除的既有补丁**：仓库 [`patches/curl.patch`](file:///home/moe/oss-proof/patches/curl.patch) 已修补的 9 项（`strequal.c` Patch 1/9、`hash.c` Patch 2/9、`mprintf.c` Patch 3/9、`multi.c` 定时器 Patch 4/9、`conncache.c`/`curl_share.c` UNSHARE Patch 5/9、`setopt.c` cookies/HSTS/COPYPOSTFIELDS Patch 6–8/9、`formdata.c` Patch 9/9）不再重复列报；下文所有发现均为**全新未修补缺陷**。
- **范围说明**：本文档仅包含静态源码路径分析、具体数据流追踪、安全模块不变量证明与防御性补丁建议，不包含崩溃 PoC 输入或利用脚本。

---

## 0. 具体数据流与源码调用链追踪（Wave 3 重点已确认发现）

> 下述每一条数据流均已对照 `build/upstream/curl/lib/` 原文逐行核真，按 `输入源/触发条件 -> 精确文件:行号 -> 关键状态迁移 -> 违规点` 展开。

### L3-01：[高危 / CLI 直接可达 / 100% 确定] OpenSSL 3.x `OSSL_LIB_CTX` 堆 UAF 与 `OSSL_PROVIDER` 泄漏（`vtls/openssl.c`）
```text
[前提] OpenSSL 3.x 默认构建（同时启用 USE_OPENSSL_ENGINE 与 OPENSSL_HAS_PROVIDERS，如 Linux OpenSSL 3.5.5）
[源] CLI 参数: curl --engine default --cert-type ENG --cert pkcs11:id=1 https://<host>
     （或 --engine legacy 等任意 provider 名；或合法证书配合 --key-type ENG --key pkcs11:...；无需恶意服务端）
  -> src/config2setopts.c         设置 CURLOPT_SSLENGINE="default", CURLOPT_SSLCERTTYPE="ENG", CURLOPT_SSLCERT="pkcs11:id=1"
  -> lib/vtls/openssl.c:3755-3757 Curl_ossl_ctx_init():
       ossl_set_engine(data, octx, "default")
  -> lib/vtls/openssl.c:1670-1690 ENGINE_by_id("default") == NULL -> 回退调用 ossl_set_provider(data, octx, "default")
  -> lib/vtls/openssl.c:1799-1824 ossl_set_provider():
       octx->p.libctx = OSSL_LIB_CTX_new()          // 分配独立 OSSL_LIB_CTX
       octx->p.provider_loaded = TRUE               // 注意: octx->p.engine 仍为 NULL
       （若为 --engine legacy，还写入 octx->p.provider 与 octx->p.baseprov）
  -> lib/vtls/openssl.c:3771-3774 Curl_ossl_ctx_init():
       octx->ssl_ctx = SSL_CTX_new_ex(octx->p.libctx, octx->p.propq, req_method)
       // OpenSSL ssl/ssl_lib.c:4658-4677: ret->libctx 借用 octx->p.libctx，
       // 并从 libctx 的 evp_method_store 缓存 EVP_MAC/EVP_MD/EVP_CIPHER/EVP_KDF 对象
  -> lib/vtls/openssl.c:3922      client_cert() -> engineload(data, octx, "pkcs11:id=1")
                                  [或 enginecheck() 于 :1040]
  -> lib/vtls/openssl.c:1179-1181 if(!octx->p.engine && is_pkcs11_uri(cert_file) &&
                                     ossl_set_engine(data, octx, "pkcs11") != CURLE_OK)
       // !octx->p.engine 为真，再次进入 ossl_set_engine -> 回退 ossl_set_provider("pkcs11") (:1690)
  -> lib/vtls/openssl.c:1827-1834 ossl_set_provider():
       octx->p.provider = OSSL_PROVIDER_try_load(octx->p.libctx, "pkcs11", 1)
       // [违规点 A — 泄漏] 若此前加载过非默认 provider，直接覆盖泄漏原 octx->p.provider
       // 未安装 pkcs11 provider -> 返回 NULL:
       ossl_provider_cleanup(octx)
  -> lib/vtls/openssl.c:1759      OSSL_LIB_CTX_free(octx->p.libctx); octx->p.libctx = NULL;
       // [违规点 B] 在 octx->ssl_ctx 仍存活且持有其内部方法指针时，提前销毁 OSSL_LIB_CTX！
  -> 错误返回 -> ssl_cf_destroy() -> Curl_osslctx_cleanup(octx)
  -> lib/vtls/openssl.c:2008-2009 SSL_CTX_free(octx->ssl_ctx)
       // [违规点 C — 确定性堆 UAF] OpenSSL ssl/ssl_lib.c:5013-5051 释放 a->hmac / a->sha256 等缓存方法对象，
       // 读取已被 OSSL_LIB_CTX_free 释放的 evp_method_store 堆内存 -> 堆释放后使用（Heap Use-After-Free）
```

### L3-02：[高危 / Windows CLI 直接可达 / 100% 确定] `fix_excessive_path()` 传入错误目标容量导致 `wcscpy_s` 堆越界写（`curlx/win32-fopen.c`）
```text
[源] Windows 下任意 > MAX_PATH (260) 且 <= 32767、非 \\?\ / \\.\ 前缀的文件路径
     （CLI 经 -o / -T / -b / -c / --cacert / --hsts / file:// 等任意路径进入 curlx_win32_fopen/open/stat/mkdir/rename）
  -> lib/curlx/win32-fopen.c:182-199 [UNC 路径分支 "\\server\share\..."]:
       needed = 8 + (count - 2) + 1;
       temp = CURLX_MALLOC(needed * sizeof(wchar_t));           // 总容量仅 needed 个 wchar_t
       wcsncpy_s(temp, needed, L"\\\\?\\UNC\\", 8);
       wcscpy_s(temp + 8, needed, fbuf + 2);
       // [违规点 A] temp + 8 处剩余容量为 needed - 8，却传 needed（多报 8 个 wchar_t = 16 字节）
  -> lib/curlx/win32-fopen.c:201-218 [本地/盘符长路径分支 "C:\..."]:
       needed = 4 + count + 1;
       temp = CURLX_MALLOC(needed * sizeof(wchar_t));           // 总容量仅 needed 个 wchar_t
       wcsncpy_s(temp, needed, L"\\\\?\\", 4);
       wcscpy_s(temp + 4, needed, fbuf);
       // [违规点 B] temp + 4 处剩余容量为 needed - 4，却传 needed（多报 4 个 wchar_t = 8 字节）
  -> [后果] 违反 C11 Annex K 与 MSVC CRT 契约；在 MSVC _DEBUG 构建中 _SECURECRT__FILL_STRING
           用 0xFE 填充尾部至 numberOfElements，确定性向堆块 temp 末尾越界写 16 字节（UNC）或 8 字节（本地路径）
```

### L3-03：[高危 / CLI 远端可达 / wolfSSL 构建 / 100% 确定] `wolfSSL_i2d_SSL_SESSION` 负错误码无符号回绕致 ~4 GiB 分配 / 堆越界读（`vtls/wolfssl.c`）
```text
[源] wolfSSL 构建，CLI 访问任意 HTTPS/HTTP3 站点（默认开启会话缓存 HAVE_EX_DATA）收到 TLS 会话 / TLS 1.3 NewSessionTicket
  -> lib/vtls/wolfssl.c:477       wssl_vtls_new_session_cb() -> Curl_wssl_cache_session()
  -> lib/vtls/wolfssl.c:398       unsigned int sdata_len;               // 无符号 32 位！
  -> lib/vtls/wolfssl.c:406-407   sdata_len = wolfSSL_i2d_SSL_SESSION(session, NULL);
                                  if(sdata_len <= 0) ...
       // [违规点 A] wolfSSL_i2d_SSL_SESSION 返回有符号 int（错误码 < 0，如 -1 / BAD_FUNC_ARG），
       // 转为 unsigned int 回绕为 ~4 GiB (0x80000000..0xFFFFFFFF)，sdata_len <= 0 永假 -> line 412 curlx_calloc(1, ~4 GiB)
  -> lib/vtls/wolfssl.c:420-421   sdata_len = wolfSSL_i2d_SSL_SESSION(session, &sdata_ptr);
                                  if(sdata_len <= 0) ...
       // [违规点 B] 若第 2 次序列化失败返回负值，sdata 仍为小堆块，但 sdata_len 回绕为 ~4 GiB
  -> lib/vtls/wolfssl.c:437       Curl_ssl_session_create2(sdata, sdata_len, ..., &sc_session)
       // 存入错误长度 ~4 GiB -> 后续 FTPS Curl_ssl_session_dup(:446) / 导出 / 恢复读取数 GB 越界堆内存
```

### L3-04：[高危 / CLI 远端可达 / BoringSSL/AWS-LC ECH 构建 / 100% 确定] `%s` 格式化无 NUL 保证的 ECH `outer` 缓冲区越界读（`vtls/openssl.c`）
```text
[源] BoringSSL / AWS-LC 构建且启用 ECH，CLI 执行 curl -v --ech true/hard/ecl:... https://<host>，远端拒绝 ECH (SSL_R_ECH_REJECTED)
  -> lib/vtls/openssl.c:4305-4309 ossl_connect_step2() -> ossl_trace_ech_retry_configs(data, ssl, reason)
  -> lib/vtls/openssl.c:4169      SSL_get0_ech_name_override(ssl, &outer, &out_name_len);
       // BoringSSL/AWS-LC 返回指向 ECHConfig wire bytes 中 public_name 的定长切片 (outer, out_name_len)，不保证 NUL 结尾
  -> lib/vtls/openssl.c:4170-4171 infof(data, "ECH: retry_configs for %s from %s, %d %d",
                                        inner ? inner : "NULL", outer ? outer : "NULL", reason, rv);
       // [违规点] 完全忽略 out_name_len 并用 %s 格式化 -> mprintf.c out_string() 持续读取直至遇到偶然 '\0' -> 堆越界读
```

### L3-05：[高危 / CLI 远端可达 / GnuTLS 构建 / 100% 确定] 畸形 stapled OCSP 触发有符号 `int` 溢出 UB 与无限循环 DoS（`vtls/gtls.c`）
```text
[源] GnuTLS 构建（非 Apple SecTrust），CLI 执行 curl --cert-status [-k] https://<host>
     远端发送 stapled OCSPResponse: responseStatus = successful(0)，但省略 responseBytes 或非 basic 类型（或 -k 下无证书）
  -> lib/vtls/gtls.c:1765         Curl_gtls_verifyserver() -> gtls_verify_ocsp_status(data, session, x509_cert)
  -> lib/vtls/gtls.c:1446-1453    gnutls_ocsp_resp_import() == 0 且 gnutls_ocsp_resp_get_status() == GNUTLS_OCSP_RESP_SUCCESSFUL
  -> lib/vtls/gtls.c:1425,1458-1462:
       int rc, idx;
       for(idx = 0;; idx++) {
         rc = gnutls_ocsp_resp_check_crt(ocsp_resp, idx, cert);
         if(!rc || (rc == GNUTLS_E_REQUESTED_DATA_NOT_AVAILABLE))
           break;
       }
       // [违规点] 当 rc 为 GNUTLS_E_INVALID_REQUEST / GNUTLS_E_ASN1_* 等非 0 且非 REQUESTED_DATA_NOT_AVAILABLE 错误时，
       // 循环永不退出 -> 有符号 int idx 越过 INT_MAX 发生有符号整数溢出 UB 并 100% CPU 死循环挂起
```

### L3-06：[中高危 / libcurl API 确定性缺陷] `curl_multi_cleanup()` 未分离已重附的 `CONNECT_ONLY` 连接导致崩溃/泄漏/悬空 `attached_multi`（`multi.c` + `conncache.c`）
```text
[源] libcurl 应用使用 CURLM + CURLOPT_CONNECT_ONLY (1 或 2/WebSockets)，传输完成后调用 curl_easy_recv/send，
     未先 curl_multi_remove_handle 即调用 curl_multi_cleanup(multi)
  -> lib/multi.c:698              首次传输完成 multi_done() 置 data->state.done = TRUE 并分离 conn（保留于 multi->cpool）
  -> lib/easy.c:1338,1374,1400    curl_easy_recv()/send()/Curl_connect_only_attach() 重新附加 data->conn = conn
                                  （conn->attached_xfers = 1, conn->attached_multi = multi，但 data->state.done 仍为 TRUE）
  -> lib/multi.c:3082-3086        curl_multi_cleanup():
       if(!data->state.done && data->conn)      // FALSE！跳过 multi_done / Curl_detach_connection
       // （对比 Curl_multi_remove_handle() multi.c:826 无条件执行 Curl_detach_connection(data)）
       // 同时未调用 Curl_meta_remove(data, CURL_META_MEV_POLLSET)（遗留陈旧 pollset 元数据）
  -> lib/multi.c:3102             Curl_cpool_destroy(&multi->cpool, multi->admin)
  -> lib/conncache.c:203-209      cpool_discard_conn():
       if(CONN_INUSE(conn)) { DEBUGASSERT(0); return; }
       // [违规点] Debug 构建直接断言崩溃；Release 构建不释放 conn，永久泄漏 socket fd / 过滤链 / TLS 上下文，
       // 且 data->conn->attached_multi 成为指向已释放 Curl_multi 的悬空指针
```

### L3-07：[中高危 / libcurl API 共享连接池数据竞争] `Curl_cpool_upkeep()` 断言崩溃与对 `CONN_INUSE` 连接的跨线程并发 I/O（`conncache.c`）
```text
[源 A] 对新建未传输的 easy 句柄调用 curl_easy_upkeep(h)（或链接了 CURL_LOCK_DATA_CONNECT share 但尚未绑定 multi）
  -> lib/conncache.c:912-916      Curl_cpool_upkeep():
       struct cpool *cpool = cpool_get_instance(data);
       struct Curl_easy *admin = Curl_get_admin(data);   // [违规点 A] 在 if(!cpool) 之前调用 -> url.c:2556 DEBUGASSERT(0)
       if(!cpool) return CURLE_OK;                       // 且共享池忽略 data->share->admin，返回用户句柄违反 mid==0 断言

[源 B] 共享 CURL_LOCK_DATA_CONNECT 的两个 easy 句柄（分属 multi1 与 multi2/线程 2），conn 正由 multi1 活跃传输（不持 CPOOL_LOCK）
  -> 线程 2 调用 curl_easy_upkeep(easy2) -> Curl_cpool_upkeep() -> cpool_foreach(..., conn_upkeep)
  -> lib/conncache.c:899-901      conn_upkeep() 未检查 if(CONN_INUSE(conn)) return 0; 直接执行:
       Curl_attach_connection(admin, conn, FALSE);       // [违规点 B] 触发 multi.c:963 DEBUGASSERT(conn->attached_multi == data->multi)
       result = Curl_conn_keep_alive(admin, conn);       // [违规点 C] 与活跃线程并发读写同一 HTTP/2 / TLS 连接状态 -> 数据竞争/内存破坏
       Curl_detach_connection(admin);
```

### L3-08：[中高危 / Windows CLI 远端可达 / Schannel 构建 / 100% 确定] 握手失败 SSPI 缓冲区泄漏、空指针解引用与严格别名 UB（`vtls/schannel.c`）
```text
[路径 A — 远端触发 SSPI 堆泄漏] Windows Schannel 构建，curl https://<host> 遭遇握手失败 / 客户端证书请求
  -> lib/vtls/schannel.c:1374-1378 InitializeSecurityContext(..., ISC_REQ_ALLOCATE_MEMORY, ..., &outbuf_desc, ...)
       // Schannel 分配 outbuf[0..2].pvBuffer（含 SECBUFFER_ALERT 警报或令牌）
  -> lib/vtls/schannel.c:1392-1440 switch(sspi_status):
       仅 SEC_I_CONTINUE_NEEDED / SEC_E_OK 分支 (:1415-1419) 调用 FreeContextBuffer(outbuf[i].pvBuffer)
       SEC_I_INCOMPLETE_CREDENTIALS (:1434) 与 default: (:1439) 直接 return -> [违规点 A] 永久泄漏 SSPI 堆缓冲（:1026 同理）

[路径 B — 空指针解引用 UB] 握手前 / step1 失败后 / close 后查询 CURLINFO_TLS_SSL_PTR
  -> lib/cfilters.c:582 -> lib/vtls/vtls.c:1219 -> lib/vtls/schannel.c:2739
       return &backend->ctxt->ctxt_handle;               // [违规点 B] 未检查 backend->ctxt != NULL -> NULL 解引用 UB

[路径 C — 释放未获取的 CredHandle] curl --ciphers INVALID https://<host>（或 AcquireCredentialsHandle 失败）
  -> lib/vtls/schannel.c:839-864   calloc 分配零值 backend->cred 后 acquire_sspi_handle 失败未回收 backend->cred
  -> lib/vtls/schannel.c:2660,1590 schannel_close() -> FreeCredentialsHandle(&cred->cred_handle) 对全零未获取句柄调用释放

[路径 D — 严格别名与对齐 UB] Windows 8.1+ 启用 ALPN 握手
  -> lib/vtls/schannel.c:879,955,965,978-980 unsigned char alpn_buffer[128] 被强转为 unsigned int* / unsigned short* 直接读写
```

### L3-09：[中危 / CLI 可达 / OpenSSL 构建 / 100% 确定] `i2d_SSL_SESSION()` 返回 `-1` 回绕为 `SIZE_MAX`（`vtls/openssl.c`）
```text
[源] OpenSSL 构建，任意 HTTPS 连接收到会话票据 -> ossl_new_session_cb() -> Curl_ossl_add_session()
  -> lib/vtls/openssl.c:2598      size_t der_session_size;              // 无符号 size_t
  -> lib/vtls/openssl.c:2603-2604 der_session_size = i2d_SSL_SESSION(session, NULL);
                                  if(der_session_size == 0) ...         // 未判 < 0
  -> lib/vtls/openssl.c:2615-2616 der_session_size = i2d_SSL_SESSION(session, &der_session_ptr);
                                  if(der_session_size == 0) ...         // 返回 -1 时变为 SIZE_MAX，绕过检查
  -> lib/vtls/openssl.c:2631      Curl_ssl_session_create2(der_session_buf, SIZE_MAX, ...)
       // [违规点] 将小堆缓冲以 sdata_len = SIZE_MAX 存入会话缓存（与 L3-03 wolfssl.c 同源）
```

### L3-10：[中危 / CLI 直接可达 / rustls/mbedTLS/Schannel 构建 / 100% 确定] `Curl_ssl_init_certinfo(data, 0)` 确定性堆泄漏（`vtls/vtls.c`）
```text
[源] CLI 参数 curl -w '%{http_code}\n' https://<host>（src/config2setopts.c:411 自动开启 CURLOPT_CERTINFO = 1）
     在 rustls（复用会话时 peer cert 为 NULL，rustls.c:1305）、mbedTLS（mbedtls.c:441）或 Schannel（schannel.c:1701）触发 0 证书
  -> lib/vtls/vtls.c:308          table = curlx_calloc((size_t)0, sizeof(struct curl_slist *));
                                  // glibc/musl/macOS/Windows 返回非 NULL 堆指针
  -> lib/vtls/vtls.c:312-313      ci->num_of_certs = 0; ci->certinfo = table;
  -> 清理或下次传输 -> Curl_ssl_free_certinfo(data)
  -> lib/vtls/vtls.c:282-292      if(ci->num_of_certs) { ... curlx_safefree(ci->certinfo); }
       // [违规点] ci->num_of_certs == 0 -> 条件为假 -> 跳过释放 table，每次 0 证书传输永久泄漏堆块
```

### L3-11：[中危 / CLI 可达 / GnuTLS + QUIC 会话缓存] 双重初始化覆盖泄漏、未校验序列化与 `quic_tp` 泄漏（`vtls/gtls.c` + `vtls/vtls_scache.c`）
```text
[路径 A — 双重初始化泄漏] GnuTLS 会话复用 / FTPS / QUIC -> Curl_gtls_ctx_init()
  -> lib/vtls/gtls.c:1140, 1156   result = gtls_apply_session(...)
       // 内部调用 gtls_client_init() 已分配 gctx->shared_creds (:902) 与 gctx->session (:938)，后续步骤失败返回错误且 *pwas_setup=FALSE
  -> lib/vtls/gtls.c:1142, 1158   未检查 if(result) goto out; 直接落入 line 1160 if(!gtls_session_setup)
  -> lib/vtls/gtls.c:1161         再次调用 gtls_client_init() -> [违规点 A] 覆盖泄漏原 gctx->shared_creds 与 gctx->session

[路径 B — 未校验序列化 + quic_tp 泄漏] GnuTLS HTTP/3 会话保存
  -> lib/vtls/gtls.c:754          gnutls_session_get_data(session, sdata, &sdata_len);   // 未检查返回值（失败时 sdata 含未初始化堆内存或 sdata_len==0）
  -> lib/vtls/gtls.c:768          Curl_ssl_session_create2(sdata, sdata_len, ..., qtp_clone, ...)
  -> lib/vtls/vtls_scache.c:430-433:
       if(!sdata || !sdata_len) {
         curlx_free(sdata);
         return CURLE_BAD_FUNCTION_ARGUMENT;   // [违规点 B] 违反 vtls_scache.h:153 所有权契约，泄漏 quic_tp 且未置 *psession=NULL
       }
```

### L3-12：[中危 / libcurl 异步 DNS 线程池] `QUICK_EXIT` 未唤醒线程、丢唤醒竞态与超时倒置（`thrdpool.c`）
```text
[路径 A — QUICK_EXIT 线程/内存泄漏] CURLOPT_QUICK_EXIT / CURLMOPT_QUICK_EXIT -> multi.c:3100
  -> lib/thrdpool.c:358-380       Curl_thrdpool_destroy(tpool, FALSE):
       tpool->aborted = TRUE;
       while(join && Curl_llist_count(&tpool->slots)) { thrdpool_wake_all(tpool); ... }
       // [违规点 A] join == FALSE 时从未调用 thrdpool_wake_all(tpool)！
       // 对 min_threads > 0 或 idle_time_ms == 0 的池，空闲线程永久挂死于 Curl_cond_wait(:145) 泄漏线程与 tpool；
       // 默认 multi 配置（idle_time_ms = 2000）下也会在 cleanup 返回后继续滞留长达 2 秒

[路径 B — 丢失唤醒竞态]
  -> lib/thrdpool.c:124-146       thrdslot_run():
       :124 检查 tpool->aborted 为 FALSE
       :130 thrdpool_join_zombies(tpool) 在 Curl_thread_join() 期间释放 tpool->lock (:217)
       // 并发 window: 另一线程执行 Curl_thrdpool_destroy() 置 tpool->aborted = TRUE 并分离
       :131 重获锁后未重检 tpool->aborted，直接进入 Curl_cond_wait / Curl_cond_timedwait -> [违规点 B] 丢失唤醒

[路径 C — 超时计算倒置]
  -> lib/thrdpool.c:430-439       Curl_thrdpool_await_idle():
       end = curlx_now() + timeout_ms;
       remain_ms = curlx_timediff_ms(curlx_now(), end);   // [违规点 C] 参数写反（now - end <= 0），永立即超时
```

### L3-13：[中危 / libcurl 公共 `curl_m*printf` API] 位置参数联合体类型混淆与 `*donep` 有符号溢出 UB（`mprintf.c`）
```text
[路径 A — 位置参数联合体类型混淆与 32 位未初始化栈读] 调用 curl_m*printf("%1$*1$s", ptr) 或 "%1$*2$s%2$s"
  -> lib/mprintf.c:529-531        width 解析先执行: in[width].type = MTYPE_WIDTH; mark_arg_used(usedinput, width);
  -> lib/mprintf.c:559-563        param 解析后执行，未检查 is_arg_used(usedinput, param) 即覆盖:
       in[param].type = MTYPE_STRING;                     // [违规点 A] 绕过 :521 PFMT_WIDTHARG 与 :539 PFMT_PRECARG
  -> 填充阶段按 MTYPE_STRING 仅写入 in[k].val.str (const char *)
  -> lib/mprintf.c:1133, 1150     formatf() 读 input[k].val.nums (int64_t) 作为 width/prec:
       64 位下把指针低位误读为超大填充宽度；32 位大端下读 4 字节未初始化栈内存

[路径 B — 输出超过 INT_MAX 的有符号 int 溢出 UB] curl_mprintf/mfprintf/msprintf/mvsnprintf 输出 > INT_MAX 字节
  -> lib/mprintf.c:46, 683, 689   OUTCHAR / stream_run 无 INT_MAX 保护直接 (*donep)++ / *donep += (int)n -> C99 有符号溢出 UB
```

### L3-14：[中危 / 其他已核真生命周期与竞态缺陷]
1. **`lib/vtls/wolfssl.c:2226-2240` (`wssl_random`)**：`wc_InitRng(&rng)` 之后若 `length > UINT_MAX`（:2233）或 `wc_RNG_GenerateBlock` 失败（:2235），直接返回 `CURLE_FAILED_INIT` 泄漏 `WC_RNG` 资源；另 `:2178-2183` 忽略 `Curl_alpn_set_negotiated` 返回值（NUL-in-ALPN / 0-RTT ALPN 失配未中止握手）。
2. **`lib/multi.c:538-569` (`Curl_multi_add_handle`)**：`data->psl = &multi->psl;`（:543）后若 `Curl_update_timer(multi)` 失败（:559），回滚块（:560-568）遗漏清空 `data->psl`，在 `multi` 释放后留存悬空指针；另 `multi.c:310-375` Winsock 下 `error:` 分支遗漏 `WSACloseEvent(multi->wsa_event)` 句柄泄漏。
3. **`lib/easy.c:1175-1222` (`curl_easy_reset`)**：`CONNECT_ONLY` 传输后若 `data->conn` 已重附，`curl_easy_reset()` 清除 `connect_only`/`last_conn_id`/`last_cpid` 但未分离关闭 `data->conn`，导致连接长期锁定 `CONN_INUSE` 且阻断后续 `CURLOPT_SHARE`。
4. **`lib/vtls/keylog.c:34-65` + `gtls.c:1176` / `rustls.c:870, 880`**：OpenSSL/wolfSSL 仅在全局 init/cleanup 开关 `SSLKEYLOGFILE`，但 GnuTLS 与 rustls 在**每次 TLS 握手**调用无锁的 `Curl_tls_keylog_open()`（rustls 错误路径还调用 `Curl_tls_keylog_close()`），多线程并发设置 `SSLKEYLOGFILE` 时存在数据竞争、`FILE *` 泄漏及错误路径关闭正在写入的 `FILE *`（UAF）。
5. **`lib/vtls/mbedtls.c:861-863`（仅 `-DMBEDTLS_DEBUG`）& `:86, 1017-1023`**：`-DMBEDTLS_DEBUG` 下 `mbedtls_ssl_conf_dbg` 缓存裸 `data` 指针而非 `cf`，连接池复用并释放首个 easy 句柄后触发堆 UAF；另 `backend->protocols[3]` 缺少 NULL 终止槽（当前因 `count <= 2` 暂不越界，但 `ALPN_ENTRIES_MAX == 3` 存在潜在越界读）。

### L3-15：[低危 / C99 严格 UB 与形式化契约加固项]
- **`lib/vtls/x509asn1.c:592, 1012`（远端证书可达 C99 UB）**：`UTime2str()` 在校验 `end - beg >= 10` 前无条件求值 `sec = beg + 10;`（对短 `UTCTime` 构成 C99 §6.5.6p8 / UBSan `pointer-overflow`，未解引用）；`do_pubkey()` `:1012` 在未校验 `pubkey->beg < pubkey->end` 前求值 `pubkey->beg + 1`。
- **`lib/curl_addrinfo.c:480`（API 切片越界读契约缺陷）**：`Curl_looks_like_ipv6(s, len, ...)` 在 `strncmp("25", s + i, 2)` 前缺少 `(len - i) >= 2`（当前调用方均传 `']'` 或 `'\0'` 结尾串暂未越界，但破坏 `(s, len)` 切片契约）。
- **`lib/vtls/cipher_suite.c:553`（API 切片越界读契约缺陷）**：`cs_str_to_zip(cs_str, cs_len)` 在 `curl_strnequal(cs_str, "TLS", 3)` 前缺少 `cs_len >= 3`（当前调用方均传 NUL 结尾串暂未越界）。
- **`lib/curlx/dynbuf.c:72, 282-292`**：`curlx_dyn_setlen(s, 0)` 在空 `dynbuf`（`s->bufr == NULL`）上直接写 `s->bufr[0] = 0`（NULL 解引用，当前 4 处调用方均非空）；`dyn_nappend()` `size_t fit = len + idx + 1` 缺少无符号回绕前检。
- **`lib/ratelimit.c:232-234, 261-265`**：`if(tokens > INT64_MAX) r->tokens = INT64_MAX;` 饱和极性笔误（应为 `INT64_MIN`）；`Curl_rlimit_wait_ms()` 中 `(-r->tokens) * 100` 在 `r->tokens == INT64_MIN`（由 `:242` 产生）或大负债时发生 64 位有符号溢出 UB（当前传输限速单次块 ≤ 10 MiB 暂不触及）。
- **`lib/uint-spbset.c:289`**：`Curl_uint32_spbset_next()` 对已存入的 `UINT32_MAX` 无条件 `++last` 回绕为 `0` 死循环（当前调用方 ID 均 `< UINT32_MAX`）。
- **`lib/vtls/apple.c:258-267`**：`CFStringGetMaximumSizeForEncoding` 未防 `kCFNotFound` (`-1`)，且分配 `size + 1` 却传 `size` 给 `CFStringGetCString`（少 1 字节容量导致截断丢弃错误描述）。
- **其他低危/调试加固项**：`lib/splay.c:330-356`（`splayremove` 错误返回前已旋转树却未更新 `*newroot`）；`lib/progress.c:451-452, 481`（`trspeed` `us < 1` 缺乘法防溢出及 `ul.speed + dl.speed` 饱和溢出）；`lib/cfilters.c:407-429`（`Curl_conn_cf_discard` 若 `pcf` 别名链节点指针将错毁链尾）；`lib/cf-socket.c:135-144, 849, 1577-1580`（`AF_UNIX` `%s` 未按 `salen` 限长、`:849` `char **` 强转、`:1577` 关闭 `ctx->sock` 未清 `cf->chain->sock`）；`lib/select.c:345, 351`（`cpfds_increase` 缺加法防溢出）；`lib/multi.c:490, 3496, 3834`（`dead` 恢复漏加 `admin`、32 位 `CURLMOPT_RESOLVE_THREADS_MAX` 负值绕过、`Curl_expire_set` 未钳位 `ms < 0`）；`lib/getinfo.c:242-541`（DEBUGBUILD 忽略 `curlx_str_number` 返回值）；`lib/easygetopt.c:33`（`id == 0` 触发 `DEBUGASSERT`）；`lib/vtls/gtls.c:2196-2216, 678-685`（`gtls_recv` 残留 `io_result`、换证释放顺序）；`lib/vtls/rustls.c:1202, 1432, 448`；`lib/vtls/schannel_verify.c:774`；`lib/memdebug.c`（调试分配器缺乘法/加法防溢出）；`lib/frzn_strs.c:108-115`；`lib/md5.c:151` & `lib/sha256.c:156`（mbedTLS PSA 错误路径漏 `psa_hash_abort`）。

---

## 1. Wave 3 已确认发现总表

| 编号 | 严重度 | 文件与行号 | 缺陷类别 | CLI 可达性 | 确定性 | 防御性修复要点 |
|---|---|---|---|---|---|---|
| **L3-01** | **高危** | `vtls/openssl.c:1040,1179,1690,1759,1827,2009` | **`OSSL_LIB_CTX` 堆 UAF** + `OSSL_PROVIDER` 泄漏 | **CLI 直接可达**（默认 OpenSSL 3.x，`--engine default --cert-type ENG --cert pkcs11:...`） | **100% 源码自证** | `engineload`/`enginecheck` 不回退 provider；`ossl_set_provider` 在 `octx->ssl_ctx != NULL` 时禁止 `ossl_provider_cleanup` 并先用局部变量加载 |
| **L3-02** | **高危** | `curlx/win32-fopen.c:196,215` | **堆缓冲区越界写（MSVC `_DEBUG` 16B/8B）** / Annex K 契约违背 | **Windows CLI 直接可达**（任意 `>260` 字节长路径） | **100% 源码自证** | 分别改为 `needed - 8` 与 `needed - 4` |
| **L3-03** | **高危** | `vtls/wolfssl.c:398,406-425,437` | 有符号负错误码无符号回绕 -> **~4 GiB 分配 / 堆越界读** | **CLI 远端可达**（wolfSSL 构建） | **100% 源码自证** | `sdata_len` 改为 `int`，二次调用检查 `written <= 0 \|\| written > sdata_len` |
| **L3-04** | **高危** | `vtls/openssl.c:4169-4171` | **堆越界读**（`%s` 格式化无 NUL 保证的 ECH `outer`） | **CLI 远端可达**（BoringSSL/AWS-LC + `-v --ech`） | **100% 源码自证** | 改 `%.*s` 并传 `(int)CURLMIN(out_name_len, (size_t)INT_MAX)` |
| **L3-05** | **高危** | `vtls/gtls.c:1425,1458-1462` | **有符号 `int` 溢出 UB + 无限循环 DoS** | **CLI 远端可达**（GnuTLS + `--cert-status`） | **100% 源码自证** | `idx` 改 `unsigned int`，限定上限并在非预期错误立即 `break` |
| **L3-06** | **中高危** | `multi.c:3082-3097`, `conncache.c:207` | `DEBUGASSERT` 崩溃 / **连接+fd+TLS 泄漏** / **悬空 `attached_multi`** | libcurl `CURLM` + `CONNECT_ONLY` | **100% 源码自证** | `curl_multi_cleanup` 无条件 `Curl_detach_connection(data)` 及移除 `CURL_META_MEV_POLLSET` |
| **L3-07** | **中高危** | `conncache.c:885-922` | `DEBUGASSERT` 崩溃 / **共享池跨线程并发 I/O 数据竞争** | libcurl `curl_easy_upkeep`（共享连接池） | **100% 源码自证** | 先判 `if(!cpool)`、共享池取 `share->admin`、`conn_upkeep` 跳过 `CONN_INUSE(conn)` |
| **L3-08** | **中高危** | `vtls/schannel.c:1374-1440,2739,839-864,955,965` | **远端触发 SSPI 堆泄漏** / **NULL 解引用 UB** / 未获取句柄释放 / 严格别名 UB | **Windows CLI 远端可达**（Schannel 构建） | **100% 源码自证** | 所有分支释放 `outbuf[i].pvBuffer`；`:2739` 判空 `backend->ctxt`；失败清理 `backend->cred`；ALPN 改 `memcpy` |
| **L3-09** | **中危** | `vtls/openssl.c:2598,2603-2619` | `i2d_SSL_SESSION` 返回 `-1` 回绕为 `SIZE_MAX` | **CLI 可达**（OpenSSL 会话缓存） | **100% 源码自证** | 改用 `int der_len` 并校验 `der_len <= 0` 与两次长度一致 |
| **L3-10** | **中危** | `vtls/vtls.c:278-316` | **确定性堆内存泄漏**（`calloc(0, ...)` 永不释放） | **CLI 直接可达**（`-w` + rustls/mbedTLS/Schannel 0 证书） | **100% 源码自证** | `num == 0` 直接返回 `CURLE_OK`；`free_certinfo` 无条件 `curlx_safefree(ci->certinfo)` |
| **L3-11** | **中危** | `vtls/gtls.c:1139-1164,754`, `vtls_scache.c:430-433` | 双重初始化泄漏 + 未校验序列化 + `quic_tp` 泄漏 | **CLI 可达**（GnuTLS 会话复用 / HTTP/3） | **100% 源码自证** | 检查 `gtls_apply_session` 与二次 `gnutls_session_get_data`；`scache` 错误分支补 `curlx_free(quic_tp)` 与 `*psession = NULL` |
| **L3-12** | **中危** | `thrdpool.c:124-146,358-386,438` | 线程/内存泄漏 + 丢唤醒竞态 + 超时倒置 | libcurl `QUICK_EXIT` / 异步 DNS 线程池 | **100% 源码自证** | 无条件 `thrdpool_wake_all`；`join_zombies` 后重检 `aborted`；修正 `curlx_timediff_ms(end, curlx_now())` |
| **L3-13** | **中危** | `mprintf.c:551-563,46,683,689` | 位置参数联合体类型混淆 / 32 位未初始化栈读 / `*donep` 溢出 UB | libcurl 公共 `curl_m*printf` API | **100% 源码自证** | `:560` 前禁止覆盖已用不同类型参数；`*donep` 增加 `INT_MAX` 溢出保护 |
| **L3-14** | **中危** | `wolfssl.c:2226-2240,2178`, `multi.c:543,311`, `easy.c:1183`, `keylog.c:34-65`, `mbedtls.c:861,1017` | 资源/句柄泄漏、悬空 `psl`、多线程 `FILE*` 竞态、调试 UAF | 部分 CLI / 部分 libcurl API | **100% 源码自证** | 按各节修复建议分别清理、加锁或补位 |
| **L3-15** | **低危** | `x509asn1.c:592`, `curl_addrinfo.c:480`, `cipher_suite.c:553`, `dynbuf.c:72,290`, `ratelimit.c:233,262`, `uint-spbset.c:289`, `apple.c:261` 等 | 严格 C99 指针/整数 UB、切片契约缺边界、防御性加固 | 部分远端可达（`x509asn1`），其余为原语契约 | **100% 源码自证** | 补齐长度前检、无符号/饱和算术与空指针守卫（极适合纳入形式化前置补丁） |

---

## 2. 全量 102 个文件逐模块审计与“为何不会有内存 Bug”不变量

### Batch P7a：TLS 核心与 OpenSSL（9 个文件）

| 文件 | 信任边界 | 审计结论与“为何不会有内存 Bug”核心不变量 |
|---|---|---|
| `vtls/vtls.c` | 远端 ALPN/证书/0-RTT；本地 pinned pubkey / `CURL_SSL_BACKEND` | **存在 L3-10**（`Curl_ssl_init_certinfo(data, 0)` 堆泄漏）。其余路径安全：`earlydata` `bufq` 硬上限 `CURL_SSL_EARLY_MAX` (64 KiB) 不信服务端 `earlydata_max`；pinned pubkey `dynbuf` 硬上限 1 MiB 且失败自动释放；ALPN 逐项检查 `off + blen + 1 >= sizeof(buf->data)` 且用 `memchr` 拒内嵌 NUL；`ssl_cf_destroy` 严格先关后端再释放 `peer`/`session`/`ctx`。 |
| `vtls/vtls_config.c` | 本地 CLI / libcurl 选项（不接触网络字节） | **无内存缺陷**。`deep_copy` 所有权位严格区分借用与深拷贝，清理幂等；`blobdup` 前置 `Curl_setblobopt` 保证 `0 < len <= 8 MiB`；部分克隆 OOM 由 `Curl_conn_free()` 完整回收。 |
| `vtls/vtls_scache.c` | 远端会话票据 + `--ssl-sessions` 本地文件 | **存在 L3-11（路径 B）**（`Curl_ssl_session_create2` 漏释 `quic_tp`）。其余路径安全：`peer_key` `dynbuf` 上限 10 KiB，导出上限 16 KiB；固定槽位 LRU 与 `max_sessions = 2`（非 0 无自删 UAF）；锁与 `CURL_SCACHE_MAGIC` 完整配对。 |
| `vtls/vtls_spack.c` | 不可信 `--ssl-sessions` 二进制 TLV 文件 | **无内存缺陷**。所有解码器逐项检查 `end - *src < N`；全无符号位移无左移 UB；重复 TLV 采用“先解入局部变量成功后再替换旧字段”避免双释放；全部错误走单一 `out:` 调用 `Curl_ssl_session_destroy`。 |
| `vtls/x509asn1.c` | 恶意远端 X.509 DER 证书（非 OpenSSL 后端） | **存在 L3-15**（`UTime2str:592` `beg + 10` 及 `do_pubkey:1012` `pubkey->beg + 1` 严格 C99 指针算术 UB，无越界解引用）。其余路径安全：`getASN1Element_` 硬限 256 KiB 与递归 16 层，严格维护 `header <= beg <= end <= input_end`；输出 `dynbuf` 硬限 100,000 字节；`ISDIGIT` 为安全 ASCII 宏无负 `char` UB。 |
| `vtls/hostcheck.c` | 恶意远端证书 SAN `dNSName` | **无内存缺陷**（配合 Patch 1/9）。零堆分配，校验 `matchlen > 0 && hostlen > 0` 与 `patternlen > 2` 后才 `strncmp("*.")`，`memchr`/`memrchr` 切片减法不下溢（注：`Curl_host_is_ipnum` 依赖调用方传 NUL 结尾 `hostname`，两处现存调用方均满足）。 |
| `vtls/cipher_suite.c` | 本地密码套件列表（mbedTLS/rustls） | **存在 L3-15**（`:553` `curl_strnequal(..., 3)` 缺 `cs_len >= 3`，当前调用方均 NUL 结尾暂未越界）。零堆分配，静态压缩表索引 `< 36 < 64`，8 段定长与 `curl_msnprintf` 输出限长。 |
| `vtls/keylog.c` | 环境变量 `SSLKEYLOGFILE` + 握手密钥 | **存在 L3-14**（GnuTLS/rustls 多线程每连接调用导致无锁竞态与错误路径关闭竞态）。格式化本身完全安全：定长栈缓冲配合精确长度检查（`sizeof(buf) - 2` / `KEYLOG_LABEL_MAXLEN` / `SECRET_MAXLEN`）无溢出。 |
| `vtls/openssl.c` | 恶意远端 TLS/证书/OCSP/ECH/票据 + 本地引擎/provider | **存在 L3-01（高危堆 UAF）、L3-04（高危越界读）、L3-09（中危 `SIZE_MAX` 回绕）**。其余路径经源码及 OpenSSL 内部核实安全：`Curl_osslctx_cleanup` 严格按 `ssl -> ssl_ctx -> bio_method -> engine -> provider` 顺序释放；`X509_STORE` 与 `BIO` 引用计数配平；链长上限 100；`OBJ_obj2txt` 必写 `buf[0] = '\0'`，`SSL_get_tlsext_status_ocsp_resp` 必清 `status = NULL`，`RSA_flags(NULL)` 安全；I/O 钳位 `INT_MAX` 且重试检查 `blocked_ssl_write_len <= memlen`。 |

### Batch P7b：其余 TLS 后端（7 个文件）

| 文件 | 信任边界 | 审计结论与“为何不会有内存 Bug”核心不变量 |
|---|---|---|
| `vtls/gtls.c` | 恶意远端 TLS/证书/OCSP/票据 + 本地 CA/客户端证书 | **存在 L3-05（高危 OCSP 溢出 UB/死循环）、L3-11（双重初始化泄漏 + 未校验二次 `gnutls_session_get_data`）** 及 L3-15 次要错误状态项。其余路径安全：记录/ASN.1 解析由 GnuTLS 完成，证书上限 100，`ca_info_blob` 与 `issuercert` 限长 8 MiB，共享凭据引用计数配平。 |
| `vtls/mbedtls.c` | 恶意远端 TLS/证书/票据 + 本地 CA/私钥 | **存在 L3-14**（仅 `-DMBEDTLS_DEBUG` 堆 UAF、`protocols[3]` 潜在缺 NULL 槽）及 `mbedtls_init` 失败清理。默认构建无内存破坏：mbedTLS 处理记录与 X.509，证书上限 100，`send_blocked_len <= len` 防重试越界，pinned pubkey 尾部写入严格在 `PUB_DER_MAX_BYTES` 内。 |
| `vtls/wolfssl.c` | 恶意远端 TLS/证书/ECH/票据 + DNS HTTPSRR | **存在 L3-03（高危无符号回绕）**、**L3-14（`wssl_random` `WC_RNG` 泄漏 + 忽略 ALPN 错误）**。其余路径安全：共享 `WOLFSSL_X509_STORE` 引用计数配平，所有 `X509`/ECH 临时缓冲全路径释放，读写长度钳位 `INT_MAX`，密码套件 `dynbuf` 上限 4096。 |
| `vtls/rustls.c` | 恶意远端 TLS/证书 + DNS HTTPSRR | **无内存破坏/泄漏缺陷**（仅次要防御项：忽略 `Curl_alpn_set_negotiated` 返回值、`cr_shutdown` EOF 多循环、`read_file_into` 部分读 `ferror`）。核心协议在内存安全 Rust 中运行；精确匹配 rustls-ffi builder 消费/借用所有权；`plain_out_buffered` 减法防下溢；证书上限 100。 |
| `vtls/schannel.c` | 恶意远端 TLS 握手/记录/证书 + Win32 证书库 | **存在 L3-08（远端 SSPI 缓冲泄漏 + NULL 解引用 + 未获取句柄释放 + ALPN 严格别名 UB）**。其余路径安全：`SECBUFFER_EXTRA` 均检验 `offset > cbBuffer` 防指针下溢；`decdata` 拷贝受 `CURLMIN(len, offset)` 约束；凭据引用计数原子操作；PFX 密码释放前 `curlx_memzero`。 |
| `vtls/schannel_verify.c` | 恶意远端证书链/SAN + 本地 CA PEM | **无内存缺陷**（仅防御加固项：`:774` 判 `cChain > 0`）。PEM 扫描严格保持 `current < limit` 与 `- 1` 前瞻余量；`CAfile` 上限 1 MiB；`LocalFree(alt_name_info)` 严格早于 `CertFreeCertificateContext`；单一 `cleanup:` 释放全部 Win32 句柄。 |
| `vtls/apple.c` | 恶意远端证书 DER / OCSP + Apple SecTrust | **存在 L3-15**（`:258-267` `CFStringGetCString` 传 `size` 少 1 且缺 `kCFNotFound` 防护，不致越界写）。其余路径安全：全部 CoreFoundation 对象引用计数平衡，单一 `out:` 统一 `CFRelease`。 |

### Batch P9a：核心引擎与连接过滤器（23 个文件）

| 文件 | 信任边界 | 审计结论与“为何不会有内存 Bug”核心不变量 |
|---|---|---|
| `multi.c` | 全部 `CURLM` 公共 API + 传输状态机 | **存在 L3-06（`CONNECT_ONLY` 清理缺分离与 pollset 清理）、L3-14（`psl` 回滚悬空 + Winsock `wsa_event` 泄漏）** 及低危项（Patch 4/9 已修定时器）。其余路径安全：`CURL_MAPI_ENTER` 校验魔数与递归；位图始终先于 `xfers` 扩容；表上限防溢出；`Curl_multi_get_easy` 复检句柄有效性。 |
| `multi_ev.c` | `CURLMOPT_SOCKETFUNCTION` / `curl_multi_assign` | **无独立缺陷**（Patch 2/9 已修负 socket 哈希；受 `multi.c:3086` 遗留 pollset 影响）。`api.c` 强制 `socket_cb` 只读阻断并发重入修改；删除哈希项前先从全部注册 pollset 移除 socket。 |
| `multi_ntfy.c` | `CURLMOPT_NOTIFYFUNCTION` 通知队列 | **无内存缺陷**。编译期断言 `CURLMNOTIFY_LAST <= 31` + 运行期范围检查；队列存 `mid` 而非裸指针，避免回调释放 easy 句柄产生 UAF；chunk 偏移严格满足 `r_offset < w_offset <= 128`。 |
| `easy.c` | 全部 `CURL` 公共 API + 全局初始化 | **存在 L3-14**（`curl_easy_reset` 未分离 `CONNECT_ONLY` `data->conn`；次要 `global_init` 部分失败清理）。其余路径安全：`dupset()` 先清零指针再深拷防双释放；`CURL_EAPI_ENTER` 校验魔数与内部句柄隔离。 |
| `easygetopt.c` / `easyoptions.c` | 公共选项反射 API | **无内存缺陷**（仅 debug `id == 0` 断言）。零堆分配，只读遍历带显式 `NULL` 哨兵的静态 `.rodata` 表。 |
| `setopt.c` | 全部 `CURLOPT_*` 公共选项输入 | **无新增缺陷**（Patch 6–8/9 已修）。所有串与 blob 统一受 `CURL_MAX_INPUT_LENGTH` (8 MiB) 约束；`u8_strset` 先分配后释放；数值选项经 `value_range()` 严检；`data->conn != NULL` 时拒绝改 `CURLOPT_SHARE`。 |
| `getinfo.c` | `curl_easy_getinfo` 公共读取 | **无发布构建缺陷**（仅 DEBUGBUILD 环境变量未检 `curlx_str_number`）。逐项判空输出指针；`effective_url` 正确释放临时 `CURLU` 并所有权转移清晰。 |
| `connect.c` | 连接建立与超时计算、ALPN 映射 | **无内存缺陷**。栈上 `easy_pollset`/`curl_pollfds` 在 `out:` 统一清理；`Curl_alpn2alpnid` 先检长度再 `memcmp`；超时算术受 `TIMEDIFF_T_MAX` 保护。 |
| `conncache.c` | 连接池（`multi` 或 `share` 共有） | **存在 L3-07（`Curl_cpool_upkeep` 崩溃与 `CONN_INUSE` 共享池竞态）**（Patch 5/9 已修 UNSHARE）。池核心安全：`cpool_bundle` 引用计数防迭代期驱逐 UAF；`idles` 先于 `conns` 扩容且防 `UINT32_MAX` 溢出；关闭连接前检 `CONN_INUSE`。 |
| `cfilters.c` | 连接过滤器链抽象与收发分发 | **无现存调用缺陷**（潜在别名项 `Curl_conn_cf_discard` 现唯一调用方传局部指针）。销毁前先断开 `cf->next = NULL` 与置空 `*pcf` 防重入；`Curl_conn_send` 验证 `*pnwritten <= write_len`。 |
| `cshutdn.c` | 非阻塞优雅关闭连接队列 | **无内存缺陷**（仅与 `multi.c:3834` 负超时交互）。所有入队连接已脱离池且 `attached_xfers == 0`；先 `Curl_ptrarray_remove` 再 `terminate`（数量归零自动释数组）；OOM 立即终止连接。 |
| `cf-ip-happy.c` | Happy Eyeballs 并发连接竞争（DNS 地址） | **无内存缺陷**。并发尝试硬上限 6；链表头尾指针在增删剪枝胜出各分支维护一致；胜出时先 `Curl_cfchain_merge` 迁移过滤链再统一销毁败者；地址拷贝验 `addrlen <= sizeof(curl_sa_addrbuf)`。 |
| `cf-recvbuf.c` | WebSocket 预读字节注入过滤器 | **无内存缺陷**。基于 `bufq` 按精确块数初始化并校验全量写入；错误路径完整回滚 `recvbuf` 与 `ctx`。 |
| `cf-setup.c` | 渐进式过滤链构建与代理重试 | **无内存缺陷**。重试计数硬上限 5（`> 5` 失败返回），每次重试先 `Curl_conn_cf_discard_chain` 释放旧子链防泄漏与无限循环。 |
| `cf-socket.c` | TCP/UDP/Unix 底层 socket 与 `CURLOPT_INTERFACE` | **无现存高危缺陷**（低危加固项：`AF_UNIX` `%s` 限长、`:849` 强转、`:1577` 清 `chain->sock`）。`Curl_parse_interface` 限长 512 字节且错误回滚；`bindlocal` 全路径释串与 DNS 引用；keepalive 乘法防 `INT_MAX` 溢出。 |
| `protocol.c` | URL Scheme 查表（含重定向不可信 Scheme） | **无内存缺陷**。零堆分配，严格前置 `len < 2 \|\| len > 7` 检查；`MKPROT` 使用 `uint32_t` 无符号左移；长名查表以常量串为首参精确限长。 |
| `peer.c` | URL/代理/CONNECT-TO 目标解析与引用计数 | **无内存缺陷**。单块 `calloc` 精确含各段 NUL，所有临时解析串由 `peer_parse_clear` 释放；栈缓冲 `tmp[MAX_IPADR_LEN]` 严格判 `< MAX_IPADR_LEN`；原子引用计数。 |
| `progress.c` | 进度条、速率滑窗、最大文件尺寸校验 | **无现存高危缺陷**（L3-15 理论级溢出项：`trspeed` `us < 1` 与双速饱和相加）。零堆分配，固定栈缓冲用 `curl_msnprintf`；环形缓冲下标严格限 `[0, CURL_SPEED_RECORDS - 1]`；`low_speed_time` 为 `uint16_t`；`data->set.err` 永非空。 |
| `curl_share.c` | `CURLSH` 共享对象生命周期与锁 | **无新增缺陷**（Patch 5/9 已修）。原子 `ref_count > 1` 阻断在用修改或销毁；销毁前清 `magic` 并清零结构；解绑按指针恒等比对。 |
| `select.c` | `poll`/`select` 与 `easy_pollset`/`waitfds` | **无现存调用缺陷**（L3-15：`cpfds_increase` 加法防溢出加固）。超时钳位 `INT_MAX`，`select` 前 `VERIFY_SOCK` 校验 fd；动态 pollset 扩容判无符号溢出并区分内联/堆数组。 |
| `socketpair.c` | 跨平台 `wakeup` 通道（含环回随机认证） | **无内存缺陷**。零堆分配，环回 9 字节随机认证循环严格 `0 < nread <= s`，全错误路径关闭全部 fd，避免 `eventfd` 双关。 |
| `mprintf.c` | 公共格式化打印家族与 `curlx_dyn_vprintf` | **存在 L3-13（位置参数联合体类型混淆 + `*donep` 溢出 UB）**（Patch 3/9 已修精度与宽度溢出）。其余安全：参数/段硬限 128；`INT64_MIN` 安全取反；`stream_zrun` 停于 NUL 防 `memchr` 越界；`out_double` 限长 `< BUFFSIZE`。 |

### Batch P9b：基础原语、数据结构、加密、线程池与 `curlx`（63 个文件）

1. **`lib/curlx/`（19 个文件）**：
   - **有发现**：`win32-fopen.c`（**L3-02 高危 `wcscpy_s` 越界写** + 回退 `curlx_fseek` 缺 `LONG_MIN`）、`dynbuf.c`（**L3-15** `curlx_dyn_setlen` 空缓冲 NULL 解引用与 `dyn_nappend` `fit` 回绕）。
   - **已证安全（17 个文件）**：`strparse.c`（`cutoff = (max - (base-1)) / base` 防溢出、`valid_digit` 限表下标）、`base64.c`（`srclen % 4 == 0`、`padding <= 2`、`unsigned char` 查表、编码限 16 MiB）、`inet_pton.c`（`tp + INT16SZ/INADDRSZ <= endp` 与 `colonp` 移位不覆盖）、`inet_ntop.c`（16/46 字节固定缓冲判 `>= size`）、`multibyte.c`（`int > 0` 提升 `size_t` 乘 2 无 32/64 位回绕）、`basename.c`、`nonblock.c`、`snprintf.c`（强写尾 NUL）、`strcopy.c`（`slen < dsize`）、`strdup.c`（`wcsdup`/`memdup0` 防溢出与零长 `memcpy` 守卫）、`strerr.c`（判 `!buflen` 并限长）、`timediff.c`（钳位 `TIME_T_MAX`/`LONG_MAX`）、`timeval.c`（乘前严检 `>= MAX/1000` 与 `<= MIN/1000`）、`version_win32.c`、`wait.c`、`warnless.c`（全范围检查转换）、`winapi.c`（判 `!buflen` 限长）。
2. **核心解析、字符串、日志与文件辅助（12 个文件）**：
   - **已证安全（全部 12 文件，含少量次要注记）**：`curl_fnmatch.c`（`keyword[10]` 留 2 NUL、`maxstars = 2` 防回溯 DoS 与越界）、`curl_range.c`（拒 `-0`、防 `to - from + 1` 溢出）、`curl_get_line.c`（128B `fgets` 写入限长 `dynbuf`）、`curl_trc.c`（`curl_mvsnprintf` 返回严格 `< maxlen`，`data` 判空）、`curl_memrchr.c`（`p[--n]` 不造首前指针）、`curl_refcount.c`、`curl_fopen.c`（`O_CREAT|O_EXCL` 且错误删临时文件）、`curl_gethostname.c`（必写尾 NUL）、`strcase.c`（256 项 `unsigned char` 表）、`strequal.c`（配合 Patch 1/9）、`strerror.c`（静态表 + 限长）、`frzn_strs.c`（`from_slist` 防溢出，L3-15 记 `dup` 加固）。
3. **内部数据结构（10 个文件）**：
   - **有防御性原语发现**：`uint-spbset.c`（**L3-15** `UINT32_MAX` `++last` 回绕）、`splay.c`（**L3-15** 错误返回未同步 `*newroot`）。
   - **已证安全（8 个文件）**：`hash.c`（配合 Patch 2/9）、`u32_ptrset.c`（`slotbits < 31` 防溢出、Robin Hood 终止不变量）、`u8_strset.c`（`slotbits <= 8` `psl` 不回绕、区分内联/堆串）、`uint-bset.c`（`nslots <= UINT32_MAX/64` 且 `CTZ64` 仅用于非零值）、`uint-table.c`（严格 `key < nrows`）、`ptrarray.c`（防 `UINT32_MAX` 扩容溢出与精确 `memmove`）、`llist.c`（先摘链再析构）、`slist.c`（OOM 完整回收部分链表）。
4. **线程、网络、地址、PSL 与限速（8 个文件）**：
   - **有发现**：`thrdpool.c`（**L3-12** 泄漏/竞态/超时倒置）、`curl_addrinfo.c`（**L3-15** `Curl_looks_like_ipv6` 缺 `(len - i) >= 2`）、`ratelimit.c`（**L3-15** 饱和极性笔误与 `INT64_MIN` 溢出 UB）。
   - **已证安全（5 个文件）**：`curl_threads.c`（先释 thunk 再调用、创建失败完整清理）、`thrdqueue.c`（固定锁序 `tpool->lock -> tqueue->lock`，`aborted` 传 `NULL` 防 UAF）、`fake_addrinfo.c`、`if2ip.c`（固定缓冲 `scope[12]`/`ipstr[64]` 与 `ifr_name` 限长）、`psl.c`（共享升独占双检锁 + `TIME_T_MAX - PSL_TTL` 防溢出）。
5. **加密与随机数（6 个文件）**：
   - **已证安全（全部 6 文件，L3-15 记 PSA 错误路径 `psa_hash_abort`）**：`curl_ed25519.c`（强制 `keylen == 32`，全路径释放密钥上下文）、`md5.c` / `sha256.c` / `curl_sha512_256.c`（超 `UINT32_MAX` 分块、全路径释上下文与 NetBSD 缓冲绕过）、`hmac.c`（16 字节对齐与双态初始化标记防重复 finalize）、`rand.c`（长度边界验证与 `infof(NULL)` 安全）。
6. **API 守卫、环境、调试、nghttp2 垫片、版本与 OS 垫片（8 个文件）**：
   - **已证安全（全部 8 文件，L3-15 记 `memdebug.c` 调试构建溢出检查）**：`api.c`（入栈前检 `fn < *_LAST` 与 `count < *_MAX_RECURSION`，句柄销毁置空防离开 UAF）、`getenv.c`（Win32 上限 32768 失败释放旧块）、`memdebug.c`（仅测试构建）、`ngh2_shim.c`（仅在上下文析构调用 `del`）、`version.c`（14 ≤ 16 段、检查 `outlen <= n + 2`）、`amigaos.c`、`dllmain.c`、`macos.c`。

---

## 3. 已交叉排除的典型误报（供后续审计参考）

- `multi_ev.c:480-487`（`socket_cb` 后继续读 `entry`）：`api.c:134, 254` 将 `multi_socket_cb` 标为只读，阻断 `curl_easy_pause()` 等任何修改回调。
- `cshutdn.c:404-426`（析构未显式释放 `ptrarray`）：`ptrarray.c:102-103` 在 `pa->n` 降为 0 时自动释放底层数组。
- `easy.c:1155-1165`（`curl_easy_duphandle` 失败路径）：`Curl_freeset()` 已释放 `state.url`/`referer`/`cookielist`。
- `easy.c:983-996`（`dupset` `str_copypostfields`）：`setopt.c:1198, 2757` 在扩大 `postfieldsize` 时必释放旧缓冲。
- `mprintf.c:1354-1370`（`alloc_addrun` `fits` 减法）：`dynbuf.c:77, 82` 保证 `leng + nstage + 1 <= toobig <= SIZE_MAX/2`。
- `vtls/openssl.c:248-266, 1572, 2192`：`OBJ_obj2txt` 必写 `buf[0]='\0'`、`RSA_flags(NULL)` 安全、`SSL_get_tlsext_status_ocsp_resp` 必置 `status=NULL`。
- `vtls/mbedtls.c:510, 622`（`blob->data[blob->len - 1]`）：`setopt.c:100` 保证 `blob->len > 0`。
- `vtls/vtls.c:339, 408`（`dynbuf` 早返回）：`dyn_nappend` 错误时自动调用 `curlx_dyn_free`。
