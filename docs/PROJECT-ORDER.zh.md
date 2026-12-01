# 项目引入顺序与整库验收（提案）

**当前整库目标是 nghttp3。** libpsl 的 lookup 文件是框架验证点。两项工作可以同时推进。下表按每个项目第一次进入框架排序。一个首文件通过后，可以继续做该库的其他文件。整库何时能完成，取决于构建配置、调用者契约、已证明的依赖和覆盖率。

## 逐个引入项目

| 顺序 | 项目与首个单元 | 首次交付或复用的能力 | 第一项可验收的结果 |
| --- | --- | --- | --- |
| 0 | **zlib**，默认静态库 | 已有的 ABI、对象与整库证明基线 | 保持 15 个对象及 `libz.a` 字节一致，86 个公开契约的定理通过现有检查。其他配置、工具和 `contrib/` 另计。[证明范围](SAFETY.md) |
| 1 | **libpsl**，`src/lookup_string_in_fixed_set.c` | 严格指针修补、初始化后的只读全局量、带循环的只读输入；用此文件验证函数证明登记及跨引擎调用 | 两个公开入口满足原契约，八个内部函数的义务全部关闭。表的有效性从初始化和合法客户操作推出。不同引擎先在 Example 验证，再选一条真实调用边组合。[框架功能 4–7](ROADMAP.md#2-framework-features) |
| 2 | **curl**，`lib/curlx/nonblock.c` | 复用 Linux `fcntl` 外部调用及 `errno` 的内存效果 | 证明 `F_GETFL` 失败与 `F_SETFL` 路径。现有模型允许多种返回值；证明“设置确实生效”需要另有描述文件状态的契约。[固定源码](https://github.com/curl/curl/blob/f26b3ac90bb343fe426cab40ed775dd661248502/lib/curlx/nonblock.c) |
| 3 | **libidn2**，`lib/free.c`，再到 `lib/bidi.c` | 先复用释放所有权的规则，再由 bidi 引入 C 的 `_Bool` 和外部 Unicode 查询 | 调用者能安全交还库分配的缓冲区，也能传入空指针。bidi 的 `uc_bidi_category` 须关联到配置实际链接的提供方。[free.c](https://github.com/libidn/libidn2/blob/66cd602a365296d567ee85dbdf59c1d7ef8135c6/lib/free.c) · [bidi.c](https://github.com/libidn/libidn2/blob/66cd602a365296d567ee85dbdf59c1d7ef8135c6/lib/bidi.c) |
| 4 | **nghttp3**，`lib/nghttp3_version.c`，整库同步推进 | 版本结构及其字符串、配置化翻译、回调保留引用、合法多线程客户端的资源交接 | 调用者能读取版本字段。第一条跨调用证明覆盖 header 回调保留引用及最终释放。完整验收见下节。[版本入口](https://github.com/ngtcp2/nghttp3/blob/27268d13047ce22e9849c74427bafd19688c3785/lib/nghttp3_version.c) |
| 5 | **ngtcp2**，`lib/ngtcp2_version.c` | 复用 nghttp3 的版本结构证明。随后验证 QUIC 的包缓冲区、路径、计时器与加密回调边界 | 先证明 core 对这些接口的要求。把 OpenSSL 适配器的调用逐项接到对应提供者，单列 core 和适配器的完成状态。[版本入口](https://github.com/ngtcp2/ngtcp2/blob/2ad2b84d395b6afeebf881dc71e252d7c422bd16/lib/ngtcp2_version.c) · [OpenSSL 适配器](https://github.com/ngtcp2/ngtcp2/blob/2ad2b84d395b6afeebf881dc71e252d7c422bd16/crypto/ossl/ossl.c) |
| 6 | **nghttp2**，`lib/nghttp2_version.c` | 检验版本结构规则的通用性，再复用回调及缓冲区规则做 HPACK 和 session | 公开 ABI 返回 `nghttp2_info *`，结构含版本及协议两个字符串。按这个 API 核对调用者可依赖的保证，再覆盖 session 的发送、接收和错误回调。[源文件](https://github.com/nghttp2/nghttp2/blob/03fe9f52bfddb89b758d5e7ed0f4103b8c60a937/lib/nghttp2_version.c) |
| 7 | **libssh2**，`src/version.c` | 复用配置身份与静态字符串。这一个文件已经按配置暴露加密后端及构建选项 | 同一文件的三个入口按固定构建核对。扩展到会话时，证明部分读写，并关闭选中加密后端和压缩配置的依赖。[源文件](https://github.com/libssh2/libssh2/blob/dd1546700d0ed8ff7138bc1ccc288286fb3ab2b4/src/version.c) |
| 8 | **Brotli**，`c/common/platform.c` | 先复用分配器规则，再把 Example 中的有状态组件组合用在真实的库依赖上 | 先关闭 `brotlicommon`，再让 `brotlidec` 使用其已证契约；`brotlienc` 也依赖 common，编码器及其他源码保留在整仓范围内。[上游构建依赖](https://github.com/google/brotli/blob/717514a67b3f8abf53365d4471a102a60fff8ef5/CMakeLists.txt#L138-L172) |
| 9 | **OpenSSL**，`crypto/x86_64cpuid.pl` 生成的 `OPENSSL_cleanse` | 引入 x86-64、C 调用约定、栈与寄存器的保持条件 | 指令语义推出 C 可消费的内存契约；另用 perlasm 生成同一翻译单元，比较含其他符号、节和重定位的完整对象。随后扩至 CPU 分派与 providers。[汇编生成器](https://github.com/openssl/openssl/blob/d94024ffc7e726566a6255228ad0a7de4cfc956d/crypto/x86_64cpuid.pl) |
| 10 | **zstd**，`lib/common/zstd_common.c` | 复用跨 C 文件调用，再复用 x86-64 指令语义和 C 调用约定 | 首文件的错误字符串连到 `error_private.c`。按配置覆盖 Huffman 汇编、编码器及并行压缩工作线程。[C 入口](https://github.com/facebook/zstd/blob/b022b64ea7d7577c4b3758d0449fb5f5a4606c60/lib/common/zstd_common.c) · [解码汇编](https://github.com/facebook/zstd/blob/b022b64ea7d7577c4b3758d0449fb5f5a4606c60/lib/decompress/huf_decompress_amd64.S) |
| 11 | **rtmpdump**，`librtmp/log.c` | 可变参数、stdio、共享日志配置与回调。按固定 libc 头文件决定需要的位域布局 | 覆盖格式化与日志状态的读写。进入 `librtmp/rtmp.c` 后覆盖真实 TCP 连接、部分收发与关闭，并按构建选择 TLS 后端。 |
| 12 | **krb5**，`src/util/et/et_name.c` | 用同一接口族检验调用者缓冲区与共享静态缓冲区的区别；随后引入动态模块生命周期 | 分别证明 `error_table_name_r` 和使用静态数组的 `error_table_name`。再从 support/com_err、k5crypto 推进到 krb5/GSSAPI，跟踪插件加载、查找、失败和卸载。[首文件](https://github.com/krb5/krb5/blob/534400f90221f3f5d1eb25520490aaa3a6d18eaf/src/util/et/et_name.c) · [插件加载](https://github.com/krb5/krb5/blob/534400f90221f3f5d1eb25520490aaa3a6d18eaf/src/util/support/plugins.c) |
| 13 | **OpenLDAP**，`libraries/libldap/threads.c` | 线程子系统的初始化、销毁与底层实现组合；复用游标、socket 与模块生命周期 | 首文件中的线程池启动、关闭和线程身份查询均有已验证提供方。整库从 liblber 的 BER 缓冲区推进到 libldap，再按配置验证 TLS、SASL 和插件。[线程入口](https://github.com/openldap/openldap/blob/17a29afe3f90dbbaf2a7ef8b75903c6f133273b5/libraries/libldap/threads.c) |

## 哪个项目承担通用功能

固定上游版本和按项目独立构建、检查已经可用（原路线图第 1、3 项）。每个新项目直接复用这两项。

- **证明引擎。** 提议引入按步数索引的分离逻辑，作为与 VCGen 并列的 Lean 库。Example 先检查两种引擎证明的函数可以相互调用，随后在 libpsl 的真实调用边验收。公开契约只依赖 `Machine`、`C99`。分离逻辑的 `SafeN` 排除任意有限步内的未定义行为。契约承诺终止时，要另证进度并接到 `WPTerm`。这样 nghttp3 可以从公开入口向下写契约，再按调用依赖组合函数体的证明。[框架功能 4、5、7](ROADMAP.md#2-framework-features)
- **翻译与源码更新。** 使用固定版本的 C 到 Lean 翻译器。先用 libpsl 手译文件校准，重生成后契约仍绑定原函数。上游升级时，逐项报告函数体、签名与配置的变动，并用上游独立构建的实际对象验收。nghttp3 的版本文件和 `nghttp3_ringbuf.c` 可作为第二组用例。[框架功能 9](ROADMAP.md#2-framework-features)
- **配置、链接与覆盖。** 用 nghttp3 的常规与 `DEBUGBUILD` 两种配置验证同一路径能产生不同函数体。函数标识保留翻译单元及 C 链接类别，多文件证明前检查内部符号隔离。可提前借用 OpenSSL 两个真实的 `static table_cmp` 作验收。交换链接顺序后，各自取得的函数地址仍须指向本单元的实现。[ASN.1 的定义](https://github.com/openssl/openssl/blob/d94024ffc7e726566a6255228ad0a7de4cfc956d/crypto/asn1/a_strnid.c) · [X.509 的定义](https://github.com/openssl/openssl/blob/d94024ffc7e726566a6255228ad0a7de4cfc956d/crypto/x509/x509_vpm.c)
- **线程。** nghttp3 首先验证应用线程共享库对象时的读写权限与同步交接。curl 的 `thrdpool.c` 提供真实的线程创建和退出用例，可提前验证这项通用能力，供 OpenLDAP 线程池及启用多线程的 zstd 复用。证明需要覆盖执行中的读、写、释放与同步顺序；只比较函数进入与返回时的内存，会漏掉中途的冲突。[curl 线程池](https://github.com/curl/curl/blob/f26b3ac90bb343fe426cab40ed775dd661248502/lib/thrdpool.c)
- **Socket。** 由 curl 的 `cf-socket.c` 首先引入 socket 的创建、连接、错误和关闭，并按调用参数约束收发缓冲区及部分读写。librtmp、libssh2 的实际传输路径复用它。nghttp3 的边界是 HTTP/3 字节、QUIC 接受的字节数和确认通知。[curl 的 socket 实现](https://github.com/curl/curl/blob/f26b3ac90bb343fe426cab40ed775dd661248502/lib/cf-socket.c) · [nghttp3 传输边界](https://github.com/ngtcp2/nghttp3/blob/27268d13047ce22e9849c74427bafd19688c3785/doc/source/programmers-guide.rst#L117-L150)

## 当前整库工作线：nghttp3

在上游提交 `27268d13` 的 Linux x86-64 CMake 构建中，常规配置和启用 `ENABLE_DEBUG` 的配置各有 32 个归档成员，包含固定子模块的 `sfparse.c`。两种共享库的导出都与公开头文件的 92 个函数名相符。两个 ELF 的直接动态依赖均为 `libc.so.6`；其导入中没有 socket 或 pthread 函数。`write` 用于向标准错误输出诊断。这里核对的是上游构建及符号名称，ABI 类型、Lean 生成对象和函数证明分别验收。测试、QPACK 命令行工具和其他平台配置另列清单。[上游构建单元](https://github.com/ngtcp2/nghttp3/blob/27268d13047ce22e9849c74427bafd19688c3785/lib/CMakeLists.txt) · [诊断路径](https://github.com/ngtcp2/nghttp3/blob/27268d13047ce22e9849c74427bafd19688c3785/lib/nghttp3_unreachable.c#L43-L74)

1. **先写调用者能用的定理。** 从公开头文件建立覆盖清单，宏包装映射到实际的 `_versioned` ABI。版本查询验证初始化、静态结构和字符串。第一条跨调用义务是“header 回调保留引用 → 库交还它的引用 → 应用仍能读取 → 应用最终释放”。先检查构造器能产生满足前提的真实状态，再仅凭公开契约推出整段用法。每个内部函数的前提由所有调用点推出，后置条件须足够支持后续操作，最后用真实函数体证明它。自定义分配器的有效期要覆盖最后一次释放。[回调与引用](https://github.com/ngtcp2/nghttp3/blob/27268d13047ce22e9849c74427bafd19688c3785/lib/includes/nghttp3/nghttp3.h#L2065-L2079) · [分配器有效期](https://github.com/ngtcp2/nghttp3/blob/27268d13047ce22e9849c74427bafd19688c3785/lib/includes/nghttp3/nghttp3.h#L1608-L1621)
2. **闭合解析和连接状态。** 从公开读取、写出、确认及销毁操作向下生成义务，按依赖组证明缓冲区、容器、sfparse、Huffman、QPACK、HTTP/3 流和连接。输入允许任意内容、截断和分段。覆盖回调失败、分配失败、致命错误后的销毁、部分接受，以及零字节 FIN。发送数据的生命周期跨越生成、传输接受及相应确认通知。[写出契约](https://github.com/ngtcp2/nghttp3/blob/27268d13047ce22e9849c74427bafd19688c3785/lib/includes/nghttp3/nghttp3.h#L2676-L2690)
3. **验证多线程客户端。** 对会修改连接的操作传递独占权限，允许经同步跨线程移交。独立连接可以在证明其可写内存不相交、共享数据及回调满足契约后并行。动态 `rcbuf` 的引用计数是普通整数，增减与最后释放需要协调；`DEBUGBUILD` 的全局日志回调也需要处理初始化后发布或同步更换。分别验证回调允许的保留操作与文档禁止的重入。并发提升定理须覆盖所有合法交错，顺序 `Safe` 单独登记。[引用计数](https://github.com/ngtcp2/nghttp3/blob/27268d13047ce22e9849c74427bafd19688c3785/lib/nghttp3_rcbuf.c#L81-L107) · [调试全局量](https://github.com/ngtcp2/nghttp3/blob/27268d13047ce22e9849c74427bafd19688c3785/lib/nghttp3_debug.c#L30-L59)

## 何时可以宣布完成

一个项目的每项配置都要有独立上游构建清单、与其逐一匹配的生成对象、完整 API/ABI 对照、公开及内部函数证明，以及外部调用的归属。库定理只向调用者要求上游接口确有依据的前提。整库验收时，待证内部函数和未验证的库依赖均须清零；并发、终止和资源释放按定理各自的保证验收。整仓进度还要覆盖可选实现、工具、测试和示例所需的语言与配置。

各库可以独立交付。Brotli 的 common 是适合尽早闭合的库边界；nghttp3 无需等待 OpenSSL 或 QUIC 实现；ngtcp2 的 OpenSSL 适配器和启用该后端的 libssh2 则须等待对应提供方。最终按实际 curl 构建及加载清单补齐传递依赖，先组合 libcurl 的公开 API，再组合命令行入口。每次进入 `main` 都要经过 `make build`、`make check`、`make check-external`、`make binary-equal`，包括 zlib 的原有验收。[构建目标](../Makefile) · [安全保证](SAFETY.md)
