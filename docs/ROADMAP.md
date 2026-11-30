# Verification Roadmap: Memory Safety of `curl` and Its Libraries

This document describes the strict shared-model projects and the Debian curl integration target. The whole-library zlib example documents its own semantics and source identity. [zlib example](../examples/zlib/README.md)

## 当前执行计划 · 先生成全部 Code，再按上游变动频率证明

当前实现为 14 个项目提供 Code 与 Safety 入口。共享工作区的 zlib 已覆盖固定树中全部 43 个 C 文件和 1 个汇编文件。在记录的配置下，完整重建使用 `make zlib-translate`，已提交代码使用 `make zlib-source-equal` 核对。[配置及覆盖范围](../examples/zlib/README.md#生成整个上游项目的-code)运行 `make agent-next` 获取实际可领取的下一项工作。[接手与验收](AGENT-WORK.md)

计划的审计基线为 `oss-proof` 的 `e2f6ff3`。第一项交付是**从干净检出一条命令生成 curl 和每个上游依赖整个源码仓库的 Lean Code**。所有项目一起通过翻译验收后，开始新增库证明。建议先做 **Brotli common → decoder**，争取拿到首个闭合的库定理。同时把 **libidn2 和 librtmp** 放在最早可开展的函数证明队列。它们的代码变动更少，整库验收还要等各自的依赖。已有的 zlib 和 libpsl 证明作为翻译与契约绑定的回归用例。[上次代码生成审计](CODEGEN-AUDIT.zh.md)

### 第一阶段 · 全源码自动生成

目标构建取自 `make pins` 和 `profiles/curl-debian.toml`。一个源仓库可以产出多个库。台账中分别标识源仓库、构建配置、可执行文件或共享库、对象和函数。证明覆盖这个配置下**整份库提供的代码**，包括 curl 自身从未调用的导出函数以及它们的内部实现。整仓生成以各上游固定源码树为分母。Debian 安全定理以该配置实际编译、链接和允许加载的代码为分母。两份清单用源码位置与构建实例关联。[目标与可信声明](../lean/projects/Curl/Target.lean)

| 交付顺序 | 实施工作 | 验收 |
| --- | --- | --- |
| 1. 建立可复现的构建和闭包 | 固定 Debian 包规则与 sysroot 快照、编译及链接工具、配置和 CPU 模型。按权威 pin 导入源码，依次应用两类补丁。在干净环境记录每次编译的工作目录、完整参数、生成输入和原始对象，保存静态归档成员、链接映射及 ELF 的依赖、符号版本和重定位。递归解析直接及传递依赖，枚举配置允许的 provider、SASL、Kerberos、第三方 NSS 等运行时模块，并和加载点核对。 | 每个目标对象与可加载模块都有源项目、构建命令和归属。每个未解析项都阻止闭包完成。系统中已安装的 curl、本地 sanitizer 构建和一次运行轨迹只用于发现差异。 |
| 2. 自动导入 C 和生成源 | 复用 `c2lean.py`，从捕获的编译参数解析每个 TU。保留宏展开后对应的来源、ABI、头文件依赖、内部链接身份、函数指针、全局初值与析构/构造入口。重放上游生成器，覆盖 gnulib、Unicode/PSL 表及其他生成 C。 | 目标清单中每个 C 编译实例都产生可 elaboration 的 Lean AST。同一路径在不同配置下分开登记。未知构造、属性丢失或含可执行代码的原样透传须有明确处理，静默遗漏即失败。 |
| 3. 自动导入汇编 | 上游 perlasm、预处理 `.S`、普通 `.s` 和 C 内联汇编共用来源清单。保留操作数、标签、节、对齐、数据、重定位、ABI、CPU 分派与 C 调用边界。用汇编器核对编码，给每个实际执行的指令绑定 `X86_64` 的语义入口。 | 每个目标汇编实例都有生成的 Code，和独立构建的**完整对象**按字节相等。OpenSSL `OPENSSL_cleanse` 的 97 字节是现有回归样本。验收覆盖整份 perlasm TU、zstd 汇编及实际闭包发现的其余汇编。 |
| 4. 自动生成项目 Code | 从 elaborated TU 和汇编 AST 派生函数标识、签名、函数体引用、导出、直接调用边及待解析的间接调用。为每一个函数生成项目 Code 条目。把审核过的契约按函数身份接入，尚无契约的条目显式为 `pending`。详情见下节。 | 两个独立干净目录用相同输入生成相同 Code 和对象。删除全部生成物也能重建。生成过程不要求手译函数、不要求预先人工补齐契约。 |
| 5. 建立全量验收命令 | 拟新增 `make generate-code` 与 `make check-codegen`。前者从 pins、源码、构建配置及已有 Code 注解生成所有项目，后者对独立目标构建逐对象比较、核对函数清单并重放链接检查。缓存键包含源码与补丁、传递头文件、生成器及其输入、编译器、参数、翻译器、Lean 工具链。各 TU 可并行处理。 | 从空缓存和热缓存都通过。故意破坏一个输入、删产物、改变头文件、加入未知指令、交换两个同名 static TU，均能触发正确重建或非零退出。空清单、失效 TSV、同名覆盖、缺对象和无法归属的导入都不能通过。 |

**整仓生成的验收范围。** 从每个 pin 的完整源码树、固定子模块及上游构建产生的源码枚举实现，包括库、命令行、可选后端、头文件内联函数、平台分支、工具、测试和示例。对每个实现记录源码位置、条件和生成的 Lean 定义。用上游配置矩阵覆盖条件编译的不同实现，核对文件清单和定义清单，防止一个文件生成了一个分支就报全覆盖。非代码资源单列；属于其他语言、指令集或尚无构建配置的源码保持待生成，补齐相应后端或配置才能达到整仓生成 100%。运行一个构建脚本能验证它的产物，脚本自身的翻译进度另外记录。

以固定 zstd 源树为例，共有 **150 个受版本控制的 `.c` 文件**。当前扫描只覆盖 `lib/common` 和 `lib/decompress` 中的 **12 个**。`lib/compress/zstd_compress.c`、`programs/zstdcli.c`、`tests/zstreamtest.c` 都属于整仓生成范围。跨项目现有证据是 2,129 对历史扫描对象相等，仍需按每个配置与独立构建对照。分别报告整仓源码生成覆盖率和 Debian 对象匹配率。[历史审计](CODEGEN-AUDIT.zh.md) · [当前扫描选择](../scripts/translate-sweep.py)

闭包扩展可能改变排序。当前 14 个 pin 是起点。比如本机发行版的 libpsl 链接 libidn2 和 libunistring，本地 sanitizer 构建的 libpsl 只列出 libc。发行版的 librtmp 还链接 GnuTLS、hogweed、nettle、GMP 和 zlib。必须以指定的 Debian 构建锁定实际后端，沿每条边补 pin、翻译及独立证明。包括 SASL 插件、p11-kit、libtasn1、libffi、keyutils 或编译器运行时在内，凡目标实际执行且在既定可信边界之外的代码都适用此规则。对动态加载，最终定理显式实例化由已验证模块组成的环境，并证明查找、加载失败及卸载后的行为。若目标允许加载来源未知的模块，须补上该模块的源码和证明，或把相应结论明确表述为有条件定理。[依赖和模块环境设计](DESIGN.md) · [Debian libcurl 包信息](https://packages.debian.org/sid/libcurl4t64)

### Code 的所有权与日常工作流

- **框架**继续使用两个独立 Lake 库 `C99` 和 `X86_64`。各项目共用执行语义、ABI、内存模型和证明规则，框架不引用项目。
- **函数体和契约在同一个 Code 文件中。** 上游源目录决定 `Code/<目录>/<单元>.lean` 的位置。函数声明直接写调用者的前置与后置条件，紧接函数体的类型化声明提供所有权契约与签名证据。项目的 `Code.lean` 汇总来源和审核状态。
- **绑定和证明一起升级。** 身份在模块、TU、C 链接类别和符号名内唯一。外部 ABI 另核对符号版本。签名变化、同型参数换序、函数删除、重复绑定或已审核条目失去目标时，报告具体差异。函数体或契约变化时重检其证明和传递调用者。`Proofs` 引用具体 Code 的 `BodyValid` 或汇编等价义务，`Safety` 汇总内核通过的条目。真实的两个 OpenSSL `static table_cmp` 用来验证链接顺序及函数指针的选择。
- **验证契约确实对调用者有用。** 复用 `~/zlib-lean-work` 的公开头文件/ABI 覆盖检查，逐条核对原契约的强保证。例如 `zlibVersion` 的调用者须能从公开 Code 取得可读且 NUL 结尾的字符串。待写契约与待证函数分别计数。生成器不得用恒假前提或弱化后的后置条件换取完成数。[可重放的 zcfree 原型](repro/codegen-zcfree.sh) · [所有权逻辑与函数体证明](../lean/framework/C99/Logic/Spec.lean)

### 证明优先级 · 先做变动少且依赖齐备的库

在 **2025-11-25 至 2026-11-25（UTC，含端点）** 统计各项目**当前 pin 的上游历史**。下表的“触及 C 文件”是对本仓库已有扫描的源路径逐个查询、按提交 SHA 去重的结果。它能比较同一批实现要随上游重做多少次。头文件、汇编、生成数据和未被旧扫描收录的文件尚未计入。全量清单产出后重算这些项，再按 ABI 和契约变化校正排序。固定 pin 上完成一个证明波次，升级另做差异重放。

| 候选 | 观察期内全仓提交 | 触及已扫描 C 文件的不同提交 | 首批可交付工作 |
| --- | ---: | ---: | --- |
| librtmp | 0 | 0（5 个 C 文件） | 先做 AMF、包和缓冲处理。整库等待目标所选 TLS/加密库和 zlib 的证明。官方仓库 HEAD 与 pin 相同，最后提交日为 2025-11-14。[上游](https://rtmpdump.mplayerhq.hu/) |
| libidn2 | 16 | 1（12 个 C 文件） | 先做 Punycode、边界与查表。将实际编入的 gnulib、Unicode 表或独立 libunistring 一并纳入验收。[上游历史](https://gitlab.com/libidn/libidn2/-/commits/66cd602a365296d567ee85dbdf59c1d7ef8135c6) |
| Brotli | 190 | 16（12 个 C 文件） | **首选的完整库证明**。先 common，再 decoder。本地构建确认 decoder 依赖 common。按目标产物补齐两库全部函数。[上游版本](https://github.com/google/brotli/releases) |
| libpsl | 68 | 17（2 个 C 文件） | 接回已有 lookup 和 PSL 查询证明。对列表数据建立通用不变量并校验每次生成的数据。按目标构建消除 IDN 依赖。[上游版本](https://github.com/rockdaboot/libpsl/releases) |
| zstd | 355 | 35（12 个 C 文件） | 可提早写通用表、边界和解码器证明。完整 libzstd 必须核对目标 DSO 的编码及其他导出和 x86 汇编。[上游版本](https://github.com/facebook/zstd/releases) |
| zlib | 388 | 99（15 个 C 文件） | 有最多可直接复用的本地工作，适合作为一键生成与 pin 升级回归。libssh2 或 librtmp 的闭合被 zlib 阻塞时提高优先级。[上游版本](https://zlib.net/) |

排期也参考正式发布节奏。例如 2024-11-25 至 2026-11-25 按 GitHub 正式 Release（排除草稿及预发布，维护分支各计一条），zlib 和 zstd 各 2 条、Brotli 4 条、libpsl 5 条、curl 15 条。zlib 虽然发版少，其固定源码在开发分支上仍有较多改动。按 pin 统计提交，再结合实际采用的发布分支排期，能区分这两种维护成本。[zlib Releases](https://github.com/madler/zlib/releases) · [zstd Releases](https://github.com/facebook/zstd/releases) · [Brotli Releases](https://github.com/google/brotli/releases) · [libpsl Releases](https://github.com/rockdaboot/libpsl/releases) · [curl Releases](https://github.com/curl/curl/releases)

**复算方法。** 用 `make pins` 取得 SHA。对于 GitHub 上游或含相同 SHA 的上游镜像，按 SHA、上述 UTC 时间范围及每个源文件的 `path` 分页查询 commits，合并结果后对 SHA 去重。去掉路径可得全仓活动。librtmp 直接读取官方 Git 历史。待完整构建清单建立后，更新目录或文件集合，保留本次分母以便比较。[GitHub commits API](https://docs.github.com/en/rest/commits/commits#list-commits) · [libidn2 对应 SHA 的镜像](https://github.com/libidn/libidn2/commit/66cd602a365296d567ee85dbdf59c1d7ef8135c6)

### 证明波次与整库验收

| 波次 | 涉及项目和次序 | 进入下一里程碑的证据 |
| --- | --- | --- |
| 1. 依赖已就绪的库和稳定库的纯函数 | 从 Brotli common/decoder 起步。libidn2、librtmp 先取独立函数。libpsl 接续已有证明。遇到外部调用，把具名义务挂在当前库，优先完成已就绪的库。 | 首个库的全部目标函数已绑定契约，`<library>_safety` 对任意链接该库的程序及所有满足契约的调用者成立，内核重放成功，`unproven = []`，外部非可信导入均有已验证提供者。 |
| 2. 补齐稳定库的依赖 | 从目标闭包排入 libunistring/Unicode 支撑、zlib、zstd、所选加密后端的叶子（例如启用时的 GMP → nettle/hogweed）。完成这些依赖已就绪的 libidn2、libpsl 或 librtmp。若某叶子解锁多个库，排在同等变动频率的候选之前。 | 各 DSO 及静态嵌入的实现都能追溯至具体证明。更换一版数据表，只需重跑生成和数据不变量即可复用通用算法证明。 |
| 3. 协议、认证和通用服务 | 做 nghttp2、nghttp3 的独立协议库与 ngtcp2 核心。ngtcp2 的 OpenSSL 适配层在两端均就绪后完成证明。krb5 从 support/com_err、k5crypto 起步，再到 krb5/GSSAPI。OpenLDAP 从 liblber 到 libldap。依照真实依赖插入 SASL、已启用插件及其他新发现项目。 | 解析、状态机、部分 I/O、失败返回和回调都在各自库的定理内。本波能独立关闭的库先交付。 |
| 4. 加密、汇编和上游活动高的集成 | OpenSSL 分族证明基础例程和汇编，再组合 libcrypto、provider 和 libssl。任何为早期库所需的提供者可提前。libssh2 整库接入已证 crypto/zlib，关闭 ngtcp2 的适配层、剩余 LDAP/GSSAPI、librtmp 和配置启用的 GnuTLS 依赖链。 | 每种 CPU 分派选择有覆盖，汇编的 ABI 与 C 的内存/返回契约相接。动态模块初始化、符号查找和生命周期都有具体证明。 |
| 5. libcurl 与命令行 | 对 libcurl 本身证明导出的 API、协议、取消/超时、回调、解析器和线程清理。再从各库的有效契约表推导 libcurl 和命令行 `main` 所需的前提。 | 先交付 `curl_lib_safety`，再交付目标环境下的 `curl_cli_safety`。终止性（目标规定的有限 OS 预算）和无泄漏按可信声明分别验收。 |

在同一观察期，中后段各项目的全仓提交数如下。krb5 为 124，nghttp3 为 309，OpenLDAP 为 475，nghttp2 为 847，ngtcp2 为 897，libssh2 为 944，OpenSSL 为 3,400，curl 为 3,606。每次选取下一库时先检查依赖就绪情况，然后比较实际目标文件变动、能解锁的下游及已有证明复用量。库内用现有风险工作表决定先证哪个函数。互相递归或通过回调相互依赖的函数按强连通分量一起证明。若首批数据改变顺序，记录选择理由及受影响的库。[函数工作表](WORKLIST.md)

### 贯穿各波的证明工作与完成条件

1. **先检验语义能表达所需结论。** 在全量生成验收后，优先选可覆盖指针所有权、跨 TU 静态函数、回调、一个真实线程同步路径和一族 SIMD/AES 指令的样本。在既定 TCB 预算内分别补上 strict C17 的有效类型、`restrict`、原子/线程内存序及数据竞争检查，以及内联汇编的语义。线程义务按所有库的创建、同步及共享内存路径登记，覆盖合法的并发客户端、退出及取消。未覆盖的构造在进度表中单列。发现 UB 就按仓库规则修补并针对 patched 源码重建和重证。[语义和证明框架](DESIGN.md) · [严格安全规则](SAFETY.md)
2. **每个函数都走同一条可复查路径。** 从 Code 的签名和契约派生证明义务，组合直接被调用函数的契约，检查可能的间接调用目标。自动处理简单路径，人工补循环不变量、别名与并发协议。证明关联具体函数体及契约版本。全局初值和链接事实从真实目标程序构造推导，不能作为永久假设。
3. **每库报告可核对的进度。** 分别报预期/已生成/对象一致的 C 与汇编实例数，以及总函数、缺契约、缺主体证明、挂起导入、缺语义、已内核验证的函数数。台账由构建清单与 Lean 环境生成。每个固定 pin 的所有函数从第一天入账。库定理显式列出待证假设，列表只缩小。升级发现的新函数建立新基线并显示差异。空假设列表和覆盖率 100% 必须同时成立。
4. **按测量值安排人力。** 首个闭合库之后，用已有路线图的分层样本规模（300 个 C 函数、10 个汇编例程），记录各类自动闭合率、人工契约/证明时间、中位数及高分位耗时、冷/热重建和升级重证成本。用全量清单按类别外推，把模型开发与函数证明的成本分开。未取得这些数据前，以交付里程碑排期。
5. **最终放行。** 每个 peer 库在固定构建下对所有遵守 API 契约的调用者安全，所有模块已验证，实际链接闭合，严格 C17 无 UB 且没有数据竞争，证明不带尚未验证的函数假设。独立目标构建的全部对象匹配，执行 `make build`、`make c-equal`、`make asm-equal`、`make check-tcb`、`make check-kernel`。修改过的补丁须通过干净上游的顺序 `git am`。可信边界保持在 glibc/内核模型、C99/x86-64 语义与编译工具链。全库零 `sorry`、零自定义公理，审阅公开前置条件是否覆盖合法调用。

**下一个可交付改动**是把 `translate-sweep.py` 接到实际构建清单，修正失败退出码和缓存失效，并将 zlib 已贯通的源码翻译和对象检查扩到完整闭包，逐对象对照 Debian 独立构建。第一阶段须分别通过每个上游的整仓生成验收，以及 Debian 构建闭包的对象验收。

---

## Historical baseline and milestone references (2026-11-26)

The sections below record the earlier measurements, proof targets and stop numbers referenced by
the design. Use the execution sequence above for new translation and proof work.

Targets are peers. Each library gets its own theorem `<library>_safety` — in every program that links
it, every function meets its spec for any caller — and the `curl` command-line tool gets
`curl_cli_safety`, derived from the libraries' theorems. No target is the root of the others.

## Target Configuration

- **Distro & Flavour**: Debian official `curl` package (`debian/rules`, OpenSSL flavour) on `x86_64-unknown-linux-gnu`.
- **Configure Flags** (stored in [`profiles/curl-debian.toml`](../profiles/curl-debian.toml)):
  `--disable-dependency-tracking`, `--enable-symbol-hiding`, `--enable-versioned-symbols`, `--enable-threaded-resolver`, `--with-lber-lib=lber`, `--with-gssapi=/usr`, `--with-nghttp2`, `--with-ngtcp2`, `--with-nghttp3`, `--with-ca-path=/etc/ssl/certs`, `--with-ca-bundle=/etc/ssl/certs/ca-certificates.crt`, `--without-libssh`, `--with-libssh2`, `--with-openssl`.
- **Compiler Baseline**: `Ubuntu clang version 21.1.8 (6ubuntu1)`, `--target=x86_64-unknown-linux-gnu`, C17 (`-std=gnu17`).

## Pinned Upstream Repositories (14 Repos)

Authoritative commits and patch pointers live in `projects/sources.toml`:

| # | Repository | Pinned Commit | Role & ISA | Patch Series | Wave |
| :-: | :--- | :--- | :--- | :--- | :-: |
| 1 | `curl` | `f26b3ac90bb343fe426cab40ed775dd661248502` | `curl-cli` + `libcurl` (C99) | `patches/curl-strict.patch` `[1/1]` | 7 |
| 2 | `zlib` | `617e19a81f38c15ff04de9f86882f42ad8a8ffd1` | DEFLATE / gzip (`zlib-lean` parity, C99) | `patches/zlib.patch` `[1/6..6/6]`, `patches/zlib-strict.patch` `[1/1]` | 1 |
| 3 | `openssl` | `d94024ffc7e726566a6255228ad0a7de4cfc956d` | `libssl` + `libcrypto` (C99 + ELF x86-64 ASM) | `patches/openssl-strict.patch` `[1/2..2/2]` | 0, 5 |
| 4 | `brotli` | `717514a67b3f8abf53365d4471a102a60fff8ef5` | Content decoding (`libbrotlidec` + common, C99) | — | 2 |
| 5 | `zstd` | `b022b64ea7d7577c4b3758d0449fb5f5a4606c60` | Content decoding (C99 + `huf_decompress_amd64.S`) | `patches/zstd-strict.patch` `[01/13..13/13]` | 2 |
| 6 | `nghttp2` | `03fe9f52bfddb89b758d5e7ed0f4103b8c60a937` | HTTP/2 framing & HPACK (C99) | — | 3 |
| 7 | `nghttp3` | `27268d13047ce22e9849c74427bafd19688c3785` | HTTP/3 framing & QPACK (C99) | — | 4 |
| 8 | `ngtcp2` | `2ad2b84d395b6afeebf881dc71e252d7c422bd16` | QUIC + `ngtcp2_crypto_ossl` (C99) | — | 4 |
| 9 | `libpsl` | `88331dae18f1824ab033f7e77880cf65814fc21a` | Public Suffix List (C99) | `patches/libpsl.patch` `[1/1]`, `patches/libpsl-strict.patch` `[1/2..2/2]` | 1 |
| 10 | `libidn2` | `66cd602a365296d567ee85dbdf59c1d7ef8135c6` | IDNA2008 domain normalization (C99) | `patches/libidn2-strict.patch` `[1/1]` | 1 |
| 11 | `libssh2` | `dd1546700d0ed8ff7138bc1ccc288286fb3ab2b4` | SCP / SFTP transport (C99) | — | 6 |
| 12 | `rtmpdump` | `138fdb258d9fc26f1843fd1b891180416c9dc575` | RTMP protocol (`librtmp`, OpenSSL backend, C99) | — | 6 |
| 13 | `krb5` | `534400f90221f3f5d1eb25520490aaa3a6d18eaf` | GSSAPI / Kerberos auth (C99) | `patches/krb5.patch` `[1/1]`, `patches/krb5-strict.patch` `[1/3..3/3]` | 6 |
| 14 | `openldap` | `17a29afe3f90dbbaf2a7ef8b75903c6f133273b5` | `libldap` + `liblber` (C99) | `patches/openldap-strict.patch` `[1/1]` | 6 |

## Translation measurements and proof worklist from 2026-11-26

The November 26 sweep measured the following groups with the scripts available at that time.

**A. Translate everything, automatically (no proofs).**
`scripts/c2lean.py --self-contained` emits a `.c` file together with the header declarations it
uses; `scripts/translate-sweep.py --obj <lib>` reports, per file, three stages: translated,
elaborates in Lean, object file byte-identical to upstream's.

| Step | Scope | Acceptance | Status |
| :--- | :--- | :--- | :--- |
| A1 | zlib | 15 / 15 files byte-identical | **done**: 15 / 15 files, 10,834 lines |
| A2 | libpsl, brotli (decoder), zstd (decoder), nghttp2 | the three numbers per library; causes of failure counted and fixed in descending order | **done**: 52 / 52 files |
| A3 | libidn2, nghttp3, ngtcp2, libssh2, curl, OpenLDAP, krb5, OpenSSL | the same table for every library | **done**: 2,129 of 2,129 files byte-identical (table below) |

State on 2026-11-26, from `make translate-report`: files selected by that sweep, elaborated
in Lean, and compared with upstream source recompiled under the sweep flags.

| Library | Files | Lines | Translated | Elaborate | Byte-identical |
| :--- | ---: | ---: | ---: | ---: | ---: |
| zlib | 15 | 10,834 | 15 | 15 | 15 |
| libpsl | 2 | 2,478 | 2 | 2 | 2 |
| brotli (decoder) | 12 | 4,834 | 12 | 12 | 12 |
| zstd (decoder) | 12 | 8,491 | 12 | 12 | 12 |
| nghttp2 | 26 | 23,467 | 26 | 26 | 26 |
| nghttp3 | 32 | 19,936 | 32 | 32 | 32 |
| ngtcp2 (with its OpenSSL glue) | 48 | 35,014 | 48 | 48 | 48 |
| libidn2 (the 12 files kept in its repository) | 12 | 3,342 | 12 | 12 | 12 |
| libssh2 | 30 | 41,081 | 30 | 30 | 30 |
| libcurl | 193 | 155,100 | 193 | 193 | 193 |
| curl tool | 60 | 36,844 | 60 | 60 | 60 |
| OpenLDAP (liblber, libldap) | 90 | 51,540 | 90 | 90 | 90 |
| krb5 (support, com_err, k5crypto, krb5, gssapi) | 456 | 127,592 | 456 | 456 | 456 |
| OpenSSL (libcrypto, libssl, providers, legacy module) | 1,136 | 490,215 | 1,136 | 1,136 | 1,136 |
| librtmp | 5 | 7,691 | 5 | 5 | 5 |
| **total** | **2,129** | **1,018,459** | **2,129** | **2,129** | **2,129** |

The file lists and flags of OpenLDAP, krb5, OpenSSL, librtmp and the curl tool come from their
configured build trees (`scripts/translate-libs.json`).

The table includes the 61 C files that the builds generate (error tables, `der_*_gen.c`,
`tool_hugehelp.c`); they are read from the configured build trees. Not in the table: libidn2's
`data.c` and its gnulib / unistring sources, and OpenSSL's 45 perlasm-generated assembly files,
which go through the assembly path (`make asm-equal`).

The last 57 files needed 31 more fixes (2026-11-26, second round): `restrict`, `__int128`, vector
types, inline assembly inside statement expressions, tentative definitions, function types as
operands of `__builtin_types_compatible_p` (curl's `typecheck-gcc.h`), typedefs of function types,
unprototyped declarations, `#pragma weak`, `constructor` / `destructor`, `may_alias`, and a table
whose AST is 3.2 GB. Three of them were silent losses that the object comparison could not always
see and that are now carried or refused: `aligned` on an unnamed struct behind a typedef (the size
of krb5's AES context was wrong in the model), `long long` printed as `long`, and `restrict`.

Rate of translator and DSL fixes: about 16 for the 39,000 lines of A2 (0.4 per 1,000 lines), 15
for the next 96,000 lines (0.15 per 1,000), 12 for the 158,000 lines of libidn2 and libcurl (0.08
per 1,000), 9 for the 210,000 lines of OpenLDAP, krb5, the curl tool and librtmp (0.04 per
1,000), 4 for the 483,000 lines of OpenSSL (0.01 per 1,000).

**Translated is not yet modelled.** These constructs are in the AST, the DSL and the C printer —
so the files translate and compile to the same object code — but the semantics has no rule for
them yet. A program that reaches one is stuck, which the semantics counts as undefined behaviour,
so nothing can be proven about it wrongly; a function that uses one cannot be proven until the
rule exists. Rules are added when the worklist reaches such a function.

| Construct | State in the semantics |
| :--- | :--- |
| compound literal `(T){…}`; brace initialiser of a local | no rule |
| `.member = …` designator (unions) | no rule in static initialisers |
| member of a C11 anonymous struct / union | member lookup does not look inside |
| bit-field | modelled: layout (x86-64 SysV, checked against Clang), reads with the integer promotions, writes; the bytes a field touches must be initialised before it is read or written |
| `_Bool` | modelled: conversion to 0 / 1, reads (a byte other than 0 or 1 is a trap), writes |
| `__asm__` statement (`cpuid`, `bswap`, `rorl`, …), also inside a statement expression | no rule; to be given by the CPU model |
| byte-string literal that is not UTF-8 | static initialisers modelled; as an expression, no rule |
| `__func__` | no rule |
| struct / union `aligned(n)` | modelled (layout) |
| `offsetof` | modelled |
| `_Generic` | resolved by the translator: the program contains the selected alternative |
| `float` / `double` / `long double` and floating constants | types and sizes only; no rule for reading, writing or converting |
| statement expression `({ ... })` with declarations, `if`, expressions and `__asm__` | no rule |
| C11 atomic builtins, GNU `__atomic_*` builtins; `__builtin_types_compatible_p` | no rule |
| `__int128`; GNU vector types with `__builtin_shufflevector` and the `__builtin_ia32_*` calls behind the SSE / AVX intrinsics | types, sizes and alignments only; no value model |
| `restrict` | kept on objects, members and parameters of definitions (where C17 6.7.3.1 gives it a meaning), transparent to the semantics: the aliasing it forbids is **not** checked (same open decision as effective types, below) |
| `long long` | a type of its own with the representation of `long` (the two were one type in the AST before) |
| tentative definition (`T x;` then `T x = …;`) | modelled: one object per translation unit (C17 6.9.2) |
| function declared without a prototype, `T f()` | modelled as a function with a variable argument list and no fixed parameter |
| `constructor` / `destructor`; `weak` and `#pragma weak` | restated for the compiler; the model neither runs code before `main` or at exit, nor lets the address of a weak function be null |
| packed struct | layout modelled (members get alignment 1); access through the member type has no rule |
| `volatile` | kept for the C printer; transparent to the semantics (every access is modelled anyway) |
| typedef with `aligned(n)`; `_Atomic(T)` | type and layout only; no rule for access |
| `va_arg` | no rule |
| `transparent_union` (glibc's `__SOCKADDR_ARG`) | not restated: Clang's AST shows the conversion of the argument as a compound literal, and the program contains that |
| `may_alias` | restated for the compiler on a declaration of the struct tag; says nothing in the memory model, which has no effective types (see below) |
| unnamed `enum` nested in a struct or function | its constants are declared at file level and have their values; objects of it get the type `unsigned int` |
| struct defined inside another struct or a function | declared at file level, before its user |
| typedef of a function type, `typedef R F(P);`, and `F *` | declared with `c_typedef_fn`; `F *` is the function pointer type and prints as written |
| table whose initialisers expand to gigabytes of AST (krb5 `aestab.c`: 12 tables, 3.2 GB) | initialisers longer than 16 AST nodes are written as their values (they are integer constant expressions; the object file is the check) |

Found while doing this: the memory model is byte-based and does not track effective types, so it
cannot show the absence of strict-aliasing violations (C17 6.5p7). That is part of "no undefined
behaviour under strict C17" and is not covered yet; it needs an owner decision (model effective
types, or state the theorem for `-fno-strict-aliasing`).

**B. Order the proofs by risk.** `scripts/worklist.py` scores every function from countable
facts — patched for UB, sanitizer finding inside it, parses untrusted input, amount of raw memory
work — and writes `docs/WORKLIST.md`. State on 2026-11-26: every library of the sweep is scored,
30,181 functions: 117 in tier 1 (patched or with a sanitizer finding), 19,984 in tier 2 (in a
file that parses untrusted input), 10,080 in tier 3. Not scored: the functions of curl's `doh.c`
that follow `doh_probe_run` (the `curl_easy_setopt` type-check macros make that one function 400 MB
of AST).

**C. Prove in worklist order.** Patched functions first, then parsers of untrusted input, then the
rest of each library until its `unproven` list is empty. Rules are added to `lean/framework/C99/Logic/` only
when a worklist function needs them. After the first 20 worklist functions: report functions per
session and project the remainder.

The stop points below remain the description of what each milestone means.

## Where we are

| | Count |
| :--- | --: |
| Functions in the closure (measured from the built libraries) | ≈ 30,000 |
| Functions with a verified body in the new framework | 63: `zutil.c` and `lookup_string_in_fixed_set.c` (whole files, 15), `inflate.c` (16 of its functions: the state check, the reset / init / end family, `inflatePrime`, the accessors, `inflateGetDictionary`, `syncsearch`), `psl.c` (32 of 52: the public query functions `psl_is_public_suffix*`, `psl_*registrable_domain`, `psl_is_cookie_domain_acceptable`, the IP-literal and ASCII predicates, the punycode encoder, the accessors) |
| Functions on the worklist | 30,181 (tier 1: 117) |
| Upstream files with a `*_safety` theorem and an empty `unproven` list | 2 of ≈ 2,500 |
| UB sites found by sanitizers / patched | 161 / 61; found while proving: 2 (zlib `inflateSync`: `NULL + 0`, strict; `is_ip6` in libpsl: a string with more than eight groups is taken for an IP address, and the group counter overflows on a 4 GiB input; both reproduced through `psl_is_cookie_domain_acceptable` on the pinned build, fixed in `patches/libpsl.patch`) |

## Stop points

Each row says what is delivered, the check that tells you the stop is reached, and what you hold if
you stop there.

### Stop 0 — Logic core and first library file · **reached 2026-11-25**

- **Delivered**: `lean/framework/C99/Logic/` (step-indexed safety, ownership heaplets, spec table with
  `table_valid`, adequacy `entry_safe`, scalar rules, libc allocator specs, the `c_steps` executor);
  `Zlib.ZutilSafety.zutil_safety`; the recursion / callback self-test `C99.Logic.SelfTest.run_safe`;
  `Curl.curl_cli_safety` (adequacy at `main`). No trusted file changed.
- **Check**: `make build`, `make check-tcb`, `make check-kernel` pass; `#print axioms` on the three
  theorems lists only `propext`, `Classical.choice`, `Quot.sound`.
- **If you stop here**: a kernel-checked proof that upstream `zutil.c` is memory safe in any program,
  at about 2 Lean lines per C line instead of 21; and a logic in which recursion, callbacks and
  borrowed pointers are proven to work.

### Stop 1 — Memory shapes · in progress

- **Done**: read-only global data as a persistent sub-frame; reading an array element in the frame;
  `?:`, `&&`, `||` on symbolic integers; signed `int` arithmetic with its no-overflow obligation;
  arithmetic normalisation (`c_norm`); `while` / `for` loops with an invariant (`c_loop`, exercised in
  the self-test); list-form tables; `lake exe proof-examples status`.
  Read-only buffers as a condition on the caller's frame (`FnSpec.ro`): never owned by the callee,
  free to alias; pointers into byte buffers (arithmetic, comparison, difference, `*p`, `p[i]`, `++`,
  `+=`); `switch` on a symbolic value; `continue`; shifts; calls that hand over several atoms and
  take symbolic pointer arguments (`c_call`); joining paths after an `if` or an inner loop (`c_join`).
  Targets reached: zlib `zError` — **the `unproven` list of `zutil.c` is empty**; libpsl
  `lookup_string_in_fixed_set.c` — **all ten functions, `unproven` empty**
  (`Libpsl.LookupSafety.lookup_safety`), including the nested loops of `LookupStringInFixedSet`.
- **Measured on libpsl** (135 lines of C): 430 lines of body proofs (3.2 : 1), 166 lines of specs,
  816 lines for the whole file; the previous proof of the same file is 5,046 lines (37 : 1). The gate
  below is passed.
  Owned arrays of any scalar element (`arr`, with per-element contents): local array declaration,
  `a[i]` read and write, scope exit, clean unsigned `++` / `--`; exercised by the self-test function
  `fill` (a `for` loop that fills a local `unsigned short[8]`, then a read at a masked index).
- **Remaining work**: pointers into owned arrays (`p = a; *p++ = …`) and owned byte buffers passed to
  callees; struct-field rules with generated layout facts; mutable globals; `goto`, `do`-`while`;
  deriving `Linked` / `Globals` facts from `initProg` instead of assuming them.
- **Remaining target**: zlib `inflate_table`.
- **Check**: `Zlib.ZutilSafety.unproven = []` ✔; `Libpsl.LookupSafety.lookup_safety` exists ✔; the
  Lean-to-C line ratio of the targets is recorded ✔ (zutil 2.2 : 1, libpsl lookup 3.2 : 1).
- **Gate**: if the ratio on these targets is above ≈ 10 : 1, the rules are reworked before going on.
- **If you stop here**: two upstream files fully verified, and a measured answer to whether the
  executor scales from straight-line code to loops over buffers.

### Stop 2 — Census (runs alongside Stop 1; no proofs)

- **Work**: the exact list of libraries and loadable modules the target links or can load — each
  becomes a pinned project whose source is imported (`docs/DESIGN.md` §8.5); static link with section
  garbage collection under the constant CPU model → the functions and assembly instructions that
  actually need proofs; translator run over every translation unit →
  coverage by construct; the ≈ 300 libc symbols → contract table skeleton.
- **Check**: `lake exe proof-examples status` (exists; today it lists the translated units) prints, per
  project: functions total / translated / specified / verified, and C lines for each.
- **If you stop here**: the real size of the problem, replacing the estimates in `docs/DESIGN.md` §1.

### Stop 3 — Sample and cost model · the go / no-go

- **Work**: 300 functions drawn at random across all projects, plus 10 assembly routines, taken
  through the unit loop (spec → `c_steps` → residual goals) by agents.
- **Check**: a table of automatic rate, proof lines per C line and cost per function, with spread, by
  project.
- **Gate**: fewer than about half the sampled functions closing without hand-written steps means the
  method changes before any fan-out. Otherwise total cost ≈ (functions from Stop 2) × (cost per
  function), and that number decides how far down this list to go.
- **If you stop here**: a defensible estimate for every later stop — the first point at which a
  duration can be stated honestly.

### Stop 4 — `zlib_safety`

- **Work**: the inflate path (`inflate.c`, `inftrees.c`, `inffast.c`, `adler32.c`, `crc32.c`,
  `zutil.c`), then the rest of the library.
- **Check**: `Zlib.zlib_safety` with an empty `unproven` list; `make c-equal` byte identity for every
  zlib unit.
- **If you stop here**: the first whole library proven memory safe for all clients.

### Stop 5 — Small libraries, one theorem each

brotli (decoder), zstd (decoder), libpsl, libidn2, nghttp2, nghttp3 — in any order, in parallel.

- **Check** (per library): `<Library>.<library>_safety` with an empty `unproven` list.
- **If you stop here**: seven libraries each independently proven; none of these results depends on
  another or on `curl`.

### Stop 6 — Threads

- **Work**: the per-byte permission machine `C99/Conc.lean` (trusted, needs the budget decision), the
  lifting theorem, byte-granular ownership.
- **Check**: curl's resolver pool (`thrdpool.c`, `thrdqueue.c`, `vdns/asyn-thrdd.c`,
  `curl_threads.c`) proven `ConcSafe`, or a concrete race exhibited.
- **If you stop here**: the only concurrent code in the closure is settled, one way or the other.

### Stop 7 — `curl_lib_safety`, then `curl_cli_safety`

- **Check**: `Curl.curl_lib_safety` (libcurl) and `Curl.curl_cli_safety` (the tool) with hypothesis
  lists that mention only functions of libraries not yet finished.
- **If you stop here**: curl's own 176k lines are proven; what remains assumed is a named list of
  functions in OpenSSL, krb5, OpenLDAP, libssh2 and ngtcp2.

### Stop 8 — ngtcp2, libssh2, OpenLDAP (liblber, libldap), krb5

- **Check** (per library): its `*_safety` theorem with an empty `unproven` list.

### Stop 9 — OpenSSL, C code

libssl first, then libcrypto by family (ASN.1 / X.509, EVP and providers, bignum, record layer).

- **Check**: `OpenSSL.openssl_safety` whose `unproven` list contains assembly routines only.

### Stop 10 — Assembly

The OpenSSL x86-64 modules selected by the fixed CPU feature set, and zstd's Huffman decoder.

- **Check**: `make asm-equal` byte identity for every module; the `unproven` lists of OpenSSL and zstd
  are empty.

### Stop 11 — Closing

- **Work**: audit of the libc tier (differential tests of every contract); every hypothesis list
  empty; then termination and leak-freedom as separate theorems.
- **Check**: `curl_cli_safety` has no hypothesis about any function; `lake exe proof-examples status` shows
  verified = total for every project.

## What decides how far this goes

Stops 0–3 are sized: they are framework and measurement. Stop 3 produces the cost model; before it,
no duration for Stops 4–11 is stated here because none would be real. After any stop from 4 on, what
exists is a set of unconditional library theorems plus theorems whose remaining assumptions are
explicit lists of function names.

## Decisions still open

Listed in `docs/DESIGN.md` §12: trusted-base budgets (needed from Stop 6, for floats, the libc tier,
the CPU model and the `dlopen` family), splitting `Curl.Target.Goal.curl_cli_safety`, the constant
chosen for the CPU model, and which UB patterns become recorded exceptions rather than patches.

Decided: all targets are peers; everything linked or loadable is imported as source and verified,
except glibc and the kernel, which are the trusted model;
the CPU is an explicit model held constant in the proofs; dynamic loading goes through a module
environment.
