# Code 内嵌契约与自动生成可行性审计

审计基线为 `main` 的 `2e134b4`，目标为仓库固定的 x86-64 Debian OpenSSL 配置。**建议保留 C99 和 X86_64 两个 Lake 库，在每个项目的 Code 中只维护一份函数契约。** 从真实 C 生成函数体、附上所有权契约、复用现有证明，这条路径已通过 Lean 内核重放。全库 strict C17、无数据竞争的结论仍有独立的语义和链接障碍，当前证据不足以估计全部完成的工期。

## 实测结果

| 检查 | 结果及适用范围 |
| --- | --- |
| 旧项目 `~/zlib-lean-work`，提交 `9b317e6` | 用现有参考头文件运行 `lake exe lean2c check-api build/reference/zlib.h`，报告 86/86 个公开 API 有内嵌契约、95/95 个 POSIX 导出存在、ABI 全部匹配。可复用按真实头文件核对覆盖率的做法。该检查只核对声明。 |
| 当前仓库的历史 C 扫描 | 按本地 `build/translate/report.tsv` 的源文件逐行定位产物，2,129 个不同条目、24 个构建分组，磁盘上的 2,129 对完整对象逐字节相等。这是对已有产物的复核。参考对象由扫描脚本按自身参数重编，最终 Debian 构建仍需独立对照。 |
| 空输出目录重跑 | zlib 的 `zutil.c`、`inflate.c`，libpsl 的 `lookup_string_in_fixed_set.c`，nghttp3 的 `nghttp3_ringbuf.c`，两轮均为 4/4。两轮的生成 DSL、回译 C 和对象均相同。全 zlib 扫描另外跑了两轮，15/15 个 C 文件均通过。单 worker 15.00 秒，双 worker 8.86 秒，实测约 1.69 倍。环境为同一台机器、已构建的 Lean 框架、Clang 21.1.8，每种并发度各测一次。 |
| 在 Code 附上真实契约 | 刚生成的 `zcfree` 直接提供参数和返回类型。Code 声明指针为空或调用者拥有整块分配，返回时释放所交付的所有权。现有证明可用于这一函数体和契约，保留原有链接与 libc `free` 前提。`leanchecker --fresh` 通过，公理只有仓库允许的三项。在临时副本中仅把 `free(ptr)` 换成 `(void)ptr`，签名检查仍通过，旧函数体证明被 Lean 拒绝。 |
| 真实汇编来源 | 从当次按 pin 加补丁重建的 OpenSSL 源码树核对工作树，再用其 `crypto/x86_64cpuid.pl` 生成 ELF 汇编。`OPENSSL_cleanse` 在上游和 Lean 产物中均为 97 字节，符号内指令字节完全相等。上游对象还包含其他符号，整个对象的等价仍待验证。 |

zlib、libpsl、nghttp3、OpenSSL 四个抽查项目都在独立 checkout 上按照 `make pins` 的顺序应用已有补丁，四棵 Git 树与本地翻译用的上游工作树一致。配置生成的头文件仍来自本地构建。基线通过 `make build asm-equal c-equal check-tcb check-kernel`；常规 `c-equal` 只覆盖三个指定 C 对象。上表另外记录了扩大抽查范围得到的结果。[翻译脚本](../scripts/translate-sweep.py) · [可运行的 zcfree 实验](repro/codegen-zcfree.sh)

## 会影响架构的发现

1. **同一个函数已有两种强度的契约。** `Zlib.Zutil.zlibVersion` 的内嵌后置条件要求返回可读且 NUL 结尾的字符串，旧的 `zlibVersion_spec` 证明了字符串性质。新所有权证明使用的 `zlibVersionSpec.post` 只要求返回的所有权堆为空。现有 `FnContract` 能看见调用前后的完整内存及 client view，而 `FnSpec` 的后置条件只看 ghost、参数、返回值和所拥有的堆。迁移要保留调用者依赖的性质，必要时扩展断言所能观察的状态，或证明所需的细化关系。单纯挪文件会保留这两份会漂移的声明。[内嵌契约](../lean/projects/Zlib/Code/Zutil.lean) · [旧证明](../lean/projects/Zlib/Proofs/Zutil/Client.lean) · [所有权证明](../lean/projects/Zlib/Proofs/Zutil/Ownership.lean) · [FnSpec 与 BodyValid](../lean/framework/C99/Logic/Spec.lean)
2. **当前链接会混淆不同 C 文件中的私有函数。** 在 OpenSSL 的 `crypto/asn1/a_strnid.c` 与 `crypto/x509/x509_vpm.c` 中，两个 `static table_cmp` 分别比较数字字段和字符串。两个翻译单元各自都通过了完整对象比较。将这两个真实生成的 TU 交给 `progOfTUs`，交换顺序后，Lean 可以用 `rfl` 证明查到的是另一份定义。链接器、调用点、函数指针、静态环境和契约表需要共享具有内部链接作用域的身份。仅改变 Lean 命名空间无法修复执行模型。[程序构造](../lean/framework/C99/Semantics.lean) · [契约表](../lean/framework/C99/Logic/Spec.lean)
3. **现有扫描器可能让失效结果继续显示成功。** 在新目录中只放旧 TSV，去掉所有产物，`--failed` 仍报 4/4 成功。另用一个含语法错误的临时 C 文件跑同一入口，报告明确写入失败，进程退出码却为 0。另有部分 GNU `extern inline` 函数体经 `c_pp` 透传，翻译器会把部分遗漏属性记到 stderr。正式生成要保存诊断，给透传的可执行代码归属，只允许受信任边界中的进口或有语义证据的定义计入完成。[扫描器](../scripts/translate-sweep.py) · [Clang 到 Lean 的翻译器](../scripts/c2lean.py)
4. **安全进度缺少与目标构建一致的分母。** `lake exe proof-examples status` 当前登记三个 TU，并列出 15 个已验证函数。`adler32.c` 显示 5 个函数、0 个已指定契约、0 个已验证、假设列表为空。路线图另有 `inflate.c`、`psl.c` 等证明。当前 `Curl.curl_cli_safety` 接受整张表有效、入口契约成立等前提，得到入口安全。最终需要用每个独立库的定理构造这些前提。可信目标里另列了有界条件下的终止和无泄漏，也要分别交代。[进度入口](../lean/Main.lean) · [curl 定理](../lean/projects/Curl/Safety.lean) · [可信目标](../lean/projects/Curl/Target.lean)
5. **全库 strict C17 和多线程证明仍有模型缺口。** 当前核心没有跟踪 effective type，`restrict` 的别名限制尚未检查，可达的内联汇编和若干原子操作缺少执行规则。x86-64 有 21 类已表示的指令，距 AES/SIMD 等实际指令仍有差距。动态模块环境、CPU 特性常量和线程数据竞争需要进入最终定理。目标源码清单还须补齐，包括 libidn2 的生成源及 gnulib/unistring。审计机的发行版 curl 还解析到 libunistring、libsasl2 和 GnuTLS；这只提示核查方向，目标闭包须取自指定构建及其允许加载的模块。[语义缺口](../docs/ROADMAP.md) · [加载与线程设计](../docs/DESIGN.md) · [汇编模型](../lean/framework/X86_64/AST.lean)

## 建议的 Code 与生成工具

相同的优化对象可以来自具有不同 C17 语义的源表达式。对象字节一致只回答目标编译器在这次构建中输出了什么；strict C17 的结论还取决于每种源构造和属性是否被忠实地映射，以及 Lean 模型是否检查对应的 UB。每个公共契约也要核对其前置条件能覆盖 API 允许的真实调用；把无法处理的输入都排除会改变所证明的接口。

共享语义库位于 `lean/framework/C99` 和 `lean/framework/X86_64`。现行布局把函数体、客户端条件和指向该函数体的类型化所有权契约放在同一份 `Code/<上游目录>/<单元>.lean`。注册状态从这些声明和内核检查过的证明取得。[现行布局与验收](../README.md)

| 工具阶段 | 自动生成与检查 | 需要的人工判断 |
| --- | --- | --- |
| 捕获目标构建 | 按权威 pins 应用补丁。收集每次编译的 cwd、argv、输出、头文件依赖、生成源和链接产物。相同路径可有多个编译配置。支持导出编译数据库的构建直接读取，其余记录实际编译器调用。 | 确认目标配置、允许运行时加载的模块及其来源。 |
| 生成 Code | 复用 `c2lean.py`。从 elaborated `TU.items` 枚举函数和 linkage，生成稳定的函数引用、签名、直接调用依赖和首次出现的 Code 声明骨架。间接调用单独列出。新函数进入待写契约清单，重跑保留作者维护的声明。 | 指针长度及所有权、允许别名、回调行为、错误返回、全局不变量、并发协议。ABI 和参数名本身无法决定这些内容。 |
| 增量重建 | 以源树、依赖头文件、配置、工具链和翻译器版本计算生成缓存键。工作进程按 TU 并行，原子写入完整产物和摘要。契约变更触发对应证明及依赖调用者重检。上游更名、签名变化或函数体变化产生可审阅差异。 | 对契约绑定的身份与语义变化作确认，特别是同类型参数互换。 |
| 验证与证明 | 检查对象是否与独立目标构建的原始对象逐字节相等；统计缺失和未建模项。从真实 Code 条目生成 `FnDefOK`、`BodyValid` 目标、callee 表和库汇总。可用现有 `c_leaf`、`c_imports` 处理适用的分支。循环或递归按依赖组证明。 | 循环不变量、复杂别名、函数指针目标集合，以及新语言构造的语义和证明。 |
| 导入汇编 | 运行 pinned perlasm 或预处理器，保留标签、节、对齐、重定位、符号和目标 CPU。可用 LLVM MC 枚举指令及编码，映射到已建模的 `Instr`，剩余指令逐项报告。 | 补指令语义、调用约定和内存效果证明。现有 `asm-equal` 的参考函数文本内置在脚本中，正式验收需要直接来自上游构建的完整对象。 |

Clang 的编译数据库允许一个源文件对应多条编译命令，并保留工作目录和独立参数。LLVM MC 提供汇编、编码和反汇编能力，Lean 仍负责解释所用指令的语义。[Clang 编译数据库规范](https://clang.llvm.org/docs/JSONCompilationDatabase.html) · [LLVM MC 文档](https://llvm.org/docs/CommandGuide/llvm-mc.html) · [当前对象检查](../scripts/verify.sh)

## 实施顺序与验收

1. **先修计数与生成失败信号。** 以独立构建清单为分母，输出每库预计 TU、已翻译、对象匹配、尚缺契约、已证明和未消除假设。检查失败与预期输入为空都返回非零。用“改头文件”“删产物”“两个构建配置”验证缓存失效。保留同配置下的原始对象作为比较依据。
2. **先完成一个 zlib 文件的迁移。** 以 `zutil.c` 的五个函数验收。生成五份函数引用，逐个恢复原有行为保证，特别验证 `zlibVersion` 的 `CString` 确实可由消费端使用。重跑生成后人工条目内容保持一致，五个证明绑定新函数体，完整对象仍匹配。再接 `inflateEnd` 的分配器回调和 libpsl 的只读缓冲区调用，测出每种契约和证明的人工耗时。
3. **修复跨 TU 链接，再扩库。** 用两份真实 OpenSSL `table_cmp` 验证两种链接顺序及取地址后的调用都指向本 TU 的定义。对同名重复外部定义给出诊断，并检查共享库、版本符号、回调和动态导入的来源。每个库的公开函数须对所有满足契约的调用者成立；仅在某个 curl 路径不可达不足以消除该库的证明义务。
4. **对最终可行性作第二次评估。** 选一个真实线程同步路径和一个 AES/SIMD 汇编单元，分别通过数据竞争与完整对象检验，再用自动清单列出余下模型缺口。抽样记录复杂函数所需人工工时、复用率及重建时间，才有依据估算全库工期。整库结项须同时满足清单完整、每个代码条目有契约和内核证明、各库的显式待证项清零、运行时模块闭合，以及仓库规定的各项检查。

## 复现

在已构建本仓库、已准备固定上游源码与配置头文件的环境中，从仓库根目录运行。第一个命令独立重建 `zutil.c`，从 Lean 的 `TU.items` 提取五个函数并生成 `AuditCode.lean`。其中一个条目带本实验提供的 `zcfree` 契约，四个明确标记为 `none`；这个数字只表示实验提供了哪些契约。脚本对 `zcfree` 执行内核重放，文件保留在命令打印的目录中。第二组命令复测 zlib 的 15 个 C 翻译单元。

```sh
sh docs/repro/codegen-zcfree.sh

export PATH="$HOME/.elan/bin:$PATH"
export LEAN_NUM_THREADS=1
out=$(mktemp -d)
python3 -IB scripts/translate-sweep.py --out "$out" --obj --jobs 2 zlib
awk -F '\t' '$4 != "ok" || $6 != "ok" || $8 != "ok" {bad=1} END {exit (bad || NR != 15)}' "$out/report.tsv"
```
