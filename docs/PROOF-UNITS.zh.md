# 按函数推进各依赖库的 Lean 证明

目标是让每个库交付自己的安全定理，使调用方能复用已经证明的契约。当前工作清单列出 30,181 个 C 函数。这个数字描述排期范围，完整的库定理还要覆盖实际构建和动态加载的代码、汇编以及并发行为。[工作清单](WORKLIST.md) · [目标与里程碑](ROADMAP.md)

日常接手从 `make agent-next` 开始。用 `make agent-status` 查看实时队列。[协作指南](AGENT-WORK.md)

## 在 C DSL 中标记函数的证明状态

属性写在声明前。生成器为新翻译的 C 函数加上 `#[unproved]`。旧代码省略属性时也从这个状态开始。属性只出现在 Lean 源码中。

```lean
#[unproved]
c_fn void release(void * ptr) {
  free(ptr);
}
```

在证明文件中，把 `#[proved]` 放在函数体定理前面。Lean 从定理的 `BodyValid` 结论读取函数和所有权契约。调用者导入该文件后，查询对应函数就能看到定理和契约的全名。下面是 zlib 中的一个例子。[完整证明](../lean/projects/Zlib/Proofs/Zutil/Ownership.lean)

```lean
import Zlib.Proofs.Zutil.Ownership

#c_proof_status Zlib.Zutil.zutilTU_fn_zcfree
-- proved for Zlib.ZutilSafety.zcfreeSpec by Zlib.ZutilSafety.zcfree_body_of_imports
```

函数定义也可以直接使用 `#[proved]`。它会查找当前导入中已登记的、符号及完整函数体一致的证明。要指定某一份证明，可以写 `#[proved(定理名)]`。缺少证据、证据不匹配或自动查找有多个候选时，Lean 会报错。重新生成函数后，导入它的证明模块会重新检查绑定。

`proved` 表示该函数在所列契约和定理前提下具有函数体安全证明。Lean 核对 C 符号、函数体、ABI、全称量化的步数索引以及公理依赖。用 `#check` 可查看链接和调用前提。例如 `zlibVersionSpec` 的所有权证明覆盖该契约，另一份含 `CString` 的后置条件需要对应的证明。对整个翻译单元可用 `c_proved_functions% TU名称` 取得已登记的函数名。`lake exe proof-examples status` 从标注计算已登记翻译单元的 `verified` 列，并列出尚待消除的 `assumed` 项。

## 一个已经接通的调用链

`inflateEnd` 会检查流状态，然后通过函数指针释放滑动窗口和状态对象。它的函数体现在只要求两个契约，分别是同文件的 `inflateStateCheck` 和另一个文件里的 `zcfree`。后者只需要 `free`。新的 `inflateEnd_valid` 用两个 C 文件的函数体证明和已有的 libc 模型接通这条链。定理仍显式要求程序链接这两个单元、`free` 由外部提供，调用者也须满足流对象所有权和默认释放回调等前置条件。[调用方](../lean/projects/Zlib/Proofs/Inflate/End.lean) · [释放函数](../lean/projects/Zlib/Proofs/Zutil/Ownership.lean) · [组合定理](../lean/projects/Zlib/Proofs/Inflate/EndLinked.lean)

| 工作环节 | 实现 | 验收方式 |
| --- | --- | --- |
| 简单函数 | `c_leaf` 打开参数与空堆的前置条件，复用 `body_enter`、符号执行和 `body_exit`。返回值有额外性质时用 `returning` 写明。 | zlib 的版本与编译标志函数、libpsl 的两个 IDNA 句柄函数，各用一行完成原有定理。 |
| 有调用的函数 | 为函数体列出直接被调用者的名字和完整 `FnSpec`。`c_imports` 从给定的单函数证明或较大契约表逐项取证，同一程序、配置、外部处理器、全局帧和步数索引由类型约束。 | `inflateEnd_body_of_imports` 可在两项表上使用，原有整表定理仍可调用。回归用例覆盖缺少提供者、符号错误和契约错误。 |
| 组合与复验 | 对已经取得所有被调用者证明的函数，用 `FnValid.ofBody` 导出可复用的定理。相互递归或经回调形成环的函数继续由已有的 `table_valid_ofList` 按步数归纳一起闭合。 | 开发时选一个模块重放。全库检查从已编译模块的导入关系选出最外层模块，每个选中模块及其依赖都在新内核中重放。 |

四个叶函数原先共用 24 行证明脚本，现在共 4 行。按本次编译产物的导入关系，原先 31 次独立内核进程所覆盖的全部模块，加上新证明，可用 9 次重放覆盖。两项数字分别衡量脚本行数和重放次数。大型循环仍需给出边界和不变量，整库吞吐量需要在后面的批次中实测。[通用规则](../lean/framework/C99/Logic/Unit.lean) · [libpsl 示例](../lean/projects/Libpsl/Proofs/Psl/Lookup.lean)

公理审计也会遇到重复工作。新审计器从待查声明遍历内核中的类型和定义体，为所有目标共享已访问集合。在本机、同一组模块和热构建缓存下，逐声明独立收集公理耗时超过 3 分钟，共享遍历后一次 `make check-tcb LEAN_NUM_THREADS=2` 耗时 2.19 秒。独立的负例将一个外部公理藏在 opaque 定义中，审计器能够报告引用它的项目定理。内核重放另行执行。[审计实现](../lean/Main.lean)

## 如何推进到其他库

1. **从一个源函数开始。** 根据现有风险清单选取下一个函数，用 `python3 -IB scripts/upstreams.py pin <repo>` 取得版本，核对补丁后的翻译单元和目标文件。把契约放在库内，让调用方可以单独导入。分别记录缺少翻译、缺少契约、已有函数体证明和已接入库定理的状态。
2. **为实际重复的代码补规则。** 对标量参数、空所有权的叶函数先试 `c_leaf`。有缓冲区、结构体或循环的函数使用现有的 `c_steps`、所有权规则和显式不变量。遇到失败时记录具体调用前置条件、内存范围或循环保持条件，用第二个真实用例检验新规则能否复用。
3. **在正确的边界消去假设。** 对无环调用逐个接入提供方，对相互递归的函数一起建立契约表。真实回调需要证明运行时目标满足所选契约。每个库对照翻译单元中的函数定义核对覆盖率，再核对库定理的 `unproven` 和外部调用前提。仅在相应源证明已接入时扣减待证项。
4. **按成本安排下一批。** 延续现有路线图，在接下来的 20 个工作清单函数上记录库名、函数、证明脚本行数、增量构建时间、内核重放时间和剩余假设。用这些数据决定下一批应优先扩充缓冲区规则、循环不变量还是回调契约。最终将各库、运行时模块和汇编证明接入 `curl_cli_safety`。[整体设计](DESIGN.md) · [严格 C17 模型待办](ROADMAP.md)

下表给出将同一框架用于 14 个上游仓库时需要复用或补齐的证明。每个项目各自导出定理，风险清单决定组内先证明哪个函数。

| 库或目标 | 优先抽出的契约或引理 | 验收证据 |
| --- | --- | --- |
| zlib、brotli、zstd | 输入输出缓冲区、滑动窗口、位读取和循环边界 | 各解码路径的指针运算、读取和写入均有界，汇编入口纳入对应库定理。 |
| libpsl、libidn2 | 字符串长度、编码转换、共享只读表 | 查询与转换函数在声明的别名和缓冲区条件下成立。 |
| nghttp2、nghttp3、ngtcp2、libssh2、rtmpdump | 帧长度、部分读取、连接状态和回调参数 | 协议解析器的每个已使用回调接到相应实现的定理。 |
| OpenSSL、krb5、OpenLDAP | 对象所有权、动态模块导出、CPU 分派和跨语言调用 | 每个可达实现都有源证明；所选 CPU 和可加载模块作为显式环境进入定理。 |
| libcurl 和 curl 命令行 | 链接各库导出，处理 resolver 线程共享的内存 | 分别核对库入口、线程安全性及 CLI 从 `main` 开始的可达调用。 |

在仓库根目录可复验示例和整库。

```sh
make check-unit MODULE=Zlib.Proofs.Inflate.EndLinked
make build asm-equal c-equal check-tcb check-kernel
```

## 设计依据

本地参考仓库 `~/zlib-lean-work` 的 `LibzAsmGz4` 将 gzip 写入路径需要的两个契约从 deflate 的导出证明中取出。本框架沿用这种做法，把提供方换成本仓库模型下的 `FnValid` 或 `TableValid`，从而保留程序和内存模型参数。[参考实现，提交 5279c90](https://github.com/cla7aye15I4nd/zlib-lean/blob/5279c907c03229bdf2b6f300b9d90054c6fa94f5/Zlib/Proof/LibzAsmGz4.lean)

Beringer 的 Verified Software Units 将 C 模块的导入和导出契约作为组合边界。这里借鉴其接口设计。Lean 的 tactic 生成内核可检查的证明项，Lake 根据模块导入和构建记录决定增量重建范围，两者分别用于缩短编写和复验过程。[Verified Software Units](https://par.nsf.gov/servlets/purl/10294157) · [Lean tactics](https://lean-lang.org/theorem_proving_in_lean4/Tactics/) · [Lake 构建机制](https://lean-lang.org/doc/reference/latest/Build-Tools-and-Distribution/Lake/)
