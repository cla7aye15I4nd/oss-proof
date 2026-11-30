# zlib 全库证明

在仓库根目录运行下列命令。证明重放只需要仓库里的 Lean 源码和根目录指定的工具链。API 与对象比较还需要 Git、Clang、LLVM 和 make，首次比较会获取 zlib 的固定版本。

```sh
make check-zlib
make zlib-fidelity
```

`Zlib.Proof.LibzAsm.libz_safety` 证明补丁版静态库对满足调用契约的客户端提供内存安全保证。定理量化库初始化、调用者的内存和用户回调，并要求回调遵守所有权与访问约束。在有限读取预算下，它还证明安全终止。每个 API 的前置条件和后置条件与函数体一起保存在对应的 C 翻译单元中。[定理入口](lean/projects/Zlib/Proof/Libz/FinalTheorem.lean) · [精确命题和调用前提](lean/projects/Zlib/Safety.lean) · [函数及契约示例](lean/projects/Zlib/Code/compress.c.lean) · [信任基与未定义行为例外](docs/SAFETY.md)

| 范围 | 可复核的结果 |
| --- | --- |
| 实际构建的库 | 15 个 C 文件，导出后逐个比较目标文件及整个静态库 |
| API 和 ABI | 对照上游头文件核对 86 个公开契约、95 个 POSIX 导出符号和签名 |
| 证明 | `lean/projects/Zlib/Proof/` 收录全部证明，`make check-zlib` 核对命题、检查公理并用 `leanchecker --fresh` 重放；`make -C examples/zlib check-external` 用独立检查器 con-leche 复核 |
| 上游其他源码 | 共享工作区已翻译全部 43 个 C 文件和 1 个 x86-64 汇编文件，涵盖测试、示例和扩展 |

## 目录、语义与来源

这个 Lake 包是原仓库某一提交的目录树，原样保留，便于逐文件对照。它分两层：`lean/framework/C99/` 是与项目无关的框架，包含原证明使用的 C99 模型、类 C 语言、契约词汇、证明框架和工具；`lean/projects/` 是建在框架上的项目，其中 `Zlib/` 是本证明，`Example/` 是只依赖框架的两函数示例，也是新项目的模板。`Zlib/Code/` 下的文件沿用上游文件名，例如 `inflate.c.lean`。阅读者需要看的是 `Code/`、`Contract.lean`、`Safety.lean` 以及框架里的模型，`Proof/` 交给机器检查。[结构说明](docs/ARCHITECTURE.md) · [示例项目](lean/projects/Example.lean) · [迁移记录](project.toml) · [原始证明仓库](https://github.com/cla7aye15I4nd/zlib-lean/tree/e8739dd449e3bf54ad746ba2418448959971e236)

`zlibPointerConfig` 开启 `allowAddZeroAny`、`allowNullDiffNull` 和 `allowUndefUIntRead`。根工作区的严格指针策略与此处有差异，在该策略下的 zlib 证明由 `lean/projects/Zlib/` 继续推进。一个环境的已证明标记只适用于它自己的函数体、契约和语义。[原模型](lean/framework/C99/Semantics.lean) · [共享模型的 zlib 入口](../../lean/projects/Zlib/Safety.lean)

上游提交、编译器和检查器版本固定在本包 `lakefile.toml` 的 `[pins]` 表中，六项修复合并为本包的 `patches/zlib.patch`。迁移时核对过：它作用于固定提交后得到的源码树（`c6c8f7bb410b98f60083f80a4099fd4bd86899ac`）与根目录 `projects/sources.toml` 中 zlib 的修复补丁序列得到的相同。严格模式的额外补丁属于根工作区的目标。[固定版本](lakefile.toml) · [补丁](patches/zlib.patch) · [根工作区的上游版本](../../projects/sources.toml)

日常比较使用本机 Clang，并在 `build/archive-*/report.json` 中记录版本、目标和哈希。在记录的 Ubuntu Clang 18.1.3 环境中，可运行 `CC=clang-18 AR=llvm-ar-18 RANLIB=llvm-ranlib-18 make zlib-fidelity FIDELITY_FLAGS=--pinned`。若只需快速核对定理类型和公理，可运行 `python3 -IB scripts/check-project.py --statement-only examples/zlib`。

## 生成整个上游项目的 Code

在仓库根目录运行。下面列出 Ubuntu 26.04 x86-64 的依赖，实测 Clang 与 LLVM 为 21.1.8。MinGW-w64 和 s390x 的开发头文件用于交叉编译。自定义安装目录可通过 `MINGW64_SYSROOT` 和 `S390X_SYSROOT` 指定。[Clang 交叉编译文档](https://clang.llvm.org/docs/CrossCompilation.html)

```sh
sudo apt-get install clang-21 llvm-21 mingw-w64-x86-64-dev libc6-dev-s390x-cross linux-libc-dev-s390x-cross
export CLANG=clang-21 LLVM_MC=llvm-mc-21
make zlib-translate
make zlib-source-equal
```

第一个命令从固定提交及补丁生成 `build/translation/zlib/Zlib/Code.lean` 和 `Code/` 下的模块，保留上游子目录。它只加载共享框架来编译新代码。第二个命令检查仓库中带手写契约和证明绑定的翻译。两者都从 Git 源码树枚举文件，核对 Clang 识别的函数体，并将 Lean 导出的每个翻译单元与上游按相同参数编译，逐字节比较目标文件。[维护中的 Code](../../lean/projects/Zlib/Code) · [生成器](../../scripts/generate-project.py) · [上游许可与署名](../../projects/notices/zlib.txt)

| 构建配置 | C 源文件 | 汇编源文件 |
| --- | ---: | ---: |
| Linux x86-64 静态库 | 15 | 0 |
| Linux x86-64 测试、工具和扩展，启用断言 | 25 | 1 |
| Windows x86-64，MinGW-w64 | 2 | 0 |
| Linux s390x，z13 向量扩展 | 1 | 0 |
| 合计 | 43 | 1 |

这些配置启用了 C 源文件里的 460 个函数定义，以及上游头文件里的 18 个函数定义。上游其他预处理分支、C++ 等语言绑定和跨架构代码的安全证明在该范围之外。汇编模块保留可重新组装的类型化指令和寻址方式，其执行语义和安全证明仍需补齐。Windows 和 IBM Z 的代码还需要对应的 ABI 与指令语义，`agent-work.py summary --project zlib` 会列出相关文件。已迁移的静态库定理适用上表第一行的库代码及其原证明模型。[构建配置](../../scripts/translate-sweep.py) · [汇编翻译](../../lean/projects/Zlib/Code/contrib/gcc_gvmat64/Gvmat64.lean)
