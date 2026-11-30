# Agent 接手指南

从仓库根目录运行 `make agent-next`。它返回一个 JSON 任务，包含项目、固定提交、构建组、源路径，以及已有函数的名字和公开 Code 模块。查看所有项目的队列用 `make agent-status`。原始数据来自 `make pins`、固定 Git 树、现有翻译配置和 `lake exe proof-examples inventory`。第一次运行会构建 Lean 工具。

在 `summary --project zlib` 的 `independent_proofs` 中可以找到完整 zlib 示例的定理和重放命令。队列里的翻译和证明任务对应共享的严格语义。接手时先核对所用的源码树、契约和语义。[zlib 迁移说明](../examples/zlib/README.md)

## 自动处理一份翻译

```sh
python3 -IB scripts/agent-work.py work --agent worker-a --project brotli
```

首次进入缺少检出的项目时，一次 `work` 会领取并执行固定源码的 `fetch` 任务。已有检出时，执行器领取一个文件，打印租约 token，从带补丁的上游源码生成 Lean，回译 C，按相同参数重编并比较完整对象，然后更新该源文件对应的 Code 模块及项目索引。缺少上游检出时，先执行 `make agent-next` 给出的 `make fetch REPO=...`。依赖配置头或生成源的构建组需要对应的已配置构建目录。失败信息与 token 一起保留，修复构建输入后可按任务的 `run` 重试。已有翻译可用下面的命令单独重放。它还会由 Lean 核对公开 Code 和重新生成的整份 TU 相等，覆盖全局声明、函数顺序和函数体。函数签名变更时，先在同一文件中核对对应的契约。

```sh
python3 -IB scripts/project-unit.py libidn2 lib/free.c --check
```

## 编写一份契约或证明

```sh
python3 -IB scripts/agent-work.py next --kind prove --project libpsl
python3 -IB scripts/agent-work.py claim --kind prove --project libpsl --agent worker-b
```

1. 在任务的 `module` 找到具体函数。未审核的绑定直接指向 C 函数体。已有契约的绑定包含 `contract`、`signature` 和原函数 `body`。
2. `contract` 任务在任务的 `edit` 指向的 Code 文件中，紧接 `c_fn` 登记类型化的函数，文件中的 `def «C符号» … : C99.ReviewedFunction 具体函数体` 提供所有权契约与签名证据，并用 `c_reviewed_entry` 绑定到同一函数体。声明只写一行签名，生成器从中识别公开条目。运行 `python3 -IB scripts/project-code.py 项目名` 刷新项目索引。已有客户端契约可通过 `client` 字段复用。[zlib 的实际声明](../lean/projects/Zlib/Code/Zutil.lean)
3. `prove` 任务在 `Proofs/` 证明具体函数和 Code 契约的 `BodyValid`。定理前使用 `#[proved]`，使项目 `Safety.lean` 能导入它，并在 `inventory` 查看结果。保持调用者所依赖的前后条件，函数体安全、整库链接前提与待证导入分别追踪。[函数体示例](../lean/projects/Zlib/Proofs/Zutil/Ownership.lean)
4. `link` 任务针对单元安全定理中显式列出的调用前提。导入提供者的已证契约、重建组合定理，并核对对应 `assumed` 项已消除。
5. 运行任务的 `verify` 命令和仓库要求的完整检查。变更合入 main 后（跨克隆模式使用远端 main），在 main 检出中运行 `python3 -IB scripts/agent-work.py done TOKEN`。完成会重新核对任务证据。翻译任务还会从固定树重新生成并比较对象。

## 领取、续期与交接

用 `leases` 查看当前租约，`renew TOKEN` 续期，`release TOKEN` 交回。租约为四小时，以源文件为领取单位，防止两个 agent 同时编辑该文件的不同函数。临时终止后租约会过期。运行中的 agent 可以使用独立 Git worktree，共享同一 Git common directory 的工作树通过 SQLite 事务协调。跨独立克隆协作时，所有参与者设置 `export OSS_PROOF_WORK_REMOTE=origin`。这个模式通过独立分支 `oss-proof-agent-leases` 共享租约，首次领取时建立分支。写入需要该远端的推送权限；并发更新使用旧提交的精确 SHA 作条件，冲突会重新选择任务。参与者使用同一模式即可看到彼此的领取记录。[Git 条件更新](https://git-scm.com/docs/git-push#Documentation/git-push.txt---force-with-leaseltrefnamegtltexpectgt)每个 worktree 的未跟踪源码和构建输入独立准备；提交才会传递给其他检出。一次 `work` 处理一个可执行任务，提交、合并和推送沿用当前任务的授权。

## 进度口径

`fetch` 获取源树，`translate` 导入已有构建参数的 C 文件，`configure` 补一个尚未收录的上游 C 文件的构建参数。队列按路线图优先推进整仓翻译与低变动项目；用 `--kind` 可以选择有条件先开展的函数工作。生成器会检查固定树和补丁，保留配置身份，并为每个实际函数核对公开绑定。对象一致性以当前构建组的编译参数为准。

`summary` 同时列出固定树中的汇编源文件数。`pending_target_models` 按目标三元组列出需要补充 ABI 或指令语义的 C 单元。这些单元可进行翻译和对象比较，队列在对应模型就绪后才能分配函数证明。独立的汇编、生成器语言、配置分支、动态模块、数据竞争建模与整库链接里程碑由路线图追踪。已登记 C 函数的证明数与整个上游项目的生成进度使用不同分母。[整仓目标和验收](ROADMAP.md) · [内核与可信基规则](../AGENTS.md)
