import Libpsl.SequentialSafety

/-! Finite `ThreadPool.Step` reader/join goal: interleaving UB freedom and preservation, not C11
data-race freedom. See `docs/SAFETY.md`, “libpsl formal safety goals”. -/

namespace Libpsl.Spec

open C99 Machine C99.Sem C99.Spec

/- Eight source contracts: three counters and five domain queries. -/
def concurrentReadContracts : List (FnContract Libpsl.Contract.ApiView) :=
  [Libpsl.Psl.psl_suffix_count_contract, Libpsl.Psl.psl_suffix_exception_count_contract,
   Libpsl.Psl.psl_suffix_wildcard_count_contract, Libpsl.Psl.psl_is_public_suffix_contract,
   Libpsl.Psl.psl_is_public_suffix2_contract, Libpsl.Psl.psl_unregistrable_domain_contract,
   Libpsl.Psl.psl_registrable_domain_contract,
   Libpsl.Psl.psl_is_cookie_domain_acceptable_contract]

structure ConcurrentReadRequest where
  contract : FnContract Libpsl.Contract.ApiView
  args : List Val

def ConcurrentReadEntry (p : Prog) (view : Libpsl.Contract.ApiView) (m : Mem)
    (handle : Val) (request : ConcurrentReadRequest) : Prop :=
  request.contract ∈ concurrentReadContracts ∧ request.args.head? = some handle ∧
    ClientVisibleArgs p request.args ∧
    request.contract.pre p.tags (fun _ => False) view m request.args ∧
    ArgsWellTyped request.contract.paramTys request.args

def ConcurrentViewsPrivate {ι : Type} (base : Libpsl.Contract.ApiView)
    (views : ι → Libpsl.Contract.ApiView) (os : ι → OSState) : Prop :=
  ∀ i, (views i).builtin = base.builtin ∧
    (views i).openStreams = base.openStreams ∧
    (views i).errnoBlock = (os i).errnoBlk

def ConcurrentTLSCell (os : OSState) (b : BlockId) : Prop :=
  b = os.errnoBlk ∨ os.strerrorBlk = some b

def ConcurrentTLSLive (m : Mem) (os : OSState) : Prop :=
  ∀ b, ConcurrentTLSCell os b → ∃ blk, m.blocks b = some blk ∧ blk.perm = .rw

def ConcurrentContextLabelBlock (tags : TypeEnv) (m : Mem) (handle : Val) (b : BlockId) : Prop :=
  ∃ suffixes entries count i rule label,
    Libpsl.Contract.field? tags m handle Libpsl.Contract.ctxTy "suffixes" = some suffixes ∧
    Libpsl.Contract.natField? tags m suffixes Libpsl.Contract.vectorTy "cur" = some count ∧
    Libpsl.Contract.field? tags m suffixes Libpsl.Contract.vectorTy "entry" = some entries ∧
    i < count ∧ Libpsl.Contract.vectorSlot? tags m entries i = some rule ∧
    Libpsl.Contract.field? tags m rule Libpsl.Contract.entryTy "label" = some label ∧
    PtrBlock label = some b

def ConcurrentReadSourceBlock {ι : Type} (p : Prog) (m0 m : Mem) (handle : Val)
    (requests : ι → ConcurrentReadRequest) (b : BlockId) : Prop :=
  (∃ blk, m0.blocks b = some blk ∧ blk.kind = .global ∧ blk.perm = .ro) ∨
  (PrivateStaticScalarBlock p b ∧
    ∃ blk, m0.blocks b = some blk ∧ blk.kind = .global ∧ blk.perm = .rw) ∨
  Libpsl.Contract.contextBlockSet p.tags m handle b ∨
  ConcurrentContextLabelBlock p.tags m handle b ∨
  PtrBlock handle = some b ∨
  ∃ i arg, arg ∈ (requests i).args ∧ PtrBlock arg = some b

def ConcurrentTLSPrivate {ι : Type} (p : Prog) (m0 m : Mem)
    (handle : Val) (requests : ι → ConcurrentReadRequest) (os : ι → OSState) : Prop :=
  (∀ i, ConcurrentTLSLive m (os i)) ∧
  (∀ i j, i ≠ j → ∀ b₁ b₂,
    ConcurrentTLSCell (os i) b₁ → ConcurrentTLSCell (os j) b₂ → b₁ ≠ b₂) ∧
  (∀ i, (os i).strerrorBlk ≠ some (os i).errnoBlk) ∧
  (∀ i b, ConcurrentTLSCell (os i) b → ClientVisibleBlock p b) ∧
  (∀ i b, ConcurrentTLSCell (os i) b → ¬ ConcurrentReadSourceBlock p m0 m handle requests b)

def ConcurrentReadSourcesKept {ι : Type} (p : Prog) (m0 m : Mem) (handle : Val)
    (requests : ι → ConcurrentReadRequest) (after : Mem) : Prop :=
  ∀ b blk, ConcurrentReadSourceBlock p m0 m handle requests b →
    m.blocks b = some blk → after.blocks b = some blk

def ConcurrentLoadedHandlePublished (p : Prog) (gEnv : Env) (ext : ExtHandler)
    (view : Libpsl.Contract.ApiView) (m0 m : Mem) (handle : Val) : Prop :=
  ∃ before c args os s ret loadedMem loadedOS,
    Star (ApiAction p gEnv ext view) m0 before ∧ c ∈ Libpsl.apiContracts ∧
    c.fnName ∈ ["psl_load_file", "psl_load_fp", "psl_latest"] ∧
    c.pre p.tags (fun _ => False) view before args ∧ ArgsWellTyped c.paramTys args ∧
    os.errnoBlk = view.errnoBlock ∧
    callState p gEnv before os c.fnName args = some s ∧
    Star (Step p strictPointerConfig ext) s (.returned ret loadedMem loadedOS) ∧
    ret = handle ∧ c.post p.tags (fun _ => False) view before args ret loadedMem view ∧
    Star (ApiAction p gEnv ext view) loadedMem m ∧
    Libpsl.Contract.loadedContextValid p.tags m handle

def ConcurrentHandlePublished (p : Prog) (gEnv : Env) (ext : ExtHandler)
    (view : Libpsl.Contract.ApiView) (m0 m : Mem) (handle : Val) : Prop :=
  Star (ApiAction p gEnv ext view) m0 m ∧
    (Libpsl.Contract.builtinContext view handle ∨
     ConcurrentLoadedHandlePublished p gEnv ext view m0 m handle)

def ConcurrentReadersStarted {ι : Type} [DecidableEq ι]
    (p : Prog) (gEnv : Env) (views : ι → Libpsl.Contract.ApiView) (m : Mem) (handle : Val)
    (requests : ι → ConcurrentReadRequest) (os : ι → OSState) (pool : ThreadPool ι) : Prop :=
  pool.memory = m ∧
  ∀ i, ConcurrentReadEntry p (views i) m handle (requests i) ∧
    callState p gEnv m (os i) (requests i).contract.fnName (requests i).args =
      some ((pool.threads i).resume pool.memory)

def ConcurrentReadersJoined {ι : Type} (pool : ThreadPool ι) : Prop :=
  ∀ i, ∃ ret os, pool.threads i = .returned ret os

def ConcurrentFreeAfterJoin {ι : Type} (p : Prog) (gEnv : Env) (ext : ExtHandler)
    (views : ι → Libpsl.Contract.ApiView) (handle : Val) (pool : ThreadPool ι) : Prop :=
  ∀ i ret0 os0, pool.threads i = .returned ret0 os0 →
    ∃ s,
      Libpsl.Psl.psl_free_contract.pre p.tags (fun _ => False) (views i) pool.memory [handle] ∧
      ArgsWellTyped Libpsl.Psl.psl_free_contract.paramTys [handle] ∧
      os0.errnoBlk = (views i).errnoBlock ∧
      callState p gEnv pool.memory os0 "psl_free" [handle] = some s ∧
      TerminatesSafely p strictPointerConfig ext s ∧
      ∀ ret m' os', Star (Step p strictPointerConfig ext) s (.returned ret m' os') →
        Libpsl.Psl.psl_free_contract.post p.tags (fun _ => False) (views i) pool.memory [handle] ret m' (views i)

/-- All finite actual interleavings remain UB-free, preserve the designated reader-source blocks,
and satisfy each source API's postcondition when its thread has returned. A `psl_free` invocation
is permitted only as a separate call after the reader pool has joined. -/
def Goal.concurrent_read_safety : Prop :=
  ∀ globBase staticBase strBase : Nat → UInt64, ∀ errnoBase : UInt64,
    ∀ p gEnv m0 os0 isOpen,
      initProg Libpsl.allFiles globBase staticBase strBase errnoBase =
        some (p, gEnv, m0, os0) →
      ∃ view, ApiViewBound p m0 os0 isOpen view ∧
      (∀ ext, Libpsl.External.RuntimeContracts p strictPointerConfig ext isOpen →
      ∀ (n : Nat), 0 < n →
        let ι := Fin n
        ∀ (m : Mem) (handle : Val) (requests : ι → ConcurrentReadRequest)
          (os : ι → OSState) (views : ι → Libpsl.Contract.ApiView)
          (start : ThreadPool ι),
        ConcurrentHandlePublished p gEnv ext view m0 m handle →
        ConcurrentViewsPrivate view views os →
        ConcurrentTLSPrivate p m0 m handle requests os →
        ConcurrentReadersStarted p gEnv views m handle requests os start →
        ApiGlobalsKept p m0 m ∧
        ∀ finish, Star (ThreadPool.Step p strictPointerConfig ext) start finish →
          (∀ i, finish.threads i ≠ .ub) ∧
          ConcurrentReadSourcesKept p m0 m handle requests finish.memory ∧
          (∀ i ret os', finish.threads i = .returned ret os' →
            (requests i).contract.post p.tags (fun _ => False) (views i) m
              (requests i).args ret finish.memory (views i)) ∧
          (ConcurrentReadersJoined finish →
            ConcurrentFreeAfterJoin p gEnv ext views handle finish))

end Libpsl.Spec
