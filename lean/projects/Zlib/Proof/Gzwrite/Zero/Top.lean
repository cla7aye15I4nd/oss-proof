import Zlib.Proof.Gzwrite.Zero.VC2
import Zlib.Proof.Gzwrite.Zero.Loop

/-! # `gz_zero`: assembly (`Zlib.Proof.GzwriteZeroTop`)

Composes the declarations, the `gz_init` entry, the `avail_in`/`gz_comp` pre-flush, `first = 1`, the
`do`/`while (state->skip)` loop rule and `return 0` into `vcFn … gz_zero GzZeroPre FrozenGzZeroPost`, from the
loop-body residual and the isolated termination hypothesis `GzZeroTermHyp`. -/

namespace Zlib.Proof
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Gzwrite Zlib.Proof.GzlibCore
set_option maxRecDepth 200000

/-- Callee environment of `gz_zero`. -/
noncomputable def gzZeroSpecs {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    {PI : Mem → OSState → List Val → Val → Mem → OSState → Prop}
    (I : FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) gzwriteTU_fn_gz_init
      (GzInitPre prog gEnv m0 os0) PI)
    (C : FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) gzwriteTU_fn_gz_comp
      (GzCompPre prog gEnv m0 os0) (GzCompPostC prog gEnv m0 os0)) :
    SpecEnv prog zlibPointerConfig (zlibExt userExt)
  | "gz_init" => some I.spec
  | "gz_comp" => some C.spec
  | "memset" => some (memsetSpec h.prog_fns_memset fun _ _ _ _ => by simp [zlibExt, isStdLibcSym, stdLibcProtos])
  | _ => none

def gzZeroCfg (LI : BlockId → Mem → OSState → Mem → OSState → BitVec 32 → Prop) (μ : BlockId → Mem → OSState → Nat) : AnnConfig :=
  { loops := fun i => if i = 0 then some (gzZeroLoopAnn LI μ) else none }

/-- **Isolated termination hypothesis of `gz_zero`** (audit item 20): for the invariant `LI` and the iteration
relation `IF` (ending with `state->skip = sk`), a measure decreasing on every iteration with `sk ≠ 0`. -/
def GzZeroTermHyp (LI : BlockId → Mem → OSState → Mem → OSState → BitVec 32 → Prop)
    (IF : BlockId → Mem → OSState → Mem → OSState → BitVec 64 → Prop) : Prop :=
  ∃ μ : BlockId → Mem → OSState → Nat, ∀ gz mm osm m os (f : BitVec 32) m' os' (sk : BitVec 64),
    LI gz mm osm m os f → IF gz m os m' os' sk → sk ≠ 0 → μ gz m' os' < μ gz m os

/-- The state-level residual of `gz_zero` for one call. -/
def GzZeroResidual (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) (Q : Prop)
    (PI : Mem → OSState → List Val → Val → Mem → OSState → Prop) (cfg : AnnConfig) (contracts : ContractEnv)
    (LI : BlockId → Mem → OSState → Mem → OSState → BitVec 32 → Prop)
    (IF : BlockId → Mem → OSState → Mem → OSState → BitVec 64 → Prop)
    (m : Mem) (os : OSState) (gz : BlockId) : Prop :=
  let k := fnEntryPost gzwriteTU_fn_gz_zero (GzwZeroPostCQ Q prog gEnv m0 os0) m os [.ptr gz 0]
  ∃ sz, StructAt prog.tags m gz 0 gzStateSchema true FieldVals.empty ∧
    readNatField? prog.tags m (.ptr gz 0) "gz_state" "size" = some sz ∧
    (sz = 0 → GzInitPre prog gEnv m0 os0 m os [.ptr gz 0]) ∧
    (sz = 0 → ∀ rv m1 os1, PI m os [.ptr gz 0] rv m1 os1 →
      rv = .int .i32 (BitVec.ofInt 32 (-1)) → k.onReturn (.int .i32 (BitVec.ofInt 32 (-1))) m1 os1) ∧
    ∀ m1 os1, ((sz ≠ 0 ∧ m1 = m ∧ os1 = os) ∨
        (sz = 0 ∧ ∃ rv, PI m os [.ptr gz 0] rv m1 os1 ∧
          rv ≠ .int .i32 (BitVec.ofInt 32 (-1)))) →
      ∃ a, StructAt prog.tags m1 gz 136 zStreamSchema true FieldVals.empty ∧
        readNatField? prog.tags m1 (.ptr gz 136) "z_stream_s" "avail_in" = some a ∧
        (a ≠ 0 → GzCompPre prog gEnv m0 os0 m1 os1 [.ptr gz 0, .int .i32 0]) ∧
        (a ≠ 0 → ∀ rv m2 os2, GzCompPostC prog gEnv m0 os0 m1 os1 [.ptr gz 0, .int .i32 0] rv m2 os2 →
          rv = .int .i32 (BitVec.ofInt 32 (-1)) → k.onReturn (.int .i32 (BitVec.ofInt 32 (-1))) m2 os2) ∧
        ∀ m2 os2, ((a = 0 ∧ m2 = m1 ∧ os2 = os1) ∨
            (a ≠ 0 ∧ ∃ rv, GzCompPostC prog gEnv m0 os0 m1 os1 [.ptr gz 0, .int .i32 0] rv m2 os2 ∧
              rv ≠ .int .i32 (BitVec.ofInt 32 (-1)))) →
          LI gz m2 os2 m2 os2 1 ∧
          -- the loop body
          (∀ m os nv rv (f : BitVec 32), LI gz m2 os2 m os f → ∀ kk : ContPost, kk.onReturn = k.onReturn →
            (∀ m' os' nv' rv' (f' : BitVec 32) (vals : FieldVals) (sk : BitVec 64), IF gz m os m' os' sk → LI gz m2 os2 m' os' f' →
              StructAt prog.tags m' gz 0 gzStateSchema true vals → vals "skip" = some (.int .i64 sk) →
              kk.normal { regs := (gzZeroRegsV gz nv' rv' (.int .i32 f')), stack := [], mem := m', os := os' }) →
            vcStmtGen true prog zlibPointerConfig contracts gEnv (.int .i32) kk
              { regs := (gzZeroRegsV gz nv rv (.int .i32 f)), stack := [], mem := m, os := os } (gzZeroIterBody cfg)) ∧
          -- loop exit
          (∀ m' os' (f : BitVec 32) (vals : FieldVals), LI gz m2 os2 m' os' f →
            StructAt prog.tags m' gz 0 gzStateSchema true vals → vals "skip" = some (.int .i64 0) →
            k.onReturn (.int .i32 0) m' os')

theorem gzZero_vcFn_of_residual {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    {PI : Mem → OSState → List Val → Val → Mem → OSState → Prop}
    (I : FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) gzwriteTU_fn_gz_init
      (GzInitPre prog gEnv m0 os0) PI)
    (hPI : ∀ m os args rv m1 os1, PI m os args rv m1 os1 → FrozenGzInitPostC0 prog gEnv m0 os0 m os args rv m1 os1)
    (C : FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) gzwriteTU_fn_gz_comp
      (GzCompPre prog gEnv m0 os0) (GzCompPostC prog gEnv m0 os0)) (Q : Prop)
    (LI : BlockId → Mem → OSState → Mem → OSState → BitVec 32 → Prop)
    (IF : BlockId → Mem → OSState → Mem → OSState → BitVec 64 → Prop)
    (HT : GzZeroTermHyp LI IF)
    (Res : ∀ m os (gw : GzWitness), GzZeroPre prog gEnv m0 os0 m os [.ptr gw.gzBid 0] →
      GzZeroResidual prog gEnv m0 os0 Q PI (gzZeroCfg LI (Classical.choose HT)) (gzZeroSpecs h userExt I C).toContracts
        LI IF m os gw.gzBid) :
    vcFn prog zlibPointerConfig (gzZeroSpecs h userExt I C) gzwriteTU_fn_gz_zero
      (annotateCStmt (gzZeroCfg LI (Classical.choose HT)) gzwriteTU_fn_gz_zero.body)
      (GzZeroPre prog gEnv m0 os0) (GzwZeroPostCQ Q prog gEnv m0 os0) := by
  refine gz_zero_vcFn h _ Q rfl _ (fun m os gw hpre => ?_)
  have hj : ∀ i, (gzZeroCfg LI (Classical.choose HT)).joins i = none := fun _ => rfl
  have hg : ∀ i, (gzZeroCfg LI (Classical.choose HT)).gotoLoops i = none := fun _ => rfl
  have hl0 : (gzZeroCfg LI (Classical.choose HT)).loops 0 = some (gzZeroLoopAnn LI (Classical.choose HT)) := rfl
  obtain ⟨sz, hsat, hsz, hpreI, Hret, Hmain⟩ := Res m os gw hpre
  refine gzZero_entry h _ hj I hPI rfl hsat hsz hpreI Hret (fun m1 os1 hc1 => ?_)
  obtain ⟨a, hst, hav, hpreC, HretC, Hloop⟩ := Hmain m1 os1 hc1
  refine gzZero_compTest h _ hj C rfl hst hav hpreC HretC (fun m2 os2 hc2 => ?_)
  obtain ⟨hrefl, HB, HX⟩ := Hloop m2 os2 hc2
  exact gzZero_loop h hj hg hl0 hrefl HB
    (fun m os f m' os' sk hli hif hne => Classical.choose_spec HT _ _ _ _ _ _ _ _ sk hli hif hne) HX

end Zlib.Proof
