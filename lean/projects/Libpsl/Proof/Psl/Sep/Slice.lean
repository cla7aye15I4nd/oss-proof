import SepLogic.Tactic
import SepLogic.Buf

/-!
# Slice-Granular Read-Only Byte Buffers & Offset-Polymorphic C Strings (`Libpsl.PslSafety.Slice`)

Generalizes `SepLogic.FArr` and `SepLogic.CStr` to arbitrary nonzero starting offsets `lo ≥ 0`
without requiring prefix bytes `0 .. lo - 1` to be initialized:
- `FSlice F b lo len`: block `b` in frame `F` has `len ≤ blk.size` and concrete bytes at every
  index `i ∈ [lo, len)`.
- `PslCStr tags F b el o n`: thin alias of `FStr F b o n` carrying `FSlice F b o (o + n + 1)`
  with zero prefix-initialization assumption.

Registers fast `c_top_frame`-guarded `c_step_ext` rules matching `SepLogic.Tactic` and
`SepLogic.Buf`, so all existing `c_steps` proofs work unchanged at arbitrary nonzero offsets.
-/

namespace Libpsl.PslSafety

open Machine C99 C99.Sem C99.Logic C99.Proof

/-- Block `b` of frame `F` has size at least `len` and concrete bytes in `[lo, len)`.
Prefix bytes `0 .. lo - 1` may be uninitialized (`.undef`). -/
def FSlice (F : PMem) (b : BlockId) (lo : Int) (len : Nat) : Prop :=
  0 ≤ lo ∧ ∃ blk, F b = some blk ∧ len ≤ blk.size ∧
    ∀ i : Nat, lo.toNat ≤ i → i < len → ∃ u : UInt8, blk.bytes i = .byte u

theorem FSlice.nonneg {F : PMem} {b : BlockId} {lo : Int} {len : Nat}
    (h : FSlice F b lo len) : 0 ≤ lo := h.1

theorem FSlice.mono {F F' : PMem} {b : BlockId} {lo : Int} {len : Nat}
    (h : FSlice F b lo len) (hsub : PMem.Sub F F') : FSlice F' b lo len := by
  obtain ⟨hlo, blk, hF, hsz, hbytes⟩ := h
  exact ⟨hlo, blk, hsub b blk hF, hsz, hbytes⟩

theorem FSlice.shrink_lo {F : PMem} {b : BlockId} {lo lo' : Int} {len : Nat}
    (h : FSlice F b lo len) (hle : lo ≤ lo') : FSlice F b lo' len := by
  obtain ⟨hlo, blk, hF, hsz, hbytes⟩ := h
  exact ⟨by omega, blk, hF, hsz, fun i hi1 hi2 => hbytes i (by omega) hi2⟩

theorem FSlice.bound {F : PMem} {b : BlockId} {lo : Int} {len : Nat}
    (h : FSlice F b lo len) : len < 9223372036854775808 := by
  obtain ⟨_, blk, _, hsz, _⟩ := h
  have h2 := blk.sizeLt
  rw [ptrDiffLimit_val] at h2
  omega

theorem FSlice.block {F : PMem} {b : BlockId} {lo : Int} {len : Nat} {m : Mem}
    {atoms : List HProp} (h : FSlice F b lo len) (hS : St m atoms F) :
    ∃ blk, m.blocks b = some blk ∧ len ≤ blk.size ∧
      ∀ i : Nat, lo.toNat ≤ i → i < len → ∃ u : UInt8, blk.bytes i = .byte u := by
  obtain ⟨_, blk, hF, hsz, hbytes⟩ := h
  exact ⟨blk, hS.frame_block hF, hsz, hbytes⟩

theorem FSlice.no_conflict {F : PMem} {b : BlockId} {lo : Int} {len : Nat} {m : Mem}
    {atoms : List HProp} {mods : ModSet} (h : FSlice F b lo len) (hS : St m atoms F)
    (hm : ModsOwned atoms mods) (off : Int64) (n : Nat) : mods.conflicts b off n = false := by
  obtain ⟨_, blk, hF, _, _⟩ := h
  exact hS.no_conflict_frame hF hm off n

theorem FSlice.of_farr {tags : TypeEnv} {F : PMem} {b : BlockId} {el : CTy} {k : IntKind}
    {lo : Int} {len : Nat} (harr : FArr tags F b el len) (hby : ByteTy el k) (hlo : 0 ≤ lo) :
    FSlice F b lo len := by
  obtain ⟨blk, hF, hsz, hrd⟩ := harr
  rw [hby.sizeof, Nat.mul_one] at hsz
  refine ⟨hlo, blk, hF, hsz, fun i _ hi => ?_⟩
  obtain ⟨v, hv⟩ := hrd i hi (memOfBlock b blk) b (memOfBlock_blocks b blk)
  rw [hby.sizeof] at hv
  simp only [Int.ofNat_one, Int.mul_one] at hv
  obtain ⟨u, hu⟩ := byte_of_readVal (o := (i : Int)) (memOfBlock_blocks b blk) hby
    (by omega) (by omega) hv
  exact ⟨u, by simpa using hu⟩

theorem FSlice.of_fstr {F : PMem} {b : BlockId} {o : Int} {n : Nat}
    (h : FStr F b o n) : FSlice F b o (o.toNat + n + 1) := by
  obtain ⟨ho, blk, hF, hs⟩ := h
  refine ⟨ho, blk, hF, by have := hs.1; omega, fun i hi1 hi2 => ?_⟩
  obtain ⟨u, hu, _⟩ := hs.byte_at (q := i) hi1 (by omega)
  exact ⟨u, hu⟩

theorem FSlice.read {tags : TypeEnv} {F : PMem} {b : BlockId} {el : CTy} {k : IntKind}
    {lo q : Int} {len : Nat} {m : Mem} {atoms : List HProp}
    (h : FSlice F b lo len) (hS : St m atoms F) (hel : ByteTy el k)
    (h0 : lo ≤ q) (h1 : q < len) :
    ∃ x : BitVec k.bits, readVal tags m b (Int64.ofInt q) el = some (.int k x) := by
  obtain ⟨hlo, blk, hF, hsz, hbytes⟩ := h
  have hb := hS.frame_block hF
  obtain ⟨u, hu⟩ := hbytes q.toNat (by omega) (by omega)
  obtain ⟨x, hrd, _⟩ := readVal_byte (tags := tags) hb hel (by omega) (by omega) hu
  exact ⟨x, hrd⟩

/-- Offset-polymorphic C string in the frame: requires NO initialization of bytes `0 .. o - 1`. -/
structure PslCStr (_tags : TypeEnv) (F : PMem) (b : BlockId) (_el : CTy) (o : Int) (n : Nat) : Prop where
  fstr : FStr F b o n

theorem PslCStr.nonneg {tags : TypeEnv} {F : PMem} {b : BlockId} {el : CTy} {o : Int} {n : Nat}
    (h : PslCStr tags F b el o n) : 0 ≤ o := h.fstr.1

theorem PslCStr.mono {tags : TypeEnv} {F F' : PMem} {b : BlockId} {el : CTy} {o : Int} {n : Nat}
    (h : PslCStr tags F b el o n) (hsub : PMem.Sub F F') : PslCStr tags F' b el o n :=
  ⟨FStr.mono h.fstr hsub⟩

theorem PslCStr.tail {tags : TypeEnv} {F : PMem} {b : BlockId} {el : CTy} {o o' : Int} {n n' : Nat}
    (h : PslCStr tags F b el o n) (h1 : o ≤ o') (h2 : o' + n' = o + n) :
    PslCStr tags F b el o' n' :=
  ⟨FStr.tail h.fstr h1 h2⟩

theorem PslCStr.farr {tags : TypeEnv} {F : PMem} {b : BlockId} {el : CTy} {o : Int} {n : Nat}
    (h : PslCStr tags F b el o n) : ∃ L : Nat, (L : Int) = o + n + 1 ∧ FSlice F b o L :=
  ⟨o.toNat + n + 1, by have := h.nonneg; omega, FSlice.of_fstr h.fstr⟩

theorem PslCStr.no_conflict {tags : TypeEnv} {F : PMem} {b : BlockId} {el : CTy} {o : Int} {sn : Nat}
    {m : Mem} {atoms : List HProp} {mods : ModSet} (h : PslCStr tags F b el o sn)
    (hS : St m atoms F) (hm : ModsOwned atoms mods) (off : Int64) (n : Nat) :
    mods.conflicts b off n = false := by
  obtain ⟨_, blk, hF, _⟩ := h.fstr
  exact hS.no_conflict_frame hF hm off n

theorem PslCStr.read {tags : TypeEnv} {F : PMem} {b : BlockId} {ael el : CTy} {k : IntKind}
    {o q : Int} {sn : Nat} {m : Mem} {atoms : List HProp}
    (hstr : PslCStr tags F b ael o sn) (hS : St m atoms F) (hel : ByteTy el k)
    (h0 : o ≤ q) (h1 : q ≤ o + sn) :
    ∃ x : BitVec k.bits, readVal tags m b (Int64.ofInt q) el = some (.int k x) ∧
      (x.toNat = 0 ↔ q = o + sn) := by
  obtain ⟨ho, blk, hF, hs⟩ := hstr.fstr
  have hb := hS.frame_block hF
  obtain ⟨u, hu, hu0⟩ := hs.byte_at (q := q.toNat) (by omega) (by omega)
  obtain ⟨x, hrd, hx⟩ := readVal_byte (tags := tags) hb hel (by omega)
    (by have := hs.1; omega) hu
  exact ⟨x, hrd, by rw [hx, hu0]; omega⟩

/-! ## `SafeN` rules for `FSlice` and `PslCStr` -/

section
variable {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {G : PMem}

theorem SafeN.fslice_bptr_inc_dec {n : Nat} {b bb : BlockId} {ty lty el : CTy} {kd : AllocKind}
    {op : IncDecOp} {res : Val} {lo o d : Int} {len : Nat} {ke : IntKind}
    {i : Nat} {atoms : List HProp} {F : PMem}
    {fs : List ExprFrame} {ctx : ExprCtx} {mods : ModSet} {env : Env} {blks : List BlockId}
    {m : Mem} {os : OSState} {kc : Cont}
    (hS : St m atoms F)
    (hi : nth? atoms i = some (slot prog.tags kd b ty (some (.ptr bb (Int64.ofInt o)))))
    (harr : FSlice F bb lo len)
    (hlty : lty.unqual = ty.unqual) (hpty : lty.unqual = .ptr el) (hel : ByteTy el ke)
    (hnc : lty.isConst = false)
    (hmods : mods.conflicts b 0 (sizeofTy prog.tags lty) = false)
    (hd : d = incDecDelta op)
    (hres : (incDecIsPre op = true ∧ res = .ptr bb (Int64.ofInt (o + d))) ∨
      (incDecIsPre op = false ∧ res = .ptr bb (Int64.ofInt o)))
    (h0 : 0 ≤ o) (h1 : o ≤ len) (h2 : 0 ≤ o + d) (h3 : o + d ≤ len)
    (hk : ∀ m', St m'
        (replaceAt atoms i (slot prog.tags kd b ty (some (.ptr bb (Int64.ofInt (o + d)))))) F →
      SafeN prog cfg ext n
        (.running (.expr (.ret (.rval res lty) fs) ctx (⟨b, 0, sizeofTy prog.tags lty⟩ :: mods))
          env blks m' os kc)) :
    SafeN prog cfg ext n
      (.running (.expr (.ret (.lval b 0 lty) (.incDecF op :: fs)) ctx mods) env blks m os kc) := by
  obtain ⟨blk, hb, hlen, _⟩ := harr.block hS
  have hsk : scalarKind? ty = some .ptr := by unfold scalarKind?; rw [← hlty, hpty]
  have hidx : valAsInt? (.int .i32 (BitVec.ofInt 32 (incDecDelta op))) = some (.i32, d) := by
    subst hd; cases op <;> rfl
  have hop := applyBinary_bptr_add (cfg := cfg) (tags := prog.tags) (ity := .int .i32) hb hpty
    (hel.sizeof _) hidx hlen h0 h1 h2 h3
  exact SafeN.inc_dec hS hi hlty hsk hnc hmods hop trivial hres hk

theorem SafeN.fslice_bptr_add_assign {n : Nat} {b bb : BlockId} {ty vty el : CTy} {kd : AllocKind}
    {kk ke : IntKind} {bv : BitVec kk.bits} {lo o idx : Int} {len : Nat}
    {i : Nat} {atoms : List HProp} {F : PMem}
    {fs : List ExprFrame} {ctx : ExprCtx} {mods : ModSet} {env : Env} {blks : List BlockId}
    {m : Mem} {os : OSState} {kc : Cont}
    (hS : St m atoms F)
    (hi : nth? atoms i = some (slot prog.tags kd b ty (some (.ptr bb (Int64.ofInt o)))))
    (harr : FSlice F bb lo len)
    (hpty : ty.unqual = .ptr el) (hel : ByteTy el ke) (hnc : ty.isConst = false)
    (hmods : mods.conflicts b 0 (sizeofTy prog.tags ty) = false)
    (hidx : IntOf kk bv idx)
    (h0 : 0 ≤ o) (h1 : o ≤ len) (h2 : 0 ≤ o + idx) (h3 : o + idx ≤ len)
    (hk : ∀ m', St m'
        (replaceAt atoms i (slot prog.tags kd b ty (some (.ptr bb (Int64.ofInt (o + idx)))))) F →
      SafeN prog cfg ext n
        (.running (.expr (.ret (.rval (.ptr bb (Int64.ofInt (o + idx))) ty) fs) ctx
          (⟨b, 0, sizeofTy prog.tags ty⟩ :: mods)) env blks m' os kc)) :
    SafeN prog cfg ext n
      (.running (.expr (.ret (.rval (.int kk bv) vty) (.assignRhsF .addEq b 0 ty :: fs)) ctx mods)
        env blks m os kc) := by
  obtain ⟨blk, hb, hlen, _⟩ := harr.block hS
  have hsk : scalarKind? ty = some .ptr := by unfold scalarKind?; rw [hpty]
  have hop := applyBinary_bptr_add (cfg := cfg) (tags := prog.tags) (ity := vty) hb hpty
    (hel.sizeof _) hidx.valAsInt hlen h0 h1 h2 h3
  exact SafeN.assign_op rfl hS hi hsk hnc hmods hop (castVal_ptr_ptr hpty) hk

theorem SafeN.psl_cstr_deref {n : Nat} {pty el ael : CTy} {b : BlockId} {sn : Nat}
    {k : IntKind} {o q : Int} {atoms : List HProp} {F : PMem}
    {fs : List ExprFrame} {ctx : ExprCtx} {mods : ModSet} {env : Env} {blks : List BlockId}
    {m : Mem} {os : OSState} {kc : Cont}
    (hS : St m atoms F) (hstr : PslCStr prog.tags F b ael o sn)
    (hpty : pty.unqual = .ptr el) (hel : ByteTy el k)
    (hmods : mods.conflicts b (Int64.ofInt q) (sizeofTy prog.tags el) = false)
    (h0 : o ≤ q) (h1 : q ≤ o + sn)
    (hk : ∀ x : BitVec k.bits, (x.toNat = 0 ↔ q = o + sn) → SafeN prog cfg ext n
      (.running (.expr (.ret (.rval (.int k x) el.decay) fs) ctx mods) env blks m os kc)) :
    SafeN prog cfg ext n
      (.running (.expr (.ret (.rval (.ptr b (Int64.ofInt q)) pty) (.derefF .rval :: fs)) ctx mods)
        env blks m os kc) := by
  obtain ⟨x, hrd, hx⟩ := hstr.read hS hel h0 h1
  refine SafeN.of_exprPure ?_ (hk x hx)
  unfold stepExprPure
  simp [hpty, readSelection_scalar hel.1 hmods hrd]

theorem SafeN.psl_cstr_index {n : Nat} {ity pty el ael : CTy} {b : BlockId} {sn : Nat}
    {kk k : IntKind} {bv : BitVec kk.bits} {o p idx : Int} {atoms : List HProp} {F : PMem}
    {fs : List ExprFrame} {ctx : ExprCtx} {mods : ModSet} {env : Env} {blks : List BlockId}
    {m : Mem} {os : OSState} {kc : Cont}
    (hS : St m atoms F) (hstr : PslCStr prog.tags F b ael o sn)
    (hpty : pty.unqual = .ptr el) (hel : ByteTy el k)
    (hidx : IntOf kk bv idx)
    (hmods : mods.conflicts b (Int64.ofInt (p + idx)) (sizeofTy prog.tags el) = false)
    (hp0 : 0 ≤ p) (hp1 : p ≤ o + sn + 1) (h0 : o ≤ p + idx) (h1 : p + idx ≤ o + sn)
    (hk : ∀ x : BitVec k.bits, (x.toNat = 0 ↔ p + idx = o + sn) → SafeN prog cfg ext n
      (.running (.expr (.ret (.rval (.int k x) el.decay) fs) ctx mods) env blks m os kc)) :
    SafeN prog cfg ext n
      (.running (.expr (.ret (.rval (.int kk bv) ity) (.indexIdxF .rval (.ptr b (Int64.ofInt p)) pty :: fs))
        ctx mods) env blks m os kc) := by
  obtain ⟨x, hrd, hx⟩ := hstr.read hS hel h0 h1
  obtain ⟨ho, blk, hF, hs⟩ := hstr.fstr
  have hb := hS.frame_block hF
  have hlen : o.toNat + sn + 1 ≤ blk.size := by have := hs.1; omega
  have hadd := evalPtrAdd_bytes (cfg := cfg) (tags := prog.tags) (el := el) (o := p) (idx := idx) hb
    (hel.sizeof _) hlen hp0 (by omega) (by omega) (by omega)
  refine SafeN.of_exprPure ?_ (hk x hx)
  unfold stepExprPure
  simp only [hpty, hidx.valAsInt, hadd, readSelection_scalar hel.1 hmods hrd, bind, Option.bind]
  rfl

theorem SafeN.fslice_bptr_deref {n : Nat} {pty el : CTy} {b : BlockId} {lo o : Int} {len : Nat}
    {k : IntKind} {atoms : List HProp} {F : PMem}
    {fs : List ExprFrame} {ctx : ExprCtx} {mods : ModSet} {env : Env} {blks : List BlockId}
    {m : Mem} {os : OSState} {kc : Cont}
    (hS : St m atoms F) (harr : FSlice F b lo len)
    (hpty : pty.unqual = .ptr el) (hel : ByteTy el k)
    (hmods : mods.conflicts b (Int64.ofInt o) (sizeofTy prog.tags el) = false)
    (h0 : lo ≤ o) (h1 : o < len)
    (hk : ∀ x : BitVec k.bits, SafeN prog cfg ext n
      (.running (.expr (.ret (.rval (.int k x) el.decay) fs) ctx mods) env blks m os kc)) :
    SafeN prog cfg ext n
      (.running (.expr (.ret (.rval (.ptr b (Int64.ofInt o)) pty) (.derefF .rval :: fs)) ctx mods)
        env blks m os kc) := by
  obtain ⟨x, hrd⟩ := harr.read (tags := prog.tags) hS hel h0 h1
  refine SafeN.of_exprPure ?_ (hk x)
  unfold stepExprPure
  simp [hpty, readSelection_scalar hel.1 hmods hrd]

theorem SafeN.fslice_bptr_index {n : Nat} {ity pty el : CTy} {b : BlockId} {lo o idx : Int} {len : Nat}
    {kk k : IntKind} {bv : BitVec kk.bits} {atoms : List HProp} {F : PMem}
    {fs : List ExprFrame} {ctx : ExprCtx} {mods : ModSet} {env : Env} {blks : List BlockId}
    {m : Mem} {os : OSState} {kc : Cont}
    (hS : St m atoms F) (harr : FSlice F b lo len)
    (hpty : pty.unqual = .ptr el) (hel : ByteTy el k)
    (hidx : IntOf kk bv idx)
    (hmods : mods.conflicts b (Int64.ofInt (o + idx)) (sizeofTy prog.tags el) = false)
    (h0 : 0 ≤ o) (h1 : o ≤ len) (h2 : lo ≤ o + idx) (h3 : o + idx < len)
    (hk : ∀ x : BitVec k.bits, SafeN prog cfg ext n
      (.running (.expr (.ret (.rval (.int k x) el.decay) fs) ctx mods) env blks m os kc)) :
    SafeN prog cfg ext n
      (.running (.expr (.ret (.rval (.int kk bv) ity) (.indexIdxF .rval (.ptr b (Int64.ofInt o)) pty :: fs))
        ctx mods) env blks m os kc) := by
  have hlo := harr.nonneg
  obtain ⟨blk, hb, hlen, _⟩ := harr.block hS
  obtain ⟨x, hrd⟩ := harr.read (tags := prog.tags) hS hel h2 h3
  have hadd := evalPtrAdd_bytes (cfg := cfg) (tags := prog.tags) (el := el) (idx := idx) hb
    (hel.sizeof _) hlen h0 h1 (by omega) (by omega)
  refine SafeN.of_exprPure ?_ (hk x)
  unfold stepExprPure
  simp only [hpty, hidx.valAsInt, hadd, readSelection_scalar hel.1 hmods hrd, bind, Option.bind]
  rfl

theorem SafeN.fslice_bptr_add {n : Nat} {ity pty el : CTy} {b : BlockId} {lo o idx : Int} {len : Nat}
    {kk k : IntKind} {bv : BitVec kk.bits} {atoms : List HProp} {F : PMem}
    {fs : List ExprFrame} {ctx : ExprCtx} {mods : ModSet} {env : Env} {blks : List BlockId}
    {m : Mem} {os : OSState} {kc : Cont}
    (hS : St m atoms F) (harr : FSlice F b lo len)
    (hpty : pty.unqual = .ptr el) (hel : ByteTy el k)
    (hidx : IntOf kk bv idx)
    (h0 : 0 ≤ o) (h1 : o ≤ len) (h2 : 0 ≤ o + idx) (h3 : o + idx ≤ len)
    (hk : SafeN prog cfg ext n
      (.running (.expr (.ret (.rval (.ptr b (Int64.ofInt (o + idx))) pty.unqual) fs) ctx mods)
        env blks m os kc)) :
    SafeN prog cfg ext n
      (.running (.expr (.ret (.rval (.int kk bv) ity) (.binRhsF .add (.ptr b (Int64.ofInt o)) pty :: fs))
        ctx mods) env blks m os kc) := by
  obtain ⟨blk, hb, hlen, _⟩ := harr.block hS
  exact SafeN.binop
    (applyBinary_bptr_add hb hpty (hel.sizeof _) hidx.valAsInt hlen h0 h1 h2 h3) hk

theorem SafeN.fslice_bptr_sub {n : Nat} {ity pty el : CTy} {b : BlockId} {lo o idx : Int} {len : Nat}
    {kk k : IntKind} {bv : BitVec kk.bits} {pv : Val} {atoms : List HProp} {F : PMem}
    {fs : List ExprFrame} {ctx : ExprCtx} {mods : ModSet} {env : Env} {blks : List BlockId}
    {m : Mem} {os : OSState} {kc : Cont}
    (hS : St m atoms F) (hp : pv = .ptr b (Int64.ofInt o))
    (harr : FSlice F b lo len)
    (hpty : pty.unqual = .ptr el) (hity : ity.isPtr = false) (hel : ByteTy el k)
    (hidx : IntOf kk bv idx)
    (h0 : 0 ≤ o) (h1 : o ≤ len) (h2 : 0 ≤ o - idx) (h3 : o - idx ≤ len)
    (hk : SafeN prog cfg ext n
      (.running (.expr (.ret (.rval (.ptr b (Int64.ofInt (o - idx))) pty.unqual) fs) ctx mods)
        env blks m os kc)) :
    SafeN prog cfg ext n
      (.running (.expr (.ret (.rval (.int kk bv) ity) (.binRhsF .sub pv pty :: fs))
        ctx mods) env blks m os kc) := by
  subst hp
  obtain ⟨blk, hb, hlen, _⟩ := harr.block hS
  exact SafeN.binop
    (applyBinary_bptr_sub hb hpty hity (hel.sizeof _) hidx.valAsInt hlen h0 h1 h2 h3) hk

theorem SafeN.fslice_bptr_cmp {n : Nat} {t1 t2 : CTy} {op : BinOp} {b : BlockId} {lo o1 o2 : Int}
    {len : Nat} {atoms : List HProp} {F : PMem}
    {fs : List ExprFrame} {ctx : ExprCtx} {mods : ModSet} {env : Env} {blks : List BlockId}
    {m : Mem} {os : OSState} {kc : Cont}
    (hS : St m atoms F) (harr : FSlice F b lo len)
    (ht1 : t1.isPtr = true) (hop : isCmpOp op = true)
    (h1 : 0 ≤ o1) (h1' : o1 ≤ len) (h2 : 0 ≤ o2) (h2' : o2 ≤ len)
    (hk : SafeN prog cfg ext n
      (.running (.expr (.ret (.rval (.int .i32 (if cmpOrd op o1 o2 then 1 else 0)) (.int .i32)) fs) ctx mods)
        env blks m os kc)) :
    SafeN prog cfg ext n
      (.running (.expr (.ret (.rval (.ptr b (Int64.ofInt o2)) t2)
        (.binRhsF op (.ptr b (Int64.ofInt o1)) t1 :: fs)) ctx mods) env blks m os kc) := by
  obtain ⟨blk, hb, hlen, _⟩ := harr.block hS
  exact SafeN.binop (applyBinary_bptr_cmp hb ht1 hop hlen h1 h1' h2 h2') hk

theorem SafeN.fslice_bptr_diff {n : Nat} {t1 t2 el : CTy} {b : BlockId} {lo o1 o2 : Int}
    {len : Nat} {k : IntKind} {atoms : List HProp} {F : PMem}
    {fs : List ExprFrame} {ctx : ExprCtx} {mods : ModSet} {env : Env} {blks : List BlockId}
    {m : Mem} {os : OSState} {kc : Cont}
    (hS : St m atoms F) (harr : FSlice F b lo len)
    (ht1 : t1.unqual = .ptr el) (ht2 : t2.isPtr = true) (hel : ByteTy el k)
    (h1 : 0 ≤ o1) (h1' : o1 ≤ len) (h2 : 0 ≤ o2) (h2' : o2 ≤ len)
    (hk : SafeN prog cfg ext n
      (.running (.expr (.ret (.rval (.int .i64 (BitVec.ofInt 64 (o1 - o2))) (.int .i64)) fs) ctx mods)
        env blks m os kc)) :
    SafeN prog cfg ext n
      (.running (.expr (.ret (.rval (.ptr b (Int64.ofInt o2)) t2)
        (.binRhsF .sub (.ptr b (Int64.ofInt o1)) t1 :: fs)) ctx mods) env blks m os kc) := by
  obtain ⟨blk, hb, hlen, _⟩ := harr.block hS
  exact SafeN.binop
    (applyBinary_bptr_diff hb ht1 ht2 (hel.sizeof _) hlen h1 h1' h2 h2') hk

end

/-! ## `c_step_ext` tactic integration -/

set_option hygiene false in
macro "c_nomods_fslice" : tactic => `(tactic| first
  | rfl
  | (refine FSlice.no_conflict (by assumption) hS ?_ _ _
     repeat (first | exact trivial | (refine ⟨?_, ?_⟩; c_mod_owned)))
  | (refine PslCStr.no_conflict (by assumption) hS ?_ _ _
     repeat (first | exact trivial | (refine ⟨?_, ?_⟩; c_mod_owned))))

set_option hygiene false in
macro_rules
  | `(tactic| c_step_ext) => `(tactic| first
    | (c_top_frame incDecF;
       apply SafeN.fslice_bptr_inc_dec (hS := hS); c_nth; assumption; rfl; rfl; exact ⟨rfl, rfl⟩; rfl; c_nomods;
       (first | exact (rfl : (1 : Int) = _) | exact (rfl : (-1 : Int) = _));
       (first | exact .inl ⟨rfl, rfl⟩ | exact .inr ⟨rfl, rfl⟩);
       c_side; c_side; c_side; c_side; clear hS; intro _ hS)
    | (c_top_frame assignRhsF;
       apply SafeN.fslice_bptr_add_assign (hS := hS); c_nth; assumption; rfl; exact ⟨rfl, rfl⟩; rfl; c_nomods;
       (first | exact .inl ⟨rfl, rfl⟩ | exact .inr ⟨rfl, rfl⟩);
       c_side; c_side; c_side; c_side; clear hS; intro _ hS)
    | (c_top_frame derefF; first
       | (apply SafeN.psl_cstr_deref (hS := hS); assumption; rfl; exact ⟨rfl, rfl⟩; c_nomods_fslice;
          c_side; c_side; intro (x : BitVec 8) (hx0 : x.toNat = 0 ↔ _);
          have hxb : x.toNat < 256 := x.isLt;
          have hxz : x.toInt = 0 ↔ x.toNat = 0 := toInt_eq_zero_iff8 x)
       | (apply SafeN.fslice_bptr_deref (hS := hS); assumption; rfl; exact ⟨rfl, rfl⟩; c_nomods_fslice;
          c_side; c_side; intro (x : BitVec 8); have hxb : x.toNat < 256 := x.isLt))
    | (c_top_frame indexIdxF; first
       | (apply SafeN.psl_cstr_index (hS := hS); assumption; rfl; exact ⟨rfl, rfl⟩;
          (first | exact .inl ⟨rfl, rfl⟩ | exact .inr ⟨rfl, rfl⟩); c_nomods_fslice;
          c_side; c_side; c_side; c_side; intro (x : BitVec 8) (hx0 : x.toNat = 0 ↔ _);
          (try simp (disch := omega) only [IntKind.bits, ofInt32_toInt_of_range] at hx0);
          have hxb : x.toNat < 256 := x.isLt;
          have hxz : x.toInt = 0 ↔ x.toNat = 0 := toInt_eq_zero_iff8 x)
       | (apply SafeN.fslice_bptr_index (hS := hS); assumption; rfl; exact ⟨rfl, rfl⟩;
          (first | exact .inl ⟨rfl, rfl⟩ | exact .inr ⟨rfl, rfl⟩); c_nomods_fslice;
          c_side; c_side; c_side; c_side; intro (x : BitVec 8); have hxb : x.toNat < 256 := x.isLt))
    | (c_top_frame binRhsF; first
       | (apply SafeN.fslice_bptr_add (hS := hS); assumption; rfl; exact ⟨rfl, rfl⟩;
          (first | exact .inl ⟨rfl, rfl⟩ | exact .inr ⟨rfl, rfl⟩);
          c_side; c_side; c_side; c_side)
       | (apply SafeN.fslice_bptr_sub (hS := hS); c_ptr_shape; assumption; rfl; rfl;
          exact ⟨rfl, rfl⟩; c_intof; c_side; c_side; c_side; c_side)
       | (apply SafeN.fslice_bptr_cmp (hS := hS); assumption; rfl; rfl;
          c_side; c_side; c_side; c_side)
       | (apply SafeN.fslice_bptr_diff (hS := hS); assumption; rfl; rfl; exact ⟨rfl, rfl⟩;
          c_side; c_side; c_side; c_side)))

end Libpsl.PslSafety
