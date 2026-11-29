import Zlib.Proof.DeflateBlocksSlowM7
import Zlib.Proof.DeflateBlocksSlowTop

/-!
# `deflate_slow`: the relaxed `flush_pending` contract for the M7 site (`Zlib.Proof.DeflateBlocksSlowM7Spec`)

M7/M12 decision: `deflate_slow` takes a second `flush_pending` spec, against relaxed predicates.
`DeflateStateInvM7` is `DeflateStateInv` with the `DeflateBaseRestExtra` clause
`match_available = 1 → … ∧ block_start < strstart` weakened to `block_start ≤ strstart`.

* `FlushPendingPreM7` (DeflateBlocksSlowM7.lean) is `FlushPendingPre2` with `DeflateStateInv` replaced by
  `DeflateStateInvM7` (all other clauses verbatim): `LibGlobalsOk`, `args = [strmPtr]`, `strmPtr = .ptr sb soff`,
  `TypedCell … z_stream_s`, `DeflateStateInvM7 … strmPtr dw`, `total_out` readable, `sb ∉ dw.ownedList`,
  `next_out` / `avail_out` reads with `availOut = 0 ∨ (Writable ∧ DisjointFrom …)`, and
  `bi_valid ≥ 8 → sym_next = 0`.
* `dbP4_FlushPendingPostM7` is `FrozenFlushPendingPost` with `DeflateStateInv` replaced by
  `DeflateStateInvM7` at entry and at exit (both in the `FlushPendingPost` part and in the frozen
  extra), every other clause verbatim (unchanged `z_stream_s` input fields, every `internal_state`
  field except `pending`, `pending_out`, `bi_buf`, `bi_valid` unchanged, the `pending` / `bi_valid` /
  `avail_out` / `next_out` arithmetic, `PreservesOutsideRange`, `FramePreserved`, `StackPostPreserved`,
  `NoHeapLeak`, `LocalEffect` and the touched-block bound).

Since a contract env maps one name to one contract, `deflate_slow` uses its own env `dbP4_slowSpecEnv`
whose `flush_pending` contract is the relaxed one; it also covers the normal slow `FLUSH_BLOCK` sites
(`dbP4_pre2_toM7`, `dbP4_frozenPost_of_M7`).
-/

namespace Zlib.Proof

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Deflate

def dbP4_FlushPendingPostBaseM7 (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState)
    (m : Mem) (os : OSState) (args : List Val) (ret : Val) (m' : Mem) (os' : OSState) : Prop :=
  ret = .void ∧ os' = os ∧ LibGlobalsOk prog gEnv m0 os0 m' os' ∧
  ∃ strmPtr sb soff dw nextOut nextOut' availOut availOut' pend pend' bv bv',
    args = [strmPtr] ∧ strmPtr = .ptr sb soff ∧
    DeflateStateInvM7 prog.tags gEnv m strmPtr dw ∧
    DeflateStateInvM7 prog.tags gEnv m' strmPtr dw ∧
    (StreamAccumulatorsInit prog.tags m strmPtr → StreamAccumulatorsInit prog.tags m' strmPtr) ∧
    (∀ fld, fld ∈ (["next_in", "avail_in", "total_in", "data_type", "msg"] : List String) →
      readField? prog.tags m' strmPtr "z_stream_s" fld =
        readField? prog.tags m strmPtr "z_stream_s" fld) ∧
    (∀ fld, fld ∉ (["pending", "pending_out", "bi_buf", "bi_valid"] : List String) →
      readField? prog.tags m' (.ptr dw.stBid 0) "internal_state" fld =
        readField? prog.tags m (.ptr dw.stBid 0) "internal_state" fld) ∧
    readField? prog.tags m strmPtr "z_stream_s" "next_out" = some nextOut ∧
    readNatField? prog.tags m strmPtr "z_stream_s" "avail_out" = some availOut ∧
    readField? prog.tags m' strmPtr "z_stream_s" "next_out" = some nextOut' ∧
    readNatField? prog.tags m' strmPtr "z_stream_s" "avail_out" = some availOut' ∧
    readNatField? prog.tags m (.ptr dw.stBid 0) "internal_state" "pending" = some pend ∧
    readNatField? prog.tags m' (.ptr dw.stBid 0) "internal_state" "pending" = some pend' ∧
    readNatField? prog.tags m (.ptr dw.stBid 0) "internal_state" "bi_valid" = some bv ∧
    readNatField? prog.tags m' (.ptr dw.stBid 0) "internal_state" "bi_valid" = some bv' ∧
    bv' = (if bv = 16 then 0 else if 8 ≤ bv then bv - 8 else bv) ∧
    (bv < 8 →
      readField? prog.tags m' (.ptr dw.stBid 0) "internal_state" "bi_buf" =
        readField? prog.tags m (.ptr dw.stBid 0) "internal_state" "bi_buf") ∧
    let pendAfterBits := pend + (if bv = 16 then 2 else if 8 ≤ bv then 1 else 0)
    let len := min pendAfterBits availOut
    availOut' = availOut - len ∧ pend' = pendAfterBits - len ∧
    (pend' = 0 →
      readField? prog.tags m' (.ptr dw.stBid 0) "internal_state" "pending_out" =
        some (.ptr dw.pbufBid 0)) ∧
    (len = 0 → nextOut' = nextOut) ∧
    (len > 0 → ∃ ob ooff, nextOut = .ptr ob ooff ∧
      nextOut' = .ptr ob (Int64.ofInt (ooff.toInt + len)) ∧
      Readable m' nextOut len ∧
      PreservesOutsideRange m m' ob ooff availOut ∧
      (availOut' = 0 ∨ Writable m' nextOut' availOut')) ∧
    PreservesOutsideRange m m' sb soff 112 ∧
    FramePreserved m m' (fun b =>
      b = sb ∨ b = dw.stBid ∨ (8 ≤ bv ∧ b = dw.pbufBid) ∨
        (len > 0 ∧ PtrBlock nextOut = some b)) ∧
    StackPostPreserved m m' (fun b => b = sb ∨ (len > 0 ∧ PtrBlock nextOut = some b)) ∧
    NoHeapLeak m m' (fun _ => False)


def dbP4_FlushPendingPostM7 (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState)
    (m : Mem) (os : OSState) (args : List Val) (ret : Val) (m' : Mem) (os' : OSState) : Prop :=
  dbP4_FlushPendingPostBaseM7 prog gEnv m0 os0 m os args ret m' os' ∧
  ∃ sb soff dw nextOut availOut pend bv mr mb,
    args = [.ptr sb soff] ∧ DeflateStateInvM7 prog.tags gEnv m (.ptr sb soff) dw ∧
    readField? prog.tags m (.ptr sb soff) "z_stream_s" "next_out" = some nextOut ∧
    readNatField? prog.tags m (.ptr sb soff) "z_stream_s" "avail_out" = some availOut ∧
    readNatField? prog.tags m (.ptr dw.stBid 0) "internal_state" "pending" = some pend ∧
    readNatField? prog.tags m (.ptr dw.stBid 0) "internal_state" "bi_valid" = some bv ∧
    LocalEffect m m' os os' mr mb (fun _ => False) (fun _ => False) ∧
    let pendAfterBits := pend + (if bv = 16 then 2 else if 8 ≤ bv then 1 else 0)
    (∀ b, (TouchesBlock mr b ∨ mb b) →
      b = sb ∨ b = dw.stBid ∨ (8 ≤ bv ∧ b = dw.pbufBid) ∨
        (min pendAfterBits availOut > 0 ∧ PtrBlock nextOut = some b)) ∧
    (ErrnoReadable m os → ErrnoReadable m' os')

/-- The relaxed `flush_pending` spec for `deflate_slow`. -/
abbrev dbP4_FlushPendingSpecM7 (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) (userExt : ExtHandler) :=
  FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) deflateTU_fn_flush_pending
    (FlushPendingPreM7 prog gEnv m0 os0) (dbP4_FlushPendingPostM7 prog gEnv m0 os0)

/-- Callee environment of `deflate_slow` (relaxed `flush_pending`). -/
noncomputable def dbP4_slowSpecEnv {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {userExt : ExtHandler}
    (ffw : FillWindowSpec2 prog gEnv m0 os0 userExt) (ftfb : TrFlushBlockSpecF prog gEnv m0 os0 userExt)
    (ffpM7 : dbP4_FlushPendingSpecM7 prog gEnv m0 os0 userExt) (flm : LongestMatchSpecB prog gEnv m0 os0 userExt) :
    SpecEnv prog zlibPointerConfig (zlibExt userExt) :=
  Zlib.Proof.SpecEnv.insert (Zlib.Proof.SpecEnv.insert (Zlib.Proof.SpecEnv.insert (Zlib.Proof.SpecEnv.insert
    (SpecEnv.empty prog zlibPointerConfig (zlibExt userExt)) flm.spec) ffw.spec) ftfb.spec) ffpM7.spec

section lookups
variable {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} {userExt : ExtHandler}
  (ffw : FillWindowSpec2 prog gEnv m0 os0 userExt) (ftfb : TrFlushBlockSpecF prog gEnv m0 os0 userExt)
  (ffpM7 : dbP4_FlushPendingSpecM7 prog gEnv m0 os0 userExt) (flm : LongestMatchSpecB prog gEnv m0 os0 userExt)

theorem dbP4_lookup_flush_pending :
    (dbP4_slowSpecEnv ffw ftfb ffpM7 flm).toContracts "flush_pending" = some ffpM7.spec.toCallContract := by
  have hsym : ffpM7.spec.sym = "flush_pending" := ffpM7.sym_eq
  dsimp only [dbP4_slowSpecEnv]
  rw [SpecEnv.toContracts_apply, ← hsym, Zlib.Proof.SpecEnv.insert_self]; rfl

theorem dbP4_lookup_tr_flush_block :
    (dbP4_slowSpecEnv ffw ftfb ffpM7 flm).toContracts "_tr_flush_block" = some ftfb.spec.toCallContract := by
  have hsym : ftfb.spec.sym = "_tr_flush_block" := ftfb.sym_eq
  dsimp only [dbP4_slowSpecEnv]
  rw [SpecEnv.toContracts_apply, Zlib.Proof.SpecEnv.insert_ne _ _ (by rw [ffpM7.sym_eq]; decide), ← hsym,
    Zlib.Proof.SpecEnv.insert_self]; rfl

theorem dbP4_lookup_fill_window :
    (dbP4_slowSpecEnv ffw ftfb ffpM7 flm).toContracts "fill_window" = some ffw.spec.toCallContract := by
  have hsym : ffw.spec.sym = "fill_window" := ffw.sym_eq
  dsimp only [dbP4_slowSpecEnv]
  rw [SpecEnv.toContracts_apply, Zlib.Proof.SpecEnv.insert_ne _ _ (by rw [ffpM7.sym_eq]; decide),
    Zlib.Proof.SpecEnv.insert_ne _ _ (by rw [ftfb.sym_eq]; decide), ← hsym, Zlib.Proof.SpecEnv.insert_self]; rfl

theorem dbP4_lookup_longest_match :
    (dbP4_slowSpecEnv ffw ftfb ffpM7 flm).toContracts "longest_match" = some flm.spec.toCallContract := by
  have hsym : flm.spec.sym = "longest_match" := flm.sym_eq
  dsimp only [dbP4_slowSpecEnv]
  rw [SpecEnv.toContracts_apply, Zlib.Proof.SpecEnv.insert_ne _ _ (by rw [ffpM7.sym_eq]; decide),
    Zlib.Proof.SpecEnv.insert_ne _ _ (by rw [ftfb.sym_eq]; decide),
    Zlib.Proof.SpecEnv.insert_ne _ _ (by rw [ffw.sym_eq]; decide), ← hsym, Zlib.Proof.SpecEnv.insert_self]; rfl

/-- On names other than `flush_pending` the slow env agrees with the shared one. -/
theorem dbP4_lookup_agree (ffp : FlushPendingSpec2 prog gEnv m0 os0 userExt) (f : String) (hf : f ≠ "flush_pending") :
    (dbP4_slowSpecEnv ffw ftfb ffpM7 flm).toContracts f = (deflateBlocksSpecEnv ffw ftfb ffp flm).toContracts f := by
  have h1 : f ≠ ffpM7.spec.sym := by rw [ffpM7.sym_eq]; exact hf
  have h2 : f ≠ ffp.spec.sym := by rw [ffp.sym_eq]; exact hf
  dsimp only [dbP4_slowSpecEnv, deflateBlocksSpecEnv]
  rw [SpecEnv.toContracts_apply, SpecEnv.toContracts_apply,
    Zlib.Proof.SpecEnv.insert_ne _ ffpM7.spec h1, Zlib.Proof.SpecEnv.insert_ne _ ffp.spec h2]

end lookups

/-- Normal slow `FLUSH_BLOCK` sites: the strict pre implies the relaxed one. -/
theorem dbP4_pre2_toM7 {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} {m : Mem} {os : OSState}
    {args : List Val} (hp : FlushPendingPre2 prog gEnv m0 os0 m os args) : FlushPendingPreM7 prog gEnv m0 os0 m os args := by
  rcases hp with ⟨hlib, strmPtr, sb, soff, dw, nextOut, availOut, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩
  exact ⟨hlib, strmPtr, sb, soff, dw, nextOut, availOut, h1, h2, h3, deflateStateInvM7_of_inv h4, h5, h6, h7, h8, h9, h10⟩

/-- The strict lazy clause at a memory, for every state block. -/
def dbP4_StrictLazy (tags : TypeEnv) (m : Mem) : Prop :=
  ∀ stB bs ss,
    readIntField? tags m (.ptr stB 0) "internal_state" "match_available" = some 1 →
    readIntField? tags m (.ptr stB 0) "internal_state" "block_start" = some bs →
    readNatField? tags m (.ptr stB 0) "internal_state" "strstart" = some ss → bs < (ss : Int)

/-- Normal slow `FLUSH_BLOCK` sites: when the strict lazy clause holds before the call, the relaxed
post gives the frozen one (`flush_pending` does not touch `match_available` / `block_start` / `strstart`). -/
theorem dbP4_frozenPost_of_M7 {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} {m : Mem} {os : OSState}
    {args : List Val} {rv : Val} {m' : Mem} {os' : OSState}
    (hS : dbP4_StrictLazy prog.tags m)
    (hpo : dbP4_FlushPendingPostM7 prog gEnv m0 os0 m os args rv m' os') :
    FrozenFlushPendingPost prog gEnv m0 os0 m os args rv m' os' := by
  rcases hpo with ⟨⟨hret, hos, hlib, strmPtr, sb, soff, dw, nO, nO', aO, aO', pd, pd', bv, bv', ha, hsp, hi1, hi2,
    hacc, hz, hrf, rest⟩, sb2, soff2, dw2, nO2, aO2, pd2, bv2, mr, mb, ha2, hi3, rest2⟩
  have hfix : ∀ (fld : String), fld ∉ (["pending", "pending_out", "bi_buf", "bi_valid"] : List String) →
      (readIntField? prog.tags m' (.ptr dw.stBid 0) "internal_state" fld =
        readIntField? prog.tags m (.ptr dw.stBid 0) "internal_state" fld) ∧
      (readNatField? prog.tags m' (.ptr dw.stBid 0) "internal_state" fld =
        readNatField? prog.tags m (.ptr dw.stBid 0) "internal_state" fld) := fun fld hf =>
    ⟨by unfold readIntField?; rw [hrf fld hf], by unfold readNatField?; rw [hrf fld hf]⟩
  have hInv : DeflateStateInv prog.tags gEnv m strmPtr dw :=
    deflateStateInv_of_M7 hi1 (fun bs ss a b c => hS dw.stBid bs ss a b c)
  have hInv' : DeflateStateInv prog.tags gEnv m' strmPtr dw :=
    deflateStateInv_of_M7 hi2 (fun bs ss a b c => hS dw.stBid bs ss
      ((hfix "match_available" (by decide)).1 ▸ a) ((hfix "block_start" (by decide)).1 ▸ b)
      ((hfix "strstart" (by decide)).2 ▸ c))
  exact ⟨⟨hret, hos, hlib, strmPtr, sb, soff, dw, nO, nO', aO, aO', pd, pd', bv, bv', ha, hsp, hInv, hInv',
    hacc, hz, hrf, rest⟩, sb2, soff2, dw2, nO2, aO2, pd2, bv2, mr, mb, ha2,
    deflateStateInv_of_M7 hi3 (fun bs ss a b c => hS dw2.stBid bs ss a b c), rest2⟩

/-- At the M7 site: after the call the relaxed invariant still holds at the exit (from the post). -/
theorem dbP4_postM7_inv {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} {m : Mem} {os : OSState}
    {args : List Val} {rv : Val} {m' : Mem} {os' : OSState}
    (hpo : dbP4_FlushPendingPostM7 prog gEnv m0 os0 m os args rv m' os') :
    ∃ strmPtr dw, args = [strmPtr] ∧ DeflateStateInvM7 prog.tags gEnv m' strmPtr dw ∧
      ∀ fld, fld ∉ (["pending", "pending_out", "bi_buf", "bi_valid"] : List String) →
        readField? prog.tags m' (.ptr dw.stBid 0) "internal_state" fld =
          readField? prog.tags m (.ptr dw.stBid 0) "internal_state" fld := by
  rcases hpo with ⟨⟨_, _, _, strmPtr, _, _, dw, _, _, _, _, _, _, _, _, ha, _, _, hi2, _, _, hrf, _⟩, _⟩
  exact ⟨strmPtr, dw, ha, hi2, hrf⟩

/-- `flush_pending(s->strm);` against the relaxed contract of the slow env. -/
theorem dbP4_flushPendingCallM7_vc {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) {userExt : ExtHandler}
    {ffw : FillWindowSpec2 prog gEnv m0 os0 userExt} {ftfb : TrFlushBlockSpecF prog gEnv m0 os0 userExt}
    {ffpM7 : dbP4_FlushPendingSpecM7 prog gEnv m0 os0 userExt} {flm : LongestMatchSpecB prog gEnv m0 os0 userExt}
    {r : RegEnv} {m : Mem} {os : OSState} {stBid sb : BlockId} {soff : Int64}
    {K : SymState → List String → List (BlockId × Int64 × Nat) → Prop}
    (hs_r : r.lookup "s" = some (.ptr stBid 0, huffSPtrTy))
    (hreg : r.lookup "flush_pending" = none)
    (hstrm : readField? prog.tags m (.ptr stBid 0) "internal_state" "strm" = some (.ptr sb soff))
    (hk : FlushPendingPreM7 prog gEnv m0 os0 m os [.ptr sb soff] ∧
      ∀ rv m1 os1, dbP4_FlushPendingPostM7 prog gEnv m0 os0 m os [.ptr sb soff] rv m1 os1 →
        K { regs := r, stack := [], mem := m1, os := os1 } [] []) :
    vcExprDiscard prog zlibPointerConfig (dbP4_slowSpecEnv ffw ftfb ffpM7 flm).toContracts gEnv
      { regs := r, stack := [], mem := m, os := os } [] []
      ((CExpr.var "flush_pending").call [(CExpr.var "s").arrow "strm"]) K := by
  have hok := internalStateLayoutOK_of_init h
  have hsym : ffpM7.spec.sym = "flush_pending" := ffpM7.sym_eq
  have hctr := dbP4_lookup_flush_pending ffw ftfb ffpM7 flm
  rw [vcExprDiscard_call_mk, vcExprR_call_mk]
  refine vcExprR_var_fnProto h.base hreg rfl (by decide) (by decide) h.prog_fnProtos_flush_pending ?_
  dsimp only [CTy.unqual]; rw [hctr]; dsimp only [CallSpec.toCallContract]
  refine ⟨hsym, ffpM7.retTy_eq.symm, by rw [ffpM7.paramTys_eq], ffpM7.variadic_eq.symm, ?_⟩
  rw [vcCallArgs_cons_mk]
  refine vcExprR_arrow_readField?_schema hok hs_r (by decide) (by decide) rfl rfl rfl
    (by deflate_schema_field_tac) (by decide) hstrm ?_
  rw [vcCallArgs_nil_mk]
  dsimp only [List.nil_append]
  have hco : ∀ ty, Sem.coerceCallArgs m ffpM7.spec.paramTys ffpM7.spec.variadic [(Val.ptr sb soff, ty)] =
      some [.ptr sb soff] := by
    intro ty; rw [ffpM7.paramTys_eq, ffpM7.variadic_eq]
    exact coerceCallArgs_singleton_scalar (by unfold ValScalarTyped; exact Or.inr ⟨_, _, rfl⟩)
  rw [hco]
  dsimp only
  rw [ffpM7.pre_eq]
  refine ⟨hk.1, fun rv m1 os1 hp => ?_⟩
  rw [ffpM7.post_eq] at hp
  exact hk.2 rv m1 os1 hp

end Zlib.Proof
