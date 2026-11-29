import Zlib.Proof.DeflateStoredSpec

/-!
# `deflate_stored`: the precondition variants (`Zlib.Proof.DeflateStoredPreS`)

The proof is carried out against `DeflateStoredPre2` (over the weakened block pre `DsBlockPreW`); the top-level
specs are obtained by strengthening the precondition to the frozen `DeflateStoredPre ∧ DsStoredS3` and to the
C6 variant `DsStoredPre0 ∧ DsStoredS3`.
-/

namespace Zlib.Proof

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Deflate
open Zlib.Proof.TreesCore (stackSlotExt_deflateStateInv)

set_option maxRecDepth 200000
set_option maxHeartbeats 3200000

/-- Mismatch S3 as one named precondition clause: the `z_stream` accumulators are initialized. -/
def DsStoredS3 (prog : Prog) (m : Mem) (args : List Val) : Prop :=
  ∃ stBid flush, args = [.ptr stBid 0, .int .i32 flush] ∧ DsAccOk prog.tags m stBid

/-- Strengthening the precondition of a frozen call spec (the new precondition must be stable under stack-slot
extension). -/
noncomputable def ds_strengthenPre {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {fn : FnDef}
    {P P' : Mem → OSState → List Val → Prop} {Post : Mem → OSState → List Val → Val → Mem → OSState → Prop}
    (f : FrozenCallSpec prog cfg ext fn P Post)
    (himp : ∀ m os args, P' m os args → P m os args)
    (hmono : ∀ {m_clean m : Mem} {os : OSState} {args : List Val} {bs : List BlockId},
      StackSlotExt bs m_clean m → P' m_clean os args → P' m os args) :
    FrozenCallSpec prog cfg ext fn P' Post :=
  { spec := {
      sym := f.spec.sym, paramTys := f.spec.paramTys, retTy := f.spec.retTy, variadic := f.spec.variadic,
      pre := P', post := f.spec.post,
      pre_mono := fun bs h1 h2 h3 h4 h5 hpre => hmono ⟨h1, h2, h3, h4, h5⟩ hpre,
      post_stack := fun bs h1 h2 h3 h4 h5 hpre hpo => f.spec.post_stack bs h1 h2 h3 h4 h5
        (by rw [f.pre_eq]; exact himp _ _ _ hpre) hpo,
      post_drop := fun bs h1 h2 h3 h4 h5 hpre hpo => f.spec.post_drop bs h1 h2 h3 h4 h5
        (by rw [f.pre_eq]; exact himp _ _ _ hpre) hpo,
      sound := fun hd hs hp hco hpre hcont => f.spec.sound hd hs hp hco (by rw [f.pre_eq]; exact himp _ _ _ hpre) hcont,
      sound_safe := fun hd hs hp hco hpre hcont =>
        f.spec.sound_safe hd hs hp hco (by rw [f.pre_eq]; exact himp _ _ _ hpre) hcont },
    sym_eq := f.sym_eq, paramTys_eq := f.paramTys_eq, retTy_eq := f.retTy_eq, variadic_eq := f.variadic_eq,
    pre_eq := rfl, post_eq := f.post_eq }

theorem ds_frozenS3_mono {prog : Prog} {gEnv : Env} {m0 m_clean m : Mem}
    {os0 os : OSState} {args : List Val} {bs : List BlockId}
    (h : InitLibzAllProps prog gEnv m0 os0)
    (hslot : StackSlotExt bs m_clean m)
    (hp : DeflateStoredPre prog gEnv m0 os0 m_clean os args ∧ DsStoredS3 prog m_clean args) :
    DeflateStoredPre prog gEnv m0 os0 m os args ∧ DsStoredS3 prog m args := by
  rcases hp with ⟨⟨⟨hlib, sPtr, flush, strmPtr, sb, soff, dw, nI, nO, aI, aO, hargs, hsp, hstrm, hf0, hf5,
      htc, hinv, ⟨st, hst, hst113⟩, ⟨ti, hti⟩, ⟨to_, hto⟩, hlvl_or, hpo, hpend, hsb, hfresh, hm0sb, hsberr,
      r_ni, r_ai, r_no, r_ao, haO, hwr, hdisj, hin_or, hslk0, ⟨lf, hlf, hne⟩⟩, sP2, fl2, hargs2, hlvl⟩,
      stB3, fl3, hargs3, hacc⟩
  subst hsp hstrm hargs
  obtain ⟨rfl, -⟩ := List.cons.inj hargs2
  have e3 := (List.cons.inj hargs3).1
  injection e3 with e3a _
  subst e3a
  rcases htc with ⟨_, _, sblk, hpeq, hsblk, hsperm, hsin, hsal⟩; cases hpeq
  obtain ⟨s0, hs0, _⟩ := hinv.1.2.1
  have hst_eq := hslot.agree dw.stBid (hslot.not_mem_of_some hs0)
  have hsb_eq := hslot.agree sb (hslot.not_mem_of_some hsblk)
  refine ⟨⟨⟨hslot.libGlobalsOk hlib, .ptr dw.stBid 0, flush, .ptr sb soff, sb, soff, dw, nI, nO, aI, aO,
      rfl, rfl, rfl, hf0, hf5, ⟨sb, soff, sblk, rfl, hsb_eq.trans hsblk, hsperm, hsin, hsal⟩,
      stackSlotExt_deflateStateInv h hslot hinv,
      ⟨st, by rw [readIntField?_congr_block _ hst_eq]; exact hst, hst113⟩,
      ⟨ti, by rw [readNatField?_congr_block _ hsb_eq]; exact hti⟩,
      ⟨to_, by rw [readNatField?_congr_block _ hsb_eq]; exact hto⟩, ?_,
      by rw [readField?_congr_block _ hst_eq]; exact hpo,
      by rw [readNatField?_congr_block _ hst_eq]; exact hpend, hsb, hfresh, hm0sb, hsberr,
      by rw [readField?_congr_block _ hsb_eq]; exact r_ni,
      by rw [readNatField?_congr_block _ hsb_eq]; exact r_ai,
      by rw [readField?_congr_block _ hsb_eq]; exact r_no,
      by rw [readNatField?_congr_block _ hsb_eq]; exact r_ao,
      haO, hslot.writable hwr, hdisj, hin_or.imp id (fun ⟨a, b, c⟩ => ⟨hslot.readable a, b, c⟩),
      hslk0.congr_block hst_eq, ⟨lf, by rw [readIntField?_congr_block _ hst_eq]; exact hlf, hne⟩⟩,
    .ptr dw.stBid 0, fl2, hargs2, by rw [readIntField?_congr_block _ hst_eq]; exact hlvl⟩,
    dw.stBid, fl3, hargs3, fun sb' soff' hs => ?_⟩
  rotate_left
  · have hs' := (readField?_congr_block _ hst_eq).symm.trans hs
    have e := hs'.symm.trans hinv.1.2.2.2.2.2.2.2.1
    cases e
    exact (hacc _ _ hs').congr_block hsb_eq
  rcases hlvl_or with ⟨l, hl, hl0⟩ | ⟨dt, hdt⟩
  · exact Or.inl ⟨l, by rw [readIntField?_congr_block _ hst_eq]; exact hl, hl0⟩
  · exact Or.inr ⟨dt, by rw [readIntField?_congr_block _ hsb_eq]; exact hdt⟩


theorem ds_pre0S3_mono {prog : Prog} {gEnv : Env} {m0 m_clean m : Mem}
    {os0 os : OSState} {args : List Val} {bs : List BlockId}
    (h : InitLibzAllProps prog gEnv m0 os0)
    (hslot : StackSlotExt bs m_clean m)
    (hp : DsStoredPre0 prog gEnv m0 os0 m_clean os args ∧ DsStoredS3 prog m_clean args) :
    DsStoredPre0 prog gEnv m0 os0 m os args ∧ DsStoredS3 prog m args := by
  rcases hp with ⟨⟨⟨hlib, sPtr, flush, strmPtr, sb, soff, dw, nI, nO, aI, aO, hargs, hsp, hstrm, hf0, hf5,
      htc, hinv, ⟨st, hst, hst113⟩, ⟨ti, hti⟩, ⟨to_, hto⟩, hlvl_or, hpo, hpend, hsb, hfresh, hm0sb, hsberr,
      r_ni, r_ai, r_no, r_ao, hwr, hdisj, hin_or, hslk0, ⟨lf, hlf, hne⟩⟩, sP2, fl2, hargs2, hlvl⟩,
      stB3, fl3, hargs3, hacc⟩
  subst hsp hstrm hargs
  obtain ⟨rfl, -⟩ := List.cons.inj hargs2
  have e3 := (List.cons.inj hargs3).1
  injection e3 with e3a _
  subst e3a
  rcases htc with ⟨_, _, sblk, hpeq, hsblk, hsperm, hsin, hsal⟩; cases hpeq
  obtain ⟨s0, hs0, _⟩ := hinv.1.2.1
  have hst_eq := hslot.agree dw.stBid (hslot.not_mem_of_some hs0)
  have hsb_eq := hslot.agree sb (hslot.not_mem_of_some hsblk)
  refine ⟨⟨⟨hslot.libGlobalsOk hlib, .ptr dw.stBid 0, flush, .ptr sb soff, sb, soff, dw, nI, nO, aI, aO,
      rfl, rfl, rfl, hf0, hf5, ⟨sb, soff, sblk, rfl, hsb_eq.trans hsblk, hsperm, hsin, hsal⟩,
      stackSlotExt_deflateStateInv h hslot hinv,
      ⟨st, by rw [readIntField?_congr_block _ hst_eq]; exact hst, hst113⟩,
      ⟨ti, by rw [readNatField?_congr_block _ hsb_eq]; exact hti⟩,
      ⟨to_, by rw [readNatField?_congr_block _ hsb_eq]; exact hto⟩, ?_,
      by rw [readField?_congr_block _ hst_eq]; exact hpo,
      by rw [readNatField?_congr_block _ hst_eq]; exact hpend, hsb, hfresh, hm0sb, hsberr,
      by rw [readField?_congr_block _ hsb_eq]; exact r_ni,
      by rw [readNatField?_congr_block _ hsb_eq]; exact r_ai,
      by rw [readField?_congr_block _ hsb_eq]; exact r_no,
      by rw [readNatField?_congr_block _ hsb_eq]; exact r_ao,
      hwr.imp id hslot.writable, hdisj, hin_or.imp id (fun ⟨a, b, c⟩ => ⟨hslot.readable a, b, c⟩),
      hslk0.congr_block hst_eq, ⟨lf, by rw [readIntField?_congr_block _ hst_eq]; exact hlf, hne⟩⟩,
    .ptr dw.stBid 0, fl2, hargs2, by rw [readIntField?_congr_block _ hst_eq]; exact hlvl⟩,
    dw.stBid, fl3, hargs3, fun sb' soff' hs => ?_⟩
  rotate_left
  · have hs' := (readField?_congr_block _ hst_eq).symm.trans hs
    have e := hs'.symm.trans hinv.1.2.2.2.2.2.2.2.1
    cases e
    exact (hacc _ _ hs').congr_block hsb_eq
  rcases hlvl_or with ⟨l, hl, hl0⟩ | ⟨dt, hdt⟩
  · exact Or.inl ⟨l, by rw [readIntField?_congr_block _ hst_eq]; exact hl, hl0⟩
  · exact Or.inr ⟨dt, by rw [readIntField?_congr_block _ hsb_eq]; exact hdt⟩


end Zlib.Proof
