import Zlib.Proof.Deflate.Main.Spec

/-!
# `deflate()` — the unchanged-memory error return (`Zlib.Proof.DeflateMainNoop`)

`return Z_STREAM_ERROR;` from the first entry check (`deflateStateCheck(strm) || flush > Z_BLOCK ||
flush < 0`) leaves memory untouched; `frozenDeflatePost_noop` gives `FrozenDeflatePost` for it.
-/

namespace Zlib.Proof

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Deflate

/-- Identity: the corrected-post builders below already produce `FrozenDeflatePostC`. -/
theorem FrozenDeflatePostC.toC {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {m : Mem} {os : OSState} {args : List Val} {ret : Val} {m' : Mem} {os' : OSState}
    (hpo : FrozenDeflatePostC prog gEnv m0 os0 m os args ret m' os') :
    FrozenDeflatePostC prog gEnv m0 os0 m os args ret m' os' := hpo

theorem frozenDeflatePost_noop {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {m : Mem} {os : OSState} {strmPtr : Val} {flush r : BitVec IntKind.i32.bits}
    (hpre : DeflatePre prog gEnv m0 os0 m os [strmPtr, .int .i32 flush]) (hr : r.toInt = -2) :
    FrozenDeflatePostC prog gEnv m0 os0 m os [strmPtr, .int .i32 flush] (.int .i32 r) m os := by
  obtain ⟨hlib, sp, fl, hargs, hst⟩ := hpre
  injection hargs with e1 _
  subst e1
  have hle : LocalEffect m m os os [] (fun _ => False) (fun _ => False) (fun _ => False) :=
    LocalEffect.refl m os
  refine ⟨⟨rfl, hlib, strmPtr, flush, r, rfl, rfl, ?_⟩, strmPtr, [], fun _ => False, rfl, hle,
    fun _ => ⟨rfl, fun _ h => h⟩, fun _ _ _ _ _ _ _ _ _ _ _ b h => by
      rcases h with ⟨_, h, _⟩ | h
      · simp at h
      · exact h.elim⟩
  · rcases hst with rfl | ⟨sb, soff, dw, nextIn, nextOut, availIn, availOut, owned, hd, rfl, _, hinv, _, _, _,
      _, hhd, _, _, _, _, _, _, hni, hai, hno, hao, _, _, ⟨_, hsl⟩⟩
    · exact Or.inl ⟨rfl, hr, MemBlocksUnchanged.refl m⟩
    · obtain ⟨wrap0, hwrap, _⟩ := hinv.1.2.2.2.2.2.2.2.2.2.1
      refine Or.inr ⟨sb, soff, dw, nextIn, nextIn, nextOut, nextOut, availIn, availIn, availOut, availOut,
        wrap0, hd, rfl, hinv, hinv, id, hwrap, hhd, hhd, fun _ => ⟨wrap0, hwrap, by assumption⟩,
        hni, hai, hno, hao, hni, hai, hno, hao, Nat.le_refl _, Nat.le_refl _, fun _ => rfl,
        fun h => absurd h (Nat.lt_irrefl _), fun _ => rfl, fun h => absurd h (Nat.lt_irrefl _),
        fun _ => ⟨by omega, by omega⟩, fun _ _ _ _ h0 => by omega,
        fun _ _ _ h => absurd h (Nat.lt_irrefl _), fun _ _ _ _ hne => absurd hr hne,
        fun msg0 hm hok => ⟨msg0, hm, hok⟩,
        LocalEffect.to_preservesOutsideRange hle id id (fun _ hi => by rcases hi with ⟨_, h, _⟩; simp at h),
        LocalEffect.to_framePreserved hle (fun _ _ _ => ⟨fun ht => by rcases ht with ⟨_, h, _⟩; simp at h, id, id⟩) (fun _ _ _ h => h),
        LocalEffect.to_stackPostPreserved hle (fun _ h => by
          rcases h with ⟨_, h, _⟩ | h
          · simp at h
          · exact h.elim),
        LocalEffect.to_noHeapLeak hle (fun _ h => h.elim), hsl⟩

end Zlib.Proof

namespace Zlib.Proof

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Deflate

/-- `frozenDeflatePost_noop` for a memory with the same blocks (e.g. after `deflateStateCheck`). -/
theorem frozenDeflatePost_noop' {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {m m' : Mem} {os : OSState} {strmPtr : Val} {flush r : BitVec IntKind.i32.bits}
    (hpre : DeflatePre prog gEnv m0 os0 m os [strmPtr, .int .i32 flush]) (hr : r.toInt = -2)
    (hmu : MemBlocksUnchanged m m') (hlib' : LibGlobalsOk prog gEnv m0 os0 m' os) :
    FrozenDeflatePostC prog gEnv m0 os0 m os [strmPtr, .int .i32 flush] (.int .i32 r) m' os := by
  obtain ⟨hlib, sp, fl, hargs, hst⟩ := hpre
  injection hargs with e1 _
  subst e1
  have hb := hmu.2
  have hle : LocalEffect m m' os os [] (fun _ => False) (fun _ => False) (fun _ => False) :=
    LocalEffect.of_memUnchanged hmu.1 hb
  refine ⟨⟨rfl, hlib', strmPtr, flush, r, rfl, rfl, ?_⟩, strmPtr, [], fun _ => False, rfl, hle,
    fun _ => ⟨rfl, fun _ h => h⟩, fun _ _ _ _ _ _ _ _ _ _ _ b h => by
      rcases h with ⟨_, h, _⟩ | h
      · simp at h
      · exact h.elim⟩
  rcases hst with rfl | ⟨sb, soff, dw, nextIn, nextOut, availIn, availOut, owned, hd, rfl, _, hinv, _, _, _,
    _, hhd, _, _, _, _, _, _, hni, hai, hno, hao, _, _, ⟨_, hsl⟩⟩
  · exact Or.inl ⟨rfl, hr, hmu⟩
  · obtain ⟨wrap0, hwrap, _⟩ := hinv.1.2.2.2.2.2.2.2.2.2.1
    have rS : ∀ fld, readField? prog.tags m' (.ptr sb soff) "z_stream_s" fld =
        readField? prog.tags m (.ptr sb soff) "z_stream_s" fld := fun _ => readField?_congr_block _ (hb sb)
    have rSN : ∀ fld, readNatField? prog.tags m' (.ptr sb soff) "z_stream_s" fld =
        readNatField? prog.tags m (.ptr sb soff) "z_stream_s" fld := fun _ => readNatField?_congr_block _ (hb sb)
    have rT : ∀ fld, readField? prog.tags m' (.ptr dw.stBid 0) "internal_state" fld =
        readField? prog.tags m (.ptr dw.stBid 0) "internal_state" fld := fun _ => readField?_congr_block _ (hb _)
    have rTI : ∀ fld, readIntField? prog.tags m' (.ptr dw.stBid 0) "internal_state" fld =
        readIntField? prog.tags m (.ptr dw.stBid 0) "internal_state" fld := fun _ => readIntField?_congr_block _ (hb _)
    refine Or.inr ⟨sb, soff, dw, nextIn, nextIn, nextOut, nextOut, availIn, availIn, availOut, availOut,
      wrap0, hd, rfl, hinv, Zlib.Proof.TreesCore.deflateStateInv_congr_all hb hinv, fun h => ?_, hwrap, hhd,
      (rT _).trans hhd, fun hw => ⟨wrap0, (rTI _).trans hwrap, hw⟩,
      hni, hai, hno, hao, (rS _).trans hni, (rSN _).trans hai, (rS _).trans hno, (rSN _).trans hao,
      Nat.le_refl _, Nat.le_refl _, fun _ => rfl,
      fun h => absurd h (Nat.lt_irrefl _), fun _ => rfl, fun h => absurd h (Nat.lt_irrefl _),
      fun _ => ⟨by omega, by omega⟩, fun _ _ _ _ h0 => by omega,
      fun _ _ _ h => absurd h (Nat.lt_irrefl _), fun _ _ _ _ hne => absurd hr hne,
      fun msg0 hm hok => ⟨msg0, (rS _).trans hm, ?_⟩,
      LocalEffect.to_preservesOutsideRange hle id id (fun _ hi => by rcases hi with ⟨_, h, _⟩; simp at h),
      LocalEffect.to_framePreserved hle (fun _ _ _ => ⟨fun ht => by rcases ht with ⟨_, h, _⟩; simp at h, id, id⟩)
        (fun _ _ _ h => h),
      LocalEffect.to_stackPostPreserved hle (fun _ h => by
        rcases h with ⟨_, h, _⟩ | h
        · simp at h
        · exact h.elim),
      LocalEffect.to_noHeapLeak hle (fun _ h => h.elim), hsl.congr_block (hb _)⟩
    · exact StreamAccumulatorsInit.congr_block (hb sb) h
    · rcases hok with rfl | ⟨mb0, mblk0, rfl, hmb, hk, hp, ⟨b, off, len, he, hs⟩⟩
      · exact Or.inl rfl
      · refine Or.inr ⟨mb0, mblk0, rfl, (hb mb0).trans hmb, hk, hp, b, off, len, he, ?_⟩
        injection he with e1 e2; subst e1 e2
        unfold Mem.strlenAt at hs ⊢; rw [hb]; exact hs

end Zlib.Proof
