import Zlib.Proof.Deflate.Main.Noop
import Zlib.Proof.Deflate.Init.Init2FP
import Zlib.Proof.Deflate.Init.Init2Seg5a

/-!
# `deflate()` — the `ERR_RETURN` post (`Zlib.Proof.DeflateMainErr`)

`ERR_RETURN(strm, err)` writes `strm->msg = z_errmsg[…]` and returns `err ∈ {Z_STREAM_ERROR,
Z_BUF_ERROR}`; `frozenDeflatePost_err` gives `FrozenDeflatePost` for that memory.
-/

namespace Zlib.Proof

open C99 Machine C99.Sem C99.Proof VCGen Zlib.Spec Zlib.Deflate

set_option maxHeartbeats 1600000

theorem dm_zs : zStreamSchema.size = 112 := by decide

theorem frozenDeflatePost_err {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {m mc m1 : Mem} {os : OSState} {sb : BlockId} {soff : Int64} {flush r : BitVec IntKind.i32.bits}
    {vals : FieldVals} {msgv : Val}
    (hpre : DeflatePre prog gEnv m0 os0 m os [.ptr sb soff, .int .i32 flush])
    (hmu : MemBlocksUnchanged m mc)
    (sh : SymHeap1 prog.tags mc os m1 os sb soff zStreamSchema vals ["msg"] (fun _ => False))
    (hcomp : StructSchemaComplete prog.tags zStreamSchema)
    (hmsgv : readField? prog.tags m1 (.ptr sb soff) "z_stream_s" "msg" = some msgv)
    (hmsgok : ∃ mb mblk, msgv = .ptr mb 0 ∧ m1.blocks mb = some mblk ∧ mblk.kind = .global ∧
      mblk.perm = .ro ∧ CString m1 msgv)
    (hlib1 : LibGlobalsOk prog gEnv m0 os0 m1 os)
    (hr : r.toInt = -2 ∨ r.toInt = -5)
    (hbuf : r.toInt ≠ -2 → ∀ ai ao,
      readNatField? prog.tags m (.ptr sb soff) "z_stream_s" "avail_in" = some ai →
      readNatField? prog.tags m (.ptr sb soff) "z_stream_s" "avail_out" = some ao → ao > 0 →
      ∀ dw, DeflateStateInv prog.tags gEnv m (.ptr sb soff) dw →
      (flush.toInt ≠ 4 ∨ readIntField? prog.tags m (.ptr dw.stBid 0) "internal_state" "status" ≠ some 666) →
      ai = 0) :
    FrozenDeflatePostC prog gEnv m0 os0 m os [.ptr sb soff, .int .i32 flush] (.int .i32 r) m1 os := by
  obtain ⟨_, sp, fl, hargs, hst⟩ := hpre
  injection hargs with e1 _
  rcases hst with hbad | ⟨sb', soff', dw, nextIn, nextOut, availIn, availOut, owned, hd, hpt, htc, hinv, _, _, _,
    _, hhd, _, hsbo, _, _, _, hni, hai, hno, hao, _, _, ⟨_, hsl⟩⟩
  · subst hbad; cases e1
  subst hpt; injection e1 with e1 e2; subst e1 e2
  have hb := hmu.2
  have hsoff0 : 0 ≤ soff.toInt := by
    rcases htc with ⟨_, _, _, hpt, _, _, hin0, _⟩; cases hpt; exact (inBounds_iff.mp hin0).1
  have hleA : LocalEffect m mc os os [] (fun _ => False) (fun _ => False) (fun _ => False) :=
    LocalEffect.of_memUnchanged hmu.1 hb
  have hle : LocalEffect m m1 os os [(sb, soff.toInt.toNat, soff.toInt.toNat + 112)]
      (fun _ => False) (fun _ => False) (fun _ => False) := by
    refine d5_norm (hleA.trans sh.eff) ?_ ?_ ?_ ?_ ?_
    · rintro b (h | h | ⟨_, h⟩) _ <;> exact h
    · rintro b (⟨h, _⟩ | h) <;> exact h
    · intro b; simp
    · intro b i _ ⟨r, hr, h1⟩
      rcases List.mem_append.mp hr with h | h
      · simp at h
      · simp only [List.mem_singleton] at h; subst h
        exact ⟨_, List.mem_singleton_self _, by rw [← dm_zs]; exact h1⟩
    · intro b _ ⟨r, hr, h1⟩
      rcases List.mem_append.mp hr with h | h
      · simp at h
      · simp only [List.mem_singleton] at h; subst h
        exact ⟨_, List.mem_singleton_self _, h1⟩
  have hS : ∀ fld, fld ≠ "msg" → readField? prog.tags m1 (.ptr sb soff) "z_stream_s" fld =
      readField? prog.tags m (.ptr sb soff) "z_stream_s" fld := by
    intro fld hne
    exact (d7_rf_eq fun _ _ hfl => sh.readVal_unchanged hcomp hfl (by simpa using hne)).trans
      (readField?_congr_block _ (hb sb))
  have hSN : ∀ fld, fld ≠ "msg" → readNatField? prog.tags m1 (.ptr sb soff) "z_stream_s" fld =
      readNatField? prog.tags m (.ptr sb soff) "z_stream_s" fld := by
    intro fld hne; unfold readNatField?; rw [hS fld hne]
  have hSI : ∀ fld, fld ≠ "msg" → readIntField? prog.tags m1 (.ptr sb soff) "z_stream_s" fld =
      readIntField? prog.tags m (.ptr sb soff) "z_stream_s" fld := by
    intro fld hne; unfold readIntField?; rw [hS fld hne]
  have hown : ∀ b ∈ dw.ownedList, m1.blocks b = m.blocks b := by
    intro b hbo
    have hne : b ≠ sb := fun e => hsbo (e ▸ hbo)
    obtain ⟨blk, hblk, _⟩ := hinv.owned_heap b hbo
    exact hle.2.2.1 b (by simp [hblk])
      (fun ⟨r, hr, h1⟩ => by simp only [List.mem_singleton] at hr; subst hr; exact hne h1.symm) id id
  have hT : ∀ fld, readField? prog.tags m1 (.ptr dw.stBid 0) "internal_state" fld =
      readField? prog.tags m (.ptr dw.stBid 0) "internal_state" fld :=
    fun _ => readField?_congr_block _ (hown _ (by simp [DeflateWitness.ownedList]))
  have hTI : ∀ fld, readIntField? prog.tags m1 (.ptr dw.stBid 0) "internal_state" fld =
      readIntField? prog.tags m (.ptr dw.stBid 0) "internal_state" fld :=
    fun _ => readIntField?_congr_block _ (hown _ (by simp [DeflateWitness.ownedList]))
  have hinv1 : DeflateStateInv prog.tags gEnv m1 (.ptr sb soff) dw :=
    DeflateStateInv.congr_blocks hown ⟨hS _ (by decide), hS _ (by decide), hS _ (by decide), hS _ (by decide),
      hS _ (by decide)⟩ hinv
  obtain ⟨wrap0, hwrap, _⟩ := hinv.1.2.2.2.2.2.2.2.2.2.1
  refine ⟨⟨rfl, hlib1, .ptr sb soff, flush, r, rfl, rfl, Or.inr ⟨sb, soff, dw, nextIn, nextIn, nextOut, nextOut,
    availIn, availIn, availOut, availOut, wrap0, hd, rfl, hinv, hinv1, fun h => ?_, hwrap, hhd,
    (hT _).trans hhd, fun hw => ⟨wrap0, (hTI _).trans hwrap, hw⟩,
    hni, hai, hno, hao, (hS _ (by decide)).trans hni, (hSN _ (by decide)).trans hai, (hS _ (by decide)).trans hno,
    (hSN _ (by decide)).trans hao, Nat.le_refl _, Nat.le_refl _, fun _ => rfl,
    fun h => absurd h (Nat.lt_irrefl _), fun _ => rfl, fun h => absurd h (Nat.lt_irrefl _),
    fun _ => ⟨fun he => by rcases hr with hr | hr <;> simp [hr] at he,
      fun he => by rcases hr with hr | hr <;> simp [hr] at he⟩,
    fun _ _ _ _ _ he => by rcases hr with hr | hr <;> simp [hr] at he,
    fun _ _ _ h => absurd h (Nat.lt_irrefl _),
    fun _ _ _ hao0 hne _ hst => hbuf hne _ _ hai hao hao0 dw hinv (Or.inr hst),
    fun _ _ _ => ⟨msgv, hmsgv, Or.inr hmsgok⟩,
    LocalEffect.to_preservesOutsideRange hle id id (fun i ⟨r, hr, h1, h2, h3⟩ => by
      simp only [List.mem_singleton] at hr; subst hr; dsimp only at h2 h3
      have := Int.toNat_of_nonneg hsoff0; omega),
    LocalEffect.to_framePreserved hle (fun b _ hna => ⟨fun ⟨r, hr, h1⟩ => by
        simp only [List.mem_singleton] at hr; subst hr; exact hna (Or.inl h1.symm), id, id⟩)
      (fun _ _ _ h => h),
    LocalEffect.to_stackPostPreserved hle (fun b h => by
      rcases h with ⟨r, hr, h1⟩ | h
      · simp only [List.mem_singleton] at hr; subst hr; exact Or.inl h1.symm
      · exact h.elim),
    LocalEffect.to_noHeapLeak hle (fun _ h => h.elim), hsl.congr_block (hown _ (by simp [DeflateWitness.ownedList]))⟩⟩,
    .ptr sb soff, _, _, rfl, hle, ⟨fun h => Val.noConfusion h, fun _ _ _ _ _ _ hp _ _ _ _ b h => ?_⟩⟩
  · rcases h with ⟨⟨a, ha⟩, ⟨b', hb'⟩, ⟨c, hc⟩, ⟨d, hd⟩⟩
    exact ⟨⟨a, (hSN _ (by decide)).trans ha⟩, ⟨b', (hSN _ (by decide)).trans hb'⟩,
      ⟨c, (hSN _ (by decide)).trans hc⟩, ⟨d, (hSI _ (by decide)).trans hd⟩⟩
  · injection hp with e1 e2; subst e1 e2
    rcases h with ⟨r, hr, h1⟩ | h
    · simp only [List.mem_singleton] at hr; subst hr; exact Or.inl h1.symm
    · exact h.elim

end Zlib.Proof
