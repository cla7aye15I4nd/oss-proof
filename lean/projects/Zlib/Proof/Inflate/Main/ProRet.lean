import Zlib.Proof.Inflate.Main.CtxState
import Zlib.Proof.Inflate.Main.Return

/-!
# `Zlib.Proof.InflateMainProRet` — the post of the prologue's `return Z_STREAM_ERROR`

`ifp_post_unchanged`: `FrozenInflatePostLG` for a return with the entry blocks unchanged (context-free
copy of `ifCallPostG_of_unchanged`); `ifp_post_null`: the `strm == Z_NULL` case.
-/

namespace Zlib.Proof.InflateMain

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Inflate Zlib.Proof Zlib.Proof.InfbackInit

theorem ifp_post_unchanged {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {m m' : Mem} {os : OSState} {sb : BlockId} {soff : Int64} {iw : InflateWitness} {flush : BitVec 32}
    {nextIn nextOut : Val} {availIn availOut : Nat} {r : BitVec 32}
    (hlib : LibGlobalsOk prog gEnv m0 os0 m os)
    (hinv : InflateStateInv prog.tags gEnv m (.ptr sb soff) iw)
    (hti : ∃ ti, readNatField? prog.tags m (.ptr sb soff) "z_stream_s" "total_in" = some ti)
    (hto : ∃ to_, readNatField? prog.tags m (.ptr sb soff) "z_stream_s" "total_out" = some to_)
    (hnin : readField? prog.tags m (.ptr sb soff) "z_stream_s" "next_in" = some nextIn)
    (hain : readNatField? prog.tags m (.ptr sb soff) "z_stream_s" "avail_in" = some availIn)
    (hnout : readField? prog.tags m (.ptr sb soff) "z_stream_s" "next_out" = some nextOut)
    (haout : readNatField? prog.tags m (.ptr sb soff) "z_stream_s" "avail_out" = some availOut)
    (hU : MemBlocksUnchanged m m') (hr : r.toInt = -4 ∨ r.toInt = -2) :
    FrozenInflatePostLG prog gEnv m0 os0 m os [.ptr sb soff, .int .i32 flush] (.int .i32 r) m' os := by
  obtain ⟨hnb, hbl⟩ := hU
  have hsb : m'.blocks sb = m.blocks sb := hbl _
  have Fs : ∀ fld, readField? prog.tags m' (Val.ptr sb soff) "z_stream_s" fld =
      readField? prog.tags m (Val.ptr sb soff) "z_stream_s" fld :=
    fun _ => readField?_congr_block _ hsb
  have Ns : ∀ fld, readNatField? prog.tags m' (Val.ptr sb soff) "z_stream_s" fld =
      readNatField? prog.tags m (Val.ptr sb soff) "z_stream_s" fld :=
    fun _ => readNatField?_congr_block _ hsb
  have Is : ∀ fld, readIntField? prog.tags m' (Val.ptr sb soff) "z_stream_s" fld =
      readIntField? prog.tags m (Val.ptr sb soff) "z_stream_s" fld :=
    fun _ => readIntField?_congr_block _ hsb
  have hinv' : InflateStateInv prog.tags gEnv m' (Val.ptr sb soff) iw :=
    InflateStateInv.congr_all_blocks hbl hinv
  have hnt : ∀ b, ¬ TouchesBlock [] b := fun b ⟨r, hr, _⟩ => by cases hr
  have hr0 : r.toInt ≠ 0 := by omega
  have hr1 : r.toInt ≠ 1 := by omega
  refine ⟨⟨⟨rfl, LibGlobalsOk.congr_blocks hbl hlib, (Val.ptr sb soff), flush, r, rfl, rfl,
    Or.inr ⟨sb, soff, iw, iw, nextIn, nextIn, nextOut, nextOut,
      availIn, availIn, availOut, availOut, rfl, hinv, hinv',
      by obtain ⟨ti, h⟩ := hti; exact ⟨ti, (Ns _).trans h⟩,
      by obtain ⟨to_, h⟩ := hto; exact ⟨to_, (Ns _).trans h⟩,
      fun ⟨⟨a, ha⟩, ⟨b, hb⟩, ⟨c, hc⟩, ⟨d, hd⟩⟩ =>
        ⟨⟨a, (Ns _).trans ha⟩, ⟨b, (Ns _).trans hb⟩, ⟨c, (Ns _).trans hc⟩, ⟨d, (Is _).trans hd⟩⟩,
      readField?_congr_block _ (hbl _), rfl, Or.inl rfl,
      hnin, hain, hnout, haout,
      (Fs _).trans hnin, (Ns _).trans hain, (Fs _).trans hnout, (Ns _).trans haout,
      Nat.le_refl _, Nat.le_refl _, fun _ => rfl, fun h => absurd h (Nat.lt_irrefl _),
      fun _ => rfl, fun h => absurd h (Nat.lt_irrefl _), fun h => absurd h hr0,
      fun _ _ _ => by
        rcases hr with h | h
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))
        · exact Or.inr (Or.inr (Or.inr (Or.inl h))),
      fun _ _ h => absurd h hr1, fun msg0 hm0 hsh => ⟨msg0, (Fs _).trans hm0, ?_⟩,
      ⟨fun blk hb => ⟨blk, (hbl _).trans hb, rfl, rfl, rfl, rfl, rfl⟩,
        fun blk hb => ⟨blk, (hbl _).trans hb, fun _ _ => rfl⟩⟩,
      ⟨fun b _ _ => hbl b, fun b blk hn hs _ => by rw [hbl b, hn] at hs; cases hs⟩,
      ⟨hnb, fun b blk hb hk => ⟨fun _ => (hbl b).trans hb, blk, (hbl b).trans hb, hk⟩⟩,
      fun b blk hb _ => Or.inl (by rw [← hbl b, hb]; rfl),
      fun _ hws0 => by rw [readNatField?_congr_block _ (hbl _)]; exact hws0⟩⟩,
    (Val.ptr sb soff), [], (fun _ => False), (fun _ => False), rfl,
    ⟨hnb, rfl, fun b _ _ _ _ => hbl b, fun b blk _ h _ => by rcases h with h | h; exact absurd h (hnt b); exact h.elim,
      fun b h => h.elim, fun b blk hn hs => by rw [hbl b, hn] at hs; cases hs⟩,
    ⟨(fun h => by cases h),
    fun sb soff iw nextOut availOut availOut' _ _ _ _ _ =>
      ⟨fun b h => by rcases h with h | h; exact absurd h (hnt b); exact h.elim, fun b h => h.elim⟩,
    fun h0 => h0.congr (hbl _)⟩⟩,
    fun sb' soff' msg' hh hm' => Or.inl (by
      simp only [List.head?_cons, Option.some.injEq] at hh
      rw [← hh] at hm' ⊢
      rwa [readField?_congr_block _ (hbl _)] at hm')⟩
  · rcases hsh with h | ⟨mb0, mblk0, rfl, hmb, hk, hp, ⟨b, off, len, hp', hlen⟩⟩
    · exact Or.inl h
    · refine Or.inr ⟨mb0, mblk0, rfl, (hbl _).trans hmb, hk, hp, ⟨b, off, len, hp', ?_⟩⟩
      cases hp'
      exact strlenAt_congr_block (hbl _) hlen


theorem ifp_post_null {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {m m' : Mem} {os : OSState} {flush : BitVec 32}
    (hlib : LibGlobalsOk prog gEnv m0 os0 m os) (hU : MemBlocksUnchanged m m') :
    FrozenInflatePostLG prog gEnv m0 os0 m os [.null, .int .i32 flush]
      (.int .i32 (BitVec.ofInt 32 (-((2 : Nat) : Int)))) m' os := by
  obtain ⟨hnb, hbl⟩ := hU
  have hnt : ∀ b, ¬ TouchesBlock [] b := fun b ⟨r, hr, _⟩ => by cases hr
  refine ⟨⟨⟨rfl, LibGlobalsOk.congr_blocks hbl hlib, .null, flush, _, rfl, rfl,
      Or.inl ⟨rfl, by decide, ⟨hnb, hbl⟩⟩⟩,
    .null, [], (fun _ => False), (fun _ => False), rfl,
    ⟨hnb, rfl, fun b _ _ _ _ => hbl b, fun b blk _ h _ => by rcases h with h | h; exact absurd h (hnt b); exact h.elim,
      fun b h => h.elim, fun b blk hn hs => by rw [hbl b, hn] at hs; cases hs⟩,
    fun _ => ⟨rfl, fun _ h => h, fun _ h => h⟩,
    fun sb soff iw nextOut availOut availOut' h => (by cases h), fun h0 => h0.congr (hbl _)⟩,
    fun sb soff msg' hargs => by simp at hargs⟩

end Zlib.Proof.InflateMain
