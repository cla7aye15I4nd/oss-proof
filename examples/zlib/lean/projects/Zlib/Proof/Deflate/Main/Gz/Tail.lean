import Zlib.Proof.Deflate.Main.Gz.Extra

/-!
# `deflate()` gzip states — the `flush_pending` precondition after a local step (`Zlib.Proof.DeflateMainGzTail`)
-/

namespace Zlib.Proof.DeflateMainGz

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Deflate Zlib.Proof Zlib.Proof.DeflateMainTrl

theorem dmg_fpPre {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} {mm m7 : Mem} {os : OSState}
    {sb : BlockId} {soff : Int64} {dw : DeflateWitness} {sblk : Block} {to_ : Nat} {nOm : Val} {aOm : Nat}
    (hl : DMLocal prog gEnv m0 os0 mm m7 os sb soff dw)
    (Ftc : TypedCell prog.tags mm (.ptr sb soff) (.structTy "z_stream_s"))
    (hsblk : mm.blocks sb = some sblk)
    (hto : readNatField? prog.tags mm (.ptr sb soff) "z_stream_s" "total_out" = some to_)
    (Fsbo : sb ∉ dw.ownedList)
    (s_nom : readField? prog.tags mm (.ptr sb soff) "z_stream_s" "next_out" = some nOm)
    (s_aom : readNatField? prog.tags mm (.ptr sb soff) "z_stream_s" "avail_out" = some aOm)
    (Fo : DisjointFrom nOm (fun b => b ∈ dw.ownedList ∨ b = sb) ∧ (aOm = 0 ∨ Writable mm nOm aOm))
    (hbv7 : ∀ b, readNatField? prog.tags m7 (.ptr dw.stBid 0) "internal_state" "bi_valid" = some b → b < 8) :
    FlushPendingPre prog gEnv m0 os0 m7 os [.ptr sb soff] := by
  have hstO : dw.stBid ∈ dw.ownedList := by simp [DeflateWitness.ownedList]
  have hpbO : dw.pbufBid ∈ dw.ownedList := by simp [DeflateWitness.ownedList]
  have hS7 : m7.blocks sb = mm.blocks sb :=
    dmt_local_blk hl (by simp [hsblk]) (fun e => Fsbo (e ▸ hstO)) (fun e => Fsbo (e ▸ hpbO))
  have hwr7 : aOm = 0 ∨ (Writable m7 nOm aOm ∧ DisjointFrom nOm (fun b => b ∈ dw.ownedList ∨ b = sb)) := by
    rcases Fo.2 with h0 | hw
    · exact Or.inl h0
    right; refine ⟨writable_congr_dr (fun b hb => ?_) hw, Fo.1⟩
    have hd' := Fo.1 b hb
    rcases hw with ⟨b', o, blk, hp, hb', _, _⟩
    subst hp; simp only [PtrBlock, Option.some.injEq] at hb; subst hb
    exact dmt_local_blk hl (by simp [hb']) (fun e => hd' (Or.inl (e ▸ hstO))) (fun e => hd' (Or.inl (e ▸ hpbO)))
  refine ⟨hl.1, .ptr sb soff, sb, soff, dw, nOm, aOm, rfl, rfl,
    by rcases Ftc with ⟨b, o, blk, hp, hb, h1', h2', h3'⟩; cases hp; exact ⟨_, _, blk, rfl, hS7.trans hb, h1', h2', h3'⟩,
    hl.2.1, ⟨to_, by rw [readNatField?_congr_block _ hS7]; exact hto⟩, Fsbo,
    by rw [readField?_congr_block _ hS7]; exact s_nom, by rw [readNatField?_congr_block _ hS7]; exact s_aom, hwr7,
    fun b hb h8 => absurd (hbv7 b hb) (by omega)⟩

end Zlib.Proof.DeflateMainGz
