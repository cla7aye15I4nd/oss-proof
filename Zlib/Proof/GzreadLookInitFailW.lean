import Zlib.Proof.GzreadLookFailChain
import Zlib.Proof.GzreadLookFailOomPost

/-! # `gz_look`, failed `inflateInit2`: `GzLookInitFailObl` from the locally corrected callee post
`GzrInflateInit2PostW` (`Zlib.Proof.GzreadLookInitFailW`) -/

namespace Zlib.Proof.Gzread
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Gzread Zlib.Proof Zlib.Proof.GzlibCore
set_option maxRecDepth 200000

theorem gzr_availIn0_of_size0 {tP cX cI : Bool} {tags : TypeEnv} {gEnv : Env} {m : Mem} {gw : GzWitness}
    (hinv : GzStateInvBase tP cX cI tags gEnv m gw)
    (hs0 : readNatField? tags m (.ptr gw.gzBid 0) "gz_state" "size" = some 0) :
    readNatField? tags m (.ptr gw.gzBid 136) "z_stream_s" "avail_in" = some 0 := by
  rcases hinv with ⟨_, _, _, _, mode, _, size, _, _, _, _, _, _, _, _, _, _,
    _, _, f3, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hz, _, _⟩
  rw [hs0] at f3; cases f3
  exact (hz rfl).2.2.2.2.2.1

/-- The failure obligation of `GzLookInitObl8`, from `GzrInflateInit2PostW`. -/
theorem gzr_initFailObl_of_W {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} (h : InitLibzAllProps prog gEnv m0 os0)
    {c2 : CallContract} {K : ContPost} {m : Mem} {os : OSState} {gw : GzWitness} {vals0 : FieldVals} {w : BitVec 32}
    {rv1 rv2 : Val} {m4 : Mem} {os4 : OSState} {m5 : Mem}
    {hsz : gzLookVerStr.utf8ByteSize + 1 < ptrDiffLimit} {vb : BlockId} {hle : m5.nextBlock ≤ vb} {base : UInt64}
    {r : BitVec 32} {m' : Mem} {os' : OSState}
    (hpre2 : ∀ m' os' args, os' = os → GzErrorCorePre prog gEnv m0 os0 m' os' args → c2.pre m' os' args)
    (hpost2 : ∀ m' os' args rv m'' os'', c2.post m' os' args rv m'' os'' →
      GzErrorCorePost prog gEnv m0 os0 m' os' args rv m'' os'')
    (hk : K.onReturn = fun rv m'' os'' => FrozenGzLookPost prog gEnv m0 os0 m os [.ptr gw.gzBid 0] rv m'' os'')
    (hp : GzLookPre prog gEnv m0 os0 m os [.ptr gw.gzBid 0])
    (hs0 : readNatField? prog.tags m (.ptr gw.gzBid 0) "gz_state" "size" = some 0)
    (hA : GzLookAfterAlloc prog.tags m os gw.gzBid vals0 w rv1 rv2 m4 os4)
    (hS : GzLookAfterStores prog.tags m4 gw.gzBid ((vals0.set "in" rv1).set "out" rv2) w m5)
    (hpo : GzrInflateInit2PostW prog gEnv m0 os0 (gzLookVerMem m5 hsz vb hle base) os4
      (gzLookInit2Args prog gw.gzBid vb) (.int .i32 r) m' os') (hr : r.toInt ≠ 0) :
    GzLookInitFailObl prog c2 K m' os' gw.gzBid := by
  have hp0 := hp
  obtain ⟨gwL, hargsL, hstepL, _⟩ := hp
  simp only [List.cons.injEq, Val.ptr.injEq, and_true] at hargsL
  obtain ⟨gblk, hgb, _⟩ := hstepL.2.1.2.1
  rw [← hargsL] at hgb
  have hgz0 := hstepL.2.2.2.1 gwL.gzBid (by simp [GzWitness.ownedList])
  rw [← hargsL] at hgz0
  have hne : gw.gzBid ≠ os.errnoBlk := by rw [hstepL.1.2.2.errnoBlkEq]; exact hgz0.2
  have hav0 := gzr_availIn0_of_size0 hstepL.2.1 (by rw [← hargsL]; exact hs0)
  rw [← hargsL] at hav0
  obtain ⟨hW1, _⟩ := hpo.2 _ _ r rfl rfl hr
  have hoff : (Int64.ofInt (Int64.toInt 0 + ((136 : Nat) : Int))) = (136 : Int64) := by decide
  have hW := hW1 "avail_in" (by decide)
  rw [hoff] at hW
  refine gzLookInitFail_mem (by rw [hgb]; rfl) hA hS hpo.1 hr
    (fun rv1' m1 os1 rv2' m2 os2 hp1 hp2 m3 vals3 h3 hv3 h4 hsz' sb hle' base' => ?_)
  have R := gzr_failRel_of_chain h hgb hne hav0 hA hS hpo.1 hr hW hp1 hp2 h3 hv3 h4
  have hos2 : os2 = os := R.1
  have st3 := gzr_stepPre_failRel h hstepL (by rw [← hargsL]; exact hs0) (by rw [← hargsL]; exact R)
  have pre3 := gzLook_oomPre st3 hsz' sb hle' base'
  rw [← hargsL] at pre3
  refine ⟨hpre2 _ _ _ hos2 pre3, fun rv m'' os'' hpo2 => ?_⟩
  show K.onReturn _ _ _
  rw [hk]
  exact gzr_frozenGzLookPost_failOom h hp0 hs0 R hsz' sb hle' base' (hpost2 _ _ _ _ _ _ hpo2)

end Zlib.Proof.Gzread
