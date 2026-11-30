import Zlib.Proof.Inflate.Main.CtxHead

/-!
# `Zlib.Proof.InflateMainCtxMk` — building `IfCtx` from `InflatePreG` (pointer case)

Field groups: the stream-cell / buffer facts are the components of `InflatePreG`; the
state-block entry values (`mode0`, `bits0`, `wsize0`, `head0`) come from `InflateStateInv`
(`ifc_mode_ex`, `ifc_bits_ex`, `ifc_wsize_ex`, `ifc_head_ex`); the header facts `hheadBlks` from
`ifc_headBlks`; the callee specifications, the three stack cells and the prologue's `Z_NULL`
tests are inputs of `ifCtxOfPre`.
-/

namespace Zlib.Proof.InflateMain

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Inflate Zlib.Proof Zlib.Proof.InfbackInit

theorem ifc_mode_ex {tags : TypeEnv} {gEnv : Env} {m : Mem} {p : Val} {iw : InflateWitness}
    (h : InflateStateInv tags gEnv m p iw) :
    ∃ n, readNatField? tags m (.ptr iw.stBid 0) "inflate_state" "mode" = some n := by
  rcases h with ⟨_, _, _, _, _, _, _, ⟨n, hn, _⟩, _⟩
  exact ⟨n, hn⟩

theorem ifc_bits_ex {tags : TypeEnv} {gEnv : Env} {m : Mem} {p : Val} {iw : InflateWitness}
    (h : InflateStateInv tags gEnv m p iw) :
    ∃ n, readNatField? tags m (.ptr iw.stBid 0) "inflate_state" "bits" = some n := by
  rcases h with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    ⟨_, bi, _, _, _, _, _, _, _, _, _, _, _, _, _, hbi, _⟩, _⟩
  exact ⟨bi, hbi⟩

theorem ifc_wsize_ex {tags : TypeEnv} {gEnv : Env} {m : Mem} {p : Val} {iw : InflateWitness}
    (h : InflateStateInv tags gEnv m p iw) :
    ∃ n, readNatField? tags m (.ptr iw.stBid 0) "inflate_state" "wsize" = some n := by
  rcases h with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    ⟨_, _, ws, _, _, _, _, _, _, _, hws, _⟩, _⟩
  exact ⟨ws, hws⟩

theorem ifc_head_ex {tags : TypeEnv} {gEnv : Env} {m : Mem} {p : Val} {iw : InflateWitness}
    (h : InflateStateInv tags gEnv m p iw) :
    ∃ hd, readField? tags m (.ptr iw.stBid 0) "inflate_state" "head" = some hd := by
  rcases h with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, ⟨hd, hhd, _⟩, _⟩
  exact ⟨hd, hhd⟩

/-- `IfCtx` from the pointer case of `InflatePreG` and the prologue's data. -/
noncomputable def ifCtxOfPre {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (mIn : Mem) (osIn : OSState) (sb : BlockId) (soff : Int64) (iw : InflateWitness)
    (flush : BitVec 32) (nextIn0 nextOut0 : Val) (availIn0 availOut0 : Nat)
    (hlib0 : LibGlobalsOk prog gEnv m0 os0 mIn osIn)
    (htc0 : TypedCell prog.tags mIn (.ptr sb soff) (.structTy "z_stream_s"))
    (hinv0 : InflateStateInv prog.tags gEnv mIn (.ptr sb soff) iw)
    (htin : ∃ ti, readNatField? prog.tags mIn (.ptr sb soff) "z_stream_s" "total_in" = some ti)
    (htout : ∃ to_, readNatField? prog.tags mIn (.ptr sb soff) "z_stream_s" "total_out" = some to_)
    (hsb_not_own : sb ∉ iw.ownedList) (hfresh : HeapBlocksFreshFromLib m0 os0 iw.ownedList)
    (hsb_m0 : (m0.blocks sb).isNone = true) (hsb_err : sb ≠ os0.errnoBlk)
    (hnin : readField? prog.tags mIn (.ptr sb soff) "z_stream_s" "next_in" = some nextIn0)
    (hain : readNatField? prog.tags mIn (.ptr sb soff) "z_stream_s" "avail_in" = some availIn0)
    (hnout : readField? prog.tags mIn (.ptr sb soff) "z_stream_s" "next_out" = some nextOut0)
    (haout : readNatField? prog.tags mIn (.ptr sb soff) "z_stream_s" "avail_out" = some availOut0)
    (hin_buf : availIn0 = 0 ∨ (Readable mIn nextIn0 availIn0 ∧
      DisjointFrom nextIn0 (fun b => b ∈ iw.ownedList ∨ b = sb)))
    (hout_buf : availOut0 = 0 ∨ (Writable mIn nextOut0 availOut0 ∧
      DisjointFrom nextOut0 (fun b => b ∈ iw.ownedList ∨ b = sb)))
    (hio_disj : availIn0 = 0 ∨ availOut0 = 0 ∨ PtrBlock nextIn0 ≠ PtrBlock nextOut0)
    (hout0 : availOut0 = 0 → ∀ ws,
      readNatField? prog.tags mIn (.ptr iw.stBid 0) "inflate_state" "wsize" = some ws →
      ws = 0 ∨ Readable mIn nextOut0 0)
    (hheadAll : ∀ hd, readField? prog.tags mIn (.ptr iw.stBid 0) "inflate_state" "head" = some hd →
      IfHeadContract prog.tags iw (.ptr sb soff) nextIn0 nextOut0 availIn0 availOut0 mIn hd)
    (hheadLast : HeadLastZero prog.tags mIn iw.stBid)
    (b_ord : BlockId)
    (hord_lu : prog.fnStatics "inflate" = [("order", b_ord, .array (.const_ (.int .u16)) (some 19))])
    (inflateStateCheck : FrozenCallSpec prog zlibPointerConfig (zlibExt userExt)
      inflateTU_fn_inflateStateCheck
      (InflateStateCheckPre prog gEnv m0 os0) (InflateStateCheckPost prog gEnv m0 os0))
    (updatewindow : FrozenCallSpec prog zlibPointerConfig (zlibExt userExt)
      inflateTU_fn_updatewindow
      (UpdatewindowPre prog gEnv m0 os0) (FrozenUpdatewindowPost prog gEnv m0 os0))
    (inflateFixed : FrozenCallSpec prog zlibPointerConfig (zlibExt userExt)
      Zlib.Inftrees.inftreesTU_fn_inflate_fixed
      (InflateFixedPre prog gEnv m0 os0) (FrozenInflateFixedPost prog gEnv m0 os0))
    (inflateTable : FrozenCallSpec prog zlibPointerConfig (zlibExt userExt)
      Zlib.Inftrees.inftreesTU_fn_inflate_table
      (InflateTablePre prog gEnv m0 os0) (FrozenInflateTablePost prog gEnv m0 os0))
    (inflateFast : FrozenCallSpec prog zlibPointerConfig (zlibExt userExt)
      Zlib.Inffast.inffastTU_fn_inflate_fast
      (InflateFastPre prog gEnv m0 os0) (FrozenInflateFastPost prog gEnv m0 os0))
    (hereBid lastBid hbufBid : BlockId)
    (hstk_abs : mIn.blocks hereBid = none ∧ mIn.blocks lastBid = none ∧ mIn.blocks hbufBid = none)
    (hstk_nd : hereBid ≠ lastBid ∧ hereBid ≠ hbufBid ∧ lastBid ≠ hbufBid)
    (hnout_nn : nextOut0 ≠ .null)
    (hnin_shape : nextIn0 = .null ∨ ∃ b o, nextIn0 = .ptr b o)
    (hnin_nn : 0 < availIn0 → nextIn0 ≠ .null)
    (hnout_shape : ∃ b o, nextOut0 = .ptr b o) : IfCtx where
  prog := prog
  gEnv := gEnv
  m0 := m0
  os0 := os0
  h := h
  userExt := userExt
  mIn := mIn
  osIn := osIn
  sb := sb
  soff := soff
  iw := iw
  flush := flush
  nextIn0 := nextIn0
  nextOut0 := nextOut0
  availIn0 := availIn0
  availOut0 := availOut0
  mode0 := Classical.choose (ifc_mode_ex hinv0)
  bits0 := Classical.choose (ifc_bits_ex hinv0)
  hlib0 := hlib0
  htc0 := htc0
  hinv0 := hinv0
  hsb_not_own := hsb_not_own
  hfresh := hfresh
  hsb_m0 := hsb_m0
  hsb_err := hsb_err
  hnin := hnin
  hain := hain
  hnout := hnout
  haout := haout
  hin_buf := hin_buf
  hout_buf := hout_buf
  hio_disj := hio_disj
  hout0 := hout0
  head0 := Classical.choose (ifc_head_ex hinv0)
  hhead0 := Classical.choose_spec (ifc_head_ex hinv0)
  hheadC := hheadAll _ (Classical.choose_spec (ifc_head_ex hinv0))
  hheadBlks := ifc_headBlks (hheadAll _ (Classical.choose_spec (ifc_head_ex hinv0)))
  hmode0 := Classical.choose_spec (ifc_mode_ex hinv0)
  hbits0 := Classical.choose_spec (ifc_bits_ex hinv0)
  hheadLast := hheadLast
  b_ord := b_ord
  hord_lu := hord_lu
  inflateStateCheck := inflateStateCheck
  updatewindow := updatewindow
  inflateFixed := inflateFixed
  inflateTable := inflateTable
  inflateFast := inflateFast
  hereBid := hereBid
  lastBid := lastBid
  hbufBid := hbufBid
  hstk_abs := hstk_abs
  hstk_nd := hstk_nd
  hnout_nn := hnout_nn
  htin := htin
  htout := htout
  wsize0 := Classical.choose (ifc_wsize_ex hinv0)
  hwsize0 := Classical.choose_spec (ifc_wsize_ex hinv0)
  hnin_shape := hnin_shape
  hnin_nn := hnin_nn
  hnout_shape := hnout_shape

end Zlib.Proof.InflateMain
