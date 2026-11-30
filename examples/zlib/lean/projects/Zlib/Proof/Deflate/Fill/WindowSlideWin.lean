import Zlib.Proof.Deflate.Fill.WindowSlideChain

/-!
# `fill_window`: frame facts for the slide branch (`Zlib.Proof.DeflateFillWindowSlideWin`)
-/

namespace Zlib.Proof

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Deflate

set_option maxRecDepth 200000
set_option maxHeartbeats 1600000

/-- Fields of `internal_state` written in the slide branch (the four updates and `slide_hash`'s `slid`). -/
def fwSlW : List String := ["match_start", "strstart", "block_start", "insert", "slid"]

theorem fw_slW_disjoint : ∀ g ∈ internalStateSchema.fields, g.name ∉ fwSlW →
    ∀ f ∈ internalStateSchema.fields, f.name ∈ fwSlW → g.off + g.sz ≤ f.off ∨ f.off + f.sz ≤ g.off := by
  decide

theorem fw_slid_field : ∀ f ∈ internalStateSchema.fields, f.name = "slid" → f.off = 5960 ∧ f.sz = 4 := by
  decide

theorem fw_stFrameW {tags : TypeEnv} {m m' : Mem} {st : BlockId} {w : List String} {blk0 blk : Block}
    (hok : StructLayoutOK tags internalStateSchema) (hcomp : StructSchemaComplete tags internalStateSchema)
    (hbo : StBytesOutside m m' st 0 internalStateSchema w) (hw : ∀ x ∈ w, x ∈ fwSlW)
    (hb0 : m.blocks st = some blk0) (hb : m'.blocks st = some blk) :
    ∀ g, g ∉ fwSlW →
      readField? tags m' (.ptr st 0) "internal_state" g = readField? tags m (.ptr st 0) "internal_state" g := by
  intro g hg
  unfold readField?
  rw [show (CTy.structTy "internal_state") = internalStateSchema.ty from rfl]
  cases hfl : fieldLayout? tags internalStateSchema.ty g with
  | none => rfl
  | some p =>
    obtain ⟨foff, fty⟩ := p
    obtain ⟨fd, hmem, hname, hoff, hty⟩ := hcomp g foff fty hfl
    subst hoff hty
    dsimp only [bind, Option.bind]
    rw [fw_int64_ofInt_nat]
    have hsz := (hok.fieldSizesAligns fd hmem).1
    refine StBytesOutside.readVal_disjoint_zero hb0 hb hbo (by have := fw_fields_off_lt fd hmem; omega) ?_
    intro f hf hfw
    rw [hsz]
    exact fw_slW_disjoint fd hmem (hname ▸ hg) f hf (hw _ hfw)

theorem fw_stBytes_of_por {m m' : Mem} {st : BlockId}
    (h : PreservesOutsideRange m m' st (Int64.ofNat 5960) 4) :
    StBytesOutside m m' st 0 internalStateSchema ["slid"] := by
  intro blk0 blk hb0 hb
  obtain ⟨hmeta, hbytes⟩ := h
  obtain ⟨blk', hb', e1, e2, e3, e4, e5⟩ := hmeta blk0 hb0
  rw [hb] at hb'; cases hb'
  refine ⟨⟨e1, e2, e3, e4, e5⟩, fun idx hout => ?_⟩
  obtain ⟨blk'', hb'', hby⟩ := hbytes blk0 hb0
  rw [hb] at hb''; cases hb''
  obtain ⟨f, hf, hfn⟩ : ∃ f ∈ internalStateSchema.fields, f.name = "slid" := by decide
  have hfo := fw_slid_field f hf hfn
  have hn := hout f hf (by rw [hfn]; exact List.mem_singleton_self _)
  have h0 : (0 : Int64).toInt.toNat = 0 := by decide
  rw [h0, hfo.1, hfo.2] at hn
  have h5960 : (Int64.ofNat 5960).toInt = 5960 := by decide
  refine hby idx ?_
  rw [h5960]
  omega

theorem fw_readNat_congr {tags : TypeEnv} {m m' : Mem} {v : Val} {tag g : String}
    (h : readField? tags m' v tag g = readField? tags m v tag g) :
    readNatField? tags m' v tag g = readNatField? tags m v tag g := by
  unfold readNatField?; rw [h]

theorem fw_readInt_congr {tags : TypeEnv} {m m' : Mem} {v : Val} {tag g : String}
    (h : readField? tags m' v tag g = readField? tags m v tag g) :
    readIntField? tags m' v tag g = readIntField? tags m v tag g := by
  unfold readIntField?; rw [h]

theorem fw_typedCell_congr {tags : TypeEnv} {m1 m2 : Mem} {b : BlockId} {off : Int64} {ty : CTy}
    (heq : m2.blocks b = m1.blocks b) (h : TypedCell tags m1 (.ptr b off) ty) :
    TypedCell tags m2 (.ptr b off) ty := by
  rcases h with ⟨_, _, blk, hinj, hb, hp, hin, hal⟩; cases hinj
  exact ⟨b, off, blk, rfl, heq.trans hb, hp, hin, hal⟩

theorem fw_readable_congr {m1 m2 : Mem} {p : Val} {len : Nat}
    (heq : ∀ b, PtrBlock p = some b → m2.blocks b = m1.blocks b) (h : Readable m1 p len) : Readable m2 p len := by
  obtain ⟨b, off, blk, hp, hb, hin, hc⟩ := h
  subst hp
  exact ⟨b, off, blk, rfl, (heq b rfl).trans hb, hin, hc⟩

/-- Block-level frame of the slide branch: memcpy into the window, struct updates, `slide_hash`. -/
theorem fw_slide_blocks {tags : TypeEnv} {m m1 m2 m3 : Mem} {os : OSState} {dw : DeflateWitness}
    {vals2 : FieldVals} {w2 : List String}
    (e2 : ∀ x, x ≠ dw.winBid → m1.blocks x = m.blocks x)
    (e5 : SymHeap1B tags m1 os m2 os dw.stBid 0 internalStateSchema vals2 w2)
    (hfp : FramePreserved m2 m3 (fun b => b = dw.stBid ∨ b = dw.prevBid ∨ b = dw.headBid))
    {x : BlockId} (hx1 : x ≠ dw.winBid) (hx2 : x ≠ dw.stBid) (hx3 : x ≠ dw.prevBid) (hx4 : x ≠ dw.headBid)
    (hs : (m.blocks x).isSome) : m3.blocks x = m.blocks x := by
  have h1 := e2 x hx1
  have hs1 : (m1.blocks x).isSome := by rw [h1]; exact hs
  have h2 : m2.blocks x = m1.blocks x :=
    e5.sh.eff_block.2.2.1 x hs1 (by simp [TouchesBlock]) hx2 (fun h => h)
  have hs2 : (m2.blocks x).isSome := by rw [h2]; exact hs1
  have h3 := hfp.1 x hs2 (by rintro (h | h | h) <;> contradiction)
  rw [h3, h2, h1]

/-- `FwRestLeaves3` from `FwRestLeaves5` at an arbitrary loop-entry memory `mX` where the window
invariant and the `z_stream` input facts hold. -/
theorem fwRestLeaves3_of_5_gen {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {h : InitLibzAllProps prog gEnv m0 os0} {userExt : ExtHandler} {m : Mem} {os : OSState}
    {dw : DeflateWitness} {wsize : Nat} {mX : Mem} {osX : OSState} {sb : BlockId} {soff : Int64}
    {nextIn : Val} {availIn : Nat}
    (hlib : LibGlobalsOk prog gEnv m0 os0 mX osX)
    (htc : TypedCell prog.tags mX (.ptr sb soff) (.structTy "z_stream_s"))
    (hwin : DeflateWindowInv' prog.tags gEnv mX (.ptr sb soff) dw)
    (hti : ∃ ti, readNatField? prog.tags mX (.ptr sb soff) "z_stream_s" "total_in" = some ti)
    (hsb : sb ∉ dw.ownedList)
    (r_ni : readField? prog.tags mX (.ptr sb soff) "z_stream_s" "next_in" = some nextIn)
    (r_ai : readNatField? prog.tags mX (.ptr sb soff) "z_stream_s" "avail_in" = some availIn)
    (hin_or : availIn = 0 ∨ (Readable mX nextIn availIn ∧
      DisjointFrom nextIn (fun b => b = sb ∨ b ∈ dw.ownedList)))
    {more : Nat} (hmore : ∀ s l w,
      readNatField? prog.tags mX (.ptr dw.stBid 0) "internal_state" "strstart" = some s →
      readNatField? prog.tags mX (.ptr dw.stBid 0) "internal_state" "lookahead" = some l →
      readNatField? prog.tags mX (.ptr dw.stBid 0) "internal_state" "w_size" = some w → s + l + more ≤ 2 * w)
    (hl : FwRestLeaves5 h userExt m os dw wsize more mX osX) :
    FwRestLeaves3 h userExt m os dw wsize more mX osX := by
  obtain ⟨sb', soff', vals, valsS, strstart, look, availIn', wblk, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12,
    hbrk, hsome, hne_sb, hne_sw, hrd⟩ := hl
  refine ⟨sb', soff', vals, valsS, strstart, look, availIn', wblk, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12,
    hbrk, hsome, hne_sb, hne_sw, fun hne => ⟨?_, hrd hne⟩⟩
  have r_strm_v : readField? prog.tags mX (.ptr dw.stBid 0) "internal_state" "strm" = some (.ptr sb' soff') :=
    a1.readField?_eq (fld := "strm") rfl (by deflate_schema_field_tac) a3
  have r_strm_w : readField? prog.tags mX (.ptr dw.stBid 0) "internal_state" "strm" = some (.ptr sb soff) := by
    rcases hwin.1 with ⟨_, _, _, _, _, _, _, r, _⟩; exact r
  rw [r_strm_v] at r_strm_w
  injection r_strm_w with e3; injection e3 with esb esoff
  subst esb esoff
  have r_ss := a1.readNatField?_u32 (fld := "strstart") rfl (by deflate_schema_field_tac) a4
    ((BitVec.toNat_ofNat _ _).trans (Nat.mod_eq_of_lt (by omega)))
  have r_lk := a1.readNatField?_u32 (fld := "lookahead") rfl (by deflate_schema_field_tac) a5
    ((BitVec.toNat_ofNat _ _).trans (Nat.mod_eq_of_lt (by omega)))
  exact fw_readBufPre_of_win hlib htc hwin hti hsb r_ni r_ai hin_or r_ss r_lk
    (fun w hw => hmore _ _ w r_ss r_lk hw)

end Zlib.Proof
