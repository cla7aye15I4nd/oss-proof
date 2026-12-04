import Zlib.Proof.Inffast.CopyBack

namespace Zlib.Proof

open C99 Machine C99.Sem C99.Proof VCGen Zlib.Spec Zlib.Inffast

/-! ## 3. `inflate_fast` (`CodeTableValid` & `LocalEffect` Helpers, State, and Modular VCs) -/

abbrev strmParamTy : CTy :=
  .typedef "z_streamp" (.ptr (.typedef "z_stream" (.structTy "z_stream_s")))
abbrev infStatePtrTy : CTy := .ptr (.structTy "inflate_state")
abbrev u8ConstPtrTy : CTy := .ptr (.const_ (.int .u8))
abbrev codeConstPtrTy : CTy := .ptr (.const_ codeCTy)

theorem CodeTableValid.to_arraySlice {tags : TypeEnv} {m : Mem} {p : Val}
    {root count : Nat} {isDist : Bool}
    (h : CodeTableValid tags m p root count isDist) :
    ∃ b off, p = .ptr b off ∧
      ArraySlice tags m b off codeCTy count false := by
  rcases h with ⟨_, _, _, _, b, off, blk, rfl, hb, hin, hal, _⟩
  have hsz : sizeofTy tags codeCTy = 4 := sizeofTy_codeCTy tags
  have hal4 : alignofTy tags codeCTy = 2 := alignofTy_codeCTy tags
  refine ⟨b, off, rfl, ?_⟩
  refine ⟨by rw [hsz]; decide, by rw [hal4]; decide, by rw [hsz, hal4]; decide,
    blk, hb, fun hf => False.elim (Bool.false_ne_true hf), ?_, ?_⟩
  · rw [hsz, Nat.mul_comm]; exact hin
  · rw [hal4]; exact hal

theorem CodeTableValid.elemStructAt {tags : TypeEnv} {m : Mem} {b : BlockId} {off : Int64}
    {root count : Nat} {isDist : Bool}
    (htags : tags = (progOfTUs Zlib.allFiles).tags)
    (h : CodeTableValid tags m (.ptr b off) root count isDist)
    {i : Nat} (hi : i < count) :
    ∃ op bits val : Nat,
      op < 256 ∧ bits < 256 ∧ val < 65536 ∧
      CodeSlotEntryValid (decide (i < 2 ^ root)) isDist count root op bits val ∧
      StructAt tags m b (Int64.ofInt (off.toInt + (i * 4 : Nat))) codeCTySchema false
        (((FieldVals.empty.set "op" (.int .u8 (BitVec.ofNat 8 op))).set
          "bits" (.int .u8 (BitVec.ofNat 8 bits))).set
          "val" (.int .u16 (BitVec.ofNat 16 val))) := by
  obtain ⟨b', off', hptr, hslice⟩ := h.to_arraySlice
  cases hptr
  obtain ⟨_, _, op, bits, val, hptr2, ho, hbi, hva, h1, h2, h3, hslot⟩ := h.readSlot hi
  cases hptr2
  have hok : StructLayoutOK tags codeCTySchema := htags ▸ codeCTyLayoutOK
  have hst0 := hslice.elemStructAt hok rfl hi
  have hs1 : StructAt tags m b (Int64.ofInt (off.toInt + (i * 4 : Nat))) codeCTySchema false FieldVals.empty := by
    simpa [codeCTySchema] using hst0
  have hoff0 : Int64.ofInt ((Int64.ofInt (off.toInt + (i * 4 : Nat))).toInt + (0 : Nat)) =
      Int64.ofInt (off.toInt + 4 * (i : Int)) := by
    rw [int64_ofInt_add_left]; congr 1; omega
  have hoff1 : Int64.ofInt ((Int64.ofInt (off.toInt + (i * 4 : Nat))).toInt + (1 : Nat)) =
      Int64.ofInt (off.toInt + 4 * (i : Int) + 1) := by
    rw [int64_ofInt_add_left]; congr 1; omega
  have hoff2 : Int64.ofInt ((Int64.ofInt (off.toInt + (i * 4 : Nat))).toInt + (2 : Nat)) =
      Int64.ofInt (off.toInt + 4 * (i : Int) + 2) := by
    rw [int64_ofInt_add_left]; congr 1; omega
  have hs2 := hs1.withField (fld := "op") (fd := ⟨"op", 0, .int .u8, 1, 1⟩) rfl (hoff0 ▸ ho)
  have hs3 := hs2.withField (fld := "bits") (fd := ⟨"bits", 1, .int .u8, 1, 1⟩) rfl (hoff1 ▸ hbi)
  have hs4 := hs3.withField (fld := "val") (fd := ⟨"val", 2, .int .u16, 2, 2⟩) rfl (hoff2 ▸ hva)
  exact ⟨op, bits, val, h1, h2, h3, hslot, hs4⟩

theorem LocalEffect.step_memMutRange {mInit m m' : Mem} {osInit os : OSState}
    {mr : List (BlockId × Nat × Nat)} {b : BlockId} {lo hi : Nat}
    (heff : LocalEffect mInit m osInit os mr (fun _ => False) (fun _ => False) (fun _ => False))
    (hmut : MemMutRange m m' b lo hi)
    (hb_some : (m.blocks b).isSome = true)
    (htouch : TouchesBlock mr b)
    (hin : ∀ i, lo ≤ i → i < hi → InMutRanges mr b i) :
    LocalEffect mInit m' osInit os mr (fun _ => False) (fun _ => False) (fun _ => False) := by
  have hstep := LocalEffect.of_memMutRange (os := os) hmut hb_some
  have hcomp := heff.trans hstep
  have hmono := hcomp.mono (mr2 := mr) (mb2 := fun _ => False) (a2 := fun _ => False)
    (fun x i hx => by
      rw [inMutRanges_append] at hx
      rcases hx with h1 | h2
      · exact h1
      · rcases h2 with ⟨r, hr, hrb, hlo, hhi⟩
        simp only [List.mem_singleton] at hr
        subst hr; dsimp only at hrb hlo hhi; subst hrb
        exact hin i hlo hhi)
    (fun x hx => by
      rw [touchesBlock_append] at hx
      rcases hx with h1 | h2
      · exact h1
      · rcases h2 with ⟨r, hr, hrb⟩
        simp only [List.mem_singleton] at hr
        subst hr; dsimp only at hrb; subst hrb
        exact htouch)
    (fun _ h => by simp at h)
    (fun _ h => by simp at h)
  rcases hmono with ⟨h1, h2, h3, h4, h5, h6⟩
  refine ⟨h1, h2, ?_, ?_, ?_, h6⟩
  · intro x hx1 hx2 hx3 hnf
    exact h3 x hx1 hx2 hx3 (fun hf => hnf (by rcases hf with h | ⟨h, _⟩ <;> exact h))
  · intro x blk hb htm hnf
    exact h4 x blk hb htm (fun hf => hnf (by rcases hf with h | ⟨h, _⟩ <;> exact h))
  · intro x hx
    exact h5 x (Or.inl hx)

theorem LocalEffect.step_roExt {mInit m m' : Mem} {osInit os : OSState}
    {mr : List (BlockId × Nat × Nat)}
    (heff : LocalEffect mInit m osInit os mr (fun _ => False) (fun _ => False) (fun _ => False))
    (hro : ROExt m m') :
    LocalEffect mInit m' osInit os mr (fun _ => False) (fun _ => False) (fun _ => False) := by
  have hcomp := heff.trans (LocalEffect.of_roExt hro)
  have hmono := hcomp.mono (mr2 := mr) (mb2 := fun _ => False) (a2 := fun _ => False)
    (fun x i hx => by rw [inMutRanges_append] at hx; rcases hx with h | h; exact h; exact False.elim (inMutRanges_nil x i h))
    (fun x hx => by rw [touchesBlock_append] at hx; rcases hx with h | h; exact h; exact False.elim (touchesBlock_nil x h))
    (fun _ h => by rcases h with h1 | h1 | ⟨_, h1⟩ <;> exact h1)
    (fun _ h => by rcases h with ⟨h1, _⟩ | h1 <;> exact h1)
  rcases hmono with ⟨h1, h2, h3, h4, h5, h6⟩
  refine ⟨h1, h2, ?_, ?_, ?_, h6⟩
  · intro x hx1 hx2 hx3 hnf
    exact h3 x hx1 hx2 hx3 (fun hf => hnf (by rcases hf with h | ⟨h, _⟩ <;> exact h))
  · intro x blk hb htm hnf
    exact h4 x blk hb htm (fun hf => hnf (by rcases hf with h | ⟨h, _⟩ <;> exact h))
  · intro x hx
    exact h5 x (Or.inl hx)

theorem strlenAt_allocAt_strLit {m : Mem} {bid : BlockId} (hle : m.nextBlock ≤ bid)
    (base : UInt64) (str : String)
    (hsz : str.utf8ByteSize + 1 < ptrDiffLimit)
    (hnz : ∀ i < str.utf8ByteSize, (str.toUTF8[i]?).getD 0 ≠ 0) :
    let m' := allocAt m bid hle (str.utf8ByteSize + 1) 1 .ro .global base
      (fun i => .byte ((str.toUTF8[i]?).getD 0)) hsz (by decide) (Nat.mod_one _)
    m'.strlenAt bid 0 = some str.utf8ByteSize := by
  intro m'
  let blk0 : Block := {
    size := str.utf8ByteSize + 1
    align := 1
    perm := .ro
    kind := .global
    baseAddr := base
    bytes := fun i => .byte ((str.toUTF8[i]?).getD 0)
    sizeLt := hsz
    alignPos := by decide
    baseAligned := Nat.mod_one _
  }
  have hblk : m'.blocks bid = some blk0 :=
    allocAt_blocks_eq m bid hle (str.utf8ByteSize + 1) 1 .ro .global base
      (fun i => .byte ((str.toUTF8[i]?).getD 0)) hsz (by decide) (Nat.mod_one _)
  unfold Mem.strlenAt
  rw [hblk]
  have h0 : (0 : Int64).toInt = 0 := rfl
  have hg : (0 ≤ (0 : Int64).toInt && (0 : Int64).toInt.toNat ≤ blk0.size) = true := by
    simp [h0]
  dsimp only [bind, Option.bind, pure, Pure.pure, guard]
  have hrec : ∀ rem pos, pos + rem = blk0.size → pos ≤ str.utf8ByteSize →
      Mem.strlenAt.go blk0 0 pos = some str.utf8ByteSize := by
    intro rem
    induction rem with
    | zero =>
      intro pos hsum hpos
      have : blk0.size = str.utf8ByteSize + 1 := rfl
      omega
    | succ r ih =>
      intro pos hsum hpos
      unfold Mem.strlenAt.go
      have hlt : pos < blk0.size := by
        have : blk0.size = str.utf8ByteSize + 1 := rfl
        omega
      simp only [hlt, ↓reduceDIte]
      by_cases heq : pos = str.utf8ByteSize
      · subst heq
        have hnone : str.toUTF8[str.utf8ByteSize]? = none :=
          getElem?_neg str.toUTF8 str.utf8ByteSize (Nat.lt_irrefl _)
        dsimp only [blk0]
        rw [hnone]
        simp
      · have hlt_str : pos < str.utf8ByteSize := by omega
        have hne0 : (str.toUTF8[pos]?).getD 0 ≠ 0 := hnz pos hlt_str
        dsimp only [blk0]
        split
        · next heq0 => exact False.elim (hne0 (MemByte.byte.inj heq0))
        · next _ _ => exact ih (pos + 1) (by omega) (by omega)
        · next heq_u => exact False.elim (heq_u _ rfl)
  simp only [h0, Int.le_refl, decide_true, Int.toNat_zero, Bool.true_and, Nat.zero_le, ↓reduceIte]
  exact hrec blk0.size 0 (Nat.zero_add _) (Nat.zero_le _)

def inffastMutRanges (sb : BlockId) (soff : Int64) (ob : BlockId)
    (outOff0 : Int64) (outCap : Nat) (stBid : BlockId) :
    List (BlockId × Nat × Nat) :=
  [(sb, soff.toInt.toNat, soff.toInt.toNat + 12),
   (sb, soff.toInt.toNat + 24, soff.toInt.toNat + 36),
   (sb, soff.toInt.toNat + 48, soff.toInt.toNat + 56),
   (ob, outOff0.toInt.toNat, outCap),
   (stBid, 8, 12),
   (stBid, 96, 108)]

theorem roByteBuf_of_memMut_disj_or_ne {m m' : Mem} {b b2 : BlockId} {lo hi lo2 hi2 : Nat}
    (h : ROByteBuf m b lo hi) (hmut : MemMutRange m m' b2 lo2 hi2)
    (hdisj : b ≠ b2 ∨ hi ≤ lo2 ∨ hi2 ≤ lo) :
    ROByteBuf m' b lo hi := by
  by_cases hbe : b = b2
  · subst hbe
    rcases hdisj with hne | hle | hge
    · exact absurd rfl hne
    · exact ROByteBuf.of_memMut_disjoint h hmut (Or.inr hle)
    · exact ROByteBuf.of_memMut_disjoint h hmut (Or.inl hge)
  · exact ROByteBuf.of_memMut_ne h hmut hbe

theorem roByteBuf_of_localEffect_inffast_in {m1 m2 : Mem} {os1 os2 : OSState}
    {sb ob stBid ib : BlockId} {soff outOff0 : Int64} {outCap lo hi : Nat}
    (hbuf : ROByteBuf m1 ib lo hi)
    (heff : LocalEffect m1 m2 os1 os2
      (inffastMutRanges sb soff ob outOff0 outCap stBid)
      (fun _ => False) (fun _ => False) (fun _ => False))
    (hsb : ib ≠ sb) (hob : ib ≠ ob ∨ hi ≤ outOff0.toInt.toNat ∨ outCap ≤ lo) (hst : ib ≠ stBid) :
    ROByteBuf m2 ib lo hi := by
  rcases hbuf with ⟨blk, hb, h1, h2, hbytes⟩
  by_cases hbe : ib = ob
  · subst hbe
    have htm : TouchesBlock (inffastMutRanges sb soff ib outOff0 outCap stBid) ib :=
      ⟨(ib, outOff0.toInt.toNat, outCap), by simp [inffastMutRanges], rfl⟩
    obtain ⟨blk', hb', hmeta, hkeep⟩ := heff.2.2.2.1 ib blk hb (Or.inl htm) (by simp)
    refine ⟨blk', hb', h1, hmeta.1.symm ▸ h2, fun i hlo hhi => ?_⟩
    have hni : ¬ InMutRanges (inffastMutRanges sb soff ib outOff0 outCap stBid) ib i := by
      simp only [InMutRanges, inffastMutRanges, List.mem_cons, List.not_mem_nil, or_false]
      rintro ⟨⟨_, _, _⟩, hmem, hb_eq, hrl, hrh⟩
      rcases hmem with hr | hr | hr | hr | hr | hr <;> rw [hr] at hb_eq hrl hrh <;> dsimp only at hb_eq hrl hrh
      · exact hsb hb_eq.symm
      · exact hsb hb_eq.symm
      · exact hsb hb_eq.symm
      · rcases hob with hne | hle | hge
        · exact absurd rfl hne
        · omega
        · omega
      · exact hst hb_eq.symm
      · exact hst hb_eq.symm
    rw [hkeep (by simp) i hni]
    exact hbytes i hlo hhi
  · have hnot : ¬ TouchesBlock (inffastMutRanges sb soff ob outOff0 outCap stBid) ib := by
      simp only [TouchesBlock, inffastMutRanges, List.mem_cons, List.not_mem_nil, or_false]
      rintro ⟨⟨_, _, _⟩, hmem, hb_eq⟩
      rcases hmem with hr | hr | hr | hr | hr | hr <;> rw [hr] at hb_eq
      · exact hsb hb_eq.symm
      · exact hsb hb_eq.symm
      · exact hsb hb_eq.symm
      · exact hbe hb_eq.symm
      · exact hst hb_eq.symm
      · exact hst hb_eq.symm
    have heq := heff.2.2.1 ib (by simp [hb]) hnot (by simp) (by simp)
    exact ROByteBuf.blocks_eq ⟨blk, hb, h1, h2, hbytes⟩ heq

/-- Local-footprint-strengthened postcondition for `inflate_fast`. -/
def InflateFastLocalPost (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState)
    (m : Mem) (os : OSState) (args : List Val) (ret : Val) (m' : Mem) (os' : OSState) : Prop :=
  InflateFastPost prog gEnv m0 os0 m os args ret m' os' ∧
  ∃ (sb ob stBid : BlockId) (soff ooff : Int64) (availOut : Nat),
    args.head? = some (.ptr sb soff) ∧
    readField? prog.tags m (.ptr sb soff) "z_stream_s" "state" = some (.ptr stBid 0) ∧
    readField? prog.tags m (.ptr sb soff) "z_stream_s" "next_out" = some (.ptr ob ooff) ∧
    readNatField? prog.tags m (.ptr sb soff) "z_stream_s" "avail_out" = some availOut ∧
    LocalEffect m m' os os'
      (inffastMutRanges sb soff ob ooff (ooff.toInt.toNat + availOut) stBid)
      (fun _ => False) (fun _ => False) (fun _ => False) ∧
    (readNatField? prog.tags m' (.ptr stBid 0) "inflate_state" "mode" = some 16209 →
      ∃ mb blk, readField? prog.tags m' (.ptr sb soff) "z_stream_s" "msg" = some (.ptr mb 0) ∧
        m'.blocks mb = some blk ∧ blk.kind = .global ∧ blk.perm = .ro ∧ (m.blocks mb).isNone = true) ∧
    (readNatField? prog.tags m' (.ptr sb soff) "z_stream_s" "avail_out" = some availOut →
      m'.blocks ob = m.blocks ob)

structure InffastCtx where
  prog : Prog
  gEnv : Env
  m0 : Mem
  os0 : OSState
  mInit : Mem
  osInit : OSState
  hlib : LibGlobalsOk prog gEnv m0 os0 mInit osInit
  htags : prog.tags = (progOfTUs Zlib.allFiles).tags
  sb : BlockId
  stBid : BlockId
  ob : BlockId
  ib : BlockId
  soff : Int64
  inOff0 : Int64
  outOff0 : Int64
  start : BitVec 32
  availIn0 : Nat
  availOut0 : Nat
  bits0 : Nat
  hold0 : Nat
  begPos : Nat
  outCap : Nat
  inCap : Nat
  wsize : Nat
  whave : Nat
  wnext : Nat
  winVal : Val
  winBid? : Option (BlockId × Int64)
  back : Bool
  lcodeVal : Val
  dcodeVal : Val
  lcBid : BlockId
  dcBid : BlockId
  lcOff : Int64
  dcOff : Int64
  lenbits : Nat
  distbits : Nat
  lcnt : Nat
  dcnt : Nat
  lmask : BitVec 32
  distmask : BitVec 32
  hob_st : ob ≠ stBid
  hob_sb : ob ≠ sb
  hsb_st : sb ≠ stBid
  hib_st : ib ≠ stBid
  hib_sb : ib ≠ sb
  hib_ob : ib ≠ ob ∨ inCap ≤ outOff0.toInt.toNat ∨ outCap ≤ inOff0.toInt.toNat
  hin0 : 6 ≤ availIn0
  hin0_u32 : availIn0 < 2 ^ 32
  hinOff0_nonneg : 0 ≤ inOff0.toInt
  hinCap : inCap = inOff0.toInt.toNat + availIn0
  hout0 : 258 ≤ availOut0
  hout0_le : availOut0 ≤ start.toNat
  hstart_u32 : start.toNat < 2 ^ 32
  houtOff0_nonneg : 0 ≤ outOff0.toInt
  houtOff0_eq : outOff0.toInt = ((begPos + (start.toNat - availOut0) : Nat) : Int)
  houtCap : outCap = begPos + start.toNat
  hbits0 : bits0 < 8
  hhold0_lt : hold0 < 2 ^ 64
  hwsize_u32 : wsize < 2 ^ 32
  hwsize_le : wsize ≤ 32768
  hwhave_u32 : whave < 2 ^ 32
  hwnext_u32 : wnext < 2 ^ 32
  hlcodeVal : lcodeVal = .ptr lcBid lcOff
  hdcodeVal : dcodeVal = .ptr dcBid dcOff
  hlc_ne_ob : lcBid ≠ ob
  hdc_ne_ob : dcBid ≠ ob
  hlc_ne_st : lcBid ≠ stBid ∨ True
  hlbits : 1 ≤ lenbits ∧ lenbits ≤ 15 ∧ 2 ^ lenbits ≤ lcnt
  hdbits : 1 ≤ distbits ∧ distbits ≤ 15 ∧ 2 ^ distbits ≤ dcnt
  hlmask : lmask = BitVec.ofNat 32 (2 ^ lenbits - 1)
  hdmask : distmask = BitVec.ofNat 32 (2 ^ distbits - 1)
  hlc : CodeTableValid prog.tags mInit lcodeVal lenbits lcnt false
  hdc : CodeTableValid prog.tags mInit dcodeVal distbits dcnt true
  hstrm0_cell : TypedCell prog.tags mInit (.ptr sb soff) (.structTy "z_stream_s")
  hstrm0_state : readField? prog.tags mInit (.ptr sb soff) "z_stream_s" "state" = some (.ptr stBid 0)
  hstrm0_next_in : readField? prog.tags mInit (.ptr sb soff) "z_stream_s" "next_in" = some (.ptr ib inOff0)
  hstrm0_avail_in : readNatField? prog.tags mInit (.ptr sb soff) "z_stream_s" "avail_in" = some availIn0
  hstrm0_next_out : readField? prog.tags mInit (.ptr sb soff) "z_stream_s" "next_out" = some (.ptr ob outOff0)
  hstrm0_avail_out : readNatField? prog.tags mInit (.ptr sb soff) "z_stream_s" "avail_out" = some availOut0
  hstate0_cell : HeapRwBlock mInit stBid 8328 8
  hstate0_mode : readNatField? prog.tags mInit (.ptr stBid 0) "inflate_state" "mode" = some 16200
  hstate0_bits : readNatField? prog.tags mInit (.ptr stBid 0) "inflate_state" "bits" = some bits0
  hob0_rw : ∃ blk, mInit.blocks ob = some blk ∧ blk.perm = .rw
  hob0_size : ∃ blk, mInit.blocks ob = some blk ∧ outCap ≤ blk.size
  hin0_buf : ROByteBuf mInit ib inOff0.toInt.toNat inCap
  hout0_buf : CursorBuf mInit ob begPos outOff0.toInt.toNat outCap
  hstate0_window : readField? prog.tags mInit (.ptr stBid 0) "inflate_state" "window" = some winVal
  hstate0_wsize : readNatField? prog.tags mInit (.ptr stBid 0) "inflate_state" "wsize" = some wsize
  hstate0_whave : readNatField? prog.tags mInit (.ptr stBid 0) "inflate_state" "whave" = some whave
  hstate0_wnext : readNatField? prog.tags mInit (.ptr stBid 0) "inflate_state" "wnext" = some wnext
  hstate0_hold : readNatField? prog.tags mInit (.ptr stBid 0) "inflate_state" "hold" = some hold0
  hstate0_lencode : readField? prog.tags mInit (.ptr stBid 0) "inflate_state" "lencode" = some lcodeVal
  hstate0_distcode : readField? prog.tags mInit (.ptr stBid 0) "inflate_state" "distcode" = some dcodeVal
  hstate0_lenbits : readNatField? prog.tags mInit (.ptr stBid 0) "inflate_state" "lenbits" = some lenbits
  hstate0_distbits : readNatField? prog.tags mInit (.ptr stBid 0) "inflate_state" "distbits" = some distbits
  hstate0_sane : readIntField? prog.tags mInit (.ptr stBid 0) "inflate_state" "sane" = some 1
  hiw_disj : back = false → ∀ iw : InflateWitness,
    InflateStateInv prog.tags gEnv mInit (.ptr sb soff) iw →
    iw.stBid = stBid ∧ sb ∉ iw.ownedList ∧ ob ∉ iw.ownedList
  hback_spec :
    (back = false →
      ((winVal = .null ∧ wsize = 0 ∧ whave = 0 ∧ wnext = 0) ∨
        ∃ wb wblk, winVal = .ptr wb 0 ∧ winBid? = some (wb, 0) ∧
          wb ≠ stBid ∧ wb ≠ ob ∧ wb ≠ ib ∧ wb ≠ sb ∧
          mInit.blocks wb = some wblk ∧ wsize ≤ wblk.size ∧
          whave ≤ wsize ∧ wnext ≤ whave ∧ (whave = 0 ∨ ROByteBuf mInit wb 0 whave) ∧
          (whave < wsize → wnext = whave))) ∧
    (back = true →
      winVal = .ptr ob (Int64.ofNat begPos) ∧
      winBid? = some (ob, Int64.ofNat begPos) ∧
      wnext = 0 ∧ wsize = start.toNat ∧
      (whave = 0 ∨ (whave = wsize ∧ ROByteBuf mInit ob begPos (begPos + wsize))))

theorem InffastCtx.outCap_eq (ctx : InffastCtx) :
    ctx.outCap = ctx.outOff0.toInt.toNat + ctx.availOut0 := by
  have := ctx.houtOff0_eq
  have := ctx.hout0_le
  have := ctx.houtCap
  omega

theorem InffastCtx.begPos_le_outOff0 (ctx : InffastCtx) :
    ctx.begPos ≤ ctx.outOff0.toInt.toNat := by
  have := ctx.houtOff0_eq
  omega

theorem InffastCtx.mutRanges_in_ob (ctx : InffastCtx) {i : Nat}
    (h1 : ctx.outOff0.toInt.toNat ≤ i) (h2 : i < ctx.outCap) :
    InMutRanges (inffastMutRanges ctx.sb ctx.soff ctx.ob ctx.outOff0 ctx.outCap ctx.stBid)
      ctx.ob i :=
  ⟨(ctx.ob, ctx.outOff0.toInt.toNat, ctx.outCap), by simp [inffastMutRanges], rfl, h1, h2⟩

theorem InffastCtx.mutRanges_touches_ob (ctx : InffastCtx) :
    TouchesBlock (inffastMutRanges ctx.sb ctx.soff ctx.ob ctx.outOff0 ctx.outCap ctx.stBid)
      ctx.ob :=
  ⟨(ctx.ob, ctx.outOff0.toInt.toNat, ctx.outCap), by simp [inffastMutRanges], rfl⟩

theorem InffastCtx.mutRanges_touches_sb (ctx : InffastCtx) :
    TouchesBlock (inffastMutRanges ctx.sb ctx.soff ctx.ob ctx.outOff0 ctx.outCap ctx.stBid)
      ctx.sb :=
  ⟨(ctx.sb, ctx.soff.toInt.toNat, ctx.soff.toInt.toNat + 12), by simp [inffastMutRanges], rfl⟩

theorem InffastCtx.mutRanges_touches_st (ctx : InffastCtx) :
    TouchesBlock (inffastMutRanges ctx.sb ctx.soff ctx.ob ctx.outOff0 ctx.outCap ctx.stBid)
      ctx.stBid :=
  ⟨(ctx.stBid, 8, 12), by simp [inffastMutRanges], rfl⟩

structure InffastRegs where
  strm : Val
  start : Val
  state : Val
  inPtr : Val
  lastPtr : Val
  outPtr : Val
  begPtr : Val
  endPtr : Val
  wsize : Val
  whave : Val
  wnext : Val
  window : Val
  back : Val
  hold : Val
  bits : Val
  lcode : Val
  dcode : Val
  lmask : Val
  dmask : Val
  here : Val
  op : Val
  len : Val
  dist : Val
  fromPtr : Val
  hold8 : Val
  last8 : Val
  end8 : Val

def InffastRegs.toEnv (rv : InffastRegs) : RegEnv :=
  [ ("end8", rv.end8, .ptr (.int .u8)),
    ("last8", rv.last8, u8ConstPtrTy),
    ("hold8", rv.hold8, zU8Ty),
    ("from", rv.fromPtr, .ptr (.int .u8)),
    ("dist", rv.dist, .int .u32),
    ("len", rv.len, .int .u32),
    ("op", rv.op, .int .u32),
    ("here", rv.here, codeConstPtrTy),
    ("dmask", rv.dmask, .int .u32),
    ("lmask", rv.lmask, .int .u32),
    ("dcode", rv.dcode, codeConstPtrTy),
    ("lcode", rv.lcode, codeConstPtrTy),
    ("bits", rv.bits, .int .u32),
    ("hold", rv.hold, .int .u64),
    ("back", rv.back, .int .i32),
    ("window", rv.window, .ptr (.int .u8)),
    ("wnext", rv.wnext, .int .u32),
    ("whave", rv.whave, .int .u32),
    ("wsize", rv.wsize, .int .u32),
    ("end", rv.endPtr, .ptr (.int .u8)),
    ("beg", rv.begPtr, .ptr (.int .u8)),
    ("out", rv.outPtr, .ptr (.int .u8)),
    ("last", rv.lastPtr, u8ConstPtrTy),
    ("in", rv.inPtr, u8ConstPtrTy),
    ("state", rv.state, infStatePtrTy),
    ("start", rv.start, .int .u32),
    ("strm", rv.strm, strmParamTy) ]

@[simp] theorem InffastRegs.length_toEnv (rv : InffastRegs) : rv.toEnv.length = 27 := rfl
@[simp] theorem InffastRegs.lookup_strm (rv : InffastRegs) : rv.toEnv.lookup "strm" = some (rv.strm, strmParamTy) := rfl
@[simp] theorem InffastRegs.lookup_start (rv : InffastRegs) : rv.toEnv.lookup "start" = some (rv.start, .int .u32) := rfl
@[simp] theorem InffastRegs.lookup_state (rv : InffastRegs) : rv.toEnv.lookup "state" = some (rv.state, infStatePtrTy) := rfl
@[simp] theorem InffastRegs.lookup_in (rv : InffastRegs) : rv.toEnv.lookup "in" = some (rv.inPtr, u8ConstPtrTy) := rfl
@[simp] theorem InffastRegs.lookup_last (rv : InffastRegs) : rv.toEnv.lookup "last" = some (rv.lastPtr, u8ConstPtrTy) := rfl
@[simp] theorem InffastRegs.lookup_out (rv : InffastRegs) : rv.toEnv.lookup "out" = some (rv.outPtr, .ptr (.int .u8)) := rfl
@[simp] theorem InffastRegs.lookup_beg (rv : InffastRegs) : rv.toEnv.lookup "beg" = some (rv.begPtr, .ptr (.int .u8)) := rfl
@[simp] theorem InffastRegs.lookup_end (rv : InffastRegs) : rv.toEnv.lookup "end" = some (rv.endPtr, .ptr (.int .u8)) := rfl
@[simp] theorem InffastRegs.lookup_wsize (rv : InffastRegs) : rv.toEnv.lookup "wsize" = some (rv.wsize, .int .u32) := rfl
@[simp] theorem InffastRegs.lookup_whave (rv : InffastRegs) : rv.toEnv.lookup "whave" = some (rv.whave, .int .u32) := rfl
@[simp] theorem InffastRegs.lookup_wnext (rv : InffastRegs) : rv.toEnv.lookup "wnext" = some (rv.wnext, .int .u32) := rfl
@[simp] theorem InffastRegs.lookup_window (rv : InffastRegs) : rv.toEnv.lookup "window" = some (rv.window, .ptr (.int .u8)) := rfl
@[simp] theorem InffastRegs.lookup_back (rv : InffastRegs) : rv.toEnv.lookup "back" = some (rv.back, .int .i32) := rfl
@[simp] theorem InffastRegs.lookup_hold (rv : InffastRegs) : rv.toEnv.lookup "hold" = some (rv.hold, .int .u64) := rfl
@[simp] theorem InffastRegs.lookup_bits (rv : InffastRegs) : rv.toEnv.lookup "bits" = some (rv.bits, .int .u32) := rfl
@[simp] theorem InffastRegs.lookup_lcode (rv : InffastRegs) : rv.toEnv.lookup "lcode" = some (rv.lcode, codeConstPtrTy) := rfl
@[simp] theorem InffastRegs.lookup_dcode (rv : InffastRegs) : rv.toEnv.lookup "dcode" = some (rv.dcode, codeConstPtrTy) := rfl
@[simp] theorem InffastRegs.lookup_lmask (rv : InffastRegs) : rv.toEnv.lookup "lmask" = some (rv.lmask, .int .u32) := rfl
@[simp] theorem InffastRegs.lookup_dmask (rv : InffastRegs) : rv.toEnv.lookup "dmask" = some (rv.dmask, .int .u32) := rfl
@[simp] theorem InffastRegs.lookup_here (rv : InffastRegs) : rv.toEnv.lookup "here" = some (rv.here, codeConstPtrTy) := rfl
@[simp] theorem InffastRegs.lookup_op (rv : InffastRegs) : rv.toEnv.lookup "op" = some (rv.op, .int .u32) := rfl
@[simp] theorem InffastRegs.lookup_len (rv : InffastRegs) : rv.toEnv.lookup "len" = some (rv.len, .int .u32) := rfl
@[simp] theorem InffastRegs.lookup_dist (rv : InffastRegs) : rv.toEnv.lookup "dist" = some (rv.dist, .int .u32) := rfl
@[simp] theorem InffastRegs.lookup_from (rv : InffastRegs) : rv.toEnv.lookup "from" = some (rv.fromPtr, .ptr (.int .u8)) := rfl
@[simp] theorem InffastRegs.lookup_hold8 (rv : InffastRegs) : rv.toEnv.lookup "hold8" = some (rv.hold8, zU8Ty) := rfl
@[simp] theorem InffastRegs.lookup_last8 (rv : InffastRegs) : rv.toEnv.lookup "last8" = some (rv.last8, u8ConstPtrTy) := rfl
@[simp] theorem InffastRegs.lookup_end8 (rv : InffastRegs) : rv.toEnv.lookup "end8" = some (rv.end8, .ptr (.int .u8)) := rfl

@[simp] theorem InffastRegs.set_in (rv : InffastRegs) (v : Val) :
    rv.toEnv.set "in" v u8ConstPtrTy = { rv with inPtr := v }.toEnv := rfl
@[simp] theorem InffastRegs.set_out (rv : InffastRegs) (v : Val) :
    rv.toEnv.set "out" v (.ptr (.int .u8)) = { rv with outPtr := v }.toEnv := rfl
@[simp] theorem InffastRegs.set_hold (rv : InffastRegs) (v : Val) :
    rv.toEnv.set "hold" v (.int .u64) = { rv with hold := v }.toEnv := rfl
@[simp] theorem InffastRegs.set_bits (rv : InffastRegs) (v : Val) :
    rv.toEnv.set "bits" v (.int .u32) = { rv with bits := v }.toEnv := rfl
@[simp] theorem InffastRegs.set_here (rv : InffastRegs) (v : Val) :
    rv.toEnv.set "here" v codeConstPtrTy = { rv with here := v }.toEnv := rfl
@[simp] theorem InffastRegs.set_op (rv : InffastRegs) (v : Val) :
    rv.toEnv.set "op" v (.int .u32) = { rv with op := v }.toEnv := rfl
@[simp] theorem InffastRegs.set_len (rv : InffastRegs) (v : Val) :
    rv.toEnv.set "len" v (.int .u32) = { rv with len := v }.toEnv := rfl
@[simp] theorem InffastRegs.set_dist (rv : InffastRegs) (v : Val) :
    rv.toEnv.set "dist" v (.int .u32) = { rv with dist := v }.toEnv := rfl
@[simp] theorem InffastRegs.set_from (rv : InffastRegs) (v : Val) :
    rv.toEnv.set "from" v (.ptr (.int .u8)) = { rv with fromPtr := v }.toEnv := rfl
@[simp] theorem InffastRegs.set_hold8 (rv : InffastRegs) (v : Val) :
    rv.toEnv.set "hold8" v zU8Ty = { rv with hold8 := v }.toEnv := rfl
@[simp] theorem InffastRegs.set_last8 (rv : InffastRegs) (v : Val) :
    rv.toEnv.set "last8" v u8ConstPtrTy = { rv with last8 := v }.toEnv := rfl
@[simp] theorem InffastRegs.set_end8 (rv : InffastRegs) (v : Val) :
    rv.toEnv.set "end8" v (.ptr (.int .u8)) = { rv with end8 := v }.toEnv := rfl
@[simp] theorem InffastRegs.set_state (rv : InffastRegs) (v : Val) :
    rv.toEnv.set "state" v infStatePtrTy = { rv with state := v }.toEnv := rfl
@[simp] theorem InffastRegs.set_last (rv : InffastRegs) (v : Val) :
    rv.toEnv.set "last" v u8ConstPtrTy = { rv with lastPtr := v }.toEnv := rfl
@[simp] theorem InffastRegs.set_beg (rv : InffastRegs) (v : Val) :
    rv.toEnv.set "beg" v (.ptr (.int .u8)) = { rv with begPtr := v }.toEnv := rfl
@[simp] theorem InffastRegs.set_end (rv : InffastRegs) (v : Val) :
    rv.toEnv.set "end" v (.ptr (.int .u8)) = { rv with endPtr := v }.toEnv := rfl
@[simp] theorem InffastRegs.set_wsize (rv : InffastRegs) (v : Val) :
    rv.toEnv.set "wsize" v (.int .u32) = { rv with wsize := v }.toEnv := rfl
@[simp] theorem InffastRegs.set_whave (rv : InffastRegs) (v : Val) :
    rv.toEnv.set "whave" v (.int .u32) = { rv with whave := v }.toEnv := rfl
@[simp] theorem InffastRegs.set_wnext (rv : InffastRegs) (v : Val) :
    rv.toEnv.set "wnext" v (.int .u32) = { rv with wnext := v }.toEnv := rfl
@[simp] theorem InffastRegs.set_window (rv : InffastRegs) (v : Val) :
    rv.toEnv.set "window" v (.ptr (.int .u8)) = { rv with window := v }.toEnv := rfl
@[simp] theorem InffastRegs.set_back (rv : InffastRegs) (v : Val) :
    rv.toEnv.set "back" v (.int .i32) = { rv with back := v }.toEnv := rfl
@[simp] theorem InffastRegs.set_lcode (rv : InffastRegs) (v : Val) :
    rv.toEnv.set "lcode" v codeConstPtrTy = { rv with lcode := v }.toEnv := rfl
@[simp] theorem InffastRegs.set_dcode (rv : InffastRegs) (v : Val) :
    rv.toEnv.set "dcode" v codeConstPtrTy = { rv with dcode := v }.toEnv := rfl
@[simp] theorem InffastRegs.set_lmask (rv : InffastRegs) (v : Val) :
    rv.toEnv.set "lmask" v (.int .u32) = { rv with lmask := v }.toEnv := rfl
@[simp] theorem InffastRegs.set_dmask (rv : InffastRegs) (v : Val) :
    rv.toEnv.set "dmask" v (.int .u32) = { rv with dmask := v }.toEnv := rfl

theorem inffast_inMutRanges_inv {sb ob stBid : BlockId} {soff outOff0 : Int64}
    {outCap : Nat} {b : BlockId} {i : Nat}
    (h : InMutRanges (inffastMutRanges sb soff ob outOff0 outCap stBid) b i) :
    (b = sb ∧ ((soff.toInt.toNat ≤ i ∧ i < soff.toInt.toNat + 12) ∨
      (soff.toInt.toNat + 24 ≤ i ∧ i < soff.toInt.toNat + 36) ∨
      (soff.toInt.toNat + 48 ≤ i ∧ i < soff.toInt.toNat + 56))) ∨
    (b = ob ∧ outOff0.toInt.toNat ≤ i ∧ i < outCap) ∨
    (b = stBid ∧ ((8 ≤ i ∧ i < 12) ∨ (96 ≤ i ∧ i < 108))) := by
  rcases h with ⟨r, hr, hrb, h1, h2⟩
  simp only [inffastMutRanges, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
  · left; exact ⟨hrb.symm, Or.inl ⟨h1, h2⟩⟩
  · left; exact ⟨hrb.symm, Or.inr (Or.inl ⟨h1, h2⟩)⟩
  · left; exact ⟨hrb.symm, Or.inr (Or.inr ⟨h1, h2⟩)⟩
  · right; left; exact ⟨hrb.symm, h1, h2⟩
  · right; right; exact ⟨hrb.symm, Or.inl ⟨h1, h2⟩⟩
  · right; right; exact ⟨hrb.symm, Or.inr ⟨h1, h2⟩⟩

theorem inffast_touchesBlock_inv {sb ob stBid : BlockId} {soff outOff0 : Int64}
    {outCap : Nat} {b : BlockId}
    (h : TouchesBlock (inffastMutRanges sb soff ob outOff0 outCap stBid) b) :
    b = sb ∨ b = ob ∨ b = stBid := by
  rcases h with ⟨r, hr, hrb⟩
  simp only [inffastMutRanges, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
  · exact Or.inl hrb.symm
  · exact Or.inl hrb.symm
  · exact Or.inl hrb.symm
  · exact Or.inr (Or.inl hrb.symm)
  · exact Or.inr (Or.inr hrb.symm)
  · exact Or.inr (Or.inr hrb.symm)

theorem localEffect_inffast_blocks_eq_other {mInit m' : Mem} {osInit os' : OSState}
    {sb ob stBid : BlockId} {soff outOff0 : Int64} {outCap : Nat}
    (heff : LocalEffect mInit m' osInit os'
      (inffastMutRanges sb soff ob outOff0 outCap stBid)
      (fun _ => False) (fun _ => False) (fun _ => False))
    {b : BlockId} (hs : (mInit.blocks b).isSome = true)
    (h1 : b ≠ sb) (h2 : b ≠ ob) (h3 : b ≠ stBid) :
    m'.blocks b = mInit.blocks b := by
  refine heff.2.2.1 b hs ?_ id id
  intro ht
  rcases inffast_touchesBlock_inv ht with rfl | rfl | rfl <;> contradiction

theorem localEffect_inffast_readVal_st_outside {tags : TypeEnv} {mInit m' : Mem}
    {osInit os' : OSState} {sb ob stBid : BlockId} {soff outOff0 : Int64} {outCap : Nat}
    (heff : LocalEffect mInit m' osInit os'
      (inffastMutRanges sb soff ob outOff0 outCap stBid)
      (fun _ => False) (fun _ => False) (fun _ => False))
    (hst_sb : stBid ≠ sb) (hst_ob : stBid ≠ ob)
    {off : Int64} {ty : CTy} {blk : Block}
    (hb : mInit.blocks stBid = some blk)
    (h0 : 0 ≤ off.toInt) (hsz : off.toInt.toNat + sizeofTy tags ty ≤ blk.size)
    (hdisj : off.toInt.toNat + sizeofTy tags ty ≤ 8 ∨
      (12 ≤ off.toInt.toNat ∧ off.toInt.toNat + sizeofTy tags ty ≤ 96) ∨
      108 ≤ off.toInt.toNat) :
    Sem.readVal tags m' stBid off ty = Sem.readVal tags mInit stBid off ty := by
  obtain ⟨blk', hb', hmeta, hbytes⟩ := heff.2.2.2.1 stBid blk hb
    (Or.inl ⟨(stBid, 8, 12), by simp [inffastMutRanges], rfl⟩) id
  have hdisj' : (∀ i, off.toInt.toNat ≤ i → i < off.toInt.toNat + sizeofTy tags ty →
      blk'.bytes i = blk.bytes i) := by
    intro i hi1 hi2
    refine hbytes id i (fun hin => ?_)
    rcases inffast_inMutRanges_inv hin with ⟨heq, _⟩ | ⟨heq, _⟩ | ⟨_, hi_st⟩
    · exact hst_sb heq
    · exact hst_ob heq
    · omega
  have hrb : ∀ len, len ≤ sizeofTy tags ty → m'.readBytes stBid off len = mInit.readBytes stBid off len := by
    intro len hlen
    have hin : Mem.inBounds blk off len = true := inBounds_iff.mpr ⟨h0, by omega⟩
    have hin' : Mem.inBounds blk' off len = true := by simpa [Mem.inBounds, hmeta.1] using hin
    rw [readBytes_of_bounds hb' hin', readBytes_of_bounds hb hin]
    apply congrArg some
    apply List.map_congr_left
    intro i hi_mem
    have hlt := List.mem_range.mp hi_mem
    exact hdisj' (off.toInt.toNat + i) (by omega) (by omega)
  have hal_eq : ∀ al, Mem.isAligned blk' off al = Mem.isAligned blk off al := fun al => by
    simp [Mem.isAligned, hmeta.2.2.2.2]
  unfold Sem.readVal
  match hu : ty.unqual with
  | .int k =>
    have hszk : k.bytes ≤ sizeofTy tags ty := by
      rw [← sizeofTy_unqual, hu, sizeofTy_int]; exact Nat.le_refl _
    simp only [CTy.intKind?, hb, hb', hal_eq, bind, Option.bind]
    congr 2; funext _; rw [hrb k.bytes hszk]
  | .ptr _ =>
    have hszp : 8 ≤ sizeofTy tags ty := by
      rw [← sizeofTy_unqual, hu, sizeofTy_ptr]; exact Nat.le_refl _
    simp only [hb, hb', hal_eq, bind, Option.bind]
    congr 2; funext _; rw [hrb 8 hszp]
  | .bitField base w sh =>
    have size : (sh + w + 7) / 8 ≤ sizeofTy tags ty := by
      rw [← sizeofTy_unqual, hu]; simp [sizeofTy, sizeofAux]
    simp only [hrb _ size]
  | .array _ _ => rfl
  | .enumTy _ isU =>
    let k := if isU then IntKind.u32 else IntKind.i32
    have hsze : k.bytes ≤ sizeofTy tags ty := by
      rw [← sizeofTy_unqual, hu]; exact Nat.le_of_eq (sizeofTy_enum_intKind _ _ _).symm
    simp only [CTy.intKind?, hb, hb', hal_eq, bind, Option.bind]
    congr 2; funext _; rw [hrb k.bytes hsze]
  | .fnPtr _ _ _ =>
    have hszf : 8 ≤ sizeofTy tags ty := by
      rw [← sizeofTy_unqual, hu]; exact Nat.le_of_eq (sizeofTy_fnPtr_bytes _ _ _ _).symm
    simp only [hb, hb', hal_eq, bind, Option.bind]
    congr 2; funext _; rw [hrb 8 hszf]
  | .vaList =>
    have hszv : 24 ≤ sizeofTy tags ty := by
      rw [← sizeofTy_unqual, hu]; unfold sizeofTy sizeofAux; decide
    have hsz24 : sizeofTy tags .vaList = 24 := by unfold sizeofTy sizeofAux; rfl
    simp only [hsz24, bind, Option.bind]; rw [hrb 24 hszv]
  | .bool =>
    have hszb : 1 ≤ sizeofTy tags ty := by
      rw [← sizeofTy_unqual, hu]; unfold sizeofTy sizeofAux; decide
    simp only [bind, Option.bind]; rw [hrb 1 hszb]
  | .flt fk =>
    dsimp only
    cases hik : Sem.fltIntKind? fk with
    | none => rfl
    | some ik =>
      have hszf : ik.bytes ≤ sizeofTy tags ty := by
        rw [← sizeofTy_unqual, hu]; cases fk <;> simp [Sem.fltIntKind?] at hik <;> subst hik <;> unfold sizeofTy sizeofAux <;> decide
      simp only [hb, hb', hal_eq, bind, Option.bind]
      congr 2; funext _; rw [hrb ik.bytes hszf]
  | .void | .const_ _ | .structTy _ | .unionTy _ | .anonStruct _ | .anonUnion _ | .typedef _ _
  | .aligned _ _ | .atomic _ | .int128 _ | .vector _ _ =>
    rfl

theorem localEffect_inffast_readVal_sb_outside {tags : TypeEnv} {mInit m' : Mem}
    {osInit os' : OSState} {sb ob stBid : BlockId} {soff outOff0 : Int64} {outCap : Nat}
    (heff : LocalEffect mInit m' osInit os'
      (inffastMutRanges sb soff ob outOff0 outCap stBid)
      (fun _ => False) (fun _ => False) (fun _ => False))
    (hsb_ob : sb ≠ ob) (hsb_st : sb ≠ stBid)
    {off : Int64} {ty : CTy} {blk : Block}
    (hb : mInit.blocks sb = some blk)
    (h0 : 0 ≤ off.toInt) (hsz : off.toInt.toNat + sizeofTy tags ty ≤ blk.size)
    (hdisj : (soff.toInt.toNat + 12 ≤ off.toInt.toNat ∧
        off.toInt.toNat + sizeofTy tags ty ≤ soff.toInt.toNat + 24) ∨
      (soff.toInt.toNat + 36 ≤ off.toInt.toNat ∧
        off.toInt.toNat + sizeofTy tags ty ≤ soff.toInt.toNat + 48) ∨
      soff.toInt.toNat + 56 ≤ off.toInt.toNat) :
    Sem.readVal tags m' sb off ty = Sem.readVal tags mInit sb off ty := by
  obtain ⟨blk', hb', hmeta, hbytes⟩ := heff.2.2.2.1 sb blk hb
    (Or.inl ⟨(sb, soff.toInt.toNat, soff.toInt.toNat + 12), by simp [inffastMutRanges], rfl⟩) id
  have hdisj' : (∀ i, off.toInt.toNat ≤ i → i < off.toInt.toNat + sizeofTy tags ty →
      blk'.bytes i = blk.bytes i) := by
    intro i hi1 hi2
    refine hbytes id i (fun hin => ?_)
    rcases inffast_inMutRanges_inv hin with ⟨_, hi_sb⟩ | ⟨heq, _⟩ | ⟨heq, _⟩
    · omega
    · exact hsb_ob heq
    · exact hsb_st heq
  have hrb : ∀ len, len ≤ sizeofTy tags ty → m'.readBytes sb off len = mInit.readBytes sb off len := by
    intro len hlen
    have hin : Mem.inBounds blk off len = true := inBounds_iff.mpr ⟨h0, by omega⟩
    have hin' : Mem.inBounds blk' off len = true := by simpa [Mem.inBounds, hmeta.1] using hin
    rw [readBytes_of_bounds hb' hin', readBytes_of_bounds hb hin]
    apply congrArg some
    apply List.map_congr_left
    intro i hi_mem
    have hlt := List.mem_range.mp hi_mem
    exact hdisj' (off.toInt.toNat + i) (by omega) (by omega)
  have hal_eq : ∀ al, Mem.isAligned blk' off al = Mem.isAligned blk off al := fun al => by
    simp [Mem.isAligned, hmeta.2.2.2.2]
  unfold Sem.readVal
  match hu : ty.unqual with
  | .int k =>
    have hszk : k.bytes ≤ sizeofTy tags ty := by
      rw [← sizeofTy_unqual, hu, sizeofTy_int]; exact Nat.le_refl _
    simp only [CTy.intKind?, hb, hb', hal_eq, bind, Option.bind]
    congr 2; funext _; rw [hrb k.bytes hszk]
  | .ptr _ =>
    have hszp : 8 ≤ sizeofTy tags ty := by
      rw [← sizeofTy_unqual, hu, sizeofTy_ptr]; exact Nat.le_refl _
    simp only [hb, hb', hal_eq, bind, Option.bind]
    congr 2; funext _; rw [hrb 8 hszp]
  | .bitField base w sh =>
    have size : (sh + w + 7) / 8 ≤ sizeofTy tags ty := by
      rw [← sizeofTy_unqual, hu]; simp [sizeofTy, sizeofAux]
    simp only [hrb _ size]
  | .array _ _ => rfl
  | .enumTy _ isU =>
    let k := if isU then IntKind.u32 else IntKind.i32
    have hsze : k.bytes ≤ sizeofTy tags ty := by
      rw [← sizeofTy_unqual, hu]; exact Nat.le_of_eq (sizeofTy_enum_intKind _ _ _).symm
    simp only [CTy.intKind?, hb, hb', hal_eq, bind, Option.bind]
    congr 2; funext _; rw [hrb k.bytes hsze]
  | .fnPtr _ _ _ =>
    have hszf : 8 ≤ sizeofTy tags ty := by
      rw [← sizeofTy_unqual, hu]; exact Nat.le_of_eq (sizeofTy_fnPtr_bytes _ _ _ _).symm
    simp only [hb, hb', hal_eq, bind, Option.bind]
    congr 2; funext _; rw [hrb 8 hszf]
  | .vaList =>
    have hszv : 24 ≤ sizeofTy tags ty := by
      rw [← sizeofTy_unqual, hu]; unfold sizeofTy sizeofAux; decide
    have hsz24 : sizeofTy tags .vaList = 24 := by unfold sizeofTy sizeofAux; rfl
    simp only [hsz24, bind, Option.bind]; rw [hrb 24 hszv]
  | .bool =>
    have hszb : 1 ≤ sizeofTy tags ty := by
      rw [← sizeofTy_unqual, hu]; unfold sizeofTy sizeofAux; decide
    simp only [bind, Option.bind]; rw [hrb 1 hszb]
  | .flt fk =>
    dsimp only
    cases hik : Sem.fltIntKind? fk with
    | none => rfl
    | some ik =>
      have hszf : ik.bytes ≤ sizeofTy tags ty := by
        rw [← sizeofTy_unqual, hu]; cases fk <;> simp [Sem.fltIntKind?] at hik <;> subst hik <;> unfold sizeofTy sizeofAux <;> decide
      simp only [hb, hb', hal_eq, bind, Option.bind]
      congr 2; funext _; rw [hrb ik.bytes hszf]
  | .void | .const_ _ | .structTy _ | .unionTy _ | .anonStruct _ | .anonUnion _ | .typedef _ _
  | .aligned _ _ | .atomic _ | .int128 _ | .vector _ _ =>
    rfl

structure InffastMut (ctx : InffastCtx) (rv : InffastRegs) (m : Mem) (os : OSState)
    (inPos outPos bits hold : Nat) (mode : Nat) (strmVals stateVals : FieldVals)
    (madeProgress : Bool) (is64 : Bool) : Prop where
  hm_next : ctx.mInit.nextBlock ≤ m.nextBlock
  hos : os = ctx.osInit
  heff : LocalEffect ctx.mInit m ctx.osInit os
    (inffastMutRanges ctx.sb ctx.soff ctx.ob ctx.outOff0 ctx.outCap ctx.stBid)
    (fun _ => False) (fun _ => False) (fun _ => False)
  hin_bounds : ctx.inOff0.toInt.toNat ≤ inPos ∧ inPos ≤ ctx.inCap
  hout_bounds : ctx.outOff0.toInt.toNat ≤ outPos ∧ outPos ≤ ctx.outCap
  hbits_bound : bits < (if is64 then 64 else 32)
  hhold_bound : hold < 2 ^ 64
  hconserve : 8 * (inPos : Int) - (bits : Int) ≥
    8 * (ctx.inOff0.toInt : Int) - (ctx.bits0 : Int) + (if madeProgress then 1 else 0)
  hmode : mode = 16200 ∨ mode = 16191 ∨ mode = 16209
  hmsg_ok : (mode = 16209 →
    ∃ msg bmsg, strmVals "msg" = some msg ∧ msg = .ptr bmsg 0 ∧
      bmsg ≠ ctx.ob ∧ bmsg ≠ ctx.sb ∧ bmsg ≠ ctx.stBid ∧ CString m msg ∧
      ∃ blk, m.blocks bmsg = some blk ∧ blk.kind = .global ∧ blk.perm = .ro ∧ ctx.mInit.nextBlock ≤ bmsg) ∧
    (mode ≠ 16209 →
      readField? ctx.prog.tags m (.ptr ctx.sb ctx.soff) "z_stream_s" "msg" =
        readField? ctx.prog.tags ctx.mInit (.ptr ctx.sb ctx.soff) "z_stream_s" "msg")
  hstrm : StructAt ctx.prog.tags m ctx.sb ctx.soff zStreamSchema true strmVals
  hstrm_state : strmVals "state" = some (.ptr ctx.stBid 0)
  hstate : StructAt ctx.prog.tags m ctx.stBid 0 inflateStateSchema true stateVals
  hstate_mode : stateVals "mode" = some (.int .u32 (BitVec.ofNat 32 mode))
  hstate_sane : stateVals "sane" = some (.int .i32 1)
  hin_buf : ROByteBuf m ctx.ib ctx.inOff0.toInt.toNat ctx.inCap
  hout_buf : CursorBuf m ctx.ob ctx.begPos outPos ctx.outCap
  hback_win : ctx.back = true → ctx.whave = ctx.wsize →
    ROByteBuf m ctx.ob ctx.begPos (ctx.begPos + ctx.wsize)
  hwin_buf : ctx.back = false → ∀ wb, ctx.winBid? = some (wb, 0) →
    ctx.whave > 0 → ROByteBuf m wb 0 ctx.whave
  hrv_strm : rv.strm = .ptr ctx.sb ctx.soff
  hrv_start : rv.start = .int .u32 ctx.start
  hrv_state : rv.state = .ptr ctx.stBid 0
  hrv_in : rv.inPtr = .ptr ctx.ib (Int64.ofNat inPos)
  hrv_last : rv.lastPtr = .ptr ctx.ib (Int64.ofNat (ctx.inCap - 5))
  hrv_out : rv.outPtr = .ptr ctx.ob (Int64.ofNat outPos)
  hrv_beg : rv.begPtr = .ptr ctx.ob (Int64.ofNat ctx.begPos)
  hrv_end : rv.endPtr = .ptr ctx.ob (Int64.ofNat (ctx.outCap - 257))
  hrv_wsize : rv.wsize = .int .u32 (BitVec.ofNat IntKind.u32.bits ctx.wsize)
  hrv_whave : rv.whave = .int .u32 (BitVec.ofNat IntKind.u32.bits ctx.whave)
  hrv_wnext : rv.wnext = .int .u32 (BitVec.ofNat IntKind.u32.bits ctx.wnext)
  hrv_window : rv.window = ctx.winVal
  hrv_back : rv.back = .int .i32 (if ctx.back then 1 else 0)
  hrv_hold : is64 = false → rv.hold = .int .u64 (BitVec.ofNat IntKind.u64.bits hold)
  hrv_hold8 : is64 = true → rv.hold8 = .int .u64 (BitVec.ofNat IntKind.u64.bits hold)
  hrv_bits : rv.bits = .int .u32 (BitVec.ofNat IntKind.u32.bits bits)
  hrv_lcode : rv.lcode = ctx.lcodeVal
  hrv_dcode : rv.dcode = ctx.dcodeVal
  hrv_lmask : rv.lmask = .int .u32 ctx.lmask
  hrv_dmask : rv.dmask = .int .u32 ctx.distmask
  hrv_last8 : is64 = true → rv.last8 = .ptr ctx.ib (Int64.ofNat (ctx.inCap - 16))
  hrv_end8 : is64 = true → rv.end8 = .ptr ctx.ob (Int64.ofNat (ctx.outCap - 275))
  hob_same : outPos = ctx.outOff0.toInt.toNat → m.blocks ctx.ob = ctx.mInit.blocks ctx.ob

theorem block_eq_of_meta_bytes' {blk blk' : Block} (hm : BlockMetaEq blk blk')
    (hb : ∀ i, blk'.bytes i = blk.bytes i) : blk' = blk := by
  cases blk; cases blk'
  obtain ⟨h1, h2, h3, h4, h5⟩ := hm
  simp only at h1 h2 h3 h4 h5
  subst h1 h2 h3 h4 h5
  congr 1
  funext i; exact hb i

/-- An empty-range `MemMutRange` leaves the block unchanged. -/
theorem MemMutRange.blocks_eq_of_empty {m m' : Mem} {b : BlockId} {lo hi : Nat}
    (h : MemMutRange m m' b lo hi) (hle : hi ≤ lo) (hsome : (m.blocks b).isSome = true) :
    m'.blocks b = m.blocks b := by
  obtain ⟨blk, hb⟩ := Option.isSome_iff_exists.mp hsome
  obtain ⟨blk', hb', hmeta, hbytes⟩ := h.2.2 blk hb
  rw [hb, hb', block_eq_of_meta_bytes' hmeta (fun i => hbytes i (by omega))]

theorem cstring_congr_block {m1 m2 : Mem} {p : Val} {b : BlockId}
    (hp : PtrBlock p = some b) (heq : m2.blocks b = m1.blocks b) (h : CString m1 p) :
    CString m2 p := by
  rcases h with ⟨b', off, len, hptr, hst⟩
  simp only [hptr, PtrBlock, Option.some.injEq] at hp
  subst hp
  exact ⟨b', off, len, hptr, strlenAt_congr_block heq hst⟩

theorem InffastMut.preserve_inflateStateInv {ctx : InffastCtx} {m' : Mem}
    (heff : LocalEffect ctx.mInit m' ctx.osInit ctx.osInit
      (inffastMutRanges ctx.sb ctx.soff ctx.ob ctx.outOff0 ctx.outCap ctx.stBid)
      (fun _ => False) (fun _ => False) (fun _ => False))
    {mode' bits' : Nat}
    (hmode_rd : readNatField? ctx.prog.tags m' (.ptr ctx.stBid 0) "inflate_state" "mode" = some mode')
    (hmode_val : mode' = 16200 ∨ mode' = 16191 ∨ mode' = 16209)
    (hbits_rd : readNatField? ctx.prog.tags m' (.ptr ctx.stBid 0) "inflate_state" "bits" = some bits')
    (hbits_val : bits' < 8)
    (hhold_rd : ∃ hold' : Nat, readNatField? ctx.prog.tags m' (.ptr ctx.stBid 0) "inflate_state" "hold" = some hold')
    (hback_win : ctx.back = true → ctx.whave = ctx.wsize →
      ROByteBuf m' ctx.ob ctx.begPos (ctx.begPos + ctx.wsize))
    {iw : InflateWitness}
    (hiw : InflateStateInv ctx.prog.tags ctx.gEnv ctx.mInit (.ptr ctx.sb ctx.soff) iw) :
    InflateStateInv ctx.prog.tags ctx.gEnv m' (.ptr ctx.sb ctx.soff) iw := by
  rcases iw with ⟨iw_st, iw_win⟩
  have hst_eq : iw_st = ctx.stBid := by
    have h1 := hiw.2.2.1
    rw [ctx.hstrm0_state, Option.some.injEq] at h1
    exact (Val.ptr.inj h1).1.symm
  subst iw_st
  have hiw_orig : InflateStateInv ctx.prog.tags ctx.gEnv ctx.mInit (.ptr ctx.sb ctx.soff)
      ⟨ctx.stBid, iw_win⟩ := hiw
  rcases hiw with ⟨hheap, hwb_ne, hst_f, hza, hzf, hop, hst_strm, hmode0, hlast0, hwrap0, hreqw0,
    hhdict0, hflags0, hdmax0, hcheck0, htotal0, hhead0, hwin0, hmisc0, hnext0, hlcdc0, hmode_cases⟩
  dsimp only at *
  have hst_meta : PreservesBlockMeta ctx.mInit m' ctx.stBid := by
    intro blk hb
    obtain ⟨blk', hb', hmeta, _⟩ := heff.2.2.2.1 ctx.stBid blk hb
      (Or.inl ctx.mutRanges_touches_st) id
    exact ⟨blk', hb', hmeta.1, hmeta.2.1, hmeta.2.2.1, hmeta.2.2.2.1, hmeta.2.2.2.2⟩
  have hsb_blk : ∃ blk, ctx.mInit.blocks ctx.sb = some blk ∧
      Mem.inBounds blk ctx.soff (sizeofTy ctx.prog.tags (.structTy "z_stream_s")) = true := by
    rcases ctx.hstrm0_cell with ⟨_, _, blk, hpt, hb, _, hin, _⟩
    cases hpt; exact ⟨blk, hb, hin⟩
  rcases hsb_blk with ⟨blk_sb, hblk_sb, hin_sb⟩
  have hst_blk : ∃ blk, ctx.mInit.blocks ctx.stBid = some blk ∧ 8328 ≤ blk.size := by
    rcases hheap with ⟨blk, hb, _, _, hsz, _⟩
    exact ⟨blk, hb, hsz⟩
  rcases hst_blk with ⟨blk_st, hblk_st, hsz_st⟩
  have hsb_rd : ∀ (fld : String) (foff : Nat) (fty : CTy),
      fieldLayout? ctx.prog.tags (.structTy "z_stream_s") fld = some (foff, fty) →
      56 ≤ foff → foff + sizeofTy ctx.prog.tags fty ≤ 112 →
      readField? ctx.prog.tags m' (.ptr ctx.sb ctx.soff) "z_stream_s" fld =
        readField? ctx.prog.tags ctx.mInit (.ptr ctx.sb ctx.soff) "z_stream_s" fld := by
    intro fld foff fty hfl h56 h112
    have hblk_in := inBounds_iff.mp hin_sb
    have hsz_z : sizeofTy ctx.prog.tags (.structTy "z_stream_s") = 112 := by
      rw [ctx.htags]; exact sizeofTy_z_stream_s
    have hlt63 : ctx.soff.toInt + (foff : Int) < 2 ^ 63 := by
      have := blk_sb.sizeLt; rw [ptrDiffLimit_val] at this; omega
    have hoff_eq : (Int64.ofInt (ctx.soff.toInt + foff)).toInt = ctx.soff.toInt + foff :=
      int64_ofInt_toInt (by omega) hlt63
    unfold readField?
    simp only [hfl, bind, Option.bind]
    rw [hsz_z] at hblk_in
    exact localEffect_inffast_readVal_sb_outside heff ctx.hob_sb.symm ctx.hsb_st hblk_sb
      (by rw [hoff_eq]; omega) (by rw [hoff_eq]; omega) (Or.inr (Or.inr (by rw [hoff_eq]; omega)))
  have hst_rd : ∀ (fld : String) (foff : Nat) (fty : CTy),
      fieldLayout? ctx.prog.tags (.structTy "inflate_state") fld = some (foff, fty) →
      (foff + sizeofTy ctx.prog.tags fty ≤ 8 ∨
        (12 ≤ foff ∧ foff + sizeofTy ctx.prog.tags fty ≤ 96) ∨
        108 ≤ foff) →
      foff + sizeofTy ctx.prog.tags fty ≤ 8328 →
      readField? ctx.prog.tags m' (.ptr ctx.stBid 0) "inflate_state" fld =
        readField? ctx.prog.tags ctx.mInit (.ptr ctx.stBid 0) "inflate_state" fld := by
    intro fld foff fty hfl hdisj h8328
    have h0 : (0 : Int64).toInt = 0 := rfl
    have hlt63 : (0 : Int64).toInt + (foff : Int) < 2 ^ 63 := by
      have := blk_st.sizeLt; rw [ptrDiffLimit_val] at this; omega
    have hoff_eq : (Int64.ofInt ((0 : Int64).toInt + foff)).toInt = foff := by
      rw [int64_ofInt_toInt (by omega) hlt63, h0, Int.zero_add]
    unfold readField?
    simp only [hfl, bind, Option.bind]
    exact localEffect_inffast_readVal_st_outside heff ctx.hsb_st.symm ctx.hob_st.symm hblk_st
      (by rw [hoff_eq]; omega) (by rw [hoff_eq]; omega) (by rw [hoff_eq]; exact hdisj)
  have hst_nat : ∀ (fld : String) (foff : Nat) (fty : CTy),
      fieldLayout? ctx.prog.tags (.structTy "inflate_state") fld = some (foff, fty) →
      (foff + sizeofTy ctx.prog.tags fty ≤ 8 ∨
        (12 ≤ foff ∧ foff + sizeofTy ctx.prog.tags fty ≤ 96) ∨
        108 ≤ foff) →
      foff + sizeofTy ctx.prog.tags fty ≤ 8328 →
      readNatField? ctx.prog.tags m' (.ptr ctx.stBid 0) "inflate_state" fld =
        readNatField? ctx.prog.tags ctx.mInit (.ptr ctx.stBid 0) "inflate_state" fld := by
    intro fld foff fty hfl hdisj h8328
    unfold readNatField?
    rw [hst_rd fld foff fty hfl hdisj h8328]
  have hst_int : ∀ (fld : String) (foff : Nat) (fty : CTy),
      fieldLayout? ctx.prog.tags (.structTy "inflate_state") fld = some (foff, fty) →
      (foff + sizeofTy ctx.prog.tags fty ≤ 8 ∨
        (12 ≤ foff ∧ foff + sizeofTy ctx.prog.tags fty ≤ 96) ∨
        108 ≤ foff) →
      foff + sizeofTy ctx.prog.tags fty ≤ 8328 →
      readIntField? ctx.prog.tags m' (.ptr ctx.stBid 0) "inflate_state" fld =
        readIntField? ctx.prog.tags ctx.mInit (.ptr ctx.stBid 0) "inflate_state" fld := by
    intro fld foff fty hfl hdisj h8328
    unfold readIntField?
    rw [hst_rd fld foff fty hfl hdisj h8328]
  have hz_fl : ∀ fld foff fty,
      (zStreamSchema.field? fld).map (fun fd => (fd.off, fd.ty)) = some (foff, fty) →
      fieldLayout? ctx.prog.tags (.structTy "z_stream_s") fld = some (foff, fty) := by
    intro fld foff fty h
    cases hfd : zStreamSchema.field? fld with
    | none => simp [hfd] at h
    | some fd =>
      simp only [hfd, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      exact (ctx.htags ▸ zStreamLayoutOK).fieldLayout?_some rfl hfd
  have hst_fl : ∀ fld foff fty,
      (inflateStateSchema.field? fld).map (fun fd => (fd.off, fd.ty)) = some (foff, fty) →
      fieldLayout? ctx.prog.tags (.structTy "inflate_state") fld = some (foff, fty) := by
    intro fld foff fty h
    cases hfd : inflateStateSchema.field? fld with
    | none => simp [hfd] at h
    | some fd =>
      simp only [hfd, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      exact (ctx.htags ▸ inflateStateLayoutOK).fieldLayout?_some rfl hfd
  have hst_codes_eq : ∀ (off : Int64) (ty : CTy),
      1384 ≤ off.toInt → off.toInt.toNat + sizeofTy ctx.prog.tags ty ≤ blk_st.size →
      Sem.readVal ctx.prog.tags m' ctx.stBid off ty =
        Sem.readVal ctx.prog.tags ctx.mInit ctx.stBid off ty := fun off ty hlo hhi =>
    localEffect_inffast_readVal_st_outside heff ctx.hsb_st.symm ctx.hob_st.symm hblk_st
      (by omega) (by omega) (Or.inr (Or.inr (by omega)))
  have hst_codeTable : ∀ p root cnt isD,
      (p = .ptr ctx.stBid 1384 ∨
        (∃ doff : Nat, p = .ptr ctx.stBid (Int64.ofNat (1384 + 4 * doff)) ∧ doff ≤ 1732) ∨
        (∃ gsym gty blk_g, ctx.gEnv.lookup gsym = some (PtrBlock p |>.getD 0, gty) ∧
          ctx.mInit.blocks (PtrBlock p |>.getD 0) = some blk_g ∧ blk_g.perm = .ro)) →
      CodeTableValid ctx.prog.tags ctx.mInit p root cnt isD →
      CodeTableValid ctx.prog.tags m' p root cnt isD := by
    intro p root cnt isD hp_kind hct
    rcases hct with ⟨h1, h2, h3, h4, b, off, blk, rfl, hb, hin, hal, hslots⟩
    rcases hp_kind with h_st0 | ⟨doff, h_std, hdoff⟩ | ⟨gsym, gty, blk_g, _, hg_blk, hg_ro⟩
    · cases h_st0
      rw [hblk_st, Option.some.injEq] at hb; subst blk
      obtain ⟨blk', hb', hmeta, _⟩ := heff.2.2.2.1 ctx.stBid blk_st hblk_st
        (Or.inl ctx.mutRanges_touches_st) id
      refine ⟨h1, h2, h3, h4, ctx.stBid, 1384, blk', rfl, hb', by simpa [Mem.inBounds, hmeta.1] using hin,
        by simpa [Mem.isAligned, hmeta.2.2.2.2] using hal, fun i hi => ?_⟩
      rcases hslots i hi with ⟨op, bits, val, ho, hbi, hva, hlt1, hlt2, hlt3, hsl⟩
      have h0_1384 : (1384 : Int64).toInt = 1384 := by decide
      have hin_blk := inBounds_iff.mp hin
      have hlt63 : (1384 : Int64).toInt + 4 * (i : Int) + 2 < 2 ^ 63 := by
        have := blk_st.sizeLt; rw [ptrDiffLimit_val] at this; omega
      have hoff0 : (Int64.ofInt ((1384 : Int64).toInt + 4 * i)).toInt = 1384 + 4 * i :=
        int64_ofInt_toInt (by omega) (by omega)
      have hoff1 : (Int64.ofInt ((1384 : Int64).toInt + 4 * i + 1)).toInt = 1384 + 4 * i + 1 :=
        int64_ofInt_toInt (by omega) (by omega)
      have hoff2 : (Int64.ofInt ((1384 : Int64).toInt + 4 * i + 2)).toInt = 1384 + 4 * i + 2 :=
        int64_ofInt_toInt (by omega) (by omega)
      have hsz8 : ∀ ty : CTy, ty = .int .u8 ∨ ty = .int .u16 → sizeofTy ctx.prog.tags ty ≤ 2 := by
        intro ty hty; rcases hty with rfl | rfl <;> (simp only [sizeofTy_int, IntKind.bytes]; decide)
      refine ⟨op, bits, val, ?_, ?_, ?_, hlt1, hlt2, hlt3, hsl⟩
      · have hs := hsz8 _ (.inl rfl)
        rw [hst_codes_eq _ _ (by omega) (by rw [hoff0]; omega)]; exact ho
      · have hs := hsz8 _ (.inl rfl)
        rw [hst_codes_eq _ _ (by omega) (by rw [hoff1]; omega)]; exact hbi
      · have hs := hsz8 _ (.inr rfl)
        rw [hst_codes_eq _ _ (by omega) (by rw [hoff2]; omega)]; exact hva
    · cases h_std
      rw [hblk_st, Option.some.injEq] at hb; subst blk
      obtain ⟨blk', hb', hmeta, _⟩ := heff.2.2.2.1 ctx.stBid blk_st hblk_st
        (Or.inl ctx.mutRanges_touches_st) id
      have hdoff_int : (Int64.ofNat (1384 + 4 * doff)).toInt = 1384 + 4 * doff := by
        apply int64_ofNat_toInt; omega
      refine ⟨h1, h2, h3, h4, ctx.stBid, Int64.ofNat (1384 + 4 * doff), blk', rfl, hb',
        by simpa [Mem.inBounds, hmeta.1] using hin,
        by simpa [Mem.isAligned, hmeta.2.2.2.2] using hal, fun i hi => ?_⟩
      rcases hslots i hi with ⟨op, bits, val, ho, hbi, hva, hlt1, hlt2, hlt3, hsl⟩
      have hin_blk := inBounds_iff.mp hin
      have hlt63 : (Int64.ofNat (1384 + 4 * doff)).toInt + 4 * (i : Int) + 2 < 2 ^ 63 := by
        have := blk_st.sizeLt; rw [ptrDiffLimit_val] at this; omega
      have hoff0 : (Int64.ofInt ((Int64.ofNat (1384 + 4 * doff)).toInt + 4 * i)).toInt =
          (Int64.ofNat (1384 + 4 * doff)).toInt + 4 * i := int64_ofInt_toInt (by omega) (by omega)
      have hoff1 : (Int64.ofInt ((Int64.ofNat (1384 + 4 * doff)).toInt + 4 * i + 1)).toInt =
          (Int64.ofNat (1384 + 4 * doff)).toInt + 4 * i + 1 := int64_ofInt_toInt (by omega) (by omega)
      have hoff2 : (Int64.ofInt ((Int64.ofNat (1384 + 4 * doff)).toInt + 4 * i + 2)).toInt =
          (Int64.ofNat (1384 + 4 * doff)).toInt + 4 * i + 2 := int64_ofInt_toInt (by omega) (by omega)
      have hsz8 : ∀ ty : CTy, ty = .int .u8 ∨ ty = .int .u16 → sizeofTy ctx.prog.tags ty ≤ 2 := by
        intro ty hty; rcases hty with rfl | rfl <;> (simp only [sizeofTy_int, IntKind.bytes]; decide)
      refine ⟨op, bits, val, ?_, ?_, ?_, hlt1, hlt2, hlt3, hsl⟩
      · have hs := hsz8 _ (.inl rfl)
        rw [hst_codes_eq _ _ (by omega) (by rw [hoff0]; omega)]; exact ho
      · have hs := hsz8 _ (.inl rfl)
        rw [hst_codes_eq _ _ (by omega) (by rw [hoff1]; omega)]; exact hbi
      · have hs := hsz8 _ (.inr rfl)
        rw [hst_codes_eq _ _ (by omega) (by rw [hoff2]; omega)]; exact hva
    · dsimp only [PtrBlock, Option.getD] at hg_blk
      rw [hb, Option.some.injEq] at hg_blk; subst blk_g
      have hne_sb : b ≠ ctx.sb := by
        intro heq; subst b
        rcases ctx.hstrm0_cell with ⟨_, _, blk_s, hpt, hbs, hpr, _⟩
        cases hpt; rw [hb] at hbs; cases hbs; rw [hg_ro] at hpr; cases hpr
      have hne_st : b ≠ ctx.stBid := by
        intro heq; subst b
        rcases hheap with ⟨blk_s, hbs, _, hpr, _⟩
        rw [hb] at hbs; cases hbs; rw [hg_ro] at hpr; cases hpr
      have hne_ob : b ≠ ctx.ob := by
        intro heq; subst b
        obtain ⟨blk_o, hbo, hpr⟩ := ctx.hob0_rw
        rw [hb] at hbo; cases hbo; rw [hg_ro] at hpr; cases hpr
      exact CodeTableValid.congr_block rfl
        (localEffect_inffast_blocks_eq_other heff (by simp [hb]) hne_sb hne_ob hne_st)
        ⟨h1, h2, h3, h4, b, off, blk, rfl, hb, hin, hal, hslots⟩
  refine ⟨?_, hwb_ne, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- HeapRwBlock m' ctx.stBid 8328 8
    obtain ⟨blk', hb', hsz, hal, hp, hk, _⟩ := hst_meta blk_st hblk_st
    rcases hheap with ⟨blk0, hb0, hk0, hp0, hsz0, hal0⟩
    rw [hblk_st, Option.some.injEq] at hb0; subst blk0
    exact ⟨blk', hb', hk.trans hk0, hp.trans hp0, hsz ▸ hsz0, hal ▸ hal0⟩
  · -- z_stream_s state
    rw [hsb_rd "state" 56 (.ptr (.structTy "internal_state"))
      (hz_fl _ _ _ rfl) (by decide) (by rw [ctx.htags, sizeofTy_ptr]; decide)]
    exact hst_f
  · -- z_stream_s zalloc
    rw [hsb_rd "zalloc" 64 (.typedef "alloc_func" (.fnPtr (.typedef "voidpf" (.ptr .void))
        [.typedef "voidpf" (.ptr .void), .typedef "uInt" (.int .u32), .typedef "uInt" (.int .u32)] false))
      (hz_fl _ _ _ rfl) (by decide) (by rw [ctx.htags, sizeofTy_typedef]; unfold sizeofTy sizeofAux; decide)]
    exact hza
  · -- z_stream_s zfree
    rw [hsb_rd "zfree" 72 (.typedef "free_func" (.fnPtr .void
        [.typedef "voidpf" (.ptr .void), .typedef "voidpf" (.ptr .void)] false))
      (hz_fl _ _ _ rfl) (by decide) (by rw [ctx.htags, sizeofTy_typedef]; unfold sizeofTy sizeofAux; decide)]
    exact hzf
  · -- z_stream_s opaque
    rw [hsb_rd "opaque" 80 (.typedef "voidpf" (.ptr .void))
      (hz_fl _ _ _ rfl) (by decide) (by rw [ctx.htags, sizeofTy_typedef, sizeofTy_ptr]; decide)]
    exact hop
  · -- inflate_state strm
    rw [hst_rd "strm" 0 strmParamTy
      (hst_fl _ _ _ rfl) (Or.inl (by rw [ctx.htags, sizeofTy_typedef, sizeofTy_ptr]; decide))
      (by rw [ctx.htags, sizeofTy_typedef, sizeofTy_ptr]; decide)]
    exact hst_strm
  · -- inflate_state mode
    refine ⟨mode', hmode_rd, ?_⟩
    rcases hmode_val with rfl | rfl | rfl <;> omega
  · -- inflate_state last
    rw [hst_int "last" 12 (.int .i32)
      (hst_fl _ _ _ rfl) (Or.inr (Or.inl (by rw [ctx.htags, sizeofTy_int, IntKind.bytes]; decide)))
      (by rw [ctx.htags, sizeofTy_int, IntKind.bytes]; decide)]
    exact hlast0
  · -- inflate_state wrap
    rw [hst_int "wrap" 16 (.int .i32)
      (hst_fl _ _ _ rfl) (Or.inr (Or.inl (by rw [ctx.htags, sizeofTy_int, IntKind.bytes]; decide)))
      (by rw [ctx.htags, sizeofTy_int, IntKind.bytes]; decide)]
    exact hwrap0
  · -- inflate_state reqwrap
    rw [hst_int "reqwrap" 20 (.int .i32)
      (hst_fl _ _ _ rfl) (Or.inr (Or.inl (by rw [ctx.htags, sizeofTy_int, IntKind.bytes]; decide)))
      (by rw [ctx.htags, sizeofTy_int, IntKind.bytes]; decide)]
    exact hreqw0
  · -- inflate_state havedict
    rw [hst_int "havedict" 24 (.int .i32)
      (hst_fl _ _ _ rfl) (Or.inr (Or.inl (by rw [ctx.htags, sizeofTy_int, IntKind.bytes]; decide)))
      (by rw [ctx.htags, sizeofTy_int, IntKind.bytes]; decide)]
    exact hhdict0
  · -- inflate_state flags
    rw [hst_int "flags" 28 (.int .i32)
      (hst_fl _ _ _ rfl) (Or.inr (Or.inl (by rw [ctx.htags, sizeofTy_int, IntKind.bytes]; decide)))
      (by rw [ctx.htags, sizeofTy_int, IntKind.bytes]; decide)]
    exact hflags0
  · -- inflate_state dmax
    rw [hst_nat "dmax" 32 (.int .u32)
      (hst_fl _ _ _ rfl) (Or.inr (Or.inl (by rw [ctx.htags, sizeofTy_int, IntKind.bytes]; decide)))
      (by rw [ctx.htags, sizeofTy_int, IntKind.bytes]; decide)]
    exact hdmax0
  · -- inflate_state check
    rw [hst_nat "check" 40 (.int .u64)
      (hst_fl _ _ _ rfl) (Or.inr (Or.inl (by rw [ctx.htags, sizeofTy_int, IntKind.bytes]; decide)))
      (by rw [ctx.htags, sizeofTy_int, IntKind.bytes]; decide)]
    exact hcheck0
  · -- inflate_state total
    rw [hst_nat "total" 48 (.int .u64)
      (hst_fl _ _ _ rfl) (Or.inr (Or.inl (by rw [ctx.htags, sizeofTy_int, IntKind.bytes]; decide)))
      (by rw [ctx.htags, sizeofTy_int, IntKind.bytes]; decide)]
    exact htotal0
  · -- inflate_state head
    rw [hst_rd "head" 56 (.typedef "gz_headerp" (.ptr (.typedef "gz_header" (.structTy "gz_header_s"))))
      (hst_fl _ _ _ rfl) (Or.inr (Or.inl (by rw [ctx.htags, sizeofTy_typedef, sizeofTy_ptr]; decide)))
      (by rw [ctx.htags, sizeofTy_typedef, sizeofTy_ptr]; decide)]
    exact hhead0
  · -- inflate_state window block
    rcases hwin0 with ⟨reqbits, wbits, wsize, whave, wnext, wrap, reqwrap, mode0,
      hr1, hr2, hr3, hr4, hr5, hr6, hr7, hr8, hb1, hb2, hb3, hb4, hb5, hmatch⟩
    refine ⟨reqbits, wbits, wsize, whave, wnext, wrap, reqwrap, mode',
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, hmode_rd, hb1, hb2, hb3, hb4, ?_, ?_⟩
    · rw [hst_nat "reqbits" 64 (.int .u32)
        (hst_fl _ _ _ rfl) (Or.inr (Or.inl (by rw [ctx.htags, sizeofTy_int, IntKind.bytes]; decide)))
        (by rw [ctx.htags, sizeofTy_int, IntKind.bytes]; decide)]; exact hr1
    · rw [hst_nat "wbits" 68 (.int .u32)
        (hst_fl _ _ _ rfl) (Or.inr (Or.inl (by rw [ctx.htags, sizeofTy_int, IntKind.bytes]; decide)))
        (by rw [ctx.htags, sizeofTy_int, IntKind.bytes]; decide)]; exact hr2
    · rw [hst_nat "wsize" 72 (.int .u32)
        (hst_fl _ _ _ rfl) (Or.inr (Or.inl (by rw [ctx.htags, sizeofTy_int, IntKind.bytes]; decide)))
        (by rw [ctx.htags, sizeofTy_int, IntKind.bytes]; decide)]; exact hr3
    · rw [hst_nat "whave" 76 (.int .u32)
        (hst_fl _ _ _ rfl) (Or.inr (Or.inl (by rw [ctx.htags, sizeofTy_int, IntKind.bytes]; decide)))
        (by rw [ctx.htags, sizeofTy_int, IntKind.bytes]; decide)]; exact hr4
    · rw [hst_nat "wnext" 80 (.int .u32)
        (hst_fl _ _ _ rfl) (Or.inr (Or.inl (by rw [ctx.htags, sizeofTy_int, IntKind.bytes]; decide)))
        (by rw [ctx.htags, sizeofTy_int, IntKind.bytes]; decide)]; exact hr5
    · rw [hst_int "wrap" 16 (.int .i32)
        (hst_fl _ _ _ rfl) (Or.inr (Or.inl (by rw [ctx.htags, sizeofTy_int, IntKind.bytes]; decide)))
        (by rw [ctx.htags, sizeofTy_int, IntKind.bytes]; decide)]; exact hr6
    · rw [hst_int "reqwrap" 20 (.int .i32)
        (hst_fl _ _ _ rfl) (Or.inr (Or.inl (by rw [ctx.htags, sizeofTy_int, IntKind.bytes]; decide)))
        (by rw [ctx.htags, sizeofTy_int, IntKind.bytes]; decide)]; exact hr7
    · intro hrange
      apply hb5
      have hm0 : mode0 = 16200 := by
        rw [ctx.hstate0_mode, Option.some.injEq] at hr8
        exact hr8.symm
      omega
    · cases hwo : iw_win with
      | none =>
        simp only [hwo] at hmatch
        rw [hst_rd "window" 88 (.ptr (.int .u8))
          (hst_fl _ _ _ rfl) (Or.inr (Or.inl (by rw [ctx.htags, sizeofTy_ptr]; decide)))
          (by rw [ctx.htags, sizeofTy_ptr]; decide)]
        exact hmatch
      | some wb =>
        simp only [hwo] at hmatch
        rcases hmatch with ⟨hwb1, hwb2, hwin_f, wblk, hwblk, hwk, hwp, hwsz, hwal, hwin_st⟩
        rw [hst_rd "window" 88 (.ptr (.int .u8))
          (hst_fl _ _ _ rfl) (Or.inr (Or.inl (by rw [ctx.htags, sizeofTy_ptr]; decide)))
          (by rw [ctx.htags, sizeofTy_ptr]; decide)]
        refine ⟨hwb1, hwb2, hwin_f, ?_⟩
        by_cases hwb_ob : wb = ctx.ob
        · subst wb
          have hbt : ctx.back = true := by
            by_cases hbf : ctx.back = false
            · exfalso
              have hdisj := (ctx.hiw_disj hbf ⟨ctx.stBid, iw_win⟩ hiw_orig).2.2
              apply hdisj
              simp [InflateWitness.ownedList, hwo]
            · cases hb_eq : ctx.back with
              | true => rfl
              | false => exact False.elim (hbf hb_eq)
          obtain ⟨hwin_eq, _, _, _, hwh_cases⟩ := ctx.hback_spec.2 hbt
          have hbeg0 : ctx.begPos = 0 := by
            rw [ctx.hstate0_window, Option.some.injEq] at hwin_f
            rw [hwin_eq] at hwin_f
            injection hwin_f with _ hoff_eq
            have hlt63 : (ctx.begPos : Int) < 2 ^ 63 := by
              obtain ⟨blk_o, hbo, hso⟩ := ctx.hob0_size
              have := blk_o.sizeLt; rw [ptrDiffLimit_val] at this
              have := ctx.houtOff0_eq; have := ctx.hout0_le; have := ctx.houtCap
              omega
            have h0_int : (0 : Int64).toInt = 0 := rfl
            have hb_int := congrArg Int64.toInt hoff_eq
            rw [int64_ofNat_toInt (by omega), h0_int] at hb_int
            omega
          have hwh_ctx : ctx.whave = whave := by
            rw [ctx.hstate0_whave, Option.some.injEq] at hr4; exact hr4
          obtain ⟨wblk', hwblk', hmeta, _⟩ := heff.2.2.2.1 ctx.ob wblk hwblk
            (Or.inl ctx.mutRanges_touches_ob) id
          refine ⟨wblk', hwblk', hmeta.2.2.2.1.trans hwk, hmeta.2.2.1.trans hwp,
            hmeta.1 ▸ hwsz, hmeta.2.1 ▸ hwal, ?_⟩
          rcases hwin_st with ⟨rfl, rfl, rfl⟩ | ⟨rfl, hwh_le, hwn_lt, hwn_eq, _⟩
          · exact Or.inl ⟨rfl, rfl, rfl⟩
          · right; refine ⟨rfl, hwh_le, hwn_lt, hwn_eq, fun j hj => ?_⟩
            rcases hwh_cases with hwh0 | ⟨hwh_eq, _⟩
            · rw [← hwh_ctx, hwh0] at hj; omega
            · obtain ⟨blk_ro, hbro, _, hsz_ro, hbytes_ro⟩ := hback_win hbt hwh_eq
              rw [hwblk', Option.some.injEq] at hbro; subst blk_ro
              exact hbytes_ro j (by omega) (by rw [← hwh_ctx] at hj; omega)
        · have hwb_sb : wb ≠ ctx.sb := by
            by_cases hbf : ctx.back = false
            · have hdisj := (ctx.hiw_disj hbf ⟨ctx.stBid, iw_win⟩ hiw_orig).2.1
              intro heq; subst heq; apply hdisj; simp [InflateWitness.ownedList, hwo]
            · have hbt : ctx.back = true := by
                cases hbc : ctx.back with
                | true => rfl
                | false => exact False.elim (hbf hbc)
              obtain ⟨hwin_eq, _⟩ := ctx.hback_spec.2 hbt
              rw [ctx.hstate0_window, Option.some.injEq] at hwin_f
              rw [hwin_eq] at hwin_f
              injection hwin_f with hwb_eq
              rw [← hwb_eq]; exact ctx.hob_sb
          have hm_eq := localEffect_inffast_blocks_eq_other heff (by simp [hwblk]) hwb_sb hwb_ob (hwb_ne wb hwo)
          exact ⟨wblk, hm_eq.trans hwblk, hwk, hwp, hwsz, hwal, hwin_st⟩
  · -- hold, bits, length, offset, extra, lenbits, distbits, ncode, nlen, ndist, have, sane, back, was
    rcases hmisc0 with ⟨hold0, bits0, length0, offset0, extra0, lenbits0, distbits0,
      ncode0, nlen0, ndist0, have0, sane0, back0, was0,
      _, _, _, hm1, hm2, hm3, hm4, hm5, hm6, hm7, hm8, hm9, hm10, hs1, hm12, hm13, hm14⟩
    obtain ⟨hold', hhold_rd'⟩ := hhold_rd
    refine ⟨hold', bits', length0, offset0, extra0, lenbits0, distbits0,
      ncode0, nlen0, ndist0, have0, sane0, back0, was0,
      hhold_rd', hbits_rd, by omega, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hs1, ?_, hm13, hm14.1, ?_⟩
    · rw [hst_nat "length" 108 (.int .u32) (hst_fl _ _ _ rfl)
        (Or.inr (Or.inr (by decide)))
        (by rw [ctx.htags, sizeofTy_int, IntKind.bytes]; decide)]; exact hm1
    · rw [hst_nat "offset" 112 (.int .u32) (hst_fl _ _ _ rfl)
        (Or.inr (Or.inr (by decide)))
        (by rw [ctx.htags, sizeofTy_int, IntKind.bytes]; decide)]; exact hm2
    · rw [hst_nat "extra" 116 (.int .u32) (hst_fl _ _ _ rfl)
        (Or.inr (Or.inr (by decide)))
        (by rw [ctx.htags, sizeofTy_int, IntKind.bytes]; decide)]; exact hm3
    · rw [hst_nat "lenbits" 136 (.int .u32) (hst_fl _ _ _ rfl)
        (Or.inr (Or.inr (by decide)))
        (by rw [ctx.htags, sizeofTy_int, IntKind.bytes]; decide)]; exact hm4
    · rw [hst_nat "distbits" 140 (.int .u32) (hst_fl _ _ _ rfl)
        (Or.inr (Or.inr (by decide)))
        (by rw [ctx.htags, sizeofTy_int, IntKind.bytes]; decide)]; exact hm5
    · rw [hst_nat "ncode" 144 (.int .u32) (hst_fl _ _ _ rfl)
        (Or.inr (Or.inr (by decide)))
        (by rw [ctx.htags, sizeofTy_int, IntKind.bytes]; decide)]; exact hm6
    · rw [hst_nat "nlen" 148 (.int .u32) (hst_fl _ _ _ rfl)
        (Or.inr (Or.inr (by decide)))
        (by rw [ctx.htags, sizeofTy_int, IntKind.bytes]; decide)]; exact hm7
    · rw [hst_nat "ndist" 152 (.int .u32) (hst_fl _ _ _ rfl)
        (Or.inr (Or.inr (by decide)))
        (by rw [ctx.htags, sizeofTy_int, IntKind.bytes]; decide)]; exact hm8
    · rw [hst_nat "have" 156 (.int .u32) (hst_fl _ _ _ rfl)
        (Or.inr (Or.inr (by decide)))
        (by rw [ctx.htags, sizeofTy_int, IntKind.bytes]; decide)]; exact hm9
    · unfold readIntField? at hm10 ⊢
      rw [hst_rd "sane" 8312 (.int .i32) (hst_fl _ _ _ rfl)
        (Or.inr (Or.inr (by decide)))
        (by rw [ctx.htags, sizeofTy_int, IntKind.bytes]; decide)]; exact hm10
    · unfold readIntField? at hm12 ⊢
      rw [hst_rd "back" 8316 (.int .i32) (hst_fl _ _ _ rfl)
        (Or.inr (Or.inr (by decide)))
        (by rw [ctx.htags, sizeofTy_int, IntKind.bytes]; decide)]; exact hm12
    · rw [hst_nat "was" 8320 (.int .u32) (hst_fl _ _ _ rfl)
        (Or.inr (Or.inr (by decide)))
        (by rw [ctx.htags, sizeofTy_int, IntKind.bytes]; decide)]; exact hm14.2
  · -- next
    rcases hnext0 with ⟨nextIdx, hni_le, hni_rd⟩
    refine ⟨nextIdx, hni_le, ?_⟩
    rw [hst_rd "next" 160 (.ptr codeCTy) (hst_fl _ _ _ rfl)
      (Or.inr (Or.inr (by decide)))
      (by rw [ctx.htags, sizeofTy_ptr]; decide)]
    exact hni_rd
  · -- lencode, distcode
    rcases hlcdc0 with ⟨lcode, dcode, hlc_rd, hdc_rd, hkind⟩
    refine ⟨lcode, dcode, ?_, ?_, ?_⟩
    · rw [hst_rd "lencode" 120 (.ptr codeConstTy) (hst_fl _ _ _ rfl)
        (Or.inr (Or.inr (by decide)))
        (by rw [ctx.htags, sizeofTy_ptr]; decide)]; exact hlc_rd
    · rw [hst_rd "distcode" 128 (.ptr codeConstTy) (hst_fl _ _ _ rfl)
        (Or.inr (Or.inr (by decide)))
        (by rw [ctx.htags, sizeofTy_ptr]; decide)]; exact hdc_rd
    · rcases hkind with hl | ⟨b_lf, blk_lf, b_df, blk_df, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩
      · exact Or.inl hl
      · right
        have hne_lf : b_lf ≠ ctx.sb ∧ b_lf ≠ ctx.ob ∧ b_lf ≠ ctx.stBid := by
          refine ⟨?_, ?_, ?_⟩
          · intro heq; subst b_lf
            rcases ctx.hstrm0_cell with ⟨_, _, blk_s, hpt, hbs, hpr, _⟩
            cases hpt; rw [h2] at hbs; cases hbs; rw [h4] at hpr; cases hpr
          · intro heq; subst b_lf
            obtain ⟨blk_o, hbo, hpr⟩ := ctx.hob0_rw
            rw [h2] at hbo; cases hbo; rw [h4] at hpr; cases hpr
          · intro heq; subst b_lf
            rw [hblk_st] at h2; cases h2
            rcases hheap with ⟨_, hb0, _, hpr, _⟩
            rw [hblk_st] at hb0; cases hb0; rw [h4] at hpr; cases hpr
        have hne_df : b_df ≠ ctx.sb ∧ b_df ≠ ctx.ob ∧ b_df ≠ ctx.stBid := by
          refine ⟨?_, ?_, ?_⟩
          · intro heq; subst b_df
            rcases ctx.hstrm0_cell with ⟨_, _, blk_s, hpt, hbs, hpr, _⟩
            cases hpt; rw [h7] at hbs; cases hbs; rw [h9] at hpr; cases hpr
          · intro heq; subst b_df
            obtain ⟨blk_o, hbo, hpr⟩ := ctx.hob0_rw
            rw [h7] at hbo; cases hbo; rw [h9] at hpr; cases hpr
          · intro heq; subst b_df
            rw [hblk_st] at h7; cases h7
            rcases hheap with ⟨_, hb0, _, hpr, _⟩
            rw [hblk_st] at hb0; cases hb0; rw [h9] at hpr; cases hpr
        refine ⟨b_lf, blk_lf, b_df, blk_df, h1, ?_, h3, h4, h5, h6, ?_, h8, h9, h10⟩
        · rw [localEffect_inffast_blocks_eq_other heff (by simp [h2]) hne_lf.1 hne_lf.2.1 hne_lf.2.2]; exact h2
        · rw [localEffect_inffast_blocks_eq_other heff (by simp [h7]) hne_df.1 hne_df.2.1 hne_df.2.2]; exact h7
  · -- mode cases
    intro m_cur hm_cur
    rw [hmode_rd, Option.some.injEq] at hm_cur; subst m_cur
    refine ⟨fun h => False.elim (by rcases hmode_val with rfl | rfl | rfl <;> omega),
      fun h => False.elim (by rcases hmode_val with rfl | rfl | rfl <;> omega),
      fun hrange => ?_⟩
    have hm_is : mode' = 16200 := by rcases hmode_val with rfl | rfl | rfl <;> omega
    subst hm_is
    obtain ⟨lcode, dcode, lenbits, distbits, length_, offset_, extra, was, back,
      hlc_r, hdc_r, hlb_r, hdb_r, hlen_r, hoff_r, hext_r, hwas_r, hback_r,
      hlb_le, hdb_le, ⟨lcnt, hlct, hlcnt_b⟩, ⟨dcnt, hdct, hdlay⟩, hc1, hc2, hc3, hc4⟩ :=
      (hmode_cases 16200 ctx.hstate0_mode).2.2 (by omega)
    rcases hlcdc0 with ⟨lcode0, dcode0, hlc0_r, hdc0_r, hkind0⟩
    rw [hlc0_r] at hlc_r; cases hlc_r
    rw [hdc0_r] at hdc_r; cases hdc_r
    refine ⟨lcode, dcode, lenbits, distbits, length_, offset_, extra, was, back,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hlb_le, hdb_le, ⟨lcnt, ?_, hlcnt_b⟩, ⟨dcnt, ?_, hdlay⟩, hc1, hc2, hc3, hc4⟩
    · rw [hst_rd "lencode" 120 (.ptr codeConstTy) (hst_fl _ _ _ rfl)
        (Or.inr (Or.inr (by decide)))
        (by rw [ctx.htags, sizeofTy_ptr]; decide)]; exact hlc0_r
    · rw [hst_rd "distcode" 128 (.ptr codeConstTy) (hst_fl _ _ _ rfl)
        (Or.inr (Or.inr (by decide)))
        (by rw [ctx.htags, sizeofTy_ptr]; decide)]; exact hdc0_r
    · rw [hst_nat "lenbits" 136 (.int .u32) (hst_fl _ _ _ rfl)
        (Or.inr (Or.inr (by decide)))
        (by rw [ctx.htags, sizeofTy_int, IntKind.bytes]; decide)]; exact hlb_r
    · rw [hst_nat "distbits" 140 (.int .u32) (hst_fl _ _ _ rfl)
        (Or.inr (Or.inr (by decide)))
        (by rw [ctx.htags, sizeofTy_int, IntKind.bytes]; decide)]; exact hdb_r
    · rw [hst_nat "length" 108 (.int .u32) (hst_fl _ _ _ rfl)
        (Or.inr (Or.inr (by decide)))
        (by rw [ctx.htags, sizeofTy_int, IntKind.bytes]; decide)]; exact hlen_r
    · rw [hst_nat "offset" 112 (.int .u32) (hst_fl _ _ _ rfl)
        (Or.inr (Or.inr (by decide)))
        (by rw [ctx.htags, sizeofTy_int, IntKind.bytes]; decide)]; exact hoff_r
    · rw [hst_nat "extra" 116 (.int .u32) (hst_fl _ _ _ rfl)
        (Or.inr (Or.inr (by decide)))
        (by rw [ctx.htags, sizeofTy_int, IntKind.bytes]; decide)]; exact hext_r
    · rw [hst_nat "was" 8320 (.int .u32) (hst_fl _ _ _ rfl)
        (Or.inr (Or.inr (by decide)))
        (by rw [ctx.htags, sizeofTy_int, IntKind.bytes]; decide)]; exact hwas_r
    · rw [hst_int "back" 8316 (.int .i32) (hst_fl _ _ _ rfl)
        (Or.inr (Or.inr (by decide)))
        (by rw [ctx.htags, sizeofTy_int, IntKind.bytes]; decide)]; exact hback_r
    · rcases hkind0 with ⟨rfl, _⟩ | ⟨b_lf, blk_lf, _, _, h1, h2, h3, h4, h5, _⟩
      · exact hst_codeTable _ _ _ _ (Or.inl rfl) hlct
      · exact hst_codeTable _ _ _ _ (Or.inr (Or.inr ⟨"lenfix", _, blk_lf, by rw [h5]; exact h1, by rw [h5]; exact h2, h4⟩)) hlct
    · rcases hkind0 with ⟨_, doff, rfl, hdoff⟩ | ⟨_, _, b_df, blk_df, _, _, _, _, _, h6, h7, h8, h9, h10⟩
      · exact hst_codeTable _ _ _ _ (Or.inr (Or.inl ⟨doff, rfl, hdoff⟩)) hdct
      · exact hst_codeTable _ _ _ _ (Or.inr (Or.inr ⟨"distfix", _, blk_df, by rw [h10]; exact h6, by rw [h10]; exact h7, h9⟩)) hdct

theorem InffastMut.preserve_inflateBackInv {ctx : InffastCtx} {m' : Mem}
    (heff : LocalEffect ctx.mInit m' ctx.osInit ctx.osInit
      (inffastMutRanges ctx.sb ctx.soff ctx.ob ctx.outOff0 ctx.outCap ctx.stBid)
      (fun _ => False) (fun _ => False) (fun _ => False))
    {ibw : InflateBackWitness}
    (hibw : InflateBackInv ctx.prog.tags ctx.mInit (.ptr ctx.sb ctx.soff) ibw) :
    InflateBackInv ctx.prog.tags m' (.ptr ctx.sb ctx.soff) ibw := by
  have hst_eq : ibw.stBid = ctx.stBid := by
    have h1 := hibw.2.2.2.2.2.2.1
    rw [ctx.hstrm0_state, Option.some.injEq] at h1
    exact (Val.ptr.inj h1).1.symm
  rcases hibw with ⟨hheap, hwin_sb, hwin_st, hwb1, hwb2, hwin_wr, hst_f, hza, hzf, hop,
    hwin_f, hwb_f, hws_f, hwn_f, hwh_f, hsane_f, hdmax_f⟩
  have hst_blk : ∃ blk, ctx.mInit.blocks ctx.stBid = some blk ∧ 8328 ≤ blk.size := by
    rcases hheap with ⟨blk, hb, _, _, hsz, _⟩; rw [hst_eq] at hb; exact ⟨blk, hb, hsz⟩
  rcases hst_blk with ⟨blk_st, hblk_st, hsz_st⟩
  have hsb_blk : ∃ blk, ctx.mInit.blocks ctx.sb = some blk ∧
      Mem.inBounds blk ctx.soff (sizeofTy ctx.prog.tags (.structTy "z_stream_s")) = true := by
    rcases ctx.hstrm0_cell with ⟨_, _, blk, hpt, hb, _, hin, _⟩; cases hpt; exact ⟨blk, hb, hin⟩
  rcases hsb_blk with ⟨blk_sb, hblk_sb, hin_sb⟩
  have hsb_rd : ∀ (fld : String) (foff : Nat) (fty : CTy),
      fieldLayout? ctx.prog.tags (.structTy "z_stream_s") fld = some (foff, fty) →
      56 ≤ foff → foff + sizeofTy ctx.prog.tags fty ≤ 112 →
      readField? ctx.prog.tags m' (.ptr ctx.sb ctx.soff) "z_stream_s" fld =
        readField? ctx.prog.tags ctx.mInit (.ptr ctx.sb ctx.soff) "z_stream_s" fld := by
    intro fld foff fty hfl h56 h112
    have hblk_in := inBounds_iff.mp hin_sb
    have hsz_z : sizeofTy ctx.prog.tags (.structTy "z_stream_s") = 112 := by
      rw [ctx.htags]; exact sizeofTy_z_stream_s
    have hlt63 : ctx.soff.toInt + (foff : Int) < 2 ^ 63 := by
      have := blk_sb.sizeLt; rw [ptrDiffLimit_val] at this; omega
    have hoff_eq : (Int64.ofInt (ctx.soff.toInt + foff)).toInt = ctx.soff.toInt + foff :=
      int64_ofInt_toInt (by omega) hlt63
    unfold readField?; simp only [hfl, bind, Option.bind]
    rw [hsz_z] at hblk_in
    exact localEffect_inffast_readVal_sb_outside heff ctx.hob_sb.symm ctx.hsb_st hblk_sb
      (by rw [hoff_eq]; omega) (by rw [hoff_eq]; omega) (Or.inr (Or.inr (by rw [hoff_eq]; omega)))
  have hst_rd : ∀ (fld : String) (foff : Nat) (fty : CTy),
      fieldLayout? ctx.prog.tags (.structTy "inflate_state") fld = some (foff, fty) →
      (foff + sizeofTy ctx.prog.tags fty ≤ 8 ∨
        (12 ≤ foff ∧ foff + sizeofTy ctx.prog.tags fty ≤ 96) ∨
        108 ≤ foff) →
      foff + sizeofTy ctx.prog.tags fty ≤ 8328 →
      readField? ctx.prog.tags m' (.ptr ibw.stBid 0) "inflate_state" fld =
        readField? ctx.prog.tags ctx.mInit (.ptr ibw.stBid 0) "inflate_state" fld := by
    intro fld foff fty hfl hdisj h8328
    have h0 : (0 : Int64).toInt = 0 := rfl
    have hlt63 : (0 : Int64).toInt + (foff : Int) < 2 ^ 63 := by
      have := blk_st.sizeLt; rw [ptrDiffLimit_val] at this; omega
    have hoff_eq : (Int64.ofInt ((0 : Int64).toInt + foff)).toInt = foff := by
      rw [int64_ofInt_toInt (by omega) hlt63, h0, Int.zero_add]
    unfold readField?; simp only [hfl, bind, Option.bind]; rw [hst_eq]
    exact localEffect_inffast_readVal_st_outside heff ctx.hsb_st.symm ctx.hob_st.symm hblk_st
      (by rw [hoff_eq]; omega) (by rw [hoff_eq]; omega) (by rw [hoff_eq]; exact hdisj)
  have hst_nat : ∀ (fld : String) (foff : Nat) (fty : CTy),
      fieldLayout? ctx.prog.tags (.structTy "inflate_state") fld = some (foff, fty) →
      (foff + sizeofTy ctx.prog.tags fty ≤ 8 ∨
        (12 ≤ foff ∧ foff + sizeofTy ctx.prog.tags fty ≤ 96) ∨
        108 ≤ foff) →
      foff + sizeofTy ctx.prog.tags fty ≤ 8328 →
      readNatField? ctx.prog.tags m' (.ptr ibw.stBid 0) "inflate_state" fld =
        readNatField? ctx.prog.tags ctx.mInit (.ptr ibw.stBid 0) "inflate_state" fld := by
    intro fld foff fty hfl hdisj h8328
    unfold readNatField?; rw [hst_rd fld foff fty hfl hdisj h8328]
  have hz_fl : ∀ fld foff fty,
      (zStreamSchema.field? fld).map (fun fd => (fd.off, fd.ty)) = some (foff, fty) →
      fieldLayout? ctx.prog.tags (.structTy "z_stream_s") fld = some (foff, fty) := by
    intro fld foff fty h
    cases hfd : zStreamSchema.field? fld with
    | none => simp [hfd] at h
    | some fd =>
      simp only [hfd, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      exact (ctx.htags ▸ zStreamLayoutOK).fieldLayout?_some rfl hfd
  have hst_fl : ∀ fld foff fty,
      (inflateStateSchema.field? fld).map (fun fd => (fd.off, fd.ty)) = some (foff, fty) →
      fieldLayout? ctx.prog.tags (.structTy "inflate_state") fld = some (foff, fty) := by
    intro fld foff fty h
    cases hfd : inflateStateSchema.field? fld with
    | none => simp [hfd] at h
    | some fd =>
      simp only [hfd, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      exact (ctx.htags ▸ inflateStateLayoutOK).fieldLayout?_some rfl hfd
  refine ⟨?_, hwin_sb, hwin_st, hwb1, hwb2, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · obtain ⟨blk', hb', hmeta, _⟩ := heff.2.2.2.1 ctx.stBid blk_st hblk_st
      (Or.inl ctx.mutRanges_touches_st) id
    rcases hheap with ⟨blk0, hb0, hk0, hp0, hsz0, hal0⟩
    rw [hst_eq, hblk_st, Option.some.injEq] at hb0; subst blk0
    exact ⟨blk', hst_eq ▸ hb', hmeta.2.2.2.1.trans hk0, hmeta.2.2.1.trans hp0, hmeta.1 ▸ hsz0, hmeta.2.1 ▸ hal0⟩
  · rcases hwin_wr with ⟨b_w, off_w, blk_w, hptr_w, hbw, hpw, hin_w⟩
    cases hptr_w
    by_cases hwo : ibw.winBid = ctx.ob
    · rw [hwo] at hbw ⊢
      obtain ⟨blk_w', hbw', hmeta, _⟩ := heff.2.2.2.1 ctx.ob blk_w hbw
        (Or.inl ctx.mutRanges_touches_ob) id
      exact ⟨ctx.ob, ibw.winOff, blk_w', rfl, hbw', hmeta.2.2.1.trans hpw, by simpa [Mem.inBounds, hmeta.1] using hin_w⟩
    · have hwsb : ibw.winBid ≠ ctx.sb := by intro heq; apply hwin_sb; simp [PtrBlock, heq]
      have hm_eq := localEffect_inffast_blocks_eq_other heff (by simp [hbw]) hwsb hwo (hst_eq ▸ hwin_st)
      exact ⟨ibw.winBid, ibw.winOff, blk_w, rfl, hm_eq.trans hbw, hpw, hin_w⟩
  · rw [hsb_rd "state" 56 (.ptr (.structTy "internal_state"))
      (hz_fl _ _ _ rfl) (by decide) (by rw [ctx.htags, sizeofTy_ptr]; decide)]; exact hst_f
  · rw [hsb_rd "zalloc" 64 (.typedef "alloc_func" (.fnPtr (.typedef "voidpf" (.ptr .void))
        [.typedef "voidpf" (.ptr .void), .typedef "uInt" (.int .u32), .typedef "uInt" (.int .u32)] false))
      (hz_fl _ _ _ rfl) (by decide) (by rw [ctx.htags, sizeofTy_typedef]; unfold sizeofTy sizeofAux; decide)]; exact hza
  · rw [hsb_rd "zfree" 72 (.typedef "free_func" (.fnPtr .void
        [.typedef "voidpf" (.ptr .void), .typedef "voidpf" (.ptr .void)] false))
      (hz_fl _ _ _ rfl) (by decide) (by rw [ctx.htags, sizeofTy_typedef]; unfold sizeofTy sizeofAux; decide)]; exact hzf
  · rw [hsb_rd "opaque" 80 (.typedef "voidpf" (.ptr .void))
      (hz_fl _ _ _ rfl) (by decide) (by rw [ctx.htags, sizeofTy_typedef, sizeofTy_ptr]; decide)]; exact hop
  · rw [hst_rd "window" 88 (.ptr (.int .u8)) (hst_fl _ _ _ rfl)
      (Or.inr (Or.inl (by rw [ctx.htags, sizeofTy_ptr]; decide)))
      (by rw [ctx.htags, sizeofTy_ptr]; decide)]; exact hwin_f
  · rw [hst_nat "wbits" 68 (.int .u32) (hst_fl _ _ _ rfl)
      (Or.inr (Or.inl (by rw [ctx.htags, sizeofTy_int, IntKind.bytes]; decide)))
      (by rw [ctx.htags, sizeofTy_int, IntKind.bytes]; decide)]; exact hwb_f
  · rw [hst_nat "wsize" 72 (.int .u32) (hst_fl _ _ _ rfl)
      (Or.inr (Or.inl (by rw [ctx.htags, sizeofTy_int, IntKind.bytes]; decide)))
      (by rw [ctx.htags, sizeofTy_int, IntKind.bytes]; decide)]; exact hws_f
  · rw [hst_nat "wnext" 80 (.int .u32) (hst_fl _ _ _ rfl)
      (Or.inr (Or.inl (by rw [ctx.htags, sizeofTy_int, IntKind.bytes]; decide)))
      (by rw [ctx.htags, sizeofTy_int, IntKind.bytes]; decide)]; exact hwn_f
  · rw [hst_nat "whave" 76 (.int .u32) (hst_fl _ _ _ rfl)
      (Or.inr (Or.inl (by rw [ctx.htags, sizeofTy_int, IntKind.bytes]; decide)))
      (by rw [ctx.htags, sizeofTy_int, IntKind.bytes]; decide)]; exact hwh_f
  · unfold readNatField? at hsane_f ⊢
    rw [hst_rd "sane" 8312 (.int .i32) (hst_fl _ _ _ rfl)
      (Or.inr (Or.inr (by decide)))
      (by rw [ctx.htags, sizeofTy_int, IntKind.bytes]; decide)]; exact hsane_f
  · rw [hst_nat "dmax" 32 (.int .u32) (hst_fl _ _ _ rfl)
      (Or.inr (Or.inl (by rw [ctx.htags, sizeofTy_int, IntKind.bytes]; decide)))
      (by rw [ctx.htags, sizeofTy_int, IntKind.bytes]; decide)]; exact hdmax_f

theorem roByteBuf_readable_suffix {m : Mem} {b : BlockId} {lo hi pos : Nat}
    (h : ROByteBuf m b lo hi) (hlo : lo ≤ pos) (hhi : pos ≤ hi) :
    Readable m (.ptr b (Int64.ofNat pos)) (hi - pos) := by
  rcases h with ⟨blk, hb, h1, h2, hbytes⟩
  have hlt63 : (pos : Int) < 2 ^ 63 := by
    have := blk.sizeLt; rw [ptrDiffLimit_val] at this; omega
  have hp_int : (Int64.ofNat pos).toInt = pos := int64_ofNat_toInt (by omega)
  refine ⟨b, Int64.ofNat pos, blk, rfl, hb, ?_, fun j hj => ?_⟩
  · rw [inBounds_iff, hp_int]; omega
  · rw [hp_int]; exact hbytes (pos + j) (by omega) (by omega)

theorem cursorBuf_writable_suffix {m : Mem} {b : BlockId} {beg cur cap : Nat}
    (h : CursorBuf m b beg cur cap) :
    Writable m (.ptr b (Int64.ofNat cur)) (cap - cur) := by
  rcases h with ⟨blk, hb, hperm, h1, h2, h3, _⟩
  have hlt63 : (cur : Int) < 2 ^ 63 := by
    have := blk.sizeLt; rw [ptrDiffLimit_val] at this; omega
  have hc_int : (Int64.ofNat cur).toInt = cur := int64_ofNat_toInt (by omega)
  refine ⟨b, Int64.ofNat cur, blk, rfl, hb, hperm, ?_⟩
  rw [inBounds_iff, hc_int]; omega

theorem cursorBuf_readable_prefix {m : Mem} {b : BlockId} {beg cur cap : Nat}
    (h : CursorBuf m b beg cur cap) :
    Readable m (.ptr b (Int64.ofNat beg)) (cur - beg) := by
  rcases h with ⟨blk, hb, _, h1, h2, h3, hbytes⟩
  have hlt63 : (beg : Int) < 2 ^ 63 := by
    have := blk.sizeLt; rw [ptrDiffLimit_val] at this; omega
  have hbeg_int : (Int64.ofNat beg).toInt = beg := int64_ofNat_toInt (by omega)
  refine ⟨b, Int64.ofNat beg, blk, rfl, hb, ?_, fun j hj => ?_⟩
  · rw [inBounds_iff, hbeg_int]; omega
  · rw [hbeg_int]; exact hbytes (beg + j) (by omega) (by omega)

theorem structAt_readField?_eq {tags : TypeEnv} {m : Mem} {b : BlockId} {off : Int64}
    {schema : StructSchema} {reqRW : Bool} {vals : FieldVals}
    {st fld : String} {fd : FieldDesc} {v : Val}
    (hs : StructAt tags m b off schema reqRW vals)
    (hty : schema.ty = .structTy st)
    (hf : schema.field? fld = some fd) (hv : vals fld = some v) :
    readField? tags m (.ptr b off) st fld = some v := by
  unfold readField?
  rw [hs.layoutOK.fieldLayout?_some (by rw [hty]) hf]
  exact hs.readField hf hv

theorem structAt_readNatField?_eq_u32 {tags : TypeEnv} {m : Mem} {b : BlockId} {off : Int64}
    {schema : StructSchema} {reqRW : Bool} {vals : FieldVals}
    {st fld : String} {fd : FieldDesc} {bv : BitVec 32}
    (hs : StructAt tags m b off schema reqRW vals)
    (hty : schema.ty = .structTy st)
    (hf : schema.field? fld = some fd) (hv : vals fld = some (.int .u32 bv)) :
    readNatField? tags m (.ptr b off) st fld = some bv.toNat := by
  unfold readNatField?
  rw [structAt_readField?_eq hs hty hf hv]
  rfl

theorem structAt_readNatField?_eq_u64 {tags : TypeEnv} {m : Mem} {b : BlockId} {off : Int64}
    {schema : StructSchema} {reqRW : Bool} {vals : FieldVals}
    {st fld : String} {fd : FieldDesc} {bv : BitVec 64}
    (hs : StructAt tags m b off schema reqRW vals)
    (hty : schema.ty = .structTy st)
    (hf : schema.field? fld = some fd) (hv : vals fld = some (.int .u64 bv)) :
    readNatField? tags m (.ptr b off) st fld = some bv.toNat := by
  unfold readNatField?
  rw [structAt_readField?_eq hs hty hf hv]
  rfl

theorem InffastCtx.libGlobalsOk_of_eff (ctx : InffastCtx) {m' : Mem} {os' : OSState}
    (heff : LocalEffect ctx.mInit m' ctx.osInit os'
      (inffastMutRanges ctx.sb ctx.soff ctx.ob ctx.outOff0 ctx.outCap ctx.stBid)
      (fun _ => False) (fun _ => False) (fun _ => False)) :
    LibGlobalsOk ctx.prog ctx.gEnv ctx.m0 ctx.os0 m' os' := by
  refine LocalEffect.to_libGlobalsOk ctx.hlib heff fun b hb_some hne => ?_
  refine ⟨fun ht => ?_, id, id⟩
  rcases Option.isSome_iff_exists.mp hb_some with ⟨blk0, hb0⟩
  have ⟨hperm, _⟩ := ctx.hlib.2.1.1 b blk0 hb0 hne
  have hm_eq := ctx.hlib.2.2.roGlobals b hb_some hne
  rw [hb0] at hm_eq
  rcases inffast_touchesBlock_inv ht with rfl | rfl | rfl
  · rcases ctx.hstrm0_cell with ⟨_, _, blk_s, hpt, hbs, hrw, _⟩
    cases hpt; rw [hm_eq] at hbs; cases hbs; rw [hperm] at hrw; cases hrw
  · obtain ⟨blk_o, hbo, hrw⟩ := ctx.hob0_rw
    rw [hm_eq] at hbo; cases hbo; rw [hperm] at hrw; cases hrw
  · rcases ctx.hstate0_cell with ⟨blk_st, hbst, _, hrw, _⟩
    rw [hm_eq] at hbst; cases hbst; rw [hperm] at hrw; cases hrw

theorem int64_eq_of_toInt_eq {a b : Int64} (h : a.toInt = b.toInt) : a = b := by
  rcases a with ⟨⟨a⟩⟩; rcases b with ⟨⟨b⟩⟩; congr 1; congr 1; exact BitVec.eq_of_toInt_eq h

theorem InffastMut.to_post {ctx : InffastCtx} {rv : InffastRegs} {m : Mem} {os : OSState}
    {inPos outPos bits hold mode : Nat} {strmVals stateVals : FieldVals}
    (hm : InffastMut ctx rv m os inPos outPos bits hold mode strmVals stateVals true false)
    (hbits_lt8 : bits < 8)
    (hni_f : strmVals "next_in" = some (.ptr ctx.ib (Int64.ofNat inPos)))
    (hai_f : strmVals "avail_in" = some (.int .u32 (BitVec.ofNat 32 (ctx.inCap - inPos))))
    (hno_f : strmVals "next_out" = some (.ptr ctx.ob (Int64.ofNat outPos)))
    (hao_f : strmVals "avail_out" = some (.int .u32 (BitVec.ofNat 32 (ctx.outCap - outPos))))
    (hhold_f : stateVals "hold" = some (.int .u64 (BitVec.ofNat 64 hold)))
    (hbits_f : stateVals "bits" = some (.int .u32 (BitVec.ofNat 32 bits))) :
    InflateFastLocalPost ctx.prog ctx.gEnv ctx.m0 ctx.os0
      ctx.mInit ctx.osInit [.ptr ctx.sb ctx.soff, .int .u32 ctx.start] .void m os := by
  have houtCap_eq := ctx.outCap_eq
  have hbeg_le := ctx.begPos_le_outOff0
  have hin0_nonneg := ctx.hinOff0_nonneg
  have hinCap_eq := ctx.hinCap
  have hout0_nonneg := ctx.houtOff0_nonneg
  have hout0_eq := ctx.houtOff0_eq
  have hout0_le := ctx.hout0_le
  have houtCap' := ctx.houtCap
  have hin_b := hm.hin_bounds
  have hout_b := hm.hout_bounds
  have hlt63_in : (ctx.inCap : Int) < 2 ^ 63 := by
    rcases hm.hin_buf with ⟨blk_i, _, _, _, _⟩
    have := blk_i.sizeLt; rw [ptrDiffLimit_val] at this; omega
  have hlt63_out : (ctx.outCap : Int) < 2 ^ 63 := by
    obtain ⟨blk_o, _, hsz_o⟩ := ctx.hob0_size
    have := blk_o.sizeLt; rw [ptrDiffLimit_val] at this; omega
  have hin0_val : Val.ptr ctx.ib ctx.inOff0 = .ptr ctx.ib (Int64.ofNat ctx.inOff0.toInt.toNat) := by
    congr 1; apply int64_eq_of_toInt_eq
    rw [int64_ofNat_toInt (by omega), Int.toNat_of_nonneg ctx.hinOff0_nonneg]
  have hout0_val : Val.ptr ctx.ob ctx.outOff0 = .ptr ctx.ob (Int64.ofNat ctx.outOff0.toInt.toNat) := by
    congr 1; apply int64_eq_of_toInt_eq
    rw [int64_ofNat_toInt (by omega), Int.toNat_of_nonneg ctx.houtOff0_nonneg]
  have hni_rd := structAt_readField?_eq hm.hstrm rfl (by rfl) hni_f
  have hai_rd := structAt_readNatField?_eq_u32 hm.hstrm rfl (by rfl) hai_f
  have hno_rd := structAt_readField?_eq hm.hstrm rfl (by rfl) hno_f
  have hao_rd := structAt_readNatField?_eq_u32 hm.hstrm rfl (by rfl) hao_f
  have hmode_rd := structAt_readNatField?_eq_u32 hm.hstate rfl (by rfl) hm.hstate_mode
  have hbits_rd := structAt_readNatField?_eq_u32 hm.hstate rfl (by rfl) hbits_f
  have hhold_rd := structAt_readNatField?_eq_u64 hm.hstate rfl (by rfl) hhold_f
  have hai_lt32 : ctx.inCap - inPos < 2 ^ 32 := by
    have := hm.hin_bounds; have := ctx.hinCap; have := ctx.hin0_u32; omega
  have hao_lt32 : ctx.outCap - outPos < 2 ^ 32 := by
    have := hm.hout_bounds; have := ctx.hout0_le; have := ctx.hstart_u32; omega
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hai_lt32] at hai_rd
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hao_lt32] at hao_rd
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : bits < 2 ^ 32)] at hbits_rd
  have hmode_lt32 : mode < 2 ^ 32 := by rcases hm.hmode with rfl | rfl | rfl <;> decide
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hmode_lt32] at hmode_rd
  have hst_blk : ∃ blk_st, ctx.mInit.blocks ctx.stBid = some blk_st ∧ 8328 ≤ blk_st.size := by
    rcases ctx.hstate0_cell with ⟨blk, hb, _, _, hsz, _⟩; exact ⟨blk, hb, hsz⟩
  rcases hst_blk with ⟨blk_st, hblk_st, hsz_st⟩
  have hfl_eq : ∀ fld foff fty,
      (inflateStateSchema.field? fld).map (fun fd => (fd.off, fd.ty)) = some (foff, fty) →
      fieldLayout? ctx.prog.tags (.structTy "inflate_state") fld = some (foff, fty) := by
    intro fld foff fty h
    cases hfd : inflateStateSchema.field? fld with
    | none => simp [hfd] at h
    | some fd =>
      simp only [hfd, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      exact (ctx.htags ▸ inflateStateLayoutOK).fieldLayout?_some rfl hfd
  have hst_rd : ∀ fld foff fty,
      fieldLayout? ctx.prog.tags (.structTy "inflate_state") fld = some (foff, fty) →
      ((12 ≤ foff ∧ foff + sizeofTy ctx.prog.tags fty ≤ 96) ∨ 108 ≤ foff) →
      foff + sizeofTy ctx.prog.tags fty ≤ 8328 →
      readField? ctx.prog.tags m (.ptr ctx.stBid 0) "inflate_state" fld =
        readField? ctx.prog.tags ctx.mInit (.ptr ctx.stBid 0) "inflate_state" fld := by
    intro fld foff fty hfl hdisj h8328
    have h0 : (0 : Int64).toInt = 0 := rfl
    have hlt63 : (0 : Int64).toInt + (foff : Int) < 2 ^ 63 := by
      have := blk_st.sizeLt; rw [ptrDiffLimit_val] at this; omega
    have hoff_eq : (Int64.ofInt ((0 : Int64).toInt + foff)).toInt = foff := by
      rw [int64_ofInt_toInt (by omega) hlt63, h0, Int.zero_add]
    unfold readField?; simp only [hfl, bind, Option.bind]
    exact localEffect_inffast_readVal_st_outside hm.heff ctx.hsb_st.symm ctx.hob_st.symm hblk_st
      (by rw [hoff_eq]; omega) (by rw [hoff_eq]; omega)
      (by rw [hoff_eq]; rcases hdisj with h | h; exact Or.inr (Or.inl h); exact Or.inr (Or.inr h))
  have hsz1 : sizeofTy ctx.prog.tags (.int .u8) = 1 := by rw [sizeofTy_int]; rfl
  have hsz2 : sizeofTy ctx.prog.tags (.int .u16) = 2 := by rw [sizeofTy_int]; rfl
  have hsb0_blk : ∃ blk_sb, ctx.mInit.blocks ctx.sb = some blk_sb ∧
      0 ≤ ctx.soff.toInt ∧ ctx.soff.toInt.toNat + 112 ≤ blk_sb.size := by
    rcases ctx.hstrm0_cell with ⟨_, _, blk_s, hpt, hbs, _, hin_s, _⟩
    cases hpt
    have hin' := inBounds_iff.mp hin_s
    have hsz_z : sizeofTy ctx.prog.tags (.structTy "z_stream_s") = 112 := by
      rw [ctx.htags]; exact sizeofTy_z_stream_s
    rw [hsz_z] at hin'
    exact ⟨blk_s, hbs, hin'.1, by omega⟩
  rcases hsb0_blk with ⟨blk_sb, hblk_sb, hsoff0, hsz_sb⟩
  have hsb_gap_rd : ∀ fld foff fty,
      (zStreamSchema.field? fld).map (fun fd => (fd.off, fd.ty)) = some (foff, fty) →
      ((12 ≤ foff ∧ foff + sizeofTy ctx.prog.tags fty ≤ 24) ∨
        (36 ≤ foff ∧ foff + sizeofTy ctx.prog.tags fty ≤ 48)) →
      readField? ctx.prog.tags m (.ptr ctx.sb ctx.soff) "z_stream_s" fld =
        readField? ctx.prog.tags ctx.mInit (.ptr ctx.sb ctx.soff) "z_stream_s" fld := by
    intro fld foff fty h hdisj
    have hfl : fieldLayout? ctx.prog.tags (.structTy "z_stream_s") fld = some (foff, fty) := by
      cases hfd : zStreamSchema.field? fld with
      | none => simp [hfd] at h
      | some fd =>
        simp only [hfd, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl⟩
        exact (ctx.htags ▸ zStreamLayoutOK).fieldLayout?_some rfl hfd
    have hlt63 : ctx.soff.toInt + (foff : Int) < 2 ^ 63 := by
      have := blk_sb.sizeLt; rw [ptrDiffLimit_val] at this; omega
    have hoff_eq : (Int64.ofInt (ctx.soff.toInt + foff)).toInt = ctx.soff.toInt + foff :=
      int64_ofInt_toInt (by omega) hlt63
    unfold readField?; simp only [hfl, bind, Option.bind]
    exact localEffect_inffast_readVal_sb_outside hm.heff ctx.hob_sb.symm ctx.hsb_st hblk_sb
      (by rw [hoff_eq]; omega) (by rw [hoff_eq]; omega)
      (by rw [hoff_eq]; rcases hdisj with h1 | h1; exact Or.inl (by omega); exact Or.inr (Or.inl (by omega)))
  have hhold_rd' : readNatField? ctx.prog.tags m (.ptr ctx.stBid 0) "inflate_state" "hold" = some hold := by
    simpa [Nat.mod_eq_of_lt hm.hhold_bound] using hhold_rd
  refine ⟨?_, ?_⟩
  · refine ⟨rfl, hm.hos, ctx.libGlobalsOk_of_eff hm.heff, ?_⟩
    refine ⟨.ptr ctx.sb ctx.soff, ctx.start,
      .ptr ctx.ib ctx.inOff0, .ptr ctx.ib (Int64.ofNat inPos),
      .ptr ctx.ob ctx.outOff0, .ptr ctx.ob (Int64.ofNat outPos),
      .ptr ctx.stBid 0, ctx.availIn0, ctx.inCap - inPos,
      ctx.availOut0, ctx.outCap - outPos,
      ctx.bits0, bits, mode, ctx.stBid, ctx.sb, ctx.ob, ctx.inOff0, ctx.outOff0, ctx.soff,
      rfl, rfl, ctx.hstrm0_state, rfl, ctx.hstrm0_next_in, ctx.hstrm0_avail_in,
      ctx.hstrm0_next_out, ctx.hstrm0_avail_out, ctx.hstate0_bits,
      rfl, ⟨ctx.ib, rfl, ?_⟩, hni_rd, hai_rd, ?_, ?_,
      rfl, ?_, hno_rd, hao_rd, ?_, ?_, ?_, ?_,
      hbits_rd, hbits_lt8, hmode_rd, hm.hmode, ?_, ?_,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · congr 1; apply int64_eq_of_toInt_eq
      rw [int64_ofNat_toInt (by omega),
          int64_ofInt_toInt (by omega) (by omega)]
      have := hm.hin_bounds; have := ctx.hinCap; omega
    · have := hm.hin_bounds; have := ctx.hinCap; omega
    · right
      exact roByteBuf_readable_suffix hm.hin_buf hm.hin_bounds.1 hm.hin_bounds.2
    · congr 1; apply int64_eq_of_toInt_eq
      rw [int64_ofNat_toInt (by omega),
          int64_ofInt_toInt (by omega) (by omega)]
      have := hm.hout_bounds; omega
    · have := hm.hout_bounds; omega
    · exact cursorBuf_writable_suffix hm.hout_buf
    · have hbeg_ptr : (Int64.ofInt (ctx.outOff0.toInt - ((ctx.start.toNat : Int) - (ctx.availOut0 : Int)))) =
          Int64.ofNat ctx.begPos := by
        apply int64_eq_of_toInt_eq
        rw [int64_ofNat_toInt (by omega),
            int64_ofInt_toInt (by omega) (by omega), ctx.houtOff0_eq]
        omega
      rw [hbeg_ptr]
      have hwr_beg : Writable m (.ptr ctx.ob (Int64.ofNat ctx.begPos)) (ctx.outCap - ctx.begPos) := by
        rcases hm.hout_buf with ⟨blk_o, hbo, hpo, _, _, h3, _⟩
        have hlt : (ctx.begPos : Int) < 2 ^ 63 := by
          have := blk_o.sizeLt; rw [ptrDiffLimit_val] at this; omega
        refine ⟨ctx.ob, Int64.ofNat ctx.begPos, blk_o, rfl, hbo, hpo, ?_⟩
        rw [inBounds_iff, int64_ofNat_toInt hlt]; omega
      simpa [ctx.houtCap] using hwr_beg
    · have hbeg_ptr : (Int64.ofInt (ctx.outOff0.toInt - ((ctx.start.toNat : Int) - (ctx.availOut0 : Int)))) =
          Int64.ofNat ctx.begPos := by
        apply int64_eq_of_toInt_eq
        rw [int64_ofNat_toInt (by omega),
            int64_ofInt_toInt (by omega) (by omega), ctx.houtOff0_eq]
        omega
      rw [hbeg_ptr]
      have hlen_eq : ctx.start.toNat - (ctx.outCap - outPos) = outPos - ctx.begPos := by
        have := ctx.houtCap; have := hm.hout_bounds; omega
      rw [hlen_eq]
      exact cursorBuf_readable_prefix hm.hout_buf
    · intro _
      have hcon := hm.hconserve; simp only [↓reduceIte] at hcon
      have hio : ((ctx.inOff0.toInt.toNat : Nat) : Int) = ctx.inOff0.toInt :=
        Int.toNat_of_nonneg ctx.hinOff0_nonneg
      omega
    · intro hm_bad
      obtain ⟨msg, bmsg, hmsg_f, hmsg_ptr, hb1, hb2, hb3, hcs, _⟩ := hm.hmsg_ok.1 hm_bad
      exact ⟨msg, structAt_readField?_eq hm.hstrm rfl (by rfl) hmsg_f, Or.inr hcs⟩
    · exact hm.hmsg_ok.2
    · exact hsb_gap_rd "total_in" 16 (.typedef "uLong" (.int .u64)) rfl
        (Or.inl (by rw [ctx.htags, sizeofTy_typedef, sizeofTy_int]; decide))
    · exact hsb_gap_rd "total_out" 40 (.typedef "uLong" (.int .u64)) rfl
        (Or.inr (by rw [ctx.htags, sizeofTy_typedef, sizeofTy_int]; decide))
    · -- lencode, distcode, lenbits, distbits, last preserved
      exact hst_rd "lencode" 120 (.ptr codeConstTy) (hfl_eq _ _ _ rfl) (Or.inr (by decide))
        (by rw [ctx.htags, sizeofTy_ptr]; decide)
    · -- distcode
      exact hst_rd "distcode" 128 (.ptr codeConstTy) (hfl_eq _ _ _ rfl) (Or.inr (by decide))
        (by rw [ctx.htags, sizeofTy_ptr]; decide)
    · -- lenbits
      exact hst_rd "lenbits" 136 (.int .u32) (hfl_eq _ _ _ rfl) (Or.inr (by decide))
        (by rw [ctx.htags, sizeofTy_int, IntKind.bytes]; decide)
    · -- distbits
      exact hst_rd "distbits" 140 (.int .u32) (hfl_eq _ _ _ rfl) (Or.inr (by decide))
        (by rw [ctx.htags, sizeofTy_int, IntKind.bytes]; decide)
    · -- last
      exact hst_rd "last" 12 (.int .i32) (hfl_eq _ _ _ rfl)
        (Or.inl (by rw [ctx.htags, sizeofTy_int, IntKind.bytes]; decide))
        (by rw [ctx.htags, sizeofTy_int, IntKind.bytes]; decide)
    · -- whave
      exact hst_rd "whave" 76 (.int .u32) (hfl_eq _ _ _ rfl)
        (Or.inl (by rw [ctx.htags, sizeofTy_int, IntKind.bytes]; decide))
        (by rw [ctx.htags, sizeofTy_int, IntKind.bytes]; decide)
    · -- hold
      exact ⟨hold, hhold_rd'⟩
    · -- codes[0..1732) preserved
      intro j hj
      have hlt63 : (1384 + 4 * j + 2 : Int) < 2 ^ 63 := by
        have := blk_st.sizeLt; rw [ptrDiffLimit_val] at this; omega
      have h0 : (Int64.ofNat (1384 + 4 * j)).toInt = 1384 + 4 * j := int64_ofNat_toInt (by omega)
      have h1 : (Int64.ofNat (1384 + 4 * j + 1)).toInt = 1384 + 4 * j + 1 := int64_ofNat_toInt (by omega)
      have h2 : (Int64.ofNat (1384 + 4 * j + 2)).toInt = 1384 + 4 * j + 2 := int64_ofNat_toInt (by omega)
      refine ⟨?_, ?_, ?_⟩
      · exact localEffect_inffast_readVal_st_outside hm.heff ctx.hsb_st.symm ctx.hob_st.symm hblk_st
          (by rw [h0]; omega) (by rw [h0, hsz1]; omega) (Or.inr (Or.inr (by rw [h0]; omega)))
      · exact localEffect_inffast_readVal_st_outside hm.heff ctx.hsb_st.symm ctx.hob_st.symm hblk_st
          (by rw [h1]; omega) (by rw [h1, hsz1]; omega) (Or.inr (Or.inr (by rw [h1]; omega)))
      · exact localEffect_inffast_readVal_st_outside hm.heff ctx.hsb_st.symm ctx.hob_st.symm hblk_st
          (by rw [h2]; omega) (by rw [h2, hsz2]; omega) (Or.inr (Or.inr (by rw [h2]; omega)))
    · -- PreservesOutsideRange mInit m sb soff 112
      refine ⟨fun blk hb => ?_, fun blk hb => ?_⟩
      · obtain ⟨blk', hb', hmeta, _⟩ := hm.heff.2.2.2.1 ctx.sb blk hb (Or.inl ctx.mutRanges_touches_sb) id
        exact ⟨blk', hb', hmeta.1, hmeta.2.1, hmeta.2.2.1, hmeta.2.2.2.1, hmeta.2.2.2.2⟩
      · obtain ⟨blk', hb', _, hbytes⟩ := hm.heff.2.2.2.1 ctx.sb blk hb (Or.inl ctx.mutRanges_touches_sb) id
        refine ⟨blk', hb', fun i hi => hbytes id i (fun hin => ?_)⟩
        rcases inffast_inMutRanges_inv hin with ⟨_, hi_sb⟩ | ⟨heq, _⟩ | ⟨heq, _⟩
        · omega
        · exact ctx.hob_sb heq.symm
        · exact ctx.hsb_st heq
    · -- PreservesOutsideRange mInit m ob outOff0 availOut0
      refine ⟨fun blk hb => ?_, fun blk hb => ?_⟩
      · obtain ⟨blk', hb', hmeta, _⟩ := hm.heff.2.2.2.1 ctx.ob blk hb (Or.inl ctx.mutRanges_touches_ob) id
        exact ⟨blk', hb', hmeta.1, hmeta.2.1, hmeta.2.2.1, hmeta.2.2.2.1, hmeta.2.2.2.2⟩
      · obtain ⟨blk', hb', _, hbytes⟩ := hm.heff.2.2.2.1 ctx.ob blk hb (Or.inl ctx.mutRanges_touches_ob) id
        refine ⟨blk', hb', fun i hi => hbytes id i (fun hin => ?_)⟩
        rcases inffast_inMutRanges_inv hin with ⟨heq, _⟩ | ⟨_, hi1, hi2⟩ | ⟨heq, _⟩
        · exact ctx.hob_sb heq
        · omega
        · exact ctx.hob_st heq
    · -- FramePreserved
      refine LocalEffect.to_framePreserved hm.heff (fun b hs hna => ?_) (fun b hn hna => ?_)
      · refine ⟨fun ht => hna ?_, id, id⟩
        rcases inffast_touchesBlock_inv ht with rfl | rfl | rfl <;> simp
      · exact id
    · -- StackPostPreserved
      refine ⟨hm.heff.1, fun b blk hb hkind => ⟨fun hna => ?_, ?_⟩⟩
      · rw [hm.heff.2.2.1 b (by simp [hb]) (fun ht => hna ?_) id id]; exact hb
        rcases inffast_touchesBlock_inv ht with rfl | rfl | rfl <;> simp
      · by_cases ht : TouchesBlock (inffastMutRanges ctx.sb ctx.soff ctx.ob ctx.outOff0 ctx.outCap ctx.stBid) b
        · obtain ⟨blk', hb', hmeta, _⟩ := hm.heff.2.2.2.1 b blk hb (Or.inl ht) id
          exact ⟨blk', hb', hmeta.2.2.2.1.trans hkind⟩
        · have heq := hm.heff.2.2.1 b (by simp [hb]) ht id id
          exact ⟨blk, heq ▸ hb, hkind⟩
    · -- InflateStateInv preserved
      intro iw hiw
      exact InffastMut.preserve_inflateStateInv (hm.hos ▸ hm.heff) hmode_rd hm.hmode hbits_rd hbits_lt8 ⟨hold, hhold_rd'⟩
        (fun hbt hwh => hm.hback_win hbt hwh) hiw
    · -- InflateBackInv preserved
      intro ibw hibw
      exact InffastMut.preserve_inflateBackInv (hm.hos ▸ hm.heff) hibw
    · -- Infback window Readable preserved when whave = 2 ^ ibw.wbits
      intro ibw hibw hwh_eq hrd_init
      rcases hibw with ⟨_, _, _, _, _, _, hst_f, _, _, _, hwin_f, _, hws_f, _⟩
      have hst_ibw : ibw.stBid = ctx.stBid := by
        rw [ctx.hstrm0_state, Option.some.injEq] at hst_f
        exact (Val.ptr.inj hst_f).1.symm
      rw [hst_ibw] at hwin_f hws_f
      have hwin_eq : ctx.winVal = .ptr ibw.winBid ibw.winOff := by
        rw [ctx.hstate0_window, Option.some.injEq] at hwin_f
        exact hwin_f
      have hwsize_eq : ctx.wsize = 2 ^ ibw.wbits := by
        rw [ctx.hstate0_wsize, Option.some.injEq] at hws_f
        exact hws_f
      have hwhave_eq : ctx.whave = 2 ^ ibw.wbits := by
        rw [ctx.hstate0_whave, Option.some.injEq] at hwh_eq
        exact hwh_eq
      cases hback : ctx.back
      · obtain ⟨hwin_null, _, _, _⟩ | ⟨wb, _, hwin_wb, _, hwb_st, hwb_ob, _, hwb_sb, _⟩ :=
          ctx.hback_spec.1 hback
        · rw [hwin_null] at hwin_eq; cases hwin_eq
        · rw [hwin_wb, Val.ptr.injEq] at hwin_eq
          rcases hwin_eq with ⟨hwin_b, _⟩
          have hnt : ¬ TouchesBlock
              (inffastMutRanges ctx.sb ctx.soff ctx.ob ctx.outOff0 ctx.outCap ctx.stBid)
              ibw.winBid := by
            intro ht
            rcases inffast_touchesBlock_inv ht with heq | heq | heq
            · exact hwb_sb (hwin_b.trans heq)
            · exact hwb_ob (hwin_b.trans heq)
            · exact hwb_st (hwin_b.trans heq)
          rcases hrd_init with ⟨_, _, blk_w, hpw, hbw, hin_w, hcon_w⟩
          cases hpw
          have heq := hm.heff.2.2.1 ibw.winBid (by rw [hbw]; rfl) hnt id id
          exact ⟨_, _, blk_w, rfl, by rw [heq]; exact hbw, hin_w, hcon_w⟩
      · obtain ⟨hwin_ob, _, _, _, _⟩ := ctx.hback_spec.2 hback
        rw [hwin_ob, Val.ptr.injEq] at hwin_eq
        rcases hwin_eq with ⟨hwin_b, hwin_o⟩
        have hro := hm.hback_win hback (hwhave_eq.trans hwsize_eq.symm)
        have hrd := roByteBuf_readable_suffix hro (Nat.le_refl _) (Nat.le_add_right _ _)
        simpa [hwin_b, hwin_o, hwsize_eq] using hrd
  · -- LocalEffect footprint witness
    refine ⟨ctx.sb, ctx.ob, ctx.stBid, ctx.soff, ctx.outOff0, ctx.availOut0,
      rfl, ctx.hstrm0_state, ctx.hstrm0_next_out, ctx.hstrm0_avail_out, ?_, ?_, ?_⟩
    · simpa [ctx.outCap_eq] using hm.heff
    · intro hbad
      rw [hmode_rd] at hbad; cases hbad
      obtain ⟨msg, bmsg, hmsg_f, hmsg_ptr, _, _, _, _, blk, hblk, hglob, hro⟩ := hm.hmsg_ok.1 rfl
      subst hmsg_ptr
      exact ⟨bmsg, blk, structAt_readField?_eq hm.hstrm rfl (by rfl) hmsg_f, hblk, hglob, hro.1,
        by rw [ctx.mInit.fresh bmsg hro.2]; rfl⟩
    · intro hav
      rw [hao_rd] at hav
      injection hav with hav
      have hce := ctx.outCap_eq
      exact hm.hob_same (by have := hm.hout_bounds; omega)

end Zlib.Proof
