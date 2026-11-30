import Zlib.Proof.Deflate.Api.Set.Dict21

/-!
# `deflateSetDictionary`: the tail's post (`Zlib.Proof.DeflateApiSetDict22`)

The effect since entry (`sdEF`: the prefix `sdEF_m5`, the loop invariant from `m5` to the exit, the tail's four
writes) gives the `LocalEffect` of `SetDictMutPost` and the entry values of `sym_next` / `bi_valid` /
`last_flush` / `data_type` at the exit; with the tail's stores (`block_start = strstart`, `match_available = 0`,
`prev_length = 2`) and `sym_next = 0` at entry (`sd_entry_idle`), the eleven rest clauses follow.
The exit `DeflateStateInv` is the named obligation `SDTailInv`.
-/

namespace Zlib.Proof.DeflateApi

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Deflate Zlib.Proof

set_option maxRecDepth 200000
set_option maxHeartbeats 800000

theorem dapiT_leff_meta {m m' : Mem} {os os' : OSState} {mr : List (BlockId × Nat × Nat)} {mb a : BlockId → Prop}
    (h : LocalEffect m m' os os' mr mb a (fun _ => False)) {b : BlockId} {blk : Block} (hb : m.blocks b = some blk) :
    ∃ blk', m'.blocks b = some blk' ∧ BlockMetaEq blk blk' := by
  by_cases ht : TouchesBlock mr b ∨ mb b
  · obtain ⟨blk', h1, h2, _⟩ := h.2.2.2.1 b blk hb ht not_false
    exact ⟨blk', h1, h2⟩
  · have e := h.2.2.1 b (by rw [hb]; rfl) (fun h' => ht (Or.inl h')) (fun h' => ht (Or.inr h')) not_false
    exact ⟨blk, e.trans hb, BlockMetaEq.refl _⟩

theorem dapiT_clear_eff {tags : TypeEnv} {m2 m3 : Mem} {os : OSState} {dw : DeflateWitness} {hsize : Nat}
    (hc : SDClearPost tags m2 m3 dw hsize) :
    LocalEffect m2 m3 os os [] (fun b => b = dw.stBid ∨ b = dw.headBid) (fun _ => False) (fun _ => False) := by
  obtain ⟨c1, c2, c3, _, c5, _, _, _, _, c10⟩ := hc
  refine ⟨c1, rfl, fun b hs _ hnm _ => c2 b hs (fun e => hnm (Or.inl e)) (fun e => hnm (Or.inr e)), ?_,
    fun _ h => h.elim, fun b blk h0 h1 => ?_⟩
  · intro b blk hb hto _
    rcases hto with ⟨_, hr, _⟩ | hst | hhd
    · cases hr
    · subst hst
      obtain ⟨blk3, hb3, hme, _⟩ := c5 blk hb
      exact ⟨blk3, hb3, hme, fun hnm => absurd (Or.inl rfl) hnm⟩
    · subst hhd
      obtain ⟨blk3, hb3, hme⟩ := c3 blk hb
      exact ⟨blk3, hb3, hme, fun hnm => absurd (Or.inr rfl) hnm⟩
  · obtain ⟨a1, a2, a3, a4⟩ := c10 b blk h0 h1
    exact ⟨a1, a2, Or.inl ⟨a3, a4⟩⟩

/-- Ranges inside the stream cell. -/
theorem dapiT_in_cell {sb : BlockId} {soff : Int64} {lo n : Nat} (hlo : n + lo ≤ 112) :
    (∀ b i, InMutRanges [(sb, soff.toInt.toNat + lo, soff.toInt.toNat + lo + n)] b i →
      InMutRanges [(sb, soff.toInt.toNat, soff.toInt.toNat + 112)] b i) ∧
    (∀ b, TouchesBlock [(sb, soff.toInt.toNat + lo, soff.toInt.toNat + lo + n)] b →
      TouchesBlock [(sb, soff.toInt.toNat, soff.toInt.toNat + 112)] b) := by
  refine ⟨fun b i h => ?_, fun b h => ?_⟩
  · obtain ⟨r, hr, hrb, h1, h2⟩ := h
    simp only [List.mem_singleton] at hr; subst hr
    exact ⟨_, List.mem_singleton_self _, hrb, by simp only at h1 ⊢; omega, by simp only at h2 ⊢; omega⟩
  · obtain ⟨r, hr, hrb⟩ := h
    simp only [List.mem_singleton] at hr; subst hr
    exact ⟨_, List.mem_singleton_self _, hrb⟩

theorem dapiT_owned_range {sb : BlockId} {soff : Int64} {dw : DeflateWitness} {b0 : BlockId} {lo hi : Nat}
    (hown : b0 ∈ dw.ownedList) :
    (∀ b i, InMutRanges [(b0, lo, hi)] b i → b ∉ dw.ownedList →
      InMutRanges [(sb, soff.toInt.toNat, soff.toInt.toNat + 112)] b i) ∧
    (∀ b, TouchesBlock [(b0, lo, hi)] b → b ∉ dw.ownedList →
      TouchesBlock [(sb, soff.toInt.toNat, soff.toInt.toNat + 112)] b) := by
  refine ⟨fun b i h hno => absurd ?_ hno, fun b h hno => absurd ?_ hno⟩
  · obtain ⟨r, hr, hrb, _⟩ := h
    simp only [List.mem_singleton] at hr; subst hr; simp only at hrb; rw [← hrb]; exact hown
  · obtain ⟨r, hr, hrb⟩ := h
    simp only [List.mem_singleton] at hr; subst hr; simp only at hrb; rw [← hrb]; exact hown

set_option maxHeartbeats 8000000 in
/-- The effect of the prefix (entry to the loop head after the first `fill_window`). -/
theorem sdEF_m5 {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0)
    {mc : Mem} {os : OSState} {sb : BlockId} {soff : Int64} {dw : DeflateWitness}
    {dictB : BlockId} {dictOff : Int64} {dlen : BitVec IntKind.u32.bits} {w : Int} {mR m1 m2 m3 : Mem}
    {dictOff' : Int64} {dlen' : BitVec IntKind.u32.bits} {wsize hsize : Nat} {mA m4 m5 : Mem} {av : Nat} {nv : Val}
    (hp : SDLPrem prog gEnv m0 os0 mc os sb soff dw dictB dictOff dlen w mR m1 m2 m3 dictOff' dlen' wsize hsize
      mA m4 m5 av nv) :
    sdEF prog os sb soff dw mc m5 := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19, a20, a21, a22,
    a23, a24, a25, a26, a27⟩ := id hp
  obtain ⟨_, hw4, _, _, _, _, _, _, _, _, _, hfr4, hdt4⟩ := dapiW_sdWinInv2 h mc os sb soff dw dictB
    dictOff dlen w mR m1 m2 m3 dictOff' dlen' wsize hsize a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16
    a17 a18 a19 a20 mA m4 a23 a24 a25
  have hex := sdEF_hex a3.toWindowInv a2
  have hown_st : dw.stBid ∈ dw.ownedList := by simp [DeflateWitness.ownedList]
  have hsbmc : (mc.blocks sb).isSome = true := hex sb (Or.inl ⟨_, List.mem_singleton_self _, rfl⟩)
  have hstmc : (mc.blocks dw.stBid).isSome = true := hex _ (Or.inr hown_st)
  have e0 : LocalEffect mc mc os os [(sb, soff.toInt.toNat, soff.toInt.toNat + 112)]
      (fun b => b ∈ dw.ownedList) (fun _ => False) (fun _ => False) := (sdEF_refl prog os sb soff dw mc).1
  have eR := dapiE_trans e0 (LocalEffect.of_roExt (os := os) a13) (fun _ _ h _ => by obtain ⟨_, h, _⟩ := h; cases h)
    (fun _ h _ => by obtain ⟨_, h, _⟩ := h; cases h) (fun _ h => h.elim) hex
  have leS : ∀ {m : Mem} {mr mb}, LocalEffect mc m os os mr mb (fun _ => False) (fun _ => False) →
      ∀ b, (mc.blocks b).isSome = true → (m.blocks b).isSome = true := fun e b hb => by
    obtain ⟨blk, hblk⟩ := Option.isSome_iff_exists.mp hb
    obtain ⟨blk', h', _⟩ := dapiT_leff_meta e hblk
    rw [h']; rfl
  have e1 := dapiE_trans eR (LocalEffect.of_memMutRange (os := os) a14 (leS eR sb hsbmc))
    (fun b i h _ => (dapiT_in_cell (lo := 96) (n := 8) (by decide)).1 b i h)
    (fun b h _ => (dapiT_in_cell (lo := 96) (n := 8) (by decide)).2 b h) (fun _ h => h.elim) hex
  have e2 := dapiE_trans e1 (LocalEffect.of_memMutRange (os := os) a16 (leS e1 _ hstmc))
    (dapiT_owned_range hown_st).1 (dapiT_owned_range hown_st).2 (fun _ h => h.elim) hex
  have e3 : LocalEffect mc m3 os os [(sb, soff.toInt.toNat, soff.toInt.toNat + 112)]
      (fun b => b ∈ dw.ownedList) (fun _ => False) (fun _ => False) := by
    rcases a20 with ⟨_, rfl, _, _⟩ | ⟨_, _, _, ⟨_, rfl⟩ | ⟨_, hcp⟩⟩
    · exact e2
    · exact e2
    · exact dapiE_trans e2 (dapiT_clear_eff (os := os) hcp) (fun _ _ h _ => by obtain ⟨_, h, _⟩ := h; cases h)
        (fun _ h _ => by obtain ⟨_, h, _⟩ := h; cases h)
        (fun b hb => by rcases hb with rfl | rfl <;> simp [DeflateWitness.ownedList]) hex
  have e5 := dapiE_trans e3 (LocalEffect.of_memMutRange (os := os) a23 (leS e3 sb hsbmc))
    (fun b i h _ => (dapiT_in_cell (lo := 8) (n := 4) (by decide)).1 b i h)
    (fun b h _ => (dapiT_in_cell (lo := 8) (n := 4) (by decide)).2 b h) (fun _ h => h.elim) hex
  have e6 := dapiE_trans e5 (LocalEffect.of_memMutRange (os := os) a24 (leS e5 sb hsbmc))
    (fun b i h _ => (dapiT_in_cell (lo := 0) (n := 8) (by decide)).1 b i h)
    (fun b h _ => (dapiT_in_cell (lo := 0) (n := 8) (by decide)).2 b h) (fun _ h => h.elim) hex
  exact sdEF_trans' ⟨e6, hfr4, hdt4⟩ (sdEF_fill hw4 a27) hex

theorem dapiT_rf {tags : TypeEnv} {m : Mem} {b : BlockId} {vals : FieldVals} {f : String} {v : Val}
    (hok : StructLayoutOK tags internalStateSchema)
    (hs : StructAt tags m b 0 internalStateSchema true vals)
    (hf : internalStateSchema.field? f = some (dcFd f)) (hv : vals f = some v) :
    readField? tags m (.ptr b 0) "internal_state" f = some v := by
  have hmem := StructSchema.field?_mem hf
  have hfl := hok.fieldLayoutSome _ hmem.1
  rw [hmem.2] at hfl
  unfold readField?
  rw [show (CTy.structTy "internal_state") = internalStateSchema.ty from rfl, hfl]
  dsimp only [bind, Option.bind]
  exact hs.readField (fld := f) (fd := dcFd f) hf hv

theorem dapiT_symEnd {tags : TypeEnv} {gEnv : Env} {m : Mem} {strmPtr : Val} {dw : DeflateWitness} {se : Nat}
    (h : DeflateStateInvCore tags gEnv m strmPtr dw)
    (hse : readNatField? tags m (.ptr dw.stBid 0) "internal_state" "sym_end" = some se) :
    3 ≤ se ∧ se ≤ 98301 := by
  rcases h with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, hpend, _⟩
  rcases hpend with ⟨lb, _, _, _, _, se', _, _, _, _, _, _, _, _, _, _, _, _, _, _, hse', _, _, _, _, _, _, h1, h2, _,
    h4, _⟩
  rw [hse] at hse'; injection hse' with e; subst e
  omega

/-- The exit `DeflateStateInv` (named obligation): after the tail's stores, the deflate invariant holds. -/
def SDTailInv (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) : Prop :=
  ∀ (mc : Mem) (os : OSState) (sb : BlockId) (soff : Int64) (dw : DeflateWitness) (av : Nat) (nv : Val) (w : Int)
    (m' : Mem) (la ss : Nat) (mF mA mB mC : Mem),
    LibGlobalsOk prog gEnv m0 os0 m' os → sb ≠ dw.stBid →
    StructAt prog.tags m' sb soff zStreamSchema true FieldVals.empty →
    StructAt prog.tags m' dw.stBid 0 internalStateSchema true
      ((FieldVals.empty.set "lookahead" (.int .u32 (BitVec.ofNat 32 la))).set "strstart"
        (.int .u32 (BitVec.ofNat 32 ss))) →
    la < 3 → ss + la < 2 ^ 31 → (nv = .null ∨ ∃ pb po, nv = .ptr pb po) →
    sdX prog gEnv m0 os0 mc os sb soff dw av nv w m' →
    SymHeap1B prog.tags m' os mF os dw.stBid 0 internalStateSchema (sdTailVals6 la ss)
      ["match_available", "match_length", "prev_length", "lookahead", "insert", "block_start", "strstart"] →
    MemMutRange mF mA sb (soff.toInt.toNat + 0) (soff.toInt.toNat + 0 + 8) →
    StructAt prog.tags mA sb soff zStreamSchema true (FieldVals.empty.set "next_in" nv) →
    MemMutRange mA mB sb (soff.toInt.toNat + 8) (soff.toInt.toNat + 8 + 4) →
    StructAt prog.tags mB sb soff zStreamSchema true
      ((FieldVals.empty.set "next_in" nv).set "avail_in" (.int .u32 (BitVec.ofNat IntKind.u32.bits av))) →
    MemMutRange mB mC dw.stBid ((0 : Int64).toInt.toNat + (dcFd "wrap").off)
      ((0 : Int64).toInt.toNat + (dcFd "wrap").off + (dcFd "wrap").sz) →
    StructAt prog.tags mC dw.stBid 0 internalStateSchema true
      ((sdTailVals6 la ss).set "wrap" (Sem.ofIntCast IntKind.i32 (valIntNum IntKind.i32 (BitVec.ofInt IntKind.i32.bits w)))) →
    DeflateStateInv prog.tags gEnv mC (.ptr sb soff) dw

set_option maxHeartbeats 40000000 in
theorem sdTailPost_of {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (hneg : SDNegWrap prog gEnv) (hinv : SDTailInv prog gEnv m0 os0) :
    SDTailPost prog gEnv m0 os0 (sdX prog gEnv m0 os0) := by
  intro mc os sb soff dw av nv w m' la ss mF mA mB mC hlib' hsbst hsZ hsS0 hla hss hnv hX shb hmA hsA hmB hsB hmC hsC
  have hinvC := hinv mc os sb soff dw av nv w m' la ss mF mA mB mC hlib' hsbst hsZ hsS0 hla hss hnv hX shb hmA hsA hmB
    hsB hmC hsC
  obtain ⟨hwin', dictB, dictOff, dlen, mR, m1, m2, m3, dictOff', dlen', wsize, hsize, mA0, m4, m5, hp, he5⟩ := hX
  obtain ⟨a1, a2, a3, a4, a5, _, _, _, _, _, a11, a12, _⟩ := id hp
  have hok_d := internalStateLayoutOK_of_init h
  have hcomp : StructSchemaComplete prog.tags internalStateSchema :=
    h.base.prog_tags_eq ▸ internalStateSchemaComplete
  have hex := sdEF_hex a3.toWindowInv a2
  have heM := sdEF_trans' (sdEF_m5 h hp) he5 hex
  have hown_st : dw.stBid ∈ dw.ownedList := by simp [DeflateWitness.ownedList]
  obtain ⟨sblk, hsbmc⟩ : ∃ sblk, mc.blocks sb = some sblk := Option.isSome_iff_exists.mp
    (hex sb (Or.inl ⟨_, List.mem_singleton_self _, rfl⟩))
  -- the tail's four steps
  obtain ⟨sbM, hsbM, hmeM⟩ := dapiT_leff_meta heM.1 hsbmc
  have heF := sdEF_trans heM shb.sh.eff (dapiT_owned_range hown_st).1 (dapiT_owned_range hown_st).2
    (fun _ h => h.elim) hex
    (fun g hg => by
      simp only [sdKeep, List.mem_cons, List.not_mem_nil, or_false] at hg
      rcases hg with rfl | rfl | rfl | rfl <;> exact sd_readField_unchanged shb.sh hok_d rfl (by decide))
    (readField?_congr_block prog.tags (shb.sh.eff_block.2.2.1 sb (by rw [hsbM]; rfl) (touchesBlock_nil _) hsbst id))
  obtain ⟨sbF, hsbF, hmeF⟩ := dapiT_leff_meta heF.1 hsbmc
  have htcF := dc_typedCell_of_metaEq a2 hsbmc hsbF hmeF
  have heA := sdEF_trans heF (LocalEffect.of_memMutRange (os := os) hmA (by rw [hsbF]; rfl))
    (fun b i h _ => (dapiT_in_cell (lo := 0) (n := 8) (by decide)).1 b i h)
    (fun b h _ => (dapiT_in_cell (lo := 0) (n := 8) (by decide)).2 b h) (fun _ h => h.elim) hex
    (fun g _ => readField?_congr_block prog.tags (hmA.2.1 _ (Ne.symm hsbst)))
    (dapiW_rdZ h htcF hmA "data_type" (dapiW_zFd "data_type") rfl rfl (by decide) (Or.inr (by
      show soff.toInt.toNat + 0 + 8 ≤ soff.toInt.toNat + (dapiW_zFd "data_type").off
      have : (dapiW_zFd "data_type").off = 88 := rfl
      omega)))
  obtain ⟨sbA, hsbA, hmeA⟩ := dapiT_leff_meta heA.1 hsbmc
  have htcA := dc_typedCell_of_metaEq a2 hsbmc hsbA hmeA
  have heB := sdEF_trans heA (LocalEffect.of_memMutRange (os := os) hmB (by rw [hsbA]; rfl))
    (fun b i h _ => (dapiT_in_cell (lo := 8) (n := 4) (by decide)).1 b i h)
    (fun b h _ => (dapiT_in_cell (lo := 8) (n := 4) (by decide)).2 b h) (fun _ h => h.elim) hex
    (fun g _ => readField?_congr_block prog.tags (hmB.2.1 _ (Ne.symm hsbst)))
    (dapiW_rdZ h htcA hmB "data_type" (dapiW_zFd "data_type") rfl rfl (by decide) (Or.inr (by
      show soff.toInt.toNat + 8 + 4 ≤ soff.toInt.toNat + (dapiW_zFd "data_type").off
      have : (dapiW_zFd "data_type").off = 88 := rfl
      omega)))
  obtain ⟨stmc, hstmc⟩ := Option.isSome_iff_exists.mp (hex _ (Or.inr hown_st))
  obtain ⟨stB, hstB, _⟩ := dapiT_leff_meta heB.1 hstmc
  obtain ⟨stC, hstC, hmeC, hbyC⟩ := hmC.2.2 stB hstB
  have hboC : StBytesOutside mB mC dw.stBid 0 internalStateSchema ["wrap"] := by
    intro b0 b hb0 hb
    rw [hstB] at hb0; cases hb0; rw [hstC] at hb; cases hb
    refine ⟨hmeC, fun idx hidx => hbyC idx ?_⟩
    have := hidx (dcFd "wrap")
      (StructSchema.field?_mem (show internalStateSchema.field? "wrap" = some (dcFd "wrap") from rfl)).1 (by decide)
    omega
  have hNC := dapiW_stFrameW hok_d hcomp hboC dapiW_disj_wrap hstB hstC
  have heC := sdEF_trans heB (LocalEffect.of_memMutRange (os := os) hmC (by rw [hstB]; rfl))
    (dapiT_owned_range hown_st).1 (dapiT_owned_range hown_st).2 (fun _ h => h.elim) hex
    (fun g hg => hNC g (by
      simp only [sdKeep, List.mem_cons, List.not_mem_nil, or_false] at hg
      rcases hg with rfl | rfl | rfl | rfl <;> decide))
    (readField?_congr_block prog.tags (hmC.2.1 _ hsbst))
  -- `LibGlobalsOk` along the tail
  have hlibF : LibGlobalsOk prog gEnv m0 os0 mF os := by
    obtain ⟨stM, hstM, _, hstMrw, _⟩ := hwin'.1.2.1
    obtain ⟨stF, hstF⟩ := shb.sh.sAt.blk_some
    refine dapiW_lib_step hlib' (fun b => b = dw.stBid)
      (fun b hb hs' => shb.sh.eff_block.2.2.1 b hs' (touchesBlock_nil _) hb id) ?_
    rintro b rfl
    exact ⟨stM, stF, hstM, hstMrw, hstF, (shb.bytesOut stM stF hstM hstF).1⟩
  have hlibA := dapiW_lib_mut hlibF hmA hsbF (by obtain ⟨_, _, blk, hpt, hb, hrw, _⟩ := htcF; cases hpt; rw [hsbF] at hb; cases hb; exact hrw)
  have hlibB := dapiW_lib_mut hlibA hmB hsbA (by obtain ⟨_, _, blk, hpt, hb, hrw, _⟩ := htcA; cases hpt; rw [hsbA] at hb; cases hb; exact hrw)
  have hlibC := dapiW_lib_mut hlibB hmC hstB (by
    obtain ⟨stc, hstc, _, hrw, _⟩ := a3.1.2.1
    rw [hstmc] at hstc; cases hstc
    obtain ⟨stB', hstB', hme'⟩ := dapiT_leff_meta heB.1 hstmc
    rw [hstB] at hstB'; cases hstB'
    exact hme'.2.2.1.trans hrw)
  refine ⟨hlibC, Or.inr ⟨sb, soff, dw, rfl, a3, hinvC, ⟨?_, ?_⟩, heC.1⟩⟩
  · obtain ⟨dt, hdt⟩ := a4.1
    exact ⟨dt, (dapiW_int_of_eq heC.2.2).trans hdt⟩
  -- the rest predicate at the exit
  obtain ⟨_, _, _, _, hsn0⟩ := sd_entry_idle a3.1 a4.2 a12 a11 (hneg mc _ dw w a3 a11)
  obtain ⟨snc, sec, ssc, bsc, lvc, bvc, mac, plc, mlc, stc, lfc, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11⟩ :=
    dapiW_core_reads a3.1
  obtain ⟨_, _, _, i4, _, _, _, _, _, i10, _⟩ :=
    a4.2 snc sec ssc bsc lvc bvc mac plc mlc stc lfc c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11
  obtain ⟨sn, se, ss', bs, lv, bv, ma, pl, ml, st, lf, r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11⟩ :=
    dapiW_core_reads hinvC.1
  have esn : sn = 0 := by
    have := (dapiW_nat_of_eq (heC.2.1 "sym_next" (by simp [sdKeep]))).symm.trans r1
    exact (Option.some.inj (this.symm.trans hsn0))
  have ebv : bv = bvc := by
    have := (dapiW_int_of_eq (heC.2.1 "bi_valid" (by simp [sdKeep]))).symm.trans r6
    exact Option.some.inj (this.symm.trans c6)
  have elf : lf = lfc := by
    have := (dapiW_int_of_eq (heC.2.1 "last_flush" (by simp [sdKeep]))).symm.trans r11
    exact Option.some.inj (this.symm.trans c11)
  have hss' : ss' = ss + la := by
    have hrv := dapiT_rf hok_d hsC (f := "strstart") rfl (by vc_field_vals_tac)
    unfold readNatField? at r3
    rw [hrv] at r3
    simp only [IntKind.signed, Bool.not_false, ↓reduceIte, Option.some.injEq,
      Option.bind_eq_bind, Option.bind_some] at r3
    rw [← r3]; simp only [IntKind.bits, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have hbs : bs = ((ss + la : Nat) : Int) := by
    have hrv := dapiT_rf hok_d hsC (f := "block_start") rfl (by vc_field_vals_tac)
    unfold readIntField? at r4
    rw [hrv] at r4
    simp only [Sem.ofIntCast, valIntNum, IntKind.signed, ↓reduceIte, Option.some.injEq,
      Option.bind_eq_bind, Option.bind_some] at r4
    rw [← r4]
    simp only [Bool.false_eq_true, ↓reduceIte, BitVec.ofInt_toInt]
    rw [i64_toInt_ofInt (by simp only [IntKind.inRange, IntKind.minVal, IntKind.maxVal, IntKind.signed,
        IntKind.bits, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq, BitVec.toNat_add, BitVec.toNat_ofNat]; omega)]
    simp only [IntKind.bits, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have hma : ma = 0 := by
    have hrv := dapiT_rf hok_d hsC (f := "match_available") rfl (by vc_field_vals_tac)
    unfold readIntField? at r7
    rw [hrv] at r7
    exact (Option.some.inj r7).symm.trans (by decide)
  have hpl : pl = 2 := by
    have hrv := dapiT_rf hok_d hsC (f := "prev_length") rfl (by vc_field_vals_tac)
    unfold readNatField? at r8
    rw [hrv] at r8
    exact (Option.some.inj r8).symm.trans (by decide)
  have hse := dapiT_symEnd hinvC.1 r2
  subst esn ebv elf hma hpl
  subst hss'
  refine DeflateRestSlack.of_vals r1 r2 r3 r4 r5 r6 r7 r8 r9 r10 r11 (by omega) (by rw [hbs]; omega)
    (fun _ => rfl) i4 (fun h => absurd rfl h) (fun h => absurd h (by decide)) (fun _ => rfl) (fun _ => by decide)
    (fun h => absurd h (by decide)) i10 (fun _ => ⟨rfl, by rw [hbs], rfl⟩)
    (fun _ => by
      have hrv := dapiT_rf hok_d hsC (f := "lookahead") rfl (by vc_field_vals_tac)
      unfold readNatField?; rw [hrv]; rfl)

/-- `deflateSetDictionary_safe` from the negative-`wrap` fact and the exit invariant. -/
theorem deflateSetDictionary_safe_of_tailInv {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {userWrite : BlockSet} {userExt : ExtHandler}
    (h : InitLibzAllProps prog gEnv m0 os0) (hneg : SDNegWrap prog gEnv) (hinv : SDTailInv prog gEnv m0 os0) :
    Zlib.Spec.ContractSafe prog gEnv (Zlib.Spec.zlibExt userExt)
      (ZlibInv prog gEnv m0 os0) userWrite Zlib.Deflate.deflateSetDictionary_contract :=
  deflateSetDictionary_safe_of_tail h hneg (sdTailPost_of h hneg hinv)

end Zlib.Proof.DeflateApi
