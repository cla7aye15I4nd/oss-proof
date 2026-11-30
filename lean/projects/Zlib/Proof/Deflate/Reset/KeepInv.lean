import Zlib.Proof.Deflate.Reset.KeepReady

/-!
# `deflateResetKeep`: invariant preservation (`Zlib.Proof.DeflateResetKeepInv`), closed specs
-/

namespace Zlib.Proof

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Deflate

set_option maxRecDepth 200000
set_option maxHeartbeats 1600000

theorem rkInvObl_holds {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) : RKInvObl prog gEnv m0 os0 := by
  intro m mc mA mB mG os sb soff dw v1 v2 v4 w1 w2 w4 w0 wv st mv ss F hinv
  obtain ⟨pa, htr, rkG, hw4, r_ss, h_mt, h_bs, h_la, h_ml, h_pl, h_ma⟩ := F
  have hcomp_s := zStreamSchemaComplete_of_init h
  have hcomp_d := internalStateSchemaComplete_of_init h
  have hsb' : sb ≠ dw.stBid := fun e => pa.sbn (e ▸ by simp [DeflateWitness.ownedList])
  have hnd : [dw.stBid, dw.winBid, dw.prevBid, dw.headBid, dw.pbufBid].Nodup := pa.alloc.1
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd
  have hsbo : sb ≠ dw.stBid ∧ sb ≠ dw.winBid ∧ sb ≠ dw.prevBid ∧ sb ≠ dw.headBid ∧ sb ≠ dw.pbufBid := by
    have := pa.sbn
    simp only [DeflateWitness.ownedList, List.mem_cons, List.not_mem_nil, or_false, not_or] at this
    exact this
  have htr' := htr
  obtain ⟨⟨_, _, _, sPtrT, stT, hargsT, hspT, hfpT, _, _, hunchT, hdescT, hlmcT, hdmcT, hblmcT,
      hbbT, hbvT, hbuT, hsnT, holT, hslT, _, hfreqLT, hfreqDT, hfreqBT, hlenLT, hfLT2, hlenDT, hfDT2, hlenBT,
      hfBT2, hblcT, hdepT⟩, sPtrL, stL, hargsL, hspL, heffT⟩ := htr'
  have hsT : sPtrT = .ptr dw.stBid 0 := by injection hargsT with e; exact e.symm
  subst hsT
  have hstT : stT = dw.stBid := by injection hspT with e; exact e.symm
  subst hstT
  have hsL : sPtrL = .ptr dw.stBid 0 := by injection hargsL with e; exact e.symm
  subst hsL
  have hstL : stL = dw.stBid := by injection hspL with e; exact e.symm
  subst hstL
  -- block-level frames
  have hsome_m : ∀ x ∈ dw.ownedList, (m.blocks x).isSome = true := fun x hx => by
    obtain ⟨b0, hb0, _⟩ := DeflateAllocInv.owned_heap pa.alloc x hx; simp [hb0]
  have hOwnEq : ∀ x, (m.blocks x).isSome = true → x ≠ sb → x ≠ dw.stBid → mG.blocks x = m.blocks x := by
    intro x hx h1 h2
    have hxc : (mc.blocks x).isSome = true := by rw [pa.mu.2 x]; exact hx
    have hA := pa.rk.other hxc h1 h2
    have hxA : (mA.blocks x).isSome = true := by rw [hA]; exact hxc
    have hB : mB.blocks x = mA.blocks x := heffT.2.2.1 x hxA (fun ht => touchesBlock_nil _ ht) h2 id
    have hxB : (mB.blocks x).isSome = true := by rw [hB]; exact hxA
    exact ((rkG.other hxB h1 h2).trans hB).trans (hA.trans (pa.mu.2 x))
  have hwin := hOwnEq dw.winBid (hsome_m _ (by simp [DeflateWitness.ownedList])) (fun e => hsbo.2.1 e.symm)
    (fun e => hnd.1.1 e.symm)
  have hprev := hOwnEq dw.prevBid (hsome_m _ (by simp [DeflateWitness.ownedList])) (fun e => hsbo.2.2.1 e.symm)
    (fun e => hnd.1.2.1 e.symm)
  have hhead := hOwnEq dw.headBid (hsome_m _ (by simp [DeflateWitness.ownedList])) (fun e => hsbo.2.2.2.1 e.symm)
    (fun e => hnd.1.2.2.1 e.symm)
  have hpbuf := hOwnEq dw.pbufBid (hsome_m _ (by simp [DeflateWitness.ownedList])) (fun e => hsbo.2.2.2.2 e.symm)
    (fun e => hnd.1.2.2.2 e.symm)
  have hsbB : mB.blocks sb = mA.blocks sb := by
    obtain ⟨b0, hb0⟩ := pa.rk.sh.s1.blk_some
    exact hfpT.1 sb (by simp [hb0]) hsb'
  -- field chains
  have hSA : ∀ fld, readField? prog.tags mG (.ptr sb soff) "z_stream_s" fld =
      readField? prog.tags mA (.ptr sb soff) "z_stream_s" fld := fun fld =>
    (rkG.readField1 hcomp_s (List.not_mem_nil)).trans (readField?_congr_block prog.tags hsbB)
  have hS : ∀ fld, fld ∉ w1 → readField? prog.tags mG (.ptr sb soff) "z_stream_s" fld =
      readField? prog.tags m (.ptr sb soff) "z_stream_s" fld := fun fld hnw =>
    (hSA fld).trans ((pa.rk.readField1 hcomp_s hnw).trans (readField?_congr_block prog.tags (pa.mu.2 sb)))
  have hnw1 : ∀ fld, fld ≠ "data_type" → fld ≠ "msg" → fld ≠ "total_in" → fld ≠ "total_out" → fld ≠ "adler" →
      fld ∉ w1 := fun fld h1 h2 h3 h4 h5 hm => by
    rcases pa.hw1 fld hm with e | e | e | e | e <;> contradiction
  have hG4 : ∀ fld, fld ∉ resetKeepWritten → fld ∉ w4 := fun fld hnw hm => hnw (by
    rcases hw4 fld hm with e | e | e | e | e | e <;> (subst e; decide))
  have hG2 : ∀ fld, fld ∉ resetKeepWritten → fld ∉ w2 := fun fld hnw hm => hnw (by
    rcases pa.hw2 fld hm with e | e | e | e | e | e <;> (subst e; decide))
  have hGT : ∀ fld, fld ∉ resetKeepWritten → fld ∉ rkTrList := fun fld hnw hm => hnw (rkTrList_sub fld hm)
  have hrfG : ∀ fld, fld ∉ resetKeepWritten → readField? prog.tags mG (.ptr dw.stBid 0) "internal_state" fld =
      readField? prog.tags m (.ptr dw.stBid 0) "internal_state" fld := fun fld hnw =>
    (rkG.readField2 hcomp_d (hG4 fld hnw)).trans ((hunchT fld (hGT fld hnw)).trans
      ((pa.rk.readField2 hcomp_d (hG2 fld hnw)).trans (readField?_congr_block prog.tags (pa.mu.2 dw.stBid))))
  -- chain mG → mA for fields not written in phase B and not by `_tr_init`
  have hGA : ∀ fld, fld ∉ w4 → fld ∉ rkTrList → readField? prog.tags mG (.ptr dw.stBid 0) "internal_state" fld =
      readField? prog.tags mA (.ptr dw.stBid 0) "internal_state" fld := fun fld h4 hT =>
    (rkG.readField2 hcomp_d h4).trans (hunchT fld hT)
  have hGB : ∀ fld, fld ∉ w4 → readField? prog.tags mG (.ptr dw.stBid 0) "internal_state" fld =
      readField? prog.tags mB (.ptr dw.stBid 0) "internal_state" fld := fun fld h4 => rkG.readField2 hcomp_d h4
  have hn4 : ∀ fld, fld ≠ "matches" → fld ≠ "block_start" → fld ≠ "lookahead" → fld ≠ "match_length" →
      fld ≠ "prev_length" → fld ≠ "match_available" → fld ∉ w4 := fun fld h1 h2 h3 h4 h5 h6 hm => by
    rcases hw4 fld hm with e | e | e | e | e | e <;> contradiction
  have rn : ∀ {fld : String} {m1 m2 : Mem}, readField? prog.tags m1 (.ptr dw.stBid 0) "internal_state" fld =
      readField? prog.tags m2 (.ptr dw.stBid 0) "internal_state" fld →
      readNatField? prog.tags m1 (.ptr dw.stBid 0) "internal_state" fld =
      readNatField? prog.tags m2 (.ptr dw.stBid 0) "internal_state" fld := fun e => by unfold readNatField?; rw [e]
  have ri : ∀ {fld : String} {m1 m2 : Mem}, readField? prog.tags m1 (.ptr dw.stBid 0) "internal_state" fld =
      readField? prog.tags m2 (.ptr dw.stBid 0) "internal_state" fld →
      readIntField? prog.tags m1 (.ptr dw.stBid 0) "internal_state" fld =
      readIntField? prog.tags m2 (.ptr dw.stBid 0) "internal_state" fld := fun e => by unfold readIntField?; rw [e]
  -- readVal transport over the tree region
  have hsomeSt : (m.blocks dw.stBid).isSome = true := hsome_m _ (by simp [DeflateWitness.ownedList])
  have hsomeA : (mA.blocks dw.stBid).isSome = true := by
    obtain ⟨b0, hb0⟩ := pa.rk.sh.s2.blk_some; simp [hb0]
  have hsomeB : (mB.blocks dw.stBid).isSome = true := by
    obtain ⟨b0, hb0⟩ := rkG.sh.s2.blk_some
    obtain ⟨_, hb', _⟩ := heffT.2.2.2.1 dw.stBid _ (Option.get_mem hsomeA) (Or.inr rfl) id
    simp [hb']
  have hsomec : (mc.blocks dw.stBid).isSome = true := by rw [pa.mu.2]; exact hsomeSt
  have rvGB : ∀ (off : Int64) (n : Nat) (ty : CTy), off.toInt = n → 212 ≤ n → n + sizeofTy prog.tags ty ≤ 5900 →
      Sem.readVal prog.tags mG dw.stBid off ty = Sem.readVal prog.tags mB dw.stBid off ty :=
    fun off n ty ho h1 h2 => keep_readVal_dr rkG.k2 hsomeB ho h1 h2
  have rvAm : ∀ (off : Int64) (n : Nat) (ty : CTy), off.toInt = n → 212 ≤ n → n + sizeofTy prog.tags ty ≤ 5900 →
      Sem.readVal prog.tags mA dw.stBid off ty = Sem.readVal prog.tags m dw.stBid off ty :=
    fun off n ty ho h1 h2 => (keep_readVal_dr pa.rk.k2 hsomec ho h1 h2).trans
      (readVal_eq_of_blocks_eq prog.tags (pa.mu.2 dw.stBid) _ _)
  have ofn : ∀ n : Nat, n < 2 ^ 63 → (Int64.ofNat n).toInt = (n : Int) := fun n hn => int64_ofNat_toInt_dw hn
  have sz16 : sizeofTy prog.tags (.int .u16) = 2 := by rw [sizeofTy_int]; rfl
  have sz32 : sizeofTy prog.tags (.int .i32) = 4 := by rw [sizeofTy_int]; rfl
  have sz8 : sizeofTy prog.tags (.int .u8) = 1 := by rw [sizeofTy_int]; rfl
  have rv16 : ∀ n, 212 ≤ n → n + 2 ≤ 5900 →
      Sem.readVal prog.tags mG dw.stBid (Int64.ofNat n) (.int .u16) =
        Sem.readVal prog.tags mB dw.stBid (Int64.ofNat n) (.int .u16) :=
    fun n h1 h2 => rvGB _ n _ (ofn n (by omega)) h1 (by rw [sz16]; exact h2)
  have rv16A : ∀ n, 212 ≤ n → n + 2 ≤ 5900 →
      Sem.readVal prog.tags mA dw.stBid (Int64.ofNat n) (.int .u16) =
        Sem.readVal prog.tags m dw.stBid (Int64.ofNat n) (.int .u16) :=
    fun n h1 h2 => rvAm _ n _ (ofn n (by omega)) h1 (by rw [sz16]; exact h2)
  -- `AllocInv`-level facts from `m`
  obtain ⟨_, _, _, _, _, _, _, ⟨lb, pbs, se, _, pblk, r1, r2, r3, r6, r8, _, k1, k2, k3, k4, pb1, pb2, pb3, pb4,
    pb5⟩, _, hltm, hdtm, hbtm, _, _⟩ := pa.alloc
  have hpbG : mG.blocks dw.pbufBid = some pblk := hpbuf.trans pb1
  obtain ⟨wA, rA, hloA, hhiA⟩ := pa.alloc.2.2.2.1
  have hwA : wA = w0 := Option.some.inj (rA.symm.trans
    ((readIntField?_congr_block prog.tags (pa.mu.2 dw.stBid)).symm.trans pa.rw0))
  subst hwA
  have hwvlo : -2 ≤ wv := by rw [pa.hwv]; split <;> omega
  have hwvhi : wv ≤ 2 := by rw [pa.hwv]; split <;> omega
  have hst' : st = 57 ∨ st = 42 := by rw [pa.hst]; split <;> simp
  have hstatG : readIntField? prog.tags mG (.ptr dw.stBid 0) "internal_state" "status" = some st :=
    (ri (hGA "status" (hn4 _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
      (by decide))).trans (pa.rk.sh.s2.readIntField?_i32 (fld := "status") rfl (by deflate_schema_field_tac)
        pa.vstat (by rcases hst' with rfl | rfl <;> decide))
  have hbvG : readNatField? prog.tags mG (.ptr dw.stBid 0) "internal_state" "bi_valid" = some 0 :=
    (rn (hGB "bi_valid" (hn4 _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)))).trans hbvT
  have hnB : ∀ fld, fld ≠ "matches" → fld ≠ "block_start" → fld ≠ "lookahead" → fld ≠ "match_length" →
      fld ≠ "prev_length" → fld ≠ "match_available" →
      readNatField? prog.tags mG (.ptr dw.stBid 0) "internal_state" fld =
        readNatField? prog.tags mB (.ptr dw.stBid 0) "internal_state" fld :=
    fun fld h1 h2 h3 h4 h5 h6 => rn (hGB fld (hn4 fld h1 h2 h3 h4 h5 h6))
  have hsnG := (hnB "sym_next" (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hsnT
  have holG := (hnB "opt_len" (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans holT
  have hslG := (hnB "static_len" (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hslT
  have hbbG := (hnB "bi_buf" (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hbbT
  have hbuG := (hnB "bi_used" (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hbuT
  have hlbG : readNatField? prog.tags mG (.ptr dw.stBid 0) "internal_state" "lit_bufsize" = some lb :=
    (rn (hrfG "lit_bufsize" (by decide))).trans r1
  have hfreqLG : ∀ i < 286, Sem.readVal prog.tags mG dw.stBid (Int64.ofNat (212 + 4 * i)) (.int .u16) =
      some (.int .u16 (BitVec.ofNat 16 (if i = 256 then 1 else 0))) := fun i hi =>
    (rv16 _ (by omega) (by omega)).trans (hfreqLT i hi)
  have hfreqDG : ∀ i < 30, Sem.readVal prog.tags mG dw.stBid (Int64.ofNat (2504 + 4 * i)) (.int .u16) =
      some (.int .u16 0#16) := fun i hi => (rv16 _ (by omega) (by omega)).trans (hfreqDT i hi)
  have hfreqBG : ∀ i < 19, Sem.readVal prog.tags mG dw.stBid (Int64.ofNat (2748 + 4 * i)) (.int .u16) =
      some (.int .u16 0#16) := fun i hi => (rv16 _ (by omega) (by omega)).trans (hfreqBT i hi)
  -- composite metadata for the state block
  have hst_meta : ∀ s0, m.blocks dw.stBid = some s0 →
      ∃ s1, mG.blocks dw.stBid = some s1 ∧
        s1.size = s0.size ∧ s1.align = s0.align ∧ s1.perm = s0.perm ∧ s1.kind = s0.kind := by
    intro s0 hs0
    have hc : mc.blocks dw.stBid = some s0 := (pa.mu.2 _).trans hs0
    obtain ⟨sA, hsA, mA', _⟩ := pa.rk.sh.eff.2.2.2.1 dw.stBid s0 hc (Or.inl ⟨_, .tail _ (.head _), rfl⟩) id
    obtain ⟨sB, hsB, mB', _⟩ := heffT.2.2.2.1 dw.stBid sA hsA (Or.inr rfl) id
    obtain ⟨sG, hsG, mG', _⟩ := rkG.sh.eff.2.2.2.1 dw.stBid sB hsB (Or.inl ⟨_, .tail _ (.head _), rfl⟩) id
    have e := (mA'.trans mB').trans mG'
    exact ⟨sG, hsG, e.1, e.2.1, e.2.2.1, e.2.2.2.1⟩
  have hallocG : DeflateAllocInv prog.tags mG (.ptr sb soff) dw := by
    refine allocInv_resetKeep_frame pa.alloc
      (hS "state" (hnw1 _ (by decide) (by decide) (by decide) (by decide) (by decide)))
      (hS "zalloc" (hnw1 _ (by decide) (by decide) (by decide) (by decide) (by decide)))
      (hS "zfree" (hnw1 _ (by decide) (by decide) (by decide) (by decide) (by decide)))
      (hS "opaque" (hnw1 _ (by decide) (by decide) (by decide) (by decide) (by decide)))
      hst_meta hwin hprev hhead hpbuf hrfG
      ⟨wv, (ri (hGA "wrap" (hn4 _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
        (by decide))).trans (pa.rk.sh.s2.readIntField?_i32 (fld := "wrap") rfl (by deflate_schema_field_tac)
          pa.vwrap (toInt_small_dr wv hwvlo hwvhi)), hwvlo, hwvhi⟩
      ((hGA "gzhead" (hn4 _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
        (by decide)).trans (pa.rk.sh.s2.readField?_eq (fld := "gzhead") rfl (by deflate_schema_field_tac) pa.vgz))
      ⟨-2, (ri (hGA "last_flush" (hn4 _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
        (by decide))).trans (pa.rk.sh.s2.readIntField?_i32 (fld := "last_flush") rfl (by deflate_schema_field_tac)
          pa.vlf (by decide))⟩
      ⟨st, hstatG, by rcases hst' with rfl | rfl <;> decide⟩
      ⟨_, h_bs⟩ ⟨_, h_la⟩ ⟨_, h_ml⟩ ⟨_, h_pl⟩ ⟨_, h_ma⟩ ⟨_, h_mt⟩ ?_ ?_ ?_ ?_ ?_ ?_
    · intro off hoff
      have e := fun n (hn : off = n) => hn
      rcases hoff with rfl | rfl | rfl
      · exact (rvGB _ 2912 _ (ofn _ (by decide)) (by decide) (by rw [sz32]; decide)).trans
          (hlmcT.trans (rvAm _ 2912 _ (ofn _ (by decide)) (by decide) (by rw [sz32]; decide)))
      · exact (rvGB _ 2936 _ (ofn _ (by decide)) (by decide) (by rw [sz32]; decide)).trans
          (hdmcT.trans (rvAm _ 2936 _ (ofn _ (by decide)) (by decide) (by rw [sz32]; decide)))
      · exact (rvGB _ 2960 _ (ofn _ (by decide)) (by decide) (by rw [sz32]; decide)).trans
          (hblmcT.trans (rvAm _ 2960 _ (ofn _ (by decide)) (by decide) (by rw [sz32]; decide)))
    · intro i hi
      obtain ⟨fc0, dl0, hfc0, hdl0⟩ := hltm i hi
      refine ⟨if i < 286 then BitVec.ofNat 16 (if i = 256 then 1 else 0) else fc0, dl0, ?_, ?_⟩
      · by_cases hi2 : i < 286
        · simp only [hi2, ↓reduceIte]; exact hfreqLG i hi2
        · simp only [hi2, ↓reduceIte]
          rw [rv16 _ (by omega) (by omega), hfLT2 i (by omega) hi, rv16A _ (by omega) (by omega)]; exact hfc0
      · rw [rv16 _ (by omega) (by omega), hlenLT i hi, rv16A _ (by omega) (by omega)]; exact hdl0
    · intro i hi
      obtain ⟨fc0, dl0, hfc0, hdl0⟩ := hdtm i hi
      refine ⟨if i < 30 then 0#16 else fc0, dl0, ?_, ?_⟩
      · by_cases hi2 : i < 30
        · simp only [hi2, ↓reduceIte]; exact hfreqDG i hi2
        · simp only [hi2, ↓reduceIte]
          rw [rv16 _ (by omega) (by omega), hfDT2 i (by omega) hi, rv16A _ (by omega) (by omega)]; exact hfc0
      · rw [rv16 _ (by omega) (by omega), hlenDT i hi, rv16A _ (by omega) (by omega)]; exact hdl0
    · intro i hi
      obtain ⟨fc0, dl0, hfc0, hdl0⟩ := hbtm i hi
      refine ⟨if i < 19 then 0#16 else fc0, dl0, ?_, ?_⟩
      · by_cases hi2 : i < 19
        · simp only [hi2, ↓reduceIte]; exact hfreqBG i hi2
        · simp only [hi2, ↓reduceIte]
          rw [rv16 _ (by omega) (by omega), hfBT2 i (by omega) hi, rv16A _ (by omega) (by omega)]; exact hfc0
      · rw [rv16 _ (by omega) (by omega), hlenBT i hi, rv16A _ (by omega) (by omega)]; exact hdl0
    · intro i hi
      rw [rv16 _ (by omega) (by omega), hblcT i hi, rv16A _ (by omega) (by omega)]
    · intro i hi
      rw [rvGB _ (5308 + i) _ (ofn _ (by omega)) (by omega) (by rw [sz8]; omega), hdepT i hi,
        rvAm _ (5308 + i) _ (ofn _ (by omega)) (by omega) (by rw [sz8]; omega)]
  have hnatA : ∀ fld, readNatField? prog.tags mG (.ptr sb soff) "z_stream_s" fld =
      readNatField? prog.tags mA (.ptr sb soff) "z_stream_s" fld := fun fld => by
    unfold readNatField?; rw [hSA]
  obtain ⟨ad, had⟩ := pa.vad
  obtain ⟨b_sld, b_sdd, b_sbld, g1, g2, g3, d1, d2, d3, d4, d5, d6⟩ := hdescT
  have hadG : readNatField? prog.tags mG (.ptr sb soff) "z_stream_s" "adler" = some ad.toNat := by
    rw [hnatA]; exact pa.rk.sh.s1.readNatField?_u64 (fld := "adler") rfl (by deflate_schema_field_tac) had rfl
  have hpoG : readField? prog.tags mG (.ptr dw.stBid 0) "internal_state" "pending_out" =
      some (.ptr dw.pbufBid (Int64.ofNat 0)) :=
    (hGA "pending_out" (hn4 _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
      (by decide)).trans (pa.rk.sh.s2.readField?_eq (fld := "pending_out") rfl (by deflate_schema_field_tac)
        pa.vals2.po)
  have hpdG : readNatField? prog.tags mG (.ptr dw.stBid 0) "internal_state" "pending" = some 0 :=
    (rn (hGA "pending" (hn4 _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
      (by decide))).trans (pa.rk.sh.s2.readNatField?_u64 (fld := "pending") rfl (by deflate_schema_field_tac)
        pa.vals2.pd rfl)
  have hbviG := readIntField?_zero_of_nat_dr hbvG
  have hbuiG := readIntField?_zero_of_nat_dr hbuG
  obtain ⟨_, _, _, mt0, _, _, _, _, _, _, r_mt0, _⟩ := pa.alloc.2.2.2.2.2.2.2.1
  obtain ⟨_, _, _, lvl0, _, _, _, _, _, r_lvl0, _, _, _⟩ := pa.alloc.2.2.2.2.2.1
  have hmvP := pa.hmv _ _ r_lvl0 r_mt0
  rcases hallocG with ⟨hndG, ⟨hstG, hzaG, hzfG, hheapG, hstrmG, _⟩, hopG, hwrapG, hgzG, hgzidxG, _,
    ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, pb2G, pb3G, pb4G, pb5G⟩, hheapcG, hltG, hdtG, hbtG, hblcG, hdepG⟩
  rcases hinv with ⟨hc, hbase, hstrict, hidle⟩
  rcases hc with ⟨_, _, _, _, _, _, _, _, _, _, _, _, hwin0, _, _, _, _, _, _, _, _, hchain0, _⟩
  rcases hwin0 with ⟨wb, ws, wm, wins, hw1, hw2, hw3, hw4, hwb1, hwb2, hws, hwm, hwins, hwinp, hwinH, hprevp,
    hprevH, hprevBA, hprevNP, hhash, hmatch⟩
  rcases hhash with ⟨ih, hb, hs, hm, hsh, hblk, hi1, hi2, hi3, hi4, hi5, hhb1, hhb2, hhs, hhm1, hhsh1, hhsh2, hih,
    hhp, hhb, hhk, hhpr, hhsz, hhal, hhba, hhrd⟩
  rcases hmatch with ⟨bs, ml, pm, ma, ss0, ms, la, pl, mcl, mlz, gm, nm, ins, sl, hwtr, wblk,
    f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15,
    c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, hwb_eq, hwcon⟩
  have hss0 : ss0 = ss := Option.some.inj (f5.symm.trans r_ss)
  subst ss0
  have rnG : ∀ fld, fld ∉ resetKeepWritten → readNatField? prog.tags mG (.ptr dw.stBid 0) "internal_state" fld =
      readNatField? prog.tags m (.ptr dw.stBid 0) "internal_state" fld := fun fld hnw => rn (hrfG fld hnw)
  have riG : ∀ fld, fld ∉ resetKeepWritten → readIntField? prog.tags mG (.ptr dw.stBid 0) "internal_state" fld =
      readIntField? prog.tags m (.ptr dw.stBid 0) "internal_state" fld := fun fld hnw => ri (hrfG fld hnw)
  have hmvT : ∀ mm, readNatField? prog.tags mG (.ptr dw.stBid 0) "internal_state" "matches" = some mm →
      mm = mv.toNat := fun mm hmm => Option.some.inj (hmm.symm.trans h_mt)
  refine ⟨⟨hndG, hheapG, hstG, hzaG, hzfG, hopG, ⟨ad.toNat, hadG⟩, hstrmG, ⟨st, hstatG, by
      rcases hst' with rfl | rfl <;> decide⟩,
      (let ⟨w, hw, hlo, hhi⟩ := hwrapG
       ⟨w, hw, hlo, hhi, fun hneg => by
        have hwv' : readIntField? prog.tags mG (.ptr dw.stBid 0) "internal_state" "wrap" = some wv :=
          (ri (hGA "wrap" (hn4 _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
            (by decide))).trans (pa.rk.sh.s2.readIntField?_i32 (fld := "wrap") rfl (by deflate_schema_field_tac)
              pa.vwrap (toInt_small_dr wv (by rw [pa.hwv]; split <;> omega) (by rw [pa.hwv]; split <;> omega)))
        have := Option.some.inj (hw.symm.trans hwv'); subst this
        exfalso; rw [pa.hwv] at hneg; split at hneg <;> omega⟩), hgzG, hgzidxG, ?_, ?_, ?_, hheapcG, hltG, hdtG, hbtG,
      hblcG, hdepG, ?_, symTreeInv_of_trInit_dr hlbG hsnG holG hslG hpbG hfreqLG hfreqDG hfreqBG⟩, ?_, ?_, ?_⟩
  · refine ⟨wb, ws, wm, wins, (rnG "w_bits" (by decide)).trans hw1, (rnG "w_size" (by decide)).trans hw2,
      (rnG "w_mask" (by decide)).trans hw3, (rnG "window_size" (by decide)).trans hw4,
      hwb1, hwb2, hws, hwm, hwins, (hrfG "window" (by decide)).trans hwinp, hwinH.congr_blocks hwin,
      (hrfG "prev" (by decide)).trans hprevp, hprevH.congr_blocks hprev,
      fun blk hb' => hprevBA blk (hprev ▸ hb'), hprevNP.congr_block hprev,
      ⟨ih, hb, hs, hm, hsh, hblk,
        (rnG "ins_h" (by decide)).trans hi1, (rnG "hash_bits" (by decide)).trans hi2,
        (rnG "hash_size" (by decide)).trans hi3, (rnG "hash_mask" (by decide)).trans hi4,
        (rnG "hash_shift" (by decide)).trans hi5,
        hhb1, hhb2, hhs, hhm1, hhsh1, hhsh2, hih,
        (hrfG "head" (by decide)).trans hhp, hhead.trans hhb, hhk, hhpr, hhsz, hhal, hhba,
        fun i hi => by rw [readVal_eq_of_blocks_eq prog.tags hhead]; exact hhrd i hi⟩,
      ⟨(ss : Int), 2, pm, 0, ss, ms, 0, 2, mcl, mlz, gm, nm, ins, sl, hwtr, wblk,
        h_bs, h_ml, (rnG "prev_match" (by decide)).trans f3, h_ma,
        (rnG "strstart" (by decide)).trans f5, (rnG "match_start" (by decide)).trans f6,
        h_la, h_pl,
        (rnG "max_chain_length" (by decide)).trans f9, (rnG "max_lazy_match" (by decide)).trans f10,
        (rnG "good_match" (by decide)).trans f11, (riG "nice_match" (by decide)).trans f12,
        (rnG "insert" (by decide)).trans f13, (riG "slid" (by decide)).trans f14,
        (rnG "high_water" (by decide)).trans f15,
        c1, by omega, c3, by omega, by omega, by omega, Or.inl rfl, fun h' => absurd h' (by decide),
        by decide, by decide, c11, fun h' => absurd h'.1 (by decide), hwin.trans hwb_eq, hwcon⟩⟩
  · exact ⟨lb, pbs, 0, 0, 0, se, 0, 0, mv.toNat, 0, 0, 0, pblk, hlbG,
      (rn (hrfG "pending_buf_size" (by decide))).trans r2, (hrfG "pending_buf" (by decide)).trans r3,
      hpoG, hpdG, (hrfG "sym_buf" (by decide)).trans r6, hsnG, (rn (hrfG "sym_end" (by decide))).trans r8,
      holG, hslG, h_mt, hbbG, hbviG, hbuiG, k1, k2, k3, k4, Nat.zero_le _, by omega, Int.le_refl _, by decide,
      fun _ => rfl, fun h' => absurd h' (by decide), fun h' => absurd h' (by decide),
      fun h' => absurd h' (by decide), hpbG, pb2, pb3, pb4, pb5,
      fun j hj => absurd hj (Nat.not_lt_zero _), fun j hj => absurd hj (Nat.not_lt_zero _)⟩
  · exact ⟨b_sld, b_sdd, b_sbld, g1, g2, g3,
      (rvGB _ 2904 _ rfl (by decide) (by rw [sizeofTy_ptr]; decide)).trans d1,
      (rvGB _ 2920 _ rfl (by decide) (by rw [sizeofTy_ptr]; decide)).trans d2,
      (rvGB _ 2928 _ rfl (by decide) (by rw [sizeofTy_ptr]; decide)).trans d3,
      (rvGB _ 2944 _ rfl (by decide) (by rw [sizeofTy_ptr]; decide)).trans d4,
      (rvGB _ 2952 _ rfl (by decide) (by rw [sizeofTy_ptr]; decide)).trans d5,
      (rvGB _ 2968 _ rfl (by decide) (by rw [sizeofTy_ptr]; decide)).trans d6⟩
  · intro level matches_ wsize hsize strstart insert hl hmt hws hhs hss hins
    rw [riG "level" (by decide)] at hl; rw [rnG "w_size" (by decide)] at hws
    rw [rnG "hash_size" (by decide)] at hhs; rw [rnG "strstart" (by decide)] at hss
    rw [rnG "insert" (by decide)] at hins
    have hmm := hmvT _ hmt
    have hlv : level = lvl0 := Option.some.inj (hl.symm.trans r_lvl0)
    subst hlv
    obtain ⟨_, _, _, mt0, _, _, _, _, _, _, r_mt0', _⟩ := pa.alloc.2.2.2.2.2.2.2.1
    have hmt0 := Option.some.inj (r_mt0'.symm.trans r_mt0)
    rcases hchain0 level _ wsize hsize strstart insert hl r_mt0 hws hhs hss hins with ⟨cc2, cc3⟩
    refine ⟨fun hcase => ValidPrevChain.congr_blocks hhead hprev (cc2 ?_),
      fun hcase => SlidOnceValid.congr_blocks hhead hprev (cc3 ?_)⟩
    · by_cases hl0 : level = 0
      · right; have := (hmvP.1 hl0); rcases hcase with h' | h'
        · exact absurd hl0 h'
        · omega
      · exact Or.inl hl0
    · refine ⟨hcase.1, ?_⟩; have := hmvP.1 hcase.1; omega
  · refine ⟨fun s b' hs hb' _ => ?_, fun _ s hs => ?_, ?_⟩
    · have := Option.some.inj (hb'.symm.trans hbviG); subst this; decide
    · have := Option.some.inj (hs.symm.trans hstatG); subst this
      rcases hst' with rfl | rfl <;> decide
    · intro ml' ma' lk lv sg lf bs' ss' ins' g1 g2 g3 _ _ _ _ _ _
      have e1 := Option.some.inj (g1.symm.trans h_ml)
      have e2 := Option.some.inj (g2.symm.trans h_ma)
      have e3 := Option.some.inj (g3.symm.trans h_la)
      subst e1 e2 e3
      exact ⟨fun h' => absurd h' (by decide), fun h' => absurd h' (by decide), fun h' => absurd h' (by decide)⟩
  · intro lv mt' hs' ws' ss' ins' g1 g2 g3 g4 g5 g6
    rw [riG "level" (by decide)] at g1; rw [rnG "hash_size" (by decide)] at g3
    rw [rnG "w_size" (by decide)] at g4; rw [rnG "strstart" (by decide)] at g5
    rw [rnG "insert" (by decide)] at g6
    have hmm := hmvT _ g2
    have hlv : lv = lvl0 := Option.some.inj (g1.symm.trans r_lvl0)
    subst hlv
    obtain ⟨hh1, hh2⟩ := hstrict.1 lv _ hs' ws' ss' ins' g1 r_mt0 g3 g4 g5 g6
    refine ⟨fun hcase i hi => ?_, fun hcase => (hh2 ?_).congr_blocks hhead hprev⟩
    · have hc' : lv ≠ 0 ∨ mt0 = 0 := by
        by_cases hl0 : lv = 0
        · right; have := (hmvP.1 hl0); rcases hcase with h' | h'
          · exact absurd hl0 h'
          · omega
        · exact Or.inl hl0
      obtain ⟨hv, hrv', hlt'⟩ := hh1 hc' i hi
      exact ⟨hv, by rw [readVal_eq_of_blocks_eq prog.tags hhead]; exact hrv', hlt'⟩
    · refine ⟨hcase.1, ?_⟩; have := hmvP.1 hcase.1; omega
  · intro lk lv lf bs' ss' g1 _ _ g4 g5
    have e1 := Option.some.inj (g1.symm.trans h_la)
    have e4 := Option.some.inj (g4.symm.trans h_bs)
    have e5 : ss' = ss := Option.some.inj (g5.symm.trans ((rnG "strstart" (by decide)).trans f5))
    subst e1 e4 e5
    exact ⟨fun _ => ⟨rfl, by omega⟩, fun _ => ⟨rfl, rfl⟩⟩

/-- Closed `deflateResetKeepSpec`. -/
noncomputable def deflateResetKeepSpec {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler) :
    FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) deflateTU_fn_deflateResetKeep
      (DeflateResetKeepLivePre prog gEnv m0 os0) (FrozenDeflateResetKeepLivePost prog gEnv m0 os0) :=
  deflateResetKeepSpecOfInv h userExt (rkInvObl_holds h)

/-- Closed `deflateResetSpec` (the `deflateReset` field of `FrozenDeflateExportSpecs`). -/
noncomputable def deflateResetSpec {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler) :
    FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) deflateTU_fn_deflateReset
      (DeflateResetLivePre prog gEnv m0 os0) (FrozenDeflateResetLivePost prog gEnv m0 os0) :=
  deflateResetSpecOfInv h userExt (rkInvObl_holds h)

end Zlib.Proof
