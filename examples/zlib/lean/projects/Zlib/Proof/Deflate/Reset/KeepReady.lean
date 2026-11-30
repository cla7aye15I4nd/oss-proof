import Zlib.Proof.Deflate.Reset.KeepTop

/-!
# `deflateResetKeep`: `DeflateLmInitReady` in the final memory (`Zlib.Proof.DeflateResetKeepReady`)
-/

namespace Zlib.Proof

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Deflate

set_option maxRecDepth 200000
set_option maxHeartbeats 1600000

theorem keep_readVal_dr {tags : TypeEnv} {m m' : Mem} {b : BlockId} {lo hi : Nat} {off : Int64} {n : Nat} {ty : CTy}
    (hk : KeepRange m m' b lo hi) (hb : (m.blocks b).isSome = true) (ho : off.toInt = (n : Int))
    (hlo : lo ≤ n) (hhi : n + sizeofTy tags ty ≤ hi) :
    Sem.readVal tags m' b off ty = Sem.readVal tags m b off ty := by
  obtain ⟨blk, hblk⟩ := Option.isSome_iff_exists.mp hb
  obtain ⟨blk', hb', hm, hby⟩ := hk blk hblk
  refine Zlib.Proof.TreesCore.readVal_eq_of_bytes_agree hblk hb' hm.1 hm.2.2.2.2 (fun i hi' => ?_)
  rw [ho, Int.toNat_natCast]; exact hby _ (by omega) (by omega)

theorem readIntField?_zero_of_nat_dr {tags : TypeEnv} {m : Mem} {p : Val} {st fld : String}
    (h : readNatField? tags m p st fld = some 0) : readIntField? tags m p st fld = some 0 := by
  unfold readNatField? at h; unfold readIntField?
  cases hr : readField? tags m p st fld with
  | none => rw [hr] at h; cases h
  | some x =>
    rw [hr] at h
    match x, h with
    | .int k bv, h =>
      simp only [bind, Option.bind] at h ⊢
      cases hk : k.signed
      · simp only [hk, Bool.not_false, ↓reduceIte, Option.some.injEq] at h
        have : bv = 0#k.bits := BitVec.eq_of_toNat_eq (by simpa using h)
        subst this; simp
      · simp only [hk, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
        split at h
        · simp only [Option.some.injEq] at h; congr 1; omega
        · cases h
    | .void, h | .undef, h | .ptr _ _, h | .null, h | .fnPtr _, h | .vaList _, h =>
      simp [bind, Option.bind] at h

def rkTrList : List String :=
  ["l_desc", "d_desc", "bl_desc", "bi_buf", "bi_valid", "bi_used", "dyn_ltree", "dyn_dtree", "bl_tree",
   "opt_len", "static_len", "sym_next", "matches"]

theorem rkTrList_sub : ∀ x ∈ rkTrList, x ∈ resetKeepWritten := by decide

theorem rkReadyObl_holds {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) : RKReadyObl prog gEnv m0 os0 := by
  intro m mc mA mB mG os sb soff dw v1 v2 v4 w1 w2 w4 w0 wv st mv ss F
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
  have hwrG : readIntField? prog.tags mG (.ptr dw.stBid 0) "internal_state" "wrap" = some wv :=
    (ri (hGA "wrap" (hn4 _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
      (by decide))).trans (pa.rk.sh.s2.readIntField?_i32 (fld := "wrap") rfl (by deflate_schema_field_tac)
        pa.vwrap (toInt_small_dr wv hwvlo hwvhi))
  refine ⟨hallocG, ⟨ad.toNat, hadG⟩, ?_, ?_, ?_,
    ⟨lb, pbs, 0, 0, 0, se, 0, 0, 0, 0, 0, pblk, hlbG, (rn (hrfG "pending_buf_size" (by decide))).trans r2,
      (hrfG "pending_buf" (by decide)).trans r3, ?_, ?_, (hrfG "sym_buf" (by decide)).trans r6, hsnG,
      (rn (hrfG "sym_end" (by decide))).trans r8, holG, hslG, hbbG, readIntField?_zero_of_nat_dr hbvG,
      readIntField?_zero_of_nat_dr hbuG, by omega, Int.le_refl _, by decide, Nat.zero_le _, fun _ => rfl,
      fun h' => absurd h' (by decide), fun h' => absurd h' (by decide), fun h' => absurd h' (by decide), hpbG,
      fun j hj => absurd hj (Nat.not_lt_zero _), fun j hj => absurd hj (Nat.not_lt_zero _)⟩,
    ⟨b_sld, b_sdd, b_sbld, g1, g2, g3,
      (rvGB _ 2904 _ rfl (by decide) (by rw [sizeofTy_ptr]; decide)).trans d1,
      (rvGB _ 2920 _ rfl (by decide) (by rw [sizeofTy_ptr]; decide)).trans d2,
      (rvGB _ 2928 _ rfl (by decide) (by rw [sizeofTy_ptr]; decide)).trans d3,
      (rvGB _ 2944 _ rfl (by decide) (by rw [sizeofTy_ptr]; decide)).trans d4,
      (rvGB _ 2952 _ rfl (by decide) (by rw [sizeofTy_ptr]; decide)).trans d5,
      (rvGB _ 2968 _ rfl (by decide) (by rw [sizeofTy_ptr]; decide)).trans d6⟩,
    symTreeInv_of_trInit_dr hlbG hsnG holG hslG hpbG hfreqLG hfreqDG hfreqBG⟩
  · intro _ s hs
    have := Option.some.inj (hs.symm.trans hstatG); subst this
    rcases hst' with rfl | rfl <;> decide
  · intro s bvv hs hbv _
    have := Option.some.inj (hbv.symm.trans (readIntField?_zero_of_nat_dr hbvG)); subst this; decide
  · intro w hw hneg
    have := Option.some.inj (hw.symm.trans hwrG); subst this
    exfalso; rw [pa.hwv] at hneg; split at hneg <;> omega
  · exact (hGA "pending_out" (hn4 _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
      (by decide)).trans (pa.rk.sh.s2.readField?_eq (fld := "pending_out") rfl (by deflate_schema_field_tac)
        pa.vals2.po)
  · exact (rn (hGA "pending" (hn4 _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
      (by decide))).trans (pa.rk.sh.s2.readNatField?_u64 (fld := "pending") rfl (by deflate_schema_field_tac)
        pa.vals2.pd rfl)

/-- `deflateResetKeepSpec`, given only the invariant-preservation obligation `RKInvObl`. -/
noncomputable def deflateResetKeepSpecOfInv {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler) (hi : RKInvObl prog gEnv m0 os0) :
    FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) deflateTU_fn_deflateResetKeep
      (DeflateResetKeepLivePre prog gEnv m0 os0) (FrozenDeflateResetKeepLivePost prog gEnv m0 os0) :=
  deflateResetKeepSpecOfObl h userExt (rkReadyObl_holds h) hi

/-- `deflateResetSpec`, given only the invariant-preservation obligation `RKInvObl`. -/
noncomputable def deflateResetSpecOfInv {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler) (hi : RKInvObl prog gEnv m0 os0) :
    FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) deflateTU_fn_deflateReset
      (DeflateResetLivePre prog gEnv m0 os0) (FrozenDeflateResetLivePost prog gEnv m0 os0) :=
  deflateResetSpecOfObl h userExt (rkReadyObl_holds h) hi

end Zlib.Proof
