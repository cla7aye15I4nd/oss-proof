import Zlib.Proof.Deflate.Reset.Basic

/-!
# `flush_pending`: the `len > 0` path (`FlushPendingPosObl`) and `flushPendingSpec`
(`Zlib.Proof.DeflateResetFlush`)
-/

namespace Zlib.Proof

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Deflate
open Zlib.Proof.TreesCore (localEffect_tighten_of_framePreserved localEffect_of_mem_ext
  deflateStateInv_congr_all stackSlotExt_deflateStateInv stackSlotExt_deflateStateInv_back
  stackSlotExt_drop_deflateStateInv FramePreserved.dropBlks_step StackPostPreserved.dropBlks_step
  cmpOrd_eq_true cmpOrd_eq_false)

set_option maxRecDepth 200000
set_option maxHeartbeats 800000

/-! ## 1. Two-struct symbolic heap (`z_stream_s` at `(sb, soff)`, `internal_state` at `(stBid, 0)`) -/

/-- `SymHeap2` plus byte-range framing of both structs: `z_stream_s` outside `[soff, soff+112)` and
`internal_state` outside `[32, 48)` (`pending_out`, `pending`). -/
structure FPH (tags : TypeEnv) (mI : Mem) (os : OSState) (m : Mem)
    (sb : BlockId) (soff : Int64) (stBid : BlockId)
    (v1 : FieldVals) (w1 : List String) (v2 : FieldVals) (w2 : List String) : Prop where
  sh : SymHeap2 tags mI os m os sb soff zStreamSchema v1 w1 stBid 0 internalStateSchema v2 w2
  p1 : PreservesOutsideRange mI m sb soff 112
  p2 : PreservesOutsideRange mI m stBid 32 16

theorem pres_of_memMut_dr {m m' : Mem} {b : BlockId} {lo hi : Nat} {off : Int64} {len : Nat}
    (hmut : MemMutRange m m' b lo hi) (hlo : off.toInt ≤ (lo : Int)) (hhi : (hi : Int) ≤ off.toInt + len) :
    PreservesOutsideRange m m' b off len := by
  refine ⟨fun blk hb => ?_, fun blk hb => ?_⟩
  · obtain ⟨blk', hb', hm, _⟩ := hmut.2.2 blk hb
    exact ⟨blk', hb', hm.1, hm.2.1, hm.2.2.1, hm.2.2.2.1, hm.2.2.2.2⟩
  · obtain ⟨blk', hb', _, hby⟩ := hmut.2.2 blk hb
    exact ⟨blk', hb', fun i hi' => hby i (by omega)⟩

theorem FPH.init {tags : TypeEnv} {m : Mem} {os : OSState} {sb : BlockId} {soff : Int64} {stBid : BlockId}
    {v1 v2 : FieldVals} (hne : sb ≠ stBid)
    (hs1 : StructAt tags m sb soff zStreamSchema true v1)
    (hs2 : StructAt tags m stBid 0 internalStateSchema true v2) :
    FPH tags m os m sb soff stBid v1 [] v2 [] :=
  ⟨SymHeap2.init hne hs1 hs2, PreservesOutsideRange.refl _ _ _ _, PreservesOutsideRange.refl _ _ _ _⟩

theorem FPH.other {tags : TypeEnv} {mI m : Mem} {os : OSState} {sb : BlockId} {soff : Int64} {stBid : BlockId}
    {v1 v2 : FieldVals} {w1 w2 : List String}
    (sh : FPH tags mI os m sb soff stBid v1 w1 v2 w2) {x : BlockId}
    (hx : (mI.blocks x).isSome = true) (h1 : x ≠ sb) (h2 : x ≠ stBid) :
    m.blocks x = mI.blocks x := by
  refine sh.sh.eff.2.2.1 x hx ?_ id id
  rintro ⟨r, hr, hrb⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl
  · exact h1 hrb.symm
  · exact h2 hrb.symm

theorem FPH.vc_compound1
    {prog : Prog} {cfg : PointerConfig} {op : AssignOp} {bop : BinOp}
    {s : SymState} {mv : List String} {mh : List (BlockId × Int64 × Nat)}
    {mI : Mem} {sb : BlockId} {addr soff : Int64} {stBid : BlockId}
    {v1 v2 : FieldVals} {w1 w2 : List String}
    {fd : FieldDesc} {fty : CTy} {oldV rval : Val} {rty : CTy}
    {K : Val → CTy → SymState → List String → List (BlockId × Int64 × Nat) → Prop}
    (sh : FPH prog.tags mI s.os s.mem sb soff stBid v1 w1 v2 w2) (fld : String)
    (hbop : Sem.assignOpToBin? op = some bop)
    (hf : zStreamSchema.field? fld = some fd) (htyeq : fd.ty = fty)
    (haddr : addr = Int64.ofInt (soff.toInt + fd.off))
    (hnc : fd.ty.isConst = false) (hv : v1 fld = some oldV)
    (hmh : ∀ p ∈ mh, p.1 ≠ sb ∨ p.2.1.toInt + (p.2.2 : Int) ≤ (Int64.ofInt (soff.toInt + fd.off)).toInt ∨
      (Int64.ofInt (soff.toInt + fd.off)).toInt + (fd.sz : Int) ≤ p.2.1.toInt)
    (hsoff : 0 ≤ soff.toInt) (hfd : fd.off + fd.sz ≤ 112)
    (hbin : vcBinary cfg prog.tags s.mem bop oldV fd.ty rval rty fun rawV _ =>
      vcCast s.mem fd.ty rawV fun cv _ =>
        ValScalarTyped fd.ty cv ∧
        ∀ m', FPH prog.tags mI s.os m' sb soff stBid (v1.set fld cv) (fld :: w1) v2 w2 →
          K cv fty { s with mem := m' } mv ((sb, Int64.ofInt (soff.toInt + fd.off), fd.sz) :: mh)) :
    vcAssignPlaceFinish prog cfg op s mv mh sb addr fty rval rty K := by
  subst htyeq
  refine sh.sh.s1.vc_compound_write_match_at hbop hf haddr hnc hv hmh ?_
  refine vcBinary_mono hbin (fun rawV _ hcast => ?_)
  exact vcCast_mono hcast (fun cv _ ⟨ht, hk⟩ => ⟨ht, fun m' _ hs' hmut =>
    hk m' ⟨sh.sh.step_writeField1 hf hs' hmut,
      sh.p1.trans (pres_of_memMut_dr hmut (by omega) (by omega)),
      sh.p2.trans (PreservesOutsideRange.of_blocks_eq (hmut.2.1 stBid sh.sh.hne.symm))⟩⟩)

theorem FPH.vc_compound2
    {prog : Prog} {cfg : PointerConfig} {op : AssignOp} {bop : BinOp}
    {s : SymState} {mv : List String} {mh : List (BlockId × Int64 × Nat)}
    {mI : Mem} {sb : BlockId} {addr soff : Int64} {stBid : BlockId}
    {v1 v2 : FieldVals} {w1 w2 : List String}
    {fd : FieldDesc} {fty : CTy} {oldV rval : Val} {rty : CTy}
    {K : Val → CTy → SymState → List String → List (BlockId × Int64 × Nat) → Prop}
    (sh : FPH prog.tags mI s.os s.mem sb soff stBid v1 w1 v2 w2) (fld : String)
    (hbop : Sem.assignOpToBin? op = some bop)
    (hf : internalStateSchema.field? fld = some fd) (htyeq : fd.ty = fty)
    (haddr : addr = Int64.ofInt ((0 : Int64).toInt + fd.off))
    (hnc : fd.ty.isConst = false) (hv : v2 fld = some oldV)
    (hmh : ∀ p ∈ mh, p.1 ≠ stBid ∨ p.2.1.toInt + (p.2.2 : Int) ≤ (Int64.ofInt ((0 : Int64).toInt + fd.off)).toInt ∨
      (Int64.ofInt ((0 : Int64).toInt + fd.off)).toInt + (fd.sz : Int) ≤ p.2.1.toInt)
    (hfd : 32 ≤ fd.off ∧ fd.off + fd.sz ≤ 48)
    (hbin : vcBinary cfg prog.tags s.mem bop oldV fd.ty rval rty fun rawV _ =>
      vcCast s.mem fd.ty rawV fun cv _ =>
        ValScalarTyped fd.ty cv ∧
        ∀ m', FPH prog.tags mI s.os m' sb soff stBid v1 w1 (v2.set fld cv) (fld :: w2) →
          K cv fty { s with mem := m' } mv ((stBid, Int64.ofInt ((0 : Int64).toInt + fd.off), fd.sz) :: mh)) :
    vcAssignPlaceFinish prog cfg op s mv mh stBid addr fty rval rty K := by
  subst htyeq
  refine sh.sh.s2.vc_compound_write_match_at hbop hf haddr hnc hv hmh ?_
  refine vcBinary_mono hbin (fun rawV _ hcast => ?_)
  exact vcCast_mono hcast (fun cv _ ⟨ht, hk⟩ => ⟨ht, fun m' _ hs' hmut =>
    hk m' ⟨sh.sh.step_writeField2 hf hs' hmut,
      sh.p1.trans (PreservesOutsideRange.of_blocks_eq (hmut.2.1 sb sh.sh.hne)),
      sh.p2.trans (pres_of_memMut_dr hmut
        (by rw [show (32 : Int64).toInt = 32 from rfl, show (0 : Int64).toInt = 0 from rfl]; omega)
        (by rw [show (32 : Int64).toInt = 32 from rfl, show (0 : Int64).toInt = 0 from rfl]; omega))⟩⟩)

theorem FPH.vc_eq2
    {prog : Prog} {cfg : PointerConfig}
    {s : SymState} {mv : List String} {mh : List (BlockId × Int64 × Nat)}
    {mI : Mem} {sb : BlockId} {addr soff : Int64} {stBid : BlockId}
    {v1 v2 : FieldVals} {w1 w2 : List String}
    {fd : FieldDesc} {fty : CTy} {rval cv : Val} {rty : CTy}
    {K : Val → CTy → SymState → List String → List (BlockId × Int64 × Nat) → Prop}
    (sh : FPH prog.tags mI s.os s.mem sb soff stBid v1 w1 v2 w2) (fld : String)
    (hf : internalStateSchema.field? fld = some fd) (htyeq : fd.ty = fty)
    (haddr : addr = Int64.ofInt ((0 : Int64).toInt + fd.off))
    (hnc : fd.ty.isConst = false)
    (hmh : ∀ p ∈ mh, p.1 ≠ stBid ∨ p.2.1.toInt + (p.2.2 : Int) ≤ (Int64.ofInt ((0 : Int64).toInt + fd.off)).toInt ∨
      (Int64.ofInt ((0 : Int64).toInt + fd.off)).toInt + (fd.sz : Int) ≤ p.2.1.toInt)
    (hfd : 32 ≤ fd.off ∧ fd.off + fd.sz ≤ 48)
    (hcast : vcPureCast? fd.ty rval = some cv) (ht : ValScalarTyped fd.ty cv)
    (hk : ∀ m', FPH prog.tags mI s.os m' sb soff stBid v1 w1 (v2.set fld cv) (fld :: w2) →
      K cv fty { s with mem := m' } mv ((stBid, Int64.ofInt ((0 : Int64).toInt + fd.off), fd.sz) :: mh)) :
    vcAssignPlaceFinish prog cfg .eq s mv mh stBid addr fty rval rty K := by
  subst htyeq
  refine sh.sh.s2.vc_write_match_at hf haddr hnc hmh ?_
  unfold vcCast; rw [hcast]
  exact ⟨ht, fun m' _ hs' hmut => hk m' ⟨sh.sh.step_writeField2 hf hs' hmut,
      sh.p1.trans (PreservesOutsideRange.of_blocks_eq (hmut.2.1 sb sh.sh.hne)),
      sh.p2.trans (pres_of_memMut_dr hmut
        (by rw [show (32 : Int64).toInt = 32 from rfl, show (0 : Int64).toInt = 0 from rfl]; omega)
        (by rw [show (32 : Int64).toInt = 32 from rfl, show (0 : Int64).toInt = 0 from rfl]; omega))⟩⟩

theorem FPH.readField1 {tags : TypeEnv} {mI m : Mem} {os : OSState} {sb : BlockId} {soff : Int64}
    {stBid : BlockId} {v1 v2 : FieldVals} {w1 w2 : List String} {fld : String}
    (sh : FPH tags mI os m sb soff stBid v1 w1 v2 w2)
    (hcomp : StructSchemaComplete tags zStreamSchema) (hnw : fld ∉ w1) :
    readField? tags m (.ptr sb soff) "z_stream_s" fld = readField? tags mI (.ptr sb soff) "z_stream_s" fld := by
  unfold readField?
  cases hfl : fieldLayout? tags (.structTy "z_stream_s") fld with
  | none => rfl
  | some p =>
    rcases p with ⟨foff, fty⟩
    simp only [bind, Option.bind]
    rw [sh.sh.readVal_unchanged1 hcomp hfl hnw]

theorem FPH.readField2 {tags : TypeEnv} {mI m : Mem} {os : OSState} {sb : BlockId} {soff : Int64}
    {stBid : BlockId} {v1 v2 : FieldVals} {w1 w2 : List String} {fld : String}
    (sh : FPH tags mI os m sb soff stBid v1 w1 v2 w2)
    (hcomp : StructSchemaComplete tags internalStateSchema) (hnw : fld ∉ w2) :
    readField? tags m (.ptr stBid 0) "internal_state" fld = readField? tags mI (.ptr stBid 0) "internal_state" fld := by
  unfold readField?
  cases hfl : fieldLayout? tags (.structTy "internal_state") fld with
  | none => rfl
  | some p =>
    rcases p with ⟨foff, fty⟩
    simp only [bind, Option.bind]
    rw [sh.sh.readVal_unchanged2 hcomp hfl hnw]

/-! ## 2. Arithmetic helpers -/

theorem i64_ofInt_natCast_dr (n : Nat) : Int64.ofInt (n : Int) = Int64.ofNat n := by
  change Int64.ofUInt64 ⟨BitVec.ofInt 64 (n : Int)⟩ = Int64.ofUInt64 ⟨BitVec.ofNat 64 n⟩
  rw [BitVec.ofInt_natCast]

theorem i64_ofNat_add_dr {a l : Nat} (h : a + l < 2 ^ 63) :
    Int64.ofInt ((Int64.ofNat a).toInt + (l : Int)) = Int64.ofNat (a + l) := by
  rw [int64_ofNat_toInt_dw (by omega), ← i64_ofInt_natCast_dr]; push_cast; rfl

theorem readable_roByteBuf_dr {m : Mem} {b : BlockId} {off : Int64} {len : Nat}
    (h : Readable m (.ptr b off) len) : ROByteBuf m b off.toInt.toNat (off.toInt.toNat + len) ∧ 0 ≤ off.toInt := by
  rcases h with ⟨_, _, blk, hp, hb, hin, hby⟩; cases hp
  obtain ⟨h0, hsz⟩ := inBounds_iff.mp hin
  refine ⟨⟨blk, hb, Nat.le_add_right _ _, hsz, fun i h1 h2 => ?_⟩, h0⟩
  obtain ⟨u, hu⟩ := hby (i - off.toInt.toNat) (by omega)
  rw [Nat.add_sub_of_le h1] at hu; exact ⟨u, hu⟩

theorem sub_u32_dr (a : Nat) (ha : a < 2 ^ IntKind.u32.bits) (x : BitVec 32) (hx : x.toNat ≤ a) :
    BitVec.ofInt 32 ((a : Int) % 4294967296) - x = BitVec.ofNat 32 (a - x.toNat) := by
  have h1 : a < 4294967296 := ha
  have : ((a : Int) % 4294967296) = (a : Int) := Int.emod_eq_of_lt (by omega) (by omega)
  rw [this, BitVec.ofInt_natCast]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  omega

theorem sub_u64_dr (a : Nat) (ha : a < 2 ^ 32) (x : BitVec 32) (hx : x.toNat ≤ a) :
    BitVec.ofInt 64 ((a : Int) % 18446744073709551616) - BitVec.setWidth 64 x = BitVec.ofNat 64 (a - x.toNat) := by
  have hxl : x.toNat < 4294967296 := x.isLt
  have : ((a : Int) % 18446744073709551616) = (a : Int) := Int.emod_eq_of_lt (by omega) (by omega)
  rw [this, BitVec.ofInt_natCast]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_setWidth]
  omega

theorem valIntNum_u64_rt_dr (n : Nat) (hn : n < 2 ^ 32) :
    valIntNum .u64 (BitVec.ofInt IntKind.u64.bits (valIntNum .u64 (BitVec.ofNat 64 n))) = (n : Int) := by
  show ((BitVec.ofInt 64 ((BitVec.ofNat 64 n).toNat : Int)).toNat : Int) = n
  rw [BitVec.ofInt_natCast, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  have : n < 18446744073709551616 := by omega
  rw [Nat.mod_eq_of_lt this, Nat.mod_eq_of_lt this]

theorem toNat_ofNat32_sub_dr {a l : Nat} (ha : a < 2 ^ IntKind.u32.bits) (hl : l ≤ a) :
    (BitVec.ofNat 32 (a - l)).toNat = a - l := by
  have : a < 4294967296 := ha
  rw [BitVec.toNat_ofNat]; omega

theorem toNat_ofNat64_sub_dr {a l : Nat} (ha : a < 2 ^ 32) (hl : l ≤ a) :
    (BitVec.ofNat 64 (a - l)).toNat = a - l := by
  rw [BitVec.toNat_ofNat]; omega

theorem lenBv_lt_dr (lenBv : BitVec 32) : lenBv.toNat < 2 ^ 32 := lenBv.isLt


theorem writable_advance_dr {m : Mem} {b : BlockId} {off : Int64} {len k : Nat}
    (hw : Writable m (.ptr b off) len) (hk : k ≤ len) :
    Writable m (.ptr b (Int64.ofInt (off.toInt + k))) (len - k) := by
  rcases hw with ⟨_, _, blk, hp, hb, hperm, hin⟩; cases hp
  obtain ⟨h0, hsz⟩ := inBounds_iff.mp hin
  have hlim := blk.sizeLt; rw [ptrDiffLimit_val] at hlim
  have hoff' : (Int64.ofInt (off.toInt + k)).toInt = off.toInt + k :=
    int64_ofInt_toInt (by omega) (by omega)
  exact ⟨b, _, blk, rfl, hb, hperm, inBounds_iff.mpr ⟨by rw [hoff']; omega, by rw [hoff']; omega⟩⟩

theorem inMut_sub_dr {mr1 mr2 : List (BlockId × Nat × Nat)} (h : ∀ r ∈ mr1, r ∈ mr2) {b : BlockId} {i : Nat} :
    InMutRanges mr1 b i → InMutRanges mr2 b i := fun ⟨r, hr, h1⟩ => ⟨r, h r hr, h1⟩

theorem touches_sub_dr {mr1 mr2 : List (BlockId × Nat × Nat)} (h : ∀ r ∈ mr1, r ∈ mr2) {b : BlockId} :
    TouchesBlock mr1 b → TouchesBlock mr2 b := fun ⟨r, hr, h1⟩ => ⟨r, h r hr, h1⟩

/-- Assemble `FrozenFlushPendingPost` for the `len > 0` path. -/
theorem flushPending_pos_post {prog : Prog} {gEnv : Env} {m0 m m1 m2 mF : Mem} {os0 os : OSState}
    {sb : BlockId} {soff : Int64} {dw : DeflateWitness} {L : Nat}
    {ob : BlockId} {ooff : Int64} {availOut pend pd1 bv bv' po1 poF : Nat} {mb0 : BlockId → Prop}
    {v1F v2F : FieldVals} {w1F w2F : List String}
    (h : InitLibzAllProps prog gEnv m0 os0)
    (hlib1 : LibGlobalsOk prog gEnv m0 os0 m1 os)
    (hinv : DeflateStateInv prog.tags gEnv m (.ptr sb soff) dw)
    (hinv1 : DeflateStateInv prog.tags gEnv m1 (.ptr sb soff) dw)
    (hsb' : sb ≠ dw.stBid ∧ sb ≠ dw.winBid ∧ sb ≠ dw.prevBid ∧ sb ≠ dw.headBid ∧ sb ≠ dw.pbufBid)
    (hob' : ob ≠ dw.stBid ∧ ob ≠ dw.winBid ∧ ob ≠ dw.prevBid ∧ ob ≠ dw.headBid ∧ ob ≠ dw.pbufBid)
    (hob_sb : ob ≠ sb)
    (hsb1 : m1.blocks sb = m.blocks sb) (hob1 : m1.blocks ob = m.blocks ob)
    (hobk : ∃ obk, m.blocks ob = some obk ∧ obk.perm = .rw)
    (hsrw : ∃ sblk, m.blocks sb = some sblk ∧ sblk.perm = .rw)
    (r_no : readField? prog.tags m (.ptr sb soff) "z_stream_s" "next_out" = some (.ptr ob ooff))
    (r_ao : readNatField? prog.tags m (.ptr sb soff) "z_stream_s" "avail_out" = some availOut)
    (hwr0 : Writable m (.ptr ob ooff) availOut)
    (hp0 : readNatField? prog.tags m (.ptr dw.stBid 0) "internal_state" "pending" = some pend)
    (hp1 : readNatField? prog.tags m1 (.ptr dw.stBid 0) "internal_state" "pending" = some pd1)
    (hbv0 : readNatField? prog.tags m (.ptr dw.stBid 0) "internal_state" "bi_valid" = some bv)
    (hbv1 : readNatField? prog.tags m1 (.ptr dw.stBid 0) "internal_state" "bi_valid" = some bv')
    (hbv_eq : bv' = (if bv = 16 then 0 else if 8 ≤ bv then bv - 8 else bv))
    (hp_eq : pd1 = pend + (if bv = 16 then 2 else if 8 ≤ bv then 1 else 0))
    (hbb_un : bv < 8 →
      readField? prog.tags m1 (.ptr dw.stBid 0) "internal_state" "bi_buf" =
        readField? prog.tags m (.ptr dw.stBid 0) "internal_state" "bi_buf")
    (hun1 : ∀ fld, fld ∉ (["bi_buf", "bi_valid", "pending"] : List String) →
      readField? prog.tags m1 (.ptr dw.stBid 0) "internal_state" fld =
        readField? prog.tags m (.ptr dw.stBid 0) "internal_state" fld)
    (hfp1 : FramePreserved m m1 (fun b => b = dw.stBid ∨ (8 ≤ bv ∧ b = dw.pbufBid)))
    (heff1 : LocalEffect m m1 os os [] mb0 (fun _ => False) (fun _ => False))
    (hbv'_lt : bv' < 8)
    (r4 : readField? prog.tags m1 (.ptr dw.stBid 0) "internal_state" "pending_out" =
      some (.ptr dw.pbufBid (Int64.ofNat po1)))
    (hpo_lt : po1 + pd1 < 2 ^ 63)
    (hlen : L = min pd1 availOut) (hlen_pos : 0 < L)
    (hmut_ob : MemMutRange m1 m2 ob ooff.toInt.toNat (ooff.toInt.toNat + L))
    (hread2 : Readable m2 (.ptr ob ooff) L)
    (hm2_sb : m2.blocks sb = m1.blocks sb) (hm2_st : m2.blocks dw.stBid = m1.blocks dw.stBid)
    (hother2 : ∀ x, x ≠ ob → m2.blocks x = m1.blocks x)
    (fphF : FPH prog.tags m2 os mF sb soff dw.stBid v1F w1F v2F w2F)
    (hw1 : ∀ x ∈ w1F, x = "next_out" ∨ x = "total_out" ∨ x = "avail_out")
    (hw2 : ∀ x ∈ w2F, x = "pending_out" ∨ x = "pending")
    (hno_F : readField? prog.tags mF (.ptr sb soff) "z_stream_s" "next_out" =
      some (.ptr ob (Int64.ofInt (ooff.toInt + L))))
    (hao_F : readNatField? prog.tags mF (.ptr sb soff) "z_stream_s" "avail_out" = some (availOut - L))
    (hto_F : ∃ t, readNatField? prog.tags mF (.ptr sb soff) "z_stream_s" "total_out" = some t)
    (hpd_F : readNatField? prog.tags mF (.ptr dw.stBid 0) "internal_state" "pending" = some (pd1 - L))
    (hpo_F : readField? prog.tags mF (.ptr dw.stBid 0) "internal_state" "pending_out" =
      some (.ptr dw.pbufBid (Int64.ofNat poF)))
    (hpoF0 : pd1 - L = 0 → poF = 0) (hpoF1 : pd1 - L ≠ 0 → poF = po1 + L) :
    FrozenFlushPendingPost prog gEnv m0 os0 m os [.ptr sb soff] .void mF os := by
  have hcomp_s := zStreamSchemaComplete_of_init h
  have hcomp_d := internalStateSchemaComplete_of_init h
  have hL_ao : L ≤ availOut := by rw [hlen]; exact Nat.min_le_right _ _
  have hL_pd : L ≤ pd1 := by rw [hlen]; exact Nat.min_le_left _ _
  have hst_pb : dw.stBid ≠ dw.pbufBid := Zlib.Proof.TreesCore.DeflateStateInvCore.stBid_ne_pbufBid hinv.1
  -- block-level frames
  have hFo : ∀ x, (m2.blocks x).isSome = true → x ≠ sb → x ≠ dw.stBid → mF.blocks x = m2.blocks x :=
    fun x hx h1 h2 => fphF.other hx h1 h2
  have hsome1 : ∀ x, (m1.blocks x).isSome = true → (m2.blocks x).isSome = true := by
    intro x hx
    by_cases hxo : x = ob
    · subst hxo; obtain ⟨blk, hb⟩ := Option.isSome_iff_exists.mp hx
      obtain ⟨blk', hb', _⟩ := hmut_ob.2.2 blk hb; simp [hb']
    · rw [hother2 x hxo]; exact hx
  have hown1 : ∀ x, x = dw.winBid ∨ x = dw.prevBid ∨ x = dw.headBid ∨ x = dw.pbufBid →
      mF.blocks x = m1.blocks x := by
    intro x hx
    have hxo : x ≠ ob := by rcases hx with rfl | rfl | rfl | rfl <;> intro e <;> simp_all
    have hxs : x ≠ sb := by rcases hx with rfl | rfl | rfl | rfl <;> intro e <;> simp_all
    have hxt : x ≠ dw.stBid := by
      have hnd : [dw.stBid, dw.winBid, dw.prevBid, dw.headBid, dw.pbufBid].Nodup := hinv.1.1
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd
      rcases hx with rfl | rfl | rfl | rfl <;> intro e
      · exact hnd.1.1 e.symm
      · exact hnd.1.2.1 e.symm
      · exact hnd.1.2.2.1 e.symm
      · exact hnd.1.2.2.2 e.symm
    obtain ⟨blk, hb, _⟩ := hinv1.1.owned_heap x (by
      rcases hx with rfl | rfl | rfl | rfl <;> simp [DeflateWitness.ownedList])
    exact (hFo x (hsome1 x (by simp [hb])) hxs hxt).trans (hother2 x hxo)
  have hchain1 : ∀ fld, fld ∉ w1F →
      readField? prog.tags mF (.ptr sb soff) "z_stream_s" fld = readField? prog.tags m (.ptr sb soff) "z_stream_s" fld :=
    fun fld hnw => (fphF.readField1 hcomp_s hnw).trans
      ((readField?_congr_block prog.tags hm2_sb).trans (readField?_congr_block prog.tags hsb1))
  have hchain1m1 : ∀ fld, fld ∉ w1F →
      readField? prog.tags mF (.ptr sb soff) "z_stream_s" fld = readField? prog.tags m1 (.ptr sb soff) "z_stream_s" fld :=
    fun fld hnw => (fphF.readField1 hcomp_s hnw).trans (readField?_congr_block prog.tags hm2_sb)
  have hchain2 : ∀ fld, fld ∉ w2F →
      readField? prog.tags mF (.ptr dw.stBid 0) "internal_state" fld =
        readField? prog.tags m1 (.ptr dw.stBid 0) "internal_state" fld :=
    fun fld hnw => (fphF.readField2 hcomp_d hnw).trans (readField?_congr_block prog.tags hm2_st)
  have hnw1 : ∀ fld, fld ≠ "next_out" → fld ≠ "total_out" → fld ≠ "avail_out" → fld ∉ w1F :=
    fun fld h1 h2 h3 hm => by rcases hw1 fld hm with e | e | e <;> contradiction
  have hnw2 : ∀ fld, fld ≠ "pending_out" → fld ≠ "pending" → fld ∉ w2F :=
    fun fld h1 h2 hm => by rcases hw2 fld hm with e | e <;> contradiction
  -- bi_valid in `m1`
  rcases hinv1.1.2.2.2.2.2.2.2.2.2.2.2.2.2.1 with ⟨lb, pbs, po1', pd1', sn, se, ol, sl, mt, bb_, bvx, bu, pblk,
      r1, r2, r3, r4', r5, r6, r7, r8, r9, r10, r11, r12, r13, r14,
      k1, k2, k3, k4, k5, k6, k7, k8, k9, k10, k11, k12, pb1, pb2, pb3, pb4, pb5, pb6, pb7⟩
  have hbvx : bvx.toNat = bv' :=
    Option.some.inj ((readNatField?_of_readIntField?_nonneg r13 k7).symm.trans hbv1)
  have hpo_eq : po1' = po1 := by
    rw [r4'] at r4
    have h0 := congrArg Int64.toInt (Val.ptr.inj (Option.some.inj r4)).2
    rw [int64_ofNat_toInt_dw (by omega), int64_ofNat_toInt_dw (by omega)] at h0
    omega
  subst hpo_eq
  have hpd_eq : pd1' = pd1 := Option.some.inj (r5.symm.trans hp1)
  subst hpd_eq
  -- invariant in `mF`
  have hinvF : DeflateStateInv prog.tags gEnv mF (.ptr sb soff) dw := by
    refine deflateStateInv_pending_frame (pOutOff' := poF) (pending' := pd1' - L) hinv1
      (hchain1m1 "state" (hnw1 _ (by decide) (by decide) (by decide)))
      (hchain1m1 "zalloc" (hnw1 _ (by decide) (by decide) (by decide)))
      (hchain1m1 "zfree" (hnw1 _ (by decide) (by decide) (by decide)))
      (hchain1m1 "opaque" (hnw1 _ (by decide) (by decide) (by decide)))
      (by unfold readNatField?; rw [hchain1m1 "adler" (hnw1 _ (by decide) (by decide) (by decide))])
      (hown1 _ (Or.inl rfl)) (hown1 _ (Or.inr (Or.inl rfl))) (hown1 _ (Or.inr (Or.inr (Or.inl rfl))))
      (hown1 _ (Or.inr (Or.inr (Or.inr rfl)))) ?_ ?_ ?_
      ⟨po1', pd1', bvx, r4', r5, r13, by omega, by omega, by omega, hpoF0,
        fun hne => by have := hpoF1 hne; omega⟩ hpo_F hpd_F
    · intro s0 hs0
      have hs0' : m2.blocks dw.stBid = some s0 := hm2_st.trans hs0
      obtain ⟨s1, hs1, e1, e2, e3, e4, _⟩ := fphF.p2.1 s0 hs0'
      exact ⟨s1, hs1, e1, e2, e3, e4⟩
    · intro fld hfld
      simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at hfld
      exact hchain2 fld (hnw2 fld hfld.2 hfld.1)
    · intro off ty h212 h5968
      obtain ⟨s0, hs0⟩ : ∃ s0, m2.blocks dw.stBid = some s0 := by
        obtain ⟨s0, hs0, _⟩ := hinv1.1.2.1; exact ⟨s0, hm2_st.trans hs0⟩
      have hofs : (Int64.ofNat off).toInt = (off : Int) := int64_ofNat_toInt_dw (by omega)
      rw [fphF.p2.readVal_outside prog.tags hs0 (by rw [hofs]; omega)
        (Or.inr (by rw [hofs, show (32 : Int64).toInt = 32 from rfl]; omega))]
      exact readVal_eq_of_blocks_eq prog.tags hm2_st _ _
  -- local effect `m → mF`
  have heffA := localEffect_tighten_of_framePreserved heff1 hfp1
  have heffB : LocalEffect m1 m2 os os [(ob, ooff.toInt.toNat, ooff.toInt.toNat + L)]
      (fun _ => False) (fun _ => False) (fun _ => False) :=
    LocalEffect.of_memMutRange hmut_ob (by
      obtain ⟨obk, hob, _⟩ := hobk; rw [hob1, hob]; rfl)
  let mrAll : List (BlockId × Nat × Nat) :=
    [(ob, ooff.toInt.toNat, ooff.toInt.toNat + L),
     (sb, soff.toInt.toNat, soff.toInt.toNat + zStreamSchema.size),
     (dw.stBid, (0 : Int64).toInt.toNat, (0 : Int64).toInt.toNat + internalStateSchema.size)]
  let S : BlockId → Prop := fun b => b = dw.stBid ∨ (8 ≤ bv ∧ b = dw.pbufBid)
  have heffAB : LocalEffect m m2 os os mrAll S (fun _ => False) (fun _ => False) :=
    LocalEffect.trans_noAlloc heffA heffB
      (fun _ _ h => False.elim (inMutRanges_nil _ _ h))
      (fun _ _ => inMut_sub_dr (by intro r hr; simp only [List.mem_singleton] at hr; subst hr; simp [mrAll]))
      (fun _ h => False.elim (touchesBlock_nil _ h))
      (fun _ => touches_sub_dr (by intro r hr; simp only [List.mem_singleton] at hr; subst hr; simp [mrAll]))
      (fun _ h => h) (fun _ h => False.elim h)
  have heffAll : LocalEffect m mF os os mrAll S (fun _ => False) (fun _ => False) :=
    LocalEffect.trans_noAlloc heffAB fphF.sh.eff
      (fun _ _ h => h)
      (fun _ _ => inMut_sub_dr (by intro r hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
                                   rcases hr with rfl | rfl <;> simp [mrAll]))
      (fun _ h => h)
      (fun _ => touches_sub_dr (by intro r hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
                                   rcases hr with rfl | rfl <;> simp [mrAll]))
      (fun _ h => h) (fun _ h => False.elim h)
  have htouch : ∀ b, (TouchesBlock mrAll b ∨ S b) →
      b = sb ∨ b = dw.stBid ∨ (8 ≤ bv ∧ b = dw.pbufBid) ∨ (min (pend + (if bv = 16 then 2 else if 8 ≤ bv then 1 else 0)) availOut > 0 ∧
        PtrBlock (.ptr ob ooff) = some b) := by
    intro b hb
    rcases hb with ⟨r, hr, hrb⟩ | hS
    · simp only [mrAll, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl <;> dsimp only at hrb <;> subst hrb
      · exact Or.inr (Or.inr (Or.inr ⟨by rw [← hp_eq, ← hlen]; exact hlen_pos, rfl⟩))
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
    · exact Or.inr (hS.elim Or.inl (fun h => Or.inr (Or.inl h)))
  have hlib_F : LibGlobalsOk prog gEnv m0 os0 mF os := by
    have heff1F : LocalEffect m1 mF os os mrAll (fun _ => False) (fun _ => False) (fun _ => False) :=
      LocalEffect.trans_noAlloc heffB fphF.sh.eff
        (fun _ _ => inMut_sub_dr (by intro r hr; simp only [List.mem_singleton] at hr; subst hr; simp [mrAll]))
        (fun _ _ => inMut_sub_dr (by intro r hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
                                     rcases hr with rfl | rfl <;> simp [mrAll]))
        (fun _ => touches_sub_dr (by intro r hr; simp only [List.mem_singleton] at hr; subst hr; simp [mrAll]))
        (fun _ => touches_sub_dr (by intro r hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
                                     rcases hr with rfl | rfl <;> simp [mrAll]))
        (fun _ h => h) (fun _ h => h)
    refine LocalEffect.to_libGlobalsOk hlib1 heff1F (fun x hm0x hne => ⟨?_, id, id⟩)
    rintro ⟨r, hr, hrx⟩
    obtain ⟨blk0, hblk0⟩ := Option.isSome_iff_exists.mp hm0x
    have hro0 := hlib1.2.1.1 x blk0 hblk0 hne
    have hm_x := (hlib1.2.2.roGlobals x hm0x hne).trans hblk0
    simp only [mrAll, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl <;> dsimp only at hrx <;> subst hrx
    · obtain ⟨obk, hob, hop⟩ := hobk; rw [hob1, hob] at hm_x; cases hm_x; rw [hop] at hro0; cases hro0.1
    · obtain ⟨sblk, hsb0, hsp⟩ := hsrw; rw [hsb1, hsb0] at hm_x; cases hm_x; rw [hsp] at hro0; cases hro0.1
    · obtain ⟨s0, hs0, _, hsp, _⟩ := hinv1.1.2.1; rw [hs0] at hm_x; cases hm_x; rw [hsp] at hro0; cases hro0.1
  have hlenE : min (pend + (if bv = 16 then 2 else if 8 ≤ bv then 1 else 0)) availOut = L := by
    rw [← hp_eq, ← hlen]
  have hob_F : mF.blocks ob = m2.blocks ob := by
    obtain ⟨blk2, hb2, _⟩ : ∃ blk2, m2.blocks ob = some blk2 ∧ True := by
      rcases hread2 with ⟨_, _, blk2, hp, hb2, _⟩; cases hp; exact ⟨blk2, hb2, trivial⟩
    exact hFo ob (by simp [hb2]) hob_sb hob'.1
  have herrK : ErrnoReadable m os → ErrnoReadable mF os := by
    intro h0
    obtain ⟨eblk, heb, _, _, _, hek⟩ := hlib1.2.2.errnoValid
    have hne_st : os.errnoBlk ≠ dw.stBid := fun he => by
      obtain ⟨b0, hb0, hk0, _⟩ := hinv1.1.2.1
      rw [← he, heb] at hb0; cases hb0; rw [hek] at hk0; cases hk0
    have hne_pb : os.errnoBlk ≠ dw.pbufBid := fun he => by
      obtain ⟨b0, hb0, hk0, _⟩ := hinv1.1.owned_heap dw.pbufBid (by simp [DeflateWitness.ownedList])
      rw [← he, heb] at hb0; cases hb0; rw [hek] at hk0; cases hk0
    have hne_sb : os.errnoBlk ≠ sb := fun he => by
      obtain ⟨sblk, hsF, _, hin, _⟩ := fphF.sh.s1.cell
      obtain ⟨eF, hebF, heszF, _⟩ := hlib_F.2.2.errnoValid
      rw [← he, hebF] at hsF; cases hsF
      have h1 := inBounds_iff.mp hin
      have h112 : zStreamSchema.size = 112 := rfl
      omega
    have hs0 : (m.blocks os.errnoBlk).isSome = true := by obtain ⟨b, hb, _⟩ := h0; rw [hb]; rfl
    have h1 : ErrnoReadable m1 os :=
      h0.congr (hfp1.1 _ hs0 (fun hA => hA.elim hne_st (fun h => hne_pb h.2)))
    have h2 : ErrnoReadable m2 os := h1.step_range hother2
      (fun blk hb => let ⟨b', hb', _, hby⟩ := hmut_ob.2.2 blk hb; ⟨b', hb', hby⟩)
      (fun _ => BytesConcAt.of_readable hread2)
    have hs2 : (m2.blocks os.errnoBlk).isSome = true := by obtain ⟨b, hb, _⟩ := h2; rw [hb]; rfl
    exact h2.congr (hFo _ hs2 hne_sb hne_st)
  refine ⟨⟨rfl, rfl, hlib_F, .ptr sb soff, sb, soff, dw, .ptr ob ooff, .ptr ob (Int64.ofInt (ooff.toInt + L)),
    availOut, availOut - L, pend, pd1' - L, bv, bv', rfl, rfl, hinv, hinvF, ?_, ?_, ?_,
    r_no, r_ao, hno_F, hao_F, hp0, hpd_F, hbv0,
    (by unfold readNatField?; rw [hchain2 "bi_valid" (hnw2 _ (by decide) (by decide))]; exact hbv1),
    hbv_eq,
    fun hlt => (hchain2 "bi_buf" (hnw2 _ (by decide) (by decide))).trans (hbb_un hlt), ?_⟩,
    sb, soff, dw, .ptr ob ooff, availOut, pend, bv, mrAll, S, rfl, hinv, r_no, r_ao, hp0, hbv0, heffAll, ?_, herrK⟩
  · rintro ⟨⟨ti, hti⟩, _, ⟨ad, had⟩, ⟨dt, hdt⟩⟩
    refine ⟨⟨ti, ?_⟩, hto_F, ⟨ad, ?_⟩, ⟨dt, ?_⟩⟩
    · unfold readNatField? at hti ⊢; rw [hchain1 "total_in" (hnw1 _ (by decide) (by decide) (by decide))]; exact hti
    · unfold readNatField? at had ⊢; rw [hchain1 "adler" (hnw1 _ (by decide) (by decide) (by decide))]; exact had
    · unfold readIntField? at hdt ⊢; rw [hchain1 "data_type" (hnw1 _ (by decide) (by decide) (by decide))]; exact hdt
  · intro fld hfld
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hfld
    refine hchain1 fld (hnw1 fld ?_ ?_ ?_) <;> rcases hfld with rfl | rfl | rfl | rfl | rfl <;> decide
  · intro fld hfld
    have hn : fld ≠ "pending" ∧ fld ≠ "pending_out" ∧ fld ≠ "bi_buf" ∧ fld ≠ "bi_valid" := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hfld; exact hfld
    refine (hchain2 fld (hnw2 fld hn.2.1 hn.1)).trans (hun1 fld ?_)
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]; exact ⟨hn.2.2.1, hn.2.2.2, hn.1⟩
  · dsimp only
    rw [hlenE]
    refine ⟨rfl, by rw [hp_eq], fun hz => by rw [hpo_F, hpoF0 hz]; rfl, fun hz => absurd hz (by omega),
      fun _ => ⟨ob, ooff, rfl, rfl, ?_, ?_, ?_⟩, ?_, ?_, ?_, LocalEffect.to_noHeapLeak heffAll (fun _ h => h.elim)⟩
    · rcases hread2 with ⟨_, _, blk2, hp, hb2, hin2, hby2⟩; cases hp
      exact ⟨ob, ooff, blk2, rfl, hob_F.trans hb2, hin2, hby2⟩
    · have hoff0 : 0 ≤ ooff.toInt := by
        rcases hwr0 with ⟨_, _, _, hp, _, _, hin⟩; cases hp; exact (inBounds_iff.mp hin).1
      exact ((PreservesOutsideRange.of_blocks_eq hob1).trans
        (pres_of_memMut_dr hmut_ob (by omega) (by omega))).trans (PreservesOutsideRange.of_blocks_eq hob_F)
    · by_cases hz : availOut - L = 0
      · exact Or.inl hz
      · right
        have hw := writable_advance_dr hwr0 hL_ao
        rcases hw with ⟨_, _, blk, hp, hb, hperm, hin⟩; cases hp
        obtain ⟨blkF, hbF, hmeta, _⟩ : ∃ blkF, mF.blocks ob = some blkF ∧ BlockMetaEq blk blkF ∧ True := by
          have hbm1 : m1.blocks ob = some blk := hob1.trans hb
          obtain ⟨blk2, hb2, hm2, _⟩ := hmut_ob.2.2 blk hbm1
          exact ⟨blk2, hob_F.trans hb2, hm2, trivial⟩
        refine ⟨ob, _, blkF, rfl, hbF, hmeta.2.2.1.trans hperm, ?_⟩
        rw [inBounds_iff] at hin ⊢; rw [hmeta.1]; exact hin
    · exact ((PreservesOutsideRange.of_blocks_eq hsb1).trans
        (PreservesOutsideRange.of_blocks_eq hm2_sb)).trans fphF.p1
    · refine LocalEffect.to_framePreserved heffAll (fun b _ hna => ?_) (fun _ _ _ => id)
      refine ⟨fun ht => hna ?_, fun hs => hna ?_, id⟩
      · rcases htouch b (Or.inl ht) with h | h | h | ⟨_, hp⟩
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr (Or.inl h))
        · exact Or.inr (Or.inr (Or.inr ⟨by rw [← hlenE] at hlen_pos; omega, hp⟩))
      · rcases hs with h | h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr (Or.inl h))
    · refine ⟨heffAll.1, fun b blk hb hk => ?_⟩
      by_cases hT : TouchesBlock mrAll b ∨ S b
      · obtain ⟨blk', hb', hmeta, _⟩ := heffAll.2.2.2.1 b blk hb hT id
        refine ⟨fun hn => ?_, blk', hb', hmeta.2.2.2.1.trans hk⟩
        exfalso
        rcases htouch b hT with h | h | h | ⟨_, hp⟩
        · exact hn (Or.inl h)
        · subst h; obtain ⟨s0, hs0, hk0, _⟩ := hinv.1.2.1; rw [hs0] at hb; cases hb; rw [hk] at hk0; cases hk0
        · rcases h with ⟨_, rfl⟩
          obtain ⟨p0, hp0', hk0, _⟩ := hinv.1.owned_heap dw.pbufBid (by simp [DeflateWitness.ownedList])
          rw [hp0'] at hb; cases hb; rw [hk] at hk0; cases hk0
        · exact hn (Or.inr ⟨by rw [← hlenE] at hlen_pos; omega, hp⟩)
      · have := heffAll.2.2.1 b (by simp [hb]) (fun h => hT (Or.inl h)) (fun h => hT (Or.inr h)) id
        exact ⟨fun _ => this.trans hb, blk, this.trans hb, hk⟩
  · try dsimp only
    intro b hb
    rcases htouch b hb with h | h | h | ⟨_, hp⟩
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr ⟨by omega, hp⟩))

/-! ## 3. VC for the `len > 0` path -/

local macro "rd_arrow " hs:term " , " hv:term : tactic => `(tactic| (
  apply sh1_vcExprR_arrow $hs
  focus reg_lookup_tac
  focus decide
  focus str_not_mem_tac
  focus rfl
  focus rfl
  focus deflate_schema_field_tac
  focus decide
  focus (intro _p _hp; cases _hp)
  focus exact $hv))

local macro "wr_arrow " hs:term : tactic => `(tactic| (
  apply sh1_vcExprDiscard_assign_arrow $hs
  focus reg_lookup_tac
  focus decide
  focus str_not_mem_tac
  focus rfl
  focus rfl
  focus deflate_schema_field_tac
  focus decide))

local macro "rd_len" : tactic => `(tactic| (
  unfold vcExprR
  simp only [RegEnv.lookup_cons, string_beq_eq_decide, String.reduceEq,
     decide_true, decide_false, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte]
  dsimp only [isScalarPlaceTy, CTy.unqual, CTy.decay]
  refine ⟨rfl, by decide, Val.noConfusion, ?_⟩))

theorem flushPendingPosObl_holds {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler) :
    FlushPendingPosObl h userExt := by
  intro m m1 os sb soff dw lenBv k nextOut availOut pend pend' bv bv' to0 mb0 vals1 vals2
    hlib1 hinv hinv1 hsb hsb1 r_no r_ao r_to hout_or hp0 hp1 hbv0 hbv1 hbv_eq hp_eq hbb_un hun1
    hfp1 hspp1 hnhl1 heff1 hs1 hd1 hv1_no hv1_ao hv1_to hv2_pd hao_lt hpend'_lt hbv'_lt hlen hlen_pos hk_norm
  have hok_d := internalStateLayoutOK_of_init h
  have hL_ao : lenBv.toNat ≤ availOut := by rw [hlen]; exact Nat.min_le_right _ _
  have hL_pd : lenBv.toNat ≤ pend' := by rw [hlen]; exact Nat.min_le_left _ _
  obtain ⟨hwr, hdisj⟩ := hout_or.resolve_left (by omega)
  obtain ⟨ob, ooff, obk, rfl, hobk, hoperm, hoin⟩ := hwr
  have hob_not := hdisj ob rfl
  simp only [DeflateWitness.ownedList, List.mem_cons, List.not_mem_nil, or_false, not_or] at hob_not
  obtain ⟨⟨hob_st, hob_win, hob_prev, hob_head, hob_pb⟩, hob_sb⟩ := hob_not
  have hsb' : sb ≠ dw.stBid ∧ sb ≠ dw.winBid ∧ sb ≠ dw.prevBid ∧ sb ≠ dw.headBid ∧ sb ≠ dw.pbufBid := by
    simp only [DeflateWitness.ownedList, List.mem_cons, List.not_mem_nil, or_false, not_or] at hsb
    exact hsb
  have hob1 : m1.blocks ob = m.blocks ob :=
    hfp1.1 ob (by simp [hobk]) (fun hc => hc.elim hob_st (fun h' => hob_pb h'.2))
  rcases hinv1.1.2.2.2.2.2.2.2.2.2.2.2.2.2.1 with ⟨lb, pbs, po1, pd1, sn, se, ol, sl, mt, bb_, bvx, bu, pblk,
      r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14,
      k1, k2, k3, k4, k5, k6, k7, k8, k9, k10, k11, k12, pb1, pb2, pb3, pb4, pb5, pb6, pb7⟩
  have hpd1 : pd1 = pend' := Option.some.inj (r5.symm.trans hp1)
  subst hpd1
  have hpo_lt : po1 + pd1 < 2 ^ 63 := by omega
  have hpo_toInt : (Int64.ofNat po1).toInt = (po1 : Int) := int64_ofNat_toInt_dw (by omega)
  have hread_src : Readable m1 (.ptr dw.pbufBid (Int64.ofNat po1)) pd1 :=
    ⟨dw.pbufBid, _, pblk, rfl, pb1, inBounds_iff.mpr ⟨by rw [hpo_toInt]; omega,
      by rw [hpo_toInt, Int.toNat_natCast]; omega⟩,
      fun i hi => by rw [hpo_toInt, Int.toNat_natCast]; exact pb6 i hi⟩
  have hwrit_dst : Writable m1 (.ptr ob ooff) lenBv.toNat :=
    ⟨ob, ooff, obk, rfl, hob1.trans hobk, hoperm, inBounds_mono hoin hL_ao⟩
  have hsoff0 : 0 ≤ soff.toInt := by
    obtain ⟨_, _, _, hin, _⟩ := hs1.cell; exact (inBounds_iff.mp hin).1
  have hsrw : ∃ sblk, m.blocks sb = some sblk ∧ sblk.perm = .rw := by
    obtain ⟨blk, hb, hrw, _, _⟩ := hs1.cell; exact ⟨blk, hsb1.symm.trans hb, hrw rfl⟩
  have hpo_rv := readVal_of_readField?_schema hok_d rfl (by deflate_schema_field_tac) r4
  have hpb_rv := readVal_of_readField?_schema hok_d rfl (by deflate_schema_field_tac) r3
  have hd1' := (hd1.withField (fld := "pending_out") (by deflate_schema_field_tac) (by exact hpo_rv)).withField
    (fld := "pending_buf") (by deflate_schema_field_tac) (by exact hpb_rv)
  let fmemcpy := memcpySpec (cfg := zlibPointerConfig) h.prog_fns_memcpy (zlibExt_memcpy_iff_dw userExt)
  have hsym_tb : (Zlib.Proof.TreesCore.trFlushBitsSpec' h userExt).spec.sym = "_tr_flush_bits" :=
    (Zlib.Proof.TreesCore.trFlushBitsSpec' h userExt).sym_eq
  have hctr_mc : (flushPendingSpecs h userExt).toContracts "memcpy" = some fmemcpy.toCallContract := by
    dsimp only [flushPendingSpecs]
    rw [SpecEnv.toContracts_apply, Zlib.Proof.SpecEnv.insert_ne _ _ (by rw [hsym_tb]; decide)]
    change Option.map CallSpec.toCallContract (Zlib.Proof.SpecEnv.insert _ fmemcpy fmemcpy.sym) = _
    rw [Zlib.Proof.SpecEnv.insert_self]; rfl
  let n64 : BitVec 64 := BitVec.ofNat 64 lenBv.toNat
  have hn64_nat : n64.toNat = lenBv.toNat := by
    show (BitVec.ofNat 64 lenBv.toNat).toNat = lenBv.toNat
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (lenBv_lt_dr lenBv) (by decide))
  obtain ⟨bytes, bblk1, hbb1, _, hin_b1, hrd_mc, hlen_bytes, hconcr_bytes, hmc_pre⟩ :=
    memcpy_pre_of_readable_writable (os := os) hread_src hL_pd hwrit_dst (fun e => hob_pb e.symm) hn64_nat
  -- `memcpy(strm->next_out, s->pending_out, len);`
  dsimp only [flushPendingRegs]
  rw [flushPendingTail, vcStmtListGen_cons_mk, vcStmtGen_expr_mk]
  unfold vcExprDiscard; rw [vcExprR_call_mk]
  refine vcExprR_var_fnProto h.base (by reg_lookup_tac) rfl memcpy_not_global memcpy_not_enum h.prog_fnProtos_memcpy ?_
  dsimp only [CTy.unqual]; rw [hctr_mc]; dsimp only [CallSpec.toCallContract]
  refine ⟨rfl, rfl, rfl, rfl, ?_⟩
  unfold vcCallArgs
  rd_arrow hs1 , hv1_no
  unfold vcCallArgs
  rd_arrow hd1' , (by rw [fieldVals_set_ne_dw _ _ (by str_ne_tac)]; exact FieldVals.set_self _ _ _)
  unfold vcCallArgs vcExprR
  simp only [RegEnv.lookup_cons, string_beq_eq_decide, String.reduceEq, decide_false,
    beq_self_eq_true, Bool.false_eq_true, ↓reduceIte]
  dsimp only [isScalarPlaceTy, CTy.unqual, CTy.decay]
  refine ⟨rfl, by decide, Val.noConfusion, ?_⟩
  unfold vcCallArgs
  dsimp only [List.nil_append, List.cons_append, CTy.decay, symState_mem_mk, symState_os_mk]
  have hco_mc : Sem.coerceCallArgs m1 fmemcpy.paramTys fmemcpy.variadic
      [(.ptr ob ooff, .ptr (.typedef "Bytef" (.typedef "Byte" (.int .u8)))),
       (.ptr dw.pbufBid (Int64.ofNat po1), .ptr (.typedef "Bytef" (.typedef "Byte" (.int .u8)))),
       (.int .u32 lenBv, .int .u32)] =
      some [.ptr ob ooff, .ptr dw.pbufBid (Int64.ofNat po1), .int .u64 n64] := by
    have hp_m : fmemcpy.paramTys = [.ptr .void, .ptr (.const_ .void), .int .u64] := rfl
    have hv_m : fmemcpy.variadic = false := rfl
    rw [hp_m, hv_m]
    have h64_r : BitVec.setWidth 64 lenBv = n64 := by
      apply BitVec.eq_of_toNat_eq
      show (BitVec.setWidth 64 lenBv).toNat = n64.toNat
      rw [BitVec.toNat_setWidth, hn64_nat]
      exact Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (lenBv_lt_dr lenBv) (by decide))
    simp [Sem.coerceCallArgs, Sem.castVal, CTy.unqual, CTy.isVoid, CTy.intKind?,
      Sem.ofIntCast, IntKind.signed]
    exact congrArg (Val.int IntKind.u64) h64_r
  rw [hco_mc]; dsimp only; refine ⟨hmc_pre, ?_⟩
  rintro rv_mc m2 os2 ⟨bd', bs', od', os_', n', hargs_mc, _, hos2, hnext2, hother2, hwr2⟩
  subst os2
  injection hargs_mc with e0 t1; injection e0 with e_bd e_od
  injection t1 with e1 t2; injection e1 with e_bs e_os
  injection t2 with e2 _; have e_n := eq_of_heq (Val.int.inj e2).2
  subst bd' od' bs' os_' n'
  obtain ⟨bblk2, hbb2, hwa2⟩ := hwr2 bblk1 bytes hbb1 hrd_mc
  obtain ⟨hmut_ob, hread_dst2, _⟩ := memcpy_post_facts hlen_bytes hconcr_bytes hbb1 hin_b1 hnext2 hother2 hbb2 hwa2
  have hm2_sb : m2.blocks sb = m1.blocks sb := hother2 sb (fun e => hob_sb e.symm)
  have hm2_st : m2.blocks dw.stBid = m1.blocks dw.stBid := hother2 dw.stBid (fun e => hob_st e.symm)
  have hm2_pb : m2.blocks dw.pbufBid = m1.blocks dw.pbufBid := hother2 dw.pbufBid (fun e => hob_pb e.symm)
  have fph0 := FPH.init (os := os) (fun e => hsb'.1 e) (hs1.of_blocks_eq hm2_sb) (hd1'.of_blocks_eq hm2_st)
  -- `strm->next_out += len;`
  rw [vcStmtListGen_cons_mk, vcStmtGen_expr_mk]
  wr_arrow fph0.sh.s1
  rd_len
  obtain ⟨hro_dst, hooff0⟩ := readable_roByteBuf_dr hread_dst2
  have hadd_no : Sem.evalPtrAdd zlibPointerConfig prog.tags m2 (.ptr ob ooff)
      (.typedef "Bytef" (.typedef "Byte" (.int .u8))) ((@BitVec.toNat IntKind.u32.bits lenBv : Nat) : Int) =
      some (.ptr ob (Int64.ofInt (ooff.toInt + lenBv.toNat))) :=
    hro_dst.evalPtrAdd_nat (Int.toNat_of_nonneg hooff0).symm (Nat.le_refl _) rfl
  apply FPH.vc_compound1 (s := { regs := _, stack := _, mem := m2, os := os }) (mv := []) (mh := []) fph0 "next_out"
  focus rfl
  focus deflate_schema_field_tac
  focus rfl
  focus rfl
  focus decide
  focus exact hv1_no
  focus (intro _ hp; cases hp)
  focus exact hsoff0
  focus decide
  unfold vcBinary Sem.applyBinary
  simp only [CTy.isPtr, CTy.unqual, isFnCTy, Sem.valAsInt?, IntKind.signed,
    Bool.or_false, Bool.and_false, Bool.false_eq_true, ↓reduceIte,
    show (BinOp.add == BinOp.eq) = false from rfl, show (BinOp.add == BinOp.ne) = false from rfl,
    hadd_no, Option.map]
  refine vcCast_of_pure (rv := .ptr ob (Int64.ofInt (ooff.toInt + lenBv.toNat))) rfl ?_
  refine ⟨by simp only [ValScalarTyped, CTy.unqual]; exact Or.inr ⟨ob, _, rfl⟩, fun m3 fph3 => ?_⟩
  -- `s->pending_out += len;`
  have hm3_pb : m3.blocks dw.pbufBid = m1.blocks dw.pbufBid :=
    (fph3.other (by rw [hm2_pb, pb1]; rfl) (fun e => hsb'.2.2.2.2 e.symm)
      (fun e => (Zlib.Proof.TreesCore.DeflateStateInvCore.stBid_ne_pbufBid hinv1.1) e.symm)).trans hm2_pb
  obtain ⟨hro_src, _⟩ := readable_roByteBuf_dr hread_src
  have hadd_po : Sem.evalPtrAdd zlibPointerConfig prog.tags m3 (.ptr dw.pbufBid (Int64.ofNat po1))
      (.typedef "Bytef" (.typedef "Byte" (.int .u8))) ((@BitVec.toNat IntKind.u32.bits lenBv : Nat) : Int) =
      some (.ptr dw.pbufBid (Int64.ofNat (po1 + lenBv.toNat))) := by
    have hL' : @BitVec.toNat IntKind.u32.bits lenBv ≤ pd1 := hL_pd
    rw [(hro_src.blocks_eq hm3_pb).evalPtrAdd_nat (pos := po1) (by rw [hpo_toInt]) (by omega) rfl,
      i64_ofNat_add_dr (by omega)]
    try rfl
  rw [vcStmtListGen_cons_mk, vcStmtGen_expr_mk]
  wr_arrow fph3.sh.s2
  rd_len
  apply FPH.vc_compound2 (s := { regs := _, stack := _, mem := m3, os := os }) (mv := []) (mh := []) fph3 "pending_out"
  focus rfl
  focus deflate_schema_field_tac
  focus rfl
  focus rfl
  focus decide
  focus exact (by vc_field_vals_tac)
  focus (intro _ hp; cases hp)
  focus decide
  unfold vcBinary Sem.applyBinary
  simp only [CTy.isPtr, CTy.unqual, isFnCTy, Sem.valAsInt?, IntKind.signed,
    Bool.or_false, Bool.and_false, Bool.false_eq_true, ↓reduceIte,
    show (BinOp.add == BinOp.eq) = false from rfl, show (BinOp.add == BinOp.ne) = false from rfl,
    hadd_po, Option.map]
  refine vcCast_of_pure (rv := .ptr dw.pbufBid (Int64.ofNat (po1 + lenBv.toNat))) rfl ?_
  refine ⟨by simp only [ValScalarTyped, CTy.unqual]; exact Or.inr ⟨_, _, rfl⟩, fun m4 fph4 => ?_⟩
  -- `strm->total_out += len;`
  rw [vcStmtListGen_cons_mk, vcStmtGen_expr_mk]
  wr_arrow fph4.sh.s1
  rd_len
  apply FPH.vc_compound1 (s := { regs := _, stack := _, mem := m4, os := os }) (mv := []) (mh := []) fph4 "total_out"
  focus rfl
  focus deflate_schema_field_tac
  focus rfl
  focus rfl
  focus decide
  focus exact (by rw [fieldVals_set_ne_dw _ _ (by str_ne_tac)]; exact hv1_to)
  focus (intro _ hp; cases hp)
  focus exact hsoff0
  focus decide
  unfold vcBinary vcIntBinOp
  dsimp only [CTy.intKind?, CTy.unqual]
  rw [show IntKind.u64.usualArith .u32 = .u64 from rfl]
  simp only [IntKind.signed, Bool.false_eq_true]
  refine ⟨fun h => h.elim, ?_⟩
  refine vcCast_of_pure rfl ?_
  refine ⟨by simp only [ValScalarTyped, CTy.unqual]; exact ⟨_, rfl⟩, fun m5 fph5 => ?_⟩
  -- `strm->avail_out -= len;`
  rw [vcStmtListGen_cons_mk, vcStmtGen_expr_mk]
  wr_arrow fph5.sh.s1
  rd_len
  apply FPH.vc_compound1 (s := { regs := _, stack := _, mem := m5, os := os }) (mv := []) (mh := []) fph5 "avail_out"
  focus rfl
  focus deflate_schema_field_tac
  focus rfl
  focus rfl
  focus decide
  focus (rw [fieldVals_set_ne_dw _ _ (by str_ne_tac), fieldVals_set_ne_dw _ _ (by str_ne_tac)]; exact hv1_ao)
  focus (intro _ hp; cases hp)
  focus exact hsoff0
  focus decide
  unfold vcBinary vcIntBinOp
  dsimp only [CTy.intKind?, CTy.unqual]
  rw [show IntKind.u32.usualArith .u32 = .u32 from rfl]
  simp only [IntKind.signed, Bool.false_eq_true]
  refine ⟨fun h => h.elim, ?_⟩
  refine vcCast_of_pure (rv := .int .u32 (BitVec.ofNat 32 (availOut - lenBv.toNat)))
    (by simp [vcPureCast?, CTy.unqual, CTy.isVoid, CTy.intKind?, Sem.ofIntCast, IntKind.signed, valIntNum]
        exact congrArg (Val.int IntKind.u32) (sub_u32_dr availOut hao_lt lenBv hL_ao)) ?_
  refine ⟨by simp only [ValScalarTyped, CTy.unqual]; exact ⟨_, rfl⟩, fun m6 fph6 => ?_⟩
  -- `s->pending -= len;`
  rw [vcStmtListGen_cons_mk, vcStmtGen_expr_mk]
  wr_arrow fph6.sh.s2
  rd_len
  apply FPH.vc_compound2 (s := { regs := _, stack := _, mem := m6, os := os }) (mv := []) (mh := []) fph6 "pending"
  focus rfl
  focus deflate_schema_field_tac
  focus rfl
  focus rfl
  focus decide
  focus exact (by vc_field_vals_tac)
  focus (intro _ hp; cases hp)
  focus decide
  unfold vcBinary vcIntBinOp
  dsimp only [CTy.intKind?, CTy.unqual]
  rw [show IntKind.u64.usualArith .u32 = .u64 from rfl]
  simp only [IntKind.signed, Bool.false_eq_true]
  refine ⟨fun h => h.elim, ?_⟩
  refine vcCast_of_pure (rv := .int .u64 (BitVec.ofNat 64 (pd1 - lenBv.toNat)))
    (by simp [vcPureCast?, CTy.unqual, CTy.isVoid, CTy.intKind?, Sem.ofIntCast, IntKind.signed, valIntNum]
        exact congrArg (Val.int IntKind.u64) (sub_u64_dr pd1 hpend'_lt lenBv hL_pd)) ?_
  refine ⟨by simp only [ValScalarTyped, CTy.unqual]; exact ⟨_, rfl⟩, fun m7 fph7 => ?_⟩
  -- `if (s->pending == 0) s->pending_out = s->pending_buf;`
  rw [vcStmtListGen_singleton_mk, vcStmtGen_ifStmt_none_mk, vcExprR_binary_mk]
  rd_arrow fph7.sh.s2 , (by vc_field_vals_tac)
  rw [vcExprR_lit_mk]
  unfold vcBinary vcIntBinOp
  dsimp only [CTy.intKind?, CTy.unqual, CTy.decay, Sem.ofIntCast, FieldDesc.ty]
  rw [show IntKind.u64.usualArith .i32 = .u64 from rfl]
  refine ⟨trivial, ?_⟩
  rw [valIntNum_u64_rt_dr (pd1 - lenBv.toNat) (by omega),
    show valIntNum .u64 (BitVec.ofInt IntKind.u64.bits (valIntNum .i32 (BitVec.ofInt IntKind.i32.bits 0))) = 0 by decide]
  by_cases hz : pd1 - lenBv.toNat = 0
  · rw [cmpOrd_eq_true (by omega : ((pd1 - lenBv.toNat : Nat) : Int) = 0)]
    unfold vcBranch vcTruthy; simp only [↓reduceIte]
    refine ⟨fun _ => ?_, fun hc => False.elim (hc (by decide))⟩
    rw [vcStmtGen_block_cons_mk, vcStmtListGen_singleton_mk, vcStmtGen_expr_mk]
    wr_arrow fph7.sh.s2
    rd_arrow fph7.sh.s2 , (by vc_field_vals_tac)
    apply FPH.vc_eq2 (s := { regs := _, stack := _, mem := m7, os := os }) (mv := []) (mh := []) fph7 "pending_out"
    focus deflate_schema_field_tac
    focus rfl
    focus rfl
    focus decide
    focus (intro _ hp; cases hp)
    focus decide
    focus rfl
    focus (simp only [ValScalarTyped, CTy.unqual]; exact Or.inr ⟨_, _, rfl⟩)
    intro m8 fph8
    dsimp only [SymState.exitBlock]
    simp only [List.length, Nat.sub_self, List.drop_zero, List.take_zero, List.map_nil, freeStack_nil]
    refine hk_norm m8 (flushPending_pos_post (poF := 0) h hlib1 hinv hinv1 hsb' ⟨hob_st, hob_win, hob_prev, hob_head, hob_pb⟩ hob_sb hsb1 hob1
      ⟨obk, hobk, hoperm⟩ hsrw r_no r_ao ⟨ob, ooff, obk, rfl, hobk, hoperm, hoin⟩ hp0 hp1 hbv0 hbv1 hbv_eq hp_eq
      hbb_un hun1 hfp1 heff1 hbv'_lt r4 hpo_lt hlen hlen_pos hmut_ob hread_dst2 hm2_sb hm2_st hother2
      fph8 (by intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; rcases hx with rfl | rfl | rfl <;> simp)
      (by intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; rcases hx with rfl | rfl | rfl <;> simp)
      (fph8.sh.s1.readField?_eq (fld := "next_out") rfl (by deflate_schema_field_tac) (by vc_field_vals_tac))
      (fph8.sh.s1.readNatField?_u32 (fld := "avail_out") rfl (by deflate_schema_field_tac) (by vc_field_vals_tac)
        (toNat_ofNat32_sub_dr hao_lt hL_ao))
      ⟨_, fph8.sh.s1.readNatField?_u64 (fld := "total_out") rfl (by deflate_schema_field_tac) (by vc_field_vals_tac) rfl⟩
      (fph8.sh.s2.readNatField?_u64 (fld := "pending") rfl (by deflate_schema_field_tac) (by vc_field_vals_tac)
        (toNat_ofNat64_sub_dr hpend'_lt hL_pd))
      (fph8.sh.s2.readField?_eq (fld := "pending_out") rfl (by deflate_schema_field_tac) (by vc_field_vals_tac))
      (fun _ => rfl) (fun hne => absurd hz hne))
  · rw [cmpOrd_eq_false (by omega : ((pd1 - lenBv.toNat : Nat) : Int) ≠ 0)]
    unfold vcBranch vcTruthy; simp only [Bool.false_eq_true, ↓reduceIte]
    refine ⟨fun hc => False.elim (hc rfl), fun _ => ?_⟩
    refine hk_norm m7 (flushPending_pos_post (poF := po1 + lenBv.toNat) h hlib1 hinv hinv1 hsb' ⟨hob_st, hob_win, hob_prev, hob_head, hob_pb⟩ hob_sb hsb1 hob1
      ⟨obk, hobk, hoperm⟩ hsrw r_no r_ao ⟨ob, ooff, obk, rfl, hobk, hoperm, hoin⟩ hp0 hp1 hbv0 hbv1 hbv_eq hp_eq
      hbb_un hun1 hfp1 heff1 hbv'_lt r4 hpo_lt hlen hlen_pos hmut_ob hread_dst2 hm2_sb hm2_st hother2
      fph7 (by intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; rcases hx with rfl | rfl | rfl <;> simp)
      (by intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; rcases hx with rfl | rfl <;> simp)
      (fph7.sh.s1.readField?_eq (fld := "next_out") rfl (by deflate_schema_field_tac) (by vc_field_vals_tac))
      (fph7.sh.s1.readNatField?_u32 (fld := "avail_out") rfl (by deflate_schema_field_tac) (by vc_field_vals_tac)
        (toNat_ofNat32_sub_dr hao_lt hL_ao))
      ⟨_, fph7.sh.s1.readNatField?_u64 (fld := "total_out") rfl (by deflate_schema_field_tac) (by vc_field_vals_tac) rfl⟩
      (fph7.sh.s2.readNatField?_u64 (fld := "pending") rfl (by deflate_schema_field_tac) (by vc_field_vals_tac)
        (toNat_ofNat64_sub_dr hpend'_lt hL_pd))
      (fph7.sh.s2.readField?_eq (fld := "pending_out") rfl (by deflate_schema_field_tac) (by vc_field_vals_tac))
      (fun h0 => absurd h0 hz) (fun _ => rfl))

/-! ## 4. `flushPendingSpec` -/

theorem sppDrop_dr {m_clean m m_after : Mem} {bs : List BlockId} {S : BlockSet}
    (hslot : StackSlotExt bs m_clean m)
    (hsp : StackPostPreserved m m_after S) :
    StackPostPreserved m_clean (dropBlks m_after bs) S := by
  refine ⟨by rw [dropBlks_nextBlock]; exact Nat.le_trans hslot.next_le hsp.1, fun b blk hb hk => ?_⟩
  have hnot : b ∉ bs := hslot.not_mem_of_some hb
  have hbm : m.blocks b = some blk := (hslot.agree b hnot).trans hb
  obtain ⟨h1, blk', hb', hk'⟩ := hsp.2 b blk hbm hk
  rw [dropBlks_blocks_not_mem m_after bs hnot]
  exact ⟨fun hS => h1 hS, blk', hb', hk'⟩

theorem readable_congr_dr {m1 m2 : Mem} {p : Val} {len : Nat}
    (heq : ∀ b, PtrBlock p = some b → m2.blocks b = m1.blocks b) (h : Readable m1 p len) : Readable m2 p len := by
  rcases h with ⟨b, o, blk, rfl, hb, hin, hby⟩
  exact ⟨b, o, blk, rfl, (heq b rfl).trans hb, hin, hby⟩

theorem writable_congr_dr {m1 m2 : Mem} {p : Val} {len : Nat}
    (heq : ∀ b, PtrBlock p = some b → m2.blocks b = m1.blocks b) (h : Writable m1 p len) : Writable m2 p len := by
  rcases h with ⟨b, o, blk, rfl, hb, hp, hin⟩
  exact ⟨b, o, blk, rfl, (heq b rfl).trans hb, hp, hin⟩

theorem flushPending_post_ext {prog : Prog} {gEnv : Env} {m0 m m1 m2 : Mem}
    {os0 os os' : OSState} {args : List Val} {rv : Val}
    (hle : m1.nextBlock ≤ m2.nextBlock) (hblks : ∀ b, m2.blocks b = m1.blocks b)
    (hpo : FrozenFlushPendingPost prog gEnv m0 os0 m os args rv m1 os') :
    FrozenFlushPendingPost prog gEnv m0 os0 m os args rv m2 os' := by
  rcases hpo with ⟨⟨hrv, hos, hlib, strmPtr, sb, soff, dw, nO, nO', aO, aO', pd, pd', bv, bv', harg, hsp,
      hinv0, hinvF, hacc, hstrm, hint, r_no, r_ao, r_no', r_ao', hp, hp', hbv, hbv', hbveq, hbb,
      haO, hpd, hpo0, hz, hpos, hpres, hfp, hspp, hnhl⟩, fz⟩
  subst hsp
  rcases fz with ⟨sb2, soff2, dw2, nO2, aO2, pd2, bv2, mr, mb, harg2, hinv2, r2a, r2b, r2c, r2d, heff, htouch, hErr⟩
  refine ⟨⟨hrv, hos, LibGlobalsOk.congr_blocks hblks hlib, .ptr sb soff, sb, soff, dw, nO, nO', aO, aO', pd, pd', bv, bv',
    harg, rfl, hinv0, deflateStateInv_congr_all hblks hinvF,
    fun h => (hacc h).congr_block (hblks sb),
    fun fld hm => (readField?_congr_block prog.tags (hblks sb)).trans (hstrm fld hm),
    fun fld hm => (readField?_congr_block prog.tags (hblks dw.stBid)).trans (hint fld hm),
    r_no, r_ao, (readField?_congr_block prog.tags (hblks sb)).trans r_no',
    (readNatField?_congr_block prog.tags (hblks sb)).trans r_ao', hp,
    (readNatField?_congr_block prog.tags (hblks dw.stBid)).trans hp', hbv,
    (readNatField?_congr_block prog.tags (hblks dw.stBid)).trans hbv', hbveq,
    fun h => (readField?_congr_block prog.tags (hblks dw.stBid)).trans (hbb h),
    haO, hpd, fun h => (readField?_congr_block prog.tags (hblks dw.stBid)).trans (hpo0 h), hz,
    fun hl => ?_, PreservesOutsideRange.congr_blocks_right hblks hpres,
    FramePreserved.congr_blocks_right hblks hfp, StackPostPreserved.congr_blocks_right hle hblks hspp,
    NoHeapLeak.congr_blocks_right hblks hnhl⟩,
    sb2, soff2, dw2, nO2, aO2, pd2, bv2, mr, mb, harg2, hinv2, r2a, r2b, r2c, r2d, heff.post_ext hle hblks, htouch,
    fun h0 => (hErr h0).congr (hblks _)⟩
  obtain ⟨ob, ooff, e1, e2, hrd, hpr, hw⟩ := hpos hl
  exact ⟨ob, ooff, e1, e2, readable_congr_dr (fun b _ => hblks b) hrd,
    PreservesOutsideRange.congr_blocks_right hblks hpr,
    hw.imp id (writable_congr_dr (fun b _ => hblks b))⟩

theorem flushPending_pre_mono {prog : Prog} {gEnv : Env} {m0 m_clean m : Mem}
    {os0 os : OSState} {args : List Val} {bs : List BlockId}
    (h : InitLibzAllProps prog gEnv m0 os0)
    (hslot : StackSlotExt bs m_clean m)
    (hp : FlushPendingPre2 prog gEnv m0 os0 m_clean os args) :
    FlushPendingPre2 prog gEnv m0 os0 m os args := by
  rcases hp with ⟨hlib, strmPtr, sb, soff, dw, nextOut, availOut, rfl, rfl, htc, hinv,
    ⟨to0, r_to⟩, hsb, r_no, r_ao, hout_or, hsym8⟩
  rcases htc with ⟨_, _, sblk, hpeq, hsblk, hsperm, hsin, hsal⟩; cases hpeq
  have hsb_some : (m_clean.blocks sb).isSome = true := by simp [hsblk]
  have hsb_eq := hslot.agree sb (hslot.not_mem_of_some hsblk)
  have hst_eq := hslot.agree dw.stBid (hslot.not_mem_of_some hinv.1.2.1.choose_spec.1)
  refine ⟨hslot.libGlobalsOk hlib, _, sb, soff, dw, nextOut, availOut, rfl, rfl,
    ⟨sb, soff, sblk, rfl, hsb_eq.trans hsblk, hsperm, hsin, hsal⟩,
    stackSlotExt_deflateStateInv h hslot hinv,
    ⟨to0, hslot.readNatField?_of_some hsb_some r_to⟩, hsb,
    hslot.readField?_of_some hsb_some r_no, hslot.readNatField?_of_some hsb_some r_ao,
    hout_or.imp id (fun ⟨hw, hd⟩ => ⟨hslot.writable hw, hd⟩),
    fun bv h1 h2 => (readNatField?_congr_block prog.tags hst_eq).trans
      (hsym8 bv ((readNatField?_congr_block prog.tags hst_eq).symm.trans h1) h2)⟩

theorem flushPending_post_drop {prog : Prog} {gEnv : Env} {m0 m_clean m m_after : Mem}
    {os0 os os' : OSState} {args : List Val} {rv : Val} {bs : List BlockId}
    (hslot : StackSlotExt bs m_clean m)
    (hstk : ∀ x ∈ bs, ∀ b0, m.blocks x = some b0 → b0.kind = .stack → m_after.blocks x = some b0)
    (hp : FlushPendingPre2 prog gEnv m0 os0 m_clean os args)
    (hpo : FrozenFlushPendingPost prog gEnv m0 os0 m os args rv m_after os') :
    FrozenFlushPendingPost prog gEnv m0 os0 m_clean os args rv (dropBlks m_after bs) os' := by
  rcases hp with ⟨hlib_c, _, sb_c, soff_c, dw_c, nextOut_c, availOut_c, rfl, rfl, htc, hinv_c,
    _, hsb_c, r_no_c, r_ao_c, hout_or, _⟩
  rcases hpo with ⟨⟨hrv, hos, hlib_a, strmPtr, sb, soff, dw, nO, nO', aO, aO', pd, pd', bv, bv', harg, hsp,
      hinv0, hinvF, hacc, hstrm, hint, r_no, r_ao, r_no', r_ao', hp, hp', hbv, hbv', hbveq, hbb,
      haO, hpd, hpo0, hz, hpos, hpres, hfp, hspp, hnhl⟩, fz⟩
  subst hsp
  injection harg with e1; injection e1 with esb esoff; subst sb_c soff_c
  rcases fz with ⟨sb2, soff2, dw2, nO2, aO2, pd2, bv2, mr, mb, harg2, hinv2, r2a, r2b, r2c, r2d, heff, htouch, hErr⟩
  injection harg2 with e2; injection e2 with esb2 esoff2; subst sb2 soff2
  rcases htc with ⟨_, _, sblk0, hps, hsblk0, _⟩; cases hps
  have hsb_not : sb ∉ bs := hslot.not_mem_of_some hsblk0
  have hsb_c : m.blocks sb = m_clean.blocks sb := hslot.agree sb hsb_not
  have hsb_d : (dropBlks m_after bs).blocks sb = m_after.blocks sb := dropBlks_blocks_not_mem m_after bs hsb_not
  have hst_not : dw.stBid ∉ bs := by
    obtain ⟨b0, hb0, hk0, _⟩ := hinv0.1.2.1
    intro hm; obtain ⟨sbk, hsbk, hsk⟩ := hslot.is_stack _ hm
    rw [hb0] at hsbk; cases hsbk; rw [hk0] at hsk; cases hsk
  have hst_c : m.blocks dw.stBid = m_clean.blocks dw.stBid := hslot.agree dw.stBid hst_not
  have hst_d : (dropBlks m_after bs).blocks dw.stBid = m_after.blocks dw.stBid :=
    dropBlks_blocks_not_mem m_after bs hst_not
  have hst2_not : dw2.stBid ∉ bs := by
    obtain ⟨b0, hb0, hk0, _⟩ := hinv2.1.2.1
    intro hm; obtain ⟨sbk, hsbk, hsk⟩ := hslot.is_stack _ hm
    rw [hb0] at hsbk; cases hsbk; rw [hk0] at hsk; cases hsk
  have hst2_c : m.blocks dw2.stBid = m_clean.blocks dw2.stBid := hslot.agree dw2.stBid hst2_not
  have hinv0_c := stackSlotExt_deflateStateInv_back hslot hsb_not hinv0
  have hinv2_c := stackSlotExt_deflateStateInv_back hslot hsb_not hinv2
  have hinvF_d := stackSlotExt_drop_deflateStateInv hslot hstk hsb_not hinvF
  have heff_d := LocalEffect.post_drop hslot heff (fun _ _ hf => False.elim hf)
  refine ⟨⟨hrv, hos, hslot.drop_libGlobalsOk hlib_c (hos ▸ hlib_a), .ptr sb soff, sb, soff, dw, nO, nO', aO, aO',
    pd, pd', bv, bv', rfl, rfl, hinv0_c, hinvF_d,
    fun hacc_c => (hacc (hacc_c.congr_block hsb_c)).congr_block hsb_d,
    fun fld hm => (readField?_congr_block prog.tags hsb_d).trans
      ((hstrm fld hm).trans (readField?_congr_block prog.tags hsb_c)),
    fun fld hm => (readField?_congr_block prog.tags hst_d).trans
      ((hint fld hm).trans (readField?_congr_block prog.tags hst_c)),
    (readField?_congr_block prog.tags hsb_c.symm).trans r_no,
    (readNatField?_congr_block prog.tags hsb_c.symm).trans r_ao,
    (readField?_congr_block prog.tags hsb_d).trans r_no',
    (readNatField?_congr_block prog.tags hsb_d).trans r_ao',
    (readNatField?_congr_block prog.tags hst_c.symm).trans hp,
    (readNatField?_congr_block prog.tags hst_d).trans hp',
    (readNatField?_congr_block prog.tags hst_c.symm).trans hbv,
    (readNatField?_congr_block prog.tags hst_d).trans hbv', hbveq,
    fun hl => (readField?_congr_block prog.tags hst_d).trans ((hbb hl).trans (readField?_congr_block prog.tags hst_c)),
    haO, hpd, fun h0 => (readField?_congr_block prog.tags hst_d).trans (hpo0 h0), hz,
    fun hl => ?_, hslot.drop_preservesOutsideRange hsb_not hpres,
    FramePreserved.dropBlks_step hslot hfp, sppDrop_dr hslot hspp, hslot.drop_noHeapLeak hnhl⟩,
    sb, soff, dw2, nO2, aO2, pd2, bv2, mr, mb, rfl, hinv2_c,
    (readField?_congr_block prog.tags hsb_c.symm).trans r2a,
    (readNatField?_congr_block prog.tags hsb_c.symm).trans r2b,
    (readNatField?_congr_block prog.tags hst2_c.symm).trans r2c,
    (readNatField?_congr_block prog.tags hst2_c.symm).trans r2d, heff_d, htouch, fun h0 => by
      have hnot : os.errnoBlk ∉ bs := hslot.not_mem_of_isSome (by obtain ⟨b, hb, _⟩ := h0; simp [hb])
      have hA := hErr (h0.congr (hslot.agree _ hnot))
      rw [hos] at hA ⊢
      exact hA.congr (dropBlks_blocks_not_mem _ _ hnot)⟩
  obtain ⟨ob, ooff, e1, e2, hrd, hpr, hw⟩ := hpos hl
  subst e1
  have hno_eq : nextOut_c = .ptr ob ooff :=
    Option.some.inj (r_no_c.symm.trans ((readField?_congr_block prog.tags hsb_c.symm).trans r_no))
  have hao_eq : availOut_c = aO :=
    Option.some.inj (r_ao_c.symm.trans ((readNatField?_congr_block prog.tags hsb_c.symm).trans r_ao))
  subst hno_eq hao_eq
  have hob_not : ob ∉ bs := by
    rcases hout_or with h0 | ⟨⟨_, _, oblk, hpp, hob, _⟩, _⟩
    · exfalso; subst h0; omega
    · cases hpp; exact hslot.not_mem_of_some hob
  have hob_d : (dropBlks m_after bs).blocks ob = m_after.blocks ob := dropBlks_blocks_not_mem m_after bs hob_not
  exact ⟨ob, ooff, rfl, e2, readable_congr_dr (fun b hb => by cases hb; exact hob_d) hrd,
    hslot.drop_preservesOutsideRange hob_not hpr,
    hw.imp id (writable_congr_dr (fun b hb => by cases e2; cases hb; exact hob_d))⟩

/-- Verified `FrozenCallSpec` for `flush_pending` against the corrected `FlushPendingPre2`. -/
noncomputable def flushPendingSpec {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler) :
    FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) deflateTU_fn_flush_pending
      (FlushPendingPre2 prog gEnv m0 os0) (FrozenFlushPendingPost prog gEnv m0 os0) := by
  refine FrozenCallSpec.of_vcFn_localEffect (flushPendingSpecs h userExt)
    deflateTU_fn_flush_pending flushPendingAnn
    (FlushPendingPre2 prog gEnv m0 os0) (FrozenFlushPendingPost prog gEnv m0 os0)
    h.prog_fns_flush_pending flushPendingAnn_erase
    (fun p hp => by simp [deflateTU_fn_flush_pending] at hp; subst hp; rfl)
    (Or.inr ⟨rfl, fun _ _ _ _ _ _ hp => hp.1.1⟩)
    ?heff flushPending_post_ext (flushPending_pre_mono h) flushPending_post_drop
    (flushPending_vcFn h userExt (flushPendingPosObl_holds h userExt))
  rintro m_clean m m' os os' args rv bs hslot
    ⟨_, _, sb_c, soff_c, dw_c, nextOut_c, availOut_c, rfl, rfl, htc, _, _, _, r_no_c, r_ao_c, hout_or, _⟩
    ⟨_, sb, soff, dw2, nO2, aO2, pd2, bv2, mr, mb, harg2, hinv2, r2a, r2b, _, _, heff, htouch, _⟩
  injection harg2 with e2; injection e2 with esb esoff; subst sb_c soff_c
  rcases htc with ⟨_, _, sblk0, hps, hsblk0, _⟩; cases hps
  have hsb_not : sb ∉ bs := hslot.not_mem_of_some hsblk0
  have hsb_c : m.blocks sb = m_clean.blocks sb := hslot.agree sb hsb_not
  refine ⟨mr, mb, _, _, heff, fun x hx => ⟨fun ht => ?_, fun hm => ?_⟩⟩ <;>
  · rcases htouch x (by first | exact Or.inl ht | exact Or.inr hm) with h1 | h1 | ⟨_, h1⟩ | ⟨hlen, h1⟩
    · subst h1; exact hsb_not hx
    · subst h1
      obtain ⟨b0, hb0, hk0, _⟩ := hinv2.1.2.1
      obtain ⟨sbk, hsbk, hsk⟩ := hslot.is_stack _ hx
      rw [hb0] at hsbk; cases hsbk; rw [hk0] at hsk; cases hsk
    · subst h1
      obtain ⟨b0, hb0, hk0, _⟩ := hinv2.1.owned_heap dw2.pbufBid (by simp [DeflateWitness.ownedList])
      obtain ⟨sbk, hsbk, hsk⟩ := hslot.is_stack _ hx
      rw [hb0] at hsbk; cases hsbk; rw [hk0] at hsk; cases hsk
    · have hno_eq : nextOut_c = nO2 :=
        Option.some.inj (r_no_c.symm.trans ((readField?_congr_block prog.tags hsb_c.symm).trans r2a))
      have hao_eq : availOut_c = aO2 :=
        Option.some.inj (r_ao_c.symm.trans ((readNatField?_congr_block prog.tags hsb_c.symm).trans r2b))
      subst hno_eq hao_eq
      rcases hout_or with h0 | ⟨⟨ob, _, oblk, hpp, hob, _⟩, _⟩
      · subst h0; omega
      · subst hpp; cases h1; exact hslot.not_mem_of_some hob hx

end Zlib.Proof
