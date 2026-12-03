import Rtmpdump.Proof.Amf.Init

set_option maxRecDepth 200000
set_option maxHeartbeats 1000000

/-!
# Verified `SepLogic.PCM` Proofs for `librtmp/amf.c` Decoders (Wave A — 4 Public APIs)

1. `AMF_DecodeBoolean`
2. `AMF_DecodeInt16`
3. `AMF_DecodeInt24`
4. `AMF_DecodeInt32`
-/

namespace Rtmpdump.Proof.Amf.Decode

open Machine C99 C99.Sem C99.Spec C99.Proof C99.Logic SepLogic.PCM
open SepLogic.PCM.ApiTemplate SepLogic.PCM.LoopFreeTerm SepLogic.PCM.ContractBridge
open Rtmpdump.Spec Rtmpdump.Amf Rtmpdump.External.Strings Rtmpdump.Proof.Amf

/-! ## 1. Function, Prototype, PCM & Arithmetic Helpers -/

theorem fn_DecodeInt16 : baseProg.fns "AMF_DecodeInt16" = some amfTU_fn_AMF_DecodeInt16 := by
  dsimp only [baseProg, progOfTUs]; cbv
theorem proto_DecodeInt16 : baseProg.fnProtos "AMF_DecodeInt16" =
    some (amfTU_fn_AMF_DecodeInt16.retTy, amfTU_fn_AMF_DecodeInt16.params.map (·.ty), false) := by
  dsimp only [baseProg, progOfTUs]; cbv

theorem fn_DecodeInt24 : baseProg.fns "AMF_DecodeInt24" = some amfTU_fn_AMF_DecodeInt24 := by
  dsimp only [baseProg, progOfTUs]; cbv
theorem proto_DecodeInt24 : baseProg.fnProtos "AMF_DecodeInt24" =
    some (amfTU_fn_AMF_DecodeInt24.retTy, amfTU_fn_AMF_DecodeInt24.params.map (·.ty), false) := by
  dsimp only [baseProg, progOfTUs]; cbv

theorem fn_DecodeInt32 : baseProg.fns "AMF_DecodeInt32" = some amfTU_fn_AMF_DecodeInt32 := by
  dsimp only [baseProg, progOfTUs]; cbv
theorem proto_DecodeInt32 : baseProg.fnProtos "AMF_DecodeInt32" =
    some (amfTU_fn_AMF_DecodeInt32.retTy, amfTU_fn_AMF_DecodeInt32.params.map (·.ty), false) := by
  dsimp only [baseProg, progOfTUs]; cbv

theorem fn_DecodeBoolean : baseProg.fns "AMF_DecodeBoolean" = some amfTU_fn_AMF_DecodeBoolean := by
  dsimp only [baseProg, progOfTUs]; cbv
theorem proto_DecodeBoolean : baseProg.fnProtos "AMF_DecodeBoolean" =
    some (amfTU_fn_AMF_DecodeBoolean.retTy, amfTU_fn_AMF_DecodeBoolean.params.map (·.ty), false) := by
  dsimp only [baseProg, progOfTUs]; cbv

private theorem pcm_elim_pure_left {m : Mem} {φ : Prop} {P : PProp} {F : Heaplet}
    (hs : PCMSt m (⌜φ⌝ ∗ P) F) : φ ∧ PCMSt m P F := by
  obtain ⟨_, ⟨h1, h2, hc, rfl, ⟨hφ, rfl⟩, hP⟩, hH⟩ := hs
  rw [Heaplet.op_empty_left] at hH
  exact ⟨hφ, ⟨h2, hP, hH⟩⟩

private theorem pcm_elim_exists_left {α : Type _} {m : Mem} {P : α → PProp} {R : PProp} {F : Heaplet}
    (hs : PCMSt m ((pexists P) ∗ R) F) : ∃ x, PCMSt m (P x ∗ R) F := by
  obtain ⟨_, ⟨h1, h2, hc, rfl, ⟨x, hx⟩, hR⟩, hH⟩ := hs
  exact ⟨x, ⟨Heaplet.op h1 h2, ⟨h1, h2, hc, rfl, hx, hR⟩, hH⟩⟩

private theorem pcm_elim_exists {α : Type _} {m : Mem} {P : α → PProp} {F : Heaplet}
    (hs : PCMSt m (pexists P) F) : ∃ x, PCMSt m (P x) F := by
  obtain ⟨h, ⟨x, hx⟩, hH⟩ := hs
  exact ⟨x, ⟨h, hx, hH⟩⟩

private theorem nat_lor_disjoint {a b k : Nat} (ha : a % 2 ^ k = 0) (hb : b < 2 ^ k) :
    a ||| b = a + b := by
  have ha' : a = (a / 2 ^ k) * 2 ^ k := by
    have hdm := Nat.div_add_mod a (2 ^ k)
    rw [ha, Nat.add_zero, Nat.mul_comm] at hdm
    exact hdm.symm
  rw [ha']
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_or, Nat.testBit_mul_two_pow, Nat.mul_comm, Nat.testBit_two_pow_mul_add _ hb]
  by_cases hi : k ≤ i
  · have hbt : b.testBit i = false :=
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hb (Nat.pow_le_pow_right (by decide) hi))
    simp [hi, hbt]
  · simp [hi]

private theorem bv_ofNat_u8_shl {w sh : Nat} (u : UInt8) (hfit : 8 + sh ≤ w) :
    (BitVec.ofNat w u.toNat <<< sh).toNat = u.toNat * 2 ^ sh := by
  have hu : u.toNat < 2 ^ 8 := u.toBitVec.isLt
  have h1 : u.toNat < 2 ^ w := Nat.lt_of_lt_of_le hu (Nat.pow_le_pow_right (by decide) (by omega))
  have h2 : u.toNat * 2 ^ sh < 2 ^ w := by
    calc u.toNat * 2 ^ sh < 2 ^ 8 * 2 ^ sh := Nat.mul_lt_mul_of_pos_right hu (Nat.two_pow_pos sh)
      _ = 2 ^ (8 + sh) := (Nat.pow_add 2 8 sh).symm
      _ ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) hfit
  rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h1, Nat.shiftLeft_eq, Nat.mod_eq_of_lt h2]

private theorem be16_bv (b0 b1 : UInt8) :
    ((BitVec.ofInt 32 (b0.toNat * 256) ||| BitVec.ofInt 32 b1.toNat)).toInt =
      (b0.toNat * 256 + b1.toNat : Int) := by
  have h0 : b0.toNat < 256 := b0.toBitVec.isLt
  have h1 : b1.toNat < 256 := b1.toBitVec.isLt
  have hn : (BitVec.ofInt 32 (b0.toNat * 256) ||| BitVec.ofInt 32 b1.toNat).toNat =
      b0.toNat * 256 + b1.toNat := by
    rw [BitVec.toNat_or]
    have ha : (BitVec.ofInt 32 (b0.toNat * 256)).toNat = b0.toNat * 256 := by
      change (BitVec.ofNat 32 (b0.toNat * 256)).toNat = _; rw [BitVec.toNat_ofNat]; omega
    have hb : (BitVec.ofInt 32 b1.toNat).toNat = b1.toNat := by
      change (BitVec.ofNat 32 b1.toNat).toNat = _; rw [BitVec.toNat_ofNat]; omega
    rw [ha, hb, nat_lor_disjoint (a := b0.toNat * 256) (b := b1.toNat) (k := 8) (by omega) (by omega)]
  rw [BitVec.toInt_eq_toNat_cond]; split <;> omega

private theorem be24_bv (b0 b1 b2 : UInt8) :
    (((BitVec.ofInt 32 (b0.toNat * 65536) ||| BitVec.ofInt 32 (b1.toNat * 256)) |||
      BitVec.ofInt 32 b2.toNat)).toInt =
      ((b0.toNat * 256 + b1.toNat) * 256 + b2.toNat : Int) := by
  have h0 : b0.toNat < 256 := b0.toBitVec.isLt
  have h1 : b1.toNat < 256 := b1.toBitVec.isLt
  have h2 : b2.toNat < 256 := b2.toBitVec.isLt
  have hn : (((BitVec.ofInt 32 (b0.toNat * 65536) ||| BitVec.ofInt 32 (b1.toNat * 256)) |||
      BitVec.ofInt 32 b2.toNat)).toNat = (b0.toNat * 256 + b1.toNat) * 256 + b2.toNat := by
    simp only [BitVec.toNat_or]
    have ha : (BitVec.ofInt 32 (b0.toNat * 65536)).toNat = b0.toNat * 65536 := by
      change (BitVec.ofNat 32 (b0.toNat * 65536)).toNat = _; rw [BitVec.toNat_ofNat]; omega
    have hb : (BitVec.ofInt 32 (b1.toNat * 256)).toNat = b1.toNat * 256 := by
      change (BitVec.ofNat 32 (b1.toNat * 256)).toNat = _; rw [BitVec.toNat_ofNat]; omega
    have hc : (BitVec.ofInt 32 b2.toNat).toNat = b2.toNat := by
      change (BitVec.ofNat 32 b2.toNat).toNat = _; rw [BitVec.toNat_ofNat]; omega
    rw [ha, hb, hc]
    have h01 : b0.toNat * 65536 ||| b1.toNat * 256 = b0.toNat * 65536 + b1.toNat * 256 :=
      nat_lor_disjoint (a := b0.toNat * 65536) (b := b1.toNat * 256) (k := 16) (by omega) (by omega)
    rw [h01, nat_lor_disjoint (a := b0.toNat * 65536 + b1.toNat * 256) (b := b2.toNat) (k := 8) (by omega) (by omega)]
    omega
  rw [BitVec.toInt_eq_toNat_cond]; split <;> omega

private theorem be32_nat (b0 b1 b2 b3 : UInt8) :
    ((((BitVec.ofNat 32 b0.toNat <<< 24) ||| (BitVec.ofNat 32 b1.toNat <<< 16)) |||
      (BitVec.ofNat 32 b2.toNat <<< 8)) ||| BitVec.ofNat 32 b3.toNat).toNat =
      (((b0.toNat * 256 + b1.toNat) * 256 + b2.toNat) * 256 + b3.toNat) := by
  have h0 : b0.toNat < 256 := b0.toBitVec.isLt
  have h1 : b1.toNat < 256 := b1.toBitVec.isLt
  have h2 : b2.toNat < 256 := b2.toBitVec.isLt
  have h3 : b3.toNat < 256 := b3.toBitVec.isLt
  simp only [BitVec.toNat_or]
  rw [bv_ofNat_u8_shl b0 (by decide), bv_ofNat_u8_shl b1 (by decide), bv_ofNat_u8_shl b2 (by decide),
    BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_trans h3 (by decide : 256 < 2 ^ 32))]
  rw [nat_lor_disjoint (a := b0.toNat * 2 ^ 24) (b := b1.toNat * 2 ^ 16) (k := 24) (by omega) (by omega)]
  rw [nat_lor_disjoint (a := b0.toNat * 2 ^ 24 + b1.toNat * 2 ^ 16) (b := b2.toNat * 2 ^ 8) (k := 16) (by omega) (by omega)]
  rw [nat_lor_disjoint (a := b0.toNat * 2 ^ 24 + b1.toNat * 2 ^ 16 + b2.toNat * 2 ^ 8) (b := b3.toNat) (k := 8) (by omega) (by omega)]
  omega

private theorem const_i8_pointsTo_of_byte {tags : TypeEnv} {b o : Nat} {bm : BlockMeta} {q : Frac} {u : UInt8}
    (hhi : o + 1 ≤ bm.size) :
    BlockInfo b bm ∗ PointsToRaw b o q [MemByte.byte u] ⊢
      PointsTo tags b o q (.const_ (.int .i8)) (.int .i8 u.toBitVec) := by
  have henc : encodeTyped? (.const_ (.int .i8)) (.int .i8 u.toBitVec) = some [MemByte.byte u] := by
    unfold encodeTyped? scalarKind? encodeScalar? Mem.encodeInt
    simp only [CTy.unqual, Option.bind, ↓reduceDIte, IntKind.bytes, IntKind.bits]
    change some [MemByte.byte (UInt8.ofNat ((u.toBitVec.toNat >>> 0) % 256))] = some [MemByte.byte u]
    congr 3; apply UInt8.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq; simp
  have hal : (bm.baseAddr.toNat + o) % alignofTy tags (.const_ (.int .i8)) = 0 := by
    rw [alignofTy_scalar tags (by rfl : scalarKind? (.const_ (.int .i8)) = some (.int .i8))]
    exact Nat.mod_one _
  exact PointsTo_of_raw henc hal hhi

private theorem readBytes_of_raw_ne {m : Mem} {b o : Nat} {bm : BlockMeta} {q : Frac} {bs : List MemByte}
    {R : PProp} {F : Heaplet}
    (hne : 0 < bs.length) (ho : o + bs.length < ptrDiffLimit) (hlen : o + bs.length ≤ bm.size)
    (hbm : PCMSt m (BlockInfo b bm ∗ PointsToRaw b o q bs ∗ R) F) :
    ∃ blk, m.blocks b = some blk ∧ BlockMeta.ofBlock blk = bm ∧
      m.readBytes b (Int64.ofInt (o : Int)) bs.length = some bs := by
  obtain ⟨_, ⟨hbi, _, hc1, rfl, hbiEq, ⟨hraw, _, hc2, rfl, hrawEq, _⟩⟩, hcF, hvF⟩ := hbm
  have h1eq : hbi = Heaplet.metaOnly b bm := hbiEq
  have h2eq : hraw = Heaplet.bytesSlice b o q bs := hrawEq
  subst h1eq h2eq
  have hvAll := ((Heaplet.ValidIn.op_iff hcF).mp hvF).1
  have hv1 := ((Heaplet.ValidIn.op_iff hc1).mp hvAll).1
  have hv2 := ((Heaplet.ValidIn.op_iff hc2).mp ((Heaplet.ValidIn.op_iff hc1).mp hvAll).2).1
  have hbyte0 : (Heaplet.bytesSlice b o q bs).bytes (b, o) = some (q, bs[0]'hne) := by
    simp [Heaplet.bytesSlice, hne]
  obtain ⟨blk, hmb, _, _⟩ := hv2.1 b o q _ hbyte0
  have hm : (Heaplet.metaOnly b bm).blockMeta b = some bm := by simp [Heaplet.metaOnly]
  have hmeta : BlockMeta.ofBlock blk = bm := (hv1.2.1 b bm hm).2 blk hmb
  have hsz : blk.size = bm.size := by rw [← hmeta]; rfl
  have hto : (Int64.ofInt (o : Int)).toInt = (o : Int) := int64_ofNat_toInt (by omega)
  have hin : Mem.inBounds blk (Int64.ofInt (o : Int)) bs.length = true := by
    rw [inBounds_iff, hto, hsz]; omega
  refine ⟨blk, hmb, hmeta, ?_⟩
  unfold Mem.readBytes
  simp only [hmb, hin, guard_true, bind, Option.bind, pure, Pure.pure, Option.some.injEq]
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    simp only [List.getElem_map, List.getElem_range, hto, Int.toNat_natCast]
    have hbi_at : (Heaplet.bytesSlice b o q bs).bytes (b, o + i) = some (q, bs[i]'h2) := by
      simp [Heaplet.bytesSlice, h2]
    obtain ⟨blk', hmb', _, hget⟩ := hv2.1 b (o + i) q _ hbi_at
    rw [hmb] at hmb'; cases hmb'; exact hget

private theorem wp_shl_u8_i32 {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    {m : Mem} {os : OSState} {env : Env} {blks : List BlockId} {fs : List ExprFrame}
    {ctx : ExprCtx} {k : Cont} {Φ : Val → Mem → OSState → Prop}
    {u : UInt8} {sh : Nat} (hsh : sh = 8 ∨ sh = 16)
    (hk : WP prog cfg ext n
      (.running (.expr (.ret (.rval (Val.int .i32 (BitVec.ofInt 32 (u.toNat * 2 ^ sh))) (CTy.int .i32)) fs) ctx [])
        env blks m os k) Φ) :
    WP prog cfg ext n
      (.running (.expr (.ret (.rval (Val.int .i32 (BitVec.ofInt 32 sh)) (CTy.int .i32))
        (.binRhsF .shl (Val.int .u8 u.toBitVec) (CTy.int .u8).decay :: fs)) ctx []) env blks m os k) Φ := by
  have hu : u.toNat < 256 := u.toBitVec.isLt
  have hstep : applyBinary cfg prog.tags m .shl (Val.int .u8 u.toBitVec) (CTy.int .u8).decay
      (Val.int .i32 (BitVec.ofInt 32 sh)) (CTy.int .i32) =
      some (Val.int .i32 (BitVec.ofInt 32 (u.toNat * 2 ^ sh)), CTy.int .i32) := by
    rcases hsh with rfl | rfl
    · have hge : -(2 ^ 31 : Int) ≤ (u.toBitVec.toNat : Int) * 256 := by change _ ≤ (u.toNat : Int) * 256; omega
      have hlt : (u.toBitVec.toNat : Int) * 256 ≤ 2 ^ 31 - 1 := by change (u.toNat : Int) * 256 ≤ _; omega
      have h0 : (0 : Int) ≤ (u.toBitVec.toNat : Int) := Int.natCast_nonneg _
      have hr : (decide (-(2 ^ 31 : Int) ≤ (u.toBitVec.toNat : Int) * 256) &&
          decide ((u.toBitVec.toNat : Int) * 256 ≤ 2 ^ 31 - 1)) = true := by
        rw [decide_eq_true hge, decide_eq_true hlt]; rfl
      have h1 : ofIntExact .i32 ((u.toBitVec.toNat : Int) * 256) =
          some (Val.int .i32 (BitVec.ofInt 32 ((u.toBitVec.toNat : Int) * 256))) := by
        change (if (decide (-(2 ^ 31 : Int) ≤ (u.toBitVec.toNat : Int) * 256) &&
            decide ((u.toBitVec.toNat : Int) * 256 ≤ 2 ^ 31 - 1)) = true then _ else _) = _
        rw [hr]; rfl
      change (((guard (0 ≤ (u.toBitVec.toNat : Int)) : Option Unit) >>= fun _ =>
        ofIntExact .i32 ((u.toBitVec.toNat : Int) * 256)) >>= fun v => some (v, CTy.int .i32)) = _
      simp only [h0, guard_true, h1, bind, Option.bind]
      rfl
    · have hge : -(2 ^ 31 : Int) ≤ (u.toBitVec.toNat : Int) * 65536 := by change _ ≤ (u.toNat : Int) * 65536; omega
      have hlt : (u.toBitVec.toNat : Int) * 65536 ≤ 2 ^ 31 - 1 := by change (u.toNat : Int) * 65536 ≤ _; omega
      have h0 : (0 : Int) ≤ (u.toBitVec.toNat : Int) := Int.natCast_nonneg _
      have hr : (decide (-(2 ^ 31 : Int) ≤ (u.toBitVec.toNat : Int) * 65536) &&
          decide ((u.toBitVec.toNat : Int) * 65536 ≤ 2 ^ 31 - 1)) = true := by
        rw [decide_eq_true hge, decide_eq_true hlt]; rfl
      have h1 : ofIntExact .i32 ((u.toBitVec.toNat : Int) * 65536) =
          some (Val.int .i32 (BitVec.ofInt 32 ((u.toBitVec.toNat : Int) * 65536))) := by
        change (if (decide (-(2 ^ 31 : Int) ≤ (u.toBitVec.toNat : Int) * 65536) &&
            decide ((u.toBitVec.toNat : Int) * 65536 ≤ 2 ^ 31 - 1)) = true then _ else _) = _
        rw [hr]; rfl
      change (((guard (0 ≤ (u.toBitVec.toNat : Int)) : Option Unit) >>= fun _ =>
        ofIntExact .i32 ((u.toBitVec.toNat : Int) * 65536)) >>= fun v => some (v, CTy.int .i32)) = _
      simp only [h0, guard_true, h1, bind, Option.bind]
      rfl
  exact WP.of_exprPure (by dsimp only [stepExprPure]; rw [hstep]; rfl) hk

private theorem wp_bitor_i32_u8 {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    {m : Mem} {os : OSState} {env : Env} {blks : List BlockId} {fs : List ExprFrame}
    {ctx : ExprCtx} {k : Cont} {Φ : Val → Mem → OSState → Prop}
    {lhs : BitVec 32} {u : UInt8}
    (hk : WP prog cfg ext n
      (.running (.expr (.ret (.rval (Val.int .i32 (lhs ||| BitVec.ofInt 32 u.toNat)) (CTy.int .i32)) fs) ctx [])
        env blks m os k) Φ) :
    WP prog cfg ext n
      (.running (.expr (.ret (.rval (Val.int .u8 u.toBitVec) (CTy.int .u8).decay)
        (.binRhsF .bitOr (Val.int .i32 lhs) (CTy.int .i32) :: fs)) ctx []) env blks m os k) Φ := by
  have hstep : applyBinary cfg prog.tags m .bitOr (Val.int .i32 lhs) (CTy.int .i32)
      (Val.int .u8 u.toBitVec) (CTy.int .u8).decay =
      some (Val.int .i32 (lhs ||| BitVec.ofInt 32 u.toNat), CTy.int .i32) := by
    change some (Val.int .i32 (BitVec.ofInt 32 lhs.toInt ||| BitVec.ofInt 32 (u.toBitVec.toNat : Int)), CTy.int .i32) = _
    rw [BitVec.ofInt_toInt]
    rfl
  exact WP.of_exprPure (by dsimp only [stepExprPure]; rw [hstep]; rfl) hk

private theorem wp_bitor_i32_i32 {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    {m : Mem} {os : OSState} {env : Env} {blks : List BlockId} {fs : List ExprFrame}
    {ctx : ExprCtx} {k : Cont} {Φ : Val → Mem → OSState → Prop}
    {lhs rhs : BitVec 32}
    (hk : WP prog cfg ext n
      (.running (.expr (.ret (.rval (Val.int .i32 (lhs ||| rhs)) (CTy.int .i32)) fs) ctx [])
        env blks m os k) Φ) :
    WP prog cfg ext n
      (.running (.expr (.ret (.rval (Val.int .i32 rhs) (CTy.int .i32))
        (.binRhsF .bitOr (Val.int .i32 lhs) (CTy.int .i32) :: fs)) ctx []) env blks m os k) Φ := by
  have hstep : applyBinary cfg prog.tags m .bitOr (Val.int .i32 lhs) (CTy.int .i32)
      (Val.int .i32 rhs) (CTy.int .i32) = some (Val.int .i32 (lhs ||| rhs), CTy.int .i32) := by
    change some (Val.int .i32 (BitVec.ofInt 32 lhs.toInt ||| BitVec.ofInt 32 rhs.toInt), CTy.int .i32) = _
    rw [BitVec.ofInt_toInt, BitVec.ofInt_toInt]
  exact WP.of_exprPure (by dsimp only [stepExprPure]; rw [hstep]; rfl) hk

private theorem wp_cast_u8_u32 {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    {m : Mem} {os : OSState} {env : Env} {blks : List BlockId} {fs : List ExprFrame}
    {ctx : ExprCtx} {k : Cont} {Φ : Val → Mem → OSState → Prop} {u : UInt8}
    (hk : WP prog cfg ext n
      (.running (.expr (.ret (.rval (Val.int .u32 (BitVec.ofNat 32 u.toNat)) (CTy.int .u32)) fs) ctx [])
        env blks m os k) Φ) :
    WP prog cfg ext n
      (.running (.expr (.ret (.rval (Val.int .u8 u.toBitVec) (CTy.int .u8).decay)
        (.castF (CTy.int .u32) :: fs)) ctx []) env blks m os k) Φ := by
  have hcast : castVal m (.int .u32) (Val.int .u8 u.toBitVec) = some (Val.int .u32 (BitVec.ofNat 32 u.toNat)) := by
    unfold castVal ofIntCast
    simp only [CTy.unqual, CTy.isVoid, CTy.intKind?, Bool.false_eq_true, ↓reduceIte,
      IntKind.signed, IntKind.bits, BitVec.ofInt_natCast]
    rfl
  exact WP.of_exprPure (by dsimp only [stepExprPure]; rw [hcast]; rfl) hk

private theorem wp_shl_u32 {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    {m : Mem} {os : OSState} {env : Env} {blks : List BlockId} {fs : List ExprFrame}
    {ctx : ExprCtx} {k : Cont} {Φ : Val → Mem → OSState → Prop}
    {u : UInt8} {sh : Nat} (hsh : sh = 8 ∨ sh = 16 ∨ sh = 24)
    (hk : WP prog cfg ext n
      (.running (.expr (.ret (.rval (Val.int .u32 (BitVec.ofNat 32 u.toNat <<< sh)) (CTy.int .u32)) fs) ctx [])
        env blks m os k) Φ) :
    WP prog cfg ext n
      (.running (.expr (.ret (.rval (Val.int .i32 (BitVec.ofInt 32 sh)) (CTy.int .i32))
        (.binRhsF .shl (Val.int .u32 (BitVec.ofNat 32 u.toNat)) (CTy.int .u32) :: fs)) ctx []) env blks m os k) Φ := by
  have hstep : applyBinary cfg prog.tags m .shl (Val.int .u32 (BitVec.ofNat 32 u.toNat)) (CTy.int .u32)
      (Val.int .i32 (BitVec.ofInt 32 sh)) (CTy.int .i32) =
      some (Val.int .u32 (BitVec.ofNat 32 u.toNat <<< sh), CTy.int .u32) := by
    have hbv : BitVec.ofNat 32 (BitVec.ofNat 32 u.toNat).toNat = BitVec.ofNat 32 u.toNat := by
      apply BitVec.eq_of_toNat_eq; simp
    rcases hsh with rfl | rfl | rfl
    · change some (Val.int .u32 (BitVec.ofInt 32 ((BitVec.ofNat 32 u.toNat).toNat : Int) <<< 8), CTy.int .u32) = _
      rw [BitVec.ofInt_natCast, hbv]
    · change some (Val.int .u32 (BitVec.ofInt 32 ((BitVec.ofNat 32 u.toNat).toNat : Int) <<< 16), CTy.int .u32) = _
      rw [BitVec.ofInt_natCast, hbv]
    · change some (Val.int .u32 (BitVec.ofInt 32 ((BitVec.ofNat 32 u.toNat).toNat : Int) <<< 24), CTy.int .u32) = _
      rw [BitVec.ofInt_natCast, hbv]
  exact WP.of_exprPure (by dsimp only [stepExprPure]; rw [hstep]; rfl) hk

private theorem wp_bitor_u32_u32 {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    {m : Mem} {os : OSState} {env : Env} {blks : List BlockId} {fs : List ExprFrame}
    {ctx : ExprCtx} {k : Cont} {Φ : Val → Mem → OSState → Prop}
    {lhs rhs : BitVec 32}
    (hk : WP prog cfg ext n
      (.running (.expr (.ret (.rval (Val.int .u32 (lhs ||| rhs)) (CTy.int .u32)) fs) ctx [])
        env blks m os k) Φ) :
    WP prog cfg ext n
      (.running (.expr (.ret (.rval (Val.int .u32 rhs) (CTy.int .u32))
        (.binRhsF .bitOr (Val.int .u32 lhs) (CTy.int .u32) :: fs)) ctx []) env blks m os k) Φ := by
  have hstep : applyBinary cfg prog.tags m .bitOr (Val.int .u32 lhs) (CTy.int .u32)
      (Val.int .u32 rhs) (CTy.int .u32) = some (Val.int .u32 (lhs ||| rhs), CTy.int .u32) := by
    change some (Val.int .u32 (BitVec.ofInt 32 (lhs.toNat : Int) ||| BitVec.ofInt 32 (rhs.toNat : Int)), CTy.int .u32) = _
    have hl : BitVec.ofNat 32 lhs.toNat = lhs := by apply BitVec.eq_of_toNat_eq; simp
    have hr : BitVec.ofNat 32 rhs.toNat = rhs := by apply BitVec.eq_of_toNat_eq; simp
    rw [BitVec.ofInt_natCast, BitVec.ofInt_natCast, hl, hr]
  exact WP.of_exprPure (by dsimp only [stepExprPure]; rw [hstep]; rfl) hk

private theorem wp_bitor_u32_u8 {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    {m : Mem} {os : OSState} {env : Env} {blks : List BlockId} {fs : List ExprFrame}
    {ctx : ExprCtx} {k : Cont} {Φ : Val → Mem → OSState → Prop}
    {lhs : BitVec 32} {u : UInt8}
    (hk : WP prog cfg ext n
      (.running (.expr (.ret (.rval (Val.int .u32 (lhs ||| BitVec.ofNat 32 u.toNat)) (CTy.int .u32)) fs) ctx [])
        env blks m os k) Φ) :
    WP prog cfg ext n
      (.running (.expr (.ret (.rval (Val.int .u8 u.toBitVec) (CTy.int .u8).decay)
        (.binRhsF .bitOr (Val.int .u32 lhs) (CTy.int .u32) :: fs)) ctx []) env blks m os k) Φ := by
  have hstep : applyBinary cfg prog.tags m .bitOr (Val.int .u32 lhs) (CTy.int .u32)
      (Val.int .u8 u.toBitVec) (CTy.int .u8).decay =
      some (Val.int .u32 (lhs ||| BitVec.ofNat 32 u.toNat), CTy.int .u32) := by
    change some (Val.int .u32 (BitVec.ofInt 32 (lhs.toNat : Int) ||| BitVec.ofInt 32 (u.toBitVec.toNat : Int)), CTy.int .u32) = _
    have hl : BitVec.ofNat 32 lhs.toNat = lhs := by apply BitVec.eq_of_toNat_eq; simp
    rw [BitVec.ofInt_natCast, BitVec.ofInt_natCast, hl]
    rfl
  exact WP.of_exprPure (by dsimp only [stepExprPure]; rw [hstep]; rfl) hk

/-! ## 2. `AMF_DecodeBoolean` -/

def decodeBoolSpec (tags : TypeEnv) : PCMFnSpec where
  paramTys := amfTU_fn_AMF_DecodeBoolean.params.map (·.ty)
  retTy := amfTU_fn_AMF_DecodeBoolean.retTy
  ghost := BlockId × Nat × UInt8
  pre := fun g args =>
    let (b, o, u) := g
    ⌜args = [.ptr b (Int64.ofInt (o : Int))] ∧ o + 1 < ptrDiffLimit⌝ ∗
    PointsTo tags b o Frac.half (.const_ (.int .i8)) (Val.int .i8 u.toBitVec)
  post := fun g _ rv =>
    let (b, o, u) := g
    ⌜rv = Val.int .i32 (if u == 0 then 0 else 1)⌝ ∗
    PointsTo tags b o Frac.half (.const_ (.int .i8)) (Val.int .i8 u.toBitVec)

theorem decodeBoolean_body {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "AMF_DecodeBoolean" amfTU_fn_AMF_DecodeBoolean (decodeBoolSpec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b, o, u⟩
  have ⟨⟨heq, _hlim⟩, _hSt⟩ := PCMSt.elim_pure_sep_right _hSt
  injection heq with h1; subst h1
  iterate 9 pcm_step
  have hcast : ∀ bv : BitVec IntKind.i32.bits, castVal _m (.int .i32) (Val.int .i32 bv) = some (Val.int .i32 bv) := by
    intro bv; unfold castVal ofIntCast
    simp only [CTy.unqual, CTy.isVoid, CTy.intKind?, Bool.false_eq_true, ↓reduceIte, IntKind.signed]
    exact congrArg (fun x => some (Val.int .i32 x)) (BitVec.ofInt_toInt (x := bv))
  refine WP.return_val_pcm rfl rfl (hcast _) rfl (by pcm_free_stack) fun _hPost => ?_
  refine hk _ _ _ (_hPost.conseq (psep_pure_intro_left ?_ (Entails.refl _))) trivial
  congr 1
  change (if decide ((BitVec.ofInt 32 u.toBitVec.toInt).toInt != 0) = true then (1 : BitVec 32) else 0) = _
  have hlt : u.toBitVec.toNat < 256 := u.toBitVec.isLt
  have hu : (BitVec.ofInt 32 u.toBitVec.toInt).toInt = u.toBitVec.toInt :=
    BitVec.toInt_ofInt_eq_self (w := 32) (by decide)
      (by rw [BitVec.toInt_eq_toNat_cond]; split <;> omega)
      (by rw [BitVec.toInt_eq_toNat_cond]; split <;> omega)
  rw [hu]
  by_cases hu0 : u = 0
  · subst hu0; rfl
  · have hne : u.toBitVec.toNat ≠ 0 := fun h0 => hu0 (UInt8.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq h0))
    have hneI : u.toBitVec.toInt ≠ 0 := by rw [BitVec.toInt_eq_toNat_cond]; split <;> omega
    simp [hu0, hneI]; rfl

theorem decodeBoolean_valid {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler}
    (hfn : prog.fns "AMF_DecodeBoolean" = some amfTU_fn_AMF_DecodeBoolean) :
    ∀ n, PCMFnValid prog cfg ext n "AMF_DecodeBoolean" (decodeBoolSpec prog.tags) :=
  pcm_fnValid_of_body hfn ⟨rfl, rfl, rfl⟩ fun _ => decodeBoolean_body

/-! ## 3. `AMF_DecodeInt16` -/

def decodeInt16Spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := amfTU_fn_AMF_DecodeInt16.params.map (·.ty)
  retTy := amfTU_fn_AMF_DecodeInt16.retTy
  ghost := BlockId × Nat × UInt8 × UInt8
  pre := fun g args =>
    let (b, o, b0, b1) := g
    ⌜args = [.ptr b (Int64.ofInt (o : Int))] ∧ o + 2 < ptrDiffLimit⌝ ∗
    PointsTo tags b o Frac.half (.int .u8) (Val.int .u8 b0.toBitVec) ∗
    PointsTo tags b (o + 1) Frac.half (.int .u8) (Val.int .u8 b1.toBitVec)
  post := fun g _ rv =>
    let (b, o, b0, b1) := g
    ⌜rv = Val.int .u16 (BitVec.ofNat 16 (b0.toNat * 256 + b1.toNat))⌝ ∗
    PointsTo tags b o Frac.half (.int .u8) (Val.int .u8 b0.toBitVec) ∗
    PointsTo tags b (o + 1) Frac.half (.int .u8) (Val.int .u8 b1.toBitVec)

theorem decodeInt16_body {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "AMF_DecodeInt16" amfTU_fn_AMF_DecodeInt16 (decodeInt16Spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b, o, b0, b1⟩
  have ⟨⟨heq, _hlim⟩, _hSt⟩ := PCMSt.elim_pure_sep_right _hSt
  injection heq with h1; subst h1
  pcm_steps
  refine wp_shl_u8_i32 (Or.inl rfl) ?_
  refine WP.of_exprPure rfl (WP.of_exprPure rfl ?_)
  iterate 4 pcm_step
  refine wp_bitor_i32_u8 ?_
  have hval : (BitVec.ofInt 32 (b0.toNat * 2 ^ 8) ||| BitVec.ofInt 32 b1.toNat) =
      BitVec.ofInt 32 (b0.toNat * 256 + b1.toNat) := by
    apply BitVec.eq_of_toInt_eq
    have h16 := be16_bv b0 b1
    have hb0 : b0.toNat < 256 := b0.toBitVec.isLt
    have hb1 : b1.toNat < 256 := b1.toBitVec.isLt
    rw [show (2 ^ 8 : Int) = 256 by decide, h16]
    exact (BitVec.toInt_ofInt_eq_self (w := 32) (by decide) (by omega) (by omega)).symm
  rw [hval]
  have hcast : castVal _mLocal (.int .u16) (Val.int .i32 (BitVec.ofInt 32 (b0.toNat * 256 + b1.toNat))) =
      some (Val.int .u16 (BitVec.ofNat 16 (b0.toNat * 256 + b1.toNat))) := by
    have hb0 : b0.toNat < 256 := b0.toBitVec.isLt
    have hb1 : b1.toNat < 256 := b1.toBitVec.isLt
    have hto32 : (BitVec.ofInt 32 (b0.toNat * 256 + b1.toNat : Int)).toInt = (b0.toNat * 256 + b1.toNat : Int) :=
      BitVec.toInt_ofInt_eq_self (w := 32) (by decide) (by omega) (by omega)
    unfold castVal ofIntCast
    simp only [CTy.unqual, CTy.isVoid, CTy.intKind?, Bool.false_eq_true, ↓reduceIte,
      IntKind.signed, IntKind.bits, hto32]
    rw [show ((b0.toNat : Int) * 256 + (b1.toNat : Int)) = ((b0.toNat * 256 + b1.toNat : Nat) : Int) by omega,
      BitVec.ofInt_natCast]
  refine WP.assign_stackSlotUninit rfl rfl rfl rfl hcast _hSt fun _m1 _hSt => ?_
  pcm_steps

theorem decodeInt16_valid {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler}
    (hfn : prog.fns "AMF_DecodeInt16" = some amfTU_fn_AMF_DecodeInt16) :
    ∀ n, PCMFnValid prog cfg ext n "AMF_DecodeInt16" (decodeInt16Spec prog.tags) :=
  pcm_fnValid_of_body hfn ⟨rfl, rfl, rfl⟩ fun _ => decodeInt16_body

/-! ## 4. `AMF_DecodeInt24` -/

def decodeInt24Spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := amfTU_fn_AMF_DecodeInt24.params.map (·.ty)
  retTy := amfTU_fn_AMF_DecodeInt24.retTy
  ghost := BlockId × Nat × UInt8 × UInt8 × UInt8
  pre := fun g args =>
    let (b, o, b0, b1, b2) := g
    ⌜args = [.ptr b (Int64.ofInt (o : Int))] ∧ o + 3 < ptrDiffLimit⌝ ∗
    PointsTo tags b o Frac.half (.int .u8) (Val.int .u8 b0.toBitVec) ∗
    PointsTo tags b (o + 1) Frac.half (.int .u8) (Val.int .u8 b1.toBitVec) ∗
    PointsTo tags b (o + 2) Frac.half (.int .u8) (Val.int .u8 b2.toBitVec)
  post := fun g _ rv =>
    let (b, o, b0, b1, b2) := g
    ⌜rv = Val.int .u32 (BitVec.ofNat 32 ((b0.toNat * 256 + b1.toNat) * 256 + b2.toNat))⌝ ∗
    PointsTo tags b o Frac.half (.int .u8) (Val.int .u8 b0.toBitVec) ∗
    PointsTo tags b (o + 1) Frac.half (.int .u8) (Val.int .u8 b1.toBitVec) ∗
    PointsTo tags b (o + 2) Frac.half (.int .u8) (Val.int .u8 b2.toBitVec)

theorem decodeInt24_body {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "AMF_DecodeInt24" amfTU_fn_AMF_DecodeInt24 (decodeInt24Spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b, o, b0, b1, b2⟩
  have ⟨⟨heq, _hlim⟩, _hSt⟩ := PCMSt.elim_pure_sep_right _hSt
  injection heq with h1; subst h1
  pcm_steps
  refine wp_shl_u8_i32 (Or.inr rfl) ?_
  refine WP.of_exprPure rfl (WP.of_exprPure rfl (WP.of_exprPure rfl (WP.of_exprPure rfl ?_)))
  iterate 5 pcm_step
  refine WP.of_exprPure rfl ?_
  refine wp_shl_u8_i32 (Or.inl rfl) ?_
  refine wp_bitor_i32_i32 ?_
  refine WP.of_exprPure rfl ?_
  iterate 5 pcm_step
  refine wp_bitor_i32_u8 ?_
  have hval : ((BitVec.ofInt 32 (b0.toNat * 2 ^ 16) ||| BitVec.ofInt 32 (b1.toNat * 2 ^ 8)) |||
      BitVec.ofInt 32 b2.toNat) =
      BitVec.ofInt 32 ((b0.toNat * 256 + b1.toNat) * 256 + b2.toNat) := by
    apply BitVec.eq_of_toInt_eq
    have h24 := be24_bv b0 b1 b2
    have hb0 : b0.toNat < 256 := b0.toBitVec.isLt
    have hb1 : b1.toNat < 256 := b1.toBitVec.isLt
    have hb2 : b2.toNat < 256 := b2.toBitVec.isLt
    rw [show (2 ^ 16 : Int) = 65536 by decide, show (2 ^ 8 : Int) = 256 by decide, h24]
    exact (BitVec.toInt_ofInt_eq_self (w := 32) (by decide) (by omega) (by omega)).symm
  rw [hval]
  have hcast : castVal _mLocal (.int .u32) (Val.int .i32 (BitVec.ofInt 32 ((b0.toNat * 256 + b1.toNat) * 256 + b2.toNat))) =
      some (Val.int .u32 (BitVec.ofNat 32 ((b0.toNat * 256 + b1.toNat) * 256 + b2.toNat))) := by
    have hb0 : b0.toNat < 256 := b0.toBitVec.isLt
    have hb1 : b1.toNat < 256 := b1.toBitVec.isLt
    have hb2 : b2.toNat < 256 := b2.toBitVec.isLt
    have hto32 : (BitVec.ofInt 32 ((b0.toNat * 256 + b1.toNat) * 256 + b2.toNat : Int)).toInt =
        ((b0.toNat * 256 + b1.toNat) * 256 + b2.toNat : Int) :=
      BitVec.toInt_ofInt_eq_self (w := 32) (by decide) (by omega) (by omega)
    unfold castVal ofIntCast
    simp only [CTy.unqual, CTy.isVoid, CTy.intKind?, Bool.false_eq_true, ↓reduceIte,
      IntKind.signed, IntKind.bits, hto32]
    rw [show (((b0.toNat : Int) * 256 + (b1.toNat : Int)) * 256 + (b2.toNat : Int)) =
        (((b0.toNat * 256 + b1.toNat) * 256 + b2.toNat : Nat) : Int) by omega,
      BitVec.ofInt_natCast]
  refine WP.assign_stackSlotUninit rfl rfl rfl rfl hcast _hSt fun _m1 _hSt => ?_
  pcm_steps

theorem decodeInt24_valid {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler}
    (hfn : prog.fns "AMF_DecodeInt24" = some amfTU_fn_AMF_DecodeInt24) :
    ∀ n, PCMFnValid prog cfg ext n "AMF_DecodeInt24" (decodeInt24Spec prog.tags) :=
  pcm_fnValid_of_body hfn ⟨rfl, rfl, rfl⟩ fun _ => decodeInt24_body

/-! ## 5. `AMF_DecodeInt32` -/

def decodeInt32Spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := amfTU_fn_AMF_DecodeInt32.params.map (·.ty)
  retTy := amfTU_fn_AMF_DecodeInt32.retTy
  ghost := BlockId × Nat × UInt8 × UInt8 × UInt8 × UInt8
  pre := fun g args =>
    let (b, o, b0, b1, b2, b3) := g
    ⌜args = [.ptr b (Int64.ofInt (o : Int))] ∧ o + 4 < ptrDiffLimit⌝ ∗
    PointsTo tags b o Frac.half (.int .u8) (Val.int .u8 b0.toBitVec) ∗
    PointsTo tags b (o + 1) Frac.half (.int .u8) (Val.int .u8 b1.toBitVec) ∗
    PointsTo tags b (o + 2) Frac.half (.int .u8) (Val.int .u8 b2.toBitVec) ∗
    PointsTo tags b (o + 3) Frac.half (.int .u8) (Val.int .u8 b3.toBitVec)
  post := fun g _ rv =>
    let (b, o, b0, b1, b2, b3) := g
    ⌜rv = Val.int .u32 (BitVec.ofNat 32 (((b0.toNat * 256 + b1.toNat) * 256 + b2.toNat) * 256 + b3.toNat))⌝ ∗
    PointsTo tags b o Frac.half (.int .u8) (Val.int .u8 b0.toBitVec) ∗
    PointsTo tags b (o + 1) Frac.half (.int .u8) (Val.int .u8 b1.toBitVec) ∗
    PointsTo tags b (o + 2) Frac.half (.int .u8) (Val.int .u8 b2.toBitVec) ∗
    PointsTo tags b (o + 3) Frac.half (.int .u8) (Val.int .u8 b3.toBitVec)

theorem decodeInt32_body {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "AMF_DecodeInt32" amfTU_fn_AMF_DecodeInt32 (decodeInt32Spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b, o, b0, b1, b2, b3⟩
  have ⟨⟨heq, _hlim⟩, _hSt⟩ := PCMSt.elim_pure_sep_right _hSt
  injection heq with h1; subst h1
  iterate 28 pcm_step
  refine wp_cast_u8_u32 ?_
  refine WP.of_exprPure rfl (WP.of_exprPure rfl ?_)
  refine wp_shl_u32 (Or.inr (Or.inr rfl)) ?_
  refine WP.of_exprPure rfl (WP.of_exprPure rfl (WP.of_exprPure rfl (WP.of_exprPure rfl (WP.of_exprPure rfl ?_))))
  iterate 4 pcm_step
  refine wp_cast_u8_u32 ?_
  refine WP.of_exprPure rfl (WP.of_exprPure rfl ?_)
  refine wp_shl_u32 (Or.inr (Or.inl rfl)) ?_
  refine wp_bitor_u32_u32 ?_
  refine WP.of_exprPure rfl (WP.of_exprPure rfl (WP.of_exprPure rfl (WP.of_exprPure rfl ?_)))
  iterate 5 pcm_step
  refine wp_cast_u8_u32 ?_
  refine WP.of_exprPure rfl (WP.of_exprPure rfl ?_)
  refine wp_shl_u32 (Or.inl rfl) ?_
  refine wp_bitor_u32_u32 ?_
  refine WP.of_exprPure rfl ?_
  iterate 5 pcm_step
  refine wp_bitor_u32_u8 ?_
  have hval : ((((BitVec.ofNat 32 b0.toNat <<< 24) ||| (BitVec.ofNat 32 b1.toNat <<< 16)) |||
      (BitVec.ofNat 32 b2.toNat <<< 8)) ||| BitVec.ofNat 32 b3.toNat) =
      BitVec.ofNat 32 (((b0.toNat * 256 + b1.toNat) * 256 + b2.toNat) * 256 + b3.toNat) := by
    apply BitVec.eq_of_toNat_eq
    rw [be32_nat]
    have h0 : b0.toNat < 256 := b0.toBitVec.isLt
    have h1 : b1.toNat < 256 := b1.toBitVec.isLt
    have h2 : b2.toNat < 256 := b2.toBitVec.isLt
    have h3 : b3.toNat < 256 := b3.toBitVec.isLt
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  rw [hval]
  have hcast : castVal _mLocal (.int .u32) (Val.int .u32 (BitVec.ofNat 32 (((b0.toNat * 256 + b1.toNat) * 256 + b2.toNat) * 256 + b3.toNat))) =
      some (Val.int .u32 (BitVec.ofNat 32 (((b0.toNat * 256 + b1.toNat) * 256 + b2.toNat) * 256 + b3.toNat))) := by
    unfold castVal ofIntCast
    simp only [CTy.unqual, CTy.isVoid, CTy.intKind?, Bool.false_eq_true, ↓reduceIte,
      IntKind.signed, IntKind.bits, BitVec.ofInt_natCast]
    congr 2; apply BitVec.eq_of_toNat_eq; simp
  refine WP.assign_stackSlotUninit rfl rfl rfl rfl hcast _hSt fun _m1 _hSt => ?_
  pcm_steps

theorem decodeInt32_valid {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler}
    (hfn : prog.fns "AMF_DecodeInt32" = some amfTU_fn_AMF_DecodeInt32) :
    ∀ n, PCMFnValid prog cfg ext n "AMF_DecodeInt32" (decodeInt32Spec prog.tags) :=
  pcm_fnValid_of_body hfn ⟨rfl, rfl, rfl⟩ fun _ => decodeInt32_body

/-! ## 6. Frame-Half Bridge Helpers & Linked Safety Theorems (4 Decoders) -/

private theorem pcmSt_bytes_half {m : Mem} {b o : Nat} {blk : Block} {bs : List UInt8}
    (hb : m.blocks b = some blk)
    (hhi : o + bs.length ≤ blk.size)
    (hget : ∀ i (hi : i < bs.length), blk.bytes (o + i) = .byte (bs[i]'hi)) :
    PCMSt m (BlockInfo b (BlockMeta.ofBlock blk) ∗ PointsToRaw b o Frac.half (bs.map .byte))
      (frameHalfPCM m (fun _ => False)) := by
  refine add_blockInfo_frameHalf hb ?_
  let h := Heaplet.bytesSlice b o Frac.half (bs.map .byte)
  have hc : Heaplet.Compat h (frameHalfPCM m (fun _ => False)) := by
    refine ⟨?_, (fun _ _ _ e _ => by cases e), fun _ => Or.inl rfl⟩
    intro ⟨x, i⟩ q1 v1 q2 v2 e1 e2
    simp only [h, Heaplet.bytesSlice, List.length_map] at e1
    split at e1
    · next hcond =>
      obtain ⟨rfl, hlo, hlt⟩ := hcond
      injection e1 with hqv; obtain ⟨rfl, rfl⟩ := Prod.mk.inj hqv
      have hidx : i - o < bs.length := by omega
      have hv1 : blk.bytes i = .byte (bs[i - o]'hidx) := by
        have := hget (i - o) hidx; rwa [Nat.add_sub_cancel' hlo] at this
      simp only [frameHalfPCM, C99.Logic.frameOutside, ↓reduceIte, hb] at e2
      have hilt : i < blk.size := by omega
      simp only [hilt, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at e2
      obtain ⟨rfl, rfl⟩ := e2
      exact ⟨Frac.half_compat, by simp [hv1]⟩
    · cases e1
  have hv : Heaplet.ValidIn m h := by
    refine ⟨?_, (fun _ _ e => by cases e), (fun _ _ _ e => by cases e)⟩
    intro x i q w e
    simp only [h, Heaplet.bytesSlice, List.length_map] at e
    split at e
    · next hcond =>
      obtain ⟨rfl, hlo, hlt⟩ := hcond
      injection e with hqv; obtain ⟨_, rfl⟩ := Prod.mk.inj hqv
      have hidx : i - o < bs.length := by omega
      refine ⟨blk, hb, by omega, ?_⟩
      have := hget (i - o) hidx
      rw [Nat.add_sub_cancel' hlo] at this
      simp [this]
    · cases e
  exact ⟨h, rfl, hc, (Heaplet.ValidIn.op_iff hc).mpr ⟨hv, validIn_frameHalfPCM m _⟩⟩

private theorem readBytes_of_readable_get {m : Mem} {p : Val} {n : Nat} (hr : Readable m p n) :
    ∃ (b : BlockId) (o : Nat) (blk : Block) (bs : List UInt8),
      p = .ptr b (Int64.ofInt (o : Int)) ∧ m.blocks b = some blk ∧
      o + n < ptrDiffLimit ∧ o + n ≤ blk.size ∧
      bs.length = n ∧ (∀ i (hi : i < bs.length), blk.bytes (o + i) = .byte (bs[i]'hi)) ∧
      m.readBytes b (Int64.ofInt (o : Int)) n = some (bs.map .byte) := by
  obtain ⟨b, off, blk, rfl, hmb, hin, hbytes⟩ := hr
  obtain ⟨hlo, hhi⟩ := inBounds_iff.mp hin
  have hcast := int64_ofInt_toNat_self hlo
  have hlim : off.toInt.toNat + n < ptrDiffLimit := by have := blk.sizeLt; omega
  let bs : List UInt8 := (List.range n).map fun i =>
    match blk.bytes (off.toInt.toNat + i) with | .byte u => u | _ => 0
  have hlen : bs.length = n := by simp [bs]
  have hget : ∀ i (hi : i < bs.length), blk.bytes (off.toInt.toNat + i) = .byte (bs[i]'hi) := by
    intro i hi
    have hin' : i < n := hlen ▸ hi
    obtain ⟨u, hu⟩ := hbytes i hin'
    simp only [bs, List.getElem_map, List.getElem_range, hu]
  have hrb : m.readBytes b (Int64.ofInt (off.toInt.toNat : Int)) n = some (bs.map .byte) := by
    rw [hcast]
    unfold Mem.readBytes
    simp only [hmb, hin, guard_true, bind, Option.bind, pure, Pure.pure, Option.some.injEq]
    apply List.ext_getElem
    · simp [bs]
    · intro i h1 _
      simp only [List.getElem_map, List.getElem_range]
      have hi : i < bs.length := by simp [bs] at h1 ⊢; exact h1
      rw [hget i hi]
  exact ⟨b, off.toInt.toNat, blk, bs, congrArg (Val.ptr b) hcast.symm, hmb, hlim, hhi, hlen, hget, hrb⟩

private theorem castVal_int_self {m : Mem} {k : IntKind} {bv : BitVec k.bits} :
    castVal m (.int k) (.int k bv) = some (.int k bv) := by
  unfold castVal ofIntCast
  simp only [CTy.unqual, CTy.isVoid, CTy.intKind?, Bool.false_eq_true, ↓reduceIte]
  cases k <;> (
    dsimp only [IntKind.signed]
    congr 2
    first
    | exact BitVec.ofInt_toInt
    | (apply BitVec.eq_of_toNat_eq; simp))

private theorem amf_ro_bridge_common {prog : Prog} {env : Env} {m0 m : Mem} {os0 os : OSState}
    {fnName : String} {fn : FnDef} {S : PCMFnSpec} {args : List Val} {g : S.ghost}
    {Post : Val → Mem → OSState → Prop}
    (hInit : AmfInit prog env m0 os0)
    (hdbg : ∀ bd td, env.lookup "RTMP_debuglevel" = some (bd, td) → LibGlobals os0.errnoBlk m0 bd)
    (hlg : LogGlobals prog.tags env os0.errnoBlk m0 m)
    (hfn : baseProg.fns fnName = some fn)
    (hproto : baseProg.fnProtos fnName = some (S.retTy, S.paramTys, S.variadic))
    (hco : coerceCallArgs m S.paramTys S.variadic (args.map (·, .void)) = some args)
    (hnv : S.retTy.isVoid = false)
    (hbodyOk : stmtOk (fun _ => false) fn.body = true)
    (hValid : ∀ n, PCMFnValid prog strict emptyExt n fnName S)
    (hpre : PCMSt m (S.pre g args) (frameHalfPCM m (fun _ => False)))
    (hpreOS : S.preOS g args os)
    (hpostCast : ∀ rv m' os', PCMSt m' (S.post g args rv) (frameHalfPCM m (fun _ => False)) →
      S.postOS g args os rv os' →
      castVal m' S.retTy rv = some rv ∧ Post rv m' os')
    (h1 : fnName ≠ "RTMP_LogSetOutput") (h2 : fnName ≠ "RTMP_LogSetLevel")
    (h3 : fnName ≠ "RTMP_LogSetCallback") (h4 : fnName ≠ "RTMP_LogGetLevel") :
    ∃ s, callState prog env m os fnName args = some s ∧
      Safe prog strict parseurlExt s ∧ TerminatesSafely prog strict parseurlExt s ∧
      ∀ rv m' os', Star (Step prog strict parseurlExt) s (.returned rv m' os') →
        Post rv m' os' ∧
        LogEffect prog.tags env m m' fnName args rv ∧
        FramePreserved m m' (fun b => LogModified env fnName b ∨ False) ∧
        LogGlobals prog.tags env os0.errnoBlk m0 m' := by
  obtain ⟨_, _, hfns, hprotos, _, _, _, _, _, _⟩ := hInit
  have hfn' : prog.fns fnName = some fn := hfns ▸ hfn
  have hproto' : prog.fnProtos fnName = some (S.retTy, S.paramTys, S.variadic) := hprotos ▸ hproto
  have hValid' : ∀ n, PCMFnValid prog strict (restrictExt Libc.ExtStep []) n fnName S := by
    simpa [emptyExt] using hValid
  obtain ⟨s, hs, hsafe, hterm, hres⟩ :=
    bridge_call_nonvoid_parseurl (extSyms := []) (allowed := fun _ => False) (ok := fun _ => false)
      (Post := Post)
      (fun _ h => by cases h) hfn' hproto' hco hnv
      emptyExt_oob (emptyExt_newBlocksOk _)
      hbodyOk (fun _ _ => rfl)
      (fun _ h => by cases h) (fun _ h => by cases h) (fun _ h => by cases h)
      hValid' hpre hpreOS hpostCast
  refine ⟨s, hs, hsafe, hterm, fun rv m' os' hstar => ?_⟩
  obtain ⟨_, hP, hFr⟩ := hres rv m' os' hstar
  exact ⟨hP, logEffect_amf_trivial h1 h2 h3 h4,
    framePreserved_weaken_right hFr,
    logGlobals_preserved_of_frame hlg hFr (fun _ h => False.elim h) hdbg⟩

theorem decodeBoolean_linked {prog : Prog} {env : Env} {m0 m : Mem} {os0 os : OSState} {args : List Val}
    (hInit : AmfInit prog env m0 os0)
    (hdbg : ∀ bd td, env.lookup "RTMP_debuglevel" = some (bd, td) → LibGlobals os0.errnoBlk m0 bd)
    (hlg : LogGlobals prog.tags env os0.errnoBlk m0 m)
    (hlen : args.length = AMF_DecodeBoolean_contract.paramTys.length)
    (hpre : AMF_DecodeBoolean_contract.pre prog.tags (LibGlobals os0.errnoBlk m0) () m args) :
    ∃ s, callState prog env m os "AMF_DecodeBoolean" args = some s ∧
      Safe prog strict parseurlExt s ∧ TerminatesSafely prog strict parseurlExt s ∧
      ∀ rv m' os', Star (Step prog strict parseurlExt) s (.returned rv m' os') →
        ValHasCTy AMF_DecodeBoolean_contract.retTy rv ∧
        AMF_DecodeBoolean_contract.post prog.tags (LibGlobals os0.errnoBlk m0) () m args rv m' () ∧
        LogEffect prog.tags env m m' "AMF_DecodeBoolean" args rv ∧
        FramePreserved m m' (fun b => LogModified env "AMF_DecodeBoolean" b ∨
          AMF_DecodeBoolean_contract.modSet prog.tags (LibGlobals os0.errnoBlk m0) () m args b) ∧
        LogGlobals prog.tags env os0.errnoBlk m0 m' := by
  obtain ⟨data, rfl⟩ : ∃ a, args = [a] := by
    rcases args with _ | ⟨a, _ | _⟩ <;> first | exact ⟨a, rfl⟩ | cases hlen
  have hrd : Readable m data 1 := by simpa [AMF_DecodeBoolean_contract, AmfRd1] using hpre
  obtain ⟨b, o, blk, bs, rfl, hmb, hlim, hhi, hblen, hget, _⟩ := readBytes_of_readable_get hrd
  obtain ⟨u, rfl⟩ : ∃ u, bs = [u] := by
    rcases bs with _ | ⟨u, _ | _⟩ <;> first | exact ⟨u, rfl⟩ | cases hblen
  have hSt0 := pcmSt_bytes_half hmb (by simpa using hhi) (fun i hi => hget i hi)
  have hPrePCM : PCMSt m ((decodeBoolSpec prog.tags).pre (b, o, u) [.ptr b (Int64.ofInt (o : Int))])
      (frameHalfPCM m (fun _ => False)) := by
    refine hSt0.conseq ?_
    exact psep_pure_intro_left ⟨rfl, hlim⟩ (const_i8_pointsTo_of_byte (bm := BlockMeta.ofBlock blk) (by change o + 1 ≤ blk.size; exact hhi))
  have hco : coerceCallArgs m (decodeBoolSpec prog.tags).paramTys false
      [(.ptr b (Int64.ofInt (o : Int)), .void)] = some [.ptr b (Int64.ofInt (o : Int))] := by
    simp [decodeBoolSpec, amfTU_fn_AMF_DecodeBoolean, coerceCallArgs, castVal, CTy.unqual, CTy.isVoid, CTy.intKind?]
  obtain ⟨s, hs, hsafe, hterm, hres⟩ := amf_ro_bridge_common
    (Post := fun rv m' _ => ValHasCTy AMF_DecodeBoolean_contract.retTy rv ∧
      AMF_DecodeBoolean_contract.post prog.tags (LibGlobals os0.errnoBlk m0) () m [.ptr b (Int64.ofInt (o : Int))] rv m' ())
    hInit hdbg hlg fn_DecodeBoolean proto_DecodeBoolean
    hco rfl (by cbv) (decodeBoolean_valid (hInit.2.2.1 ▸ fn_DecodeBoolean)) hPrePCM trivial
    (fun rv m' os' hPost _ => by
      obtain ⟨rfl, hPt⟩ := pcm_elim_pure_left hPost
      have henc : encodeTyped? (.const_ (.int .i8)) (.int .i8 u.toBitVec) = some [.byte u] := by
        unfold encodeTyped? scalarKind? encodeScalar? Mem.encodeInt
        simp only [CTy.unqual, Option.bind, ↓reduceDIte, IntKind.bytes, IntKind.bits]
        change some [MemByte.byte (UInt8.ofNat ((u.toBitVec.toNat >>> 0) % 256))] = some [.byte u]
        congr 3; apply UInt8.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq; simp
      have hEx := hPt.conseq (PointsTo_to_raw henc)
      obtain ⟨bm', hEx'⟩ := pcm_elim_exists hEx
      obtain ⟨⟨_, hhi'⟩, hRaw⟩ := pcm_elim_pure_left hEx'
      obtain ⟨_, _, _, hrb'⟩ := readBytes_of_raw_ne (b := b) (q := Frac.half) (R := pemp)
        (by simp) hlim hhi' (hRaw.conseq (psep_mono_right (psep_emp_right _).mpr))
      refine ⟨castVal_int_self, ⟨⟨_, rfl⟩, ?_⟩⟩
      simp only [AMF_DecodeBoolean_contract, AmfDecBoolPost]
      refine ⟨b, Int64.ofInt (o : Int), u, rfl, hrb', ?_⟩
      split <;> rfl)
    (by decide) (by decide) (by decide) (by decide)
  refine ⟨s, hs, hsafe, hterm, fun rv m' os' hstar => ?_⟩
  obtain ⟨⟨hvt, hpost⟩, heff, hfr, hlg'⟩ := hres rv m' os' hstar
  exact ⟨hvt, hpost, heff, hfr, hlg'⟩

private theorem readBytes_of_u8_pointsTo {tags : TypeEnv} {m : Mem} {b o : Nat} {u : UInt8}
    {R : PProp} {F : Heaplet} (hlim : o + 1 < ptrDiffLimit)
    (hs : PCMSt m (PointsTo tags b o Frac.half (.int .u8) (Val.int .u8 u.toBitVec) ∗ R) F) :
    ∃ blk, m.blocks b = some blk ∧ o < blk.size ∧ blk.bytes o = .byte u := by
  have henc : encodeTyped? (.int .u8) (.int .u8 u.toBitVec) = some [.byte u] := by
    unfold encodeTyped? scalarKind? encodeScalar? Mem.encodeInt
    simp only [CTy.unqual, Option.bind, ↓reduceDIte, IntKind.bytes, IntKind.bits]
    change some [MemByte.byte (UInt8.ofNat ((u.toBitVec.toNat >>> 0) % 256))] = some [.byte u]
    congr 3; apply UInt8.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq; simp
  have hEx := hs.conseq (psep_mono_left (PointsTo_to_raw henc))
  obtain ⟨bm, hEx'⟩ := pcm_elim_exists_left hEx
  obtain ⟨⟨_, hhi⟩, hRaw⟩ := pcm_elim_pure_left (hEx'.conseq (psep_assoc _ _ _).mp)
  obtain ⟨blk, hmb, hmeta, hrb⟩ := readBytes_of_raw_ne (by simp) hlim hhi (hRaw.conseq (psep_assoc _ _ _).mp)
  simp only [List.length_singleton] at hhi hrb
  have hsz : blk.size = bm.size := by rw [← hmeta]; rfl
  have hto : (Int64.ofInt (o : Int)).toInt = (o : Int) := int64_ofNat_toInt (by omega)
  unfold Mem.readBytes at hrb
  have hin : Mem.inBounds blk (Int64.ofInt (o : Int)) 1 = true := by rw [inBounds_iff, hto, hsz]; omega
  simp only [hmb, hin, guard_true, bind, Option.bind, pure, Pure.pure, Option.some.injEq] at hrb
  have h0 : blk.bytes o = .byte u := by
    have := congrArg List.head? hrb
    simpa [hto] using this
  exact ⟨blk, hmb, by omega, h0⟩

theorem decodeInt16_linked {prog : Prog} {env : Env} {m0 m : Mem} {os0 os : OSState} {args : List Val}
    (hInit : AmfInit prog env m0 os0)
    (hdbg : ∀ bd td, env.lookup "RTMP_debuglevel" = some (bd, td) → LibGlobals os0.errnoBlk m0 bd)
    (hlg : LogGlobals prog.tags env os0.errnoBlk m0 m)
    (hlen : args.length = AMF_DecodeInt16_contract.paramTys.length)
    (hpre : AMF_DecodeInt16_contract.pre prog.tags (LibGlobals os0.errnoBlk m0) () m args) :
    ∃ s, callState prog env m os "AMF_DecodeInt16" args = some s ∧
      Safe prog strict parseurlExt s ∧ TerminatesSafely prog strict parseurlExt s ∧
      ∀ rv m' os', Star (Step prog strict parseurlExt) s (.returned rv m' os') →
        ValHasCTy AMF_DecodeInt16_contract.retTy rv ∧
        AMF_DecodeInt16_contract.post prog.tags (LibGlobals os0.errnoBlk m0) () m args rv m' () ∧
        LogEffect prog.tags env m m' "AMF_DecodeInt16" args rv ∧
        FramePreserved m m' (fun b => LogModified env "AMF_DecodeInt16" b ∨
          AMF_DecodeInt16_contract.modSet prog.tags (LibGlobals os0.errnoBlk m0) () m args b) ∧
        LogGlobals prog.tags env os0.errnoBlk m0 m' := by
  obtain ⟨data, rfl⟩ : ∃ a, args = [a] := by
    rcases args with _ | ⟨a, _ | _⟩ <;> first | exact ⟨a, rfl⟩ | cases hlen
  have hrd : Readable m data 2 := by simpa [AMF_DecodeInt16_contract, AmfRd2] using hpre
  obtain ⟨b, o, blk, bs, rfl, hmb, hlim, hhi, hblen, hget, _⟩ := readBytes_of_readable_get hrd
  obtain ⟨b0, b1, rfl⟩ : ∃ b0 b1, bs = [b0, b1] := by
    rcases bs with _ | ⟨b0, _ | ⟨b1, _ | _⟩⟩ <;> first | exact ⟨b0, b1, rfl⟩ | cases hblen
  have hSt0 := pcmSt_bytes_half hmb (by simpa using hhi) (fun i hi => hget i hi)
  have hPrePCM : PCMSt m ((decodeInt16Spec prog.tags).pre (b, o, b0, b1) [.ptr b (Int64.ofInt (o : Int))])
      (frameHalfPCM m (fun _ => False)) := by
    refine hSt0.conseq ?_
    refine psep_pure_intro_left ⟨rfl, hlim⟩ ?_
    have hsp := (PointsToRaw_cons b o Frac.half (.byte b0) [.byte b1]).mp
    refine (psep_mono (BlockInfo_dup_equiv b (BlockMeta.ofBlock blk)).mpr hsp).trans ?_
    have hre : (BlockInfo b (BlockMeta.ofBlock blk) ∗ BlockInfo b (BlockMeta.ofBlock blk)) ∗
        (PointsToRaw b o Frac.half [.byte b0] ∗ PointsToRaw b (o + 1) Frac.half [.byte b1]) ⊢
        (BlockInfo b (BlockMeta.ofBlock blk) ∗ PointsToRaw b o Frac.half [.byte b0]) ∗
        (BlockInfo b (BlockMeta.ofBlock blk) ∗ PointsToRaw b (o + 1) Frac.half [.byte b1]) := by pcm_cancel
    exact hre.trans (psep_mono
      (u8_pointsTo_of_byte (bm := BlockMeta.ofBlock blk) (by change o + 1 ≤ blk.size; omega))
      (u8_pointsTo_of_byte (bm := BlockMeta.ofBlock blk) (by change o + 1 + 1 ≤ blk.size; omega)))
  have hco : coerceCallArgs m (decodeInt16Spec prog.tags).paramTys false
      [(.ptr b (Int64.ofInt (o : Int)), .void)] = some [.ptr b (Int64.ofInt (o : Int))] := by
    simp [decodeInt16Spec, amfTU_fn_AMF_DecodeInt16, coerceCallArgs, castVal, CTy.unqual, CTy.isVoid, CTy.intKind?]
  obtain ⟨s, hs, hsafe, hterm, hres⟩ := amf_ro_bridge_common
    (Post := fun rv m' _ => ValHasCTy AMF_DecodeInt16_contract.retTy rv ∧
      AMF_DecodeInt16_contract.post prog.tags (LibGlobals os0.errnoBlk m0) () m [.ptr b (Int64.ofInt (o : Int))] rv m' ())
    hInit hdbg hlg fn_DecodeInt16 proto_DecodeInt16
    hco rfl (by cbv) (decodeInt16_valid (hInit.2.2.1 ▸ fn_DecodeInt16)) hPrePCM trivial
    (fun rv m' os' hPost _ => by
      obtain ⟨rfl, hPts⟩ := pcm_elim_pure_left hPost
      obtain ⟨blk0, hmb0, _, hb0'⟩ := readBytes_of_u8_pointsTo (by omega) hPts
      obtain ⟨blk1, hmb1, hhi1, hb1'⟩ := readBytes_of_u8_pointsTo (by omega) (hPts.conseq (psep_comm _ _).mp)
      rw [hmb0] at hmb1; cases hmb1
      have hto : (Int64.ofInt (o : Int)).toInt = (o : Int) := int64_ofNat_toInt (by omega)
      have hin : Mem.inBounds blk0 (Int64.ofInt (o : Int)) 2 = true := by rw [inBounds_iff, hto]; omega
      have hrb' : m'.readBytes b (Int64.ofInt (o : Int)) 2 = some [.byte b0, .byte b1] := by
        unfold Mem.readBytes
        simp only [hmb0, hin, guard_true, bind, Option.bind, pure, Pure.pure, Option.some.injEq]
        simp [List.range, List.range.loop, hto, hb0', hb1']
      refine ⟨castVal_int_self, ⟨⟨_, rfl⟩, ?_⟩⟩
      simp only [AMF_DecodeInt16_contract, AmfDec16Post, BeBytes]
      refine ⟨b, Int64.ofInt (o : Int), [b0, b1], rfl, hrb', rfl, ?_⟩
      have hb0lt : b0.toNat < 256 := b0.toBitVec.isLt
      have hb1lt : b1.toNat < 256 := b1.toBitVec.isLt
      change (0 * 256 + b0.toNat) * 256 + b1.toNat = (BitVec.ofNat 16 (b0.toNat * 256 + b1.toNat)).toNat
      rw [BitVec.toNat_ofNat]; omega)
    (by decide) (by decide) (by decide) (by decide)
  refine ⟨s, hs, hsafe, hterm, fun rv m' os' hstar => ?_⟩
  obtain ⟨⟨hvt, hpost⟩, heff, hfr, hlg'⟩ := hres rv m' os' hstar
  exact ⟨hvt, hpost, heff, hfr, hlg'⟩

theorem decodeInt24_linked {prog : Prog} {env : Env} {m0 m : Mem} {os0 os : OSState} {args : List Val}
    (hInit : AmfInit prog env m0 os0)
    (hdbg : ∀ bd td, env.lookup "RTMP_debuglevel" = some (bd, td) → LibGlobals os0.errnoBlk m0 bd)
    (hlg : LogGlobals prog.tags env os0.errnoBlk m0 m)
    (hlen : args.length = AMF_DecodeInt24_contract.paramTys.length)
    (hpre : AMF_DecodeInt24_contract.pre prog.tags (LibGlobals os0.errnoBlk m0) () m args) :
    ∃ s, callState prog env m os "AMF_DecodeInt24" args = some s ∧
      Safe prog strict parseurlExt s ∧ TerminatesSafely prog strict parseurlExt s ∧
      ∀ rv m' os', Star (Step prog strict parseurlExt) s (.returned rv m' os') →
        ValHasCTy AMF_DecodeInt24_contract.retTy rv ∧
        AMF_DecodeInt24_contract.post prog.tags (LibGlobals os0.errnoBlk m0) () m args rv m' () ∧
        LogEffect prog.tags env m m' "AMF_DecodeInt24" args rv ∧
        FramePreserved m m' (fun b => LogModified env "AMF_DecodeInt24" b ∨
          AMF_DecodeInt24_contract.modSet prog.tags (LibGlobals os0.errnoBlk m0) () m args b) ∧
        LogGlobals prog.tags env os0.errnoBlk m0 m' := by
  obtain ⟨data, rfl⟩ : ∃ a, args = [a] := by
    rcases args with _ | ⟨a, _ | _⟩ <;> first | exact ⟨a, rfl⟩ | cases hlen
  have hrd : Readable m data 3 := by simpa [AMF_DecodeInt24_contract, AmfRd3] using hpre
  obtain ⟨b, o, blk, bs, rfl, hmb, hlim, hhi, hblen, hget, _⟩ := readBytes_of_readable_get hrd
  obtain ⟨b0, b1, b2, rfl⟩ : ∃ b0 b1 b2, bs = [b0, b1, b2] := by
    rcases bs with _ | ⟨b0, _ | ⟨b1, _ | ⟨b2, _ | _⟩⟩⟩ <;> first | exact ⟨b0, b1, b2, rfl⟩ | cases hblen
  have hSt0 := pcmSt_bytes_half hmb (by simpa using hhi) (fun i hi => hget i hi)
  have hPrePCM : PCMSt m ((decodeInt24Spec prog.tags).pre (b, o, b0, b1, b2) [.ptr b (Int64.ofInt (o : Int))])
      (frameHalfPCM m (fun _ => False)) := by
    refine hSt0.conseq ?_
    refine psep_pure_intro_left ⟨rfl, hlim⟩ ?_
    have hsp : PointsToRaw b o Frac.half [.byte b0, .byte b1, .byte b2] ⊢
        PointsToRaw b o Frac.half [.byte b0] ∗ PointsToRaw b (o + 1) Frac.half [.byte b1] ∗
        PointsToRaw b (o + 2) Frac.half [.byte b2] :=
      (PointsToRaw_cons b o Frac.half (.byte b0) [.byte b1, .byte b2]).mp.trans
        (psep_mono_right (PointsToRaw_cons b (o + 1) Frac.half (.byte b1) [.byte b2]).mp)
    have hdup3 : BlockInfo b (BlockMeta.ofBlock blk) ⊢
        BlockInfo b (BlockMeta.ofBlock blk) ∗ BlockInfo b (BlockMeta.ofBlock blk) ∗ BlockInfo b (BlockMeta.ofBlock blk) :=
      (BlockInfo_dup_equiv b _).mpr.trans (psep_mono_right (BlockInfo_dup_equiv b _).mpr)
    refine (psep_mono hdup3 hsp).trans ?_
    have hre : (BlockInfo b (BlockMeta.ofBlock blk) ∗ BlockInfo b (BlockMeta.ofBlock blk) ∗ BlockInfo b (BlockMeta.ofBlock blk)) ∗
        (PointsToRaw b o Frac.half [.byte b0] ∗ PointsToRaw b (o + 1) Frac.half [.byte b1] ∗ PointsToRaw b (o + 2) Frac.half [.byte b2]) ⊢
        (BlockInfo b (BlockMeta.ofBlock blk) ∗ PointsToRaw b o Frac.half [.byte b0]) ∗
        (BlockInfo b (BlockMeta.ofBlock blk) ∗ PointsToRaw b (o + 1) Frac.half [.byte b1]) ∗
        (BlockInfo b (BlockMeta.ofBlock blk) ∗ PointsToRaw b (o + 2) Frac.half [.byte b2]) := by pcm_cancel
    exact hre.trans (psep_mono
      (u8_pointsTo_of_byte (bm := BlockMeta.ofBlock blk) (by change o + 1 ≤ blk.size; omega))
      (psep_mono
        (u8_pointsTo_of_byte (bm := BlockMeta.ofBlock blk) (by change o + 1 + 1 ≤ blk.size; omega))
        (u8_pointsTo_of_byte (bm := BlockMeta.ofBlock blk) (by change o + 2 + 1 ≤ blk.size; omega))))
  have hco : coerceCallArgs m (decodeInt24Spec prog.tags).paramTys false
      [(.ptr b (Int64.ofInt (o : Int)), .void)] = some [.ptr b (Int64.ofInt (o : Int))] := by
    simp [decodeInt24Spec, amfTU_fn_AMF_DecodeInt24, coerceCallArgs, castVal, CTy.unqual, CTy.isVoid, CTy.intKind?]
  obtain ⟨s, hs, hsafe, hterm, hres⟩ := amf_ro_bridge_common
    (Post := fun rv m' _ => ValHasCTy AMF_DecodeInt24_contract.retTy rv ∧
      AMF_DecodeInt24_contract.post prog.tags (LibGlobals os0.errnoBlk m0) () m [.ptr b (Int64.ofInt (o : Int))] rv m' ())
    hInit hdbg hlg fn_DecodeInt24 proto_DecodeInt24
    hco rfl (by cbv) (decodeInt24_valid (hInit.2.2.1 ▸ fn_DecodeInt24)) hPrePCM trivial
    (fun rv m' os' hPost _ => by
      obtain ⟨rfl, hPts⟩ := pcm_elim_pure_left hPost
      obtain ⟨blk0, hmb0, _, hb0'⟩ := readBytes_of_u8_pointsTo (by omega) hPts
      obtain ⟨blk1, hmb1, _, hb1'⟩ := readBytes_of_u8_pointsTo (by omega) (hPts.conseq (psep_left_comm _ _ _).mp)
      obtain ⟨blk2, hmb2, hhi2, hb2'⟩ := readBytes_of_u8_pointsTo (by omega)
        (hPts.conseq ((psep_assoc _ _ _).mpr.trans (psep_comm _ _).mp))
      rw [hmb0] at hmb1 hmb2; cases hmb1; cases hmb2
      have hto : (Int64.ofInt (o : Int)).toInt = (o : Int) := int64_ofNat_toInt (by omega)
      have hin : Mem.inBounds blk0 (Int64.ofInt (o : Int)) 3 = true := by rw [inBounds_iff, hto]; omega
      have hrb' : m'.readBytes b (Int64.ofInt (o : Int)) 3 = some [.byte b0, .byte b1, .byte b2] := by
        unfold Mem.readBytes
        simp only [hmb0, hin, guard_true, bind, Option.bind, pure, Pure.pure, Option.some.injEq]
        simp [List.range, List.range.loop, hto, hb0', hb1', hb2']
      refine ⟨castVal_int_self, ⟨⟨_, rfl⟩, ?_⟩⟩
      simp only [AMF_DecodeInt24_contract, AmfDec24Post, BeBytes]
      refine ⟨b, Int64.ofInt (o : Int), [b0, b1, b2], rfl, hrb', rfl, ?_⟩
      have hb0lt : b0.toNat < 256 := b0.toBitVec.isLt
      have hb1lt : b1.toNat < 256 := b1.toBitVec.isLt
      have hb2lt : b2.toNat < 256 := b2.toBitVec.isLt
      change ((0 * 256 + b0.toNat) * 256 + b1.toNat) * 256 + b2.toNat =
        (BitVec.ofNat 32 ((b0.toNat * 256 + b1.toNat) * 256 + b2.toNat)).toNat
      rw [BitVec.toNat_ofNat]; omega)
    (by decide) (by decide) (by decide) (by decide)
  refine ⟨s, hs, hsafe, hterm, fun rv m' os' hstar => ?_⟩
  obtain ⟨⟨hvt, hpost⟩, heff, hfr, hlg'⟩ := hres rv m' os' hstar
  exact ⟨hvt, hpost, heff, hfr, hlg'⟩

theorem decodeInt32_linked {prog : Prog} {env : Env} {m0 m : Mem} {os0 os : OSState} {args : List Val}
    (hInit : AmfInit prog env m0 os0)
    (hdbg : ∀ bd td, env.lookup "RTMP_debuglevel" = some (bd, td) → LibGlobals os0.errnoBlk m0 bd)
    (hlg : LogGlobals prog.tags env os0.errnoBlk m0 m)
    (hlen : args.length = AMF_DecodeInt32_contract.paramTys.length)
    (hpre : AMF_DecodeInt32_contract.pre prog.tags (LibGlobals os0.errnoBlk m0) () m args) :
    ∃ s, callState prog env m os "AMF_DecodeInt32" args = some s ∧
      Safe prog strict parseurlExt s ∧ TerminatesSafely prog strict parseurlExt s ∧
      ∀ rv m' os', Star (Step prog strict parseurlExt) s (.returned rv m' os') →
        ValHasCTy AMF_DecodeInt32_contract.retTy rv ∧
        AMF_DecodeInt32_contract.post prog.tags (LibGlobals os0.errnoBlk m0) () m args rv m' () ∧
        LogEffect prog.tags env m m' "AMF_DecodeInt32" args rv ∧
        FramePreserved m m' (fun b => LogModified env "AMF_DecodeInt32" b ∨
          AMF_DecodeInt32_contract.modSet prog.tags (LibGlobals os0.errnoBlk m0) () m args b) ∧
        LogGlobals prog.tags env os0.errnoBlk m0 m' := by
  obtain ⟨data, rfl⟩ : ∃ a, args = [a] := by
    rcases args with _ | ⟨a, _ | _⟩ <;> first | exact ⟨a, rfl⟩ | cases hlen
  have hrd : Readable m data 4 := by simpa [AMF_DecodeInt32_contract, AmfRd4] using hpre
  obtain ⟨b, o, blk, bs, rfl, hmb, hlim, hhi, hblen, hget, _⟩ := readBytes_of_readable_get hrd
  obtain ⟨b0, b1, b2, b3, rfl⟩ : ∃ b0 b1 b2 b3, bs = [b0, b1, b2, b3] := by
    rcases bs with _ | ⟨b0, _ | ⟨b1, _ | ⟨b2, _ | ⟨b3, _ | _⟩⟩⟩⟩ <;>
      first | exact ⟨b0, b1, b2, b3, rfl⟩ | cases hblen
  have hSt0 := pcmSt_bytes_half hmb (by simpa using hhi) (fun i hi => hget i hi)
  have hPrePCM : PCMSt m ((decodeInt32Spec prog.tags).pre (b, o, b0, b1, b2, b3) [.ptr b (Int64.ofInt (o : Int))])
      (frameHalfPCM m (fun _ => False)) := by
    refine hSt0.conseq ?_
    refine psep_pure_intro_left ⟨rfl, hlim⟩ ?_
    have hsp : PointsToRaw b o Frac.half [.byte b0, .byte b1, .byte b2, .byte b3] ⊢
        PointsToRaw b o Frac.half [.byte b0] ∗ PointsToRaw b (o + 1) Frac.half [.byte b1] ∗
        PointsToRaw b (o + 2) Frac.half [.byte b2] ∗ PointsToRaw b (o + 3) Frac.half [.byte b3] :=
      (PointsToRaw_cons b o Frac.half (.byte b0) [.byte b1, .byte b2, .byte b3]).mp.trans
        (psep_mono_right ((PointsToRaw_cons b (o + 1) Frac.half (.byte b1) [.byte b2, .byte b3]).mp.trans
          (psep_mono_right (PointsToRaw_cons b (o + 2) Frac.half (.byte b2) [.byte b3]).mp)))
    have hdup4 : BlockInfo b (BlockMeta.ofBlock blk) ⊢
        BlockInfo b (BlockMeta.ofBlock blk) ∗ BlockInfo b (BlockMeta.ofBlock blk) ∗
        BlockInfo b (BlockMeta.ofBlock blk) ∗ BlockInfo b (BlockMeta.ofBlock blk) :=
      (BlockInfo_dup_equiv b _).mpr.trans (psep_mono_right ((BlockInfo_dup_equiv b _).mpr.trans
        (psep_mono_right (BlockInfo_dup_equiv b _).mpr)))
    refine (psep_mono hdup4 hsp).trans ?_
    have hre : (BlockInfo b (BlockMeta.ofBlock blk) ∗ BlockInfo b (BlockMeta.ofBlock blk) ∗
        BlockInfo b (BlockMeta.ofBlock blk) ∗ BlockInfo b (BlockMeta.ofBlock blk)) ∗
        (PointsToRaw b o Frac.half [.byte b0] ∗ PointsToRaw b (o + 1) Frac.half [.byte b1] ∗
         PointsToRaw b (o + 2) Frac.half [.byte b2] ∗ PointsToRaw b (o + 3) Frac.half [.byte b3]) ⊢
        (BlockInfo b (BlockMeta.ofBlock blk) ∗ PointsToRaw b o Frac.half [.byte b0]) ∗
        (BlockInfo b (BlockMeta.ofBlock blk) ∗ PointsToRaw b (o + 1) Frac.half [.byte b1]) ∗
        (BlockInfo b (BlockMeta.ofBlock blk) ∗ PointsToRaw b (o + 2) Frac.half [.byte b2]) ∗
        (BlockInfo b (BlockMeta.ofBlock blk) ∗ PointsToRaw b (o + 3) Frac.half [.byte b3]) := by pcm_cancel
    exact hre.trans (psep_mono
      (u8_pointsTo_of_byte (bm := BlockMeta.ofBlock blk) (by change o + 1 ≤ blk.size; omega))
      (psep_mono
        (u8_pointsTo_of_byte (bm := BlockMeta.ofBlock blk) (by change o + 1 + 1 ≤ blk.size; omega))
        (psep_mono
          (u8_pointsTo_of_byte (bm := BlockMeta.ofBlock blk) (by change o + 2 + 1 ≤ blk.size; omega))
          (u8_pointsTo_of_byte (bm := BlockMeta.ofBlock blk) (by change o + 3 + 1 ≤ blk.size; omega)))))
  have hco : coerceCallArgs m (decodeInt32Spec prog.tags).paramTys false
      [(.ptr b (Int64.ofInt (o : Int)), .void)] = some [.ptr b (Int64.ofInt (o : Int))] := by
    simp [decodeInt32Spec, amfTU_fn_AMF_DecodeInt32, coerceCallArgs, castVal, CTy.unqual, CTy.isVoid, CTy.intKind?]
  obtain ⟨s, hs, hsafe, hterm, hres⟩ := amf_ro_bridge_common
    (Post := fun rv m' _ => ValHasCTy AMF_DecodeInt32_contract.retTy rv ∧
      AMF_DecodeInt32_contract.post prog.tags (LibGlobals os0.errnoBlk m0) () m [.ptr b (Int64.ofInt (o : Int))] rv m' ())
    hInit hdbg hlg fn_DecodeInt32 proto_DecodeInt32
    hco rfl (by cbv) (decodeInt32_valid (hInit.2.2.1 ▸ fn_DecodeInt32)) hPrePCM trivial
    (fun rv m' os' hPost _ => by
      obtain ⟨rfl, hPts⟩ := pcm_elim_pure_left hPost
      obtain ⟨blk0, hmb0, _, hb0'⟩ := readBytes_of_u8_pointsTo (by omega) hPts
      obtain ⟨blk1, hmb1, _, hb1'⟩ := readBytes_of_u8_pointsTo (by omega) (hPts.conseq (psep_left_comm _ _ _).mp)
      obtain ⟨blk2, hmb2, _, hb2'⟩ := readBytes_of_u8_pointsTo (by omega)
        (hPts.conseq ((psep_mono_right (psep_left_comm _ _ _).mp).trans (psep_left_comm _ _ _).mp))
      obtain ⟨blk3, hmb3, hhi3, hb3'⟩ := readBytes_of_u8_pointsTo (by omega)
        (hPts.conseq ((psep_mono_right (psep_assoc _ _ _).mpr).trans ((psep_assoc _ _ _).mpr.trans (psep_comm _ _).mp)))
      rw [hmb0] at hmb1 hmb2 hmb3; cases hmb1; cases hmb2; cases hmb3
      have hto : (Int64.ofInt (o : Int)).toInt = (o : Int) := int64_ofNat_toInt (by omega)
      have hin : Mem.inBounds blk0 (Int64.ofInt (o : Int)) 4 = true := by rw [inBounds_iff, hto]; omega
      have hrb' : m'.readBytes b (Int64.ofInt (o : Int)) 4 = some [.byte b0, .byte b1, .byte b2, .byte b3] := by
        unfold Mem.readBytes
        simp only [hmb0, hin, guard_true, bind, Option.bind, pure, Pure.pure, Option.some.injEq]
        simp [List.range, List.range.loop, hto, hb0', hb1', hb2', hb3']
      refine ⟨castVal_int_self, ⟨⟨_, rfl⟩, ?_⟩⟩
      simp only [AMF_DecodeInt32_contract, AmfDec32Post, BeBytes]
      refine ⟨b, Int64.ofInt (o : Int), [b0, b1, b2, b3], rfl, hrb', rfl, ?_⟩
      have hb0lt : b0.toNat < 256 := b0.toBitVec.isLt
      have hb1lt : b1.toNat < 256 := b1.toBitVec.isLt
      have hb2lt : b2.toNat < 256 := b2.toBitVec.isLt
      have hb3lt : b3.toNat < 256 := b3.toBitVec.isLt
      change (((0 * 256 + b0.toNat) * 256 + b1.toNat) * 256 + b2.toNat) * 256 + b3.toNat =
        (BitVec.ofNat 32 (((b0.toNat * 256 + b1.toNat) * 256 + b2.toNat) * 256 + b3.toNat)).toNat
      rw [BitVec.toNat_ofNat]; omega)
    (by decide) (by decide) (by decide) (by decide)
  refine ⟨s, hs, hsafe, hterm, fun rv m' os' hstar => ?_⟩
  obtain ⟨⟨hvt, hpost⟩, heff, hfr, hlg'⟩ := hres rv m' os' hstar
  exact ⟨hvt, hpost, heff, hfr, hlg'⟩

end Rtmpdump.Proof.Amf.Decode
