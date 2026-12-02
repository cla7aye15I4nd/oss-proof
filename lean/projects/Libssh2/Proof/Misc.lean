import Libssh2.Proof.Common

set_option maxRecDepth 200000
set_option maxHeartbeats 8000000

/-!
# Verified `SepLogic.PCM` + `AutoPCM` Proofs for `src/misc.c` (9 Public APIs)

1. `libssh2_trace`
2. `libssh2_trace_sethandler`
3. `ssh2_list_first`
4. `ssh2_list_next`
5. `ssh2_list_prev`
6. `ssh2_list_init`
7. `ssh2_ntohu32`
8. `ssh2_ntohu64`
9. `ssh2_htonu32`
-/

namespace Libssh2.Proof.Misc

open Machine C99 C99.Sem C99.Spec C99.Proof C99.Logic VCGen.Call SepLogic.PCM
open Libssh2.Spec Libssh2.Misc Libssh2.Proof Libssh2.Proof.PCM Libssh2.Proof.LoopFreeTerm Libssh2.Proof.Common

/-! ## 1. Function & Prototype Lookups on `baseProg` -/

private theorem fn_trace : baseProg.fns "libssh2_trace" = some sourceTU_fn_libssh2_trace := by cbv
private theorem proto_trace : baseProg.fnProtos "libssh2_trace" =
    some (sourceTU_fn_libssh2_trace.retTy, sourceTU_fn_libssh2_trace.params.map (·.ty), false) := by cbv

private theorem fn_trace_sethandler : baseProg.fns "libssh2_trace_sethandler" = some sourceTU_fn_libssh2_trace_sethandler := by cbv
private theorem proto_trace_sethandler : baseProg.fnProtos "libssh2_trace_sethandler" =
    some (sourceTU_fn_libssh2_trace_sethandler.retTy, sourceTU_fn_libssh2_trace_sethandler.params.map (·.ty), false) := by cbv

private theorem fn_list_first : baseProg.fns "ssh2_list_first" = some sourceTU_fn_ssh2_list_first := by cbv
private theorem proto_list_first : baseProg.fnProtos "ssh2_list_first" =
    some (sourceTU_fn_ssh2_list_first.retTy, sourceTU_fn_ssh2_list_first.params.map (·.ty), false) := by cbv

private theorem fn_list_next : baseProg.fns "ssh2_list_next" = some sourceTU_fn_ssh2_list_next := by cbv
private theorem proto_list_next : baseProg.fnProtos "ssh2_list_next" =
    some (sourceTU_fn_ssh2_list_next.retTy, sourceTU_fn_ssh2_list_next.params.map (·.ty), false) := by cbv

private theorem fn_list_prev : baseProg.fns "ssh2_list_prev" = some sourceTU_fn_ssh2_list_prev := by cbv
private theorem proto_list_prev : baseProg.fnProtos "ssh2_list_prev" =
    some (sourceTU_fn_ssh2_list_prev.retTy, sourceTU_fn_ssh2_list_prev.params.map (·.ty), false) := by cbv

private theorem fn_list_init : baseProg.fns "ssh2_list_init" = some sourceTU_fn_ssh2_list_init := by cbv
private theorem proto_list_init : baseProg.fnProtos "ssh2_list_init" =
    some (sourceTU_fn_ssh2_list_init.retTy, sourceTU_fn_ssh2_list_init.params.map (·.ty), false) := by cbv

private theorem fn_ntohu32 : baseProg.fns "ssh2_ntohu32" = some sourceTU_fn_ssh2_ntohu32 := by cbv
private theorem proto_ntohu32 : baseProg.fnProtos "ssh2_ntohu32" =
    some (sourceTU_fn_ssh2_ntohu32.retTy, sourceTU_fn_ssh2_ntohu32.params.map (·.ty), false) := by cbv

private theorem fn_ntohu64 : baseProg.fns "ssh2_ntohu64" = some sourceTU_fn_ssh2_ntohu64 := by cbv
private theorem proto_ntohu64 : baseProg.fnProtos "ssh2_ntohu64" =
    some (sourceTU_fn_ssh2_ntohu64.retTy, sourceTU_fn_ssh2_ntohu64.params.map (·.ty), false) := by cbv

private theorem fn_htonu32 : baseProg.fns "ssh2_htonu32" = some sourceTU_fn_ssh2_htonu32 := by cbv
private theorem proto_htonu32 : baseProg.fnProtos "ssh2_htonu32" =
    some (sourceTU_fn_ssh2_htonu32.retTy, sourceTU_fn_ssh2_htonu32.params.map (·.ty), false) := by cbv

/-! ## 2. Byte-Buffer & Bitwise Helpers for `ntohu32` / `ntohu64` / `htonu32` -/

private theorem u8_pointsTo_of_byte {tags : TypeEnv} {b o : Nat} {bm : BlockMeta} {q : Frac} {u : UInt8}
    (hhi : o + 1 ≤ bm.size) :
    BlockInfo b bm ∗ PointsToRaw b o q [MemByte.byte u] ⊢
      PointsTo tags b o q (.int .u8) (.int .u8 u.toBitVec) := by
  have henc : encodeTyped? (.int .u8) (.int .u8 u.toBitVec) = some [MemByte.byte u] := by
    unfold encodeTyped? scalarKind? encodeScalar? Mem.encodeInt
    simp only [CTy.unqual, Option.bind, ↓reduceDIte, IntKind.bytes, IntKind.bits]
    change some [MemByte.byte (UInt8.ofNat ((u.toBitVec.toNat >>> 0) % 256))] = some [MemByte.byte u]
    congr 3; apply UInt8.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
    simp
  have hal : (bm.baseAddr.toNat + o) % alignofTy tags (.int .u8) = 0 := by
    have : alignofTy tags (.int .u8) = 1 := by unfold alignofTy alignofAux; rfl
    rw [this]; exact Nat.mod_one _
  unfold PointsTo
  exact pexists_intro bm (pexists_intro [MemByte.byte u]
    (psep_pure_intro_left ⟨henc, hal, hhi⟩ (Entails.refl _)))

private theorem readable_bytes_list {m : Mem} {p : Val} {n : Nat}
    (hr : Readable m p n) :
    ∃ (b : BlockId) (off : Int64) (blk : Block) (bs : List UInt8),
      p = .ptr b off ∧ m.blocks b = some blk ∧ 0 ≤ off.toInt ∧ off.toInt.toNat + n ≤ blk.size ∧
      bs.length = n ∧ m.readBytes b off n = some (bs.map .byte) := by
  obtain ⟨b, off, blk, rfl, hmb, hin, hbytes⟩ := hr
  obtain ⟨hlo, hhi⟩ := inBounds_iff.mp hin
  let bs : List UInt8 := (List.range n).map fun i =>
    match blk.bytes (off.toInt.toNat + i) with | .byte u => u | _ => 0
  have hlen : bs.length = n := by simp [bs]
  have hrb : m.readBytes b off n = some (bs.map .byte) := by
    unfold Mem.readBytes
    simp only [hmb, hin, guard_true, bind, Option.bind, pure, Pure.pure, Option.some.injEq]
    apply List.ext_getElem
    · simp [bs]
    · intro i h1 h2
      simp only [bs, List.getElem_map, List.getElem_range]
      have hi : i < n := by simp at h1; exact h1
      obtain ⟨u, hu⟩ := hbytes i hi
      rw [hu]
  exact ⟨b, off, blk, bs, rfl, hmb, hlo, hhi, hlen, hrb⟩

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
  rw [nat_lor_disjoint (b := b1.toNat * 2 ^ 16) (k := 24) (by omega) (by omega)]
  rw [nat_lor_disjoint (b := b2.toNat * 2 ^ 8) (k := 16) (by omega) (by omega)]
  rw [nat_lor_disjoint (b := b3.toNat) (k := 8) (by omega) (by omega)]
  omega

private theorem be64_nat (b0 b1 b2 b3 b4 b5 b6 b7 : UInt8) :
    ((((((((BitVec.ofNat 64 b0.toNat <<< 56) ||| (BitVec.ofNat 64 b1.toNat <<< 48)) |||
          (BitVec.ofNat 64 b2.toNat <<< 40)) ||| (BitVec.ofNat 64 b3.toNat <<< 32)) |||
          (BitVec.ofNat 64 b4.toNat <<< 24)) ||| (BitVec.ofNat 64 b5.toNat <<< 16)) |||
          (BitVec.ofNat 64 b6.toNat <<< 8)) ||| BitVec.ofNat 64 b7.toNat).toNat =
      (((((((b0.toNat * 256 + b1.toNat) * 256 + b2.toNat) * 256 + b3.toNat) * 256 +
           b4.toNat) * 256 + b5.toNat) * 256 + b6.toNat) * 256 + b7.toNat) := by
  have h0 : b0.toNat < 256 := b0.toBitVec.isLt
  have h1 : b1.toNat < 256 := b1.toBitVec.isLt
  have h2 : b2.toNat < 256 := b2.toBitVec.isLt
  have h3 : b3.toNat < 256 := b3.toBitVec.isLt
  have h4 : b4.toNat < 256 := b4.toBitVec.isLt
  have h5 : b5.toNat < 256 := b5.toBitVec.isLt
  have h6 : b6.toNat < 256 := b6.toBitVec.isLt
  have h7 : b7.toNat < 256 := b7.toBitVec.isLt
  simp only [BitVec.toNat_or]
  rw [bv_ofNat_u8_shl b0 (by decide), bv_ofNat_u8_shl b1 (by decide), bv_ofNat_u8_shl b2 (by decide),
    bv_ofNat_u8_shl b3 (by decide), bv_ofNat_u8_shl b4 (by decide), bv_ofNat_u8_shl b5 (by decide),
    bv_ofNat_u8_shl b6 (by decide), BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (Nat.lt_trans h7 (by decide : 256 < 2 ^ 64))]
  rw [nat_lor_disjoint (b := b1.toNat * 2 ^ 48) (k := 56) (by omega) (by omega)]
  rw [nat_lor_disjoint (b := b2.toNat * 2 ^ 40) (k := 48) (by omega) (by omega)]
  rw [nat_lor_disjoint (b := b3.toNat * 2 ^ 32) (k := 40) (by omega) (by omega)]
  rw [nat_lor_disjoint (b := b4.toNat * 2 ^ 24) (k := 32) (by omega) (by omega)]
  rw [nat_lor_disjoint (b := b5.toNat * 2 ^ 16) (k := 24) (by omega) (by omega)]
  rw [nat_lor_disjoint (b := b6.toNat * 2 ^ 8) (k := 16) (by omega) (by omega)]
  rw [nat_lor_disjoint (b := b7.toNat) (k := 8) (by omega) (by omega)]
  omega

private theorem u8_byte_extract (v : BitVec 32) (sh : Nat) :
    (UInt8.ofBitVec (BitVec.ofInt 8 (((v >>> sh) &&& 255#32).toNat : Int))).toNat =
      (v.toNat / 2 ^ sh) % 256 := by
  have h1 : ((v >>> sh) &&& 255#32).toNat = (v.toNat / 2 ^ sh) % 256 := by
    rw [BitVec.toNat_and, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat]
    change (v.toNat >>> sh) &&& (2 ^ 8 - 1) = (v.toNat / 2 ^ sh) % 256
    rw [Nat.shiftRight_eq_div_pow, Nat.and_two_pow_sub_one_eq_mod]
  simp only [UInt8.toNat, BitVec.ofInt_natCast, BitVec.toNat_ofNat, h1]
  omega

private theorem htonu32_fold (v : BitVec 32) :
    let u0 : UInt8 := UInt8.ofBitVec (BitVec.ofInt 8 (((v >>> 24) &&& 255#32).toNat : Int))
    let u1 : UInt8 := UInt8.ofBitVec (BitVec.ofInt 8 (((v >>> 16) &&& 255#32).toNat : Int))
    let u2 : UInt8 := UInt8.ofBitVec (BitVec.ofInt 8 (((v >>> 8) &&& 255#32).toNat : Int))
    let u3 : UInt8 := UInt8.ofBitVec (BitVec.ofInt 8 ((v &&& 255#32).toNat : Int))
    (((u0.toNat * 256 + u1.toNat) * 256 + u2.toNat) * 256 + u3.toNat) = v.toNat := by
  dsimp only
  have hv : v.toNat < 2 ^ 32 := v.isLt
  have h3 : (UInt8.ofBitVec (BitVec.ofInt 8 ((v &&& 255#32).toNat : Int))).toNat = v.toNat % 256 := by
    have := u8_byte_extract v 0
    simpa using this
  rw [u8_byte_extract v 24, u8_byte_extract v 16, u8_byte_extract v 8, h3]
  omega

/-! ## 3. Exact `WP` Bitwise-Or / Shift Evaluators (No AST-Size Abstraction) -/

private theorem cty_decay_unqual_int {ty : CTy} {ik : IntKind} (h : ty.unqual = .int ik) :
    ty.decay.unqual = .int ik := by
  match ty with
  | .const_ t => simp only [CTy.decay]; exact cty_decay_unqual_int (by simpa [CTy.unqual] using h)
  | .typedef _ t => simp only [CTy.decay]; exact cty_decay_unqual_int (by simpa [CTy.unqual] using h)
  | .int _ => exact h
  | .void | .ptr _ | .array _ _ | .structTy _ | .unionTy _ | .anonStruct _ | .anonUnion _
  | .enumTy _ _ | .fnPtr _ _ _ | .vaList | .bitField _ _ _ | .bool | .flt _
  | .aligned _ _ | .atomic _ | .int128 _ | .vector _ _ => simp [CTy.unqual] at h

private theorem pcmst_right {m : Mem} {A B : PProp} {F : Heaplet}
    (hs : PCMSt m (A ∗ B) F) : ∃ F', PCMSt m B F' := by
  obtain ⟨_, ⟨h1, h2, hc12, rfl, _, hB⟩, hcF, hvF⟩ := hs
  have hc21 : Heaplet.Compat (Heaplet.op h2 h1) F := by rw [Heaplet.op_comm hc12.symm]; exact hcF
  have ⟨_, hc2_1F⟩ := Heaplet.compat_op_left hc12.symm hc21
  exact ⟨Heaplet.op h1 F, h2, hB, hc2_1F, by rw [← Heaplet.op_assoc, Heaplet.op_comm hc12.symm]; exact hvF⟩

private theorem blockInfo_live {m : Mem} {b : BlockId} {bm : BlockMeta} {off k : Nat} {R : PProp} {F : Heaplet}
    (hs : PCMSt m (BlockInfo b bm ∗ Uninit b off (k + 1) ∗ R) F) :
    ∃ blk, m.blocks b = some blk ∧ BlockMeta.ofBlock blk = bm := by
  obtain ⟨_, ⟨h1, _, hc1, rfl, hbi, ⟨_, _, hc2, rfl, hun, _⟩⟩, hcF, hvF⟩ := hs
  have h1eq : h1 = Heaplet.metaOnly b bm := hbi
  subst h1eq
  have hv123 := ((Heaplet.ValidIn.op_iff hcF).mp hvF).1
  have hv1 := ((Heaplet.ValidIn.op_iff hc1).mp hv123).1
  have hv2 := ((Heaplet.ValidIn.op_iff hc2).mp ((Heaplet.ValidIn.op_iff hc1).mp hv123).2).1
  obtain ⟨bs, _, hraw, hc2a, rfl, hlen, hpt⟩ := hun
  cases bs with
  | nil => cases hlen.1
  | cons b0 rest =>
    have hpteq : hraw = Heaplet.bytesSlice b off Frac.full (b0 :: rest) := hpt
    subst hpteq
    have hvraw := ((Heaplet.ValidIn.op_iff hc2a).mp hv2).2
    have hbyte : (Heaplet.bytesSlice b off Frac.full (b0 :: rest)).bytes (b, off) = some (Frac.full, b0) := by
      simp [Heaplet.bytesSlice]
    obtain ⟨blk, hmb, _, _⟩ := hvraw.1 b off Frac.full b0 hbyte
    have hm : (Heaplet.metaOnly b bm).blockMeta b = some bm := by simp [Heaplet.metaOnly]
    exact ⟨blk, hmb, (hv1.2.1 b bm hm).2 blk hmb⟩

private theorem eval_u8_cast_uint {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    {m : Mem} {os : OSState} {env : Env} {blks : List BlockId} {fs : List ExprFrame}
    {ctx : ExprCtx} {k : Cont} {Φ : Val → Mem → OSState → Prop}
    {b bSlot : BlockId} {o idx : Nat} {u : UInt8} {ik : IntKind} {ty : CTy}
    {Rbuf Rbyte : PProp} {Fbuf Fbyte : Heaplet}
    (hslot : env.lookup "buf" = some (bSlot, .ptr (.const_ (.int .u8))))
    (hty : ty.unqual = .int ik) (_huns : ik.signed = false) (_hbits : 8 ≤ ik.bits)
    (hidx : (BitVec.ofInt IntKind.i32.bits (idx : Int)).toInt = (idx : Int))
    (hsBuf : PCMSt m (StackSlot prog.tags bSlot (.ptr (.const_ (.int .u8))) (.ptr b (Int64.ofInt (o : Int))) ∗ Rbuf) Fbuf)
    (hsByte : PCMSt m (PointsTo prog.tags b (o + idx) Frac.half (.int .u8) (.int .u8 u.toBitVec) ∗ Rbyte) Fbyte)
    (hk : WP prog cfg ext n (.running (.expr (.ret (.rval (.int ik (BitVec.ofNat ik.bits u.toNat)) ty) fs) ctx []) env blks m os k) Φ) :
    WP prog cfg ext n (.running (.expr (.eval .rval (.cast ty (.index (.var "buf") (.lit (idx : Int) .i32))) fs) ctx []) env blks m os k) Φ := by
  refine WP.of_exprPure rfl ?_
  refine WP.of_exprPure rfl ?_
  refine WP.read_var_stackSlot hslot rfl rfl rfl hsBuf fun _ => ?_
  refine WP.of_exprPure rfl ?_
  refine WP.of_exprPure rfl ?_
  have hsByte' : PCMSt m (PointsTo prog.tags b (o + idx * 1) Frac.half (.int .u8) (.int .u8 u.toBitVec) ∗ Rbyte) Fbyte := by
    rw [Nat.mul_one]; exact hsByte
  refine WP.index_read_pointsTo (idx := idx) (sz := 1) (ty := .int .u8)
    rfl rfl rfl rfl (by simpa [IntKind.signed] using hidx) rfl hsByte' fun _ => ?_
  have hcast : castVal m ty (.int .u8 u.toBitVec) = some (.int ik (BitVec.ofNat ik.bits u.toNat)) := by
    unfold castVal; rw [hty]
    simp only [CTy.isVoid, CTy.intKind?, CTy.unqual, ofIntCast, Bool.false_eq_true, ↓reduceIte,
      Option.some.injEq]
    congr 1
  exact WP.of_exprPure (by simp [stepExprPure, hcast]) hk

private theorem eval_u8_cast_shl {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    {m : Mem} {os : OSState} {env : Env} {blks : List BlockId} {fs : List ExprFrame}
    {ctx : ExprCtx} {k : Cont} {Φ : Val → Mem → OSState → Prop}
    {b bSlot : BlockId} {o idx sh : Nat} {u : UInt8} {ik : IntKind} {ty : CTy}
    {Rbuf Rbyte : PProp} {Fbuf Fbyte : Heaplet}
    (hslot : env.lookup "buf" = some (bSlot, .ptr (.const_ (.int .u8))))
    (hty : ty.unqual = .int ik) (huns : ik.signed = false) (hprom : ik.promote = ik) (hbits : 8 ≤ ik.bits)
    (hidx : (BitVec.ofInt IntKind.i32.bits (idx : Int)).toInt = (idx : Int))
    (hsh_lt : sh < ik.bits)
    (hsh32 : (BitVec.ofInt IntKind.i32.bits (sh : Int)).toInt = (sh : Int))
    (hsBuf : PCMSt m (StackSlot prog.tags bSlot (.ptr (.const_ (.int .u8))) (.ptr b (Int64.ofInt (o : Int))) ∗ Rbuf) Fbuf)
    (hsByte : PCMSt m (PointsTo prog.tags b (o + idx) Frac.half (.int .u8) (.int .u8 u.toBitVec) ∗ Rbyte) Fbyte)
    (hk : WP prog cfg ext n (.running (.expr (.ret (.rval (.int ik (BitVec.ofNat ik.bits u.toNat <<< sh)) (.int ik)) fs) ctx []) env blks m os k) Φ) :
    WP prog cfg ext n (.running (.expr (.eval .rval (.paren (.binary .shl (.cast ty (.index (.var "buf") (.lit (idx : Int) .i32))) (.lit (sh : Int) .i32))) fs) ctx []) env blks m os k) Φ := by
  refine WP.of_exprPure rfl ?_
  refine WP.of_exprPure rfl ?_
  refine eval_u8_cast_uint hslot hty huns hbits hidx hsBuf hsByte ?_
  refine WP.of_exprPure rfl ?_
  refine WP.of_exprPure rfl ?_
  have hs_i32 : IntKind.i32.signed = true := rfl
  have hshl : applyBinary cfg prog.tags m .shl (.int ik (BitVec.ofNat ik.bits u.toNat)) ty
      (ofIntCast .i32 (sh : Int)) (.int .i32) =
      some (.int ik (BitVec.ofNat ik.bits u.toNat <<< sh), .int ik) := by
    unfold applyBinary evalIntBinary
    simp only [hty, CTy.isPtr, CTy.unqual, Bool.or_self, Bool.false_eq_true, ↓reduceIte,
      ofIntCast, valAsInt?, huns, hs_i32, hsh32, hprom,
      show 0 ≤ (sh : Int) by omega, show (sh : Int) < (ik.bits : Int) by omega,
      decide_true, Bool.and_self, guard_true, bind, Option.bind, pure, Pure.pure,
      Int.toNat_natCast, Option.some.injEq]
    rw [hprom]; simp only [beq_self_eq_true, ↓reduceIte]
    congr 2; apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofInt, BitVec.toNat_ofNat]
    have hmod : ((u.toNat % 2 ^ ik.bits : Nat) : Int) % (2 ^ ik.bits : Nat) = (u.toNat % 2 ^ ik.bits : Nat) :=
      Int.emod_eq_of_lt (by omega) (by exact_mod_cast Nat.mod_lt _ (Nat.two_pow_pos ik.bits))
    rw [hmod, Int.toNat_natCast]
  exact WP.of_exprPure (by simp [stepExprPure, hshl]) hk

private theorem wp_bitor_uint {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    {m : Mem} {os : OSState} {env : Env} {blks : List BlockId} {fs : List ExprFrame}
    {ctx : ExprCtx} {k : Cont} {Φ : Val → Mem → OSState → Prop}
    {ik : IntKind} {t2 : CTy} {v1 v2 : BitVec ik.bits}
    (huns : ik.signed = false) (hua : ik.usualArith ik = ik) (ht2 : t2.unqual = .int ik)
    (hk : WP prog cfg ext n (.running (.expr (.ret (.rval (.int ik (v1 ||| v2)) (.int ik)) fs) ctx []) env blks m os k) Φ) :
    WP prog cfg ext n (.running (.expr (.ret (.rval (.int ik v2) t2) (.binRhsF .bitOr (.int ik v1) (.int ik) :: fs)) ctx []) env blks m os k) Φ := by
  have hor : applyBinary cfg prog.tags m .bitOr (.int ik v1) (.int ik) (.int ik v2) t2 =
      some (.int ik (v1 ||| v2), .int ik) := by
    unfold applyBinary evalIntBinary
    simp only [ht2, CTy.isPtr, CTy.unqual, Bool.or_self, Bool.false_eq_true, ↓reduceIte,
      valAsInt?, huns, hua, bind, Option.bind, pure, Pure.pure, Option.some.injEq]
    rw [hua]
    congr 2
    have h1 : BitVec.ofInt ik.bits (v1.toNat : Int) = v1 := by simp
    have h2 : BitVec.ofInt ik.bits (v2.toNat : Int) = v2 := by simp
    rw [h1, h2]
  exact WP.of_exprPure (by simp [stepExprPure, hor]) hk

/-! ## 4. `SepLogic.PCM` Specs & `AutoPCM` Body Proofs -/

/-! ### 4.1 `libssh2_trace` -/

private def traceSpec : PCMFnSpec where
  paramTys := sourceTU_fn_libssh2_trace.params.map (·.ty)
  retTy := sourceTU_fn_libssh2_trace.retTy
  ghost := Val × BitVec 32
  pre := fun g args => ⌜args = [g.1, .int .i32 g.2]⌝
  post := fun _ _ rv => ⌜rv = .int .i32 0⌝

private theorem trace_body {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "libssh2_trace" sourceTU_fn_libssh2_trace traceSpec := by
  pcm_enter
  rcases _g with ⟨pV, bV⟩
  have ⟨heq, _hSt⟩ := (_hSt.conseq (psep_comm _ _).mp).elim_pure_left
  injection heq with h1 h2; injection h2 with h2'; injection h2' with _ h2''; subst h1 h2''
  pcm_steps

/-! ### 4.2 `libssh2_trace_sethandler` -/

private def traceSetHandlerSpec : PCMFnSpec where
  paramTys := sourceTU_fn_libssh2_trace_sethandler.params.map (·.ty)
  retTy := sourceTU_fn_libssh2_trace_sethandler.retTy
  ghost := Val × Val × Val
  pre := fun g args => ⌜args = [g.1, g.2.1, g.2.2]⌝
  post := fun _ _ rv => ⌜rv = .int .i32 0⌝

private theorem trace_sethandler_body {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "libssh2_trace_sethandler" sourceTU_fn_libssh2_trace_sethandler traceSetHandlerSpec := by
  pcm_enter
  rcases _g with ⟨p1, p2, p3⟩
  have ⟨heq, _hSt⟩ := (_hSt.conseq (psep_comm _ _).mp).elim_pure_left
  injection heq with h1 h2; injection h2 with h2' h3; injection h3 with h3'; subst h1 h2' h3'
  pcm_steps

/-! ### 4.3 `ssh2_list_first` -/

private def listFirstSpec (tags : TypeEnv) : PCMFnSpec where
  paramTys := sourceTU_fn_ssh2_list_first.params.map (·.ty)
  retTy := sourceTU_fn_ssh2_list_first.retTy
  ghost := BlockId × Nat × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 8 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 8) Frac.half (.ptr (.structTy "list_node")) g.2.2
  post := fun g _ rv =>
    ⌜rv = g.2.2⌝ ∗
    PointsTo tags g.1 (g.2.1 + 8) Frac.half (.ptr (.structTy "list_node")) g.2.2

private theorem list_first_body {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (_hfl : fieldLayout? prog.tags (.structTy "list_head") "first" = some (8, .ptr (.structTy "list_node"))) :
    PCMBodyValid prog cfg ext n "ssh2_list_first" sourceTU_fn_ssh2_list_first (listFirstSpec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b, o, v⟩
  have ⟨⟨heq, _hlim⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  injection heq with h1; subst h1
  pcm_steps

/-! ### 4.4 `ssh2_list_next` -/

private def listNextSpec (tags : TypeEnv) : PCMFnSpec where
  paramTys := sourceTU_fn_ssh2_list_next.params.map (·.ty)
  retTy := sourceTU_fn_ssh2_list_next.retTy
  ghost := BlockId × Nat × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 g.2.1 Frac.half (.ptr (.structTy "list_node")) g.2.2
  post := fun g _ rv =>
    ⌜rv = g.2.2⌝ ∗
    PointsTo tags g.1 g.2.1 Frac.half (.ptr (.structTy "list_node")) g.2.2

private theorem list_next_body {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (_hfl : fieldLayout? prog.tags (.structTy "list_node") "next" = some (0, .ptr (.structTy "list_node"))) :
    PCMBodyValid prog cfg ext n "ssh2_list_next" sourceTU_fn_ssh2_list_next (listNextSpec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b, o, v⟩
  have ⟨⟨heq, _hlim⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  injection heq with h1; subst h1
  pcm_steps

/-! ### 4.5 `ssh2_list_prev` -/

private def listPrevSpec (tags : TypeEnv) : PCMFnSpec where
  paramTys := sourceTU_fn_ssh2_list_prev.params.map (·.ty)
  retTy := sourceTU_fn_ssh2_list_prev.retTy
  ghost := BlockId × Nat × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 8 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 8) Frac.half (.ptr (.structTy "list_node")) g.2.2
  post := fun g _ rv =>
    ⌜rv = g.2.2⌝ ∗
    PointsTo tags g.1 (g.2.1 + 8) Frac.half (.ptr (.structTy "list_node")) g.2.2

private theorem list_prev_body {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (_hfl : fieldLayout? prog.tags (.structTy "list_node") "prev" = some (8, .ptr (.structTy "list_node"))) :
    PCMBodyValid prog cfg ext n "ssh2_list_prev" sourceTU_fn_ssh2_list_prev (listPrevSpec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b, o, v⟩
  have ⟨⟨heq, _hlim⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  injection heq with h1; subst h1
  pcm_steps

/-! ### 4.6 `ssh2_list_init` -/

private def listInitSpec (tags : TypeEnv) : PCMFnSpec where
  paramTys := sourceTU_fn_ssh2_list_init.params.map (·.ty)
  retTy := sourceTU_fn_ssh2_list_init.retTy
  ghost := BlockId × Nat
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2 : Int))] ∧ g.2 + 8 < ptrDiffLimit⌝ ∗
    PointsToAny tags g.1 g.2 (.ptr (.structTy "list_node")) ∗
    PointsToAny tags g.1 (g.2 + 8) (.ptr (.structTy "list_node"))
  post := fun g _ _ =>
    PointsToRW tags g.1 g.2 (.ptr (.structTy "list_node")) .null ∗
    PointsToRW tags g.1 (g.2 + 8) (.ptr (.structTy "list_node")) .null

private theorem list_init_body {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (_hflLast : fieldLayout? prog.tags (.structTy "list_head") "last" = some (0, .ptr (.structTy "list_node")))
    (_hflFirst : fieldLayout? prog.tags (.structTy "list_head") "first" = some (8, .ptr (.structTy "list_node"))) :
    PCMBodyValid prog cfg ext n "ssh2_list_init" sourceTU_fn_ssh2_list_init (listInitSpec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b, o⟩
  have ⟨⟨heq, _hlim⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  injection heq with h1; subst h1
  refine WP.of_det rfl (WP.of_det rfl (WP.of_exprPure rfl (WP.of_exprPure rfl ?_)))
  refine WP.read_var_stackSlot rfl rfl rfl rfl (_hSt.conseq (psep_assoc _ _ _).mp) fun _ => ?_
  refine WP.arrow_lval rfl _hflFirst (by omega) ?_
  refine WP.of_exprPure rfl (WP.of_exprPure rfl (WP.of_exprPure rfl ?_))
  refine WP.read_var_stackSlot rfl rfl rfl rfl (_hSt.conseq (psep_assoc _ _ _).mp) fun _ => ?_
  refine WP.arrow_lval rfl _hflLast (by omega) ?_
  refine WP.of_exprPure rfl (WP.of_exprPure rfl (WP.of_exprPure rfl (WP.of_exprPure rfl (WP.of_exprPure rfl ?_))))
  have _hStL : PCMSt _m (PointsToAny prog.tags b (o + 0) (.ptr (.structTy "list_node")) ∗
      (StackSlot prog.tags _b (.ptr (.structTy "list_head")) (.ptr b (Int64.ofInt (o : Int))) ∗
       PointsToAny prog.tags b (o + 8) (.ptr (.structTy "list_node")))) _F := by
    rw [Nat.add_zero]; exact _hSt.conseq (by pcm_cancel)
  refine WP.assign_pointsToAny rfl rfl rfl rfl rfl _hStL fun _m1 _hSt1 => ?_
  have hnomod : ModSet.conflicts [⟨b, Int64.ofInt ((o + 0 : Nat) : Int),
        sizeofTy prog.tags (.ptr (.structTy "list_node"))⟩] b
      (Int64.ofInt ((o + 8 : Nat) : Int)) (sizeofTy prog.tags (.ptr (.structTy "list_node"))) = false := by
    have hszP : sizeofTy prog.tags (.ptr (.structTy "list_node")) = 8 := by unfold sizeofTy sizeofAux; rfl
    have ho0 : (Int64.ofInt ((o + 0 : Nat) : Int)).toInt = (o : Int) := by
      rw [Nat.add_zero]; exact int64_ofNat_toInt_lt (by omega)
    have ho8 : (Int64.ofInt ((o + 8 : Nat) : Int)).toInt = (o : Int) + 8 := by
      rw [int64_ofNat_toInt_lt _hlim]; omega
    simp only [ModSet.conflicts, hszP, List.any_cons, List.any_nil, Bool.or_false, ho0, ho8,
      beq_self_eq_true, Bool.true_and]
    simp
  have _hSt1' : PCMSt _m1 (PointsToAny prog.tags b (o + 8) (.ptr (.structTy "list_node")) ∗
      (StackSlot prog.tags _b (.ptr (.structTy "list_head")) (.ptr b (Int64.ofInt (o : Int))) ∗
       PointsToRW prog.tags b (o + 0) (.ptr (.structTy "list_node")) .null)) _F :=
    _hSt1.conseq (by pcm_cancel)
  refine WP.assign_pointsToAny rfl rfl rfl hnomod rfl _hSt1' fun _m2 _hSt2 => ?_
  rw [Nat.add_zero] at _hSt2
  simp only [List.isEmpty, ↓reduceIte]
  pcm_steps

/-! ### 4.7 `ssh2_ntohu32` -/

private def ntohu32Spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := sourceTU_fn_ssh2_ntohu32.params.map (·.ty)
  retTy := sourceTU_fn_ssh2_ntohu32.retTy
  ghost := BlockId × Nat × UInt8 × UInt8 × UInt8 × UInt8
  pre := fun g args =>
    let (b, o, b0, b1, b2, b3) := g
    ⌜args = [.ptr b (Int64.ofInt (o : Int))] ∧ o + 4 < ptrDiffLimit⌝ ∗
    PointsTo tags b o Frac.half (.int .u8) (.int .u8 b0.toBitVec) ∗
    PointsTo tags b (o + 1) Frac.half (.int .u8) (.int .u8 b1.toBitVec) ∗
    PointsTo tags b (o + 2) Frac.half (.int .u8) (.int .u8 b2.toBitVec) ∗
    PointsTo tags b (o + 3) Frac.half (.int .u8) (.int .u8 b3.toBitVec)
  post := fun g _ rv =>
    let (b, o, b0, b1, b2, b3) := g
    ⌜rv = .int .u32 ((((BitVec.ofNat 32 b0.toNat <<< 24) |||
                        (BitVec.ofNat 32 b1.toNat <<< 16)) |||
                        (BitVec.ofNat 32 b2.toNat <<< 8)) |||
                        BitVec.ofNat 32 b3.toNat)⌝ ∗
    PointsTo tags b o Frac.half (.int .u8) (.int .u8 b0.toBitVec) ∗
    PointsTo tags b (o + 1) Frac.half (.int .u8) (.int .u8 b1.toBitVec) ∗
    PointsTo tags b (o + 2) Frac.half (.int .u8) (.int .u8 b2.toBitVec) ∗
    PointsTo tags b (o + 3) Frac.half (.int .u8) (.int .u8 b3.toBitVec)

private theorem ntohu32_body {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "ssh2_ntohu32" sourceTU_fn_ssh2_ntohu32 (ntohu32Spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b, o, b0, b1, b2, b3⟩
  have ⟨⟨heq, _hlim⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  injection heq with h1; subst h1
  refine WP.of_det rfl (WP.of_det rfl (WP.of_exprPure rfl (WP.of_exprPure rfl (WP.of_exprPure rfl ?_))))
  have _hStBuf := _hSt.conseq (psep_assoc _ _ _).mp
  have ⟨F0, hs0⟩ := pcmst_right _hSt
  have ⟨_, hs1⟩ := pcmst_right hs0
  have ⟨_, hs2⟩ := pcmst_right hs1
  have ⟨_, hs3⟩ := pcmst_right hs2
  have hs0' : PCMSt _m (PointsTo prog.tags b (o + 0) Frac.half (.int .u8) (.int .u8 b0.toBitVec) ∗
      (PointsTo prog.tags b (o + 1) Frac.half (.int .u8) (.int .u8 b1.toBitVec) ∗
       PointsTo prog.tags b (o + 2) Frac.half (.int .u8) (.int .u8 b2.toBitVec) ∗
       PointsTo prog.tags b (o + 3) Frac.half (.int .u8) (.int .u8 b3.toBitVec))) F0 := by
    rw [Nat.add_zero]; exact hs0
  refine eval_u8_cast_shl (idx := 0) (sh := 24) (ik := .u32) rfl rfl rfl rfl (by decide) rfl (by decide) rfl _hStBuf hs0' ?_
  refine WP.of_exprPure rfl ?_
  refine eval_u8_cast_shl (idx := 1) (sh := 16) (ik := .u32) rfl rfl rfl rfl (by decide) rfl (by decide) rfl _hStBuf hs1 ?_
  refine wp_bitor_uint (ik := .u32) rfl rfl rfl ?_
  refine WP.of_exprPure rfl ?_
  refine eval_u8_cast_shl (idx := 2) (sh := 8) (ik := .u32) rfl rfl rfl rfl (by decide) rfl (by decide) rfl _hStBuf hs2 ?_
  refine wp_bitor_uint (ik := .u32) rfl rfl rfl ?_
  refine WP.of_exprPure rfl ?_
  refine WP.of_exprPure rfl ?_
  refine eval_u8_cast_uint (idx := 3) (ik := .u32) rfl rfl rfl (by decide) rfl _hStBuf (hs3.conseq (psep_emp_right _).mpr) ?_
  refine wp_bitor_uint (ik := .u32) rfl rfl rfl ?_
  refine WP.return_val_pcm rfl rfl (Common.castVal_int_self (k := .u32) rfl) rfl
    (PCMSt.free_stackSlot (_hSt.conseq (psep_assoc _ _ _).mp)) fun hfr =>
    hk _ _ _ (hfr.conseq (psep_pure_intro_left rfl (psep_emp_left _).mp)) trivial

/-! ### 4.8 `ssh2_ntohu64` -/

private def ntohu64Spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := sourceTU_fn_ssh2_ntohu64.params.map (·.ty)
  retTy := sourceTU_fn_ssh2_ntohu64.retTy
  ghost := BlockId × Nat × UInt8 × UInt8 × UInt8 × UInt8 × UInt8 × UInt8 × UInt8 × UInt8
  pre := fun g args =>
    let (b, o, b0, b1, b2, b3, b4, b5, b6, b7) := g
    ⌜args = [.ptr b (Int64.ofInt (o : Int))] ∧ o + 8 < ptrDiffLimit⌝ ∗
    PointsTo tags b o Frac.half (.int .u8) (.int .u8 b0.toBitVec) ∗
    PointsTo tags b (o + 1) Frac.half (.int .u8) (.int .u8 b1.toBitVec) ∗
    PointsTo tags b (o + 2) Frac.half (.int .u8) (.int .u8 b2.toBitVec) ∗
    PointsTo tags b (o + 3) Frac.half (.int .u8) (.int .u8 b3.toBitVec) ∗
    PointsTo tags b (o + 4) Frac.half (.int .u8) (.int .u8 b4.toBitVec) ∗
    PointsTo tags b (o + 5) Frac.half (.int .u8) (.int .u8 b5.toBitVec) ∗
    PointsTo tags b (o + 6) Frac.half (.int .u8) (.int .u8 b6.toBitVec) ∗
    PointsTo tags b (o + 7) Frac.half (.int .u8) (.int .u8 b7.toBitVec)
  post := fun g _ rv =>
    let (b, o, b0, b1, b2, b3, b4, b5, b6, b7) := g
    ⌜rv = .int .u64 ((((((((BitVec.ofNat 64 b0.toNat <<< 56) |||
                            (BitVec.ofNat 64 b1.toNat <<< 48)) |||
                            (BitVec.ofNat 64 b2.toNat <<< 40)) |||
                            (BitVec.ofNat 64 b3.toNat <<< 32)) |||
                            (BitVec.ofNat 64 b4.toNat <<< 24)) |||
                            (BitVec.ofNat 64 b5.toNat <<< 16)) |||
                            (BitVec.ofNat 64 b6.toNat <<< 8)) |||
                            BitVec.ofNat 64 b7.toNat)⌝ ∗
    PointsTo tags b o Frac.half (.int .u8) (.int .u8 b0.toBitVec) ∗
    PointsTo tags b (o + 1) Frac.half (.int .u8) (.int .u8 b1.toBitVec) ∗
    PointsTo tags b (o + 2) Frac.half (.int .u8) (.int .u8 b2.toBitVec) ∗
    PointsTo tags b (o + 3) Frac.half (.int .u8) (.int .u8 b3.toBitVec) ∗
    PointsTo tags b (o + 4) Frac.half (.int .u8) (.int .u8 b4.toBitVec) ∗
    PointsTo tags b (o + 5) Frac.half (.int .u8) (.int .u8 b5.toBitVec) ∗
    PointsTo tags b (o + 6) Frac.half (.int .u8) (.int .u8 b6.toBitVec) ∗
    PointsTo tags b (o + 7) Frac.half (.int .u8) (.int .u8 b7.toBitVec)

private theorem ntohu64_body {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "ssh2_ntohu64" sourceTU_fn_ssh2_ntohu64 (ntohu64Spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b, o, b0, b1, b2, b3, b4, b5, b6, b7⟩
  have ⟨⟨heq, _hlim⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  injection heq with h1; subst h1
  refine WP.of_det rfl (WP.of_det rfl (WP.of_exprPure rfl (WP.of_exprPure rfl (WP.of_exprPure rfl (WP.of_exprPure rfl
    (WP.of_exprPure rfl (WP.of_exprPure rfl (WP.of_exprPure rfl ?_))))))))
  have _hStBuf := _hSt.conseq (psep_assoc _ _ _).mp
  have ⟨F0, hs0⟩ := pcmst_right _hSt
  have ⟨_, hs1⟩ := pcmst_right hs0
  have ⟨_, hs2⟩ := pcmst_right hs1
  have ⟨_, hs3⟩ := pcmst_right hs2
  have ⟨_, hs4⟩ := pcmst_right hs3
  have ⟨_, hs5⟩ := pcmst_right hs4
  have ⟨_, hs6⟩ := pcmst_right hs5
  have ⟨_, hs7⟩ := pcmst_right hs6
  have hs0' : PCMSt _m (PointsTo prog.tags b (o + 0) Frac.half (.int .u8) (.int .u8 b0.toBitVec) ∗
      (PointsTo prog.tags b (o + 1) Frac.half (.int .u8) (.int .u8 b1.toBitVec) ∗
       PointsTo prog.tags b (o + 2) Frac.half (.int .u8) (.int .u8 b2.toBitVec) ∗
       PointsTo prog.tags b (o + 3) Frac.half (.int .u8) (.int .u8 b3.toBitVec) ∗
       PointsTo prog.tags b (o + 4) Frac.half (.int .u8) (.int .u8 b4.toBitVec) ∗
       PointsTo prog.tags b (o + 5) Frac.half (.int .u8) (.int .u8 b5.toBitVec) ∗
       PointsTo prog.tags b (o + 6) Frac.half (.int .u8) (.int .u8 b6.toBitVec) ∗
       PointsTo prog.tags b (o + 7) Frac.half (.int .u8) (.int .u8 b7.toBitVec))) F0 := by
    rw [Nat.add_zero]; exact hs0
  refine eval_u8_cast_shl (idx := 0) (sh := 56) (ik := .u64) rfl rfl rfl rfl (by decide) rfl (by decide) rfl _hStBuf hs0' ?_
  refine WP.of_exprPure rfl ?_
  refine eval_u8_cast_shl (idx := 1) (sh := 48) (ik := .u64) rfl rfl rfl rfl (by decide) rfl (by decide) rfl _hStBuf hs1 ?_
  refine wp_bitor_uint (ik := .u64) rfl rfl rfl ?_
  refine WP.of_exprPure rfl ?_
  refine eval_u8_cast_shl (idx := 2) (sh := 40) (ik := .u64) rfl rfl rfl rfl (by decide) rfl (by decide) rfl _hStBuf hs2 ?_
  refine wp_bitor_uint (ik := .u64) rfl rfl rfl ?_
  refine WP.of_exprPure rfl ?_
  refine eval_u8_cast_shl (idx := 3) (sh := 32) (ik := .u64) rfl rfl rfl rfl (by decide) rfl (by decide) rfl _hStBuf hs3 ?_
  refine wp_bitor_uint (ik := .u64) rfl rfl rfl ?_
  refine WP.of_exprPure rfl ?_
  refine eval_u8_cast_shl (idx := 4) (sh := 24) (ik := .u64) rfl rfl rfl rfl (by decide) rfl (by decide) rfl _hStBuf hs4 ?_
  refine wp_bitor_uint (ik := .u64) rfl rfl rfl ?_
  refine WP.of_exprPure rfl ?_
  refine eval_u8_cast_shl (idx := 5) (sh := 16) (ik := .u64) rfl rfl rfl rfl (by decide) rfl (by decide) rfl _hStBuf hs5 ?_
  refine wp_bitor_uint (ik := .u64) rfl rfl rfl ?_
  refine WP.of_exprPure rfl ?_
  refine eval_u8_cast_shl (idx := 6) (sh := 8) (ik := .u64) rfl rfl rfl rfl (by decide) rfl (by decide) rfl _hStBuf hs6 ?_
  refine wp_bitor_uint (ik := .u64) rfl rfl rfl ?_
  refine WP.of_exprPure rfl ?_
  refine WP.of_exprPure rfl ?_
  refine eval_u8_cast_uint (idx := 7) (ik := .u64) rfl rfl rfl (by decide) rfl _hStBuf (hs7.conseq (psep_emp_right _).mpr) ?_
  refine wp_bitor_uint (ik := .u64) rfl rfl rfl ?_
  refine WP.return_val_pcm rfl rfl (Common.castVal_int_self (k := .u64) rfl) rfl
    (PCMSt.free_stackSlot (_hSt.conseq (psep_assoc _ _ _).mp)) fun hfr =>
    hk _ _ _ (hfr.conseq (psep_pure_intro_left rfl (psep_emp_left _).mp)) trivial

/-! ### 4.9 `ssh2_htonu32` -/

private def htonu32Spec : PCMFnSpec where
  paramTys := sourceTU_fn_ssh2_htonu32.params.map (·.ty)
  retTy := sourceTU_fn_ssh2_htonu32.retTy
  ghost := BlockId × Nat × BlockMeta × BitVec 32
  pre := fun g args =>
    let (b, o, bm, v) := g
    ⌜args = [.ptr b (Int64.ofInt (o : Int)), .int .u32 v] ∧ bm.perm = .rw ∧ o + 4 ≤ bm.size⌝ ∗
    BlockInfo b bm ∗ Uninit b o 4
  post := fun g _ _ =>
    let (b, o, bm, v) := g
    let u0 := UInt8.ofBitVec (BitVec.ofInt 8 (((v >>> 24) &&& 255#32).toNat : Int))
    let u1 := UInt8.ofBitVec (BitVec.ofInt 8 (((v >>> 16) &&& 255#32).toNat : Int))
    let u2 := UInt8.ofBitVec (BitVec.ofInt 8 (((v >>> 8) &&& 255#32).toNat : Int))
    let u3 := UInt8.ofBitVec (BitVec.ofInt 8 ((v &&& 255#32).toNat : Int))
    BlockInfo b bm ∗
    BytesAt b o Frac.full [u0] ∗ BytesAt b (o + 1) Frac.full [u1] ∗
    BytesAt b (o + 2) Frac.full [u2] ∗ BytesAt b (o + 3) Frac.full [u3]

private theorem htonu32_write_byte {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    {m : Mem} {os : OSState} {env : Env} {blks : List BlockId} {kCont : Cont}
    {Φ : Val → Mem → OSState → Prop}
    {b bBuf bVal : BlockId} {o idx rem sh : Nat} {bm : BlockMeta} {v : BitVec 32} {R : PProp} {F : Heaplet}
    (hbuf : env.lookup "buf" = some (bBuf, .ptr (.int .u8)))
    (hval : env.lookup "value" = some (bVal, .typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))
    (hrw : bm.perm = .rw) (hbound : o + idx ≤ bm.size)
    (hidx : (BitVec.ofInt IntKind.i32.bits (idx : Int)).toInt = (idx : Int))
    (hsh_lt : sh < 32) (hsh32 : (BitVec.ofInt IntKind.i32.bits (sh : Int)).toInt = (sh : Int))
    (hs : PCMSt m (StackSlot prog.tags bBuf (.ptr (.int .u8)) (.ptr b (Int64.ofInt (o : Int))) ∗
      StackSlot prog.tags bVal (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))) (.int .u32 v) ∗
      BlockInfo b bm ∗ Uninit b (o + idx) (rem + 1) ∗ R) F)
    (hk : ∀ m', PCMSt m' (StackSlot prog.tags bBuf (.ptr (.int .u8)) (.ptr b (Int64.ofInt (o : Int))) ∗
      StackSlot prog.tags bVal (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))) (.int .u32 v) ∗
      BlockInfo b bm ∗ BytesAt b (o + idx) Frac.full [UInt8.ofBitVec (BitVec.ofInt 8 (((v >>> sh) &&& 255#32).toNat : Int))] ∗
      Uninit b (o + idx + 1) rem ∗ R) F →
      WP prog cfg ext n (.running (.stmt .nop) env blks m' os kCont) Φ) :
    WP prog cfg ext n (.running (.stmt (.expr (.assign .eq (.index (.var "buf") (.lit (idx : Int) .i32))
      (.cast (.int .u8) (.paren (.binary .bitAnd (.paren (.binary .shr (.var "value") (.lit (sh : Int) .i32))) (.lit 255 .i32)))))))
      env blks m os kCont) Φ := by
  refine WP.of_det rfl (WP.of_exprPure rfl (WP.of_exprPure rfl ?_))
  refine WP.read_var_stackSlot hbuf rfl rfl rfl hs fun _ => ?_
  refine WP.of_exprPure rfl (WP.of_exprPure rfl ?_)
  have ⟨_, hsVal⟩ := pcmst_right hs
  have ⟨_, hsBlk⟩ := pcmst_right hsVal
  refine WP.index_lval_byte rfl (by unfold sizeofTy sizeofAux; rfl)
    (by simpa [IntKind.signed] using hidx) hbound (blockInfo_live hsBlk) ?_
  refine WP.of_exprPure rfl (WP.of_exprPure rfl (WP.of_exprPure rfl (WP.of_exprPure rfl (WP.of_exprPure rfl (WP.of_exprPure rfl ?_)))))
  refine WP.read_var_stackSlot hval rfl rfl rfl hsVal fun _ => ?_
  refine WP.of_exprPure rfl (WP.of_exprPure rfl ?_)
  have hshr : applyBinary cfg prog.tags m .shr (.int .u32 v) (CTy.typedef "uint32_t" (CTy.typedef "__uint32_t" (CTy.int .u32))).decay
      (ofIntCast .i32 (sh : Int)) (.int .i32) = some (.int .u32 (v >>> sh), .int .u32) := by
    unfold applyBinary evalIntBinary
    have hp : IntKind.u32.promote = .u32 := rfl
    have hs32 : IntKind.i32.signed = true := rfl
    have hu32 : IntKind.u32.signed = false := rfl
    simp only [CTy.decay, CTy.isPtr, CTy.unqual, Bool.or_self, Bool.false_eq_true, ↓reduceIte,
      ofIntCast, valAsInt?, hp, hs32, hu32, hsh32,
      show 0 ≤ (sh : Int) by omega, show (sh : Int) < (IntKind.u32.bits : Int) by change (sh : Int) < 32; omega,
      decide_true, Bool.and_self, guard_true, bind, Option.bind, pure, Pure.pure,
      Int.toNat_natCast, Option.some.injEq]
    change (Val.int .u32 (BitVec.ofInt 32 (v.toNat : Int) >>> sh), CTy.int .u32) =
      (Val.int .u32 (v >>> sh), CTy.int .u32)
    have h1 : BitVec.ofInt 32 (v.toNat : Int) = v := by simp
    rw [h1]
  refine WP.of_exprPure (es' := .ret (.rval (.int .u32 (v >>> sh)) (.int .u32)) [.binLhsF .bitAnd (CExpr.lit 255 .i32), .castF (.int .u8), .assignRhsF .eq b (Int64.ofInt ((o + idx : Nat) : Int)) (.int .u8)]) (m' := m) (mods' := []) (by simp [stepExprPure, hshr]) ?_
  refine WP.of_exprPure rfl (WP.of_exprPure rfl ?_)
  have hand : applyBinary cfg prog.tags m .bitAnd (.int .u32 (v >>> sh)) (.int .u32)
      (ofIntCast .i32 255) (.int .i32) = some (.int .u32 ((v >>> sh) &&& 255#32), .int .u32) := by
    unfold applyBinary evalIntBinary
    have hua : IntKind.u32.usualArith .i32 = .u32 := rfl
    have hs32 : IntKind.i32.signed = true := rfl
    have hu32 : IntKind.u32.signed = false := rfl
    simp only [CTy.isPtr, CTy.unqual, Bool.or_self, Bool.false_eq_true, ↓reduceIte,
      ofIntCast, valAsInt?, hua, hs32, hu32,
      bind, Option.bind, pure, Pure.pure, Option.some.injEq]
    change (Val.int .u32 (BitVec.ofInt 32 ((v >>> sh).toNat : Int) &&& BitVec.ofInt 32 (BitVec.ofInt 32 255).toInt), CTy.int .u32) = _
    have h1 : BitVec.ofInt 32 ((v >>> sh).toNat : Int) = v >>> sh := by
      rw [BitVec.ofInt_natCast, BitVec.ofNat_toNat]; simp
    rw [h1]; rfl
  refine WP.of_exprPure (es' := .ret (.rval (.int .u32 ((v >>> sh) &&& 255#32)) (.int .u32)) [.castF (.int .u8), .assignRhsF .eq b (Int64.ofInt ((o + idx : Nat) : Int)) (.int .u8)]) (m' := m) (mods' := []) (by simp [stepExprPure, hand]) ?_
  have hcast8 : castVal m (.int .u8) (.int .u32 ((v >>> sh) &&& 255#32)) =
      some (.int .u8 (BitVec.ofInt 8 (((v >>> sh) &&& 255#32).toNat : Int))) := by
    unfold castVal; simp only [CTy.unqual, CTy.isVoid, CTy.intKind?, IntKind.signed, ofIntCast, Bool.false_eq_true, ↓reduceIte]; rfl
  refine WP.of_exprPure (es' := .ret (.rval (.int .u8 (BitVec.ofInt 8 (((v >>> sh) &&& 255#32).toNat : Int))) (.int .u8)) [.assignRhsF .eq b (Int64.ofInt ((o + idx : Nat) : Int)) (.int .u8)]) (m' := m) (mods' := []) (by simp [stepExprPure, hcast8]) ?_
  have hsAssign : PCMSt m (BlockInfo b bm ∗ Uninit b (o + idx) (rem + 1) ∗
      (StackSlot prog.tags bBuf (.ptr (.int .u8)) (.ptr b (Int64.ofInt (o : Int))) ∗
       StackSlot prog.tags bVal (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))) (.int .u32 v) ∗ R)) F :=
    hs.conseq (by pcm_cancel)
  refine WP.assign_u8_uninit_head hrw rfl (castVal_int_self rfl) hsAssign fun m' hs' => ?_
  exact WP.discard_pcm (hk m' (hs'.conseq (by pcm_cancel)))

private theorem htonu32_write_byte3 {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    {m : Mem} {os : OSState} {env : Env} {blks : List BlockId} {kCont : Cont}
    {Φ : Val → Mem → OSState → Prop}
    {b bBuf bVal : BlockId} {o : Nat} {bm : BlockMeta} {v : BitVec 32} {R : PProp} {F : Heaplet}
    (hbuf : env.lookup "buf" = some (bBuf, .ptr (.int .u8)))
    (hval : env.lookup "value" = some (bVal, .typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))
    (hrw : bm.perm = .rw) (hbound : o + 3 ≤ bm.size)
    (hs : PCMSt m (StackSlot prog.tags bBuf (.ptr (.int .u8)) (.ptr b (Int64.ofInt (o : Int))) ∗
      StackSlot prog.tags bVal (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))) (.int .u32 v) ∗
      BlockInfo b bm ∗ Uninit b (o + 3) 1 ∗ R) F)
    (hk : ∀ m', PCMSt m' (StackSlot prog.tags bBuf (.ptr (.int .u8)) (.ptr b (Int64.ofInt (o : Int))) ∗
      StackSlot prog.tags bVal (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))) (.int .u32 v) ∗
      BlockInfo b bm ∗ BytesAt b (o + 3) Frac.full [UInt8.ofBitVec (BitVec.ofInt 8 ((v &&& 255#32).toNat : Int))] ∗
      Uninit b (o + 3 + 1) 0 ∗ R) F →
      WP prog cfg ext n (.running (.stmt .nop) env blks m' os kCont) Φ) :
    WP prog cfg ext n (.running (.stmt (.expr (.assign .eq (.index (.var "buf") (.lit 3 .i32))
      (.cast (.int .u8) (.paren (.binary .bitAnd (.var "value") (.lit 255 .i32)))))))
      env blks m os kCont) Φ := by
  refine WP.of_det rfl (WP.of_exprPure rfl (WP.of_exprPure rfl ?_))
  refine WP.read_var_stackSlot hbuf rfl rfl rfl hs fun _ => ?_
  refine WP.of_exprPure rfl (WP.of_exprPure rfl ?_)
  have ⟨_, hsVal⟩ := pcmst_right hs
  have ⟨_, hsBlk⟩ := pcmst_right hsVal
  refine WP.index_lval_byte (i := 3) rfl (by unfold sizeofTy sizeofAux; rfl) rfl hbound
    (blockInfo_live hsBlk) ?_
  refine WP.of_exprPure rfl (WP.of_exprPure rfl (WP.of_exprPure rfl (WP.of_exprPure rfl ?_)))
  refine WP.read_var_stackSlot hval rfl rfl rfl hsVal fun _ => ?_
  refine WP.of_exprPure rfl (WP.of_exprPure rfl ?_)
  have hand : applyBinary cfg prog.tags m .bitAnd (.int .u32 v) (CTy.typedef "uint32_t" (CTy.typedef "__uint32_t" (CTy.int .u32))).decay
      (ofIntCast .i32 255) (.int .i32) = some (.int .u32 (v &&& 255#32), .int .u32) := by
    unfold applyBinary evalIntBinary
    have hua : IntKind.u32.usualArith .i32 = .u32 := rfl
    have hs32 : IntKind.i32.signed = true := rfl
    have hu32 : IntKind.u32.signed = false := rfl
    simp only [CTy.decay, CTy.isPtr, CTy.unqual, Bool.or_self, Bool.false_eq_true, ↓reduceIte,
      ofIntCast, valAsInt?, hua, hs32, hu32,
      bind, Option.bind, pure, Pure.pure, Option.some.injEq]
    change (Val.int .u32 (BitVec.ofInt 32 (v.toNat : Int) &&& BitVec.ofInt 32 (BitVec.ofInt 32 255).toInt), CTy.int .u32) = _
    have h1 : BitVec.ofInt 32 (v.toNat : Int) = v := by rw [BitVec.ofInt_natCast, BitVec.ofNat_toNat]; simp
    rw [h1]; rfl
  refine WP.of_exprPure (es' := .ret (.rval (.int .u32 (v &&& 255#32)) (.int .u32)) [.castF (.int .u8), .assignRhsF .eq b (Int64.ofInt ((o + 3 : Nat) : Int)) (.int .u8)]) (m' := m) (mods' := []) (by simp [stepExprPure, hand]) ?_
  have hcast8 : castVal m (.int .u8) (.int .u32 (v &&& 255#32)) =
      some (.int .u8 (BitVec.ofInt 8 ((v &&& 255#32).toNat : Int))) := by
    unfold castVal; simp only [CTy.unqual, CTy.isVoid, CTy.intKind?, IntKind.signed, ofIntCast, Bool.false_eq_true, ↓reduceIte]; rfl
  refine WP.of_exprPure (es' := .ret (.rval (.int .u8 (BitVec.ofInt 8 ((v &&& 255#32).toNat : Int))) (.int .u8)) [.assignRhsF .eq b (Int64.ofInt ((o + 3 : Nat) : Int)) (.int .u8)]) (m' := m) (mods' := []) (by simp [stepExprPure, hcast8]) ?_
  have hsAssign : PCMSt m (BlockInfo b bm ∗ Uninit b (o + 3) 1 ∗
      (StackSlot prog.tags bBuf (.ptr (.int .u8)) (.ptr b (Int64.ofInt (o : Int))) ∗
       StackSlot prog.tags bVal (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))) (.int .u32 v) ∗ R)) F :=
    hs.conseq (by pcm_cancel)
  refine WP.assign_u8_uninit_head hrw rfl (castVal_int_self rfl) hsAssign fun m' hs' => ?_
  exact WP.discard_pcm (hk m' (hs'.conseq (by pcm_cancel)))

private theorem htonu32_body {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "ssh2_htonu32" sourceTU_fn_ssh2_htonu32 htonu32Spec := by
  pcm_enter
  rename_i bBuf _hcan0
  rcases _g with ⟨b, o, bm, v⟩
  have ⟨⟨heq, hrw, hhi⟩, _hStClean⟩ := _hSt.elim_pure_sep_right
  injection heq with h1 h2; injection h2 with h2'; injection h2' with _ h2''; subst h1 h2''
  let v32 : BitVec 32 := _bv
  refine WP.of_det rfl ?_
  have hs0 : PCMSt _m (StackSlot prog.tags bBuf (.ptr (.int .u8)) (.ptr b (Int64.ofInt (o : Int))) ∗
      StackSlot prog.tags _b (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))) (.int .u32 v32) ∗
      BlockInfo b bm ∗ Uninit b (o + 0) 4 ∗ pemp) _F := by
    rw [Nat.add_zero]; exact _hStClean.conseq (by pcm_cancel)
  refine htonu32_write_byte (idx := 0) (rem := 3) (sh := 24) rfl rfl hrw (by omega) rfl (by decide) rfl hs0 fun _m1 hs1 => ?_
  refine WP.of_det rfl ?_
  rw [show o + 0 + 1 = o + 1 by omega, Nat.add_zero] at hs1
  have hs1' : PCMSt _m1 (StackSlot prog.tags bBuf (.ptr (.int .u8)) (.ptr b (Int64.ofInt (o : Int))) ∗
      StackSlot prog.tags _b (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))) (.int .u32 v32) ∗
      BlockInfo b bm ∗ Uninit b (o + 1) 3 ∗
      BytesAt b o Frac.full [UInt8.ofBitVec (BitVec.ofInt 8 (((v32 >>> 24) &&& 255#32).toNat : Int))]) _F :=
    hs1.conseq (by pcm_cancel)
  refine htonu32_write_byte (idx := 1) (rem := 2) (sh := 16) rfl rfl hrw (by omega) rfl (by decide) rfl hs1' fun _m2 hs2 => ?_
  refine WP.of_det rfl ?_
  rw [show o + 1 + 1 = o + 2 by omega] at hs2
  have hs2' : PCMSt _m2 (StackSlot prog.tags bBuf (.ptr (.int .u8)) (.ptr b (Int64.ofInt (o : Int))) ∗
      StackSlot prog.tags _b (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))) (.int .u32 v32) ∗
      BlockInfo b bm ∗ Uninit b (o + 2) 2 ∗
      (BytesAt b o Frac.full [UInt8.ofBitVec (BitVec.ofInt 8 (((v32 >>> 24) &&& 255#32).toNat : Int))] ∗
       BytesAt b (o + 1) Frac.full [UInt8.ofBitVec (BitVec.ofInt 8 (((v32 >>> 16) &&& 255#32).toNat : Int))])) _F :=
    hs2.conseq (by pcm_cancel)
  refine htonu32_write_byte (idx := 2) (rem := 1) (sh := 8) rfl rfl hrw (by omega) rfl (by decide) rfl hs2' fun _m3 hs3 => ?_
  refine WP.of_det rfl ?_
  rw [show o + 2 + 1 = o + 3 by omega] at hs3
  have hs3' : PCMSt _m3 (StackSlot prog.tags bBuf (.ptr (.int .u8)) (.ptr b (Int64.ofInt (o : Int))) ∗
      StackSlot prog.tags _b (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))) (.int .u32 v32) ∗
      BlockInfo b bm ∗ Uninit b (o + 3) 1 ∗
      (BytesAt b o Frac.full [UInt8.ofBitVec (BitVec.ofInt 8 (((v32 >>> 24) &&& 255#32).toNat : Int))] ∗
       BytesAt b (o + 1) Frac.full [UInt8.ofBitVec (BitVec.ofInt 8 (((v32 >>> 16) &&& 255#32).toNat : Int))] ∗
       BytesAt b (o + 2) Frac.full [UInt8.ofBitVec (BitVec.ofInt 8 (((v32 >>> 8) &&& 255#32).toNat : Int))])) _F :=
    hs3.conseq (by pcm_cancel)
  refine htonu32_write_byte3 rfl rfl hrw (by omega) hs3' fun _m4 hs4 => ?_
  have _hSt : PCMSt _m4 (StackSlot prog.tags bBuf (.ptr (.int .u8)) (.ptr b (Int64.ofInt (o : Int))) ∗
      StackSlot prog.tags _b (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))) (.int .u32 v32) ∗
      BlockInfo b bm ∗
      BytesAt b o Frac.full [UInt8.ofBitVec (BitVec.ofInt 8 (((v32 >>> 24) &&& 255#32).toNat : Int))] ∗
      BytesAt b (o + 1) Frac.full [UInt8.ofBitVec (BitVec.ofInt 8 (((v32 >>> 16) &&& 255#32).toNat : Int))] ∗
      BytesAt b (o + 2) Frac.full [UInt8.ofBitVec (BitVec.ofInt 8 (((v32 >>> 8) &&& 255#32).toNat : Int))] ∗
      BytesAt b (o + 3) Frac.full [UInt8.ofBitVec (BitVec.ofInt 8 ((v32 &&& 255#32).toNat : Int))]) _F := by
    have hs4a : PCMSt _m4 (Uninit b (o + 3 + 1) 0 ∗
        (StackSlot prog.tags bBuf (.ptr (.int .u8)) (.ptr b (Int64.ofInt (o : Int))) ∗
         StackSlot prog.tags _b (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))) (.int .u32 v32) ∗
         BlockInfo b bm ∗
         BytesAt b o Frac.full [UInt8.ofBitVec (BitVec.ofInt 8 (((v32 >>> 24) &&& 255#32).toNat : Int))] ∗
         BytesAt b (o + 1) Frac.full [UInt8.ofBitVec (BitVec.ofInt 8 (((v32 >>> 16) &&& 255#32).toNat : Int))] ∗
         BytesAt b (o + 2) Frac.full [UInt8.ofBitVec (BitVec.ofInt 8 (((v32 >>> 8) &&& 255#32).toNat : Int))] ∗
         BytesAt b (o + 3) Frac.full [UInt8.ofBitVec (BitVec.ofInt 8 ((v32 &&& 255#32).toNat : Int))])) _F :=
      hs4.conseq (by pcm_cancel)
    exact hs4a.conseq ((psep_mono_left (Uninit_zero b (o + 3 + 1)).mp).trans (psep_emp_left _).mp)
  pcm_steps

/-! ## 5. Public Contract Discharge for All 9 Functions of `src/misc.c` -/

theorem misc_contracts {prog : Prog} {env : Env} {m0 : Mem} {os0 : OSState}
    (htags : prog.tags = baseProg.tags)
    (hfns : prog.fns = baseProg.fns)
    (hprotos : prog.fnProtos = baseProg.fnProtos) :
    ∀ c ∈ Misc.sourceTUContracts, ContractProved prog env m0 os0 c := by
  intro c hc m os args kept hlen htyped hpre
  change c ∈ [ssh2_ntohu32_contract, ssh2_ntohu64_contract, ssh2_htonu32_contract,
    libssh2_trace_contract, libssh2_trace_sethandler_contract, ssh2_list_init_contract,
    ssh2_list_first_contract, ssh2_list_next_contract, ssh2_list_prev_contract] at hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · -- 1. ssh2_ntohu32
    change args.length = 1 at hlen
    obtain ⟨p, rfl⟩ : ∃ p, args = [p] := by
      cases args with | nil => simp at hlen | cons a tl => cases tl with | nil => exact ⟨a, rfl⟩ | cons _ _ => simp at hlen
    obtain ⟨b, off, blk, bs, rfl, hmb, hlo, hhi, hblen, hrb⟩ := readable_bytes_list hpre
    rcases bs with _ | ⟨b0, _ | ⟨b1, _ | ⟨b2, _ | ⟨b3, _ | _⟩⟩⟩⟩ <;> simp at hblen
    obtain ⟨blk', hmb', _, hhi', _, hsRaw⟩ := of_frameHalf_readBytes (allowed := fun _ => False) hrb
    rw [hmb, Option.some.injEq] at hmb'; subst hmb'
    have hlim : off.toInt.toNat + 4 < ptrDiffLimit := by have := blk.sizeLt; omega
    have hs4 : PCMSt m (PointsTo prog.tags b off.toInt.toNat Frac.half (.int .u8) (.int .u8 b0.toBitVec) ∗
        PointsTo prog.tags b (off.toInt.toNat + 1) Frac.half (.int .u8) (.int .u8 b1.toBitVec) ∗
        PointsTo prog.tags b (off.toInt.toNat + 2) Frac.half (.int .u8) (.int .u8 b2.toBitVec) ∗
        PointsTo prog.tags b (off.toInt.toNat + 3) Frac.half (.int .u8) (.int .u8 b3.toBitVec))
        (frameHalfPCM m (fun _ => False)) := by
      refine hsRaw.conseq ?_
      have hsp : PointsToRaw b off.toInt.toNat Frac.half [MemByte.byte b0, .byte b1, .byte b2, .byte b3] ⊢
          PointsToRaw b off.toInt.toNat Frac.half [.byte b0] ∗
          PointsToRaw b (off.toInt.toNat + 1) Frac.half [.byte b1] ∗
          PointsToRaw b (off.toInt.toNat + 2) Frac.half [.byte b2] ∗
          PointsToRaw b (off.toInt.toNat + 3) Frac.half [.byte b3] := by
        have hstep : ∀ o' (x : MemByte) (xs : List MemByte),
            PointsToRaw b o' Frac.half (x :: xs) ⊢ PointsToRaw b o' Frac.half [x] ∗ PointsToRaw b (o' + 1) Frac.half xs :=
          fun o' x xs => (PointsToRaw_cons b o' Frac.half x xs).mp
        refine Entails.trans (hstep _ _ _) (psep_mono_right (Entails.trans (hstep _ _ _) ?_))
        simp only [Nat.add_assoc]
        refine psep_mono_right (Entails.trans (hstep _ _ _) ?_); simp only [Nat.add_assoc]
        exact Entails.refl _
      have hdup : BlockInfo b (BlockMeta.ofBlock blk) ∗ PointsToRaw b off.toInt.toNat Frac.half [.byte b0, .byte b1, .byte b2, .byte b3] ⊢
          (BlockInfo b (BlockMeta.ofBlock blk) ∗ PointsToRaw b off.toInt.toNat Frac.half [.byte b0]) ∗
          (BlockInfo b (BlockMeta.ofBlock blk) ∗ PointsToRaw b (off.toInt.toNat + 1) Frac.half [.byte b1]) ∗
          (BlockInfo b (BlockMeta.ofBlock blk) ∗ PointsToRaw b (off.toInt.toNat + 2) Frac.half [.byte b2]) ∗
          (BlockInfo b (BlockMeta.ofBlock blk) ∗ PointsToRaw b (off.toInt.toNat + 3) Frac.half [.byte b3]) :=
        (psep_mono_right hsp).trans (by pcm_cancel)
      exact hdup.trans (psep_mono (u8_pointsTo_of_byte (by change _ ≤ blk.size; omega))
        (psep_mono (u8_pointsTo_of_byte (by change _ ≤ blk.size; omega))
          (psep_mono (u8_pointsTo_of_byte (by change _ ≤ blk.size; omega))
            (u8_pointsTo_of_byte (by change _ ≤ blk.size; omega)))))
    have hprePCM : PCMSt m ((ntohu32Spec prog.tags).pre (b, off.toInt.toNat, b0, b1, b2, b3) [.ptr b off])
        (frameHalfPCM m (fun _ => False)) := by
      refine hs4.conseq (psep_pure_intro_left ⟨?_, hlim⟩ (Entails.refl _))
      rw [int64_ofInt_toInt_toNat hlo]
    have hvalid : ∀ n, PCMFnValid prog strict emptyExt n "ssh2_ntohu32" (ntohu32Spec prog.tags) :=
      PCMBodyValid.to_fnValid (by rw [hfns]; exact fn_ntohu32) ⟨rfl, rfl, rfl⟩ (fun _ => ntohu32_body)
    obtain ⟨s0, hcs, hterm, hpost⟩ := exec_pcm_nonvoid (ok := fun _ => false)
      (by rw [hfns]; exact fn_ntohu32) (by rw [hprotos]; exact proto_ntohu32) rfl rfl rfl rfl
      hvalid (by decide) (fun _ _ => rfl) (fun _ h => by cases h) (fun _ h => by cases h)
      (fun _ h => by cases h) (coerceCallArgs_of_argsOk (by decide) hlen htyped) hprePCM trivial
      (fun rv m' _ hp _ => by obtain ⟨rfl, _⟩ := hp.elim_pure_left; exact ⟨_, castVal_int_self rfl, rfl⟩)
    refine ⟨s0, hcs, hterm.1, hterm, fun rv m' os' hstar => ?_⟩
    obtain ⟨hp, _, hfr⟩ := hpost rv m' os' hstar
    obtain ⟨rfl, _⟩ := hp.elim_pure_left
    have hmb' : m'.blocks b = m.blocks b := hfr.1 b (by simp [hmb]) (fun h => h)
    have hrb' : m'.readBytes b off 4 = some ([b0, b1, b2, b3].map .byte) := by
      unfold Mem.readBytes at hrb ⊢; rw [hmb']; exact hrb
    refine ⟨⟨_, rfl⟩, ?_, hfr, globalsKept_of_frame_empty kept hfr⟩
    exact ⟨b, off, [b0, b1, b2, b3], rfl, hrb', rfl, by simpa [UInt32.toNat, List.foldl] using (be32_nat b0 b1 b2 b3).symm⟩
  · -- 2. ssh2_ntohu64
    change args.length = 1 at hlen
    obtain ⟨p, rfl⟩ : ∃ p, args = [p] := by
      cases args with | nil => simp at hlen | cons a tl => cases tl with | nil => exact ⟨a, rfl⟩ | cons _ _ => simp at hlen
    obtain ⟨b, off, blk, bs, rfl, hmb, hlo, hhi, hblen, hrb⟩ := readable_bytes_list hpre
    rcases bs with _ | ⟨b0, _ | ⟨b1, _ | ⟨b2, _ | ⟨b3, _ | ⟨b4, _ | ⟨b5, _ | ⟨b6, _ | ⟨b7, _ | _⟩⟩⟩⟩⟩⟩⟩⟩ <;> simp at hblen
    obtain ⟨blk', hmb', _, hhi', _, hsRaw⟩ := of_frameHalf_readBytes (allowed := fun _ => False) hrb
    rw [hmb, Option.some.injEq] at hmb'; subst hmb'
    have hlim : off.toInt.toNat + 8 < ptrDiffLimit := by have := blk.sizeLt; omega
    have hs8 : PCMSt m (PointsTo prog.tags b off.toInt.toNat Frac.half (.int .u8) (.int .u8 b0.toBitVec) ∗
        PointsTo prog.tags b (off.toInt.toNat + 1) Frac.half (.int .u8) (.int .u8 b1.toBitVec) ∗
        PointsTo prog.tags b (off.toInt.toNat + 2) Frac.half (.int .u8) (.int .u8 b2.toBitVec) ∗
        PointsTo prog.tags b (off.toInt.toNat + 3) Frac.half (.int .u8) (.int .u8 b3.toBitVec) ∗
        PointsTo prog.tags b (off.toInt.toNat + 4) Frac.half (.int .u8) (.int .u8 b4.toBitVec) ∗
        PointsTo prog.tags b (off.toInt.toNat + 5) Frac.half (.int .u8) (.int .u8 b5.toBitVec) ∗
        PointsTo prog.tags b (off.toInt.toNat + 6) Frac.half (.int .u8) (.int .u8 b6.toBitVec) ∗
        PointsTo prog.tags b (off.toInt.toNat + 7) Frac.half (.int .u8) (.int .u8 b7.toBitVec))
        (frameHalfPCM m (fun _ => False)) := by
      refine hsRaw.conseq ?_
      have hsp : PointsToRaw b off.toInt.toNat Frac.half [MemByte.byte b0, .byte b1, .byte b2, .byte b3, .byte b4, .byte b5, .byte b6, .byte b7] ⊢
          PointsToRaw b off.toInt.toNat Frac.half [.byte b0] ∗
          PointsToRaw b (off.toInt.toNat + 1) Frac.half [.byte b1] ∗
          PointsToRaw b (off.toInt.toNat + 2) Frac.half [.byte b2] ∗
          PointsToRaw b (off.toInt.toNat + 3) Frac.half [.byte b3] ∗
          PointsToRaw b (off.toInt.toNat + 4) Frac.half [.byte b4] ∗
          PointsToRaw b (off.toInt.toNat + 5) Frac.half [.byte b5] ∗
          PointsToRaw b (off.toInt.toNat + 6) Frac.half [.byte b6] ∗
          PointsToRaw b (off.toInt.toNat + 7) Frac.half [.byte b7] := by
        have hstep : ∀ o' (x : MemByte) (xs : List MemByte),
            PointsToRaw b o' Frac.half (x :: xs) ⊢ PointsToRaw b o' Frac.half [x] ∗ PointsToRaw b (o' + 1) Frac.half xs :=
          fun o' x xs => (PointsToRaw_cons b o' Frac.half x xs).mp
        refine Entails.trans (hstep _ _ _) (psep_mono_right (Entails.trans (hstep _ _ _) ?_)); simp only [Nat.add_assoc]
        refine psep_mono_right (Entails.trans (hstep _ _ _) ?_); simp only [Nat.add_assoc]
        refine psep_mono_right (Entails.trans (hstep _ _ _) ?_); simp only [Nat.add_assoc]
        refine psep_mono_right (Entails.trans (hstep _ _ _) ?_); simp only [Nat.add_assoc]
        refine psep_mono_right (Entails.trans (hstep _ _ _) ?_); simp only [Nat.add_assoc]
        refine psep_mono_right (Entails.trans (hstep _ _ _) ?_); simp only [Nat.add_assoc]
        exact Entails.refl _
      have hdup : BlockInfo b (BlockMeta.ofBlock blk) ∗ PointsToRaw b off.toInt.toNat Frac.half [.byte b0, .byte b1, .byte b2, .byte b3, .byte b4, .byte b5, .byte b6, .byte b7] ⊢
          (BlockInfo b (BlockMeta.ofBlock blk) ∗ PointsToRaw b off.toInt.toNat Frac.half [.byte b0]) ∗
          (BlockInfo b (BlockMeta.ofBlock blk) ∗ PointsToRaw b (off.toInt.toNat + 1) Frac.half [.byte b1]) ∗
          (BlockInfo b (BlockMeta.ofBlock blk) ∗ PointsToRaw b (off.toInt.toNat + 2) Frac.half [.byte b2]) ∗
          (BlockInfo b (BlockMeta.ofBlock blk) ∗ PointsToRaw b (off.toInt.toNat + 3) Frac.half [.byte b3]) ∗
          (BlockInfo b (BlockMeta.ofBlock blk) ∗ PointsToRaw b (off.toInt.toNat + 4) Frac.half [.byte b4]) ∗
          (BlockInfo b (BlockMeta.ofBlock blk) ∗ PointsToRaw b (off.toInt.toNat + 5) Frac.half [.byte b5]) ∗
          (BlockInfo b (BlockMeta.ofBlock blk) ∗ PointsToRaw b (off.toInt.toNat + 6) Frac.half [.byte b6]) ∗
          (BlockInfo b (BlockMeta.ofBlock blk) ∗ PointsToRaw b (off.toInt.toNat + 7) Frac.half [.byte b7]) :=
        (psep_mono_right hsp).trans (by pcm_cancel)
      exact hdup.trans (psep_mono (u8_pointsTo_of_byte (by change _ ≤ blk.size; omega))
        (psep_mono (u8_pointsTo_of_byte (by change _ ≤ blk.size; omega))
          (psep_mono (u8_pointsTo_of_byte (by change _ ≤ blk.size; omega))
            (psep_mono (u8_pointsTo_of_byte (by change _ ≤ blk.size; omega))
              (psep_mono (u8_pointsTo_of_byte (by change _ ≤ blk.size; omega))
                (psep_mono (u8_pointsTo_of_byte (by change _ ≤ blk.size; omega))
                  (psep_mono (u8_pointsTo_of_byte (by change _ ≤ blk.size; omega))
                    (u8_pointsTo_of_byte (by change _ ≤ blk.size; omega)))))))))
    have hprePCM : PCMSt m ((ntohu64Spec prog.tags).pre (b, off.toInt.toNat, b0, b1, b2, b3, b4, b5, b6, b7) [.ptr b off])
        (frameHalfPCM m (fun _ => False)) := by
      refine hs8.conseq (psep_pure_intro_left ⟨?_, hlim⟩ (Entails.refl _))
      rw [int64_ofInt_toInt_toNat hlo]
    have hvalid : ∀ n, PCMFnValid prog strict emptyExt n "ssh2_ntohu64" (ntohu64Spec prog.tags) :=
      PCMBodyValid.to_fnValid (by rw [hfns]; exact fn_ntohu64) ⟨rfl, rfl, rfl⟩ (fun _ => ntohu64_body)
    obtain ⟨s0, hcs, hterm, hpost⟩ := exec_pcm_nonvoid (ok := fun _ => false)
      (by rw [hfns]; exact fn_ntohu64) (by rw [hprotos]; exact proto_ntohu64) rfl rfl rfl rfl
      hvalid (by decide) (fun _ _ => rfl) (fun _ h => by cases h) (fun _ h => by cases h)
      (fun _ h => by cases h) (coerceCallArgs_of_argsOk (by decide) hlen htyped) hprePCM trivial
      (fun rv m' _ hp _ => by obtain ⟨rfl, _⟩ := hp.elim_pure_left; exact ⟨_, castVal_int_self rfl, rfl⟩)
    refine ⟨s0, hcs, hterm.1, hterm, fun rv m' os' hstar => ?_⟩
    obtain ⟨hp, _, hfr⟩ := hpost rv m' os' hstar
    obtain ⟨rfl, _⟩ := hp.elim_pure_left
    have hmb' : m'.blocks b = m.blocks b := hfr.1 b (by simp [hmb]) (fun h => h)
    have hrb' : m'.readBytes b off 8 = some ([b0, b1, b2, b3, b4, b5, b6, b7].map .byte) := by
      unfold Mem.readBytes at hrb ⊢; rw [hmb']; exact hrb
    refine ⟨⟨_, rfl⟩, ?_, hfr, globalsKept_of_frame_empty kept hfr⟩
    exact ⟨b, off, [b0, b1, b2, b3, b4, b5, b6, b7], rfl, hrb', rfl,
      by simpa [UInt64.toNat, List.foldl] using (be64_nat b0 b1 b2 b3 b4 b5 b6 b7).symm⟩
  · -- 3. ssh2_htonu32
    change args.length = 2 at hlen
    obtain ⟨p, varg, rfl⟩ : ∃ p varg, args = [p, varg] := by
      cases args with | nil => simp at hlen | cons a tl => cases tl with | nil => simp at hlen | cons b tl2 => cases tl2 with | nil => exact ⟨a, b, rfl⟩ | cons _ _ => simp at hlen
    obtain ⟨v, rfl⟩ := htyped _ _ (List.Mem.tail _ (List.Mem.head _))
    obtain ⟨⟨b, off, blk, rfl, hmb, hrw, hin⟩, hdisj⟩ := hpre
    obtain ⟨hlo, hhi⟩ := inBounds_iff.mp hin
    have hall : writes [.ptr b off] b := ⟨.ptr b off, List.Mem.head _, rfl⟩
    have hsRaw := of_frameHalf_fullSlice (allowed := writes [.ptr b off]) hall hmb hhi
    have hprePCM : PCMSt m (htonu32Spec.pre (b, off.toInt.toNat, BlockMeta.ofBlock blk, v) [.ptr b off, .int .u32 v])
        (frameHalfPCM m (writes [.ptr b off])) := by
      refine hsRaw.conseq (psep_pure_intro_left ⟨?_, hrw, hhi⟩ (Entails.refl _))
      rw [int64_ofInt_toInt_toNat hlo]
    have hvalid : ∀ n, PCMFnValid prog strict emptyExt n "ssh2_htonu32" htonu32Spec :=
      PCMBodyValid.to_fnValid (by rw [hfns]; exact fn_htonu32) ⟨rfl, rfl, rfl⟩ (fun _ => htonu32_body)
    obtain ⟨s0, hcs, hterm, hpost⟩ := exec_pcm_void (ok := fun _ => false)
      (by rw [hfns]; exact fn_htonu32) (by rw [hprotos]; exact proto_htonu32) rfl rfl rfl rfl
      hvalid (by decide) (fun _ _ => rfl) (fun _ h => by cases h) (fun _ h => by cases h)
      (fun _ h => by cases h) (coerceCallArgs_of_argsOk (by decide) hlen htyped) hprePCM trivial
    refine ⟨s0, hcs, hterm.1, hterm, fun rv m' os' hstar => ?_⟩
    obtain ⟨rfl, ⟨_, hp, _⟩, hfr⟩ := hpost rv m' os' hstar
    let v32 : BitVec 32 := v
    let u0 : UInt8 := UInt8.ofBitVec (BitVec.ofInt 8 (((v32 >>> 24) &&& 255#32).toNat : Int))
    let u1 : UInt8 := UInt8.ofBitVec (BitVec.ofInt 8 (((v32 >>> 16) &&& 255#32).toNat : Int))
    let u2 : UInt8 := UInt8.ofBitVec (BitVec.ofInt 8 (((v32 >>> 8) &&& 255#32).toNat : Int))
    let u3 : UInt8 := UInt8.ofBitVec (BitVec.ofInt 8 ((v32 &&& 255#32).toNat : Int))
    have hrb' : m'.readBytes b off 4 = some ([u0, u1, u2, u3].map .byte) := by
      have hp' : PCMSt m' (BlockInfo b (BlockMeta.ofBlock blk) ∗
          (PointsToRaw b off.toInt.toNat Frac.full [.byte u0] ∗
           PointsToRaw b (off.toInt.toNat + 1) Frac.full [.byte u1] ∗
           PointsToRaw b (off.toInt.toNat + 2) Frac.full [.byte u2] ∗
           PointsToRaw b (off.toInt.toNat + 3) Frac.full [.byte u3]))
          (frameHalfPCM m (writes [.ptr b off])) :=
        hp.conseq (by dsimp only [htonu32Spec]; unfold BytesAt; exact Entails.refl _)
      have ⟨F', h1⟩ := pcmst_right hp'
      have hraw : PCMSt m' (PointsToRaw b off.toInt.toNat Frac.full [MemByte.byte u0, .byte u1, .byte u2, .byte u3]) F' := by
        refine h1.conseq ?_
        have hcons : ∀ o' (x : MemByte) (xs : List MemByte),
            PointsToRaw b o' Frac.full [x] ∗ PointsToRaw b (o' + 1) Frac.full xs ⊢ PointsToRaw b o' Frac.full (x :: xs) :=
          fun o' x xs => (PointsToRaw_cons b o' Frac.full x xs).mpr
        calc _ ⊢ PointsToRaw b off.toInt.toNat Frac.full [.byte u0] ∗
                PointsToRaw b (off.toInt.toNat + 1) Frac.full [.byte u1] ∗
                PointsToRaw b (off.toInt.toNat + 2) Frac.full [.byte u2, .byte u3] := by
                refine psep_mono_right (psep_mono_right ?_)
                rw [show off.toInt.toNat + 3 = (off.toInt.toNat + 2) + 1 by omega]
                exact hcons _ _ _
          _ ⊢ PointsToRaw b off.toInt.toNat Frac.full [.byte u0] ∗
              PointsToRaw b (off.toInt.toNat + 1) Frac.full [.byte u1, .byte u2, .byte u3] := by
              refine psep_mono_right ?_
              rw [show off.toInt.toNat + 2 = (off.toInt.toNat + 1) + 1 by omega]
              exact hcons _ _ _
          _ ⊢ _ := hcons _ _ _
      have hrb0 := PCMSt.readBytes (hs := hraw.conseq (psep_emp_right _).mpr) (by simp)
      rwa [int64_ofInt_toInt_toNat hlo] at hrb0
    refine ⟨rfl, ?_, hfr, globalsKept_of_frame_disjoint kept hdisj hfr⟩
    exact ⟨b, off, [u0, u1, u2, u3], rfl, hrb', rfl, by
      simp only [UInt32.toNat, List.foldl, Nat.zero_mul, Nat.zero_add]; exact htonu32_fold v32⟩
  · -- 4. libssh2_trace
    change args.length = 2 at hlen
    obtain ⟨p, bm, rfl⟩ : ∃ p bm, args = [p, bm] := by
      cases args with | nil => simp at hlen | cons a tl => cases tl with | nil => simp at hlen | cons b tl2 => cases tl2 with | nil => exact ⟨a, b, rfl⟩ | cons _ _ => simp at hlen
    obtain ⟨bv, rfl⟩ := htyped _ _ (List.Mem.tail _ (List.Mem.head _))
    have hprePCM : PCMSt m (traceSpec.pre (p, bv) [p, .int .i32 bv]) (frameHalfPCM m (fun _ => False)) :=
      (of_frameHalf_emp m _).conseq (psep_pure_intro_left rfl (Entails.refl _) |>.trans (psep_emp_right _).mp)
    have hvalid : ∀ n, PCMFnValid prog strict emptyExt n "libssh2_trace" traceSpec :=
      PCMBodyValid.to_fnValid (by rw [hfns]; exact fn_trace) ⟨rfl, rfl, rfl⟩ (fun _ => trace_body)
    obtain ⟨s0, hcs, hterm, hpost⟩ := exec_pcm_nonvoid (ok := fun _ => false)
      (by rw [hfns]; exact fn_trace) (by rw [hprotos]; exact proto_trace) rfl rfl rfl rfl
      hvalid (by decide) (fun _ _ => rfl) (fun _ h => by cases h) (fun _ h => by cases h)
      (fun _ h => by cases h) (coerceCallArgs_of_argsOk (by decide) hlen htyped) hprePCM trivial
      (fun rv _ _ hp _ => by obtain ⟨rfl, _⟩ := (hp.conseq (psep_emp_right _).mpr).elim_pure_left; exact ⟨_, rfl, rfl⟩)
    refine ⟨s0, hcs, hterm.1, hterm, fun rv m' os' hstar => ?_⟩
    obtain ⟨hp, _, hfr⟩ := hpost rv m' os' hstar
    obtain ⟨rfl, _⟩ := (hp.conseq (psep_emp_right _).mpr).elim_pure_left
    exact ⟨⟨0, rfl⟩, rfl, hfr, globalsKept_of_frame_empty kept hfr⟩
  · -- 5. libssh2_trace_sethandler
    change args.length = 3 at hlen
    obtain ⟨p1, p2, p3, rfl⟩ : ∃ p1 p2 p3, args = [p1, p2, p3] := by
      cases args with | nil => simp at hlen | cons a tl => cases tl with | nil => simp at hlen | cons b tl2 => cases tl2 with | nil => simp at hlen | cons c tl3 => cases tl3 with | nil => exact ⟨a, b, c, rfl⟩ | cons _ _ => simp at hlen
    have hprePCM : PCMSt m (traceSetHandlerSpec.pre (p1, p2, p3) [p1, p2, p3]) (frameHalfPCM m (fun _ => False)) :=
      (of_frameHalf_emp m _).conseq (psep_pure_intro_left rfl (Entails.refl _) |>.trans (psep_emp_right _).mp)
    have hvalid : ∀ n, PCMFnValid prog strict emptyExt n "libssh2_trace_sethandler" traceSetHandlerSpec :=
      PCMBodyValid.to_fnValid (by rw [hfns]; exact fn_trace_sethandler) ⟨rfl, rfl, rfl⟩ (fun _ => trace_sethandler_body)
    obtain ⟨s0, hcs, hterm, hpost⟩ := exec_pcm_nonvoid (ok := fun _ => false)
      (by rw [hfns]; exact fn_trace_sethandler) (by rw [hprotos]; exact proto_trace_sethandler) rfl rfl rfl rfl
      hvalid (by decide) (fun _ _ => rfl) (fun _ h => by cases h) (fun _ h => by cases h)
      (fun _ h => by cases h) (coerceCallArgs_of_argsOk (by decide) hlen htyped) hprePCM trivial
      (fun rv _ _ hp _ => by obtain ⟨rfl, _⟩ := (hp.conseq (psep_emp_right _).mpr).elim_pure_left; exact ⟨_, rfl, rfl⟩)
    refine ⟨s0, hcs, hterm.1, hterm, fun rv m' os' hstar => ?_⟩
    obtain ⟨hp, _, hfr⟩ := hpost rv m' os' hstar
    obtain ⟨rfl, _⟩ := (hp.conseq (psep_emp_right _).mpr).elim_pure_left
    exact ⟨⟨0, rfl⟩, rfl, hfr, globalsKept_of_frame_empty kept hfr⟩
  · -- 6. ssh2_list_init
    change args.length = 1 at hlen
    obtain ⟨p, rfl⟩ : ∃ p, args = [p] := by
      cases args with | nil => simp at hlen | cons a tl => cases tl with | nil => exact ⟨a, rfl⟩ | cons _ _ => simp at hlen
    obtain ⟨htc, hdisj⟩ := hpre
    obtain ⟨b, off, blk, rfl, hmb, hrw, hin, hal⟩ := htc
    have hflL : fieldLayout? prog.tags (.structTy "list_head") "last" = some (0, .ptr (.structTy "list_node")) := by
      rw [htags]; exact fl_list_head_last
    have hflF : fieldLayout? prog.tags (.structTy "list_head") "first" = some (8, .ptr (.structTy "list_node")) := by
      rw [htags]; exact fl_list_head_first
    have hszH : sizeofTy prog.tags (.structTy "list_head") = 16 := by rw [htags]; exact sz_list_head
    have halH : alignofTy prog.tags (.structTy "list_head") = 8 := by rw [htags]; exact al_list_head
    have hszP : sizeofTy prog.tags (.ptr (.structTy "list_node")) = 8 := by unfold sizeofTy sizeofAux; rfl
    have halP : alignofTy prog.tags (.ptr (.structTy "list_node")) = 8 := by unfold alignofTy alignofAux; rfl
    obtain ⟨blk', hmb', hlo, _, hlim8, hsTwo⟩ := of_frameHalf_twoFieldsAny
      (allowed := writes [.ptr b off]) (b := b) (off := off) (st := "list_head")
      (foff1 := 0) (foff2 := 8) (fty1 := .ptr (.structTy "list_node")) (fty2 := .ptr (.structTy "list_node"))
      ⟨.ptr b off, List.Mem.head _, rfl⟩ ⟨b, off, blk, rfl, hmb, hrw, hin, hal⟩
      (by rw [hszH, hszP]; decide) (by rw [hszH, hszP]; decide) (Or.inl (by rw [hszP]; decide))
      (by rw [halH, halP]; exact Nat.dvd_refl 8) (by rw [halP]; exact Nat.dvd_zero 8)
      (by rw [halH, halP]; exact Nat.dvd_refl 8) (by rw [halP]; exact Nat.dvd_refl 8)
    have hprePCM : PCMSt m ((listInitSpec prog.tags).pre (b, off.toInt.toNat) [.ptr b off])
        (frameHalfPCM m (writes [.ptr b off])) := by
      have hsTwo' : PCMSt m (PointsToAny prog.tags b off.toInt.toNat (.ptr (.structTy "list_node")) ∗
          PointsToAny prog.tags b (off.toInt.toNat + 8) (.ptr (.structTy "list_node")))
          (frameHalfPCM m (writes [.ptr b off])) := by simpa only [Nat.add_zero] using hsTwo
      refine hsTwo'.conseq (psep_pure_intro_left ⟨?_, hlim8⟩ (Entails.refl _))
      rw [int64_ofInt_toInt_toNat hlo]
    have hvalid : ∀ n, PCMFnValid prog strict emptyExt n "ssh2_list_init" (listInitSpec prog.tags) :=
      PCMBodyValid.to_fnValid (by rw [hfns]; exact fn_list_init) ⟨rfl, rfl, rfl⟩ (fun _ => list_init_body hflL hflF)
    obtain ⟨s0, hcs, hterm, hpost⟩ := exec_pcm_void (ok := fun _ => false)
      (by rw [hfns]; exact fn_list_init) (by rw [hprotos]; exact proto_list_init) rfl rfl rfl rfl
      hvalid (by decide) (fun _ _ => rfl) (fun _ h => by cases h) (fun _ h => by cases h)
      (fun _ h => by cases h) (coerceCallArgs_of_argsOk (by decide) hlen htyped) hprePCM trivial
    refine ⟨s0, hcs, hterm.1, hterm, fun rv m' os' hstar => ?_⟩
    obtain ⟨rfl, ⟨_, hp, _⟩, hfr⟩ := hpost rv m' os' hstar
    have hmpF : memberPath? prog.tags (.structTy "list_head") ["first"] = some (8, .ptr (.structTy "list_node")) := by
      simp [memberPath?, hflF]
    have hmpL : memberPath? prog.tags (.structTy "list_head") ["last"] = some (0, .ptr (.structTy "list_node")) := by
      simp [memberPath?, hflL]
    refine ⟨rfl, ⟨?_, ?_⟩, hfr, globalsKept_of_frame_disjoint kept hdisj hfr⟩
    · exact readPath_of_pointsToRW hmpF hlo rfl (hp.conseq (by dsimp only [listInitSpec]; exact (psep_comm _ _).mp))
    · have hp0 : PCMSt m' (PointsToRW prog.tags b (off.toInt.toNat + 0) (.ptr (.structTy "list_node")) .null ∗
          PointsToRW prog.tags b (off.toInt.toNat + 8) (.ptr (.structTy "list_node")) .null)
          (frameHalfPCM m (writes [.ptr b off])) := by
        dsimp only [listInitSpec] at hp; rw [Nat.add_zero]; exact hp
      exact readPath_of_pointsToRW hmpL hlo rfl hp0
  · -- 7. ssh2_list_first
    change args.length = 1 at hlen
    obtain ⟨p, rfl⟩ : ∃ p, args = [p] := by
      cases args with | nil => simp at hlen | cons a tl => cases tl with | nil => exact ⟨a, rfl⟩ | cons _ _ => simp at hlen
    obtain ⟨b, off, blk, rfl, hmb, hin, hal, hall⟩ := hpre
    have hflF : fieldLayout? prog.tags (.structTy "list_head") "first" = some (8, .ptr (.structTy "list_node")) := by
      rw [htags]; exact fl_list_head_first
    have hmpF : memberPath? prog.tags (.structTy "list_head") ["first"] = some (8, .ptr (.structTy "list_node")) := by
      simp [memberPath?, hflF]
    obtain ⟨v, _, _, hlo, hlim, hrp, _, hsF⟩ := of_structObj_field (allowed := fun _ => False)
      ⟨b, off, blk, rfl, hmb, hin, hal, hall⟩ hmpF rfl (by rw [htags, sz_list_head]; decide)
    have hprePCM : PCMSt m ((listFirstSpec prog.tags).pre (b, off.toInt.toNat, v) [.ptr b off])
        (frameHalfPCM m (fun _ => False)) := by
      refine hsF.conseq (psep_pure_intro_left ⟨?_, hlim⟩ (Entails.refl _))
      rw [int64_ofInt_toInt_toNat hlo]
    have hvalid : ∀ n, PCMFnValid prog strict emptyExt n "ssh2_list_first" (listFirstSpec prog.tags) :=
      PCMBodyValid.to_fnValid (by rw [hfns]; exact fn_list_first) ⟨rfl, rfl, rfl⟩ (fun _ => list_first_body hflF)
    have hvPtr := val_ptr_of_canon (PointsTo_canon (sk := .ptr) rfl (hsF.conseq (psep_emp_right _).mpr))
    obtain ⟨s0, hcs, hterm, hpost⟩ := exec_pcm_nonvoid (ok := fun _ => false)
      (by rw [hfns]; exact fn_list_first) (by rw [hprotos]; exact proto_list_first) rfl rfl rfl rfl
      hvalid (by decide) (fun _ _ => rfl) (fun _ h => by cases h) (fun _ h => by cases h)
      (fun _ h => by cases h) (coerceCallArgs_of_argsOk (by decide) hlen htyped) hprePCM trivial
      (fun rv m' _ hp _ => by
        obtain ⟨rfl, _⟩ := hp.elim_pure_left
        rcases hvPtr with rfl | ⟨pb, po, rfl⟩ <;> exact ⟨_, rfl, rfl⟩)
    refine ⟨s0, hcs, hterm.1, hterm, fun rv m' os' hstar => ?_⟩
    obtain ⟨hp, _, hfr⟩ := hpost rv m' os' hstar
    obtain ⟨rfl, _⟩ := hp.elim_pure_left
    exact ⟨hvPtr, readPath_of_frame_empty hrp hfr, hfr, globalsKept_of_frame_empty kept hfr⟩
  · -- 8. ssh2_list_next
    change args.length = 1 at hlen
    obtain ⟨p, rfl⟩ : ∃ p, args = [p] := by
      cases args with | nil => simp at hlen | cons a tl => cases tl with | nil => exact ⟨a, rfl⟩ | cons _ _ => simp at hlen
    obtain ⟨b, off, blk, rfl, hmb, hin, hal, hall⟩ := hpre
    have hflN : fieldLayout? prog.tags (.structTy "list_node") "next" = some (0, .ptr (.structTy "list_node")) := by
      rw [htags]; exact fl_list_node_next
    have hmpN : memberPath? prog.tags (.structTy "list_node") ["next"] = some (0, .ptr (.structTy "list_node")) := by
      simp [memberPath?, hflN]
    obtain ⟨v, _, _, hlo, hlim, hrp, _, hsN⟩ := of_structObj_field (allowed := fun _ => False)
      ⟨b, off, blk, rfl, hmb, hin, hal, hall⟩ hmpN rfl (by rw [htags, sz_list_node]; decide)
    have hprePCM : PCMSt m ((listNextSpec prog.tags).pre (b, off.toInt.toNat, v) [.ptr b off])
        (frameHalfPCM m (fun _ => False)) := by
      have hsN' : PCMSt m (PointsTo prog.tags b off.toInt.toNat Frac.half (.ptr (.structTy "list_node")) v)
          (frameHalfPCM m (fun _ => False)) := by
        simpa only [Nat.add_zero, CTy.stripConst] using hsN
      refine hsN'.conseq (psep_pure_intro_left ⟨?_, by omega⟩ (Entails.refl _))
      rw [int64_ofInt_toInt_toNat hlo]
    have hvalid : ∀ n, PCMFnValid prog strict emptyExt n "ssh2_list_next" (listNextSpec prog.tags) :=
      PCMBodyValid.to_fnValid (by rw [hfns]; exact fn_list_next) ⟨rfl, rfl, rfl⟩ (fun _ => list_next_body hflN)
    have hvPtr := val_ptr_of_canon (PointsTo_canon (sk := .ptr) rfl (hsN.conseq (psep_emp_right _).mpr))
    obtain ⟨s0, hcs, hterm, hpost⟩ := exec_pcm_nonvoid (ok := fun _ => false)
      (by rw [hfns]; exact fn_list_next) (by rw [hprotos]; exact proto_list_next) rfl rfl rfl rfl
      hvalid (by decide) (fun _ _ => rfl) (fun _ h => by cases h) (fun _ h => by cases h)
      (fun _ h => by cases h) (coerceCallArgs_of_argsOk (by decide) hlen htyped) hprePCM trivial
      (fun rv m' _ hp _ => by
        obtain ⟨rfl, _⟩ := hp.elim_pure_left
        rcases hvPtr with rfl | ⟨pb, po, rfl⟩ <;> exact ⟨_, rfl, rfl⟩)
    refine ⟨s0, hcs, hterm.1, hterm, fun rv m' os' hstar => ?_⟩
    obtain ⟨hp, _, hfr⟩ := hpost rv m' os' hstar
    obtain ⟨rfl, _⟩ := hp.elim_pure_left
    exact ⟨hvPtr, readPath_of_frame_empty hrp hfr, hfr, globalsKept_of_frame_empty kept hfr⟩
  · -- 9. ssh2_list_prev
    change args.length = 1 at hlen
    obtain ⟨p, rfl⟩ : ∃ p, args = [p] := by
      cases args with | nil => simp at hlen | cons a tl => cases tl with | nil => exact ⟨a, rfl⟩ | cons _ _ => simp at hlen
    obtain ⟨b, off, blk, rfl, hmb, hin, hal, hall⟩ := hpre
    have hflP : fieldLayout? prog.tags (.structTy "list_node") "prev" = some (8, .ptr (.structTy "list_node")) := by
      rw [htags]; exact fl_list_node_prev
    have hmpP : memberPath? prog.tags (.structTy "list_node") ["prev"] = some (8, .ptr (.structTy "list_node")) := by
      simp [memberPath?, hflP]
    obtain ⟨v, _, _, hlo, hlim, hrp, _, hsP⟩ := of_structObj_field (allowed := fun _ => False)
      ⟨b, off, blk, rfl, hmb, hin, hal, hall⟩ hmpP rfl (by rw [htags, sz_list_node]; decide)
    have hprePCM : PCMSt m ((listPrevSpec prog.tags).pre (b, off.toInt.toNat, v) [.ptr b off])
        (frameHalfPCM m (fun _ => False)) := by
      refine hsP.conseq (psep_pure_intro_left ⟨?_, hlim⟩ (Entails.refl _))
      rw [int64_ofInt_toInt_toNat hlo]
    have hvalid : ∀ n, PCMFnValid prog strict emptyExt n "ssh2_list_prev" (listPrevSpec prog.tags) :=
      PCMBodyValid.to_fnValid (by rw [hfns]; exact fn_list_prev) ⟨rfl, rfl, rfl⟩ (fun _ => list_prev_body hflP)
    have hvPtr := val_ptr_of_canon (PointsTo_canon (sk := .ptr) rfl (hsP.conseq (psep_emp_right _).mpr))
    obtain ⟨s0, hcs, hterm, hpost⟩ := exec_pcm_nonvoid (ok := fun _ => false)
      (by rw [hfns]; exact fn_list_prev) (by rw [hprotos]; exact proto_list_prev) rfl rfl rfl rfl
      hvalid (by decide) (fun _ _ => rfl) (fun _ h => by cases h) (fun _ h => by cases h)
      (fun _ h => by cases h) (coerceCallArgs_of_argsOk (by decide) hlen htyped) hprePCM trivial
      (fun rv m' _ hp _ => by
        obtain ⟨rfl, _⟩ := hp.elim_pure_left
        rcases hvPtr with rfl | ⟨pb, po, rfl⟩ <;> exact ⟨_, rfl, rfl⟩)
    refine ⟨s0, hcs, hterm.1, hterm, fun rv m' os' hstar => ?_⟩
    obtain ⟨hp, _, hfr⟩ := hpost rv m' os' hstar
    obtain ⟨rfl, _⟩ := hp.elim_pure_left
    exact ⟨hvPtr, readPath_of_frame_empty hrp hfr, hfr, globalsKept_of_frame_empty kept hfr⟩

end Libssh2.Proof.Misc
