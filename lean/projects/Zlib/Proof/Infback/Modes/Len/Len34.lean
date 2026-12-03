import Zlib.Proof.Infback.Modes.Len.Len33

/-!
# `Zlib.Proof.InfbackModesLen34` — extracting `InfbackFastPost` for `inflateBack`'s call
-/

namespace Zlib.Proof.Infback

open C99 Machine C99.Sem C99.Proof VCGen Zlib.Spec Zlib.Infback Zlib.Proof Zlib.Proof.InfbackInit

set_option maxRecDepth 200000

/-- The facts of `InfbackFastPost` in `inflateBack`'s block names. -/
def FastOut (ctx : IbCtx) (rv : IbRegs) (sv : IbStkVals) (m m' : Mem) (os : OSState) : Prop :=
  ∃ (nIn' nOut' : Val) (aIn' aOut' bts' hold' mode' : Nat) (ib : BlockId) (inOff : Int64),
    LibGlobalsOk ctx.prog ctx.gEnv ctx.m0 ctx.os0 m' os ∧
    LocalEffect m m' os os
      [(ctx.sb, ctx.soff.toInt.toNat, ctx.soff.toInt.toNat + 12),
       (ctx.sb, ctx.soff.toInt.toNat + 24, ctx.soff.toInt.toNat + 36),
       (ctx.sb, ctx.soff.toInt.toNat + 48, ctx.soff.toInt.toNat + 56),
       (ctx.ibw.winBid, (Int64.ofInt (ctx.ibw.winOff.toInt + (2 ^ ctx.ibw.wbits - rv.left : Nat))).toInt.toNat,
         (Int64.ofInt (ctx.ibw.winOff.toInt + (2 ^ ctx.ibw.wbits - rv.left : Nat))).toInt.toNat + rv.left),
       (ctx.ibw.stBid, 8, 12), (ctx.ibw.stBid, 96, 108)]
      (fun _ => False) (fun _ => False) (fun _ => False) ∧
    sv.next = .ptr ib inOff ∧
    nIn' = .ptr ib (Int64.ofInt (inOff.toInt + (rv.have_ - aIn' : Int))) ∧
    aIn' ≤ rv.have_ ∧ (aIn' = 0 ∨ Readable m' nIn' aIn') ∧
    nOut' = .ptr ctx.ibw.winBid
      (Int64.ofInt ((Int64.ofInt (ctx.ibw.winOff.toInt + (2 ^ ctx.ibw.wbits - rv.left : Nat))).toInt +
        (rv.left - aOut' : Int))) ∧
    aOut' ≤ rv.left ∧
    Readable m' (.ptr ctx.ibw.winBid
      (Int64.ofInt ((Int64.ofInt (ctx.ibw.winOff.toInt + (2 ^ ctx.ibw.wbits - rv.left : Nat))).toInt -
        ((2 ^ ctx.ibw.wbits : Nat) - rv.left : Int)))) (2 ^ ctx.ibw.wbits - aOut') ∧
    bts' < 8 ∧ hold' < 2 ^ bts' ∧
    (mode' = 16200 ∨ mode' = 16191 ∨ mode' = 16209) ∧
    (mode' = 16200 ∨ mode' = 16191 → 8 * aIn' + bts' < 8 * rv.have_ + rv.bits) ∧
    Sem.readVal ctx.prog.tags m' ctx.sb (ctx.sOff 24) (.ptr (.typedef "Bytef" (.typedef "Byte" (.int .u8)))) = some nOut' ∧
    Sem.readVal ctx.prog.tags m' ctx.sb (ctx.sOff 32) (.typedef "uInt" (.int .u32)) = some (.int .u32 (BitVec.ofNat 32 aOut')) ∧
    Sem.readVal ctx.prog.tags m' ctx.sb (ctx.sOff 0) (.ptr (.const_ (.typedef "Bytef" (.typedef "Byte" (.int .u8))))) =
      some nIn' ∧
    Sem.readVal ctx.prog.tags m' ctx.sb (ctx.sOff 8) (.typedef "uInt" (.int .u32)) = some (.int .u32 (BitVec.ofNat 32 aIn')) ∧
    Sem.readVal ctx.prog.tags m' ctx.ibw.stBid 96 (.int .u64) = some (.int .u64 (BitVec.ofNat 64 hold')) ∧
    Sem.readVal ctx.prog.tags m' ctx.ibw.stBid 104 (.int .u32) = some (.int .u32 (BitVec.ofNat 32 bts')) ∧
    Sem.readVal ctx.prog.tags m' ctx.ibw.stBid 8 (.int .u32) = some (.int .u32 (BitVec.ofNat 32 mode')) ∧
    InflateBackInv ctx.prog.tags m' (.ptr ctx.sb ctx.soff) ctx.ibw ∧
    (readNatField? ctx.prog.tags m (.ptr ctx.ibw.stBid 0) "inflate_state" "whave" = some (2 ^ ctx.ibw.wbits) →
      Readable m (.ptr ctx.ibw.winBid ctx.ibw.winOff) (2 ^ ctx.ibw.wbits) →
      Readable m' (.ptr ctx.ibw.winBid ctx.ibw.winOff) (2 ^ ctx.ibw.wbits)) ∧
    (∀ j < 1732,
      Sem.readVal ctx.prog.tags m' ctx.ibw.stBid (Int64.ofNat (1384 + 4 * j)) (.int .u8) =
        Sem.readVal ctx.prog.tags m ctx.ibw.stBid (Int64.ofNat (1384 + 4 * j)) (.int .u8) ∧
      Sem.readVal ctx.prog.tags m' ctx.ibw.stBid (Int64.ofNat (1384 + 4 * j + 1)) (.int .u8) =
        Sem.readVal ctx.prog.tags m ctx.ibw.stBid (Int64.ofNat (1384 + 4 * j + 1)) (.int .u8) ∧
      Sem.readVal ctx.prog.tags m' ctx.ibw.stBid (Int64.ofNat (1384 + 4 * j + 2)) (.int .u16) =
        Sem.readVal ctx.prog.tags m ctx.ibw.stBid (Int64.ofNat (1384 + 4 * j + 2)) (.int .u16))

theorem ib_fast_out {ctx : IbCtx} {strict : Bool}
    {rv : IbRegs} {sf : IbFields} {sv : IbStkVals} {m : Mem} {os : OSState}
    (hc : IbCore ctx strict rv sf sv { regs := mkIbRegs ctx rv, stack := ctx.stkEnv, mem := m, os := os })
    (hrf : RestoreFacts ctx rv sv m) {rv' : Val} {m' : Mem} {os' : OSState}
    (hpo : InfbackFastPost ctx.prog ctx.gEnv ctx.m0 ctx.os0 m os (ibFastArgs ctx) rv' m' os') :
    os' = os ∧ FastOut ctx rv sv m m' os := by
  obtain ⟨r_no, r_ao, r_ni, r_ai, r_h, r_b⟩ := hrf
  obtain ⟨⟨⟨_, hos, hlib', strmPtr, start, nIn, nIn', nOut, nOut', stPtr, aIn, aIn', aOut, aOut', bts, bts',
    mode', stB, sbB, obB, inOff, outOff, soff, hargs, hsp, hst_m, hstp, hni_m, hai_m, hno_m, hao_m, hbits_m,
    _, ⟨ib, hnIn, hnIn'⟩, hni', hai', hai_le, hrd_in', hnOut, hnOut', hno', hao', hao_le, _, _, hrd_base',
    hbits', hbits8, hmode', hmode3, hprog, _, _, _, _, _, _, _, _, _, _, ⟨hold'', hhold''⟩, hcodes, _, _, _, _,
    _, hibw', hwfull⟩, sbB2, obB2, stB2, soff2, ooff2, aOut2, hhead, hst2, hno2, hao2, heff, _⟩, hhb⟩ := hpo
  subst os'
  have hstate := hc.ibw_inv.2.2.2.2.2.2.1
  obtain ⟨_, _, hput, _⟩ := hc.win_ok
  simp only [ibFastArgs, Sem.ofIntCast, List.cons.injEq, and_true] at hargs
  obtain ⟨hsm, hstart⟩ := hargs
  subst hsm
  injection hsp with e1 e2
  subst e1 e2
  rw [hstate] at hst_m
  injection hst_m with e3
  subst e3
  injection hstp with e4
  subst e4
  have hrno : Sem.readVal ctx.prog.tags m ctx.sb (ctx.sOff 24)
      (.ptr (.typedef "Bytef" (.typedef "Byte" (.int .u8)))) = some nOut := by
    rw [← hno_m, readField?_z_stream_eq (fld := "next_out") (by zlib_schema_field_tac)]
  rw [r_no] at hrno
  injection hrno with e5
  rw [hput] at e5
  rw [← e5] at hnOut
  injection hnOut with e6 e7
  subst e6 e7
  have hl32 : rv.left < 2 ^ 32 := by
    have := hc.win_ok.2.1; have := hc.ibw_inv.2.2.2.2.1
    have : 2 ^ ctx.ibw.wbits ≤ 2 ^ 15 := Nat.pow_le_pow_right (by omega) (by omega)
    omega
  have hai0 := ib_readNat_of_readVal (k := .u32)
    (readField?_z_stream_eq (ctx := ctx) (m := m) (fld := "avail_in") (by zlib_schema_field_tac)) rfl hc.have_lt r_ai
  rw [hai0] at hai_m; injection hai_m with e8; subst e8
  have hao0 := ib_readNat_of_readVal (k := .u32)
    (readField?_z_stream_eq (ctx := ctx) (m := m) (fld := "avail_out") (by zlib_schema_field_tac)) rfl hl32 r_ao
  rw [hao0] at hao_m; injection hao_m with e9; subst e9
  have hbt0 := ib_readNat_of_readVal (k := .u32)
    (readField?_inflate_state_eq (ctx := ctx) (m := m) (fld := "bits") (by zlib_schema_field_tac)) rfl
    (by show rv.bits < 2 ^ 32; have := hc.bits_le; omega) r_b
  rw [hbt0] at hbits_m; injection hbits_m with e10; subst e10
  have hni0 : readField? ctx.prog.tags m (.ptr ctx.sb ctx.soff) "z_stream_s" "next_in" = some sv.next := by
    rw [readField?_z_stream_eq (fld := "next_in") (by zlib_schema_field_tac)]; exact r_ni
  rw [hni0] at hni_m; injection hni_m with e11; subst e11
  simp only [ibFastArgs, Sem.ofIntCast, List.head?_cons, Option.some.injEq, Val.ptr.injEq] at hhead
  obtain ⟨e12, e13⟩ := hhead
  subst e12 e13
  rw [hao0] at hao2; injection hao2 with e9'; subst e9'
  rw [hstate] at hst2; injection hst2 with e14; injection e14 with e15; subst e15
  have hno2' : Sem.readVal ctx.prog.tags m ctx.sb (ctx.sOff 24)
      (.ptr (.typedef "Bytef" (.typedef "Byte" (.int .u8)))) = some (.ptr obB2 ooff2) := by
    rw [← hno2, readField?_z_stream_eq (fld := "next_out") (by zlib_schema_field_tac)]
  rw [r_no, hput] at hno2'
  injection hno2' with e16; injection e16 with e17 e18; subst e17 e18
  obtain ⟨b3, h3, hb3, hh3, hlt3⟩ := hhb _ _ _ rfl hstate
  rw [hbits'] at hb3; injection hb3 with e19; subst e19
  rw [hhold''] at hh3; injection hh3 with e20; subst e20
  have hstart' : start.toNat = 2 ^ ctx.ibw.wbits := by
    have h := ib_fast_start ctx
    injection hstart with _ hs
    rw [← hs]; exact h
  rw [hstart'] at hrd_base'
  refine ⟨rfl, nIn', nOut', aIn', aOut', bts', hold'', mode', ib, inOff, hlib', heff, hnIn, hnIn', hai_le,
    hrd_in', hnOut', hao_le, hrd_base', hbits8, hlt3, hmode3, hprog, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    hibw' ctx.ibw hc.ibw_inv, hwfull ctx.ibw hc.ibw_inv, hcodes⟩
  · rw [← hno', readField?_z_stream_eq (fld := "next_out") (by zlib_schema_field_tac)]
  · exact ib_readVal_of_readNat (k := .u32)
      (readField?_z_stream_eq (ctx := ctx) (m := m') (fld := "avail_out") (by zlib_schema_field_tac)) rfl rfl hao'
  · rw [← hni', readField?_z_stream_eq (fld := "next_in") (by zlib_schema_field_tac)]
  · exact ib_readVal_of_readNat (k := .u32)
      (readField?_z_stream_eq (ctx := ctx) (m := m') (fld := "avail_in") (by zlib_schema_field_tac)) rfl rfl hai'
  · exact ib_readVal_of_readNat (k := .u64)
      (readField?_inflate_state_eq (ctx := ctx) (m := m') (fld := "hold") (by zlib_schema_field_tac)) rfl rfl hhold''
  · exact ib_readVal_of_readNat (k := .u32)
      (readField?_inflate_state_eq (ctx := ctx) (m := m') (fld := "bits") (by zlib_schema_field_tac)) rfl rfl hbits'
  · exact ib_readVal_of_readNat (k := .u32)
      (readField?_inflate_state_eq (ctx := ctx) (m := m') (fld := "mode") (by zlib_schema_field_tac)) rfl rfl hmode'

end Zlib.Proof.Infback
