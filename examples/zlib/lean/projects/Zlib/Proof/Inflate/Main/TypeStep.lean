import Zlib.Proof.Inflate.Main.Type
import Zlib.Proof.Inflate.Main.Shared
import Zlib.Proof.Inflate.Main.Inv
import Zlib.Proof.Inflate.Main.Leave1

/-!
# `Zlib.Proof.InflateMainTypeStep` — TYPE / TYPEDO as Loop Steps

* `IfStepK`: what a case body must establish for the loop rule: `break` with the shared
  invariant (`IfHead`) at a strictly smaller `ifMeas` (strict mode), `goto inf_leave` with
  `IfLeavePost`.
* `if_step_typedo` / `if_step_type`: the TYPEDO / TYPE target lists as loop steps; open:
  `IfTypeFixedArm`.
-/

namespace Zlib.Proof.InflateMain

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Inflate Zlib.Proof Zlib.Proof.InfbackInit

set_option maxRecDepth 200000

/-- Obligations of the loop rule on a case body's continuation (`n` = measure at the head). -/
def IfStepK (ctx : IfCtx) (strict : Bool) (n : Nat) (kp : ContPost) : Prop :=
  (∀ s rv sf sv, IfHead ctx rv sf sv s → (strict = true → ifMeas ctx s < n) → kp.onBreak s) ∧
  (∀ s, IfLeavePostG ctx s → kp.onGoto "inf_leave" s)

theorem InflateStateInv.wbits8 {ctx : IfCtx} {m : Mem} {md w : Nat}
    (h : InflateStateInv ctx.prog.tags ctx.gEnv m (.ptr ctx.sb ctx.soff) ctx.iw)
    (hmd : readNatField? ctx.prog.tags m (.ptr ctx.iw.stBid 0) "inflate_state" "mode" = some md)
    (hr : 16181 ≤ md ∧ md ≤ 16208)
    (hw : readNatField? ctx.prog.tags m (.ptr ctx.iw.stBid 0) "inflate_state" "wbits" = some w) :
    8 ≤ w := by
  rcases h with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hwin, _⟩
  rcases hwin with ⟨rb, wb, ws, wh, wn, wr, rwr, md', _, hwb, _, _, _, _, _, hmd', _, _, _, _, hm_b, _⟩
  rw [hmd] at hmd'; cases hmd'
  rw [hw] at hwb; cases hwb
  exact hm_b hr

theorem IfMsgOk.of_pres {ctx : IfCtx} {m m' : Mem} (hmsg : IfMsgOk ctx m)
    (hsb : m'.blocks ctx.sb = m.blocks ctx.sb)
    (hglob : ∀ b blk, m.blocks b = some blk → blk.kind = .global → m'.blocks b = m.blocks b) :
    IfMsgOk ctx m' := by
  intro msg0 h0
  obtain ⟨msg', hrd, hor⟩ := hmsg msg0 h0
  refine ⟨msg', by rw [show ctx.strm = .ptr ctx.sb ctx.soff from rfl, readField?_congr_block _ hsb]; exact hrd, ?_⟩
  rcases hor with h | ⟨b, blk, hb, hin, hbb, hk, hp⟩
  · exact Or.inl h
  · exact Or.inr ⟨b, blk, hb, hin, (hglob b blk hbb hk).trans hbb, hk, hp⟩

theorem IfHead.headBlk_ok {ctx : IfCtx} {rv : IfRegs} {sf : IfFields} {sv : IfStkVals}
    {s : SymState} (hh : IfHead ctx rv sf sv s) {b : BlockId}
    (hb : IfHeadBlk ctx.prog.tags s.mem ctx.head0 b) :
    b ≠ ctx.sb ∧ b ≠ ctx.iw.stBid ∧ (ctx.mIn.blocks b).isSome = true := by
  have hb' : IfHeadBlk ctx.prog.tags ctx.mIn ctx.head0 b := by
    rcases hb with h | ⟨f, hf, p, hrd, hp⟩
    · exact Or.inl h
    · rcases hh.headFix f (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hf ⊢; rcases hf with rfl | rfl | rfl <;> simp) with h | ⟨_, hn⟩
      · exact Or.inr ⟨f, hf, p, by rw [← h]; exact hrd, hp⟩
      · rw [hn] at hrd; cases hrd; simp [PtrBlock] at hp
  obtain ⟨⟨blk, hblk, _⟩, hsb, hown, _⟩ := ctx.hheadBlks b hb'
  exact ⟨hsb, fun he => hown (he ▸ ctx.st_mem_owned), by rw [hblk]; rfl⟩


/-- Header blocks exist at the current memory (from `IfHeadContract`). -/
theorem IfHead.headBlk_some {ctx : IfCtx} {rv : IfRegs} {sf : IfFields} {sv : IfStkVals}
    {s : SymState} (hh : IfHead ctx rv sf sv s) {b : BlockId}
    (hb : IfHeadBlk ctx.prog.tags s.mem ctx.head0 b) : (s.mem.blocks b).isSome = true := by
  rcases hh.headC with h0 | ⟨⟨⟨hb', ho, blk, hp, hblk, _⟩, _, _, ep, emax, np, nmax, cp, cmax, hep, _, hnp, _,
      hcp, _, hwe, hwn, hwc, _⟩, _⟩
  · rcases hb with h | ⟨f, _, p, hrd, _⟩
    · rw [h0] at h; cases h
    · rw [h0] at hrd; unfold readField? at hrd; cases hrd
  · rcases hb with h | ⟨f, hf, p, hrd, hpb⟩
    · rw [hp] at h; simp only [PtrBlock, Option.some.injEq] at h; subst h; rw [hblk]; rfl
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      have hw : p = .null ∨ (Writable s.mem p emax ∧ True) ∨ (Writable s.mem p nmax ∧ True) ∨
          (Writable s.mem p cmax ∧ True) := by
        rcases hf with rfl | rfl | rfl
        · rw [hep] at hrd; cases hrd
          rcases hwe with h | ⟨h, _⟩
          · exact Or.inl h
          · exact Or.inr (Or.inl ⟨h, trivial⟩)
        · rw [hnp] at hrd; cases hrd
          rcases hwn with h | ⟨h, _⟩
          · exact Or.inl h
          · exact Or.inr (Or.inr (Or.inl ⟨h, trivial⟩))
        · rw [hcp] at hrd; cases hrd
          rcases hwc with h | ⟨h, _⟩
          · exact Or.inl h
          · exact Or.inr (Or.inr (Or.inr ⟨h, trivial⟩))
      rcases hw with h | ⟨⟨_, _, wblk, hp, hwb, _⟩, _⟩ | ⟨⟨_, _, wblk, hp, hwb, _⟩, _⟩ |
          ⟨⟨_, _, wblk, hp, hwb, _⟩, _⟩
      · subst h; cases hpb
      all_goals (subst hp; cases hpb; rw [hwb]; rfl)

theorem IfCore.st_blk8328 {ctx : IfCtx} {rv : IfRegs} {sf : IfFields} {sv : IfStkVals}
    {s : SymState} (hc : IfCore ctx rv sf sv s) :
    ∃ blk, s.mem.blocks ctx.iw.stBid = some blk ∧ 8328 ≤ blk.size := by
  obtain ⟨stblk, hstb, _, _, hsz, _⟩ := hc.base.st_meta
  exact ⟨stblk, hstb, hsz⟩

theorem IfCore.glob_ne_st {ctx : IfCtx} {rv : IfRegs} {sf : IfFields} {sv : IfStkVals}
    {s : SymState} (hc : IfCore ctx rv sf sv s) {b : BlockId} {blk : Block}
    (hb : s.mem.blocks b = some blk) (hk : blk.kind = .global) : b ≠ ctx.iw.stBid := by
  obtain ⟨stblk, hstb, hstk, _⟩ := hc.base.st_meta
  intro he; subst he; rw [hstb] at hb; cases hb; rw [hstk] at hk; cases hk

/-- TYPEDO (and TYPE after its flush test) as a loop step. -/
theorem if_step_typedo {ctx : IfCtx} {strict : Bool} {contracts : ContractEnv} {n : Nat}
    {kp : ContPost} {rv : IfRegs} {sf : IfFields} {sv : IfStkVals} {s : SymState}
    (hK : IfStepK ctx strict n kp) (hh : IfHead ctx rv sf sv s)
    (hn : strict = true → n = ifMeas ctx s)
    (hmode : sf.mode.toNat = 16191 ∨ sf.mode.toNat = 16192)
    (hfix : IfTypeFixedArm ctx strict contracts) :
    vcStmtListGen strict ctx.prog zlibPointerConfig contracts ctx.baseEnv (.int .i32) kp s
      (ifTypedoAnn ctx strict) := by
  have hc := hh.core
  have hnt : ifTerminal sf.mode.toNat = false := by rcases hmode with h | h <;> rw [h] <;> decide
  have hnb : sf.mode.toNat ≠ M_BAD := by rcases hmode with h | h <;> rw [h] <;> decide
  have hret : rv.ret = .int .i32 0 := hh.ret0 hnb
  have hm0 : ifMeas ctx s = ifMeasOf sf.mode.toNat rv.left rv.have_ rv.bits := hc.ifMeas_eq'
  have hout_eq : rv.out = ctx.availOut0 := by
    rcases Nat.lt_or_ge rv.out ctx.availOut0 with hlt | hge
    · rcases hh.ghost.outReset hlt with h | h | h | h <;>
        (rcases hmode with h' | h' <;> (rw [h'] at h; cases h))
    · exact Nat.le_antisymm hc.out_le hge
  have hstb' := hc.st_blk8328
  have hrange : 16181 ≤ sf.mode.toNat ∧ sf.mode.toNat ≤ 16208 := by
    rcases hmode with h | h <;> rw [h] <;> decide
  refine vc_typedo hc hmode hfix ?_ ?_ ?_ ?_
  · -- `last != 0`: BYTEBITS; mode = CHECK; break
    intro hl s' hc' _ hmut
    have hinv' : InflateStateInv ctx.prog.tags ctx.gEnv s'.mem ctx.strm ctx.iw :=
      InflateStateInv.of_mode (ctx := ctx) hh.inv hmut 16206 (by rw [hc'.readNat_mode]; rfl)
        ⟨by decide, by decide⟩ (by decide)
        (fun w hw _ => InflateStateInv.wbits8 hh.inv hc.readNat_mode hrange hw)
    refine hK.1 s' _ _ _ (IfHead.step_nonExtra
      (hlf := hh.lf.step_oth hh.core (Or.inl (by dsimp only; decide)) rfl
        (hh.lf.2.2.of_sb_eq (hmut.2.1 _ ctx.sb_ne_st)) (fun h => h) (fun b _ _ h2 => hmut.2.1 b h2)
        (readField?_congr_block _ (hmut.2.1 _ ctx.sb_ne_st)))
      hh hc' hinv'
      ⟨fun hm0' hb0' hhv => absurd (hh.ghost.noInput hm0' hb0' hhv).2.1 hl, fun _ => Or.inl rfl⟩
      (IfMsgOk.of_pres hh.msg (hmut.2.1 _ ctx.sb_ne_st)
        (fun b blk hb hk => hmut.2.1 b (hc.glob_ne_st hb hk)))
      (fun _ => hret) rfl ⟨by dsimp only; decide, by dsimp only; decide⟩
      (fun b hb => hmut.2.1 b (hh.headBlk_ok hb).2.1)) (fun hs => ?_)
    rw [hc'.ifMeas_eq', hn hs, hm0]
    refine ifMeasOf_lt_of_rank hnt (by unfold ifProg; dsimp only; omega) ?_
    dsimp only
    rcases hmode with h | h <;> rw [h] <;> decide
  · -- NEEDBITS(3) out of input
    intro rv' s' hc' h0 _ hag hm _
    obtain ⟨a1, _, _, _, a5, _, a7, _, a9⟩ := hag
    refine hK.2 s' ⟨rv', sf, sv, hc', by rw [hm]; exact hh.inv, ⟨?_, ?_⟩, by rw [hm]; exact hh.msg,
      ⟨0, a1.trans hret, fun _ => Or.inl h0, Or.inl rfl⟩, ?_,
      by rw [hm]; exact hh.lf.step_eq (Or.inr ⟨a7, a5, rfl⟩) rfl (fun h => by rw [← a7]; exact h)⟩
    · intro hm0' hb0' hhv
      have hA : ctx.availIn0 = 0 := by omega
      have hle := hc.in_buf.1
      obtain ⟨hb, hl0, hmd⟩ := hh.ghost.noInput hm0' hb0' (by omega)
      exact ⟨by omega, hl0, hmd⟩
    · intro hlt; rw [a5, hout_eq] at hlt; exact absurd hlt (Nat.lt_irrefl _)
    · intro r hr h1
      rw [a1, hret] at hr; injection hr with _ h; subst h; exact absurd h1 (by decide)
  · -- `flush == Z_TREES` exit of the fixed arm
    intro hl0 rv1 sf' s' hag hhv hn3 hc' _ h6 ⟨m1, hmut1, hlast1, hfo, lc, dc, lb, db, hsf⟩
    obtain ⟨a1, _, _, _, a5, _, a7, _, a9⟩ := hag
    obtain ⟨sblkF, hsbF, _⟩ := hc.strm_bounds
    have inv1 := InflateStateInv.of_last (ctx := ctx) hh.inv hmut1 hlast1 (fun md hmd he => by
      rw [hc.readNat_mode] at hmd; injection hmd with hmd; subst he
      rcases hmode with h | h <;> rw [h] at hmd <;> exact absurd hmd (by decide))
    have hsb1 : m1.blocks ctx.sb = s.mem.blocks ctx.sb := hmut1.2.1 _ ctx.sb_ne_st
    have hmsg1 : IfMsgOk ctx m1 := IfMsgOk.of_pres hh.msg hsb1
      (fun b blk hb hk => hmut1.2.1 b (hc.glob_ne_st hb hk))
    refine hK.2 s' ⟨_, sf', sv, hc', hfo.2.1 inv1, ⟨fun hm0' hb0' hhv' => ?_, fun hlt => ?_⟩,
      hfo.2.2.1 hmsg1, ⟨0, a1.trans hret, fun _ => Or.inr (Or.inr (Or.inr h6)), Or.inl rfl⟩, ?_,
      hh.lf.step_oth hh.core (Or.inl (by rw [hsf]; unfold fixedFields; dsimp only; decide)) (by rw [hsf]; rfl)
        (hh.lf.2.2.of_sb_eq ((hfo.2.2.2 _ ctx.sb_ne_st (by rw [hsb1, hsbF]; rfl)).trans hsb1))
        (fun h => by rw [← a7]; exact h)
        (fun b hs _ h2 => (hfo.2.2.2 b h2 (by rw [hmut1.2.1 b h2]; exact hs)).trans (hmut1.2.1 b h2))
        (readField?_congr_block _ ((hfo.2.2.2 _ ctx.sb_ne_st (by rw [hsb1, hsbF]; rfl)).trans hsb1))⟩
    · have hle := hc.in_buf.1
      change rv1.have_ = ctx.availIn0 at hhv'
      obtain ⟨hb, _, _⟩ := hh.ghost.noInput hm0' hb0' (by omega)
      omega
    · change rv1.out < ctx.availOut0 at hlt
      rw [a5, hout_eq] at hlt; exact absurd hlt (Nat.lt_irrefl _)
    · intro r hr h1
      change rv1.ret = _ at hr
      rw [a1, hret] at hr; injection hr with _ h; subst h; exact absurd h1 (by decide)
  · -- the main `break`
    intro hl0 rv1 sf' s' hag hhv hn3 _ hc' _ ⟨m1, hmut1, hlast1, hout⟩
    obtain ⟨a1, _, _, _, a5, _, a7, _, a9⟩ := hag
    have inv1 := InflateStateInv.of_last (ctx := ctx) hh.inv hmut1 hlast1 (fun md hmd he => by
      rw [hc.readNat_mode] at hmd; injection hmd with hmd; subst he
      rcases hmode with h | h <;> rw [h] at hmd <;> exact absurd hmd (by decide))
    have hmodeM1 : readNatField? ctx.prog.tags m1 (.ptr ctx.iw.stBid 0) "inflate_state" "mode" =
        some sf.mode.toNat :=
      (ctx.st_readNat_pres (fld := "mode") hmut1 hstb' (by zlib_schema_field_tac) (by decide)).trans
        hc.readNat_mode
    have hsb1 : m1.blocks ctx.sb = s.mem.blocks ctx.sb := hmut1.2.1 _ ctx.sb_ne_st
    have hg' : IfGhost ctx { rv1 with hold := rv1.hold / 2 ^ 1 / 2 ^ 2, bits := rv1.bits - 1 - 2 } sf' := by
      refine ⟨fun hm0' hb0' hhv' => ?_, fun hlt => ?_⟩
      · have hle := hc.in_buf.1
        change rv1.have_ = ctx.availIn0 at hhv'
        obtain ⟨hb, _, _⟩ := hh.ghost.noInput hm0' hb0' (by omega)
        omega
      · change rv1.out < ctx.availOut0 at hlt
        rw [a5, hout_eq] at hlt; exact absurd hlt (Nat.lt_irrefl _)
    have hret' : sf'.mode.toNat ≠ M_BAD →
        ({ rv1 with hold := rv1.hold / 2 ^ 1 / 2 ^ 2, bits := rv1.bits - 1 - 2 } : IfRegs).ret =
          .int .i32 0 := fun _ => a1.trans hret
    have hmeas : strict = true → ifMeas ctx s' < n := by
      intro hs
      rw [hc'.ifMeas_eq', hn hs, hm0]
      refine ifMeasOf_lt_of_prog hnt ?_
      unfold ifProg; dsimp only; omega
    rcases hout with ⟨mv, hmv, rfl, hmutM⟩ |
        ⟨_, rfl, bid, _, hb2, hb3, hb4, ⟨mA, mB, hro, hmutS, hmutT⟩, hcs⟩ | ⟨_, hfo, lc, dc, lb, db, rfl⟩
    · have hmv' : mv = 16193 ∨ mv = 16196 := by rcases hmv with ⟨h, _⟩ | ⟨h, _⟩ <;> simp [h]
      have hinv' : InflateStateInv ctx.prog.tags ctx.gEnv s'.mem ctx.strm ctx.iw :=
        InflateStateInv.of_mode (ctx := ctx) inv1 hmutM mv
          (by rw [hc'.readNat_mode]; rcases hmv' with rfl | rfl <;> rfl)
          (by rcases hmv' with rfl | rfl <;> decide) (by rcases hmv' with rfl | rfl <;> decide)
          (fun w hw _ => InflateStateInv.wbits8 inv1 hmodeM1 hrange hw)
          (by rcases hmv' with rfl | rfl <;> decide)
      refine hK.1 s' _ _ _ (IfHead.step_nonExtra (hent := by dsimp only; rcases hmv' with rfl | rfl <;> decide)
        (hlf := hh.lf.step_oth hh.core (Or.inl (by dsimp only; rcases hmv' with rfl | rfl <;> decide)) rfl
          (hh.lf.2.2.of_sb_eq ((hmutM.2.1 _ ctx.sb_ne_st).trans hsb1)) (fun h => by rw [← a7]; exact h)
          (fun b _ _ h2 => (hmutM.2.1 b h2).trans (hmut1.2.1 b h2))
          (readField?_congr_block _ ((hmutM.2.1 _ ctx.sb_ne_st).trans hsb1))) hh hc' hinv' hg'
        (IfMsgOk.of_pres hh.msg ((hmutM.2.1 _ ctx.sb_ne_st).trans hsb1)
          (fun b blk hb hk => (hmutM.2.1 b (hc.glob_ne_st hb hk)).trans (hmut1.2.1 b (hc.glob_ne_st hb hk))))
        hret' rfl (by dsimp only; rcases hmv' with rfl | rfl <;> exact ⟨by decide, by decide⟩)
        (fun b hb => (hmutM.2.1 b (hh.headBlk_ok hb).2.1).trans (hmut1.2.1 b (hh.headBlk_ok hb).2.1)))
        hmeas
    · obtain ⟨sblk, hsb, hsp, h0, hsize, _⟩ := hc.strm_bounds
      have hsbA : mA.blocks ctx.sb = some sblk := by
        rw [hro.2.1 _ (mem_lt_nextBlock (hsb1.trans hsb))]; exact hsb1.trans hsb
      have invA := InflateStateInv.roExt rfl (by rw [hsb1, hsb]; rfl) hro inv1
      have invB := InflateStateInv.of_strm_mut (ctx := ctx) invA hmutS ⟨sblk, hsbA, hsp, h0, hsize⟩
        (by omega)
      obtain ⟨stblk, hstb, _⟩ := hstb'
      have hstA : mA.blocks ctx.iw.stBid = m1.blocks ctx.iw.stBid := by
        obtain ⟨stblk1, hst1, _⟩ := hmut1.2.2 stblk hstb
        exact hro.2.1 _ (mem_lt_nextBlock hst1)
      have hmodeB : readNatField? ctx.prog.tags mB (.ptr ctx.iw.stBid 0) "inflate_state" "mode" =
          some sf.mode.toNat := by
        rw [readNatField?_congr_block _ ((hmutS.2.1 _ (Ne.symm ctx.sb_ne_st)).trans hstA)]
        exact hmodeM1
      have hinv' : InflateStateInv ctx.prog.tags ctx.gEnv s'.mem ctx.strm ctx.iw :=
        InflateStateInv.of_mode (ctx := ctx) invB hmutT 16209 (by rw [hc'.readNat_mode]; rfl)
          (by decide) (by decide)
          (fun w hw _ => InflateStateInv.wbits8 invB hmodeB hrange hw)
      have hTA : IfTotals ctx mA := (hh.lf.2.2.of_sb_eq hsb1).of_sb_eq
        (hro.2.1 _ (mem_lt_nextBlock (hsb1.trans hsb)))
      have hTB : IfTotals ctx mB := hTA.of_sb_mut hmutS (Nat.le_refl _) ⟨sblk, hsbA, h0, hsize⟩
      refine hK.1 s' _ _ _ (IfHead.step_nonExtra
        (hlf := hh.lf.step (Or.inl (by dsimp only; decide)) rfl (hTB.of_sb_eq (hmutT.2.1 _ ctx.sb_ne_st))
          (hh.lf.1.2.1.of_oth (fun h => by rw [← a7]; exact h) (fun b hs h1 h2 => by
            rcases Option.isSome_iff_exists.mp hs with ⟨blk, hblk⟩
            have hlt : b < m1.nextBlock :=
              Nat.lt_of_lt_of_le (mem_lt_nextBlock hblk) hmut1.1
            rw [hmutT.2.1 b h2, hmutS.2.1 b h1, hro.2.1 b hlt, hmut1.2.1 b h2]))
          (by obtain ⟨blk, hb, hk, hp⟩ := hb4; exact IfMsgC.of_lit hb3 hb2 hb hk hp hcs))
        hh hc' hinv' hg' (IfMsgOk.of_fresh hb3 hb2 hb4)
        hret' rfl ⟨by dsimp only; decide, by dsimp only; decide⟩ (fun b hb => ?_)) hmeas
      obtain ⟨hbs, hbt, hbin⟩ := hh.headBlk_ok hb
      rcases Option.isSome_iff_exists.mp hbin with ⟨blk, hblk⟩
      have hlt : b < m1.nextBlock :=
        Nat.lt_of_lt_of_le (mem_lt_nextBlock hblk) (Nat.le_trans hc.frame.next_le hmut1.1)
      rw [hmutT.2.1 b hbt, hmutS.2.1 b hbs, hro.2.1 b hlt, hmut1.2.1 b hbt]
    · obtain ⟨_, hinvF, hmsgF, hblkF⟩ := hfo
      have hmsg1 : IfMsgOk ctx m1 := IfMsgOk.of_pres hh.msg hsb1
        (fun b blk hb hk => hmut1.2.1 b (hc.glob_ne_st hb hk))
      obtain ⟨sblkF, hsbF, _⟩ := hc.strm_bounds
      refine hK.1 s' _ _ _ (IfHead.step_nonExtra (hent := by unfold fixedFields; dsimp only; decide)
        (hlf := hh.lf.step_oth hh.core (Or.inl (by unfold fixedFields; dsimp only; decide)) rfl
          (hh.lf.2.2.of_sb_eq ((hblkF _ ctx.sb_ne_st (by rw [hsb1, hsbF]; rfl)).trans hsb1))
          (fun h => by rw [← a7]; exact h)
          (fun b hs _ h2 => (hblkF b h2 (by rw [hmut1.2.1 b h2]; exact hs)).trans (hmut1.2.1 b h2))
          (readField?_congr_block _ ((hblkF _ ctx.sb_ne_st (by rw [hsb1, hsbF]; rfl)).trans hsb1)))
        hh hc' (hinvF inv1) hg' (hmsgF hmsg1) hret' rfl
        ⟨by unfold fixedFields; dsimp only; decide, by unfold fixedFields; dsimp only; decide⟩
        (fun b hb => (hblkF b (hh.headBlk_ok hb).2.1
          (by rw [hmut1.2.1 b (hh.headBlk_ok hb).2.1]; exact hh.headBlk_some hb)).trans
            (hmut1.2.1 b (hh.headBlk_ok hb).2.1)))
        hmeas


/-- TYPE as a loop step (items 68..76). -/
theorem if_step_type {ctx : IfCtx} {strict : Bool} {contracts : ContractEnv} {n : Nat}
    {kp : ContPost} {rv : IfRegs} {sf : IfFields} {sv : IfStkVals} {s : SymState}
    (hK : IfStepK ctx strict n kp) (hh : IfHead ctx rv sf sv s)
    (hn : strict = true → n = ifMeas ctx s)
    (hmode : sf.mode.toNat = 16191 ∨ sf.mode.toNat = 16192)
    (hfix : IfTypeFixedArm ctx strict contracts) :
    vcStmtListGen strict ctx.prog zlibPointerConfig contracts ctx.baseEnv (.int .i32) kp s
      (ifTypeAnn ctx strict) := by
  have hnb : sf.mode.toNat ≠ M_BAD := by rcases hmode with h | h <;> rw [h] <;> decide
  refine vc_type hh.core (fun hfl => hK.2 s ⟨rv, sf, sv, hh.core, hh.inv, hh.ghost, hh.msg,
      ⟨0, hh.ret0 hnb, fun _ => Or.inr (Or.inr hfl), Or.inl rfl⟩, ?_, hh.lf⟩)
    (fun _ => if_step_typedo hK hh hn hmode hfix)
  intro r hr h1
  rw [hh.ret0 hnb] at hr; injection hr with _ h; subst h; exact absurd h1 (by decide)

end Zlib.Proof.InflateMain
