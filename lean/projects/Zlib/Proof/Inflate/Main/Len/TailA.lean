import Zlib.Proof.Inflate.Main.Len.InvB
import Zlib.Proof.Inflate.Main.Len.InvLow
import Zlib.Proof.Inflate.Main.Len.A
import Zlib.Proof.Inflate.Main.Dx.Fr

/-!
# `Zlib.Proof.InflateMainLenTailA` — LEN item 132 (`state->back = 0;`) and the head across a
store of `back`

* `LnG42` (= `Dx.DxG50`): invariant gap G42 — a `distcode` table inside `codes` lies entirely
  inside `codes` (`doff + dcount ≤ 1732`).  `InflateStateInv` only bounds the table end by the block
  size; a store of `back` / `was` (offsets 8316 / 8320, just past `codes`) needs it.
* `ln_head_back`: the shared head survives `state->back = b` (`-1 ≤ b ≤ 256`) in modes 16199 / 16200
  (no mode clause on `back` there).
* `ln_vc_back0`, `ln_len_tail_a`: `LnLenTailVC` from item 132 and the open rest `LnLenTail1VC`
  (items 133..142 from the head with `back = 0`).
-/

namespace Zlib.Proof.InflateMain.Len

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Inflate Zlib.Proof Zlib.Proof.InfbackInit
open Zlib.Proof.InflateMain Zlib.Proof.InflateMain.Tbl

set_option maxRecDepth 200000

/-- Gap G42 (invariant) = the header agent's `Dx.DxG50`: a `distcode` table inside `codes` can be
chosen to end inside `codes` (`doff + dcount ≤ 1732`). -/
abbrev LnG42 (ctx : IfCtx) : Prop := Zlib.Proof.InflateMain.Dx.DxG50 ctx

theorem ln_keepB_of_mut {ctx : IfCtx} {m m' : Mem}
    (hmut : MemMutRange m m' ctx.iw.stBid 8316 8320)
    (hstb : ∃ blk, m.blocks ctx.iw.stBid = some blk ∧ 8328 ≤ blk.size) :
    ∀ (fld : String) {fd : FieldDesc}, inflateStateSchema.field? fld = some fd →
      (fd.off + fd.sz ≤ 8316 ∨ 8320 ≤ fd.off) →
      readField? ctx.prog.tags m' (.ptr ctx.iw.stBid 0) "inflate_state" fld =
        readField? ctx.prog.tags m (.ptr ctx.iw.stBid 0) "inflate_state" fld :=
  fun _ _ hf hd => ctx.st_read_pres hmut hstb hf hd

theorem ln_head_back {ctx : IfCtx} {rv : IfRegs} {sf : IfFields} {sv : IfStkVals}
    {s s' : SymState} {b : BitVec 32}
    (hh : IfHead ctx rv sf sv s) (hmode : sf.mode.toNat = 16199 ∨ sf.mode.toNat = 16200)
    (hc' : IfCore ctx rv { sf with back := b } sv s')
    (hmut : MemMutRange s.mem s'.mem ctx.iw.stBid 8316 8320)
    (hb : -1 ≤ b.toInt ∧ b.toInt ≤ 256) :
    IfHead ctx rv { sf with back := b } sv s' := by
  have hc := hh.core
  have hmr : 16197 ≤ sf.mode.toNat ∧ sf.mode.toNat ≤ 16205 := by omega
  have hmr' : 16199 ≤ sf.mode.toNat ∧ sf.mode.toNat ≤ 16205 := by omega
  have hstb := hc.st_blk8328
  obtain ⟨stblk0, hstb0, hk0, _, _, _, _⟩ := hc.base.st_meta
  have hne : ∀ b, b ≠ ctx.iw.stBid → s'.mem.blocks b = s.mem.blocks b := fun b hb => hmut.2.1 b hb
  have hsbeq : s'.mem.blocks ctx.sb = s.mem.blocks ctx.sb := hne _ ctx.sb_ne_st
  have P := ln_keepB_of_mut hmut hstb
  have hkeep : ∀ (fld : String) {fd : FieldDesc}, inflateStateSchema.field? fld = some fd →
      LnKeepB fd.off →
      readField? ctx.prog.tags s'.mem (.ptr ctx.iw.stBid 0) "inflate_state" fld =
        readField? ctx.prog.tags s.mem (.ptr ctx.iw.stBid 0) "inflate_state" fld := by
    intro fld fd hf hd
    obtain ⟨hmem, _⟩ := StructSchema.field?_mem hf
    have hall : ∀ x ∈ inflateStateSchema.fields, LnKeepB x.off → x.off + x.sz ≤ 8316 ∨ 8320 ≤ x.off := by
      unfold LnKeepB; decide
    exact P fld hf (hall fd hmem hd)
  have sa := hc'.state_at
  have rLB := IfStateAt.readNat_u32 sa (fld := "lenbits") (off := 136) (get := fun sf => sf.lenbits)
    (by simp [ifFieldTable]) (by zlib_schema_field_tac)
  have rDB := IfStateAt.readNat_u32 sa (fld := "distbits") (off := 140) (get := fun sf => sf.distbits)
    (by simp [ifFieldTable]) (by zlib_schema_field_tac)
  have rNC := IfStateAt.readNat_u32 sa (fld := "ncode") (off := 144) (get := fun sf => sf.ncode)
    (by simp [ifFieldTable]) (by zlib_schema_field_tac)
  have rNL := IfStateAt.readNat_u32 sa (fld := "nlen") (off := 148) (get := fun sf => sf.nlen)
    (by simp [ifFieldTable]) (by zlib_schema_field_tac)
  have rND := IfStateAt.readNat_u32 sa (fld := "ndist") (off := 152) (get := fun sf => sf.ndist)
    (by simp [ifFieldTable]) (by zlib_schema_field_tac)
  have rHV := IfStateAt.readNat_u32 sa (fld := "have") (off := 156) (get := fun sf => sf.shave)
    (by simp [ifFieldTable]) (by zlib_schema_field_tac)
  have rLN := IfStateAt.readNat_u32 sa (fld := "length") (off := 108) (get := fun sf => sf.length)
    (by simp [ifFieldTable]) (by zlib_schema_field_tac)
  have rOF := IfStateAt.readNat_u32 sa (fld := "offset") (off := 112) (get := fun sf => sf.offset)
    (by simp [ifFieldTable]) (by zlib_schema_field_tac)
  have rEX := IfStateAt.readNat_u32 sa (fld := "extra") (off := 116) (get := fun sf => sf.extra)
    (by simp [ifFieldTable]) (by zlib_schema_field_tac)
  have rWS := IfStateAt.readNat_u32 sa (fld := "was") (off := 8320) (get := fun sf => sf.was)
    (by simp [ifFieldTable]) (by zlib_schema_field_tac)
  have rBK := tl_readInt_back sa
  have rLC := tl_readField_st sa (fld := "lencode") (get := fun sf => sf.lencode) (by zlib_schema_field_tac)
    (by simp [ifFieldTable])
  have rDC := tl_readField_st sa (fld := "distcode") (get := fun sf => sf.distcode) (by zlib_schema_field_tac)
    (by simp [ifFieldTable])
  have rLC0 := tl_readField_st hc.state_at (fld := "lencode") (get := fun sf => sf.lencode)
    (by zlib_schema_field_tac) (by simp [ifFieldTable])
  have rDC0 := tl_readField_st hc.state_at (fld := "distcode") (get := fun sf => sf.distcode)
    (by zlib_schema_field_tac) (by simp [ifFieldTable])
  have rLB0 := IfStateAt.readNat_u32 hc.state_at (fld := "lenbits") (off := 136) (get := fun sf => sf.lenbits)
    (by simp [ifFieldTable]) (by zlib_schema_field_tac)
  have rDB0 := IfStateAt.readNat_u32 hc.state_at (fld := "distbits") (off := 140) (get := fun sf => sf.distbits)
    (by simp [ifFieldTable]) (by zlib_schema_field_tac)
  dsimp only at rLB rDB rNC rNL rND rHV rLN rOF rEX rWS rBK rLC rDC rLC0 rDC0 rLB0 rDB0
  have hmd : readNatField? ctx.prog.tags s.mem (.ptr ctx.iw.stBid 0) "inflate_state" "mode" =
      some sf.mode.toNat := hc.readNat_mode
  have hmd' : readNatField? ctx.prog.tags s'.mem (.ptr ctx.iw.stBid 0) "inflate_state" "mode" =
      some sf.mode.toNat := hc'.readNat_mode
  -- the old mode-16199+ clause
  obtain ⟨lc, dc, lb, db, _, _, _, _, _, hLC, hDC, hLB, hDB, _, _, _, _, _, hlb, hdb,
    ⟨lcnt, hlct, hlc1332⟩, ⟨dcnt, hdct, hdlay⟩, _⟩ := (tlModeCl_of_inv hh.inv _ hmd).2.2 hmr'
  rw [rLC0] at hLC; injection hLC with hLC; subst hLC
  rw [rDC0] at hDC; injection hDC with hDC; subst hDC
  rw [rLB0] at hLB; injection hLB with hLB; subst hLB
  rw [rDB0] at hDB; injection hDB with hDB; subst hDB
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hnext, hcodes, _⟩ := hh.inv
  obtain ⟨lc', dc', hLC', hDC', hcd⟩ := hcodes
  rw [rLC0] at hLC'; injection hLC' with hLC'; subst hLC'
  rw [rDC0] at hDC'; injection hDC' with hDC'; subst hDC'
  have hnotst : ∀ (bf : BlockId) (blk : Block), s.mem.blocks bf = some blk → blk.kind = .global →
      bf ≠ ctx.iw.stBid := fun bf blk hb hk heq => by
    subst heq; rw [hstb0] at hb; injection hb with hb; subst hb; rw [hk0] at hk; cases hk
  -- the new tables
  have htabs : (∃ lcount, CodeTableValid ctx.prog.tags s'.mem sf.lencode sf.lenbits.toNat lcount false ∧
        (sf.lencode = .ptr ctx.iw.stBid 1384 → lcount ≤ 1332)) ∧
      (∃ dcount, CodeTableValid ctx.prog.tags s'.mem sf.distcode sf.distbits.toNat dcount true ∧
        (∀ doff : Nat, doff ≤ 1732 → sf.distcode = .ptr ctx.iw.stBid (Int64.ofNat (1384 + 4 * doff)) →
          doff + dcount ≤ 1732)) := by
    rcases hcd with ⟨hl, doff, hd, hdoff⟩ | ⟨b_lf, blk_lf, b_df, blk_df, _, hlf, hlfk, _, hl, _, hdf, hdfk, _, hd⟩
    · have hconf := hdlay doff hdoff hd
      have hl1332 := hlc1332 hl
      refine ⟨⟨lcnt, ?_, hlc1332⟩, ⟨dcnt, ?_, hdlay⟩⟩
      · rw [hl] at hlct ⊢
        exact ln_ctv_codes_of_mut (doff := 0) hmut (Or.inr (by omega)) (by omega) hlct
      · rw [hd] at hdct ⊢
        exact ln_ctv_codes_of_mut hmut (Or.inr (by omega)) hconf hdct
    · refine ⟨⟨lcnt, ln_ctv_of_mut_disjoint hmut (fun off hp => ?_) hlct, hlc1332⟩,
        ⟨dcnt, ln_ctv_of_mut_disjoint hmut (fun off hp => ?_) hdct, hdlay⟩⟩
      · rw [hl] at hp; injection hp with hp; exact absurd hp (hnotst _ _ hlf hlfk)
      · rw [hd] at hp; injection hp with hp; exact absurd hp (hnotst _ _ hdf hdfk)
  have hcl : TlModeCl ctx.prog.tags s'.mem ctx.iw := by
    intro mode hm'
    rw [hmd'] at hm'; injection hm' with hm'; subst hm'
    refine ⟨fun h => by rcases hmode with h' | h' <;> rw [h'] at h <;> exact absurd h (by decide),
      fun h => by rcases hmode with h' | h' <;> rw [h'] at h <;> exact absurd h (by decide), fun _ => ?_⟩
    refine ⟨sf.lencode, sf.distcode, sf.lenbits.toNat, sf.distbits.toNat, sf.length.toNat, sf.offset.toNat,
      sf.extra.toNat, sf.was.toNat, b.toInt, rLC, rDC, rLB, rDB, rLN, rOF, rEX, rWS, rBK, hlb, hdb,
      htabs.1, htabs.2, ?_, ?_, ?_, ?_⟩ <;> intro h <;> exfalso <;>
      rcases hmode with h' | h' <;> rw [h'] at h <;> exact absurd h (by decide)
  obtain ⟨stb5, hstb5, hk5, hp5, hsz5, hal5, _⟩ := hc'.base.st_meta
  have hinv' : InflateStateInv ctx.prog.tags ctx.gEnv s'.mem (.ptr ctx.sb ctx.soff) ctx.iw :=
    lnInv_rebuild_back hh.inv ⟨stb5, hstb5, hk5, hp5, hsz5, hal5⟩
      (fun f _ => readField?_congr_block _ hsbeq) hkeep
      (fun wb hw => hne wb (hc.base.win_ne wb hw)) hmd' (by omega)
      (fun _ w hw => InflateStateInv.wbits8 hh.inv hc.readNat_mode (by omega) hw)
      ⟨_, _, _, _, _, _, rLB, rDB, rNC, rNL, rND, rHV⟩
      (by
        obtain ⟨ni, hni, hrn⟩ := hnext
        exact ⟨ni, hni, (P "next" (by zlib_schema_field_tac) (Or.inl (by decide))).trans hrn⟩)
      (by
        refine ⟨_, _, rLC, rDC, ?_⟩
        rcases hcd with h | ⟨b_lf, blk_lf, b_df, blk_df, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩
        · exact Or.inl h
        · refine Or.inr ⟨b_lf, blk_lf, b_df, blk_df, h1, ?_, h3, h4, h5, h6, ?_, h8, h9, h10⟩
          · rw [hne _ (hnotst _ _ h2 h3)]; exact h2
          · rw [hne _ (hnotst _ _ h7 h8)]; exact h7)
      hcl ⟨_, rBK, hb.1, hb.2⟩
  have hmsg' : IfMsgOk ctx s'.mem := IfMsgOk.of_pres hh.msg hsbeq
    (fun bb blk hbb hk => hne bb (hnotst _ _ hbb hk))
  exact tl_head_mk hh hmr hc' hinv' hmsg' (by dsimp only; omega) (fun h => hh.ret0 h) rfl (Nat.le_refl _) rfl rfl
    (fun bb hb _ _ => hne bb hb) (IfTotals.of_sb_eq hh.lf.2.2 hsbeq) rfl
    (tl_mc_keep hh (readField?_congr_block _ hsbeq) (fun bb hb _ _ => hne bb hb))

def lnT132 : AnnStmt := .expr (.assign .eq (.arrow (.var "state") "back") (.lit 0))

theorem ln_erase_tail_a {tail1 : List AnnStmt}
    (h1 : AnnStmt.eraseList tail1 = (ifSwitchList.drop 133).take 10) :
    AnnStmt.eraseList (lnT132 :: tail1) = (ifSwitchList.drop 132).take 11 := by
  rw [AnnStmt.eraseList_cons, h1]; rfl

/-- `state->back = 0;` -/
theorem ln_vc_back0 {ctx : IfCtx} {strict : Bool} {contracts : ContractEnv}
    {rv : IfRegs} {sf : IfFields} {sv : IfStkVals} {s : SymState} {k : ContPost}
    (hc : IfCore ctx rv sf sv s)
    (hk : ∀ s', IfCore ctx rv { sf with back := 0 } sv s' →
      s'.os = s.os → MemMutRange s.mem s'.mem ctx.iw.stBid 8316 (8316 + 4) → k.normal s') :
    vcStmtGen strict ctx.prog zlibPointerConfig contracts ctx.baseEnv (.int .i32) k s lnT132 :=
  vc_st_set_e (sf' := { sf with back := 0 }) (v := .int .i32 (BitVec.ofInt IntKind.i32.bits 0))
    (vty := .int .i32) (cv := .int .i32 0)
    (sz := 4) (al := 4) hc
    ((inflateStateLayoutOK_of_init ctx.h).fieldLayout?_some (sty := .structTy "inflate_state") rfl
      (by zlib_schema_field_tac : inflateStateSchema.field? "back" = some ⟨"back", 8316, .int .i32, 4, 4⟩)) rfl
    (fun K hK => by rcases s with ⟨_, _, _, _⟩; rw [vcExprR_lit_mk]; exact hK)
    (fun m K => by unfold vcCast vcPureCast?; rfl) ⟨_, rfl⟩ rfl (sizeofTy_int _ _) (alignofTy_int _ _)
    ⟨2, rfl⟩ (by decide) (by decide)
    (fun e he hd => by
        simp only [ifFieldTable, List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          first | rfl | exact absurd hd (by decide))
    (fun e he hnd => by
        simp only [ifFieldTable, List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          first | exact ⟨rfl, rfl, rfl⟩ | exact absurd (by decide) hnd)
    (fun s' hc' _ _ hos hmut => hk s' hc' hos hmut)

/-- **Open** (hand-off): LEN items 133..142 from the head with `back = 0`, then LENEXT. -/
def LnLenTail1VC (ctx : IfCtx) (strict : Bool) (contracts : ContractEnv) (tail1 : List AnnStmt) : Prop :=
  ∀ rv sf sv s (n : Nat) (kp : ContPost) (rest : List AnnStmt), IfStepK ctx strict n kp →
    LnLenextStep ctx strict contracts n kp rest →
    (∀ lbl, AnnStmt.annHasLabelList lbl (tail1 ++ rest) = false) → IfHead ctx rv sf sv s →
    sf.mode.toNat = 16200 → sf.back = 0 → (strict = true → ifMeas ctx s ≤ n) →
    vcStmtListGen strict ctx.prog zlibPointerConfig contracts ctx.baseEnv (.int .i32) kp s (tail1 ++ rest)

theorem ln_len_tail_a {ctx : IfCtx} {strict : Bool} {contracts : ContractEnv} {tail1 : List AnnStmt}
    (h1 : LnLenTail1VC ctx strict contracts tail1) :
    LnLenTailVC ctx strict contracts (lnT132 :: tail1) := by
  intro rv sf sv s n kp rest hK hlx hno hh hm hn
  have hno1 : ∀ lbl, AnnStmt.annHasLabelList lbl (tail1 ++ rest) = false := fun lbl => by
    have := hno lbl
    rw [List.cons_append] at this
    revert this
    show (AnnStmt.annHasLabel lbl lnT132 || AnnStmt.annHasLabelList lbl (tail1 ++ rest)) = false → _
    intro h; simp only [Bool.or_eq_false_iff] at h; exact h.2
  have hfin : ∀ s', IfCore ctx rv { sf with back := 0 } sv s' →
      MemMutRange s.mem s'.mem ctx.iw.stBid 8316 (8316 + 4) →
      vcStmtListGen strict ctx.prog zlibPointerConfig contracts ctx.baseEnv (.int .i32) kp s' (tail1 ++ rest) :=
    fun s' hc' hmut => by
      have hh' := ln_head_back hh (Or.inr hm) hc' hmut (by decide)
      refine h1 rv _ sv s' n kp rest hK hlx hno1 hh' hm rfl (fun hs => ?_)
      rw [hc'.ifMeas_eq']
      have := hn hs
      rw [hh.core.ifMeas_eq'] at this
      exact this
  rcases s with ⟨regs, stk, m, os⟩
  rw [List.cons_append]
  cases hl : tail1 ++ rest with
  | nil =>
    rw [vcStmtListGen_singleton_mk]
    refine ln_vc_back0 hh.core (fun s' hc' _ hmut => ?_)
    have := hfin s' hc' hmut
    rw [hl] at this
    rcases s' with ⟨_, _, _, _⟩
    rw [vcStmtListGen_nil_mk] at this
    exact this
  | cons a l =>
    rw [vcStmtListGen_cons_mk]
    refine ln_vc_back0 hh.core (fun s' hc' _ hmut => ?_)
    have := hfin s' hc' hmut
    rw [hl] at this
    exact this

end Zlib.Proof.InflateMain.Len
