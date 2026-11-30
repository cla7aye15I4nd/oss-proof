import Zlib.Proof.Inflate.Main.Head.Rest

/-!
# `Zlib.Proof.InflateMainHeadZlib` — the zlib-header part of `case HEAD:` (items 5..16)

Proved: the three `if (c) { strm->msg = "..."; state->mode = BAD; break; }` arms (generic
`vc_if_bad`, reusable for every header/trailer `BAD` arm), `DROPBITS(4)`, `INITBITS()`, the final
`break` (`head_final_brk`: `IfLoopInvL`, strict measure decrease), and the assembly
`headZlibVC_of`.  Open (explicit hypotheses, expression-level VCs):
* `HeadCheckEval` / `HeadMethodEval`: the two header-check conditions evaluate purely to an int;
* `HeadLenVC`: `len = BITS(4) + 8;` stores `hold % 16 + 8`;
* `HeadWinEval`: `len > 15 || (wbits != 0 && len > wbits)` is `0` only if `len ≤ 15` and
  (`wbits = 0` or `len ≤ wbits`);
* `HeadSetVC`: `if (wbits == 0) wbits = len; dmax = 1U << len; flags = 0;
  strm->adler = check = adler32(0L, Z_NULL, 0); mode = hold & 0x200 ? DICTID : TYPE;`.
-/

namespace Zlib.Proof.InflateMain

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Inflate Zlib.Proof Zlib.Proof.InfbackInit

set_option maxRecDepth 200000

/-! ## 1. Generic pure condition and `BAD` arm -/

/-- `c` evaluates without side effects (state `s` unchanged) to an integer, and `P` holds when the
value is `0`. -/
def CondEval (ctx : IfCtx) (contracts : ContractEnv) (s : SymState) (c : CExpr) (P : Prop) : Prop :=
  ∀ K : Val → CTy → SymState → List String → List (BlockId × Int64 × Nat) → Prop,
    (∀ (ik : IntKind) (v : BitVec ik.bits) (t : CTy) mv mh, (v = 0 → P) → K (.int ik v) t s mv mh) →
    vcExprR ctx.prog zlibPointerConfig contracts ctx.baseEnv s [] [] c K

/-- `if (c) { strm->msg = "..."; state->mode = BAD; break; }` for a pure condition. -/
theorem vc_if_bad {ctx : IfCtx} {strict : Bool} {contracts : ContractEnv}
    {rv : IfRegs} {sf : IfFields} {sv : IfStkVals} {s : SymState} {k : ContPost}
    {c : CExpr} {str : String} {P : Prop}
    (hsz : str.utf8ByteSize + 1 < ptrDiffLimit)
    (hc : IfCore ctx rv sf sv s) (hev : CondEval ctx contracts s c P)
    (hbad : ∀ s' bid, IfCore ctx rv { sf with mode := BitVec.ofNat 32 M_BAD } sv s' →
      ctx.mIn.blocks bid = none →
      readField? ctx.prog.tags s'.mem ctx.strm "z_stream_s" "msg" = some (.ptr bid 0) →
      (∃ blk, s'.mem.blocks bid = some blk ∧ blk.kind = .global ∧ blk.perm = .ro) →
      (∀ b, (s.mem.blocks b).isSome = true → b ≠ ctx.iw.stBid → b ≠ ctx.sb →
        s'.mem.blocks b = s.mem.blocks b) → (IfTotals ctx s.mem → IfTotals ctx s'.mem) →
      CString s'.mem (.ptr bid 0) → k.onBreak s')
    (hnorm : P → k.normal s) :
    vcStmtGen strict ctx.prog zlibPointerConfig contracts ctx.baseEnv (.int .i32) k s
      (.ifStmt c (ifBadBlock str) none) := by
  rcases s with ⟨regs, stk, m, os⟩
  have hregs0 : regs = mkIfRegs ctx rv := hc.regs_eq
  have hstk0 : stk = ctx.stkEnv := hc.stack_eq
  rw [vcStmtGen_ifStmt_none_mk]
  refine hev _ (fun ik v t mv mh hP => ?_)
  unfold vcBranch vcTruthy
  refine ⟨fun _ => ?_, fun heq => hnorm (hP (Classical.not_not.mp heq))⟩
  unfold ifBadBlock ifMsg hdSetMode
  rw [vcStmtGen_block_cons_mk]
  refine vc_bad_msg_fr hsz hc (fun s' bid hc' _ hr hst _ hin hrd hblk hcs hfr htf => ?_)
  dsimp only
  rw [Zlib.Proof.Infback.exitBlock_same_len (s := s') (by rw [hr, hregs0])
    (by rw [hst, hstk0])]
  exact hbad s' bid hc' hin hrd hblk hfr htf hcs

/-! ## 2. Open expression-level obligations -/

def HeadCheckEval (ctx : IfCtx) (contracts : ContractEnv) : Prop :=
  ∀ rv sf sv s, IfCore ctx rv sf sv s → CondEval ctx contracts s ifHeadCheckC True

def HeadMethodEval (ctx : IfCtx) (contracts : ContractEnv) : Prop :=
  ∀ rv sf sv s, IfCore ctx rv sf sv s →
    CondEval ctx contracts s (.binary .ne (hdBitsE 4) (.lit 8)) True

def HeadLenVC (ctx : IfCtx) (strict : Bool) (contracts : ContractEnv) : Prop :=
  ∀ rv sf sv s (k : ContPost), IfCore ctx rv sf sv s →
    (∀ s', IfCore ctx { rv with len := .int .u32 (BitVec.ofNat 32 (rv.hold % 16 + 8)) } sf sv s' →
      s'.mem = s.mem → s'.os = s.os → k.normal s') →
    vcStmtGen strict ctx.prog zlibPointerConfig contracts ctx.baseEnv (.int .i32) k s
      (.expr (.assign .eq (.var "len") (.binary .add (hdBitsE 4) (.lit 8))))

def HeadWinEval (ctx : IfCtx) (contracts : ContractEnv) : Prop :=
  ∀ rv sf sv s (L : Nat), IfCore ctx rv sf sv s → rv.len = .int .u32 (BitVec.ofNat 32 L) →
    L < 2 ^ 32 →
    CondEval ctx contracts s ifHeadWinC (L ≤ 15 ∧ (sf.wbits.toNat = 0 ∨ L ≤ sf.wbits.toNat))

/-- Effect of items 10..14 on the flat state. -/
def HeadSetPost (sf sf' : IfFields) (L : Nat) : Prop :=
  sf' = { sf with mode := sf'.mode, wbits := sf'.wbits, check := sf'.check, dmax := sf'.dmax,
                  flags := sf'.flags } ∧
  (sf'.mode.toNat = 16189 ∨ sf'.mode.toNat = 16191 ∨ sf'.mode.toNat = 16181) ∧
  ((sf.wbits ≠ 0 ∧ sf'.wbits = sf.wbits) ∨ (sf.wbits = 0 ∧ sf'.wbits.toNat = L))

def headSetList : List AnnStmt := (ifHeadZlib.drop 5).take 5

def HeadSetVC (ctx : IfCtx) (strict : Bool) (contracts : ContractEnv) : Prop :=
  ∀ rv sf sv s (k : ContPost) (L : Nat), IfCore ctx rv sf sv s →
    rv.len = .int .u32 (BitVec.ofNat 32 L) → 8 ≤ L → L ≤ 15 →
    (sf.wbits.toNat = 0 ∨ L ≤ sf.wbits.toNat) → IfMsgOk ctx s.mem → IfHeadOk ctx s.mem →
    (∀ s' sf', IfCore ctx rv sf' sv s' → IfMsgOk ctx s'.mem → IfHeadOk ctx s'.mem →
      HdOutFr ctx s.mem s'.mem → HeadSetPost sf sf' L → k.normal s') →
    vcStmtListGen strict ctx.prog zlibPointerConfig contracts ctx.baseEnv (.int .i32) k s
      headSetList

/-! ## 3. The final `break` -/

theorem wbits_cases {ctx : IfCtx} {m : Mem} {sf : IfFields}
    (hinv : InflateStateInv ctx.prog.tags ctx.gEnv m ctx.strm ctx.iw) (h : IfStateAt ctx m sf) :
    sf.wbits.toNat = 0 ∨ (8 ≤ sf.wbits.toNat ∧ sf.wbits.toNat ≤ 15) := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hwin, _⟩ := hinv
  obtain ⟨_, wbits, _, _, _, _, _, _, _, hwb, _, _, _, _, _, _, _, hc2, _⟩ := hwin
  have e1 : wbits = sf.wbits.toNat := by
    have := h.readNat_wbits; unfold IfCtx.st at this; rw [hwb] at this; exact Option.some.inj this
  rw [← e1]; exact hc2

theorem head_final_brk {ctx : IfCtx} {rv rv3 : IfRegs} {sf sf' : IfFields} {sv : IfStkVals}
    {s s' : SymState} {L : Nat} (hstep : IfInvStep ctx) (he : HeadEntry ctx rv sf sv s)
    (hc' : IfCore ctx { rv3 with hold := 0, bits := 0 } sf' sv s') (hmsg : IfMsgOk ctx s'.mem)
    (hho : IfHeadOk ctx s'.mem)
    (hpost : HeadSetPost sf sf' L) (hL : 8 ≤ L ∧ L ≤ 15)
    (hprog : 8 * rv3.have_ < 8 * rv.have_ + rv.bits) (hleft : rv3.left = rv.left)
    (hout : rv3.out = rv.out) (hret : rv3.ret = rv.ret)
    (hcons : ctx.mode0 = M_HEAD → ctx.bits0 = 0 → rv3.have_ < ctx.availIn0)
    (hofr : HdOutFr ctx s.mem s'.mem) :
    ifMeas ctx s' < ifMeas ctx s ∧ IfLoopInvL ctx (ifMeas ctx s') s' := by
  have hc := he.core
  obtain ⟨hsf', hmode', hwb'⟩ := hpost
  have hmeas : ifMeas ctx s = ifMeasOf M_HEAD rv.left rv.have_ rv.bits := by
    rw [ifMeas_eq hc hc.state_at.hd_readNat_mode, he.mode]
  have hmeas' : ifMeas ctx s' = ifMeasOf sf'.mode.toNat rv3.left rv3.have_ 0 :=
    ifMeas_eq hc' hc'.state_at.hd_readNat_mode
  have hwc := wbits_cases he.inv hc.state_at
  have hinv' : InflateStateInv ctx.prog.tags ctx.gEnv s'.mem ctx.strm ctx.iw := by
    refine hstep s.mem s'.mem s.os s'.os sf sf' he.inv hc.state_at hc'.state_at
      ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ hc.base hc'.base hc.frame hc'.frame
    · rw [hsf']
    · omega
    · omega
    · omega
    · rcases hwb' with ⟨_, h⟩ | ⟨h0, h1⟩
      · exact Or.inl h
      · exact Or.inr ⟨h0, by omega, by omega⟩
    · intro _
      rcases hwb' with ⟨hne, h⟩ | ⟨_, h1⟩
      · rw [h]
        rcases hwc with h2 | h2
        · exact absurd (BitVec.eq_of_toNat_eq h2) hne
        · exact h2.1
      · omega
    · omega
  refine ⟨?_, IfLoopInvL.mk' hc' hinv' ⟨?_, ?_⟩ hmsg rfl
    (fun _ => hret.trans he.ret0) ?_ hho
    (fun h => by rcases hmode' with h1 | h1 | h1 <;> (rw [h1] at h; exact absurd h (by decide)))
    (fun h => by rcases hmode' with h1 | h1 | h1 <;> (rw [h1] at h; exact absurd h (by decide)))
    ⟨⟨fun _ => by rcases hmode' with h1 | h1 | h1 <;> (rw [h1]; decide), hofr.ou he.ou hleft,
      hofr.mc he.mc, by rw [hsf']; exact he.headC⟩, by rw [hsf']; exact he.ws, hho.2⟩⟩
  · rw [hmeas, hmeas']
    exact ifMeasOf_lt_of_prog (by decide) (by unfold ifProg; rw [hleft]; omega)
  · intro hm0 hb0 hhv
    exact absurd hhv (Nat.ne_of_lt (hcons hm0 hb0))
  · intro hlt
    have := he.ghost.outReset (by rw [← hout]; exact hlt)
    rw [he.mode] at this
    exact absurd this (by decide)
  · rw [hsf']; exact he.headC

/-! ## 4. Assembly -/

theorem head_meas_needbits {ctx : IfCtx} {rv rv2 : IfRegs} {sf : IfFields} {sv : IfStkVals}
    {s s2 : SymState} (he : HeadEntry ctx rv sf sv s) (hc2 : IfCore ctx rv2 sf sv s2)
    (hag : NbAgree rv rv2) : ifMeas ctx s2 = ifMeas ctx s := by
  have hrd2 : readNatField? ctx.prog.tags s2.mem ctx.st "inflate_state" "mode" = some sf.mode.toNat :=
    hc2.state_at.hd_readNat_mode
  rw [ifMeas_eq hc2 hrd2, ifMeas_eq he.core he.core.state_at.hd_readNat_mode]
  unfold ifMeasOf ifProg
  rw [hag.2.2.2.2.2.2.1, hag.2.2.2.2.2.2.2.2]

def hzR3 (rv2 : IfRegs) : IfRegs := { rv2 with hold := rv2.hold / 2 ^ 4, bits := rv2.bits - 4 }

def hzL (rv2 : IfRegs) : Nat := rv2.hold / 2 ^ 4 % 16 + 8

def hzR4 (rv2 : IfRegs) : IfRegs := { hzR3 rv2 with len := .int .u32 (BitVec.ofNat 32 (hzL rv2)) }

theorem headZlibVC_of {ctx : IfCtx} {strict : Bool} {contracts : ContractEnv}
    (hstep : IfInvStep ctx) (hchk : HeadCheckEval ctx contracts)
    (hmeth : HeadMethodEval ctx contracts) (hlen : HeadLenVC ctx strict contracts)
    (hwin : HeadWinEval ctx contracts) (hset : HeadSetVC ctx strict contracts) :
    HeadZlibVC ctx strict contracts := by
  intro rv rv2 sf sv s s2 k n rest hrest he hn hw hc2 hlo hhi hag hinv2 hmsg2 hho2 hofr2 hK
  have hcons2 := head_consumed he hlo hag
  have hm2 : ifMeas ctx s2 = n := by rw [hn]; exact head_meas_needbits he hc2 hag
  have hnt : ifTerminal sf.mode.toNat = false := by rw [he.mode]; decide
  -- generic BAD exit from any state with the registers of `rv2` up to `hold/bits/len`
  have hbad : ∀ (rvx : IfRegs) (sx s' : SymState) (bid : BlockId), IfCore ctx rvx sf sv sx →
      sx.mem = s2.mem → rvx.have_ = rv2.have_ → rvx.left = rv2.left → rvx.out = rv2.out →
      8 * rvx.have_ + rvx.bits ≤ 8 * rv2.have_ + rv2.bits →
      IfCore ctx rvx { sf with mode := BitVec.ofNat 32 M_BAD } sv s' →
      ctx.mIn.blocks bid = none →
      readField? ctx.prog.tags s'.mem ctx.strm "z_stream_s" "msg" = some (.ptr bid 0) →
      (∃ blk, s'.mem.blocks bid = some blk ∧ blk.kind = .global ∧ blk.perm = .ro) →
      (∀ b, (sx.mem.blocks b).isSome = true → b ≠ ctx.iw.stBid → b ≠ ctx.sb →
        s'.mem.blocks b = sx.mem.blocks b) → (IfTotals ctx sx.mem → IfTotals ctx s'.mem) →
      CString s'.mem (.ptr bid 0) → k.onBreak s' := by
    intro rvx sx s' bid hcx hmx hhx hlx _ _ hc' hin hrd hblk hfrx htf hcs
    obtain ⟨hlt, hinv'⟩ := hdr_bad_brk hstep he.ws hcx (by rw [hmx]; exact hinv2) hnt he.headC
      (by rw [hmx]; exact hho2) hfrx
      (fun a b => by have := hcons2 a b; omega) hc' hin hrd hblk (htf (hd_tot_of_eq hho2.2 hmx))
      ((hofr2.trans (HdOutFr.of_eq hmx)).ou he.ou (hlx.trans hag.2.2.2.2.2.2.1)) hcs
    refine hK.brk s' ?_ hinv'
    have : ifMeas ctx sx ≤ ifMeas ctx s2 := by
      rw [ifMeas_eq hcx hcx.state_at.hd_readNat_mode, ifMeas_eq hc2 hc2.state_at.hd_readNat_mode]
      simp only [ifMeasOf, hnt, Bool.false_eq_true, ↓reduceIte]
      unfold ifProg; omega
    omega
  show vcStmtListGen strict ctx.prog zlibPointerConfig contracts ctx.baseEnv (.int .i32) k s2
    (_ :: _ :: _ :: _ :: _ :: (headSetList ++ (ifInitBitsAnn :: .breakStmt :: rest)))
  -- item 5: header check
  refine if_seq1 (fun s' => s' = s2) (fun _ => rfl) (fun lbl => hrest lbl)
    (vc_if_bad (by decide) hc2 (hchk _ _ _ _ hc2)
      (fun s' bid hc' hin hrd hblk hf htf hcs => hbad rv2 s2 s' bid hc2 rfl rfl rfl rfl (Nat.le_refl _) hc'
        hin hrd hblk hf htf hcs) (fun _ => rfl)) ?_
  intro s' hs'; rw [hs']
  -- item 6: method check
  refine if_seq1 (fun s' => s' = s2) (fun _ => rfl) (fun lbl => hrest lbl)
    (vc_if_bad (by decide) hc2 (hmeth _ _ _ _ hc2)
      (fun s' bid hc' hin hrd hblk hf htf hcs => hbad rv2 s2 s' bid hc2 rfl rfl rfl rfl (Nat.le_refl _) hc'
        hin hrd hblk hf htf hcs) (fun _ => rfl)) ?_
  intro s' hs'; rw [hs']
  -- item 7: `DROPBITS(4)`
  refine if_seq1 (fun s' => IfCore ctx (hzR3 rv2) sf sv s' ∧ s'.mem = s2.mem ∧ s'.os = s2.os)
    (fun _ => rfl) (fun lbl => hrest lbl) ?_ ?_
  · unfold ifDropAnn ifDw0
    exact vc_dropbits_expr (ik := .i32) (nbv := BitVec.ofInt IntKind.i32.bits 4) hc2 (by omega)
      (by decide) (fun s0 K _ _ _ _ hK => by rcases s0; rw [vcExprR_lit_mk]; exact hK)
      (fun s' hc' hm ho => ⟨hc', hm, ho⟩)
  rintro s3 ⟨hc3, hm3, _⟩
  -- item 8: `len = BITS(4) + 8;`
  refine if_seq1 (fun s' => IfCore ctx (hzR4 rv2) sf sv s' ∧ s'.mem = s2.mem)
    (fun _ => rfl) (fun lbl => hrest lbl)
    (hlen _ _ _ _ _ hc3 (fun s' hc' hm _ => ⟨hc', hm.trans hm3⟩)) ?_
  rintro s4 ⟨hc4, hm4⟩
  have hL8 : 8 ≤ hzL rv2 := by unfold hzL; omega
  have hL16 : hzL rv2 < 2 ^ 32 := by unfold hzL; omega
  have e4 : 8 * (hzR4 rv2).have_ + (hzR4 rv2).bits ≤ 8 * rv2.have_ + rv2.bits := by
    show 8 * rv2.have_ + (rv2.bits - 4) ≤ _; omega
  -- item 9: window check
  refine if_seq1 (fun s' => s' = s4 ∧ (hzL rv2 ≤ 15 ∧
      (sf.wbits.toNat = 0 ∨ hzL rv2 ≤ sf.wbits.toNat)))
    (fun _ => rfl) (fun lbl => hrest lbl)
    (vc_if_bad (by decide) hc4 (hwin _ _ _ _ _ hc4 rfl hL16)
      (fun s' bid hc' hin hrd hblk hf htf hcs => hbad _ s4 s' bid hc4 hm4 rfl rfl rfl e4
        hc' hin hrd hblk hf htf hcs) (fun hP => ⟨rfl, hP⟩)) ?_
  rintro s5 ⟨rfl, hL15, hwbL⟩
  -- items 10..14
  refine vcStmtListGen_append (ss1 := headSetList) (fun _ => rfl) (fun lbl => hrest lbl)
    (J := fun s' => ∃ sf', IfCore ctx (hzR4 rv2) sf' sv s' ∧
      IfMsgOk ctx s'.mem ∧ IfHeadOk ctx s'.mem ∧ HdOutFr ctx s5.mem s'.mem ∧ HeadSetPost sf sf' (hzL rv2))
    (hset _ _ _ _ _ _ hc4 rfl hL8 hL15 hwbL (by rw [hm4]; exact hmsg2) (by rw [hm4]; exact hho2)
      (fun s' sf' hc' hm' ho' hf' hp => ⟨sf', hc', hm', ho', hf', hp⟩)) ?_
  rintro s6 ⟨sf6, hc6, hmsg6, hho6, hfr6, hp6⟩
  -- item 15: `INITBITS()`
  refine if_seq1 (fun s' => IfCore ctx { hzR4 rv2 with hold := 0, bits := 0 } sf6 sv s' ∧
      s'.mem = s6.mem) (fun _ => rfl) (fun lbl => hrest lbl) ?_ ?_
  · unfold ifInitBitsAnn ifDw0
    exact vc_initbits hc6 (fun s' hc' hm _ => ⟨hc', hm⟩)
  rintro s7 ⟨hc7, hm7⟩
  -- item 16: `break;`
  refine if_seq1 (fun _ => False) (fun _ => rfl) hrest ?_ (fun _ h => h.elim)
  rcases s7 with ⟨regs7, stk7, m7, os7⟩
  rw [vcStmtGen_breakStmt_mk]
  have h9 := hag.2.2.2.2.2.2.2.2
  have hmsg7 : IfMsgOk ctx m7 := by
    have : m7 = s6.mem := hm7
    rw [this]; exact hmsg6
  have hho7 : IfHeadOk ctx m7 := by
    have : m7 = s6.mem := hm7
    rw [this]; exact hho6
  obtain ⟨hlt, hinv'⟩ := head_final_brk (rv3 := hzR4 rv2)
    hstep he hc7 hmsg7 hho7 hp6 ⟨hL8, hL15⟩
    (by show 8 * rv2.have_ < _; omega) hag.2.2.2.2.2.2.1 hag.2.2.2.2.1 hag.1
    (fun a b => by have := hcons2 a b; show rv2.have_ < _; omega)
    (((hofr2.trans (HdOutFr.of_eq hm4)).trans hfr6).trans
      (HdOutFr.of_eq hm7))
  exact hK.brk _ (hn ▸ hlt) hinv'

end Zlib.Proof.InflateMain
