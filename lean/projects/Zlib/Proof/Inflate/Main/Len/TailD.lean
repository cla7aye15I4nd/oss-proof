import Zlib.Proof.Inflate.Main.Len.TailC

/-!
# `Zlib.Proof.InflateMainLenTailD` — LEN items 135..142 (after the second-level `if`)

`ln_len_post`: `DROPBITS(here.bits); state->back += here.bits; state->length = (unsigned)here.val;`
the LIT / end-of-block (TYPE) / invalid-code (BAD) exits, `state->extra = (unsigned)(here.op) & 15;
state->mode = LENEXT;` and the LENEXT continuation (port of `Dx.dx_dist_tail`).
-/

namespace Zlib.Proof.InflateMain.Len

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Inflate Zlib.Proof Zlib.Proof.InfbackInit
open Zlib.Proof.InflateMain Zlib.Proof.InflateMain.Tbl Zlib.Proof.InflateMain.Dx
open Zlib.Proof.Infback (infStatePtrTy CodeVal)

set_option maxRecDepth 200000

def lnLengthSet : AnnStmt :=
  .expr (.assign .eq (.arrow (.var "state") "length") (.cast (.int .u32) (.member (.var "here") "val")))
def lnModeSet (nm : String) : AnnStmt := .expr (.assign .eq (.arrow (.var "state") "mode") (.var nm))
def lnLitIf : AnnStmt := .ifStmt lnOp0Cond (.block [lnModeSet "LIT", .breakStmt]) none
def lnBackM1 : AnnStmt := .expr (.assign .eq (.arrow (.var "state") "back") (.unary .neg (.lit 1)))
def lnEobIf : AnnStmt :=
  .ifStmt (.binary .bitAnd (.member (.var "here") "op") (.lit 32))
    (.block [lnBackM1, lnModeSet "TYPE", .breakStmt]) none
def lnBadIf : AnnStmt :=
  .ifStmt (.binary .bitAnd (.member (.var "here") "op") (.lit 64)) (ifBadBlock "invalid literal/length code") none

def lnPostList (R : List AnnStmt) : List AnnStmt :=
  tlDropHere :: dxBackHere :: lnLengthSet :: lnLitIf :: lnEobIf :: lnBadIf :: dxExtraSet ::
    lnModeSet "LENEXT" :: R

theorem ln_erase_post {R : List AnnStmt} (hR : AnnStmt.eraseList R = ifSwitchList.drop 143) :
    AnnStmt.eraseList (lnPostList R) = ifSwitchList.drop 135 := by
  unfold lnPostList
  simp only [AnnStmt.eraseList_cons, hR]
  rfl

/-- The shared head from a core state reached from the head `hh` by changes of `state`, `here`,
`last` only (port of the closing step of `Dx.dx_dist_tail`). -/
theorem ln_mk_head {ctx : IfCtx} {rv rvX : IfRegs} {sf sfX : IfFields} {sv svX : IfStkVals}
    {s s8 : SymState}
    (hh : IfHead ctx rv sf sv s) (hmr : 16197 ≤ sf.mode.toNat ∧ sf.mode.toNat ≤ 16205)
    (hc8 : IfCore ctx rvX sfX svX s8)
    (hinv8 : InflateStateInv ctx.prog.tags ctx.gEnv s8.mem ctx.strm ctx.iw)
    (hmr' : 16181 ≤ sfX.mode.toNat ∧ sfX.mode.toNat ≤ 16209 ∧ sfX.mode.toNat ≠ 16185)
    (hret' : sfX.mode.toNat ≠ M_BAD → rvX.ret = .int .i32 0)
    (hout : rvX.out = rv.out) (hlft : rvX.left = rv.left) (hhv : rvX.have_ ≤ rv.have_)
    (hhead : sfX.head = sf.head) (hws : sfX.wsize = sf.wsize)
    (hfrB8 : ∀ b, b ≠ ctx.iw.stBid → b ≠ ctx.hereBid → b ≠ ctx.lastBid → s8.mem.blocks b = s.mem.blocks b) :
    IfHead ctx rvX sfX svX s8 := by
  have hc := hh.core
  have hsbne : ∀ b, (ctx.mIn.blocks b).isSome = true → b ≠ ctx.hereBid ∧ b ≠ ctx.lastBid := fun b hb =>
    ⟨fun he => (by subst he; rw [ctx.hstk_abs.1] at hb; cases hb),
     fun he => (by subst he; rw [ctx.hstk_abs.2.1] at hb; cases hb)⟩
  have hsb_in : (ctx.mIn.blocks ctx.sb).isSome = true := by
    obtain ⟨_, _, sblk, hinj, hsb, _⟩ := ctx.htc0; cases hinj; rw [hsb]; rfl
  have hsb8 : s8.mem.blocks ctx.sb = s.mem.blocks ctx.sb :=
    hfrB8 _ (fun e => ctx.sb_ne_st e) (hsbne _ hsb_in).1 (hsbne _ hsb_in).2
  have hg8 : ∀ b blk, s.mem.blocks b = some blk → blk.kind = .global → s8.mem.blocks b = s.mem.blocks b :=
    (fun b blk hb hk => by
      by_cases hp : blk.perm = .ro
      · have hs := dx_glob_safe hc hb hk hp
        exact hfrB8 b (hc.glob_ne_st hb hk) hs.1 hs.2.1
      · exact hfrB8 b (hc.glob_ne_st hb hk) (fun e => by
            subst e
            obtain ⟨_, ⟨⟨hblk', hhb, _, _, _, hkind, _⟩, _⟩, _⟩ := hc.stk_at
            rw [hhb] at hb; cases hb; rw [hkind] at hk; cases hk)
          (fun e => by
            subst e
            obtain ⟨_, _, ⟨⟨lblk, hlb, _, _, _, lkind, _⟩, _⟩⟩ := hc.stk_at
            rw [hlb] at hb; cases hb; rw [lkind] at hk; cases hk))
  have hmsg8 : IfMsgOk ctx s8.mem := IfMsgOk.of_pres hh.msg hsb8 hg8
  exact tl_head_mk2 hh hmr hc8 hinv8 hmsg8 hmr' hret' hout hhv hhead hws
    (fun b h1 _ h3 => hfrB8 b h1 (hsbne b h3).1 (hsbne b h3).2) (hh.lf.2.2.of_sb_eq hsb8) hlft
    (tl_mc_of_pres hh hsb8 hg8)

theorem ln_meas_lt {m m' l h b h' b' : Nat} (hm : 16199 ≤ m ∧ m ≤ 16205)
    (hm' : ifTerminal m' = false) (hr' : ifRank m' ≤ 3)
    (hp : 8 * h' + b' < 8 * h + b) : ifMeasOf m' l h' b' < ifMeasOf m l h b := by
  have ht : ifTerminal m = false := by
    show (decide (16208 ≤ m) || decide (m < 16180)) = false; simp; omega
  have hr : ifRank m = 3 := by
    show (if m = 16206 ∨ m = 16207 then 0 else if m = 16191 ∨ m = 16192 then 1
      else if m = 16194 ∨ m = 16195 then 2 else 3) = 3
    have n1 : ¬(m = 16206 ∨ m = 16207) := by omega
    have n2 : ¬(m = 16191 ∨ m = 16192) := by omega
    have n3 : ¬(m = 16194 ∨ m = 16195) := by omega
    simp only [n1, n2, n3, ↓reduceIte]
  unfold ifMeasOf
  rw [ht, hm', hr]
  simp only [Bool.false_eq_true, ↓reduceIte]
  unfold ifProg
  omega

end Zlib.Proof.InflateMain.Len
