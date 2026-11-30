import Zlib.Proof.Infback.Modes.Table.Table21

/-!
# `Zlib.Proof.InfbackModesTable22` — annotated decode-loop body, the `here.val < 16` arm, and
`TableDecodeBodyW` from the repeat-arm obligation
-/

namespace Zlib.Proof.Infback

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Infback Zlib.Proof Zlib.Proof.InfbackInit

set_option maxRecDepth 200000

def hereBitsOf (ctx : IbCtx) (s : SymState) : Nat :=
  match Sem.readVal ctx.prog.tags s.mem ctx.hereBid 1 (.int .u8) with
  | some (.int _ b) => b.toNat
  | _ => 0

def copyRegOf (s : SymState) : Nat :=
  match s.regs.lookup "copy" with
  | some (.int .u32 bv, _) => bv.toNat
  | _ => 0

def haveFieldOf (ctx : IbCtx) (s : SymState) : Nat :=
  (readNatField? ctx.prog.tags s.mem (.ptr ctx.ibw.stBid 0) "inflate_state" "have").getD 0

def ibLensHaveA (rhs : CExpr) : AnnStmt :=
  .expr (.assign .eq (.index (.arrow (.var "state") "lens")
    (.incDec .postInc (.arrow (.var "state") "have"))) rhs)

def ibRepNeed (ctx : IbCtx) (strict : Bool) (k : Nat) : AnnStmt :=
  ibNeedAnn ctx strict (fun s => hereBitsOf ctx s + k)
    (.paren (.binary .add (.member (.var "here") "bits") (.lit k)))

def ibDropHere : AnnStmt := ibDropAnn (.member (.var "here") "bits")

def ibRepBad : AnnStmt :=
  .block [.expr (ibMsg "invalid bit length repeat"), .expr (ibSetMode "BAD"), .breakStmt]

def ibArm16 (ctx : IbCtx) (strict : Bool) : AnnStmt :=
  .block [ibRepNeed ctx strict 2, ibDropHere,
    .ifStmt (.binary .eq (.arrow (.var "state") "have") (.lit 0)) ibRepBad none,
    .expr (.assign .eq (.var "len") (.cast (.int .u32) (.paren (.index (.arrow (.var "state") "lens")
      (.binary .sub (.arrow (.var "state") "have") (.lit 1)))))),
    .expr (.assign .eq (.var "copy") (.binary .add (.lit 3) (ibBitsE (.lit 2)))),
    ibDropAnn (.lit 2)]

def ibArm1718 (ctx : IbCtx) (strict : Bool) (k base : Nat) : AnnStmt :=
  .block [ibRepNeed ctx strict k, ibDropHere,
    .expr (.assign .eq (.var "len") (.lit 0)),
    .expr (.assign .eq (.var "copy") (.binary .add (.lit base) (ibBitsE (.lit k)))),
    ibDropAnn (.lit k)]

def ibFillInv (ctx : IbCtx) (strict : Bool) (M N1 N2 H0 : Nat) (_s0 : SymState) (n : Nat) (s1 : SymState) : Prop :=
  ∃ rv sf sv c L, DecSt ctx strict M N1 N2 rv sf sv s1 ∧ rv.copy = .int .u32 (BitVec.ofNat 32 c) ∧
    rv.len = .int .u32 (BitVec.ofNat 32 L) ∧ L ≤ 15 ∧ sf.shave + c ≤ N1 + N2 ∧
    H0 < sf.shave + c ∧ (strict = true → n = c)

def ibRepTail : AnnStmt :=
  .ifStmt (.binary .gt (.binary .add (.arrow (.var "state") "have") (.var "copy"))
      (.binary .add (.arrow (.var "state") "nlen") (.arrow (.var "state") "ndist"))) ibRepBad none

def ibFillLoop (ctx : IbCtx) (strict : Bool) (M N1 N2 H0 : Nat) : AnnStmt :=
  .whileLoop (.incDec .postDec (.var "copy")) (ibLensHaveA (.cast (.int .u16) (.var "len")))
    (ibFillInv ctx strict M N1 N2 H0) copyRegOf

def ibArmElse (ctx : IbCtx) (strict : Bool) (M N1 N2 H0 : Nat) : AnnStmt :=
  .block [.ifStmt (.binary .eq (.member (.var "here") "val") (.lit 16)) (ibArm16 ctx strict)
      (some (.ifStmt (.binary .eq (.member (.var "here") "val") (.lit 17)) (ibArm1718 ctx strict 3 3)
        (some (ibArm1718 ctx strict 7 11)))),
    ibRepTail, ibFillLoop ctx strict M N1 N2 H0]

def ibArmLt16 : AnnStmt := .block [ibDropHere, ibLensHaveA (.member (.var "here") "val")]

def ibDecodeBodyAnn (ctx : IbCtx) (strict : Bool) (M N1 N2 H0 : Nat) : AnnStmt :=
  .block [ibHereFor ctx strict M N1 N2 H0,
    .ifStmt (.binary .lt (.member (.var "here") "val") (.lit 16)) ibArmLt16
      (some (ibArmElse ctx strict M N1 N2 H0))]

theorem ibDecodeBodyAnn_erase (ctx : IbCtx) (strict : Bool) (M N1 N2 H0 : Nat) :
    (ibDecodeBodyAnn ctx strict M N1 N2 H0).erase = ibDecodeBody := rfl

end Zlib.Proof.Infback
