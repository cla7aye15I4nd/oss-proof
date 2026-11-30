import Zlib.Proof.Infback.Modes.Len.Len12

/-!
# `Zlib.Proof.InfbackModesLen13` — AST of `LEN` `[51]` (second-level lookup) with a
parametric loop annotation
-/

namespace Zlib.Proof.Infback

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Infback Zlib.Proof Zlib.Proof.InfbackInit

set_option maxRecDepth 200000

def ibLenSubCond : CExpr :=
  .logAnd (.member (.var "here") "op")
    (.binary .eq (.paren (.binary .bitAnd (.member (.var "here") "op") (.lit 240 .i32 .none .hex)))
      (.lit 0))

def ibSubHereAssign : AnnStmt :=
  .expr (.assign .eq (.var "here") (.index (.arrow (.var "state") "lencode")
    (.binary .add (.member (.var "last") "val")
      (.paren (.binary .shr
        (ibBitsE (.paren (.binary .add (.member (.var "last") "bits") (.member (.var "last") "op"))))
        (.member (.var "last") "bits"))))))

def ibSubBreak : AnnStmt :=
  .ifStmt (.binary .le (.cast (.int .u32)
      (.paren (.binary .add (.member (.var "last") "bits") (.member (.var "here") "bits")))) (.var "bits"))
    .breakStmt none

def ibLenSubA (Inv : SymState → Nat → SymState → Prop) (meas : SymState → Nat) : AnnStmt :=
  .ifStmt ibLenSubCond
    (.block [.expr (.assign .eq (.var "last") (.var "here")),
      .forLoop none none none (.block [ibSubHereAssign, ibSubBreak, ibPullByteAnn]) Inv meas,
      ibDropAnn (.member (.var "last") "bits")]) none

theorem ibSwitchList_len51 (Inv : SymState → Nat → SymState → Prop) (meas : SymState → Nat) :
    ibSwitchList.drop 51 = (ibLenSubA Inv meas).erase :: ibSwitchList.drop 52 := rfl

end Zlib.Proof.Infback
