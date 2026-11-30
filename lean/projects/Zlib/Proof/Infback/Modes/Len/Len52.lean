import Zlib.Proof.Infback.Modes.Len.Len51

/-!
# `Zlib.Proof.InfbackModesLen52` — the window copy loop `[67]`: AST
-/

namespace Zlib.Proof.Infback

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Infback Zlib.Proof Zlib.Proof.InfbackInit

set_option maxRecDepth 200000

/-- `do { *put++ = *from++; } while (--copy);` -/
def ibByteCopyA (Inv : SymState → Nat → SymState → Prop) (meas : SymState → Nat) : AnnStmt :=
  .doWhileLoop
    (.block [.expr (.assign .eq (.deref (.incDec .postInc (.var "put")))
      (.deref (.incDec .postInc (.var "from"))))])
    (.incDec .preDec (.var "copy")) Inv meas

def ibCopyBodyL (Inv2 : SymState → Nat → SymState → Prop) (meas2 : SymState → Nat) : List AnnStmt :=
  [ ibRoomAnn,
    .expr (.assign .eq (.var "copy") (.binary .sub (ibStF "wsize") (ibStF "offset"))),
    .ifStmt (.binary .lt (.var "copy") (.var "left"))
      (.block [.expr (.assign .eq (.var "from") (.binary .add (.var "put") (.var "copy"))),
               .expr (.assign .eq (.var "copy") (.binary .sub (.var "left") (.var "copy")))])
      (some (.block [.expr (.assign .eq (.var "from") (.binary .sub (.var "put") (ibStF "offset"))),
                     .expr (.assign .eq (.var "copy") (.var "left"))])),
    .ifStmt (.binary .gt (.var "copy") (ibStF "length"))
      (.expr (.assign .eq (.var "copy") (ibStF "length"))) none,
    .expr (.assign .subEq (ibStF "length") (.var "copy")),
    .expr (.assign .subEq (.var "left") (.var "copy")),
    ibByteCopyA Inv2 meas2 ]

def ibCopyLoopA (Inv : SymState → Nat → SymState → Prop) (meas : SymState → Nat)
    (Inv2 : SymState → Nat → SymState → Prop) (meas2 : SymState → Nat) : AnnStmt :=
  .doWhileLoop (.block (ibCopyBodyL Inv2 meas2)) (.binary .ne (ibStF "length") (.lit 0)) Inv meas

theorem ibSwitchList_len67 (Inv : SymState → Nat → SymState → Prop) (meas : SymState → Nat)
    (Inv2 : SymState → Nat → SymState → Prop) (meas2 : SymState → Nat) :
    ibSwitchList.drop 67 = (ibCopyLoopA Inv meas Inv2 meas2).erase :: .breakStmt :: ibSwitchList.drop 69 := rfl

end Zlib.Proof.Infback
