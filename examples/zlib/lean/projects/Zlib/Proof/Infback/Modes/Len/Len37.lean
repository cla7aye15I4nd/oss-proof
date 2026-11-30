import Zlib.Proof.Infback.Modes.Len.Len36

/-!
# `Zlib.Proof.InfbackModesLen37` — `LEN` tail, segment 1 ASTs (length extra bits)
-/

namespace Zlib.Proof.Infback

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Infback Zlib.Proof Zlib.Proof.InfbackInit

set_option maxRecDepth 200000

def ibStExtraE : CExpr := .arrow (.var "state") "extra"

/-- `state->extra = (unsigned)(here.op) & 15;` -/
def ibLenExtraA : AnnStmt :=
  .expr (.assign .eq ibStExtraE
    (.binary .bitAnd (.cast (.int .u32) (.paren (.member (.var "here") "op"))) (.lit 15)))

/-- `if (state->extra != 0) { NEEDBITS(state->extra); state->length += BITS(state->extra);
DROPBITS(state->extra); }` -/
def ibLenExtraIfA (ctx : IbCtx) (strict : Bool) (nFn : SymState → Nat) : AnnStmt :=
  .ifStmt (.binary .ne ibStExtraE (.lit 0))
    (.block [ibNeedAnn ctx strict nFn ibStExtraE,
      .expr (.assign .addEq (.arrow (.var "state") "length") (ibBitsE ibStExtraE)),
      ibDropAnn ibStExtraE])
    none

theorem ibSwitchList_len57 (ctx : IbCtx) (strict : Bool) (nFn : SymState → Nat) :
    ibSwitchList.drop 57 =
      ibLenExtraA.erase :: (ibLenExtraIfA ctx strict nFn).erase :: ibSwitchList.drop 59 := rfl

end Zlib.Proof.Infback
