import Libidn2.Proof.Inferred2.GlBasenameLgpl
import Libidn2.Proof.Inferred2.GlGetline
import Libidn2.Proof.Inferred2.GlStriconveh
import Libidn2.Proof.Inferred2.GlUnictypeBidiOf
import Libidn2.Proof.Inferred2.GlUnictypeScripts
import Libidn2.Proof.Inferred2.GlVersionEtc
import Libidn2.Proof.Inferred2.LibLookup
import Libidn2.Proof.Inferred2.LibPunycode
import Libidn2.Proof.Inferred2.LibTables

/-!
# Libidn2: bodies that call functions

One module per translation unit: functions without a loop that call other functions. See
`SepLogic.PCM.AutoInfer` for what the theorems assume of the callees: the specification
inferred for the callee in `Libidn2/Proof/Inferred/`, or a precondition the callee is handed.
-/
