import SepLogic.PCM.AutoPCM

/-!
# A Callee Without a Specification (`SepLogic.PCM.Handed`)

`PCMFnSpec.handed paramTys variadic retTy P` is what a caller assumes of a callee that has no
specification of its own: its type, a precondition `P` that the caller hands over at the
arguments of the call, and a canonical result.

`P : G → List Val → PProp` is a parameter of the caller's specification and theorem. The
theorem takes `hcv : ∀ i, PCMFnValid prog cfg ext i "<callee>" (PCMFnSpec.handed … P)` and the
caller's precondition owns `P g [arguments]` for each call, next to the caller's own cells; the
call step (`pcm_call_step`) takes that atom as it takes any other. The theorem so holds for
every specification of the callee with precondition `P` whose postcondition says at least that
the result is canonical, and it says which cells the caller touches itself.
-/

namespace SepLogic.PCM

open Machine C99

/-- The specification a caller assumes of a callee it hands the precondition `P` to. -/
def PCMFnSpec.handed (paramTys : List CTy) (variadic : Bool) (retTy : CTy) {G : Type}
    (P : G → List Val → PProp) : PCMFnSpec where
  paramTys := paramTys
  variadic := variadic
  retTy := retTy
  ghost := G
  pre := P
  post := fun _ _ rv => ⌜PCMRetCanon retTy rv⌝

end SepLogic.PCM
