import Zlib.Safety

/-!
# `Zlib.Proof.InfbackCallbacksIn` — names used by the `inflateBack` proof for the shared callback
assumption (`Zlib.Spec.SafeUserCallbacks`) and the per-call premise of `Goal.libz_safety`

`SafeUserCallbacksIn`, `IbCbPre` and `ContractSafeCbLocal` are abbreviations of the `Safety.lean`
definitions (no parallel copy).
-/

namespace Zlib.Proof.Infback

open C99 Machine C99.Sem Zlib.Spec

abbrev SafeUserCallbacksIn (tags : TypeEnv) (m0 : Mem) (v : ClientView)
    (owned userWrite userIn : BlockSet) (userExt : ExtHandler) : Prop :=
  SafeUserCallbacks tags m0 v owned userWrite userIn userExt

/-- The per-call callback premise of `Goal.libz_safety` (its `ContractSafeCb` argument). -/
abbrev IbCbPre (prog : Prog) (m0 : Mem) (userWrite userIn : BlockSet) (userExt : ExtHandler)
    (v : ClientView) (owned : BlockSet) (m : Mem) (args : List Val) : Prop :=
  DisjointSets owned userWrite ∧ DisjointSets userIn userWrite ∧
  SafeUserCallbacks prog.tags m0 v owned userWrite userIn userExt ∧
  (∀ sp b, args[0]? = some sp →
    PtrBlock ((readField? prog.tags m sp "z_stream_s" "next_in").getD .null) = some b → ¬ userWrite b)

abbrev ContractSafeCbLocal (cb : ClientView → BlockSet → Mem → List Val → Prop)
    (prog : Prog) (gEnv : Env) (ext : ExtHandler)
    (Inv : ClientView → BlockSet → Mem → OSState → Prop)
    (userWrite : BlockSet) (c : FnContract ClientView) : Prop :=
  ContractSafeCb cb prog gEnv ext Inv userWrite c

end Zlib.Proof.Infback
