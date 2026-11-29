import Zlib.Spec.Safety

/-!
# `Zlib.Proof.InfbackCallbacks` — (retired) the former global callback hypothesis `hcb`

The `inflateBack` proof now uses only the per-call premise of `Goal.libz_safety`
(`IbCbPre`, `InfbackCallbacksIn`). The lemma `safeUserCallbacks_of_hcb` documented the strength of
the old global assumption and was removed with it.
-/
