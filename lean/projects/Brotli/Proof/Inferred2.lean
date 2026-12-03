import Brotli.Proof.Inferred2.BackwardReferences
import Brotli.Proof.Inferred2.BackwardReferencesHq
import Brotli.Proof.Inferred2.BitReader
import Brotli.Proof.Inferred2.BlockSplitter
import Brotli.Proof.Inferred2.BrotliBitStream
import Brotli.Proof.Inferred2.CompoundDictionary
import Brotli.Proof.Inferred2.CompressFragment
import Brotli.Proof.Inferred2.CompressFragmentTwoPass
import Brotli.Proof.Inferred2.Decode
import Brotli.Proof.Inferred2.Encode
import Brotli.Proof.Inferred2.EncoderDict
import Brotli.Proof.Inferred2.LiteralCost
import Brotli.Proof.Inferred2.StaticDict

/-!
# Brotli: bodies that call functions

One module per translation unit: functions without a loop that call other functions. See
`SepLogic.PCM.AutoInfer` for what the theorems assume of the callees: the specification
inferred for the callee in `Brotli/Proof/Inferred/`, or a precondition the callee is handed.
-/
