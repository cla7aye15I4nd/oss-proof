import Brotli.Proof.Inferred.BackwardReferences
import Brotli.Proof.Inferred.BackwardReferencesHq
import Brotli.Proof.Inferred.BitCost
import Brotli.Proof.Inferred.BitReader
import Brotli.Proof.Inferred.BlockSplitter
import Brotli.Proof.Inferred.BrotliBitStream
import Brotli.Proof.Inferred.DecStaticInit
import Brotli.Proof.Inferred.Decode
import Brotli.Proof.Inferred.Dictionary
import Brotli.Proof.Inferred.EncStaticInit
import Brotli.Proof.Inferred.Encode
import Brotli.Proof.Inferred.EncoderDict
import Brotli.Proof.Inferred.Histogram
import Brotli.Proof.Inferred.Huffman
import Brotli.Proof.Inferred.Memory
import Brotli.Proof.Inferred.Transform

/-!
# Brotli: bodies proved under an inferred footprint

One module per translation unit; see `SepLogic.PCM.AutoInfer` for how the specifications are
found and what they assume.
-/
