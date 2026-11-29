import Zlib.Proof.InflateCore
import Zlib.Proof.InflateInit
import Zlib.Proof.LibzSafety
import Zlib.Proof.InfbackBundle

/-! Import-compatibility check: the inflate and inflateBack proof chains (and the top-level
`LibzSafety` assembly) can be imported together without clashing root-namespace declarations. -/
