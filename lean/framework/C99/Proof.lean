import C99.Proof.GlobalBindings
import C99.Proof.Mem
import C99.Proof.CString
import C99.Proof.WP
import C99.Proof.Threads
import C99.Proof.EnumLookup
import C99.Proof.ReflectLinkage
import C99.Proof.LinkageLookup
import C99.Proof.LinkageIndex
import C99.Proof.LinkageOwners

/-!
# Lemmas about the C Semantics (`C99.Proof`)

What every proof engine builds on: memory and representation lemmas (`C99.Proof.Mem`) and the
terminating weakest precondition `WPTerm` with its step and loop rules (`C99.Proof.WP`).
Nothing here is trusted, and nothing here generates verification conditions; that is `VCGen`.
-/
