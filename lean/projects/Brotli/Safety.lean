import C99.ContractSafety
import Brotli

namespace Brotli.Spec
open C99 Machine C99.Sem C99.Spec

def strict : PointerConfig :=
  { allowAddZeroAny := false, allowNullDiffNull := false, allowUndefUIntRead := false }

/-- Each of the four context modes uses two byte-indexed slices of the embedded table.
Their bitwise OR selects one of the 64 literal contexts. -/
def Goal.contextLookup : Prop :=
  ∃ values : Array Int,
    Context.contextTU_global__kBrotliContextLookupTable.init? = some (.intSeq .dec values) ∧
    values.size = 2048 ∧ ∀ (mode : Fin 4) (previous second : Fin 256),
      ∃ a b : Nat, values[mode.val * 512 + previous.val]? = some (a : Int) ∧
        values[mode.val * 512 + 256 + second.val]? = some (b : Int) ∧ (a ||| b) < 64

/-- Contracts on the default allocators and decoder initialization. -/
def Goal.calls : Prop :=
  StatelessSafety Brotli.contractedFiles Brotli.allContracts strict Libc.ExtStep true

def Goal.safety : Prop := Goal.calls ∧ Goal.contextLookup

end Brotli.Spec
