import C99.ContractSafety
import Zstd

namespace Zstd.Spec
open C99 Machine C99.Sem C99.Spec

def strict : PointerConfig :=
  { allowAddZeroAny := false, allowNullDiffNull := false, allowUndefUIntRead := false }

/-- Every contract written on the currently translated units. -/
def Goal.safety : Prop :=
  StatelessSafety Zstd.contractedFiles Zstd.allContracts strict Libc.ExtStep

/-- The version number, version string, determinism setting and error classification. -/
def Goal.commonQueries : Prop :=
  StatelessSafety Zstd.contractedFiles
    [Common.ZSTD_versionNumber_contract, Common.ZSTD_versionString_contract,
     Common.ZSTD_isDeterministicBuild_contract, Common.ZSTD_isError_contract] strict Libc.ExtStep

end Zstd.Spec
