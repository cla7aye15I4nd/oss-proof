import Zlib

namespace Zlib.Proof

open C99 C99.Sem

set_option maxRecDepth 20000 in
set_option maxHeartbeats 800000 in
/-- All file-local functions in the pinned zlib sources have unambiguous names. -/
theorem zlib_fnScopes : fnScopes Zlib.allFiles = none := by rfl

theorem zlib_linkTUs : linkTUs Zlib.allFiles = Zlib.allFiles := by
  simp [linkTUs, zlib_fnScopes]

theorem prog0_globalFnScope (name : String) : (progOfTUs Zlib.allFiles).globalFnScope name = [] := by
  simp [progOfTUs, progOfScopedTUs, zlib_fnScopes]

theorem prog0_fnStatics (name : String) : (progOfTUs Zlib.allFiles).fnStatics name = [] := by
  simp [progOfTUs, progOfScopedTUs, zlib_fnScopes]

end Zlib.Proof
