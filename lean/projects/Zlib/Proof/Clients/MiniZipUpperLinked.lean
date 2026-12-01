import Zlib.Proof.Clients.MiniZipOffset
open C99 Machine C99.Sem C99.Proof VCGen Zlib.MiniZip.unzip Zlib.Proof.Clients.MiniZipOffset
set_option maxRecDepth 100000

namespace Zlib.Proof.Clients.MiniZipUpper
open Zlib.Clients.MiniZipCommand
set_option maxHeartbeats 8000000
set_option cbv.maxSteps 2000000
private abbrev linkedProg := miniunz.program
private abbrev linkedTags := linkedProg.tags

private theorem linked_getter : linkedProg.fns "unzGetOffset64" = some sourceTU_fn_unzGetOffset64 := by
  change linkedProg.fns sourceTU_fn_unzGetOffset64.name = some sourceTU_fn_unzGetOffset64
  apply Zlib.Proof.Clients.Contrib.commandClientLookup (cmd := .miniunz) (tu := sourceTU)
  · exact .tail _ (.head _)
  · exact List.getElem_mem (l := sourceTU.items) (n := 148) (by decide)
private theorem linked_upper : linkedProg.fns "unzGetOffset" = some sourceTU_fn_unzGetOffset := by
  change linkedProg.fns sourceTU_fn_unzGetOffset.name = some sourceTU_fn_unzGetOffset
  apply Zlib.Proof.Clients.Contrib.commandClientLookup (cmd := .miniunz) (tu := sourceTU)
  · exact .tail _ (.head _)
  · exact List.getElem_mem (l := sourceTU.items) (n := 149) (by decide)
private theorem linked_global : (linkedProg.fnStatics "unzGetOffset" ++ linkedProg.globalEnv).lookup "unzGetOffset64" = none := by rfl
private theorem linked_enum : enumConst? linkedTags "unzGetOffset64" = none := by
  unfold linkedTags linkedProg Zlib.Clients.MiniZipCommand.program
  rw [Zlib.Proof.progOfTUs_tags, List.flatMap_append, Zlib.Proof.collectTagEnv_append]
  cbv
private theorem linked_proto : linkedProg.fnProtos "unzGetOffset64" = some (sourceTU_fn_unzGetOffset64.retTy, sourceTU_fn_unzGetOffset64.params.map (·.ty), false) := by
  unfold linkedProg Zlib.Clients.MiniZipCommand.program
  rw [Zlib.Proof.progOfTUs_fnProtos, List.flatMap_append]
  cbv

theorem linked_upper_nonnull {m : Mem} {os : OSState} {b : BlockId}
    {n pos ok count : BitVec IntKind.u64.bits} (userExt : ExtHandler)
    (hs : StructAt linkedTags m b 0 schema false (vals n pos ok))
    (hg : StructAt linkedTags m b 104 giSchema false (giVals count)) :
    WPTerm linkedProg Zlib.Spec.zlibPointerConfig (Zlib.Spec.zlibExt userExt)
      (fun rv _ _ => rv = expected n pos ok count)
      (callEntryState sourceTU_fn_unzGetOffset m os [.ptr b 0]) :=
  upper_callEntry _ _ linked_getter linked_upper linked_global linked_enum linked_proto hs hg

theorem linked_upper_null {m : Mem} {os : OSState} (userExt : ExtHandler) :
    WPTerm linkedProg Zlib.Spec.zlibPointerConfig (Zlib.Spec.zlibExt userExt)
      (fun rv _ _ => rv = .int .u64 0)
      (callEntryState sourceTU_fn_unzGetOffset m os [.null]) :=
  upper_null_callEntry _ _ linked_upper
end Zlib.Proof.Clients.MiniZipUpper
