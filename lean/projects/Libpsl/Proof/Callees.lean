import Libpsl.Proof.GetNextOffset
import Libpsl.Proof.GetReturnValue
import Libpsl.Proof.IsEOL
import Libpsl.Proof.IsMatch
import Libpsl.Proof.IsEndCharMatch
import Libpsl.Proof.IsMatchUnchecked
import Libpsl.Proof.GetMultibyteLength

/-! The offset decoder, cursor updates and predicates called by the lookup driver. -/

namespace Libpsl.Proof

open C99 Machine C99.Sem C99.Spec C99.Proof VCGen VCGen.Call Libpsl.Spec Libpsl.Lookup

/-- The specifications of the six callees in the VC environment. -/
structure LkSpecs {prog : Prog} (specs : SpecEnv prog strictPointerConfig libcExt) (bt : BlockId) :
    Prop where
  gno : ∃ sp, specs "GetNextOffset" = some sp ∧ SpecIs sp lookupTU_fn_GetNextOffset gnoPre gnoPost
  eol : ∃ sp, specs "IsEOL" = some sp ∧
    SpecIs sp lookupTU_fn_IsEOL isEOLPre (fun m _ rv m' => MemUnchanged m m' ∧ ∃ r, rv = .int .i32 r)
  ism : ∃ sp, specs "IsMatch" = some sp ∧ SpecIs sp lookupTU_fn_IsMatch (matchPre bt) matchPost
  np : ∃ sp, specs "NextPos" = some sp ∧ SpecIs sp lookupTU_fn_NextPos (nextPosPre bt) (nextPosPost bt)
  grv : ∃ sp, specs "GetReturnValue" = some sp ∧ SpecIs sp lookupTU_fn_GetReturnValue grvPre grvPost
  iecm : ∃ sp, specs "IsEndCharMatch" = some sp ∧
    SpecIs sp lookupTU_fn_IsEndCharMatch (matchPre bt) matchPost

/-- All six direct calls are backed by body proofs, including their two transitive callees. -/
theorem lookup_callees {prog : Prog} {bt : BlockId} (hP : ProgFacts prog bt) :
    ∃ specs : SpecEnv prog strictPointerConfig libcExt, LkSpecs specs bt := by
  let lengths : SpecEnv prog strictPointerConfig libcExt
    | "GetMultibyteLength" => some (gmlSpec hP)
    | _ => none
  have hLength : ∃ sp, lengths "GetMultibyteLength" = some sp ∧
      SpecIs sp lookupTU_fn_GetMultibyteLength (gmlPre bt)
        (fun m _ rv m' => MemUnchanged m m' ∧ ∃ r, rv = .int .i32 r) :=
    ⟨gmlSpec hP, rfl, mkPureSpec_is⟩
  let matchEnv : SpecEnv prog strictPointerConfig libcExt
    | "IsMatchUnchecked" => some (imuSpec hP hLength)
    | _ => none
  have hMatch : ∃ sp, matchEnv "IsMatchUnchecked" = some sp ∧
      SpecIs sp lookupTU_fn_IsMatchUnchecked (imuPre bt) (fun m _ rv m' => PureIntPost m rv m') :=
    ⟨imuSpec hP hLength, rfl, imuSpec_is hP hLength⟩
  let specs : SpecEnv prog strictPointerConfig libcExt
    | "GetNextOffset" => some (gnoSpec hP)
    | "IsEOL" => some (isEOLSpec hP)
    | "IsMatch" => some (isMatchSpec hP hMatch)
    | "NextPos" => some (npSpec hP hLength)
    | "GetReturnValue" => some (grvSpec hP)
    | "IsEndCharMatch" => some (isEndCharMatchSpec hP hMatch)
    | _ => none
  exact ⟨specs, ⟨_, rfl, gnoSpec_is hP⟩, ⟨_, rfl, mkPureSpec_is⟩,
    ⟨_, rfl, mkSpec_is⟩, ⟨_, rfl, npSpec_is hP hLength⟩, ⟨_, rfl, grvSpec_is hP⟩,
    ⟨_, rfl, mkSpec_is⟩⟩

end Libpsl.Proof
