import Libpsl.Code.src.«psl.c»
import Libpsl.External.Sort

/-! Small source-derived facts used when discharging the libpsl qsort callback
obligation. -/

namespace Libpsl.Proof.External

open C99 Machine C99.Sem Libpsl.External.Sort Libpsl.Psl

/-- The configured comparator is a real internal C definition with exactly
the callback ABI declared to `qsort`. -/
theorem suffixCompareArray_abi :
    pslTU_fn_suffix_compare_array.linkage = .static_ ∧
    pslTU_fn_suffix_compare_array.retTy.unqual = .int .i32 ∧
    pslTU_fn_suffix_compare_array.params.map (·.ty) =
      [.ptr (.const_ .void), .ptr (.const_ .void)] := by
  simp [pslTU_fn_suffix_compare_array, CTy.unqual]

/-- The context, vector and entry types in the public ownership predicate agree with
the source parameter types, including the comparator's argument qualifiers. -/
theorem ownership_types_match_source (tags : TypeEnv) :
    pslTU_fn_psl_free.params.map (·.ty) = [.ptr Libpsl.Contract.ctxTy] ∧
    pslTU_fn_vector_free.params.map (·.ty) = [.ptr (.ptr Libpsl.Contract.vectorTy)] ∧
    pslTU_fn_suffix_init.params.head?.map (·.ty) = some Libpsl.Contract.entryPtrTy ∧
    (fieldLayout? tags Libpsl.Contract.vectorTy "cmp").map Prod.snd = some
      (.fnPtr pslTU_fn_suffix_compare_array.retTy (pslTU_fn_suffix_compare_array.params.map (·.ty))) := by
  exact ⟨rfl, rfl, rfl, rfl⟩

/-- Permuting initialized element slices preserves byte initialization. -/
theorem initializedEntries_of_perm {before after : List (List MemByte)}
    (hinit : InitializedEntries before) (hperm : after.Perm before) :
    InitializedEntries after := by
  intro chunk hchunk byte hbyte
  exact hinit chunk ((hperm.mem_iff).1 hchunk) byte hbyte

/-- The qsort postcondition carries initialization through to every result
entry, so later pointer-field reads do not rely on an uninitialized-byte
interpretation. -/
theorem qsortPost_preserves_initialized {args : List Val} {m m' : Mem}
    {rv : Val} {os os' : OSState}
    (h : qsortPost args m rv m' os os') :
    ∃ a after, entries? a m' = some after ∧ InitializedEntries after := by
  rcases h with ⟨a, _, _, after, _, _, _, _, _, hinit, hafter, hperm, _⟩
  exact ⟨a, after, hafter, initializedEntries_of_perm hinit hperm⟩

end Libpsl.Proof.External
