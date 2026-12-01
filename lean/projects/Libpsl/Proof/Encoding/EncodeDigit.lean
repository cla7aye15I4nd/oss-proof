import Libpsl.Proof.Spec

/-!
# Punycode digit encoding

The serial proof starts at the body generated from `psl.c`'s `encode_digit`.
This first lemma discharges its VC for every well-typed `punycode_uint` input;
the result is memory-free and returns normally.
-/

namespace Libpsl.Proof.Encoding

open C99 Machine C99.Sem C99.Spec C99.Proof VCGen Libpsl.Spec Libpsl.Proof Libpsl.Psl

/-- `encode_digit`'s actual translated body is safe for every typed input. -/
theorem encodeDigit_vcFn (prog : Prog) :
    vcFn prog strictPointerConfig (noSpecs prog) pslTU_fn_encode_digit
      (annotateCStmt {} pslTU_fn_encode_digit.body)
      (fun _ _ _ => True)
      (fun m os _ rv m' os' => m' = m ∧ os' = os ∧ ∃ r, rv = .int .i8 r) := by
  intro m os args htyped hlen _
  cases args with
  | nil => simp [pslTU_fn_encode_digit] at hlen
  | cons d rest =>
    cases rest with
    | cons d2 rest => simp [pslTU_fn_encode_digit] at hlen
    | nil =>
      have hd := htyped
        (⟨"d", .typedef "punycode_uint" (.int .u32)⟩, d)
        (by simp [pslTU_fn_encode_digit])
      simp only [ValScalarTyped, CTy.unqual] at hd
      obtain ⟨dv, rfl⟩ := hd
      dsimp only [pslTU_fn_encode_digit, annotateCStmt, annotateCStmtAux,
        annotateCStmtListAux, fnEntryState, fnEntryPost, List.length_cons,
        List.length_nil, List.take_succ_cons, List.take_zero, List.zip,
        List.zipWith, List.reverse, List.reverseAux, List.map]
      vc_unfold
      vc_unfold
      vc_unfold
      vc_unfold
      vc_unfold
      vc_unfold
      vc_unfold
      vc_unfold
      vc_unfold
      vc_unfold
      vc_unfold
      vc_unfold
      all_goals
        split
        · constructor
          · decide
          · exact ⟨_, rfl⟩
        · constructor
          · decide
          · exact ⟨_, rfl⟩

end Libpsl.Proof.Encoding
