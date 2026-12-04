import Nghttp3.Proof.Init
import VCGen.AutoCore

namespace Nghttp3.Proof.Mem

open C99 Machine C99.Sem C99.Spec C99.Proof VCGen VCGen.Call Nghttp3.Spec Nghttp3.Mem

/-- `nghttp3_mem_default()` returns the address of the static `mem_default` block
without modifying any memory. -/
theorem default_body (prog : Prog)
    (lookup : (prog.fnStatics "nghttp3_mem_default" ++ prog.globalEnv).lookup "mem_default" =
      some (3, memTy)) :
    vcFn prog strict (SpecEnv.empty prog strict Libc.ExtStep) memTU_fn_nghttp3_mem_default
      (annotateCStmt {} memTU_fn_nghttp3_mem_default.body)
      (fun _ _ args => args = [])
      (fun m _ _ rv m' _ => rv = .ptr 3 0 ∧ ∀ b, m'.blocks b = m.blocks b) := by
  intro m os args _ _ hargs
  subst args
  dsimp only [memTU_fn_nghttp3_mem_default, annotateCStmt, annotateCStmtAux, annotateCStmtListAux,
    fnEntryState, fnEntryPost, List.length_nil, List.take_zero, List.zip, List.zipWith,
    List.reverse, List.reverseAux, List.map]
  vc_unfold
  vc_unfold
  rw [lookup]
  rfl

end Nghttp3.Proof.Mem
