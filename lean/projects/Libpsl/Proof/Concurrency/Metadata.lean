import Libpsl.Proof.Concurrency.Builtin

/-! The metadata accessors return the address of a static character array. -/

namespace Libpsl.Proof

open C99 Machine C99.Sem Libpsl.Psl

inductive MetadataString where
  | checksum | filename | distfile

def MetadataString.fn : MetadataString → FnDef
  | .checksum => pslTU_fn_psl_builtin_sha1sum
  | .filename => pslTU_fn_psl_builtin_filename
  | .distfile => pslTU_fn_psl_dist_filename

def MetadataString.global : MetadataString → String
  | .checksum => "_psl_sha1_checksum"
  | .filename => "_psl_filename"
  | .distfile => "_psl_dist_filename"

theorem metadata_memory_independent (api : MetadataString) {p : Prog} {cfg : PointerConfig}
    {ext : ExtHandler} {b : BlockId} {ty elem : CTy} {n : Option Nat}
    (found : p.fns api.fn.name = some api.fn)
    (bound : (p.fnStatics api.fn.name ++ p.globalEnv).lookup api.global = some (b, ty))
    (array : ty.unqual = .array elem n) (caller : Env) (os : OSState) :
    MemoryIndependentReturn p cfg ext (.ptr b 0)
      (.running (.expr (.ret (.rval (.fnPtr api.fn.name) (.fnPtr api.fn.retTy [] false))
        [.callFnF []]) .returnVal []) caller [] os (.stop api.fn.retTy)) := by
  apply MemoryIndependentReturn.call_no_parameters found
    (by cases api <;> rfl) (by cases api <;> rfl) (by cases api <;> rfl)
  have body : api.fn.body = .block [.returnStmt (some (.var api.global))] := by cases api <;> rfl
  have ret : api.fn.retTy = .ptr (.const_ (.int .i8)) := by cases api <;> rfl
  rw [body, ret]
  repeat' refine MemoryIndependentReturn.det_running (fun m => rfl) ?_
  let env := p.fnStatics api.fn.name ++ p.globalEnv
  let resultTy := CTy.ptr (.const_ (.int .i8))
  let k := Cont.blockEnd env [] (.callFrame caller [] resultTy
    (.block [.returnStmt (some (.var api.global))]) [] .returnVal (.stop resultTy))
  refine MemoryIndependentReturn.det_running (e' := env) (bs' := []) (os' := os) (k' := k)
    (c' := .expr (.ret (.rval (.ptr b 0) ty.decay) []) .returnVal []) (fun m => ?_) ?_
  · change Option.map _ (stepExprPure p cfg env m [] (.eval .rval (.var api.global) [])) = _
    unfold stepExprPure
    dsimp only [env]
    rw [bound]
    simp [readPlace, array, env, k, resultTy]
  repeat' refine MemoryIndependentReturn.det_running (fun m => rfl) ?_
  exact MemoryIndependentReturn.det_return (fun _ => rfl)

end Libpsl.Proof
