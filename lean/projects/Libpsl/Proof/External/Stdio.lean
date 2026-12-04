import Libpsl.External.Stdio
import C99.Proof
import Libpsl.Code.src.«psl.c»

/-! Proofs derived from the fixed stdio boundary relations. -/

namespace Libpsl.External.Stdio

open C99 Machine C99.Spec

/-- The component's frame law turns an unchanged `FILE` block into a preserved
capability, independent of the rest of memory. -/
theorem token_frame_of_block_eq {ext : ExtHandler} {streamValid : OpenStream}
    (hc : StdioContracts ext streamValid)
    {m m' : Mem} {b : BlockId} (hblocks : m.blocks b = m'.blocks b)
    (hh : streamValid m b) : streamValid m' b :=
  (hc.tokenFrame hblocks).mp hh

theorem model_contracts (streamValid : OpenStream) (hframe : TokenFrame streamValid)
    (hlive : ∀ m b, streamValid m b → ∃ blk, m.blocks b = some blk ∧ blk.kind = .heap) :
    StdioContracts (model streamValid) streamValid := by
  constructor
  · exact hframe
  · exact hlive
  · intro args m os out; rfl
  · intro args m os out; rfl
  · intro args m os out; rfl
  · intro args m os out; rfl
  · intro args m os out; rfl
  · intro args m os out; rfl

/-- The `fopen` failure outcome used by `psl_load_file`'s false branch leaves
memory and errno unchanged and produces a null `fp`. The source then skips both
`psl_load_fp` and `fclose`. -/
theorem fopen_null_failure_branch {ext : ExtHandler} {streamValid : OpenStream}
    (hc : StdioContracts ext streamValid)
    {path mode : Val} {m : Mem} {os : OSState}
    (hp : C99.Spec.CString m path) (hm : C99.Spec.CString m mode) :
    ext "fopen" [path, mode] m os (.ok .null m os) := by
  apply (hc.fopen _ _ _ _).mpr
  exact Step.fopen_fail path mode m m os hp hm (Or.inl rfl)

/-- A real failed `fopen` may update the modeled errno cell. This is the
failure transition used for the `psl_load_file` null branch; its memory result
is threaded to the function return while no `psl_load_fp` or `fclose` call is
made. -/
theorem fopen_failure_effect {ext : ExtHandler} {streamValid : OpenStream}
    (hc : StdioContracts ext streamValid)
    {path mode : Val} {m m' : Mem} {os : OSState}
    (hp : C99.Spec.CString m path) (hm : C99.Spec.CString m mode)
    (he : ErrnoEffect m m' os) :
    ext "fopen" [path, mode] m os (.ok .null m' os) := by
  apply (hc.fopen _ _ _ _).mpr
  exact Step.fopen_fail path mode m m' os hp hm he

/-- Eliminate a successful nonnull stdio transition only after exposing its
source name and argument list. Generalizing those indices lets Lean discharge
the other ABI operations by their actual tags; the returned capability is
exactly the token consumed by `psl_load_fp`. -/
theorem fopen_step_token {streamValid : OpenStream} {fn : String} {args : List Val}
    {path mode : Val} {m m' : Mem} {os os' : OSState} {b : BlockId} {rv : Val}
    (hstep : Step streamValid fn args m os rv m' os')
    (hret : rv = .ptr b 0) (hfn : fn = "fopen") (hargs : args = [path, mode]) :
    streamValid m' b := by
  induction hstep with
  | fopen_ok _ _ _ _ _ _ _ b' _ ht =>
      have hb : b' = b := by injection hret
      subst b'
      exact ht
  | _ => simp_all

/-- A null result from the fopen symbol is exactly the failure transition:
errno may be changed in memory, while the OS token and unrelated blocks are
framed by `ErrnoEffect`. -/
theorem fopen_null_step_effect {streamValid : OpenStream} {fn : String} {args : List Val}
    {path mode : Val} {m m' : Mem} {os os' : OSState} {rv : Val}
    (hstep : Step streamValid fn args m os rv m' os')
    (hret : rv = .null) (hfn : fn = "fopen") (hargs : args = [path, mode]) :
    os' = os ∧ ErrnoEffect m m' os := by
  induction hstep with
  | fopen_fail _ _ _ _ _ _ _ he => exact ⟨rfl, he⟩
  | _ => simp_all

theorem errnoEffect_frame {m m' : Mem} {os : OSState}
    (he : ErrnoEffect m m' os) :
    m'.nextBlock = m.nextBlock ∧
      ∀ b, b ≠ os.errnoBlk → m'.blocks b = m.blocks b := by
  rcases he with rfl | ⟨e, _, _, hwrite⟩
  · exact ⟨rfl, fun _ _ => rfl⟩
  · unfold Libc.writeErrno at hwrite
    exact ⟨C99.Proof.writeBytes_nextBlock hwrite,
      fun b hne => C99.Proof.writeBytes_blocks_ne hwrite hne⟩

theorem cstring_of_pointed_block_eq {m m' : Mem} {p : Val} {b : BlockId} {off : Int64} {origin : Option PtrOrigin}
    (hcs : CString m p) (hp : p = .ptr b off origin)
    (hblocks : m'.blocks b = m.blocks b) : CString m' p := by
  rcases hcs with ⟨b', off, len, parent, rfl, hstr, hbound⟩
  have hb : b' = b := by injection hp
  subst b'
  refine ⟨b, off, len, parent, rfl, ?_, hbound⟩
  unfold Mem.strlenAt at hstr ⊢
  rw [hblocks]
  exact hstr

/-- Handler-parametric form of `fopen_step_token`: a nonnull successful result
from the external symbol immediately establishes the public stream handle
precondition in the resulting memory. -/
theorem fopen_success_token {ext : ExtHandler} {streamValid : OpenStream}
    (hc : StdioContracts ext streamValid)
    {path mode : Val} {m m' : Mem} {os : OSState} {b : BlockId}
    (hout : ext "fopen" [path, mode] m os (.ok (.ptr b 0) m' os)) :
    streamValid m' b := by
  apply fopen_step_token (hret := rfl) (hfn := rfl) (hargs := rfl)
  exact (hc.fopen _ _ _ _).mp hout

/-- The token from `fopen` is exactly the public `stream_valid(fp)` fact used
at the immediate `psl_load_fp(fp)` call when the API view is tied to the same
external token interpretation. -/
theorem fopen_success_stream_valid {ext : ExtHandler} {streamValid : OpenStream}
    (hc : StdioContracts ext streamValid) (view : Libpsl.Contract.ApiView)
    (hview : view.openStreams = streamValid)
    {path mode : Val} {m m' : Mem} {os : OSState} {b : BlockId}
    (hout : ext "fopen" [path, mode] m os (.ok (.ptr b 0) m' os)) :
    Libpsl.Contract.streamValid view m' (.ptr b 0) := by
  refine ⟨b, rfl, ?_⟩
  rw [hview]
  exact fopen_success_token hc hout

/-- Existing stream capabilities survive allocation of a distinct stack or
heap block. The allocator's monotone block IDs ensure the selected stream
block is not overwritten. -/
theorem token_survives_alloc {streamValid : OpenStream}
    (hframe : TokenFrame streamValid)
    (m : Mem) (sz al : Nat) (p : Perm) (k : AllocKind) (base : UInt64)
    (init : Nat → MemByte) (hsz : sz < ptrDiffLimit) (hal : 0 < al)
    (hba : base.toNat % al = 0) {b : BlockId}
    (hne : b ≠ m.nextBlock) (hh : streamValid m b) :
    streamValid (m.alloc sz al p k base init hsz hal hba).2 b := by
  exact (hframe (C99.Proof.alloc_blocks_ne m sz al p k base init hsz hal hba hne)).mpr hh

/-- A byte write into a distinct block leaves the token-bearing block and its
capability intact. -/
theorem token_survives_writeBytes {streamValid : OpenStream}
    (hframe : TokenFrame streamValid)
    {m m' : Mem} {dst b : BlockId} {off : Int64} {bytes : List MemByte}
    (hwrite : m.writeBytes dst off bytes = some m') (hne : b ≠ dst)
    (hh : streamValid m b) : streamValid m' b := by
  apply (hframe (C99.Proof.writeBytes_blocks_ne hwrite hne)).mpr
  exact hh

/-- Releasing a distinct heap object preserves the stream block and token. -/
theorem token_survives_free {streamValid : OpenStream}
    (hframe : TokenFrame streamValid) {m m' : Mem} {dst b : BlockId}
    (hfree : m.free dst = some m') (hne : b ≠ dst)
    (hh : streamValid m b) : streamValid m' b := by
  have hblocks : m'.blocks b = m.blocks b := by
    unfold Mem.free at hfree
    split at hfree
    · split at hfree
      · cases hfree
        simp [hne]
      · cases hfree
    · cases hfree
  exact (hframe hblocks.symm).mp hh

/-- Leaving a C stack frame preserves every stream token whose block is not a
member of the frame's local allocation list. -/
theorem token_survives_freeStack {streamValid : OpenStream}
    (hframe : TokenFrame streamValid) (m : Mem) (bids : List BlockId)
    {b : BlockId} (hnot : b ∉ bids) (hh : streamValid m b) :
    streamValid (m.freeStack bids) b := by
  exact (hframe (C99.Proof.freeStack_blocks_not_mem m bids hnot)).mpr hh

/-- The argument to `psl_load_file` is assigned from `fopen(fname, "rb")` in
the actual translated source, with the loader and close calls only in the
nonnull branch. -/
def loadFileStmts : List CStmt :=
  match Libpsl.Psl.pslTU_fn_psl_load_file.body with
  | .block ss => ss
  | _ => []

def loadFileFopenCondition : CExpr :=
  CExpr.paren (CExpr.assign .eq (.var "fp")
    (.call (.var "fopen") [.var "fname", .strLit "rb"]))

def loadFileFopenBody : CStmt :=
  .block [
    .expr (.assign .eq (.var "psl") (.call (.var "psl_load_fp") [.var "fp"])),
    .expr (.call (.var "fclose") [.var "fp"])]

def loadFileFopenStmt? : Option CStmt := loadFileStmts[3]?

theorem actual_psl_load_file_fopen_branch :
    loadFileFopenStmt? = some (.ifStmt loadFileFopenCondition loadFileFopenBody none) := by
  simp [loadFileFopenStmt?, loadFileStmts, loadFileFopenCondition, loadFileFopenBody,
    Libpsl.Psl.pslTU_fn_psl_load_file]

/-- The `fopen` failure result makes the assignment guard in that actual source
branch false, so its body containing `psl_load_fp` and `fclose` is skipped. -/
theorem actual_psl_load_file_null_fopen_guard_false :
    Sem.isTruthy .null = some false := rfl

theorem fopen_noUB {ext : ExtHandler} {streamValid : OpenStream} (hc : StdioContracts ext streamValid)
    {args : List Val} {m : Mem} {os : OSState}
    (hvalid : ValidCall streamValid "fopen" args m) : ¬ ext "fopen" args m os .ub := by
  intro hu
  exact ((hc.fopen args m os .ub).mp hu) hvalid

theorem fclose_noUB {ext : ExtHandler} {streamValid : OpenStream} (hc : StdioContracts ext streamValid)
    {args : List Val} {m : Mem} {os : OSState}
    (hvalid : ValidCall streamValid "fclose" args m) : ¬ ext "fclose" args m os .ub := by
  intro hu
  exact ((hc.fclose args m os .ub).mp hu) hvalid

theorem feof_noUB {ext : ExtHandler} {streamValid : OpenStream} (hc : StdioContracts ext streamValid)
    {args : List Val} {m : Mem} {os : OSState}
    (hvalid : ValidCall streamValid "feof" args m) : ¬ ext "feof" args m os .ub := by
  intro hu
  exact ((hc.feof args m os .ub).mp hu) hvalid

theorem fgets_noUB {ext : ExtHandler} {streamValid : OpenStream} (hc : StdioContracts ext streamValid)
    {args : List Val} {m : Mem} {os : OSState}
    (hvalid : ValidCall streamValid "fgets" args m) : ¬ ext "fgets" args m os .ub := by
  intro hu
  exact ((hc.fgets args m os .ub).mp hu) hvalid

theorem fread_noUB {ext : ExtHandler} {streamValid : OpenStream} (hc : StdioContracts ext streamValid)
    {args : List Val} {m : Mem} {os : OSState}
    (hvalid : ValidCall streamValid "fread" args m) : ¬ ext "fread" args m os .ub := by
  intro hu
  exact ((hc.fread args m os .ub).mp hu) hvalid

theorem stat_noUB {ext : ExtHandler} {streamValid : OpenStream} (hc : StdioContracts ext streamValid)
    {args : List Val} {m : Mem} {os : OSState}
    (hvalid : ValidCall streamValid "stat" args m) : ¬ ext "stat" args m os .ub := by
  intro hu
  exact ((hc.stat args m os .ub).mp hu) hvalid

/-- An open failure is a possible outcome for every ABI-valid path and mode;
there is no restriction on their contents beyond C-string validity. -/
theorem fopen_failure_allowed {ext : ExtHandler} {streamValid : OpenStream} (hc : StdioContracts ext streamValid)
    {path mode : Val} {m : Mem} {os : OSState}
    (hp : C99.Spec.CString m path) (hm : C99.Spec.CString m mode) :
    ext "fopen" [path, mode] m os (.ok .null m os) := by
  apply (hc.fopen [path, mode] m os (.ok .null m os)).mpr
  exact Step.fopen_fail path mode m m os hp hm (Or.inl rfl)

/-- A live stream can always be closed; the successful close consumes its
external handle token and leaves unrelated blocks framed by `Mem.free`. -/
theorem fclose_success_allowed {ext : ExtHandler} {streamValid : OpenStream} (hc : StdioContracts ext streamValid)
    {b : BlockId} {m : Mem} {os : OSState}
    (hh : streamValid m b) {m' : Mem} (hfree : m.free b = some m') (hclosed : ¬ streamValid m' b) :
    ∃ m', ext "fclose" [.ptr b 0] m os
      (.ok (.int .i32 0) m' os) ∧ ¬ streamValid m' b := by
  refine ⟨m', ?_, hclosed⟩
  apply (hc.fclose _ m os (.ok (.int .i32 0) m' os)).mpr
  exact Step.fclose_ok b m m' os hh hfree hclosed

/-- `feof` always returns one of its two C integer truth values for a live
stream. Its observation has no memory or read-budget effect. -/
theorem feof_result_allowed {ext : ExtHandler} {streamValid : OpenStream} (hc : StdioContracts ext streamValid)
    {b : BlockId} {m : Mem} {os : OSState}
    (hh : streamValid m b) :
    ∃ r : BitVec 32, (r = 0 ∨ r = 1) ∧
      ext "feof" [.ptr b 0] m os (.ok (.int .i32 r) m os) := by
  refine ⟨0, Or.inl rfl, ?_⟩
  apply (hc.feof _ m os (.ok (.int .i32 0) m os)).mpr
  exact Step.feof_ok b m os 0 hh (Or.inl rfl)

/-- EOF is an allowed line-read result for any ABI-valid live stream and
buffer. This is a relation-level possibility, not a claim that input is EOF. -/
theorem fgets_eof_allowed {ext : ExtHandler} {streamValid : OpenStream} (hc : StdioContracts ext streamValid)
    {b fb : BlockId} {fo : Int64} {n : BitVec 32} {m : Mem} {os : OSState}
    (hn : 0 < n.toInt) (hw : C99.Spec.Writable m (.ptr fb fo) n.toInt.toNat)
    (hh : streamValid m b) :
    ext "fgets" [.ptr fb fo, .int .i32 n, .ptr b 0] m os
      (.ok .null m os) := by
  apply (hc.fgets _ m os (.ok .null m os)).mpr
  exact Step.fgets_eof b n fb fo m os hn hw hh

/-- A zero-byte read is possible at EOF for any ABI-valid `fread` buffer and
live stream. No positive-read or bounded-progress property is inferred. -/
theorem fread_eof_allowed {ext : ExtHandler} {streamValid : OpenStream} (hc : StdioContracts ext streamValid)
    {b : BlockId} {size count : BitVec 64} {buf : Val} {m : Mem} {os : OSState}
    (hw : C99.Spec.OptWritable m buf (size.toNat * count.toNat))
    (hh : streamValid m b) :
    ext "fread" [buf, .int .u64 size, .int .u64 count, .ptr b 0] m os
      (.ok (.int .u64 0) m os) := by
  apply (hc.fread _ m os (.ok (.int .u64 0) m os)).mpr
  exact Step.fread_eof b size count buf m os hw hh

/-- A `stat` error is possible for any ABI-valid pathname/output object. The
caller must not inspect the status object after this return value. -/
theorem stat_failure_allowed {ext : ExtHandler} {streamValid : OpenStream} (hc : StdioContracts ext streamValid)
    {path : Val} {sb : BlockId} {so : Int64} {m : Mem} {os : OSState}
    (hp : C99.Spec.CString m path) (hw : C99.Spec.Writable m (.ptr sb so) 144) :
    ext "stat" [path, .ptr sb so] m os
      (.ok (.int .i32 (BitVec.ofInt 32 (-1))) m os) := by
  apply (hc.stat _ m os _).mpr
  exact Step.stat_error_unchanged path sb so m m os hp hw (Or.inl rfl)


end Libpsl.External.Stdio
