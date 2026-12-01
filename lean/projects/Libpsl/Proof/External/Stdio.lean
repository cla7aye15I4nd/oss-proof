import Libpsl.External.Stdio

/-! Proofs derived from the fixed stdio boundary relations. -/

namespace Libpsl.External.Stdio

open C99 Machine C99.Spec

theorem model_contracts (streamValid : OpenStream) : StdioContracts (model streamValid) streamValid := by
  constructor <;> intro args m os out <;> rfl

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
