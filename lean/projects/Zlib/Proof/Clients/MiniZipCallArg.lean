import Zlib.Proof.Clients.Contrib
open C99 C99.Sem Machine
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option cbv.maxSteps 2000000

namespace Zlib.Proof.Clients.MiniZipCallArg

/-- The assignment to err in the nested DEFLATED method branch in zip.c. -/
private def writerInitArg? (body : CStmt) : Option CExpr := do
  let .block statements := body | none
  let .ifStmt _ (.block methods) _ ← statements[64]? | none
  let .ifStmt _ (.block setup) _ ← methods[0]? | none
  let .expr (.assign _ (.var "err") (.call (.var "deflateInit2_") (arg :: _))) ← setup[4]? | none
  return arg

private def callArg : CExpr := .paren (.addrOf (.member (.arrow (.var "zi") "ci") "stream"))

private abbrev linkedProg := Zlib.Clients.MiniZipCommand.minizip.program
private abbrev linkedTags := linkedProg.tags
private def writerTy : CTy := .structTy "zip64_internal"
private def ciTy := ((fieldLayout? linkedTags writerTy "ci").map Prod.snd).getD .void
private def streamTy := ((fieldLayout? linkedTags ciTy "stream").map Prod.snd).getD .void

private theorem layoutOfOffset {layout : Option (Nat × CTy)} {n : Nat}
    (offset : layout.map Prod.fst = some n) :
    layout = some (n, (layout.map Prod.snd).getD .void) := by
  cases layout with
  | none => cases offset
  | some field => rcases field with ⟨o, t⟩; cases offset; rfl

private theorem linked_writer_field_layouts :
    fieldLayout? linkedTags writerTy "ci" = some (120, ciTy) ∧
      fieldLayout? linkedTags ciTy "stream" = some (0, streamTy) := by
  constructor
  · apply layoutOfOffset
    unfold linkedTags linkedProg Zlib.Clients.MiniZipCommand.program
    rw [Zlib.Proof.progOfTUs_tags, List.flatMap_append, Zlib.Proof.collectTagEnv_append]
    cbv
  · apply layoutOfOffset
    unfold ciTy
    unfold linkedTags linkedProg Zlib.Clients.MiniZipCommand.program
    rw [Zlib.Proof.progOfTUs_tags, List.flatMap_append, Zlib.Proof.collectTagEnv_append]
    cbv

private theorem local_pointer_read (writer localZi : BlockId) (m : Mem)
    (hptr : readVal linkedTags m localZi 0 (.ptr writerTy) = some (.ptr writer 0)) :
    readPlace linkedTags m [] .rval localZi 0 (.ptr writerTy) =
      some (.rval (.ptr writer 0) (.ptr writerTy)) := by
  unfold readPlace
  simp [CTy.unqual, CTy.decay, ModSet.conflicts, hptr, guard]

/-- A pure evaluation step that carries the same memory and modification set forward. -/
private def evalStep (cfg : PointerConfig) (env : Env) (m : Mem) (a b : ExprState) : Prop :=
  stepExprPure linkedProg cfg env m [] a = some (b, m, [])

/-- In the linked writer, evaluating the actual expression reads the local pointer and yields
the address of its embedded stream. Each step preserves memory and the modification set. -/
private theorem actual_argument_evaluates (cfg : PointerConfig) (writer localZi : BlockId) (env : Env) (m : Mem)
    (localPointer : readVal linkedTags m localZi 0 (.ptr writerTy) = some (.ptr writer 0))
    (localBinding : env.lookup "zi" = some (localZi, .ptr writerTy)) :
    Star (evalStep cfg env m) (.eval .rval callArg [])
      (.ret (.rval (.ptr writer 120) (.ptr streamTy)) []) := by
  have ⟨hci, hstream⟩ := linked_writer_field_layouts
  have localRead := local_pointer_read writer localZi m localPointer
  let s1 : ExprState := .eval .rval (.addrOf (.member (.arrow (.var "zi") "ci") "stream")) []
  let s2 : ExprState := .eval .lval (.member (.arrow (.var "zi") "ci") "stream") [.addrOfF]
  let s3 : ExprState := .eval .lval (.arrow (.var "zi") "ci") [.memberF .lval "stream", .addrOfF]
  let s4 : ExprState := .eval .rval (.var "zi") [.arrowF .lval "ci", .memberF .lval "stream", .addrOfF]
  let s5 : ExprState := .ret (.rval (.ptr writer 0) (.ptr writerTy)) [.arrowF .lval "ci", .memberF .lval "stream", .addrOfF]
  let s6 : ExprState := .ret (.lval writer 120 ciTy) [.memberF .lval "stream", .addrOfF]
  let s7 : ExprState := .ret (.lval writer 120 streamTy) [.addrOfF]
  refine .tail (y := s7) (.tail (y := s6) (.tail (y := s5) (.tail (y := s4)
    (.tail (y := s3) (.tail (y := s2) (.tail (y := s1) (.tail (.refl _) ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_
  · rfl
  · rfl
  · rfl
  · rfl
  · have htags : linkedProg.tags = linkedTags := rfl
    simp only [evalStep, s4, s5, stepExprPure, localBinding]
    rw [htags, localRead]
    rfl
  · have htags : linkedProg.tags = linkedTags := rfl
    simp only [evalStep, s5, s6, stepExprPure, writerTy, CTy.unqual]
    rw [htags]
    have hci' : fieldLayout? linkedTags (.structTy "zip64_internal") "ci" = some (120, ciTy) := by
      simpa [writerTy] using hci
    rw [hci']
    simp [Int64.ofInt, Int64.toInt, readPlace]
    rfl
  · have htags : linkedProg.tags = linkedTags := rfl
    simp only [evalStep, s6, s7, stepExprPure]
    rw [htags]
    have hs' : fieldLayout? linkedTags ciTy "stream" = some (0, streamTy) := hstream
    rw [hs']
    simp [Int64.ofInt, Int64.toInt, readPlace]
    rfl
  · rfl

/-- Resolve the writer in the linked executable and evaluate its initializer's first
argument, using the caller's actual binding and saved pointer for zi. -/
theorem linkedWriterInitArgument (cfg : PointerConfig) {writer localZi : BlockId} {env : Env} {m : Mem}
    (binding : env.lookup "zi" = some (localZi, .ptr writerTy))
    (pointer : readVal linkedTags m localZi 0 (.ptr writerTy) = some (.ptr writer 0)) :
    ∃ f arg, linkedProg.fns "zipOpenNewFileInZip4_64" = some f ∧
      writerInitArg? f.body = some arg ∧
      Star (evalStep cfg env m) (.eval .rval arg [])
        (.ret (.rval (.ptr writer 120) (.ptr streamTy)) []) := by
  refine ⟨Zlib.MiniZip.zip.sourceTU_fn_zipOpenNewFileInZip4_64, callArg, ?_, rfl, ?_⟩
  · change Zlib.Clients.MiniZipCommand.minizip.program.fns
      Zlib.MiniZip.zip.sourceTU_fn_zipOpenNewFileInZip4_64.name = _
    apply Contrib.commandClientLookup (cmd := .minizip) (tu := Zlib.MiniZip.zip.sourceTU)
    · exact .tail _ (.head _)
    · exact List.getElem_mem (l := Zlib.MiniZip.zip.sourceTU.items) (n := 169) (by decide)
  · exact actual_argument_evaluates cfg writer localZi env m pointer binding

end Zlib.Proof.Clients.MiniZipCallArg
