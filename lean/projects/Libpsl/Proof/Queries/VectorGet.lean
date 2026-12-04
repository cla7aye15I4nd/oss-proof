import Libpsl.Proof.Spec
import Libpsl.Proof.Loader.LoopAnnotation
import Libpsl.Proof.Loader.ActualKeepStore
import VCGen.AutoCore
import SepLogic.Run
import SepLogic.Hoare
import SepLogic.Rules

namespace Libpsl.Proof

open C99 Machine C99.Sem VCGen VCGen.Call Libpsl.Spec Libpsl.Psl
open C99.Logic
open C99.Proof
open Libpsl.Contract

private theorem readValI32Shape {tags : TypeEnv} {m : Mem} {b : BlockId}
    {off : Int64} {v : Val}
    (h : Sem.readVal tags m b off (.int .i32) = some v) :
    ∃ bv, v = .int .i32 bv := by
  cases hblk : m.blocks b with
  | none => simp [Sem.readVal, CTy.unqual, CTy.intKind?, hblk] at h
  | some blk =>
    cases halign : Mem.isAligned blk off IntKind.i32.align with
    | false => simp [Sem.readVal, CTy.unqual, CTy.intKind?, hblk, halign, guard, failure] at h
    | true =>
      cases hbytes : m.readBytes b off IntKind.i32.bytes with
      | none => simp [Sem.readVal, CTy.unqual, CTy.intKind?, hblk, halign, hbytes] at h
      | some bytes =>
        cases hdecode : Mem.decodeInt IntKind.i32 bytes with
        | none => simp [Sem.readVal, CTy.unqual, CTy.intKind?, hblk, halign, hbytes, hdecode] at h
        | some decoded =>
          have h' : some (.int .i32 decoded) = some v := by
            simpa [Sem.readVal, CTy.unqual, CTy.intKind?, hblk, halign, hbytes, hdecode] using h
          exact ⟨decoded, (Option.some.inj h').symm⟩

/-- The source-level readable-vector predicate exposes the signed `cur` field
read at the byte offset fixed by the translated struct layout. -/
private theorem vectorReadable_curRead {tags : TypeEnv} {m : Mem} {v : Val}
    (h : vectorReadable tags m v) :
    ∃ b entries count bv, v = .ptr b 0 ∧
      field? tags m v vectorTy "entry" = some entries ∧
      Sem.readVal tags m b (Int64.ofInt 20) (.int .i32) = some (.int .i32 bv) ∧
      natField? tags m v vectorTy "cur" = some count ∧
      0 ≤ bv.toInt ∧ bv.toInt.toNat = count := by
  rcases h with ⟨hobj, cap, n, entries, vb, ab, hv, he, hneq, hcmp, hmax, hcur,
    hcap, hentry, harr, hslots⟩
  have hreadNat : natField? tags m v vectorTy "cur" = some n := hcur
  obtain ⟨b, blk, hv0, hb, hkind, hbounds, halign⟩ := hobj
  rw [hv0] at hv
  have hbvb : b = vb := by injection hv
  subst vb
  rw [hv0] at hreadNat
  have hcur' : natField? tags m (.ptr b 0) vectorTy "cur" = some n := by
    simpa using hreadNat
  unfold natField? field? at hcur'
  rw [Libpsl.Proof.Loader.vectorCurLayout] at hcur'
  cases hr : Sem.readVal tags m b (Int64.ofInt 20) (.int .i32) with
  | none =>
    have hr' : Sem.readVal tags m b 20 (.int .i32) = none := by simpa using hr
    simp [hr'] at hcur'
  | some x =>
    obtain ⟨bv, rfl⟩ := readValI32Shape hr
    have hr' : Sem.readVal tags m b 20 (.int .i32) = some (.int .i32 bv) := by simpa using hr
    have hnat : (if 0 ≤ bv.toInt then some bv.toInt.toNat else none) = some n := by
      simpa [hr', IntKind.signed] using hcur'
    have hnonneg : 0 ≤ bv.toInt := by
      by_cases hnonneg : 0 ≤ bv.toInt
      · exact hnonneg
      · simp [hnonneg] at hnat
    have hcount : bv.toInt.toNat = n := by simpa [hnonneg] using hnat
    exact ⟨b, entries, n, bv, hv0, hentry, hr, hcur, hnonneg, hcount⟩

/-- Every in-range index in a readable vector has a concrete stored pointer slot. -/
private theorem vectorReadable_slotValue {tags : TypeEnv} {m : Mem} {v : Val}
    {count index : Nat} (h : vectorReadable tags m v)
    (hcount : natField? tags m v vectorTy "cur" = some count)
    (hindex : index < count) :
    ∃ entries rule, field? tags m v vectorTy "entry" = some entries ∧
      vectorSlot? tags m entries index = some rule := by
  rcases h with ⟨_, cap, actualCount, entries, vb, ab, hv, he, hneq, hcmp,
    hmax, hcur, hcap, hentry, harr, hslots⟩
  have hcountEq : actualCount = count := Option.some.inj (hcur.symm.trans hcount)
  subst actualCount
  obtain ⟨rule, hslot, _, _, _, _⟩ := hslots index hindex
  exact ⟨entries, rule, hentry, hslot⟩

/-- The actual source field expression v->cur is a read of the signed vector count. -/
theorem vectorReadable_curExpr
    {p : Prog} {cfg : PointerConfig} {ext : ExtHandler}
    {Q : Val → Mem → OSState → Prop} {env : Env} {blks : List BlockId}
    {m : Mem} {ostate : OSState} {vector : BlockId}
    (h : vectorReadable p.tags m (.ptr vector 0))
    (vslot : LocalPtrSlot env m "v" (.ptr vectorTy) vectorTy (.ptr vector 0)) :
    ∃ cur, 0 ≤ cur.toInt ∧
      PureExprSpec p cfg ext Q env blks m ostate [] (.arrow (.var "v") "cur")
        (fun value ty => value = .int .i32 cur ∧ ty = .int .i32) := by
  obtain ⟨b, _, _, cur, hv, _, hread, _, hnonneg, _⟩ := vectorReadable_curRead h
  have hb : vector = b := by injection hv
  subst b
  have base : PureExprSpec p cfg ext Q env blks m ostate []
      (.arrow (.var "v") "cur")
      (fun value ty => value = .int .i32 cur ∧ ty = .int .i32) := by
    refine ExprSpec.arrow (PureExprSpec.var_ptr vslot (by intros; rfl)).to_expr ?_
    rintro _ _ _ _ _ ⟨⟨rfl, rfl⟩, rfl, rfl, rfl⟩
    exact ⟨vector, 0, vectorTy, none, 20, .int .i32, .int .i32 cur, _, rfl, rfl, rfl,
      Libpsl.Proof.Loader.vectorCurLayout _, readSelection_scalar rfl rfl hread,
      ⟨rfl, rfl⟩, rfl, rfl, rfl⟩
  exact ⟨cur, hnonneg, base⟩

set_option maxHeartbeats 500000 in
/-- Read-only expression bridge for the source subscript v->entry[pos]. It uses
vectorReadable's readable byte array and initialized-slot facts, without requiring
writable storage. -/
theorem vectorReadable_entryReadExpr
    {p : Prog} {cfg : PointerConfig} {ext : ExtHandler}
    {Q : Val → Mem → OSState → Prop} {env : Env} {blks : List BlockId}
    {m : Mem} {ostate : OSState} {vector : BlockId}
    (h : vectorReadable p.tags m (.ptr vector 0))
    {index : Nat} {indexName : String} {iv : BitVec 32}
    (vslot : LocalPtrSlot env m "v" (.ptr vectorTy) vectorTy (.ptr vector 0))
    (islot : LocalIntSlot env m indexName (.int .i32) .i32 iv)
    (rep : iv.toInt = (index : Int))
    (hin : ∃ count, natField? p.tags m (.ptr vector 0) vectorTy "cur" = some count ∧ index < count) :
    ∃ out object, out = Val.ptr object 0 ∧ PureExprSpec p cfg ext Q env blks m ostate []
      (.index (.arrow (.var "v") "entry") (.var indexName))
      (fun value ty => value = out ∧ ty = entryPtrTy.decay) := by
  rcases h with ⟨hobj, cap, count, entries, vb, storage, hv, he, hneq, hcmp,
    hmax, hcur, hcap, hentry, harr, hslots⟩
  have hvb : vb = vector := by
    have h : vector = vb := by injection hv
    exact h.symm
  subst vb
  obtain ⟨indexCount, hcurIndex, hindex⟩ := hin
  have hcountEq : count = indexCount := Option.some.inj (hcur.symm.trans hcurIndex)
  subst indexCount
  obtain ⟨out, hslot, hentryReadable, _, _, _⟩ := hslots index hindex
  rcases hentryReadable.1 with ⟨object, _, hout, _, _, _, _⟩
  have hentry' : field? p.tags m (.ptr vector 0) vectorTy "entry" =
      some (.ptr storage 0) := by simpa [he] using hentry
  have hentryRead : Sem.readVal p.tags m vector 8 (.ptr entryPtrTy) = some (.ptr storage 0) := by
    simpa [field?, Libpsl.Proof.Loader.vectorEntryFieldLayout] using hentry'
  have hblk : ∃ blk, m.blocks storage = some blk ∧ blk.kind = .heap ∧
      Mem.inBounds blk 0 (cap * sizeofTy p.tags entryPtrTy) = true := by
    rcases harr with ⟨blk, hmem, hkind, hbounds, _⟩
    exact ⟨blk, hmem, hkind, hbounds⟩
  rcases hblk with ⟨blk, hmem, hkind, hbounds⟩
  have hwidth : sizeofTy p.tags entryPtrTy = 8 := by
    simp [entryPtrTy]
  have hspan := (inBounds_iff.mp hbounds).2
  rw [hwidth, Int64.toInt_zero, Int.toNat_zero, Nat.zero_add] at hspan
  have hslotBound : (index + 1) * 8 ≤ blk.size := by omega
  have hptrLimit : index * 8 < ptrDiffLimit := by
    have hsize := blk.sizeLt
    omega
  have hslot' : vectorSlot? p.tags m (.ptr storage 0) index = some out := by
    rw [he] at hslot
    exact hslot
  have hslotRead : Sem.readVal p.tags m storage
      (Libpsl.Proof.Loader.vectorSlotOffset p.tags index) entryPtrTy = some out :=
    Libpsl.Proof.Loader.vectorSlot_readVal hslot'
  have base : PureExprSpec p cfg ext Q env blks m ostate []
      (.arrow (.var "v") "entry")
      (fun value ty => value = Val.ptr storage 0 ∧ ty = (CTy.ptr entryPtrTy).decay) := by
    refine ExprSpec.arrow (PureExprSpec.var_ptr vslot (by intros; rfl)).to_expr ?_
    rintro _ _ _ _ _ ⟨⟨rfl, rfl⟩, rfl, rfl, rfl⟩
    exact ⟨vector, 0, vectorTy, none, 8, .ptr entryPtrTy, .ptr storage 0, _,
      rfl, rfl, rfl, Libpsl.Proof.Loader.vectorEntryFieldLayout _,
      readSelection_scalar rfl rfl hentryRead, ⟨rfl, rfl⟩, rfl, rfl, rfl⟩
  refine ⟨out, object, hout, ?_⟩
  have hbound := vslot.subscriptBound_arrow_ptr (protos := p.fnProtos)
    (Libpsl.Proof.Loader.vectorEntryFieldLayout p.tags)
  refine ExprSpec.index base.to_expr ?_
  rintro _ _ _ _ _ ⟨⟨rfl, rfl⟩, rfl, rfl, rfl⟩
  refine (PureExprSpec.var_int (prog := p) (cfg := cfg) (ext := ext) (Q := Q)
    (blks := blks) (mods := []) islot (by intros; rfl)).to_expr.mono ?_
  rintro _ _ _ _ _ ⟨⟨rfl, rfl⟩, rfl, rfl, rfl⟩
  exact ⟨entryPtrTy, .i32, iv.toInt, storage,
    Libpsl.Proof.Loader.vectorSlotOffset p.tags index, none, out, _, rfl, rfl,
    (by rw [hbound]; exact Libpsl.Proof.Loader.evalPtrAdd_vectorSlot hmem rep hslotBound hptrLimit),
    readSelection_scalar rfl rfl hslotRead, ⟨rfl, rfl⟩, rfl, rfl, rfl⟩

/-- The successful source return statement evaluates the actual vector slot and leaves
memory and OS state unchanged. This is the in-range arm used by the full function proof. -/
theorem vectorGet_inRange_returnSpec
    {p : Prog} {cfg : PointerConfig} {ext : ExtHandler}
    {Q : Val → Mem → OSState → Prop} {env : Env} {blks : List BlockId}
    {m : Mem} {ostate : OSState} {vector : BlockId}
    (h : vectorReadable p.tags m (.ptr vector 0))
    {index : Nat} {indexName : String} {iv : BitVec 32}
    (vslot : LocalPtrSlot env m "v" (.ptr vectorTy) vectorTy (.ptr vector 0))
    (islot : LocalIntSlot env m indexName (.int .i32) .i32 iv)
    (rep : iv.toInt = (index : Int))
    (hin : ∃ count, natField? p.tags m (.ptr vector 0) vectorTy "cur" = some count ∧ index < count) :
    ∃ out object, out = Val.ptr object 0 ∧
      StmtSpecEx p cfg ext Q env blks m ostate entryPtrTy
        (.returnStmt (some (.index (.arrow (.var "v") "entry") (.var indexName))))
        (fun _ _ _ _ => False) (fun _ _ _ _ => False) (fun _ _ _ _ => False)
        (fun value _ _ _ => value = out) := by
  obtain ⟨out, object, hout, hexpr⟩ := vectorReadable_entryReadExpr
    (p := p) (cfg := cfg) (ext := ext) (Q := Q) (env := env) (blks := blks)
    (m := m) (ostate := ostate) (vector := vector) h
    (index := index) (indexName := indexName) (iv := iv) vslot islot rep hin
  refine ⟨out, object, hout, ?_⟩
  apply StmtSpecEx.returnStmt_some (hnv := by rfl) hexpr.to_expr
  intro value ty m' os' mods hspec
  rcases hspec with ⟨⟨hv, _⟩, rfl, rfl, rfl⟩
  subst value
  refine ⟨out, ?_, rfl⟩
  simp [Sem.castVal, hout, entryPtrTy, entryTy, CTy.unqual, CTy.isVoid, CTy.intKind?]

set_option linter.unusedSimpArgs false in
/-- A missing vector returns a null entry for every signed index. -/
theorem vector_get_null_vc (p : Prog) {cfg : PointerConfig} {ext : ExtHandler} :
    vcFn p cfg (SpecEnv.empty p cfg ext) pslTU_fn_vector_get
      (annotateCStmt {} pslTU_fn_vector_get.body)
      (fun _ _ args => ∃ i : BitVec 32, args = [.null, .int .i32 i])
      (fun m os _ rv m' os' => rv = .null ∧ m' = m ∧ os' = os) := by
  rintro m os args typed len ⟨i, rfl⟩
  dsimp only [pslTU_fn_vector_get, annotateCStmt, annotateCStmtAux, annotateCStmtListAux,
    fnEntryState, fnEntryPost, List.length_cons, List.length_nil, List.take_succ_cons,
    List.take_zero, List.zip, List.zipWith, List.reverse, List.reverseAux, List.map]
  vc_unfold
  have cmp : vcIntBinOp .lt .i32 i .i32 0 = (True,
      .int .i32 (if i.toInt < 0 then 1 else 0), .int .i32) := by
    unfold vcIntBinOp
    simp [valIntNum, cmpOrd, IntKind.usualArith, IntKind.promote, IntKind.rank, IntKind.signed, IntKind.bits]
  by_cases neg : i.toInt < 0
  iterate 5
    all_goals vc_unfold <;> try simp [vcVarCont, RegEnv.lookup, vcBinary, cmp, vcBranch, vcTruthy, neg,
      IntKind.bits, vcUnary, vcCast, vcPureCast?, CTy.unqual, CTy.isVoid, CTy.intKind?, SymState.exitFn]
  all_goals erw [cmp]
  all_goals simp [neg, IntKind.bits]
  all_goals simp [evalUnary, isTruthy, IntKind.bits]

set_option linter.unusedSimpArgs false
/-- A negative signed index returns null before the function reads the vector. -/
theorem vector_get_negative_vc (p : Prog) {cfg : PointerConfig} {ext : ExtHandler} :
    vcFn p cfg (SpecEnv.empty p cfg ext) pslTU_fn_vector_get
      (annotateCStmt {} pslTU_fn_vector_get.body)
      (fun _ _ args => ∃ (v : Val) (i : BitVec 32), args = [v, .int .i32 i] ∧ i.toInt < 0)
      (fun m os _ rv m' os' => rv = .null ∧ m' = m ∧ os' = os) := by
  rintro m os args typed len ⟨v, i, rfl, hneg⟩
  dsimp only [pslTU_fn_vector_get, annotateCStmt, annotateCStmtAux, annotateCStmtListAux,
    fnEntryState, fnEntryPost, List.length_cons, List.length_nil, List.take_succ_cons,
    List.take_zero, List.zip, List.zipWith, List.reverse, List.reverseAux, List.map]
  vc_unfold
  have cmp : vcIntBinOp .lt .i32 i .i32 0 = (True,
      .int .i32 (if i.toInt < 0 then 1 else 0), .int .i32) := by
    unfold vcIntBinOp
    simp [valIntNum, cmpOrd, IntKind.usualArith, IntKind.promote, IntKind.rank,
      IntKind.signed, IntKind.bits, toInt_bmod32]
  have neg : i.toInt < 0 := hneg
  iterate 5
    all_goals vc_unfold <;> try simp [vcVarCont, RegEnv.lookup, vcBinary, cmp,
      vcBranch, vcTruthy, neg, IntKind.bits, vcUnary, vcCast, vcPureCast?, CTy.unqual,
      CTy.isVoid, CTy.intKind?, SymState.exitFn]
  all_goals erw [cmp]
  all_goals simp [neg, IntKind.bits]
  all_goals simp [evalUnary, isTruthy, IntKind.bits]

private def vectorGetOobPre (tags : TypeEnv) (m : Mem) (_os : OSState) (args : List Val) : Prop :=
  ∃ (v : Val) (i : BitVec IntKind.i32.bits) (count : Nat),
    args = [v, .int .i32 i] ∧ v ≠ .null ∧ vectorReadable tags m v ∧
    natField? tags m v vectorTy "cur" = some count ∧ 0 ≤ i.toInt ∧ count ≤ i.toNat

set_option maxHeartbeats 500000 in
set_option linter.deprecated false in
/-- A non-null readable vector with a nonnegative index at or past `cur` follows
the bounds-check return, preserving the caller's state. -/
theorem vector_get_oob_vc (p : Prog) {cfg : PointerConfig} {ext : ExtHandler} :
    vcFn p cfg (SpecEnv.empty p cfg ext) pslTU_fn_vector_get
      (annotateCStmt {} pslTU_fn_vector_get.body)
      (vectorGetOobPre p.tags)
      (fun m os _ rv m' os' => rv = .null ∧ m' = m ∧ os' = os) := by
  intro m os args typed len hpre
  obtain ⟨v, i, count, rfl, hv, hread, hcur, hi, hbound⟩ := hpre
  obtain ⟨b, entries, c, cur, hv0, hentry, hcurRead, hcountRead, hcurNonneg, hcurNat⟩ :=
    vectorReadable_curRead hread
  subst v
  have hblock : ∃ blk, m.blocks b = some blk := by
    rcases hread with ⟨⟨b', blk, hptr, hmem, _, _, _⟩, _⟩
    have hb : b = b' := by injection hptr
    subst b'
    exact ⟨blk, hmem⟩
  have hcountEq : c = count := Option.some.inj (hcountRead.symm.trans hcur)
  subst count
  dsimp only [pslTU_fn_vector_get, annotateCStmt, annotateCStmtAux, annotateCStmtListAux,
    fnEntryState, fnEntryPost, List.length_cons, List.length_nil, List.take_succ_cons,
    List.take_zero, List.zip, List.zipWith, List.reverse, List.reverseAux, List.map]
  vc_unfold
  simp only [vcVarCont]
  vc_unfold
  have cmp : vcIntBinOp .lt .i32 i .i32 0 = (True,
      .int .i32 (if i.toInt < 0 then 1 else 0), .int .i32) := by
    unfold vcIntBinOp
    simp [valIntNum, cmpOrd, IntKind.usualArith, IntKind.promote, IntKind.rank,
      IntKind.signed, IntKind.bits]
    rw [C99.Logic.toInt_bmod32 i]
    rfl
  have hnotneg : ¬ i.toInt < 0 := by omega
  have hge : i.toInt ≥ cur.toInt := by
    have hcurInt : (c : Int) = cur.toInt := by
      have h := Int.toNat_of_nonneg hcurNonneg
      rw [hcurNat] at h
      exact h
    have hiBound : 2 * i.toNat < 2 ^ IntKind.i32.bits := by
      by_cases hlt : 2 * i.toNat < 2 ^ IntKind.i32.bits
      · exact hlt
      · have hmax := i.isLt
        unfold BitVec.toInt at hi
        rw [ite_eq_right hlt] at hi
        omega
    have hiNat : i.toInt.toNat = i.toNat := by
      simp [BitVec.toInt, hiBound]
    have hiInt : (i.toNat : Int) = i.toInt := by
      have h := Int.toNat_of_nonneg hi
      rw [hiNat] at h
      exact h
    calc
      cur.toInt = c := hcurInt.symm
      _ ≤ i.toNat := by exact_mod_cast hbound
      _ = i.toInt := hiInt
  have cmpGe : vcIntBinOp .ge .i32 i .i32 cur = (True,
      .int .i32 (if i.toInt ≥ cur.toInt then 1 else 0), .int .i32) := by
    unfold vcIntBinOp
    simp [valIntNum, cmpOrd, IntKind.usualArith, IntKind.promote, IntKind.rank,
      IntKind.signed, IntKind.bits]
    rw [C99.Logic.toInt_bmod32 cur, C99.Logic.toInt_bmod32 i]
  have hnotnegMod : ¬ i.toInt.bmod 4294967296 < 0 := by
    have hm := C99.Logic.toInt_bmod32 i
    intro hbad
    exact hnotneg (hm ▸ hbad)
  have hgeMod : cur.toInt.bmod 4294967296 ≤ i.toInt.bmod 4294967296 := by
    have hc := C99.Logic.toInt_bmod32 cur
    have hi' := C99.Logic.toInt_bmod32 i
    exact hi'.symm ▸ (hc.symm ▸ hge)
  have hcurLayout : fieldLayout? p.tags (vectorTy.const_) "cur" = some (20, .int .i32) := by
    change fieldLayout? p.tags vectorTy "cur" = some (20, .int .i32)
    exact Libpsl.Proof.Loader.vectorCurLayout p.tags
  have hcurLayoutGenerated : fieldLayout? p.tags
      (CTy.const_ (CTy.typedef "psl_vector_t" (CTy.anonStruct [
        ("cmp", (CTy.int .i32).fnPtr [CTy.void.const_.ptr, CTy.void.const_.ptr]),
        ("entry", (CTy.typedef "psl_entry_t" (CTy.anonStruct [
          ("label_buf", (CTy.int .i8).array (some 128)),
          ("label", (CTy.int .i8).const_.ptr),
          ("length", CTy.int .u16), ("nlabels", CTy.int .u8), ("flags", CTy.int .u8)])).ptr.ptr),
        ("max", CTy.int .i32), ("cur", CTy.int .i32)]))) "cur" =
        some (20, .int .i32) := by
    exact hcurLayout
  have hcurRead20 : readVal p.tags m b 20 (.int .i32) = some (.int .i32 cur) := by
    simpa using hcurRead
  iterate 5
    all_goals vc_unfold <;> try rw [hcurLayoutGenerated] <;> try simp [vcVarCont, RegEnv.lookup, vcBinary, cmp, cmpGe,
      vcBranch, vcTruthy, hnotnegMod, hgeMod,
      CTy.unqual, CTy.isVoid, CTy.intKind?, CTy.isArray, SymState.exitFn]
  all_goals simp [hnotneg, hblock, hcurRead20, cmpGe, hge, toInt_bmod32]
  all_goals simp [IntKind.bits]

end Libpsl.Proof
