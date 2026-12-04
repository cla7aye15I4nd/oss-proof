import Libpsl.Proof.Psl.Sep.LoaderSort
import Libpsl.Proof.Psl.Sep.Ascii
import Libpsl.Proof.Psl.Sep.Idna
import Libpsl.Proof.Psl.Sep.Lookup
import Libpsl.Proof.Psl.Sep.CallMacros
import Libpsl.Code.src.«lookup_string_in_fixed_set.c»

/-!
# `psl.c`: `GetUtfMode`, `psl_load_fp`, and `psl_load_file` (`Libpsl.Proof.Psl.Sep.LoaderFp`)

Memory-safety proofs for:
- `GetUtfMode` (`getUtfMode_body`, in `SepLogic` over `FBytes`)
- `psl_load_fp` (`psl_load_fp_body`, DAFSA + text-list parsing, sorting, duplicate merging,
  and `fail_idna:` / `fail:` cleanup via `psl_free_owned_body`)
- `psl_load_file` (`psl_load_file_body`, calling `fopen`, `psl_load_fp`, `fclose`)
- `OwnedLoadedCtx.toContractLoadedContextValid` bridging the `SepLogic` postcondition to
  `Libpsl.Contract.loadedContextValid` in the true post-state `m'`.
-/

namespace Libpsl.PslSafety

open C99 Machine C99.Sem C99.Proof C99.Logic Libpsl.Psl Libpsl.Lookup Libpsl.External

/-! ## 1. Affine Drop, Read-Only String Literals, and `goto` Stepping -/

/-- Drop the head atom from a symbolic heap (using the affinity of `Holds`). -/
theorem _root_.C99.Logic.St.drop_head {m : Mem} {A : HProp} {atoms : List HProp} {F : PMem}
    (hS : St m (A :: atoms) F) : St m atoms F := by
  obtain ⟨h, ⟨h1, h2, hd12, rfl, _, hl2⟩, hH⟩ := hS
  refine ⟨h2, hl2, fun x => ?_, fun x bx hx => ?_⟩
  · rcases hH.1 x with h' | h'
    · rw [PMem.union_none] at h'; exact .inl h'.2
    · exact .inr h'
  · rcases hx with h2x | hFx
    · rcases hd12 x with h1n | h2n
      · exact hH.2 x bx (.inl (PMem.union_some.mpr (.inr ⟨h1n, h2x⟩)))
      · rw [h2x] at h2n; cases h2n
    · exact hH.2 x bx (.inr hFx)

/-- Read-only string literal block containing `str.toUTF8` followed by a NUL terminator. -/
def roStrLit (b : BlockId) (str : String) : HProp := fun h =>
  ∃ blk, h = PMem.single b blk ∧ blk.kind = .global ∧ blk.perm = .ro ∧
    blk.size = str.utf8ByteSize + 1 ∧
    ∀ i, i < str.utf8ByteSize + 1 → blk.bytes i = .byte ((str.toUTF8[i]?).getD 0)

/-- Step a C string literal, temporarily tracking it as `roStrLit bid str :: atoms`. -/
theorem SafeN.str_lit_cstr {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler}
    {n : Nat} {str : String} {atoms : List HProp} {F : PMem}
    {fs : List ExprFrame} {ctx : ExprCtx} {mods : ModSet} {env : Env} {blks : List BlockId}
    {m : Mem} {os : OSState} {k : Cont}
    (hsz : str.utf8ByteSize + 1 < ptrDiffLimit)
    (hS : St m atoms F)
    (hk : ∀ bid m', St m' (roStrLit bid str :: atoms) F →
      SafeN prog cfg ext n
        (.running (.expr (.ret (.rval (.ptr bid 0) (.ptr (.const_ (.int .i8)))) fs) ctx mods)
          env blks m' os k)) :
    SafeN prog cfg ext n
      (.running (.expr (.eval .rval (.strLit str) fs) ctx mods) env blks m os k) := by
  refine SafeN.of_strLit (str := str) rfl hsz ?_
  intro base bid m' halloc
  have h1 : bid = m.nextBlock := (congrArg Prod.fst halloc).symm
  have h2 : m' = (m.alloc (str.utf8ByteSize + 1) 1 .ro .global base
      (fun i => .byte ((str.toUTF8[i]?).getD 0)) hsz (by decide) (Nat.mod_one _)).2 :=
    (congrArg Prod.snd halloc).symm
  subst h1 h2
  obtain ⟨h, hl, hH⟩ := hS
  obtain ⟨hH', hd⟩ := hH.add_fresh (m.fresh _ (Nat.le_refl _))
    (fun x hx => alloc_blocks_ne m _ _ _ _ _ _ hsz (by decide) (Nat.mod_one _) hx)
    (alloc_blocks_eq m _ _ _ _ _ _ hsz (by decide) (Nat.mod_one _))
  exact hk _ _ (St.of_cons ⟨_, rfl, rfl, rfl, rfl, fun _ _ => rfl⟩ hl hd hH')

theorem roStrLit_toFStr {atoms : List HProp} {i : Nat} {b : BlockId} {str : String}
    {h F' : PMem} (hl : sepList atoms h) (hi : nth? atoms i = some (roStrLit b str))
    (hsub : ∀ b' blk, h b' = some blk → F' b' = some blk)
    (hnoNul : ∀ j, j < str.utf8ByteSize → (str.toUTF8[j]?).getD 0 ≠ 0) :
    FStr F' b 0 str.utf8ByteSize := by
  obtain ⟨h1, h2, _, rfl, ⟨blk, rfl, _, _, hsz, hbytes⟩, _⟩ := (sepList_nth hi).mp hl
  refine ⟨Int.le_refl 0, blk, hsub b blk (PMem.union_some.mpr (.inl (PMem.single_self _ _))),
    by simp only [Int.toNat_zero, Nat.zero_add]; omega, ?_, ?_⟩
  · intro j hj
    refine ⟨(str.toUTF8[j]?).getD 0, ?_, hnoNul j hj⟩
    simpa [Int.toNat_zero, Nat.zero_add] using hbytes j (by omega)
  · have hnone : str.toUTF8[str.utf8ByteSize]? = none := by
      change str.toUTF8.data[str.utf8ByteSize]? = none
      exact Array.getElem?_eq_none (Nat.le_refl _)
    simpa [Int.toNat_zero, Nat.zero_add, hnone] using hbytes str.utf8ByteSize (Nat.lt_succ_self _)

theorem roStrLit_toFBytes {atoms : List HProp} {i : Nat} {b : BlockId} {str : String}
    {h F' : PMem} (hl : sepList atoms h) (hi : nth? atoms i = some (roStrLit b str))
    (hsub : ∀ b' blk, h b' = some blk → F' b' = some blk)
    {k : Nat} (hk : k ≤ str.utf8ByteSize + 1) :
    FBytes F' b 0 k := by
  obtain ⟨h1, h2, _, rfl, ⟨blk, rfl, _, _, hsz, hbytes⟩, _⟩ := (sepList_nth hi).mp hl
  refine ⟨Int.le_refl 0, blk, hsub b blk (PMem.union_some.mpr (.inl (PMem.single_self _ _))),
    by simp only [Int.toNat_zero, Nat.zero_add]; omega, fun j hj => ?_⟩
  refine ⟨(str.toUTF8[j]?).getD 0, ?_⟩
  simpa [Int.toNat_zero, Nat.zero_add] using hbytes j (by omega)

/-- Pure (memory-independent) unwinding info for `goto lbl`. -/
def gotoInfo (lbl : String) (env : Env) (blks : List BlockId) :
    Cont → Option (CStmt × Env × List BlockId × List BlockId × Cont)
  | .stop _ => none
  | .stmts ss rest => match findInStmts lbl env blks rest ss with
    | some (s', e', b', k') => some (s', e', b', [], k')
    | none => gotoInfo lbl env blks rest
  | .blockEnd savedEnv savedBlks rest =>
    (gotoInfo lbl savedEnv savedBlks rest).map fun (s', e', b', acc, k') =>
      (s', e', b', blks ++ acc, k')
  | .loop c? stp? body isDo rest =>
    match findInStmt lbl env blks body (.loop c? stp? body isDo rest) with
    | some (s', e', b', k') => some (s', e', b', [], k')
    | none => gotoInfo lbl env blks rest
  | .switchCont rest => gotoInfo lbl env blks rest
  | .callFrame re rb rt fnBody fs ctx rest =>
    match findInStmt lbl env blks fnBody (.callFrame re rb rt fnBody fs ctx rest) with
    | some (s', e', b', k') => some (s', e', b', [], k')
    | none => none

theorem gotoInCont_eq (lbl : String) (m : Mem) (env : Env) (blks : List BlockId) (k : Cont) :
    gotoInCont lbl m env blks k =
      (gotoInfo lbl env blks k).map fun (s', e', b', acc, k') => (s', e', b', m.freeStack acc, k') := by
  induction k generalizing m env blks with
  | stop _ => rfl
  | stmts ss rest ih =>
    simp only [gotoInCont, gotoInfo]
    cases findInStmts lbl env blks rest ss with
    | some res => rcases res with ⟨s', e', b', k'⟩; simp
    | none => exact ih m env blks
  | blockEnd savedEnv savedBlks rest ih =>
    simp only [gotoInCont, gotoInfo, ih]
    cases gotoInfo lbl savedEnv savedBlks rest with
    | none => rfl
    | some res =>
      rcases res with ⟨s', e', b', acc, k'⟩
      simp [freeStack_append]
  | loop c? stp? body isDo rest ih =>
    simp only [gotoInCont, gotoInfo]
    cases findInStmt lbl env blks body (.loop c? stp? body isDo rest) with
    | some res => rcases res with ⟨s', e', b', k'⟩; simp
    | none => exact ih m env blks
  | switchCont rest ih => simpa [gotoInCont, gotoInfo] using ih m env blks
  | callFrame re rb rt fnBody fs ctx rest =>
    simp only [gotoInCont, gotoInfo]
    cases findInStmt lbl env blks fnBody (.callFrame re rb rt fnBody fs ctx rest) with
    | some res => rcases res with ⟨s', e', b', k'⟩; simp
    | none => rfl

/-- Step `goto lbl;`, unwinding any enclosing blocks via `PopSlots`. -/
theorem SafeN.goto_stmt {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler}
    {n : Nat} {lbl : String} {s' : CStmt} {env e' : Env} {blks b' acc : List BlockId}
    {k k' : Cont} {atoms atoms' : List HProp} {F : PMem} {m : Mem} {os : OSState}
    (hinfo : gotoInfo lbl env blks k = some (s', e', b', acc, k'))
    (hS : St m atoms F) (hp : PopSlots prog.tags acc atoms atoms')
    (hk : ∀ m', St m' atoms' F →
      SafeN prog cfg ext n (.running (.stmt s') e' b' m' os k')) :
    SafeN prog cfg ext n (.running (.stmt (.gotoStmt lbl)) env blks m os k) := by
  refine SafeN.of_det (s' := .running (.stmt s') e' b' (m.freeStack acc) os k') ?_ (hk _ (hS.pops hp))
  unfold stepDet; dsimp only; rw [gotoInCont_eq, hinfo]; rfl

/-! ## 2. `GetUtfMode` Specification & Body Proof -/

/-- `GetUtfMode(graph, length)`: either `graph == NULL` with `length == 0`, or `graph`
points to the start of a readable byte buffer of at least `length` initialized bytes in `F`. -/
def getUtfModeSpec : FnSpec where
  paramTys := [.ptr (.const_ (.int .u8)), sizeT]
  retTy := .int .i32
  ghost := Option (BlockId × Nat)
  pre := fun g args h =>
    (match g with
     | none => args = [.null, .int .u64 0]
     | some (b, len) => args = [.ptr b 0, .int .u64 (BitVec.ofNat 64 len)] ∧ len < 2 ^ 64) ∧
    sepList [] h
  ro := fun g _ F =>
    match g with
    | none => True
    | some (b, len) => FBytes F b 0 len
  post := fun _ _ rv h => (∃ r : BitVec 32, rv = .int .i32 r) ∧ sepList [] h

theorem getUtfMode_body {prog : Prog} {ext : ExtHandler} {G : PMem} (n : Nat) :
    BodyValid prog strictC17 ext G n "GetUtfMode" lookupTU_fn_GetUtfMode getUtfModeSpec := by
  c_intro
  cases g with
  | none =>
    obtain ⟨rfl, hl⟩ := hpre
    refine body_enter (atoms0 := []) rfl rfl ⟨⟨_, rfl⟩, ⟨_, rfl⟩, trivial⟩ hco hH hl ?_
    intro m1 hS
    c_steps
    c_exit (fun _ hl => ⟨⟨_, rfl⟩, hl⟩)
  | some bl =>
    obtain ⟨b, len⟩ := bl
    obtain ⟨⟨rfl, hlenLt⟩, hl⟩ := hpre
    have hfb : FBytes F b 0 len := hro
    refine body_enter (atoms0 := []) rfl rfl ⟨⟨_, rfl⟩, ⟨_, rfl⟩, trivial⟩ hco hH hl ?_
    intro m1 hS
    have htoNat : (BitVec.ofNat 64 len).toNat = len := by
      rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt hlenLt
    c_steps
    · -- `length > 0`: `0 < len`, read `graph[length - 1]` from `FBytes F b 0 len`
      have hlenPos : 0 < len := by omega
      obtain ⟨_, blk, hFb, hsz, hbytes⟩ := hfb
      have hbm : m1.blocks b = some blk := by
        obtain ⟨_, _, hH1⟩ := hS
        exact hH1.2 b blk (.inr hFb)
      have hlenSz : len ≤ blk.size := by simpa [Int.toNat_zero, Nat.zero_add] using hsz
      have hsubEq : (BitVec.ofInt 64 ((BitVec.ofNat 64 len).toNat - 1)).toNat = len - 1 := by
        rw [htoNat, BitVec.toNat_ofInt]
        have : (((len : Int) - 1) % (2 ^ 64 : Int)).toNat = len - 1 := by omega
        exact this
      obtain ⟨u, hu⟩ := hbytes (len - 1) (by omega)
      have hu' : blk.bytes (len - 1) = .byte u := by simpa [Int.toNat_zero, Nat.zero_add] using hu
      have hidxToInt : (Int64.ofInt ((len - 1 : Nat) : Int)).toInt = ((len - 1 : Nat) : Int) :=
        ofNat_off_toInt (o := len - 1) (n := blk.size) (by omega) blk.sizeLt
      have hsz1 : sizeofTy prog.tags (.const_ (.int .u8)) = 1 :=
        sizeofTy_scalar prog.tags (sk := .int .u8) rfl
      have hadd : evalPtrAdd strictC17 prog.tags m1 (.ptr b 0) (.const_ (.int .u8)) ((len - 1 : Nat) : Int) =
          some (.ptr b (Int64.ofInt ((len - 1 : Nat) : Int))) := by
        have hmax : (max 1 (sizeofTy prog.tags (.const_ (.int .u8)) : Int) : Int) = 1 := by rw [hsz1]; rfl
        have := evalPtrAdd_base (cfg := strictC17) (tags := prog.tags) (el := .const_ (.int .u8))
          (idx := ((len - 1 : Nat) : Int)) hbm (by rw [hmax]; omega) (by rw [hmax]; omega)
        rw [hmax, Int.mul_one] at this
        exact this
      have hrd : readVal prog.tags m1 b (Int64.ofInt ((len - 1 : Nat) : Int)) (.const_ (.int .u8)) =
          some (.int .u8 (BitVec.ofNat 8 u.toNat)) := by
        have hin : Mem.inBounds blk (Int64.ofInt ((len - 1 : Nat) : Int)) 1 = true := by
          rw [inBounds_iff, hidxToInt]; omega
        have hrb : m1.readBytes b (Int64.ofInt ((len - 1 : Nat) : Int)) 1 = some [.byte u] := by
          rw [readBytes_of_bounds hbm hin]
          simp [hidxToInt, hu']
        exact readVal_u8_of_readBytes rfl hbm (by rw [hidxToInt]; omega) hrb
      have hidxBv : (BitVec.ofInt 64
          (((BitVec.ofInt 64 ((BitVec.ofNat 64 len).toNat : Int)).toNat : Int) -
            ((BitVec.ofInt 64 (BitVec.ofInt 32 1).toInt).toNat : Int))).toNat = len - 1 := by
        have h1 : (BitVec.ofInt 64 (BitVec.ofInt 32 1).toInt).toNat = 1 := by decide
        have hl : (BitVec.ofInt 64 ((BitVec.ofNat 64 len).toNat : Int)).toNat = len := by
          rw [htoNat, BitVec.ofInt_natCast, BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt hlenLt
        rw [h1, hl, BitVec.toNat_ofInt]; simp only [Nat.reducePow]; omega
      have hstep : ∀ (env' : Env) (fs' : List ExprFrame) (idxBv : BitVec 64) (ity pty : CTy),
          idxBv.toNat = len - 1 → pty.unqual = .ptr (.const_ (.int .u8)) →
          stepExprPure prog strictC17 env' m1 []
            (.ret (.rval (.int .u64 idxBv) ity) (.indexIdxF .rval (.ptr b 0) pty :: fs')) =
          some (.ret (.rval (.int .u8 (BitVec.ofNat 8 u.toNat)) (.int .u8)) fs', m1, []) :=
        fun _ _ idxBv _ pty hbv hpty => by
          have hval : valAsInt? (.int .u64 idxBv) = some (.u64, ((len - 1 : Nat) : Int)) := by
            change some (IntKind.u64, (idxBv.toNat : Int)) = _
            rw [hbv]
          simp only [stepExprPure, hpty, hval, hadd, readPlace, ModSet.conflicts,
            List.any_nil, Bool.not_false, guard_true, hrd, CTy.decay, CTy.unqual, Option.map_some,
            bind, Option.bind, pure, Pure.pure]
      refine SafeN.of_exprPure (hstep _ _ _ _ _ hidxBv rfl) ?_
      c_steps
      all_goals c_exit (fun _ hl => ⟨⟨_, rfl⟩, hl⟩)
    · -- `length == 0`: short-circuit to `return 0;`
      c_steps
      c_exit (fun _ hl => ⟨⟨_, rfl⟩, hl⟩)

/-! ## 3. `OwnedLoadedCtx` & Bridge to `Libpsl.Contract.loadedContextValid` -/

/-- Heap-allocated DAFSA buffer with its first `len` bytes initialized. -/
def OwnedDafsaBuf (db : BlockId) (len : Nat) : HProp := fun h =>
  ∃ blk, h = PMem.single db blk ∧ blk.kind = .heap ∧ blk.perm = .rw ∧
    len ≤ blk.size ∧ ∀ i, i < len → ∃ u : UInt8, blk.bytes i = .byte u

/-- Fully constructed, owned heap `psl_ctx_t` returned by `psl_load_fp` / `psl_load_file`. -/
def OwnedLoadedCtx (tags : TypeEnv) (cb : BlockId) : HProp := fun h =>
  ∃ vals : String → Option Val,
    (∃ n1 : Nat, vals "nsuffixes" = some (.int .i32 (BitVec.ofInt 32 n1)) ∧ n1 ≤ 2147483647) ∧
    (∃ n2 : Nat, vals "nexceptions" = some (.int .i32 (BitVec.ofInt 32 n2)) ∧ n2 ≤ 2147483647) ∧
    (∃ n3 : Nat, vals "nwildcards" = some (.int .i32 (BitVec.ofInt 32 n3)) ∧ n3 ≤ 2147483647) ∧
    ((vals "dafsa" = some .null ∧ vals "suffixes" = some .null ∧
        sepList [sobj tags .heap cb ctxL vals] h) ∨
     (∃ (db : BlockId) (len : Nat), len < 2 ^ 64 ∧
        vals "dafsa" = some (.ptr db 0) ∧
        vals "dafsa_size" = some (.int .u64 (BitVec.ofNat 64 len)) ∧
        vals "suffixes" = some .null ∧
        sepList [sobj tags .heap cb ctxL vals, OwnedDafsaBuf db len] h) ∨
     (∃ (vb : BlockId) (entries : List BlockId),
        vals "dafsa" = some .null ∧ vals "suffixes" = some (.ptr vb 0) ∧
        sepList [sobj tags .heap cb ctxL vals, OwnedVec tags vb entries] h))

private theorem hasLayout_ctxL_ctxTy {tags : TypeEnv}
    (hfl : HasLayout tags (.structTy "psl_ctx_st") ctxL) :
    HasLayout tags Libpsl.Contract.ctxTy ctxL :=
  ⟨fun f o ty hf => by
    simpa [Libpsl.Contract.ctxTy, fieldLayout?, CTy.unqual] using hfl.field f o ty hf⟩

theorem OwnedLoadedCtx.toContractLoadedContextValid {tags : TypeEnv} {cb : BlockId}
    {h : PMem} {m : Mem}
    (hfl : HasLayout tags (.structTy "psl_ctx_st") ctxL)
    (hszCtx : sizeofTy tags Libpsl.Contract.ctxTy = 40)
    (halCtx : alignofTy tags Libpsl.Contract.ctxTy = 8)
    (hctx : OwnedLoadedCtx tags cb h)
    (hm : ∀ b blk, h b = some blk → m.blocks b = some blk) :
    Libpsl.Contract.loadedContextValid tags m (.ptr cb 0) := by
  obtain ⟨vals, ⟨n1, hn1, hn1Le⟩, ⟨n2, hn2, hn2Le⟩, ⟨n3, hn3, hn3Le⟩, hCase⟩ := hctx
  have hflC := hasLayout_ctxL_ctxTy hfl
  have hflDaf : fieldLayout? tags Libpsl.Contract.ctxTy "dafsa" = some (8, .ptr (.int .u8)) :=
    hflC.field (f := "dafsa") (o := 8) (ty := .ptr (.int .u8)) rfl
  have hflSuf : fieldLayout? tags Libpsl.Contract.ctxTy "suffixes" = some (0, .ptr vectorT) :=
    hflC.field (f := "suffixes") (o := 0) (ty := .ptr vectorT) rfl
  have hflDsz : fieldLayout? tags Libpsl.Contract.ctxTy "dafsa_size" = some (16, sizeT) :=
    hflC.field (f := "dafsa_size") (o := 16) (ty := sizeT) rfl
  have hflN1 : fieldLayout? tags Libpsl.Contract.ctxTy "nsuffixes" = some (24, .int .i32) :=
    hflC.field (f := "nsuffixes") (o := 24) (ty := .int .i32) rfl
  have hflN2 : fieldLayout? tags Libpsl.Contract.ctxTy "nexceptions" = some (28, .int .i32) :=
    hflC.field (f := "nexceptions") (o := 28) (ty := .int .i32) rfl
  have hflN3 : fieldLayout? tags Libpsl.Contract.ctxTy "nwildcards" = some (32, .int .i32) :=
    hflC.field (f := "nwildcards") (o := 32) (ty := .int .i32) rfl
  have mkBase : ∀ (cblk : Block), m.blocks cb = some cblk → cblk.kind = .heap →
      ObjBlk tags cb ctxL vals cblk →
      Libpsl.Contract.heapObjectBounds tags m (.ptr cb 0) Libpsl.Contract.ctxTy ∧
      (∃ n, Libpsl.Contract.natField? tags m (.ptr cb 0) Libpsl.Contract.ctxTy "nsuffixes" = some n) ∧
      (∃ n, Libpsl.Contract.natField? tags m (.ptr cb 0) Libpsl.Contract.ctxTy "nexceptions" = some n) ∧
      (∃ n, Libpsl.Contract.natField? tags m (.ptr cb 0) Libpsl.Contract.ctxTy "nwildcards" = some n) := by
    intro cblk hcbM hck hcobj
    have hbounds : Libpsl.Contract.heapObjectBounds tags m (.ptr cb 0) Libpsl.Contract.ctxTy := by
      refine ⟨cb, cblk, rfl, hcbM, hck, ?_, ?_⟩
      · rw [inBounds_iff, hszCtx, Int64.toInt_zero]
        exact ⟨Int.le_refl 0, by have := hcobj.size; dsimp [ctxL] at this; omega⟩
      · rw [isAligned_iff, halCtx]; exact ⟨Int.le_refl 0, by decide, by simpa [ctxL] using hcobj.align⟩
    have mkNat : ∀ (fname : String) (off : Nat) (nv : Nat),
        fieldLayout? tags Libpsl.Contract.ctxTy fname = some (off, .int .i32) →
        ctxL.cellAt off = some (fname, .int .i32) →
        vals fname = some (.int .i32 (BitVec.ofInt 32 nv)) → nv ≤ 2147483647 →
        ∃ n, Libpsl.Contract.natField? tags m (.ptr cb 0) Libpsl.Contract.ctxTy fname = some n := by
      intro fname off nv hflF hcell hv hle
      refine ⟨nv, ?_⟩
      simp only [Libpsl.Contract.natField?, Libpsl.Contract.field?, hflF,
        Int64.toInt_zero, Int.zero_add, bind, Option.bind]
      rw [hcobj.read off fname (.int .i32) (.int .i32 (BitVec.ofInt 32 nv)) hcell hv m hcbM]
      simp only [IntKind.signed, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      have hto : (BitVec.ofInt 32 (nv : Int)).toInt = (nv : Int) := ofInt32_toInt_of_range (by omega)
      change (if 0 ≤ (BitVec.ofInt 32 (nv : Int)).toInt then
        some (BitVec.ofInt 32 (nv : Int)).toInt.toNat else none) = some nv
      rw [hto]; simp
    exact ⟨hbounds,
      mkNat "nsuffixes" 24 n1 hflN1 rfl hn1 hn1Le,
      mkNat "nexceptions" 28 n2 hflN2 rfl hn2 hn2Le,
      mkNat "nwildcards" 32 n3 hflN3 rfl hn3 hn3Le⟩
  rcases hCase with ⟨hdaf, hsuf, hList⟩ | ⟨db, len, hlenLt, hdaf, hdsz, hsuf, hList⟩ | ⟨vb, entries, hdaf, hsuf, hList⟩
  · -- Case 1: empty DAFSA (`dafsa = NULL`, `suffixes = NULL`)
    have hs : sobj tags .heap cb ctxL vals h := by simpa [sepList, sep_emp_right] using hList
    unfold sobj at hs
    obtain ⟨cblk, rfl, _, hck, hcobj⟩ := hs
    have hcbM : m.blocks cb = some cblk := hm cb cblk (PMem.single_self _ _)
    obtain ⟨hbounds, hN1, hN2, hN3⟩ := mkBase cblk hcbM hck hcobj
    refine ⟨hbounds, cb, rfl, .null, .null, ?_, ?_, hN1, hN2, hN3, .inl ⟨rfl, .inl rfl, ?_, ?_⟩⟩
    · simp only [Libpsl.Contract.field?, hflDaf, Int64.toInt_zero, Int.zero_add, bind, Option.bind]
      exact hcobj.read 8 "dafsa" (.ptr (.int .u8)) .null rfl hdaf m hcbM
    · simp only [Libpsl.Contract.field?, hflSuf, Int64.toInt_zero, Int.zero_add, bind, Option.bind]
      exact hcobj.read 0 "suffixes" (.ptr vectorT) .null rfl hsuf m hcbM
    · intro v _ _ ⟨hv, hfe, _⟩; subst hv; simp [Libpsl.Contract.field?] at hfe
    · intro v _ _ _ _ _ ⟨hv, hfc, _⟩; subst hv; simp [Libpsl.Contract.natField?, Libpsl.Contract.field?] at hfc
  · -- Case 2: non-empty DAFSA (`dafsa = .ptr db 0`, `suffixes = NULL`)
    obtain ⟨hC, hD, hdCD, rfl, hCp, hDp⟩ := hList
    unfold sobj at hCp
    obtain ⟨cblk, rfl, _, hck, hcobj⟩ := hCp
    have hD' : OwnedDafsaBuf db len hD := by simpa [sepList, sep_emp_right] using hDp
    obtain ⟨dblk, rfl, hdk, _, hlenLe, hbytes⟩ := hD'
    have hcbM : m.blocks cb = some cblk := hm cb cblk (PMem.union_some.mpr (.inl (PMem.single_self _ _)))
    have hne : db ≠ cb := by
      intro hEq; subst hEq
      rcases hdCD db with h1 | h2
      · simp [PMem.single] at h1
      · simp [PMem.single] at h2
    have hdbM : m.blocks db = some dblk :=
      hm db dblk (PMem.union_some.mpr (.inr ⟨by simp [PMem.single, hne], PMem.single_self _ _⟩))
    obtain ⟨hbounds, hN1, hN2, hN3⟩ := mkBase cblk hcbM hck hcobj
    have hReadD : C99.Spec.Readable m (.ptr db 0) len := by
      refine ⟨db, 0, dblk, rfl, hdbM, ?_, ?_⟩
      · rw [inBounds_iff, Int64.toInt_zero]; omega
      · intro i hi
        obtain ⟨u, hu⟩ := hbytes i hi
        exact ⟨u, by simpa [Int64.toInt_zero, Int.toNat_zero, Nat.zero_add] using hu⟩
    have hfDsz : Libpsl.Contract.natField? tags m (.ptr cb 0) Libpsl.Contract.ctxTy "dafsa_size" = some len := by
      simp only [Libpsl.Contract.natField?, Libpsl.Contract.field?, hflDsz,
        Int64.toInt_zero, Int.zero_add, bind, Option.bind]
      rw [hcobj.read 16 "dafsa_size" sizeT (.int .u64 (BitVec.ofNat 64 len)) rfl hdsz m hcbM]
      simp only [IntKind.signed, Bool.not_false, ↓reduceIte, Option.some.injEq]
      change (BitVec.ofNat 64 len).toNat = len
      rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt hlenLt
    refine ⟨hbounds, cb, rfl, .ptr db 0, .null, ?_, ?_, hN1, hN2, hN3,
      .inr ⟨rfl, (by intro h; cases h), len, hfDsz, ⟨db, dblk, rfl, hne, hdbM, hdk⟩, hReadD⟩⟩
    · simp only [Libpsl.Contract.field?, hflDaf, Int64.toInt_zero, Int.zero_add, bind, Option.bind]
      exact hcobj.read 8 "dafsa" (.ptr (.int .u8)) (.ptr db 0) rfl hdaf m hcbM
    · simp only [Libpsl.Contract.field?, hflSuf, Int64.toInt_zero, Int.zero_add, bind, Option.bind]
      exact hcobj.read 0 "suffixes" (.ptr vectorT) .null rfl hsuf m hcbM
  · -- Case 3: text-list (`dafsa = NULL`, `suffixes = .ptr vb 0`, `OwnedVec tags vb entries`)
    obtain ⟨hC, hV, hdCV, rfl, hCp, hVp⟩ := hList
    unfold sobj at hCp
    obtain ⟨cblk, rfl, _, hck, hcobj⟩ := hCp
    have hV' : OwnedVec tags vb entries hV := by simpa [sepList, sep_emp_right] using hVp
    have hcbM : m.blocks cb = some cblk := hm cb cblk (PMem.union_some.mpr (.inl (PMem.single_self _ _)))
    have hmV : ∀ b blk, hV b = some blk → m.blocks b = some blk := fun b blk hb => by
      rcases hdCV b with h1 | h2
      · exact hm b blk (PMem.union_some.mpr (.inr ⟨h1, hb⟩))
      · rw [hb] at h2; cases h2
    obtain ⟨hbounds, hN1, hN2, hN3⟩ := mkBase cblk hcbM hck hcobj
    have hVecR : Libpsl.Contract.vectorReadable tags m (.ptr vb 0) :=
      hV'.toContractVectorReadable hmV
    obtain ⟨hvbNe, habNe, hrbNe⟩ := hV'.blocks_ne_of_disj hdCV (PMem.single_self cb cblk) hmV
    refine ⟨hbounds, cb, rfl, .null, .ptr vb 0, ?_, ?_, hN1, hN2, hN3, .inl ⟨rfl, .inr ⟨hVecR, ?_⟩, ?_, ?_⟩⟩
    · simp only [Libpsl.Contract.field?, hflDaf, Int64.toInt_zero, Int.zero_add, bind, Option.bind]
      exact hcobj.read 8 "dafsa" (.ptr (.int .u8)) .null rfl hdaf m hcbM
    · simp only [Libpsl.Contract.field?, hflSuf, Int64.toInt_zero, Int.zero_add, bind, Option.bind]
      exact hcobj.read 0 "suffixes" (.ptr vectorT) (.ptr vb 0) rfl hsuf m hcbM
    · intro v vb' ⟨hv, hbz⟩; subst hv
      simp only [Libpsl.Contract.blockAtZero?, beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hbz
      subst hbz; exact hvbNe
    · intro v ents eb ⟨hv, hfe, hbz⟩; subst hv; exact habNe ents eb hfe hbz
    · intro v ents cnt i rule rb ⟨hv, hfc, hfe, hi, hsl, hbz⟩; subst hv
      exact hrbNe ents cnt i rule rb hfc hfe hi hsl hbz

/-! ## 4. `psl_load_fp` and `psl_load_file` Specifications -/

def pslLoadFpSpec (isOpen : Stdio.OpenStream) (eBlk? : Option BlockId) (tags : TypeEnv) : FnSpec where
  paramTys := [fileP]
  retTy := .ptr (.typedef "psl_ctx_t" (.structTy "psl_ctx_st"))
  ghost := Option BlockId
  pre := fun g args h =>
    (match g with | none => args = [.null] | some fb => args = [.ptr fb 0]) ∧ sepList [] h
  ro := fun g _ F =>
    match g with
    | none => True
    | some fb => FStream isOpen F fb ∧ NoGlobalAt eBlk? F
  post := fun _ _ rv h =>
    (rv = .null ∧ sepList [] h) ∨
    (∃ cb, rv = .ptr cb 0 ∧ sepList [OwnedLoadedCtx tags cb] h)

def pslLoadFileSpec (eBlk? : Option BlockId) (tags : TypeEnv) : FnSpec where
  paramTys := [strP]
  retTy := .ptr (.typedef "psl_ctx_t" (.structTy "psl_ctx_st"))
  ghost := Option StrG
  pre := fun g args h =>
    (match g with | none => args = [.null] | some sg => args = [.ptr sg.b (Int64.ofInt sg.o)]) ∧
    sepList [] h
  ro := fun g _ F =>
    match g with
    | none => True
    | some sg => FStr F sg.b sg.o sg.n ∧ NoGlobalAt eBlk? F
  post := fun _ _ rv h =>
    (rv = .null ∧ sepList [] h) ∨
    (∃ cb, rv = .ptr cb 0 ∧ sepList [OwnedLoadedCtx tags cb] h)

/-! ## 5. `fopenLitSpec` & `psl_load_file` Body Proof -/

structure FopenLitG where
  b1 : BlockId
  o1 : Int
  n1 : Nat
  b2 : BlockId
  mode : String

/-- `fopen(fname, mode)` consuming a read-only string literal `roStrLit b2 mode` (dropped on
return) and reading `fname` from `F`. -/
def fopenLitSpec (isOpen : Stdio.OpenStream) (eBlk? : Option BlockId) : FnSpec where
  paramTys := [strP, strP]
  retTy := fileP
  ghost := FopenLitG
  pre := fun g args h =>
    args = [.ptr g.b1 (Int64.ofInt g.o1), .ptr g.b2 0] ∧
    (∀ j, j < g.mode.utf8ByteSize → (g.mode.toUTF8[j]?).getD 0 ≠ 0) ∧
    sepList [roStrLit g.b2 g.mode] h
  ro := fun g _ F => FStr F g.b1 g.o1 g.n1 ∧ NoGlobalAt eBlk? F
  post := fun _ _ rv h =>
    (rv = .null ∧ sepList [] h) ∨
    (∃ b, rv = .ptr b 0 ∧ sepList [streamTok isOpen .heap b] h)

private theorem cString_of_roStrLit {m : Mem} {b : BlockId} {str : String} {blk : Block}
    (hb : m.blocks b = some blk) (hsz : blk.size = str.utf8ByteSize + 1)
    (hbytes : ∀ i, i < str.utf8ByteSize + 1 → blk.bytes i = .byte ((str.toUTF8[i]?).getD 0))
    (hnoNul : ∀ j, j < str.utf8ByteSize → (str.toUTF8[j]?).getD 0 ≠ 0) :
    C99.Spec.CString m (.ptr b 0) := by
  have hsb : StrBlk blk 0 str.utf8ByteSize := by
    refine ⟨by omega, ?_, ?_⟩
    · intro j hj
      exact ⟨(str.toUTF8[j]?).getD 0, by simpa [Int.toNat_zero, Nat.zero_add] using hbytes j (by omega),
        hnoNul j hj⟩
    · have hnone : str.toUTF8[str.utf8ByteSize]? = none := by
        change str.toUTF8.data[str.utf8ByteSize]? = none
        exact Array.getElem?_eq_none (Nat.le_refl _)
      have hlast := hbytes str.utf8ByteSize (Nat.lt_succ_self _)
      rw [hnone] at hlast
      simpa only [Int.toNat_zero, Nat.zero_add, Option.getD_none] using hlast
  have h0 : Int64.ofInt 0 = 0 := by decide
  have hlen := strlenAt_of_block hb (Int.le_refl 0) hsb
  rw [h0] at hlen
  exact ⟨b, 0, str.utf8ByteSize, rfl, hlen⟩

theorem fopen_lit_errno_fnValid {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {G : PMem}
    {isOpen : Stdio.OpenStream} {eBlk : BlockId}
    (htf : Stdio.TokenFrame isOpen)
    (hnfn : prog.fns "fopen" = none)
    (hok : ∀ args m os ret m' os', ext "fopen" args m os (.ok ret m' os') →
      os.errnoBlk = eBlk ∧ IsGlobalAt eBlk m ∧ Stdio.Step isOpen "fopen" args m os ret m' os')
    (hub : ∀ args m os, ext "fopen" args m os .ub →
      ¬ Stdio.ValidCall isOpen "fopen" args m) (n : Nat) :
    FnValid prog cfg ext G n "fopen" (fopenLitSpec isOpen (some eBlk)) := by
  intro j _ s fnTy argVals fs ctx env blks m os k args g h F hd hsig hco hpre hro hH _ hk
  obtain ⟨rfl, hnoNul, hl⟩ := hpre
  have hlit : roStrLit g.b2 g.mode h := by simpa [sepList, sep_emp_right] using hl
  obtain ⟨blk2, rfl, _, _, hsz2, hbytes2⟩ := hlit
  have hb2 : m.blocks g.b2 = some blk2 := hH.2 g.b2 blk2 (.inl (PMem.single_self _ _))
  have hcs2 : C99.Spec.CString m (.ptr g.b2 0) := cString_of_roStrLit hb2 hsz2 hbytes2 hnoNul
  have hH0 : Holds m PMem.empty F := ⟨fun _ => .inl rfl, fun x bx hx => by
    rcases hx with h1 | h2
    · cases h1
    · exact hH.2 x bx (.inr h2)⟩
  obtain ⟨h01, blk1, hF1, hsb1⟩ := hro.1
  have hb1 : m.blocks g.b1 = some blk1 := hH0.2 g.b1 blk1 (.inr hF1)
  have hcs1 : C99.Spec.CString m (.ptr g.b1 (Int64.ofInt g.o1)) :=
    ⟨g.b1, Int64.ofInt g.o1, g.n1, rfl, strlenAt_of_block hb1 h01 hsb1⟩
  refine SafeN.of_call_ext hd hnfn hsig hco ?_ ?_
  · intro hbad
    exact hub _ m os hbad ⟨hcs1, hcs2⟩
  · intro ret m' os' hext
    obtain ⟨hos, hgl, hstep⟩ := hok _ _ _ _ _ _ hext
    generalize hfn : "fopen" = fn at hstep
    generalize ha : [Val.ptr g.b1 (Int64.ofInt g.o1), Val.ptr g.b2 0] = args' at hstep
    cases hstep with
    | fopen_fail _ _ _ _ _ _ _ herr =>
      rcases herr with rfl | ⟨e, _, _, hwr⟩
      · exact hk _ _ _ PMem.empty (.inl ⟨rfl, rfl⟩) hH0
      · have hH' := holds_after_writeErrno_nonglob hos hgl (fun _ h0 => by cases h0) hro.2 hH0 hwr
        exact hk _ _ _ PMem.empty (.inl ⟨rfl, rfl⟩) hH'
    | fopen_ok _ _ _ _ _ _ _ b halloc hh =>
      have hbid : b = m.nextBlock := (congrArg Prod.fst halloc).symm
      have hm' : m' = (m.alloc 1 1 .rw .heap 0 (fun _ => .undef) (by decide) (by decide) (by decide)).2 :=
        (congrArg Prod.snd halloc).symm
      subst hbid hm'
      have hblk := alloc_blocks_eq m 1 1 .rw .heap 0 (fun _ => .undef) (by decide) (by decide) (by decide)
      obtain ⟨hH', _⟩ := hH0.add_fresh (m.fresh _ (Nat.le_refl _))
        (fun x hne => alloc_blocks_ne _ _ _ _ _ _ _ _ _ _ hne) hblk
      rw [PMem.union_empty_right] at hH'
      have hop : isOpen (memOfBlock m.nextBlock _) m.nextBlock :=
        (htf (by rw [hblk, memOfBlock_blocks])).mp hh
      exact hk _ _ _ _ (.inr ⟨m.nextBlock, rfl,
        by simp only [sepList, sep_emp_right]; exact ⟨_, rfl, rfl, hop⟩⟩) hH'
    | _ => exact absurd hfn (by decide)

def loadFileCallees : List String := ["fopen", "psl_load_fp", "fclose"]

structure LoadFileLinked (prog : Prog) : Prop where
  no_enum : ∀ x, x ∈ loadFileCallees → enumConst? prog.tags x = none
  unbound : ∀ x, x ∈ loadFileCallees →
    (prog.fnStatics "psl_load_file" ++ prog.globalEnv).lookup x = none
  proto_fopen : prog.fnProtos "fopen" = some (fileP, [strP, strP], false)
  proto_psl_load_fp : prog.fnProtos "psl_load_fp" =
    some (.ptr (.typedef "psl_ctx_t" (.structTy "psl_ctx_st")), [fileP], false)
  proto_fclose : prog.fnProtos "fclose" = some (.int .i32, [fileP], false)

def loadFileSpecs (isOpen : Stdio.OpenStream) (eBlk? : Option BlockId) (tags : TypeEnv) :
    List (String × FnSpec) :=
  [("fopen", fopenLitSpec isOpen eBlk?),
   ("psl_load_fp", pslLoadFpSpec isOpen eBlk? tags),
   ("fclose", fcloseSpec isOpen eBlk?)]

def loadFileΓ (isOpen : Stdio.OpenStream) (eBlk? : Option BlockId) (tags : TypeEnv) : SpecTable :=
  fun f => (loadFileSpecs isOpen eBlk? tags).lookup f

theorem ownedLoadedCtx_nonGlobal {tags : TypeEnv} {cb : BlockId} :
    NonGlobalAtom (OwnedLoadedCtx tags cb) := by
  intro h hc b blk hb
  obtain ⟨vals, _, _, _, hCase⟩ := hc
  rcases hCase with ⟨_, _, hList⟩ | ⟨db, len, _, _, _, _, hList⟩ | ⟨vb, entries, _, _, hList⟩
  · have hs : sobj tags .heap cb ctxL vals h := by simpa [sepList, sep_emp_right] using hList
    exact sobj_nonGlobal (by decide) h hs b blk hb
  · obtain ⟨h1, h2, _, rfl, hs, hd⟩ := hList
    have hd' : OwnedDafsaBuf db len h2 := by simpa [sepList, sep_emp_right] using hd
    rcases PMem.union_some.mp hb with h1' | ⟨_, h2'⟩
    · exact sobj_nonGlobal (by decide) h1 hs b blk h1'
    · obtain ⟨dblk, rfl, hdk, _⟩ := hd'
      by_cases hEq : b = db
      · subst hEq; rw [PMem.single_self] at h2'; cases h2'; rw [hdk]; decide
      · simp [PMem.single, hEq] at h2'
  · obtain ⟨h1, h2, _, rfl, hs, hv⟩ := hList
    have hv' : OwnedVec tags vb entries h2 := by simpa [sepList, sep_emp_right] using hv
    rcases PMem.union_some.mp hb with h1' | ⟨_, h2'⟩
    · exact sobj_nonGlobal (by decide) h1 hs b blk h1'
    · exact ownedVec_nonGlobal h2 hv' b blk h2'

set_option maxHeartbeats 1200000 in
theorem psl_load_file_body {prog : Prog} {ext : ExtHandler} {G : PMem}
    {isOpen : Stdio.OpenStream} {eBlk? : Option BlockId}
    (hL : LoadFileLinked prog) (n : Nat)
    (hΓ : TableValid prog strictC17 ext G (loadFileΓ isOpen eBlk? prog.tags) n) :
    BodyValid prog strictC17 ext G n "psl_load_file" pslTU_fn_psl_load_file
      (pslLoadFileSpec eBlk? prog.tags) := by
  have hp_fopen := hL.proto_fopen
  have hp_load := hL.proto_psl_load_fp
  have hp_fclose := hL.proto_fclose
  have he_fopen := hL.no_enum "fopen" (by simp [loadFileCallees])
  have he_load := hL.no_enum "psl_load_fp" (by simp [loadFileCallees])
  have he_fclose := hL.no_enum "fclose" (by simp [loadFileCallees])
  have hu_fopen := hL.unbound "fopen" (by simp [loadFileCallees])
  have hu_load := hL.unbound "psl_load_fp" (by simp [loadFileCallees])
  have hu_fclose := hL.unbound "fclose" (by simp [loadFileCallees])
  c_intro
  cases g with
  | none =>
    obtain ⟨rfl, hl⟩ := hpre
    refine body_enter (atoms0 := []) rfl rfl ⟨⟨_, rfl⟩, trivial⟩ hco hH hl ?_
    intro m1 hS
    c_steps
    c_exit (fun _ hl => .inl ⟨rfl, hl⟩)
  | some sg =>
    obtain ⟨fb, fo, fn⟩ := sg
    obtain ⟨rfl, hl⟩ := hpre
    obtain ⟨hFStr, hNoGlob⟩ := hro
    refine body_enter (atoms0 := []) rfl rfl ⟨⟨_, rfl⟩, trivial⟩ hco hH hl ?_
    intro m1 hS
    -- Allocate `FILE *fp; psl_ctx_t *psl = NULL;`, pass `if (!fname)` (false), call `fopen(fname, "rb")`
    c_steps
    c_fn_name []
    iterate 3 c_step_core
    refine SafeN.str_lit_cstr (str := "rb") (by decide) hS ?_
    intro bRb m2 hS
    c_steps
    c_call_lend [0] (⟨fb, fo, fn, bRb, "rb"⟩ : FopenLitG)
      (fun _ hl => ⟨rfl, by dsimp only; intro j hj; match j with | 0 => decide | 1 => decide | j + 2 => exact absurd hj (by change ¬ j + 2 < 2; omega), hl⟩)
      (fun _ hl2 hsub =>
        ⟨hFStr.mono hsub,
         noGlobalAt_of_sepList hl2
           (show AllNonGlobal _ from ⟨slot_nonGlobal (by decide), slot_nonGlobal (by decide),
             slot_nonGlobal (by decide), trivial⟩) hNoGlob⟩)
    obtain ⟨wFo, hFoPost, hre⟩ := hS.head_elim
    rcases hFoPost with ⟨rfl, hlEmp⟩ | ⟨bFp, rfl, hlTok⟩
    · -- `fopen` returned NULL: skip `if`, `return psl;` (= NULL)
      replace hS := (hre emp hlEmp).drop_emp (fun _ hh => hh)
      clear hre hlEmp
      c_steps
      c_exit (fun _ hl => .inl ⟨rfl, hl⟩)
    · -- `fopen` returned `.ptr bFp 0` with `streamTok isOpen .heap bFp`
      replace hS := St.flat_head (hre _ hlTok)
      clear hre hlTok; simp only [List.cons_append, List.nil_append] at hS
      -- Atoms: 0:streamTok bFp, 1:slot bPsl, 2:slot bFpSlot, 3:slot bFname
      c_steps
      -- `psl = psl_load_fp(fp);` lending `streamTok` (idx 0)
      c_fn_name []
      c_steps
      c_call_lend [] (some bFp) (fun _ hl => ⟨rfl, hl⟩)
        (fun hLent hl2 _ =>
          ⟨streamTok_fStream hl2 (i := 0) rfl (fun x bx hx => PMem.union_some.mpr (.inl hx)),
           noGlobalAt_of_sepList hl2
             (show AllNonGlobal _ from ⟨streamTok_nonGlobal (by decide), slot_nonGlobal (by decide),
               slot_nonGlobal (by decide), slot_nonGlobal (by decide), trivial⟩) hNoGlob⟩)
      obtain ⟨wLd, hLdPost, hre⟩ := hS.head_elim
      rcases hLdPost with ⟨rfl, hlEmp⟩ | ⟨cb, rfl, hlCtx⟩
      · -- `psl_load_fp` returned NULL: `fclose(fp); return NULL;`
        replace hS := (hre emp hlEmp).drop_emp (fun _ hh => hh)
        clear hre hlEmp
        c_steps
        c_fn_name []
        c_steps
        c_call_lend [0] bFp (fun _ hl => ⟨rfl, hl⟩)
          (fun _ hl2 _ => noGlobalAt_of_sepList hl2
            (show AllNonGlobal _ from ⟨slot_nonGlobal (by decide), slot_nonGlobal (by decide),
              slot_nonGlobal (by decide), trivial⟩) hNoGlob)
        c_open ⟨⟨_, rfl⟩, hl⟩
        c_steps
        c_exit (fun _ hl => .inl ⟨rfl, hl⟩)
      · -- `psl_load_fp` returned `.ptr cb 0` with `OwnedLoadedCtx prog.tags cb`
        replace hS := St.flat_head (hre _ hlCtx)
        clear hre hlCtx; simp only [List.cons_append, List.nil_append] at hS
        -- Atoms: 0:OwnedLoadedCtx cb, 1:streamTok bFp, 2:slot bPsl, 3:slot bFpSlot, 4:slot bFname
        c_steps
        c_fn_name []
        c_steps
        c_call_lend [1] bFp (fun _ hl => ⟨rfl, hl⟩)
          (fun _ hl2 _ => noGlobalAt_of_sepList hl2
            (show AllNonGlobal _ from ⟨ownedLoadedCtx_nonGlobal, slot_nonGlobal (by decide),
              slot_nonGlobal (by decide), slot_nonGlobal (by decide), trivial⟩) hNoGlob)
        c_open ⟨⟨_, rfl⟩, hl⟩
        c_steps
        c_exit (fun _ hl => .inr ⟨cb, rfl, hl⟩)

/-! ## 6. `psl_load_fp` Helpers, Linked Record, and Body Proof -/

theorem fstr_shift {F : PMem} {b : BlockId} {o : Int} {n k : Nat}
    (hf : FStr F b o n) (hk : k ≤ n) : FStr F b (o + k) (n - k) := by
  obtain ⟨h0, blk, hFb, hsz, hnz, hnul⟩ := hf
  refine ⟨by omega, blk, hFb, by omega, ?_, ?_⟩
  · intro j hj
    have h1 : (o + k).toNat + j = o.toNat + (k + j) := by omega
    rw [h1]; exact hnz (k + j) (by omega)
  · have h2 : (o + k).toNat + (n - k) = o.toNat + n := by omega
    rw [h2]; exact hnul

theorem arr_fstr_sub {tags : TypeEnv} {atoms : List HProp} {i : Nat} {kd : AllocKind}
    {b : BlockId} {cap pIdx lIdx : Nat} {vals : Nat → Option Val} {h F' : PMem}
    (hl : sepList atoms h) (hi : nth? atoms i = some (arr tags kd b (.int .i8) cap vals))
    (hle : pIdx ≤ lIdx) (hlt : lIdx < cap)
    (hz : ∃ x : BitVec 8, vals lIdx = some (.int .i8 x) ∧ x.toNat = 0)
    (hnz : ∀ j, pIdx ≤ j → j < lIdx → ∃ x : BitVec 8, vals j = some (.int .i8 x) ∧ x.toNat ≠ 0)
    (hsub : ∀ b' blk, h b' = some blk → F' b' = some blk) :
    FStr F' b pIdx (lIdx - pIdx) := by
  obtain ⟨h1, h2, _, rfl, harr, _⟩ := (sepList_nth hi).mp hl
  unfold arr at harr
  obtain ⟨blk, rfl, hsz, _, _, _, hval⟩ := harr
  have hF : F' b = some blk := hsub b blk (PMem.union_some.mpr (.inl (PMem.single_self _ _)))
  have hby : ByteTy (.int .i8) .i8 := ⟨rfl, rfl⟩
  rw [hby.sizeof tags, Nat.mul_one] at hsz
  obtain ⟨xz, hxz, hxz0⟩ := hz
  obtain ⟨uz, huz, hxuz⟩ := byte_of_elem (tags := tags) (b := b) hby (by omega : lIdx < blk.size)
    (fun m hm => hval lIdx _ hlt hxz m hm)
  have huz0 : uz = 0 := hxuz.mp hxz0
  refine ⟨Int.natCast_nonneg pIdx, blk, hF, by simp only [Int.toNat_natCast]; omega, ?_, ?_⟩
  · intro j hj
    obtain ⟨xj, hxj, hxjNe⟩ := hnz (pIdx + j) (by omega) (by omega)
    obtain ⟨uj, huj, hxuj⟩ := byte_of_elem (tags := tags) (b := b) hby (by omega : pIdx + j < blk.size)
      (fun m hm => hval (pIdx + j) _ (by omega) hxj m hm)
    exact ⟨uj, by simpa [Int.toNat_natCast] using huj, fun h0 => hxjNe (hxuj.mpr h0)⟩
  · have hpos : (pIdx : Int).toNat + (lIdx - pIdx) = lIdx := by simp only [Int.toNat_natCast]; omega
    rw [hpos, huz, huz0]

theorem arr_fbytes_isStr {tags : TypeEnv} {atoms : List HProp} {i : Nat} {kd : AllocKind}
    {b : BlockId} {cap sn : Nat} {vals : Nat → Option Val} {h F' : PMem}
    (hl : sepList atoms h) (hi : nth? atoms i = some (arr tags kd b (.int .i8) cap vals))
    (hsn : sn < cap) (hstr : IsStr vals sn)
    (hsub : ∀ b' blk, h b' = some blk → F' b' = some blk)
    {k : Nat} (hk : k ≤ sn + 1) :
    FBytes F' b 0 k := by
  have hcs := arr_cstr hl hi ⟨rfl, rfl⟩ hsn hstr.1 hstr.2 hsub
  obtain ⟨h0, blk, hF, hsz, hnz, hnul⟩ := hcs.fstr
  refine ⟨h0, blk, hF, by omega, fun j hj => ?_⟩
  by_cases hlt : j < sn
  · obtain ⟨u, hu, _⟩ := hnz j hlt; exact ⟨u, hu⟩
  · have hjEq : j = sn := by omega
    subst hjEq; exact ⟨0, hnul⟩

theorem rawBlk_fbytes_init {atoms : List HProp} {i : Nat} {kd : AllocKind}
    {b : BlockId} {blk : Block} {len : Nat} {h F' : PMem}
    (hl : sepList atoms h) (hi : nth? atoms i = some (rawBlk kd b blk))
    (hsub : ∀ b' blk', h b' = some blk' → F' b' = some blk')
    (hlen : len ≤ blk.size)
    (hinit : ∀ j, j < len → ∃ u : UInt8, blk.bytes j = .byte u) :
    FBytes F' b 0 len := by
  obtain ⟨h1, h2, _, rfl, ⟨rfl, _, _⟩, _⟩ := (sepList_nth hi).mp hl
  refine ⟨Int.le_refl 0, blk, hsub b blk (PMem.union_some.mpr (.inl (PMem.single_self _ _))),
    by simp only [Int.toNat_zero, Nat.zero_add]; exact hlen, fun j hj => ?_⟩
  simpa [Int.toNat_zero, Nat.zero_add] using hinit j hj

theorem arr_to_rawBlk_in_frame {tags : TypeEnv} {atoms : List HProp} {i : Nat} {kd : AllocKind}
    {b : BlockId} {cap : Nat} {vals : Nat → Option Val} {h F' : PMem}
    (hl : sepList atoms h) (hi : nth? atoms i = some (arr tags kd b (.int .i8) cap vals))
    (hsub : ∀ b' blk, h b' = some blk → F' b' = some blk) :
    ∃ blk, F' b = some blk ∧ cap ≤ blk.size := by
  obtain ⟨h1, h2, _, rfl, harr, _⟩ := (sepList_nth hi).mp hl
  unfold arr at harr
  obtain ⟨blk, rfl, hsz, _, _, _, _⟩ := harr
  have hby : ByteTy (.int .i8) .i8 := ⟨rfl, rfl⟩
  rw [hby.sizeof tags, Nat.mul_one] at hsz
  exact ⟨blk, hsub b blk (PMem.union_some.mpr (.inl (PMem.single_self _ _))), hsz⟩

theorem rawBlk_to_heapBlock {b : BlockId} {blk : Block} {h : PMem}
    (hr : rawBlk .heap b blk h) : heapBlock b blk.size h := by
  obtain ⟨rfl, hkind, hperm⟩ := hr
  exact ⟨blk, rfl, hkind, hperm, rfl⟩

/-- Step pointer addition `p + idx` for a `u8 *` pointing to base of a `rawBlk`. -/
theorem SafeN.rawBlk_ptr_add_u8 {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler}
    {n : Nat} {kd : AllocKind} {b : BlockId} {blk : Block} {pty ity : CTy}
    {bv : BitVec 64} {idx : Nat} {i : Nat} {atoms : List HProp} {F : PMem}
    {fs : List ExprFrame} {ctx : ExprCtx} {mods : ModSet} {env : Env} {blks : List BlockId}
    {m : Mem} {os : OSState} {kc : Cont}
    (hS : St m atoms F) (hi : nth? atoms i = some (rawBlk kd b blk))
    (hpty : pty.unqual = .ptr (.int .u8)) (_hity : ity.intKind? = some .u64)
    (hbv : bv.toNat = idx) (hle : idx ≤ blk.size)
    (hk : SafeN prog cfg ext n
      (.running (.expr (.ret (.rval (.ptr b (Int64.ofInt (idx : Int))) pty.unqual) fs) ctx mods)
        env blks m os kc)) :
    SafeN prog cfg ext n
      (.running (.expr (.ret (.rval (.int .u64 bv) ity)
        (.binRhsF .add (.ptr b 0) pty :: fs)) ctx mods) env blks m os kc) := by
  obtain ⟨_, _, ⟨rfl, _, _⟩, _, _, hH⟩ := hS.focus hi
  have hbm : m.blocks b = some blk := hH.block (PMem.union_some.mpr (.inl (PMem.single_self _ _)))
  have hsz1 : sizeofTy prog.tags (.int .u8) = 1 := sizeofTy_scalar prog.tags (sk := .int .u8) rfl
  have hadd : evalPtrAdd cfg prog.tags m (.ptr b 0) (.int .u8) (idx : Int) =
      some (.ptr b (Int64.ofInt (idx : Int))) := by
    have hmax : (max 1 (sizeofTy prog.tags (.int .u8) : Int) : Int) = 1 := by rw [hsz1]; rfl
    have := evalPtrAdd_base (cfg := cfg) (tags := prog.tags) (el := .int .u8)
      (idx := (idx : Int)) hbm (by rw [hmax]; omega) (by rw [hmax]; omega)
    rw [hmax, Int.mul_one] at this
    exact this
  have hptr : pty.isPtr = true := by simp [CTy.isPtr, hpty]
  have hval : valAsInt? (.int .u64 bv) = some (.u64, (idx : Int)) := by
    change some (IntKind.u64, (bv.toNat : Int)) = _
    rw [hbv]
  have hbin : applyBinary cfg prog.tags m .add (.ptr b 0) pty (.int .u64 bv) ity =
      some (.ptr b (Int64.ofInt (idx : Int)), pty.unqual) := by
    unfold applyBinary
    simp only [hptr, Bool.true_or, ↓reduceIte, hpty, hval, hadd]
    rfl
  exact SafeN.binop hbin hk

/-- Step pointer subtraction `p2 - p1` for two `char *` pointers into the same `arr`. -/
theorem SafeN.arr_ptr_sub_i8 {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler}
    {n : Nat} {kd : AllocKind} {b : BlockId} {cap o1 o2 : Nat} {vals : Nat → Option Val}
    {pty1 pty2 : CTy} {i : Nat} {atoms : List HProp} {F : PMem}
    {fs : List ExprFrame} {ctx : ExprCtx} {mods : ModSet} {env : Env} {blks : List BlockId}
    {m : Mem} {os : OSState} {kc : Cont}
    (hS : St m atoms F) (hi : nth? atoms i = some (arr prog.tags kd b (.int .i8) cap vals))
    (hpty1 : pty1.unqual = .ptr (.int .i8)) (hpty2 : pty2.unqual = .ptr (.int .i8))
    (hle : o1 ≤ o2) (hlt : o2 ≤ cap)
    (hk : SafeN prog cfg ext n
      (.running (.expr (.ret (.rval (.int .i64 (BitVec.ofInt 64 ((o2 - o1 : Nat) : Int))) (.int .i64)) fs)
        ctx mods) env blks m os kc)) :
    SafeN prog cfg ext n
      (.running (.expr (.ret (.rval (.ptr b (Int64.ofInt (o1 : Int))) pty2)
        (.binRhsF .sub (.ptr b (Int64.ofInt (o2 : Int))) pty1 :: fs)) ctx mods)
        env blks m os kc) := by
  obtain ⟨_, _, harr, _, _, hH⟩ := hS.focus hi
  unfold arr at harr
  obtain ⟨blk, rfl, hsz, _, _, _, _⟩ := harr
  have hbm : m.blocks b = some blk := hH.block (PMem.union_some.mpr (.inl (PMem.single_self _ _)))
  have hsz1 : sizeofTy prog.tags (.int .i8) = 1 := sizeofTy_scalar prog.tags (sk := .int .i8) rfl
  rw [hsz1, Nat.mul_one] at hsz
  have ho1 : (Int64.ofInt (o1 : Int)).toInt = (o1 : Int) :=
    ofNat_off_toInt (o := o1) (n := blk.size) (by omega) blk.sizeLt
  have ho2 : (Int64.ofInt (o2 : Int)).toInt = (o2 : Int) :=
    ofNat_off_toInt (o := o2) (n := blk.size) (by omega) blk.sizeLt
  have hdiff : (o2 : Int) - (o1 : Int) = ((o2 - o1 : Nat) : Int) := by omega
  have hlim := blk.sizeLt
  have hptr1 : pty1.isPtr = true := by simp [CTy.isPtr, hpty1]
  have hptr2 : pty2.isPtr = true := by simp [CTy.isPtr, hpty2]
  have hbin : applyBinary cfg prog.tags m .sub
      (.ptr b (Int64.ofInt (o2 : Int))) pty1 (.ptr b (Int64.ofInt (o1 : Int))) pty2 =
      some (.int .i64 (BitVec.ofInt 64 ((o2 - o1 : Nat) : Int)), .int .i64) := by
    unfold applyBinary evalPtrDiff
    have hmax : (max 1 (sizeofTy prog.tags (.int .i8) : Int) : Int) = 1 := by rw [hsz1]; rfl
    have hin1 : 0 ≤ (o1 : Int) ∧ (o1 : Int) ≤ blk.size := by omega
    have hin2 : 0 ≤ (o2 : Int) ∧ (o2 : Int) ≤ blk.size := by omega
    have hrng : IntKind.i64.inRange ((o2 - o1 : Nat) : Int) = true := by
      simp only [IntKind.inRange, IntKind.minVal, IntKind.maxVal, IntKind.signed, IntKind.bits,
        Bool.and_eq_true, decide_eq_true_eq, ↓reduceIte]
      rw [ptrDiffLimit_val] at hlim; omega
    simp only [hptr1, hptr2, Bool.true_or, Bool.true_and, ↓reduceIte, hpty1,
      beq_self_eq_true, hbm, ho1, ho2, hmax, Int.ediv_one, Int.emod_one, hdiff,
      Bool.and_eq_true, decide_eq_true_eq, hin1.1, hin1.2, hin2.1, hin2.2, and_self, guard_true,
      ofIntExact, IntKind.signed, hrng, bind, Option.bind, Option.map_some]
    rfl
  exact SafeN.binop hbin hk

/-- Step `psl->utf8 = v` on `sobj prog.tags .heap cb ctxFullL vals` for any `i32` value `v`. -/
theorem SafeN.ctxFull_assign_utf8 {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler}
    {n : Nat} {cb : BlockId} {vals : String → Option Val} {oldU : BitVec 8}
    {v : BitVec 32} {vty : CTy} {i : Nat} {atoms : List HProp} {F : PMem}
    {fs : List ExprFrame} {ctx : ExprCtx} {mods : ModSet} {env : Env} {blks : List BlockId}
    {m : Mem} {os : OSState} {kc : Cont}
    (hS : St m atoms F) (hi : nth? atoms i = some (sobj prog.tags .heap cb ctxFullL vals))
    (hutf : vals "utf8_byte" = some (.int .u8 oldU))
    (hmods : mods.conflicts cb (Int64.ofInt 36) (sizeofTy prog.tags (.bitField (.int .u32) 1 0)) = false)
    (hk : ∀ newU cv m', St m' (replaceAt atoms i (sobj prog.tags .heap cb ctxFullL
        (setFld vals "utf8_byte" (some (.int .u8 newU))))) F →
      SafeN prog cfg ext n
        (.running (.expr (.ret (.rval cv (.bitField (.int .u32) 1 0)) fs) ctx
          (⟨cb, Int64.ofInt 36, sizeofTy prog.tags (.bitField (.int .u32) 1 0)⟩ :: mods))
          env blks m' os kc)) :
    SafeN prog cfg ext n
      (.running (.expr (.ret (.rval (.int .i32 v) vty)
        (.assignRhsF .eq cb (Int64.ofInt 36) (.bitField (.int .u32) 1 0) :: fs)) ctx mods)
        env blks m os kc) := by
  have hcv : bitFieldVal (.int .u32) 1 (bitFieldBits (.int .u32) 1 v.toInt) =
      some (.int .i32 (BitVec.ofInt 32 (bitFieldBits (.int .u32) 1 v.toInt : Int))) := by
    simp [bitFieldVal, CTy.unqual, CTy.intKind?, IntKind.signed, IntKind.bits, ofIntCast]
  refine SafeN.bf_assign (o := 36) (f := "utf8_byte") (cty := .int .u8)
    (base := .int .u32) (w := 1) (sh := 0) (x := oldU)
    (cv := .int .i32 (BitVec.ofInt 32 (bitFieldBits (.int .u32) 1 v.toInt : Int)))
    rfl rfl hS hi rfl rfl rfl hutf (by decide) (by decide) hmods rfl hcv rfl ?_
  intro m' hS'
  exact hk _ _ m' hS'

def loadFpCallees : List String :=
  ["calloc", "fgets", "strlen", "strncmp", "atoi", "malloc", "memcpy", "fread", "realloc",
   "GetUtfMode", "psl_idna_open", "vector_alloc", "strchr", "feof", "isspace_ascii",
   "strstr", "suffix_init", "vector_add", "vector_get", "add_punycode_if_needed",
   "vector_sort", "suffix_merge_duplicates", "psl_idna_close", "psl_free",
   "suffix_compare_array"]

structure LoadFpLinked (prog : Prog) (bBuiltin : BlockId) : Prop where
  no_enum : ∀ x, x ∈ loadFpCallees → enumConst? prog.tags x = none
  unbound : ∀ x, x ∈ loadFpCallees →
    (prog.fnStatics "psl_load_fp" ++ prog.globalEnv).lookup x = none
  ctx_layout : HasLayout prog.tags (.structTy "psl_ctx_st") ctxL
  ctx_size : sizeofTy prog.tags (.typedef "psl_ctx_t" (.structTy "psl_ctx_st")) = 40
  ctx_utf8 : fieldLayout? prog.tags (.structTy "psl_ctx_st") "utf8" =
    some (36, .bitField (.int .u32) 1 0)
  proto_calloc : prog.fnProtos "calloc" = some (.ptr .void, [sizeT, sizeT], false)
  proto_fgets : prog.fnProtos "fgets" =
    some (.ptr (.int .i8), [.ptr (.int .i8), .int .i32, fileP], false)
  proto_strlen : prog.fnProtos "strlen" = some (.int .u64, [strP], false)
  proto_strncmp : prog.fnProtos "strncmp" = some (.int .i32, [strP, strP, sizeT], false)
  proto_atoi : prog.fnProtos "atoi" = some (.int .i32, [strP], false)
  proto_malloc : prog.fnProtos "malloc" = some (.ptr .void, [sizeT], false)
  proto_memcpy : prog.fnProtos "memcpy" =
    some (.ptr .void, [.ptr .void, .ptr (.const_ .void), sizeT], false)
  proto_fread : prog.fnProtos "fread" =
    some (.int .u64, [.ptr .void, sizeT, sizeT, fileP], false)
  proto_realloc : prog.fnProtos "realloc" =
    some (.ptr .void, [.ptr .void, sizeT], false)
  proto_GetUtfMode : prog.fnProtos "GetUtfMode" =
    some (.int .i32, [.ptr (.const_ (.int .u8)), sizeT], false)
  proto_psl_idna_open : prog.fnProtos "psl_idna_open" = some (idnaP, [], false)
  proto_vector_alloc : prog.fnProtos "vector_alloc" =
    some (.ptr vectorT, [.int .i32, cmpT], false)
  proto_strchr : prog.fnProtos "strchr" =
    some (.ptr (.int .i8), [strP, .int .i32], false)
  proto_feof : prog.fnProtos "feof" = some (.int .i32, [fileP], false)
  proto_isspace_ascii : prog.fnProtos "isspace_ascii" =
    some (.int .i32, [.const_ (.int .i8)], false)
  proto_strstr : prog.fnProtos "strstr" =
    some (.ptr (.int .i8), [strP, strP], false)
  proto_suffix_init : prog.fnProtos "suffix_init" =
    some (.int .i32, [.ptr entryT, strP, sizeT], false)
  proto_vector_add : prog.fnProtos "vector_add" =
    some (.int .i32, [.ptr vectorT, .ptr (.const_ entryT)], false)
  proto_vector_get : prog.fnProtos "vector_get" =
    some (.ptr entryT, [.ptr (.const_ vectorT), .int .i32], false)
  proto_add_punycode : prog.fnProtos "add_punycode_if_needed" =
    some (.void, [idnaP, .ptr vectorT, .ptr entryT], false)
  proto_vector_sort : prog.fnProtos "vector_sort" =
    some (.void, [.ptr vectorT], false)
  proto_suffix_merge_duplicates : prog.fnProtos "suffix_merge_duplicates" =
    some (.void, [.ptr vectorT], false)
  proto_psl_idna_close : prog.fnProtos "psl_idna_close" = some (.void, [idnaP], false)
  proto_psl_free : prog.fnProtos "psl_free" =
    some (.void, [.ptr (.typedef "psl_ctx_t" (.structTy "psl_ctx_st"))], false)
  proto_suffix_compare_array : prog.fnProtos "suffix_compare_array" =
    some (.int .i32, [.ptr (.const_ .void), .ptr (.const_ .void)], false)

def loadFpSpecs (isOpen : Stdio.OpenStream) (eBlk? : Option BlockId) (bBuiltin : BlockId)
    (tags : TypeEnv) : List (String × FnSpec) :=
  [("calloc", callocZeroSpec eBlk?),
   ("fgets", fgetsSpec isOpen eBlk? tags),
   ("strlen", strlenSpec),
   ("strncmp", strncmpSpec),
   ("atoi", atoiShortSpec),
   ("malloc", mallocASpecOpt eBlk?),
   ("memcpy", memcpyRawSpec),
   ("fread", freadSpec isOpen eBlk?),
   ("realloc", reallocRawSpec eBlk?),
   ("GetUtfMode", getUtfModeSpec),
   ("psl_idna_open", idnaOpenSpec),
   ("vector_alloc", vectorAllocSpec tags eBlk?),
   ("strchr", strchrSpec),
   ("feof", feofSpec isOpen),
   ("isspace_ascii", isspaceAsciiSpec),
   ("strstr", strstrSpec),
   ("suffix_init", suffixInitSpec tags),
   ("vector_add", vectorAddSpec tags eBlk?),
   ("vector_get", vectorGetShellSpec tags),
   ("add_punycode_if_needed", addPunycodeSpec tags eBlk?),
   ("vector_sort", vectorSortSpec tags),
   ("suffix_merge_duplicates", suffixMergeDuplicatesSpec tags),
   ("psl_idna_close", idnaCloseSpec),
   ("psl_free", pslFreeOwnedSpec tags bBuiltin)]

def loadFpΓ (isOpen : Stdio.OpenStream) (eBlk? : Option BlockId) (bBuiltin : BlockId)
    (tags : TypeEnv) : SpecTable :=
  fun f => (loadFpSpecs isOpen eBlk? bBuiltin tags).lookup f

/-- Canonical field list for `sobj tags .heap cb ctxFullL`. -/
def ctxRecList (suf daf : Val) (dsz : BitVec 64) (ns ne nw : Nat) (u8 : BitVec 8) :
    List (String × Val) :=
  [("suffixes", suf), ("dafsa", daf), ("dafsa_size", .int .u64 dsz),
   ("nsuffixes", .int .i32 (BitVec.ofInt 32 (ns : Int))),
   ("nexceptions", .int .i32 (BitVec.ofInt 32 (ne : Int))),
   ("nwildcards", .int .i32 (BitVec.ofInt 32 (nw : Int))),
   ("utf8_byte", .int .u8 u8)]

/-- Canonical field record for `sobj tags .heap cb ctxFullL`. -/
def ctxRec (suf daf : Val) (dsz : BitVec 64) (ns ne nw : Nat) (u8 : BitVec 8) :
    String → Option Val :=
  recOf (ctxRecList suf daf dsz ns ne nw u8)

theorem mblockZero_to_ctxFull {tags : TypeEnv} {cb : BlockId} {h : PMem}
    (hmbz : mblockZero cb 40 h) :
    sobj tags .heap cb ctxFullL (ctxRec .null .null 0 0 0 0 0) h := by
  refine hmbz.sobj_zero (by decide) (by decide) ctxFullL_ok ?_
  intro o f ty v hc hv
  simp only [SLayout.cellAt, ctxFullL, cellAtList] at hc
  split at hc; · (cases hc; simp [ctxRec, recOf] at hv; cases hv; rfl)
  split at hc; · (cases hc; simp [ctxRec, recOf] at hv; cases hv; rfl)
  split at hc; · (cases hc; simp [ctxRec, recOf] at hv; cases hv; rfl)
  split at hc; · (cases hc; simp [ctxRec, recOf] at hv; cases hv; rfl)
  split at hc; · (cases hc; simp [ctxRec, recOf] at hv; cases hv; rfl)
  split at hc; · (cases hc; simp [ctxRec, recOf] at hv; cases hv; rfl)
  split at hc; · (cases hc; simp [ctxRec, recOf] at hv; cases hv; rfl)
  cases hc

theorem ctxFull_to_partial_empty {tags : TypeEnv} {bBuiltin cb : BlockId}
    {dsz : BitVec 64} {ns ne nw : Nat} {u8 : BitVec 8} {h : PMem}
    (hne : cb ≠ bBuiltin)
    (hs : sobj tags .heap cb ctxFullL (ctxRec .null .null dsz ns ne nw u8) h) :
    OwnedPartialCtx tags bBuiltin cb h :=
  ⟨hne, ctxRec .null .null dsz ns ne nw u8, .inl ⟨rfl, rfl,
    by simp only [sepList, sep_emp_right]; exact sobj_ctxFull_to_ctxL hs⟩⟩

theorem ctxFull_to_partial_dafsa {tags : TypeEnv} {bBuiltin cb db : BlockId} {dblk : Block}
    {dsz : BitVec 64} {ns ne nw : Nat} {u8 : BitVec 8} {h : PMem}
    (hne : cb ≠ bBuiltin)
    (hl : sepList [sobj tags .heap cb ctxFullL (ctxRec .null (.ptr db 0) dsz ns ne nw u8),
      rawBlk .heap db dblk] h) :
    OwnedPartialCtx tags bBuiltin cb h := by
  obtain ⟨h1, h2, hd, rfl, hs, hr⟩ := hl
  have hr' : rawBlk .heap db dblk h2 := by simpa [sepList, sep_emp_right] using hr
  exact ⟨hne, ctxRec .null (.ptr db 0) dsz ns ne nw u8, .inr (.inl ⟨db, dblk.size, rfl, rfl,
    h1, h2, hd, rfl, sobj_ctxFull_to_ctxL hs,
    by simp only [sepList, sep_emp_right]; exact rawBlk_to_heapBlock hr'⟩)⟩

theorem ctxFull_to_partial_vec {tags : TypeEnv} {bBuiltin cb vb : BlockId} {entries : List BlockId}
    {dsz : BitVec 64} {ns ne nw : Nat} {u8 : BitVec 8} {h : PMem}
    (hne : cb ≠ bBuiltin)
    (hl : sepList [sobj tags .heap cb ctxFullL (ctxRec (.ptr vb 0) .null dsz ns ne nw u8),
      OwnedVec tags vb entries] h) :
    OwnedPartialCtx tags bBuiltin cb h := by
  obtain ⟨h1, h2, hd, rfl, hs, hv⟩ := hl
  have hv' : OwnedVec tags vb entries h2 := by simpa [sepList, sep_emp_right] using hv
  exact ⟨hne, ctxRec (.ptr vb 0) .null dsz ns ne nw u8, .inr (.inr ⟨vb, entries, rfl, rfl,
    h1, h2, hd, rfl, sobj_ctxFull_to_ctxL hs,
    by simp only [sepList, sep_emp_right]; exact hv'.toOwnedVecHeap⟩)⟩

theorem ctxFull_to_loaded_empty {tags : TypeEnv} {cb : BlockId}
    {dsz : BitVec 64} {ns ne nw : Nat} {u8 : BitVec 8} {h : PMem}
    (hns : ns ≤ 2147483647) (hne : ne ≤ 2147483647) (hnw : nw ≤ 2147483647)
    (hs : sobj tags .heap cb ctxFullL (ctxRec .null .null dsz ns ne nw u8) h) :
    OwnedLoadedCtx tags cb h :=
  ⟨ctxRec .null .null dsz ns ne nw u8, ⟨ns, rfl, hns⟩, ⟨ne, rfl, hne⟩, ⟨nw, rfl, hnw⟩,
    .inl ⟨rfl, rfl, by simp only [sepList, sep_emp_right]; exact sobj_ctxFull_to_ctxL hs⟩⟩

theorem ctxFull_to_loaded_dafsa {tags : TypeEnv} {cb db : BlockId} {dblk : Block}
    {len ns ne nw : Nat} {u8 : BitVec 8} {h : PMem}
    (hns : ns ≤ 2147483647) (hne : ne ≤ 2147483647) (hnw : nw ≤ 2147483647)
    (hlenLt : len < 2 ^ 64) (hlenSz : len ≤ dblk.size)
    (hinit : ∀ i, i < len → ∃ u : UInt8, dblk.bytes i = .byte u)
    (hl : sepList [sobj tags .heap cb ctxFullL
      (ctxRec .null (.ptr db 0) (BitVec.ofNat 64 len) ns ne nw u8), rawBlk .heap db dblk] h) :
    OwnedLoadedCtx tags cb h := by
  obtain ⟨h1, h2, hd, rfl, hs, hr⟩ := hl
  have hr' : rawBlk .heap db dblk h2 := by simpa [sepList, sep_emp_right] using hr
  obtain ⟨rfl, hkind, hperm⟩ := hr'
  exact ⟨ctxRec .null (.ptr db 0) (BitVec.ofNat 64 len) ns ne nw u8,
    ⟨ns, rfl, hns⟩, ⟨ne, rfl, hne⟩, ⟨nw, rfl, hnw⟩,
    .inr (.inl ⟨db, len, hlenLt, rfl, rfl, rfl,
      h1, PMem.single db dblk, hd, rfl, sobj_ctxFull_to_ctxL hs,
      by simp only [sepList, sep_emp_right]; exact ⟨dblk, rfl, hkind, hperm, hlenSz, hinit⟩⟩)⟩

theorem ctxFull_to_loaded_vec {tags : TypeEnv} {cb vb : BlockId} {entries : List BlockId}
    {dsz : BitVec 64} {ns ne nw : Nat} {u8 : BitVec 8} {h : PMem}
    (hns : ns ≤ 2147483647) (hne : ne ≤ 2147483647) (hnw : nw ≤ 2147483647)
    (hl : sepList [sobj tags .heap cb ctxFullL (ctxRec (.ptr vb 0) .null dsz ns ne nw u8),
      OwnedVec tags vb entries] h) :
    OwnedLoadedCtx tags cb h := by
  obtain ⟨h1, h2, hd, rfl, hs, hv⟩ := hl
  exact ⟨ctxRec (.ptr vb 0) .null dsz ns ne nw u8,
    ⟨ns, rfl, hns⟩, ⟨ne, rfl, hne⟩, ⟨nw, rfl, hnw⟩,
    .inr (.inr ⟨vb, entries, rfl, rfl, h1, h2, hd, rfl, sobj_ctxFull_to_ctxL hs, hv⟩)⟩

/-- Step `.labelStmt lbl body` to `body`. -/
theorem SafeN.label_stmt {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler}
    {n : Nat} {lbl : String} {body : CStmt} {env : Env} {blks : List BlockId}
    {m : Mem} {os : OSState} {k : Cont}
    (hk : SafeN prog cfg ext n (.running (.stmt body) env blks m os k)) :
    SafeN prog cfg ext n (.running (.stmt (.labelStmt lbl body)) env blks m os k) :=
  SafeN.of_det rfl hk

/-- Step `*ptr` (rvalue) for a `char *` pointer into an owned `arr ... (.int .i8)`. -/
theorem SafeN.arr_ptr_deref_i8 {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler}
    {n : Nat} {kd : AllocKind} {b : BlockId} {cap idx : Nat} {vals : Nat → Option Val}
    {pty : CTy} {x : BitVec 8} {i : Nat} {atoms : List HProp} {F : PMem}
    {fs : List ExprFrame} {ctx : ExprCtx} {mods : ModSet} {env : Env} {blks : List BlockId}
    {m : Mem} {os : OSState} {kc : Cont}
    (hS : St m atoms F) (hi : nth? atoms i = some (arr prog.tags kd b (.int .i8) cap vals))
    (hpty : pty.unqual = .ptr (.int .i8)) (hmods : mods = [])
    (hlt : idx < cap) (hv : vals idx = some (.int .i8 x))
    (hk : SafeN prog cfg ext n
      (.running (.expr (.ret (.rval (.int .i8 x) (.int .i8)) fs) ctx mods) env blks m os kc)) :
    SafeN prog cfg ext n
      (.running (.expr (.ret (.rval (.ptr b (Int64.ofInt (idx : Int))) pty) (.derefF .rval :: fs))
        ctx mods) env blks m os kc) := by
  subst hmods
  have hrd := hS.arr_read hi hlt hv
  have hsz1 : sizeofTy prog.tags (.int .i8) = 1 := sizeofTy_scalar prog.tags (sk := .int .i8) rfl
  rw [hsz1] at hrd
  change readVal prog.tags m b (Int64.ofInt ((idx : Int) * 1)) (.int .i8) = some (.int .i8 x) at hrd
  rw [Int.mul_one] at hrd
  refine SafeN.of_exprPure ?_ hk
  unfold stepExprPure readPlace
  simp only [hpty, ModSet.conflicts, List.any_nil, Bool.not_false, guard_true, hrd,
    CTy.decay, CTy.unqual, Option.map_some, bind, Option.bind, pure, Pure.pure]

/-- Step `ptr[k]` (rvalue) for a `char *` pointer at offset `idx` into an owned `arr ... (.int .i8)`. -/
theorem SafeN.arr_ptr_index_i8 {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler}
    {n : Nat} {kd : AllocKind} {b : BlockId} {cap idx k : Nat} {vals : Nat → Option Val}
    {pty ity : CTy} {kbv : BitVec 32} {x : BitVec 8} {i : Nat} {atoms : List HProp} {F : PMem}
    {fs : List ExprFrame} {ctx : ExprCtx} {mods : ModSet} {env : Env} {blks : List BlockId}
    {m : Mem} {os : OSState} {kc : Cont}
    (hS : St m atoms F) (hi : nth? atoms i = some (arr prog.tags kd b (.int .i8) cap vals))
    (hpty : pty.unqual = .ptr (.int .i8)) (hkbv : kbv.toInt = (k : Int)) (hmods : mods = [])
    (hlt : idx + k < cap) (hv : vals (idx + k) = some (.int .i8 x))
    (hk : SafeN prog cfg ext n
      (.running (.expr (.ret (.rval (.int .i8 x) (.int .i8)) fs) ctx mods) env blks m os kc)) :
    SafeN prog cfg ext n
      (.running (.expr (.ret (.rval (.int .i32 kbv) ity)
        (.indexIdxF .rval (.ptr b (Int64.ofInt (idx : Int))) pty :: fs))
        ctx mods) env blks m os kc) := by
  subst hmods
  obtain ⟨blk, hb, hsz⟩ := hS.arr_block hi
  have hsz1 : sizeofTy prog.tags (.int .i8) = 1 := sizeofTy_scalar prog.tags (sk := .int .i8) rfl
  rw [hsz1, Nat.mul_one] at hsz
  have hmax : (max 1 (sizeofTy prog.tags (.int .i8) : Int) : Int) = 1 := by rw [hsz1]; rfl
  have hidxTo : (Int64.ofInt (idx : Int)).toInt = (idx : Int) :=
    ofNat_off_toInt (o := idx) (n := blk.size) (by omega) blk.sizeLt
  have hadd : evalPtrAdd cfg prog.tags m (.ptr b (Int64.ofInt (idx : Int))) (.int .i8) (k : Int) =
      some (.ptr b (Int64.ofInt ((idx + k : Nat) : Int))) := by
    unfold evalPtrAdd
    have h2 : 0 ≤ ((idx + k : Nat) : Int) ∧ ((idx + k : Nat) : Int) ≤ blk.size := by omega
    have heq : (idx : Int) + (k : Int) * 1 = ((idx + k : Nat) : Int) := by omega
    simp only [hb, hidxTo, hmax, heq]
    split
    · next h0 =>
      have hk0 : k = 0 := by
        have := (Bool.and_eq_true _ _).mp h0
        simp at this; omega
      subst hk0; simp
    · simp only [guard, h2.1, h2.2, decide_true, Bool.and_self, ↓reduceIte, bind, Option.bind, pure, Pure.pure]
  have hrd := hS.arr_read hi hlt hv
  rw [hsz1] at hrd
  change readVal prog.tags m b (Int64.ofInt (((idx + k : Nat) : Int) * 1)) (.int .i8) =
    some (.int .i8 x) at hrd
  rw [Int.mul_one] at hrd
  have hval : valAsInt? (.int .i32 kbv) = some (.i32, (k : Int)) := by
    change some (IntKind.i32, kbv.toInt) = _
    rw [hkbv]
  refine SafeN.of_exprPure ?_ hk
  unfold stepExprPure readPlace
  simp only [hpty, hval, hadd,
    ModSet.conflicts, List.any_nil, Bool.not_false, guard_true, hrd,
    CTy.decay, CTy.unqual, Option.map_some, bind, Option.bind, pure, Pure.pure]

/-- Step `ptr + k` for a `char *` pointer at offset `idx` into an owned `arr ... (.int .i8)`. -/
theorem SafeN.arr_ptr_add_i8 {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler}
    {n : Nat} {kd : AllocKind} {b : BlockId} {cap idx k : Nat} {vals : Nat → Option Val}
    {pty ity : CTy} {kbv : BitVec 32} {i : Nat} {atoms : List HProp} {F : PMem}
    {fs : List ExprFrame} {ctx : ExprCtx} {mods : ModSet} {env : Env} {blks : List BlockId}
    {m : Mem} {os : OSState} {kc : Cont}
    (hS : St m atoms F) (hi : nth? atoms i = some (arr prog.tags kd b (.int .i8) cap vals))
    (hpty : pty.unqual = .ptr (.int .i8)) (hkbv : kbv.toInt = (k : Int))
    (hle : idx + k ≤ cap)
    (hk : SafeN prog cfg ext n
      (.running (.expr (.ret (.rval (.ptr b (Int64.ofInt ((idx + k : Nat) : Int))) pty.unqual) fs)
        ctx mods) env blks m os kc)) :
    SafeN prog cfg ext n
      (.running (.expr (.ret (.rval (.int .i32 kbv) ity)
        (.binRhsF .add (.ptr b (Int64.ofInt (idx : Int))) pty :: fs)) ctx mods)
        env blks m os kc) := by
  obtain ⟨blk, hb, hsz⟩ := hS.arr_block hi
  have hsz1 : sizeofTy prog.tags (.int .i8) = 1 := sizeofTy_scalar prog.tags (sk := .int .i8) rfl
  rw [hsz1, Nat.mul_one] at hsz
  have hval : valAsInt? (.int .i32 kbv) = some (.i32, (k : Int)) := by
    change some (IntKind.i32, kbv.toInt) = _
    rw [hkbv]
  have hop := applyBinary_bptr_add (cfg := cfg) (tags := prog.tags) (ity := ity)
    (iv := .int .i32 kbv) (kk := .i32) (o := (idx : Int)) (idx := (k : Int)) (len := cap)
    hb hpty hsz1 hval (by omega)
    (Int.natCast_nonneg idx) (by omega) (by omega) (by omega)
  have hsum : (idx : Int) + (k : Int) = ((idx + k : Nat) : Int) := by omega
  rw [hsum] at hop
  exact SafeN.binop hop hk

/-- Step `ptr++` or `++ptr` on a local slot pointing into an owned `arr ... (.int .i8)`. -/
theorem SafeN.arr_ptr_inc_i8 {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler}
    {n : Nat} {kd kdA : AllocKind} {b bb : BlockId} {ty lty : CTy}
    {cap idx : Nat} {vals : Nat → Option Val} {op : IncDecOp} {res : Val}
    {i j : Nat} {atoms : List HProp} {F : PMem}
    {fs : List ExprFrame} {ctx : ExprCtx} {mods : ModSet} {env : Env} {blks : List BlockId}
    {m : Mem} {os : OSState} {kc : Cont}
    (hS : St m atoms F)
    (hi : nth? atoms i = some (slot prog.tags kd b ty (some (.ptr bb (Int64.ofInt (idx : Int))))))
    (hj : nth? atoms j = some (arr prog.tags kdA bb (.int .i8) cap vals))
    (hlty : lty.unqual = ty.unqual) (hpty : lty.unqual = .ptr (.int .i8)) (hnc : lty.isConst = false)
    (hmods : mods.conflicts b 0 (sizeofTy prog.tags lty) = false)
    (hop1 : incDecDelta op = 1)
    (hres : (incDecIsPre op = true ∧ res = .ptr bb (Int64.ofInt ((idx + 1 : Nat) : Int))) ∨
      (incDecIsPre op = false ∧ res = .ptr bb (Int64.ofInt (idx : Int))))
    (hle : idx + 1 ≤ cap)
    (hk : ∀ m', St m'
        (replaceAt atoms i (slot prog.tags kd b ty (some (.ptr bb (Int64.ofInt ((idx + 1 : Nat) : Int)))))) F →
      SafeN prog cfg ext n
        (.running (.expr (.ret (.rval res lty) fs) ctx (⟨b, 0, sizeofTy prog.tags lty⟩ :: mods))
          env blks m' os kc)) :
    SafeN prog cfg ext n
      (.running (.expr (.ret (.lval b 0 lty) (.incDecF op :: fs)) ctx mods) env blks m os kc) := by
  obtain ⟨blk, hb, hsz⟩ := hS.arr_block hj
  have hsz1 : sizeofTy prog.tags (.int .i8) = 1 := sizeofTy_scalar prog.tags (sk := .int .i8) rfl
  rw [hsz1, Nat.mul_one] at hsz
  have hsk : scalarKind? ty = some .ptr := by
    unfold scalarKind?; rw [← hlty, hpty]
  have hidx : valAsInt? (.int .i32 (BitVec.ofInt 32 (incDecDelta op))) = some (.i32, 1) := by
    rw [hop1]; rfl
  have hop := applyBinary_bptr_add (cfg := cfg) (tags := prog.tags) (ity := .int .i32) hb hpty
    hsz1 hidx (by omega) (Int.natCast_nonneg idx) (by omega) (by omega) (by omega)
  have hsum : (idx : Int) + 1 = ((idx + 1 : Nat) : Int) := by omega
  rw [hsum] at hop
  exact SafeN.inc_dec hS hi hlty hsk hnc hmods hop trivial hres hk

/-- Step `psl->f++` on an `i32` counter field of `sobj prog.tags .heap cb ctxFullL vals`. -/
theorem SafeN.ctxFull_inc_i32 {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler}
    {n : Nat} {cb : BlockId} {vals : String → Option Val} {f : String} {o cur : Nat}
    {lty : CTy} {i : Nat} {atoms : List HProp} {F : PMem}
    {fs : List ExprFrame} {ctx : ExprCtx} {mods : ModSet} {env : Env} {blks : List BlockId}
    {m : Mem} {os : OSState} {kc : Cont}
    (hS : St m atoms F) (hi : nth? atoms i = some (sobj prog.tags .heap cb ctxFullL vals))
    (hc : ctxFullL.cellAt o = some (f, .int .i32))
    (hlty : lty.unqual = .int .i32) (hnc : lty.isConst = false)
    (hv : vals f = some (.int .i32 (BitVec.ofInt 32 (cur : Int))))
    (hcur : cur < 2147483647) (hmods : mods = [])
    (hk : ∀ m', St m' (replaceAt atoms i (sobj prog.tags .heap cb ctxFullL
        (setFld vals f (some (.int .i32 (BitVec.ofInt 32 ((cur + 1 : Nat) : Int))))))) F →
      SafeN prog cfg ext n
        (.running (.expr (.ret (.rval (.int .i32 (BitVec.ofInt 32 (cur : Int))) lty) fs) ctx
          (⟨cb, Int64.ofInt (o : Int), sizeofTy prog.tags lty⟩ :: mods)) env blks m' os kc)) :
    SafeN prog cfg ext n
      (.running (.expr (.ret (.lval cb (Int64.ofInt (o : Int)) lty) (.incDecF .postInc :: fs))
        ctx mods) env blks m os kc) := by
  subst hmods
  have hcurTo : (BitVec.ofInt 32 (cur : Int)).toInt = (cur : Int) :=
    ofInt32_toInt_of_range (by omega)
  have h1To : (BitVec.ofInt 32 (1 : Int)).toInt = 1 := by decide
  have hop : applyBinary cfg prog.tags m .add (.int .i32 (BitVec.ofInt 32 (cur : Int))) lty
      (.int .i32 (BitVec.ofInt 32 1)) (.int .i32) =
      some (.int .i32 (BitVec.ofInt 32 ((cur + 1 : Nat) : Int)), .int .i32) := by
    have hsum : (BitVec.ofInt 32 (cur : Int)).toInt + (BitVec.ofInt 32 1).toInt =
        ((cur + 1 : Nat) : Int) := by rw [hcurTo, h1To]; omega
    have hbin := applyBinary_i32_add (cfg := cfg) (tags := prog.tags) (m := m)
      (a := BitVec.ofInt 32 (cur : Int)) (b := BitVec.ofInt 32 1) (by rw [hsum]; omega)
    have hEq : applyBinary cfg prog.tags m .add (.int .i32 (BitVec.ofInt 32 (cur : Int))) lty
        (.int .i32 (BitVec.ofInt 32 1)) (.int .i32) =
        applyBinary cfg prog.tags m .add (.int .i32 (BitVec.ofInt 32 (cur : Int))) (.int .i32)
        (.int .i32 (BitVec.ofInt 32 1)) (.int .i32) := by
      unfold applyBinary; simp only [CTy.isPtr, CTy.unqual, hlty]; rfl
    rw [hEq, hbin, hsum]
  exact SafeN.cell_inc_dec (o := o) (f := f) (cty := .int .i32) (sk := .int .i32)
    rfl hS hi hc hlty rfl hnc hv (by simp [ModSet.conflicts]) hop rfl (.inr ⟨rfl, rfl⟩) hk

/-- Step `*ptr = 0` on an owned `arr ... (.int .i8)`. -/
theorem SafeN.arr_ptr_write_i8_zero {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler}
    {n : Nat} {kd : AllocKind} {b : BlockId} {cap idx : Nat} {vals : Nat → Option Val}
    {lty vty : CTy} {i : Nat} {atoms : List HProp} {F : PMem}
    {fs : List ExprFrame} {ctx : ExprCtx} {mods : ModSet} {env : Env} {blks : List BlockId}
    {m : Mem} {os : OSState} {kc : Cont}
    (hS : St m atoms F) (hi : nth? atoms i = some (arr prog.tags kd b (.int .i8) cap vals))
    (hlty : lty.unqual = .int .i8) (hnc : lty.isConst = false) (hmods : mods = [])
    (hlt : idx < cap)
    (hk : ∀ m', St m' (replaceAt atoms i (arr prog.tags kd b (.int .i8) cap
        (setAt vals idx (some (.int .i8 0))))) F →
      SafeN prog cfg ext n
        (.running (.expr (.ret (.rval (.int .i8 0) lty) fs) ctx
          (⟨b, Int64.ofInt (idx : Int), sizeofTy prog.tags lty⟩ :: mods)) env blks m' os kc)) :
    SafeN prog cfg ext n
      (.running (.expr (.ret (.rval (.int .i32 (BitVec.ofInt 32 0)) vty)
        (.assignRhsF .eq b (Int64.ofInt (idx : Int)) lty :: fs)) ctx mods) env blks m os kc) := by
  subst hmods
  have hcast : castVal m lty (.int .i32 (BitVec.ofInt 32 0)) = some (.int .i8 0) := by
    simp only [castVal, CTy.isVoid, hlty, CTy.intKind?, IntKind.signed, IntKind.bits,
      ↓reduceIte, ofIntCast]; rfl
  have hmul : (idx : Int) * ((ScalarKind.int .i8).bytes : Int) = (idx : Int) := by
    change (idx : Int) * 1 = (idx : Int); exact Int.mul_one _
  have := SafeN.arr_assign (prog := prog) (cfg := cfg) (ext := ext) (n := n) (mods := [])
    (sk := .int .i8) (vty := vty) (idx := (idx : Int)) (j := idx) (cv := .int .i8 0)
    hS hi hlty rfl hnc (by simp [ModSet.conflicts]) (Int.natCast_nonneg idx) (by omega)
    (by simp) hcast (by simpa [hmul] using hk)
  simpa [hmul] using this

private structure DafsaLoop where
  db : BlockId
  dblk : Block
  size : Nat
  len : Nat
  mVal : Option Val
  nVal : Option Val
  hszEq : dblk.size = size
  hszPos : 0 < size
  hszLt : size < 2 ^ 64
  hlenLt : len < size
  hinit : ∀ i, i < len → ∃ u : UInt8, dblk.bytes i = .byte u

private structure TextLoop where
  entries : List BlockId
  ns : Nat
  ne : Nat
  nw : Nat
  hns : ns ≤ 2147483647
  hne : ne ≤ 2147483647
  hnw : nw ≤ 2147483647
  u8 : BitVec 8
  valsBuf : Nat → Option Val
  sn : Nat
  hsn : sn < 256
  hstr : IsStr valsBuf sn
  pVal : Option Val
  typeVal : BitVec 32
  truncVal : Option Val
  skipVal : BitVec 32
  sufpVal : Option Val
  fl? : Option (BitVec 8)

private theorem isStr_char_at {vals : Nat → Option Val} {sn idx : Nat}
    (hstr : IsStr vals sn) (hle : idx ≤ sn) :
    ∃ x : BitVec 8, vals idx = some (.int .i8 x) ∧ (x.toNat = 0 ↔ idx = sn) := by
  by_cases hEq : idx = sn
  · subst hEq
    obtain ⟨x, hx, hx0⟩ := hstr.1
    exact ⟨x, hx, ⟨fun _ => rfl, fun _ => hx0⟩⟩
  · obtain ⟨x, hx, hxNe⟩ := hstr.2 idx (by omega)
    exact ⟨x, hx, ⟨fun h0 => absurd h0 hxNe, fun h => absurd h hEq⟩⟩

private theorem noNul_strLit {s : String} (h : (s.toUTF8.data.toList.all (· != 0)) = true) :
    ∀ j, j < s.utf8ByteSize → (s.toUTF8[j]?).getD 0 ≠ 0 := by
  intro j hj
  have hget : s.toUTF8[j]? = some (s.toUTF8.data[j]'hj) := by
    change s.toUTF8.data[j]? = some (s.toUTF8.data[j]'hj)
    exact Array.getElem?_eq_getElem hj
  rw [hget, Option.getD_some]
  have hall := List.all_eq_true.mp h
  have hmem : s.toUTF8.data[j]'hj ∈ s.toUTF8.data.toList :=
    Array.mem_toList_iff.mpr (Array.getElem_mem hj)
  simpa using hall _ hmem

private theorem ctxRec_set_dafsa (suf daf daf' : Val) (dsz : BitVec 64) (ns ne nw : Nat) (u8 : BitVec 8) :
    AllSet (setFld (ctxRec suf daf dsz ns ne nw u8) "dafsa" (some daf'))
      (ctxRecList suf daf' dsz ns ne nw u8) := by
  simp [AllSet, setFld, ctxRec, ctxRecList, recOf, List.lookup]

private theorem ctxRec_set_dafsa_size (suf daf : Val) (dsz dsz' : BitVec 64) (ns ne nw : Nat) (u8 : BitVec 8) :
    AllSet (setFld (ctxRec suf daf dsz ns ne nw u8) "dafsa_size" (some (.int .u64 dsz')))
      (ctxRecList suf daf dsz' ns ne nw u8) := by
  simp [AllSet, setFld, ctxRec, ctxRecList, recOf, List.lookup]

private theorem ctxRec_set_dafsa_and_size (suf daf daf' : Val) (dsz dsz' : BitVec 64) (ns ne nw : Nat) (u8 : BitVec 8) :
    AllSet (setFld (setFld (ctxRec suf daf dsz ns ne nw u8) "dafsa" (some daf')) "dafsa_size" (some (.int .u64 dsz')))
      (ctxRecList suf daf' dsz' ns ne nw u8) := by
  simp [AllSet, setFld, ctxRec, ctxRecList, recOf, List.lookup]

private theorem ctxRec_set_suffixes (suf suf' daf : Val) (dsz : BitVec 64) (ns ne nw : Nat) (u8 : BitVec 8) :
    AllSet (setFld (ctxRec suf daf dsz ns ne nw u8) "suffixes" (some suf'))
      (ctxRecList suf' daf dsz ns ne nw u8) := by
  simp [AllSet, setFld, ctxRec, ctxRecList, recOf, List.lookup]

private theorem ctxRec_set_utf8 (suf daf : Val) (dsz : BitVec 64) (ns ne nw : Nat) (u8 u8' : BitVec 8) :
    AllSet (setFld (ctxRec suf daf dsz ns ne nw u8) "utf8_byte" (some (.int .u8 u8')))
      (ctxRecList suf daf dsz ns ne nw u8') := by
  simp [AllSet, setFld, ctxRec, ctxRecList, recOf, List.lookup]

private theorem ctxRec_set_ns (suf daf : Val) (dsz : BitVec 64) (ns ns' ne nw : Nat) (u8 : BitVec 8) :
    AllSet (setFld (ctxRec suf daf dsz ns ne nw u8) "nsuffixes" (some (.int .i32 (BitVec.ofInt 32 (ns' : Int)))))
      (ctxRecList suf daf dsz ns' ne nw u8) := by
  simp [AllSet, setFld, ctxRec, ctxRecList, recOf, List.lookup]

private theorem ctxRec_set_ne (suf daf : Val) (dsz : BitVec 64) (ns ne ne' nw : Nat) (u8 : BitVec 8) :
    AllSet (setFld (ctxRec suf daf dsz ns ne nw u8) "nexceptions" (some (.int .i32 (BitVec.ofInt 32 (ne' : Int)))))
      (ctxRecList suf daf dsz ns ne' nw u8) := by
  simp [AllSet, setFld, ctxRec, ctxRecList, recOf, List.lookup]

private theorem ctxRec_set_nw (suf daf : Val) (dsz : BitVec 64) (ns ne nw nw' : Nat) (u8 : BitVec 8) :
    AllSet (setFld (ctxRec suf daf dsz ns ne nw u8) "nwildcards" (some (.int .i32 (BitVec.ofInt 32 (nw' : Int)))))
      (ctxRecList suf daf dsz ns ne nw' u8) := by
  simp [AllSet, setFld, ctxRec, ctxRecList, recOf, List.lookup]

/-- Helper to normalize a single `sobj` atom inside `St` using `AllSet`. -/
private theorem _root_.C99.Logic.St.norm_ctxFull {m : Mem} {atoms : List HProp} {F : PMem} {i : Nat}
    {tags : TypeEnv} {cb : BlockId} {v1 : String → Option Val} {l : List (String × Val)}
    (hS : St m atoms F) (hi : nth? atoms i = some (sobj tags .heap cb ctxFullL v1))
    (hall : AllSet v1 l) :
    St m (replaceAt atoms i (sobj tags .heap cb ctxFullL (recOf l))) F := by
  obtain ⟨h1, h2, hs, hrest, hd, hH⟩ := hS.focus hi
  exact St.of_replace hi (sobj_of_rec hs hall) hrest hd hH

/-- Swap the first two atoms of a symbolic heap. -/
private theorem _root_.C99.Logic.St.swap01 {m : Mem} {A B : HProp} {rest : List HProp} {F : PMem}
    (hS : St m (A :: B :: rest) F) : St m (B :: A :: rest) F := by
  obtain ⟨h, ⟨hA, hBR, hd1, rfl, aA, ⟨hB, hR, hd2, rfl, aB, aR⟩⟩, hH⟩ := hS
  have hdAB : PMem.Disj hA hB := fun x => by
    rcases hd1 x with h' | h'
    · exact .inl h'
    · rw [PMem.union_none] at h'; exact .inr h'.1
  have hdAR : PMem.Disj hA hR := fun x => by
    rcases hd1 x with h' | h'
    · exact .inl h'
    · rw [PMem.union_none] at h'; exact .inr h'.2
  have hdB_AR : PMem.Disj hB (PMem.union hA hR) := fun x => by
    rcases hd2 x with hBn | hRn
    · exact .inl hBn
    · rcases hdAB x with hAn | hBn
      · rw [PMem.union_none]; exact .inr ⟨hAn, hRn⟩
      · exact .inl hBn
  have heq : PMem.union hA (PMem.union hB hR) = PMem.union hB (PMem.union hA hR) := by
    rw [← PMem.union_assoc, PMem.union_comm hdAB, PMem.union_assoc]
  rw [heq] at hH
  exact ⟨_, ⟨hB, PMem.union hA hR, hdB_AR, rfl, aB, ⟨hA, hR, hdAR, rfl, aA, aR⟩⟩, hH⟩

/-- Merge the first two atoms `[A, B]` into a single atom `C` given a combinator. -/
private theorem _root_.C99.Logic.St.merge01 {m : Mem} {A B C : HProp} {rest : List HProp} {F : PMem}
    (hS : St m (A :: B :: rest) F)
    (hcomb : ∀ h, sepList [A, B] h → C h) : St m (C :: rest) F := by
  obtain ⟨h, ⟨hA, hBR, hd1, rfl, aA, ⟨hB, hR, hd2, rfl, aB, aR⟩⟩, hH⟩ := hS
  have hdAB : PMem.Disj hA hB := fun x => by
    rcases hd1 x with h' | h'
    · exact .inl h'
    · rw [PMem.union_none] at h'; exact .inr h'.1
  have hdAB_R : PMem.Disj (PMem.union hA hB) hR := fun x => by
    rcases hd2 x with hBn | hRn
    · rcases hd1 x with hAn | hBRn
      · rw [PMem.union_none]; exact .inl ⟨hAn, hBn⟩
      · rw [PMem.union_none] at hBRn; exact .inr hBRn.2
    · exact .inr hRn
  have hC : C (PMem.union hA hB) :=
    hcomb _ ⟨hA, hB, hdAB, rfl, aA, by simpa [sepList, sep_emp_right] using aB⟩
  rw [← PMem.union_assoc] at hH
  exact ⟨_, ⟨PMem.union hA hB, hR, hdAB_R, rfl, hC, aR⟩, hH⟩

/-- Move atom at index `i` to the front of `St`. -/
private theorem _root_.C99.Logic.St.bring_front {m : Mem} {atoms : List HProp} {F : PMem} {i : Nat} {A : HProp}
    (hS : St m atoms F) (hi : nth? atoms i = some A) :
    St m (A :: removeAt atoms i) F := by
  obtain ⟨h1, h2, aA, hrest, hd, hH⟩ := hS.focus hi
  exact St.of_cons aA hrest hd hH

/-! ### Explicit locals, AST slices, and modular branch proofs for `psl_load_fp` -/

private structure LoadFpLocals where
  bIdna : BlockId
  bSkip : BlockId
  bTrunc : BlockId
  bIsDaf : BlockId
  bType : BlockId
  bP : BlockId
  bLinep : BlockId
  bBuf : BlockId
  bSufp : BlockId
  bSuf : BlockId
  bPsl : BlockId
  bFpSlot : BlockId

private abbrev LoadFpLocals.blks (L : LoadFpLocals) : List BlockId :=
  [L.bIdna, L.bSkip, L.bTrunc, L.bIsDaf, L.bType, L.bP, L.bLinep, L.bBuf, L.bSufp, L.bSuf, L.bPsl]

private abbrev LoadFpLocals.savedEnv (prog : Prog) (L : LoadFpLocals) : Env :=
  ("fp", L.bFpSlot, fileP) :: (prog.fnStatics "psl_load_fp" ++ prog.globalEnv)

private abbrev LoadFpLocals.env (prog : Prog) (L : LoadFpLocals) : Env :=
  ("idna", L.bIdna, idnaP) ::
  ("skip", L.bSkip, .int .i32) ::
  ("truncated", L.bTrunc, .int .i32) ::
  ("is_dafsa", L.bIsDaf, .int .i32) ::
  ("type", L.bType, .int .i32) ::
  ("p", L.bP, .ptr (.int .i8)) ::
  ("linep", L.bLinep, .ptr (.int .i8)) ::
  ("buf", L.bBuf, .array (.int .i8) (some 256)) ::
  ("suffixp", L.bSufp, .ptr entryT) ::
  ("suffix", L.bSuf, entryT) ::
  ("psl", L.bPsl, .ptr (.typedef "psl_ctx_t" (.structTy "psl_ctx_st"))) ::
  L.savedEnv prog

private structure DafsaLocals where
  bVer : BlockId
  bLen : BlockId
  bN : BlockId
  bSize : BlockId
  bM : BlockId

private abbrev DafsaLocals.blks (D : DafsaLocals) : List BlockId :=
  [D.bVer, D.bLen, D.bN, D.bSize, D.bM]

private abbrev DafsaLocals.env (prog : Prog) (L : LoadFpLocals) (D : DafsaLocals) : Env :=
  ("version", D.bVer, .int .i32) ::
  ("len", D.bLen, sizeT) ::
  ("n", D.bN, sizeT) ::
  ("size", D.bSize, sizeT) ::
  ("m", D.bM, .ptr .void) ::
  L.env prog

private def loadFpStmts : List CStmt :=
  match pslTU_fn_psl_load_fp.body with
  | .block ss => ss
  | _ => []

private def loadFpAfterFail : List CStmt := loadFpStmts.drop 28
private def loadFpAfterFailIdna : List CStmt := loadFpStmts.drop 26
private def loadFpIfDafsaStmt : CStmt := (loadFpStmts.drop 15).headD .nop
private def loadFpAfterIfDafsa : List CStmt := loadFpStmts.drop 16
private def loadFpAfterDo : List CStmt := loadFpStmts.drop 21

private def loadFpDoBody : CStmt :=
  match (loadFpStmts.drop 20).headD .nop with
  | .doWhileStmt body _ => body
  | _ => .nop

private def loadFpDoCond : CExpr :=
  match (loadFpStmts.drop 20).headD .nop with
  | .doWhileStmt _ cond => cond
  | _ => .lit 0

private def loadFpFgetsArgs : List CExpr :=
  match loadFpDoCond with
  | .paren (.assign .eq _ (.call _ args)) => args
  | _ => []

private def loadFpDoBodyStmts : List CStmt :=
  match loadFpDoBody with
  | .block ss => ss
  | _ => []

private def loadFpDoStmt (i : Nat) : CStmt := (loadFpDoBodyStmts.drop i).headD .nop
private def loadFpDoTail (i : Nat) : List CStmt := loadFpDoBodyStmts.drop (i + 1)

private abbrev loadFpDoBlockCont (prog : Prog) (L : LoadFpLocals) (cf : Cont) : Cont :=
  .blockEnd (L.env prog) L.blks
    (.loop (some loadFpDoCond) none loadFpDoBody true
      (.stmts loadFpAfterDo (.blockEnd (L.savedEnv prog) [L.bFpSlot] cf)))

private def loadFpDafsaStmts : List CStmt :=
  match loadFpIfDafsaStmt with
  | .ifStmt _ (.block ss) _ => ss
  | _ => []

private def loadFpDafsaFinishStart : CStmt := (loadFpDafsaStmts.drop 10).headD .nop
private def loadFpDafsaAfterFinishStart : List CStmt := loadFpDafsaStmts.drop 11

private abbrev LoadFpPostCont (prog : Prog) (ext : ExtHandler) (F : PMem) (n : Nat)
    (env : Env) (blks : List BlockId) (fs : List ExprFrame) (ctx : ExprCtx) (k : Cont) : Prop :=
  ∀ (rv : Val) (m' : Mem) (os' : OSState) (h' : PMem),
    ((rv = .null ∧ sepList [] h') ∨ (∃ cb, rv = .ptr cb 0 ∧ sepList [OwnedLoadedCtx prog.tags cb] h')) →
    Holds m' h' F →
    SafeN prog strictC17 ext n
      (.running (.expr (.ret (.rval rv (.ptr (.typedef "psl_ctx_t" (.structTy "psl_ctx_st")))) fs) ctx [])
        env blks m' os' k)

/-- Shared `fail:` label cleanup (`psl_free(psl); return NULL;`). -/
private theorem psl_load_fp_fail {prog : Prog} {ext : ExtHandler} {G F : PMem}
    {isOpen : Stdio.OpenStream} {eBlk? : Option BlockId} {bBuiltin cb bFp : BlockId}
    {bIdna bSkip bTrunc bIsDaf bType bP bLinep bBuf bSufp bSuf bPsl bFpSlot : BlockId}
    {env : Env} {blks : List BlockId} {fs : List ExprFrame} {ctx : ExprCtx} {k : Cont}
    {n : Nat} {mF : Mem} {osF : OSState}
    {valsBuf : Nat → Option Val} {vIdna vSkip vTrunc vIsDaf vType vP vLinep vSufp : Option Val}
    (hL : LoadFpLinked prog bBuiltin)
    (hΓ : TableValid prog strictC17 ext G (loadFpΓ isOpen eBlk? bBuiltin prog.tags) n)
    (hG : G.Sub F)
    (hk : LoadFpPostCont prog ext F n env blks fs ctx k)
    (hS : St mF
      [OwnedPartialCtx prog.tags bBuiltin cb,
       arr prog.tags .stack bBuf (.int .i8) 256 valsBuf,
       slot prog.tags .stack bIdna idnaP vIdna,
       slot prog.tags .stack bSkip (.int .i32) vSkip,
       slot prog.tags .stack bTrunc (.int .i32) vTrunc,
       slot prog.tags .stack bIsDaf (.int .i32) vIsDaf,
       slot prog.tags .stack bType (.int .i32) vType,
       slot prog.tags .stack bP (.ptr (.int .i8)) vP,
       slot prog.tags .stack bLinep (.ptr (.int .i8)) vLinep,
       slot prog.tags .stack bSufp (.ptr entryT) vSufp,
       slot prog.tags .stack bSuf entryT none,
       slot prog.tags .stack bPsl (.ptr (.typedef "psl_ctx_t" (.structTy "psl_ctx_st"))) (some (.ptr cb 0)),
       slot prog.tags .stack bFpSlot fileP (some (.ptr bFp 0))] F) :
    let L : LoadFpLocals := ⟨bIdna, bSkip, bTrunc, bIsDaf, bType, bP, bLinep, bBuf, bSufp, bSuf, bPsl, bFpSlot⟩
    SafeN prog strictC17 ext n
      (.running (.expr (.eval .rval (.var "psl_free") [.callFnF [.var "psl"]]) .discard [])
        (L.env prog) L.blks mF osF
        (.stmts [CStmt.returnStmt (some (CExpr.cast CTy.void.ptr (CExpr.lit 0)).paren)]
          (.blockEnd (L.savedEnv prog) [L.bFpSlot]
            (.callFrame env blks (.ptr (.typedef "psl_ctx_t" (.structTy "psl_ctx_st")))
              pslTU_fn_psl_load_fp.body fs ctx k)))) := by
  have hp_free := hL.proto_psl_free
  have he_free := hL.no_enum "psl_free" (by simp [loadFpCallees])
  have hu_free := hL.unbound "psl_free" (by simp [loadFpCallees])
  c_fn_name []
  c_steps
  c_call [0] cb (fun _ hl => ⟨rfl, hl⟩)
  replace hS := hS.drop_emp (fun _ hh => hh)
  c_steps
  exact body_exit (S := pslLoadFpSpec isOpen eBlk? prog.tags) (g := some bFp)
    (args := [.ptr bFp 0]) hk hS (fun _ hl => .inl ⟨rfl, hl⟩)

/-- Shared `fail_idna:` label cleanup (`psl_idna_close(idna); fail: psl_free(psl); return NULL;`). -/
private theorem psl_load_fp_fail_idna {prog : Prog} {ext : ExtHandler} {G F : PMem}
    {isOpen : Stdio.OpenStream} {eBlk? : Option BlockId} {bBuiltin cb bFp : BlockId}
    {bIdna bSkip bTrunc bIsDaf bType bP bLinep bBuf bSufp bSuf bPsl bFpSlot : BlockId}
    {env : Env} {blks : List BlockId} {fs : List ExprFrame} {ctx : ExprCtx} {k : Cont}
    {n : Nat} {mF : Mem} {osF : OSState}
    {valsBuf : Nat → Option Val} {vSkip vTrunc vIsDaf vType vP vLinep vSufp : Option Val}
    (hL : LoadFpLinked prog bBuiltin)
    (hΓ : TableValid prog strictC17 ext G (loadFpΓ isOpen eBlk? bBuiltin prog.tags) n)
    (hG : G.Sub F)
    (hk : LoadFpPostCont prog ext F n env blks fs ctx k)
    (hS : St mF
      [OwnedPartialCtx prog.tags bBuiltin cb,
       arr prog.tags .stack bBuf (.int .i8) 256 valsBuf,
       slot prog.tags .stack bIdna idnaP (some .null),
       slot prog.tags .stack bSkip (.int .i32) vSkip,
       slot prog.tags .stack bTrunc (.int .i32) vTrunc,
       slot prog.tags .stack bIsDaf (.int .i32) vIsDaf,
       slot prog.tags .stack bType (.int .i32) vType,
       slot prog.tags .stack bP (.ptr (.int .i8)) vP,
       slot prog.tags .stack bLinep (.ptr (.int .i8)) vLinep,
       slot prog.tags .stack bSufp (.ptr entryT) vSufp,
       slot prog.tags .stack bSuf entryT none,
       slot prog.tags .stack bPsl (.ptr (.typedef "psl_ctx_t" (.structTy "psl_ctx_st"))) (some (.ptr cb 0)),
       slot prog.tags .stack bFpSlot fileP (some (.ptr bFp 0))] F) :
    let L : LoadFpLocals := ⟨bIdna, bSkip, bTrunc, bIsDaf, bType, bP, bLinep, bBuf, bSufp, bSuf, bPsl, bFpSlot⟩
    SafeN prog strictC17 ext n
      (.running (.expr (.eval .rval (.var "psl_idna_close") [.callFnF [.var "idna"]]) .discard [])
        (L.env prog) L.blks mF osF
        (.stmts [CStmt.labelStmt "fail" CStmt.nop, CStmt.expr ((CExpr.var "psl_free").call [CExpr.var "psl"]),
            CStmt.returnStmt (some (CExpr.cast CTy.void.ptr (CExpr.lit 0)).paren)]
          (.blockEnd (L.savedEnv prog) [L.bFpSlot]
            (.callFrame env blks (.ptr (.typedef "psl_ctx_t" (.structTy "psl_ctx_st")))
              pslTU_fn_psl_load_fp.body fs ctx k)))) := by
  have hp_iclose := hL.proto_psl_idna_close
  have he_iclose := hL.no_enum "psl_idna_close" (by simp [loadFpCallees])
  have hu_iclose := hL.unbound "psl_idna_close" (by simp [loadFpCallees])
  have hp_free := hL.proto_psl_free
  have he_free := hL.no_enum "psl_free" (by simp [loadFpCallees])
  have hu_free := hL.unbound "psl_free" (by simp [loadFpCallees])
  c_fn_name []
  c_steps
  c_call_lend [] () (fun _ hl => ⟨⟨.null, rfl⟩, hl⟩) (fun _ _ _ => trivial)
  replace hS := hS.drop_emp (fun _ hh => hh)
  c_steps
  c_fn_name []
  c_steps
  c_call [0] cb (fun _ hl => ⟨rfl, hl⟩)
  replace hS := hS.drop_emp (fun _ hh => hh)
  c_steps
  exact body_exit (S := pslLoadFpSpec isOpen eBlk? prog.tags) (g := some bFp)
    (args := [.ptr bFp 0]) hk hS (fun _ hl => .inl ⟨rfl, hl⟩)

private theorem _root_.C99.Logic.St.send_back {m : Mem} {A : HProp} {atoms : List HProp} {F : PMem}
    (hS : St m (A :: atoms) F) : St m (atoms ++ [A]) F := by
  obtain ⟨h, ⟨h1, h2, hd, rfl, hA, hl⟩, hH⟩ := hS
  have hl' : sepList (atoms ++ [A]) (PMem.union h2 h1) :=
    sepList_append_iff.mpr ⟨h2, h1, hd.symm, rfl, hl, by simpa [sepList, sep_emp_right] using hA⟩
  rw [PMem.union_comm hd] at hH
  exact ⟨_, hl', hH⟩

set_option maxHeartbeats 1500000 in
/-- Shared DAFSA finish tail (`psl->utf8 = !!GetUtfMode(psl->dafsa, len); return psl;`). -/
private theorem psl_load_fp_finish_dafsa {prog : Prog} {ext : ExtHandler} {G F : PMem}
    {isOpen : Stdio.OpenStream} {eBlk? : Option BlockId} {bBuiltin cb bFp : BlockId}
    {L : LoadFpLocals} {bVer bLen bN bSize bM : BlockId}
    {env : Env} {blks : List BlockId} {fs : List ExprFrame} {ctx : ExprCtx} {k : Cont}
    {n : Nat} {mFin : Mem} {osFin : OSState}
    {valsBuf1 : Nat → Option Val} {verBv : BitVec 32} {items : BitVec 64} {sz len : Nat}
    {mVFin : Val}
    (hL : LoadFpLinked prog bBuiltin)
    (hΓ : TableValid prog strictC17 ext G (loadFpΓ isOpen eBlk? bBuiltin prog.tags) n)
    (hG : G.Sub F)
    (hk : LoadFpPostCont prog ext F n env blks fs ctx k)
    (hlenLt : len < 2 ^ 64)
    (dafOpt : Option (BlockId × Block))
    (hDafCond : match dafOpt with
      | none => len = 0
      | some (_, blkF) => len ≤ blkF.size ∧ ∀ i, i < len → ∃ u : UInt8, blkF.bytes i = .byte u)
    (hS : St mFin
      ((match dafOpt with | none => [] | some (dbF, blkF) => [rawBlk .heap dbF blkF]) ++
       [slot prog.tags .stack bVer (.int .i32) (some (.int .i32 verBv)),
        slot prog.tags .stack bLen sizeT (some (.int .u64 (BitVec.ofNat 64 len))),
        slot prog.tags .stack bN sizeT (some (.int .u64 items)),
        slot prog.tags .stack bSize sizeT (some (.int .u64 (BitVec.ofNat 64 sz))),
        slot prog.tags .stack bM (.ptr .void) (some mVFin),
        arr prog.tags .stack L.bBuf (.int .i8) 256 valsBuf1,
        sobj prog.tags .heap cb ctxFullL
          (ctxRec .null (match dafOpt with | none => .null | some (dbF, _) => .ptr dbF 0) (BitVec.ofNat 64 len) 0 0 0 0),
        slot prog.tags .stack L.bIdna idnaP none,
        slot prog.tags .stack L.bSkip (.int .i32) (some (.int .i32 (BitVec.ofInt 32 0))),
        slot prog.tags .stack L.bTrunc (.int .i32) none,
        slot prog.tags .stack L.bIsDaf (.int .i32) (some (.int .i32 (BitVec.ofInt 32 1))),
        slot prog.tags .stack L.bType (.int .i32) (some (.int .i32 (BitVec.ofInt 32 0))),
        slot prog.tags .stack L.bP (.ptr (.int .i8)) none,
        slot prog.tags .stack L.bLinep (.ptr (.int .i8)) (some (.ptr L.bBuf 0)),
        slot prog.tags .stack L.bSufp (.ptr entryT) none,
        slot prog.tags .stack L.bSuf entryT none,
        slot prog.tags .stack L.bPsl (.ptr (.typedef "psl_ctx_t" (.structTy "psl_ctx_st"))) (some (.ptr cb 0)),
        slot prog.tags .stack L.bFpSlot fileP (some (.ptr bFp 0))]) F) :
    let D : DafsaLocals := ⟨bVer, bLen, bN, bSize, bM⟩
    SafeN prog strictC17 ext n
      (.running
        (.expr
          (.ret (.rval (.ptr cb 0) (.ptr (.typedef "psl_ctx_t" (.structTy "psl_ctx_st"))))
            [.arrowF .lval "utf8",
             .assignLhsF .eq (.unary .logNot (.unary .logNot
               ((CExpr.var "GetUtfMode").call [(CExpr.var "psl").arrow "dafsa", CExpr.var "len"])))])
          .discard [])
        (D.env prog L) D.blks mFin osFin
        (.stmts [CStmt.returnStmt (some (CExpr.var "psl"))]
          (.blockEnd (L.env prog) L.blks
            (.stmts loadFpAfterIfDafsa
              (.blockEnd (L.savedEnv prog) [L.bFpSlot]
                (.callFrame env blks (.ptr (.typedef "psl_ctx_t" (.structTy "psl_ctx_st")))
                  pslTU_fn_psl_load_fp.body fs ctx k)))))) := by
  c_quiet (
  have hfl := hL.ctx_layout
  have hp_utf := hL.proto_GetUtfMode
  have he_utf := hL.no_enum "GetUtfMode" (by simp [loadFpCallees])
  have hu_utf := hL.unbound "GetUtfMode" (by simp [loadFpCallees])
  cases dafOpt with
  | none =>
    dsimp only [List.nil_append] at hS
    subst hDafCond
    refine SafeN.arrow_lval rfl rfl (by simpa [fieldLayout?, CTy.unqual] using hL.ctx_utf8) ?_
    c_steps
    c_fn_name []
    c_steps
    c_call_lend [] none (fun _ hl => ⟨rfl, hl⟩) (fun _ _ _ => trivial)
    c_open ⟨⟨_, rfl⟩, hl⟩
    c_steps
    refine SafeN.ctxFull_assign_utf8 (mods := []) hS (by c_nth) rfl (by simp [ModSet.conflicts]) ?_
    intro u8F _ mU hS
    dsimp only [replaceAt] at hS
    replace hS := hS.norm_ctxFull (i := 6) rfl (ctxRec_set_utf8 _ _ _ _ _ _ _ _)
    dsimp only [replaceAt] at hS
    c_steps
    obtain ⟨hC, hR, hCs, hRest, hdC, hHC⟩ := hS.focus (i := 0) rfl
    replace hS := St.of_replace (i := 0) rfl
      (ctxFull_to_loaded_empty (by decide) (by decide) (by decide) hCs) hRest hdC hHC
    dsimp only [replaceAt] at hS
    exact body_exit (S := pslLoadFpSpec isOpen eBlk? prog.tags) (g := some bFp)
      (args := [.ptr bFp 0]) hk hS (fun _ hl => .inr ⟨cb, rfl, hl⟩)
  | some pD =>
    obtain ⟨dbF, blkF⟩ := pD
    obtain ⟨hlenSzF, hinitF⟩ := hDafCond
    dsimp only [List.cons_append, List.nil_append] at hS
    refine SafeN.arrow_lval rfl rfl (by simpa [fieldLayout?, CTy.unqual] using hL.ctx_utf8) ?_
    c_steps
    c_fn_name []
    c_steps
    c_call_lend [] (some (dbF, len)) (fun _ hl => ⟨⟨by
        simp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append,
          ofIntCast, IntKind.signed, IntKind.bits, Bool.false_eq_true, ↓reduceIte,
          BitVec.ofInt_natCast, BitVec.ofNat_toNat, BitVec.setWidth_eq], hlenLt⟩, hl⟩)
      (fun _ hl2 _ => rawBlk_fbytes_init hl2 (i := 0) rfl
        (fun x bx hx => PMem.union_some.mpr (.inl hx)) hlenSzF hinitF)
    c_open ⟨⟨_, rfl⟩, hl⟩
    c_steps
    refine SafeN.ctxFull_assign_utf8 (mods := []) hS (by c_nth) rfl (by simp [ModSet.conflicts]) ?_
    intro u8F _ mU hS
    dsimp only [replaceAt] at hS
    replace hS := hS.norm_ctxFull (i := 7) rfl (ctxRec_set_utf8 _ _ _ _ _ _ _ _)
    dsimp only [replaceAt] at hS
    replace hS := hS.send_back
    dsimp only [List.cons_append, List.nil_append] at hS
    c_steps
    replace hS := hS.merge01 (fun _ hl =>
      ctxFull_to_loaded_dafsa (ns := 0) (ne := 0) (nw := 0) (by decide) (by decide) (by decide) hlenLt hlenSzF hinitF hl)
    exact body_exit (S := pslLoadFpSpec isOpen eBlk? prog.tags) (g := some bFp)
      (args := [.ptr bFp 0]) hk hS (fun _ hl => .inr ⟨cb, rfl, hl⟩)
  )

set_option maxHeartbeats 2000000 in
/-- DAFSA branch of `psl_load_fp` (entered at `if (is_dafsa) { ... }` when `is_dafsa == 1`). -/
private theorem psl_load_fp_dafsa_branch {prog : Prog} {ext : ExtHandler} {G F : PMem}
    {isOpen : Stdio.OpenStream} {eBlk? : Option BlockId} {bBuiltin cb bFp : BlockId}
    {bIdna bSkip bTrunc bIsDaf bType bP bLinep bBuf bSufp bSuf bPsl bFpSlot : BlockId}
    {env : Env} {blks : List BlockId} {fs : List ExprFrame} {ctx : ExprCtx} {k : Cont}
    {n : Nat} {mD : Mem} {osD : OSState} {valsBuf1 : Nat → Option Val}
    (hL : LoadFpLinked prog bBuiltin) (hcbNe : cb ≠ bBuiltin)
    (hΓ : TableValid prog strictC17 ext G (loadFpΓ isOpen eBlk? bBuiltin prog.tags) n)
    (hG : G.Sub F) (hFStrm : FStream isOpen F bFp) (hNoGlob : NoGlobalAt eBlk? F)
    (hk : LoadFpPostCont prog ext F n env blks fs ctx k)
    (hstr1 : IsStr valsBuf1 16)
    (hS : St mD
      [arr prog.tags .stack bBuf (.int .i8) 256 valsBuf1,
       sobj prog.tags .heap cb ctxFullL (ctxRec .null .null 0 0 0 0 0),
       slot prog.tags .stack bIdna idnaP none,
       slot prog.tags .stack bSkip (.int .i32) (some (.int .i32 (BitVec.ofInt 32 0))),
       slot prog.tags .stack bTrunc (.int .i32) none,
       slot prog.tags .stack bIsDaf (.int .i32) (some (.int .i32 (BitVec.ofInt 32 1))),
       slot prog.tags .stack bType (.int .i32) (some (.int .i32 (BitVec.ofInt 32 0))),
       slot prog.tags .stack bP (.ptr (.int .i8)) none,
       slot prog.tags .stack bLinep (.ptr (.int .i8)) (some (.ptr bBuf 0)),
       slot prog.tags .stack bSufp (.ptr entryT) none,
       slot prog.tags .stack bSuf entryT none,
       slot prog.tags .stack bPsl (.ptr (.typedef "psl_ctx_t" (.structTy "psl_ctx_st"))) (some (.ptr cb 0)),
       slot prog.tags .stack bFpSlot fileP (some (.ptr bFp 0))] F) :
    let L : LoadFpLocals := ⟨bIdna, bSkip, bTrunc, bIsDaf, bType, bP, bLinep, bBuf, bSufp, bSuf, bPsl, bFpSlot⟩
    SafeN prog strictC17 ext n
      (.running (.stmt loadFpIfDafsaStmt) (L.env prog) L.blks mD osD
        (.stmts loadFpAfterIfDafsa
          (.blockEnd (L.savedEnv prog) [L.bFpSlot]
            (.callFrame env blks (.ptr (.typedef "psl_ctx_t" (.structTy "psl_ctx_st")))
              pslTU_fn_psl_load_fp.body fs ctx k)))) := by
  c_quiet (
  let L : LoadFpLocals := ⟨bIdna, bSkip, bTrunc, bIsDaf, bType, bP, bLinep, bBuf, bSufp, bSuf, bPsl, bFpSlot⟩
  have hfl := hL.ctx_layout
  have hp_atoi := hL.proto_atoi
  have hp_malloc := hL.proto_malloc
  have hp_memcpy := hL.proto_memcpy
  have hp_fread := hL.proto_fread
  have hp_realloc := hL.proto_realloc
  have he_atoi := hL.no_enum "atoi" (by simp [loadFpCallees])
  have he_malloc := hL.no_enum "malloc" (by simp [loadFpCallees])
  have he_memcpy := hL.no_enum "memcpy" (by simp [loadFpCallees])
  have he_fread := hL.no_enum "fread" (by simp [loadFpCallees])
  have he_realloc := hL.no_enum "realloc" (by simp [loadFpCallees])
  have hu_atoi := hL.unbound "atoi" (by simp [loadFpCallees])
  have hu_malloc := hL.unbound "malloc" (by simp [loadFpCallees])
  have hu_memcpy := hL.unbound "memcpy" (by simp [loadFpCallees])
  have hu_fread := hL.unbound "fread" (by simp [loadFpCallees])
  have hu_realloc := hL.unbound "realloc" (by simp [loadFpCallees])
  dsimp only [loadFpIfDafsaStmt, loadFpStmts, pslTU_fn_psl_load_fp, List.drop, List.headD]
  c_steps
  c_fn_name []
  c_steps
  refine SafeN.arr_ptr_add_i8 (k := 11) hS (by c_nth) rfl (by decide) (by decide) ?_
  c_steps
  c_call_lend [] (⟨bBuf, 11, 5⟩ : StrG) (fun _ hl => ⟨rfl, by dsimp only; decide, hl⟩)
    (fun _ hl2 _ => fstr_shift (k := 11) (arr_cstr hl2 (i := 4) rfl ⟨rfl, rfl⟩ (by decide : 16 < 256)
      hstr1.1 hstr1.2 (fun x bx hx => PMem.union_some.mpr (.inl hx))).fstr (by decide))
  c_open ⟨⟨verBv, rfl⟩, hl⟩
  c_steps
  · -- `version != 0`: `goto fail;` (already stepped to `psl_free(psl)`)
    replace hS := hS.bring_front (i := 6) rfl; dsimp only [removeAt] at hS
    obtain ⟨hC, hR, hCs, hRest, hdC, hHC⟩ := hS.focus (i := 0) rfl
    replace hS := St.of_replace (i := 0) rfl (ctxFull_to_partial_empty hcbNe hCs) hRest hdC hHC
    dsimp only [replaceAt] at hS
    exact psl_load_fp_fail hL hΓ hG hk (hS.pops (by c_pop))
  · -- `version == 0`: `if (!(psl->dafsa = malloc(size))) goto fail;`
    dsimp only [Option.getD]; c_steps
    c_fn_name []
    c_steps
    c_call_lend [] () (fun _ hl => ⟨⟨BitVec.ofInt 64 65536, rfl⟩, hl⟩)
      (fun _ hl2 _ => noGlobalAt_of_sepList hl2
        (show AllNonGlobal _ from ⟨slot_nonGlobal (by decide), slot_nonGlobal (by decide),
          slot_nonGlobal (by decide), slot_nonGlobal (by decide), slot_nonGlobal (by decide),
          arr_nonGlobal (by decide), sobj_nonGlobal (by decide), slot_nonGlobal (by decide),
          slot_nonGlobal (by decide), slot_nonGlobal (by decide), slot_nonGlobal (by decide),
          slot_nonGlobal (by decide), slot_nonGlobal (by decide), slot_nonGlobal (by decide),
          slot_nonGlobal (by decide), slot_nonGlobal (by decide), slot_nonGlobal (by decide),
          slot_nonGlobal (by decide), trivial⟩) hNoGlob)
    obtain ⟨wMa, hMaPost, hreMa⟩ := hS.head_elim
    rcases hMaPost with ⟨rfl, hlEmp⟩ | ⟨db0, szMa, hMaEq, rfl, hmb⟩
    · -- `malloc` returned NULL: `goto fail;` (already stepped to `psl_free(psl)`)
      replace hS := (hreMa emp hlEmp).drop_emp (fun _ hh => hh)
      clear hreMa hlEmp
      c_steps
      replace hS := hS.norm_ctxFull (i := 6) rfl (ctxRec_set_dafsa _ _ _ _ _ _ _ _)
      dsimp only [replaceAt] at hS
      replace hS := hS.bring_front (i := 6) rfl; dsimp only [removeAt] at hS
      obtain ⟨hC, hR, hCs, hRest, hdC, hHC⟩ := hS.focus (i := 0) rfl
      replace hS := St.of_replace (i := 0) rfl (ctxFull_to_partial_empty hcbNe hCs) hRest hdC hHC
      dsimp only [replaceAt] at hS
      exact psl_load_fp_fail hL hΓ hG hk (hS.pops (by c_pop))
    · -- `malloc` succeeded: `.ptr db0 0` with `mblock db0 65536`
      injection hMaEq with hMa1; injection hMa1 with _ hszEq; subst hszEq
      obtain ⟨dblk0, hraw0, hsz0, _⟩ := mblock.toRawBlk hmb
      replace hS := hreMa (rawBlk .heap db0 dblk0) hraw0
      clear hreMa hmb hraw0
      c_steps
      replace hS := hS.norm_ctxFull (i := 7) rfl (ctxRec_set_dafsa _ _ _ _ _ _ _ _)
      dsimp only [replaceAt] at hS
      -- `memcpy(psl->dafsa, buf, len);` (`len = 0`)
      c_fn_name []
      c_steps
      obtain ⟨hBuf0, hRBuf0, hArrBuf0, hRestBuf0, hdBuf0, hHBuf0⟩ := hS.focus (i := 6) rfl
      unfold arr at hArrBuf0
      obtain ⟨bufBlk, rfl, hBufSz0, hBufPerm0, hBufKind0, hBufBa0, hBufVal0⟩ := hArrBuf0
      replace hS := St.of_replace (i := 6) (A' := rawBlk .stack bBuf bufBlk) rfl
        ⟨rfl, hBufKind0, hBufPerm0⟩
        hRestBuf0 hdBuf0 hHBuf0
      dsimp only [replaceAt] at hS
      c_call_lend [0] (⟨db0, .heap, dblk0, 0, bBuf, bufBlk, 0, BitVec.ofInt 64 0⟩ : MemcpyRawG)
        (fun _ hl => ⟨by
            simp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append,
              List.cons.injEq, and_true]
            exact ⟨congrArg (Val.ptr db0) (by decide), congrArg (Val.ptr bBuf) (by decide), by decide⟩,
          Int.le_refl 0, by dsimp only; simp, Int.le_refl 0, by dsimp only; simp, hl⟩)
        (fun _ hl2 _ => by
          obtain ⟨h1, h2, _, heq, ⟨rfl, _, _⟩, _⟩ := (sepList_nth (i := 5) rfl).mp hl2
          exact PMem.union_some.mpr (.inl (heq ▸ PMem.union_some.mpr (.inl (PMem.single_self _ _)))))
      obtain ⟨wMc, ⟨_, dblk1, hsz1', _, _, _, _, hlMc⟩, hreMc⟩ := hS.head_elim
      replace hS := St.flat_head (hreMc _ hlMc)
      clear hreMc hlMc; simp only [List.cons_append, List.nil_append] at hS
      obtain ⟨hBuf1, hRBuf1, ⟨rfl, _, _⟩, hRestBuf1, hdBuf1, hHBuf1⟩ := hS.focus (i := 6) rfl
      have hArrBack : arr prog.tags .stack bBuf (.int .i8) 256 valsBuf1 (PMem.single bBuf bufBlk) := by
        unfold arr
        exact ⟨bufBlk, rfl, hBufSz0, hBufPerm0, hBufKind0, hBufBa0, hBufVal0⟩
      replace hS := St.of_replace (i := 6) rfl hArrBack hRestBuf1 hdBuf1 hHBuf1
      dsimp only [replaceAt] at hS
      -- `while ((n = fread(psl->dafsa + len, 1, size - len, fp)) > 0)`
      c_to_loop
      c_steps
      have hv0 : BitVec.ofInt 64 (BitVec.ofInt 32 0).toInt = BitVec.ofNat 64 0 := by decide
      have hv65536 : BitVec.ofInt 64 (BitVec.ofInt 32 65536).toInt = BitVec.ofNat 64 65536 := by decide
      simp only [BitVec.ofInt_toInt, hv0, hv65536] at hS
      c_loop (fun (a : DafsaLoop) =>
        [rawBlk .heap a.db a.dblk,
         slot prog.tags .stack _ (.int .i32) (some (.int .i32 verBv)),
         slot prog.tags .stack _ sizeT (some (.int .u64 (BitVec.ofNat 64 a.len))),
         slot prog.tags .stack _ sizeT a.nVal,
         slot prog.tags .stack _ sizeT (some (.int .u64 (BitVec.ofNat 64 a.size))),
         slot prog.tags .stack _ (.ptr .void) a.mVal,
         arr prog.tags .stack bBuf (.int .i8) 256 valsBuf1,
         sobj prog.tags .heap cb ctxFullL (ctxRec .null (.ptr a.db 0) 0 0 0 0 0),
         slot prog.tags .stack bIdna idnaP none,
         slot prog.tags .stack bSkip (.int .i32) (some (.int .i32 (BitVec.ofInt 32 0))),
         slot prog.tags .stack bTrunc (.int .i32) none,
         slot prog.tags .stack bIsDaf (.int .i32) (some (.int .i32 (BitVec.ofInt 32 1))),
         slot prog.tags .stack bType (.int .i32) (some (.int .i32 (BitVec.ofInt 32 0))),
         slot prog.tags .stack bP (.ptr (.int .i8)) none,
         slot prog.tags .stack bLinep (.ptr (.int .i8)) (some (.ptr bBuf 0)),
         slot prog.tags .stack bSufp (.ptr entryT) none,
         slot prog.tags .stack bSuf entryT none,
         slot prog.tags .stack bPsl (.ptr (.typedef "psl_ctx_t" (.structTy "psl_ctx_st"))) (some (.ptr cb 0)),
         slot prog.tags .stack bFpSlot fileP (some (.ptr bFp 0))])
        ⟨db0, dblk1, 65536, 0, none, none, by rw [hsz1', hsz0]; decide, by decide, by decide,
         by decide, fun _ h => by omega⟩
      obtain ⟨db, dblk, sz, len, mVal, nVal, hszEq, hszPos, hszLt, hlenLt, hinit⟩ := a
      dsimp only at hS
      have hlenToNat : (BitVec.ofNat 64 len).toNat = len := by
        rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
      have hszToNat : (BitVec.ofNat 64 sz).toNat = sz := by
        rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt hszLt
      c_step_core
      c_steps
      c_fn_name []
      c_steps
      refine SafeN.rawBlk_ptr_add_u8 hS (by c_nth) rfl rfl hlenToNat (by omega) ?_
      c_steps
      have hremToNat : (BitVec.ofInt 64 ((BitVec.ofNat 64 sz).toNat - (BitVec.ofNat 64 len).toNat)).toNat = sz - len := by
        rw [hszToNat, hlenToNat, BitVec.toNat_ofInt]; omega
      c_call_lend [0] (⟨db, .heap, dblk, (len : Int), BitVec.ofInt 64 1,
          BitVec.ofInt 64 ((BitVec.ofNat 64 sz).toNat - (BitVec.ofNat 64 len).toNat), bFp⟩ : FreadG)
        (fun _ hl => ⟨by
            simp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append,
              List.cons.injEq, and_true, true_and]
            refine ⟨by decide, ?_⟩
            simp only [ofIntCast, IntKind.signed, IntKind.bits, Bool.false_eq_true, ↓reduceIte,
              BitVec.ofInt_natCast, BitVec.ofNat_toNat, BitVec.setWidth_eq],
          Int.natCast_nonneg len, by dsimp only; rw [hremToNat]; change 1 * (sz - len) < 2 ^ 64; omega,
          by dsimp only; rw [hremToNat, hszEq]; change (len : Int) + ((1 * (sz - len) : Nat) : Int) ≤ (sz : Int); omega,
          by dsimp only; decide, hl⟩)
        (fun _ hl2 hsub =>
          ⟨hFStrm.mono hsub,
           noGlobalAt_of_sepList hl2
             (show AllNonGlobal _ from ⟨slot_nonGlobal (by decide), slot_nonGlobal (by decide),
               slot_nonGlobal (by decide), slot_nonGlobal (by decide), slot_nonGlobal (by decide),
               arr_nonGlobal (by decide), sobj_nonGlobal (by decide), slot_nonGlobal (by decide),
               slot_nonGlobal (by decide), slot_nonGlobal (by decide), slot_nonGlobal (by decide),
               slot_nonGlobal (by decide), slot_nonGlobal (by decide), slot_nonGlobal (by decide),
               slot_nonGlobal (by decide), slot_nonGlobal (by decide), slot_nonGlobal (by decide),
               slot_nonGlobal (by decide), trivial⟩) hNoGlob⟩)
      obtain ⟨wFr, ⟨items, dblk', rfl, hitemsLe, hszEq', _, _, hpres, hnewInit, hlFr⟩, hreFr⟩ := hS.head_elim
      replace hS := St.flat_head (hreFr _ hlFr)
      clear hreFr hlFr; simp only [List.cons_append, List.nil_append] at hS
      rw [hremToNat] at hitemsLe
      have hinit' : ∀ i, i < len + items.toNat → ∃ u : UInt8, dblk'.bytes i = .byte u := by
        intro i hi
        by_cases hlt : i < len
        · rw [hpres i (by simpa using hlt)]; exact hinit i hlt
        · obtain ⟨u, hu⟩ := hnewInit (i - len) (by change i - len < items.toNat * 1; omega)
          have : (len : Int).toNat + (i - len) = i := by simp only [Int.toNat_natCast]; omega
          rw [this] at hu; exact ⟨u, hu⟩
      have hitemsBv : BitVec.ofInt 64 ↑items.toNat = items := by
        rw [BitVec.ofInt_natCast, BitVec.ofNat_toNat, BitVec.setWidth_eq]
      have hlenSum : BitVec.ofInt 64
          ↑(BitVec.ofInt 64
            (↑(BitVec.ofInt 64 ↑(BitVec.ofNat 64 len).toNat).toNat + ↑items.toNat)).toNat =
          BitVec.ofNat 64 (len + items.toNat) := by
        simp only [BitVec.ofInt_natCast, BitVec.ofNat_toNat, BitVec.setWidth_eq, hlenToNat,
          ← Int.natCast_add]
      have hlenBv : BitVec.ofInt 64 ↑(BitVec.ofNat 64 len).toNat = BitVec.ofNat 64 len := by
        rw [BitVec.ofInt_natCast, BitVec.ofNat_toNat, BitVec.setWidth_eq]
      c_steps
      · -- Branch 1: `items > 0`, `len + items >= sz`, `sz > (size_t)-1 / 2`: `goto fail;`
        replace hS := hS.bring_front (i := 7) rfl; dsimp only [removeAt] at hS
        replace hS := hS.merge01 (fun _ hl => ctxFull_to_partial_dafsa hcbNe hl)
        exact psl_load_fp_fail hL hΓ hG hk (hS.pops (by c_pop))
      · -- Branch 2: `items > 0`, `len + items >= sz`, `sz ≤ 2^63 - 1`: `realloc(psl->dafsa, size *= 2)`
        have hszHalf : sz ≤ 9223372036854775807 := by omega
        have hsz2 : BitVec.ofInt 64
            (↑(BitVec.ofInt 64 (↑(BitVec.ofInt 64 ↑(BitVec.ofNat 64 sz).toNat).toNat *
              ↑(BitVec.ofInt 64 (BitVec.ofInt 32 2).toInt).toNat)).toNat) =
            BitVec.ofNat 64 (sz * 2) := by
          have h2 : (BitVec.ofInt 64 (BitVec.ofInt 32 2).toInt).toNat = 2 := by decide
          simp only [BitVec.ofInt_natCast, BitVec.ofNat_toNat, BitVec.setWidth_eq, hszToNat, h2]
          rw [← Int.natCast_mul, BitVec.ofInt_natCast]
        have hsz2ToNat : (BitVec.ofNat 64 (sz * 2)).toNat = sz * 2 := by
          rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
        c_steps
        c_fn_name []
        c_steps
        simp only [hitemsBv, hlenSum, hsz2] at hS ⊢
        c_call_lend [0] (⟨db, dblk', BitVec.ofNat 64 (sz * 2)⟩ : ReallocG)
          (fun _ hl => ⟨by
              simp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append,
                ofIntCast, IntKind.signed, IntKind.bits, Bool.false_eq_true, ↓reduceIte,
                BitVec.ofInt_natCast, BitVec.ofNat_toNat, BitVec.setWidth_eq], hl⟩)
          (fun _ hl2 _ => noGlobalAt_of_sepList hl2
            (show AllNonGlobal _ from ⟨slot_nonGlobal (by decide), slot_nonGlobal (by decide),
              slot_nonGlobal (by decide), slot_nonGlobal (by decide), slot_nonGlobal (by decide),
              arr_nonGlobal (by decide), sobj_nonGlobal (by decide), slot_nonGlobal (by decide),
              slot_nonGlobal (by decide), slot_nonGlobal (by decide), slot_nonGlobal (by decide),
              slot_nonGlobal (by decide), slot_nonGlobal (by decide), slot_nonGlobal (by decide),
              slot_nonGlobal (by decide), slot_nonGlobal (by decide), slot_nonGlobal (by decide),
              slot_nonGlobal (by decide), trivial⟩) hNoGlob)
        obtain ⟨wRe, hRePost, hreRe⟩ := hS.head_elim
        rcases hRePost with ⟨h0, _, _⟩ | ⟨_, rfl, hlOld⟩ | ⟨_, db2, dblk2, rfl, hsz2Eq, _, hcopy2, hlNew⟩
        · exfalso; rw [hsz2ToNat] at h0; omega
        · -- `realloc` returned NULL (old `rawBlk` kept): `goto fail;`
          replace hS := St.flat_head (hreRe _ hlOld)
          clear hreRe hlOld; simp only [List.cons_append, List.nil_append] at hS
          c_steps
          replace hS := hS.bring_front (i := 7) rfl; dsimp only [removeAt] at hS
          replace hS := hS.merge01 (fun _ hl => ctxFull_to_partial_dafsa hcbNe hl)
          exact psl_load_fp_fail hL hΓ hG hk (hS.pops (by c_pop))
        · -- `realloc` succeeded: `psl->dafsa = db2`, continue loop!
          replace hS := St.flat_head (hreRe _ hlNew)
          clear hreRe hlNew; simp only [List.cons_append, List.nil_append] at hS
          c_steps
          replace hS := hS.norm_ctxFull (i := 7) rfl (ctxRec_set_dafsa _ _ _ _ _ _ _ _)
          dsimp only [replaceAt] at hS
          exact ih ⟨db2, dblk2, sz * 2, len + items.toNat, some (.ptr db2 0), some (.int .u64 items),
            by rw [hsz2Eq, hsz2ToNat], by omega, by omega, by omega, fun i hi => by
              rw [hcopy2 i (by rw [hszEq', hszEq, hsz2ToNat]; omega)]; exact hinit' i hi⟩ _ _ hS
      · -- Branch 3: `items > 0`, `len + items < sz`: continue loop!
        simp only [hitemsBv, hlenSum] at hS
        c_steps
        exact ih ⟨db, dblk', sz, len + items.toNat, mVal, some (.int .u64 items),
          hszEq'.trans hszEq, hszPos, hszLt, by omega, hinit'⟩ _ _ hS
      · -- Branch 4: Exit `while` loop (`items == 0`): shrink with `realloc(psl->dafsa, len)` and finish DAFSA!
        c_steps
        c_fn_name []
        c_steps
        c_call_lend [0] (⟨db, dblk', BitVec.ofNat 64 len⟩ : ReallocG)
          (fun _ hl => ⟨by
              simp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append,
                ofIntCast, IntKind.signed, IntKind.bits, Bool.false_eq_true, ↓reduceIte,
                BitVec.ofInt_natCast, BitVec.ofNat_toNat, BitVec.setWidth_eq], hl⟩)
          (fun _ hl2 _ => noGlobalAt_of_sepList hl2
            (show AllNonGlobal _ from ⟨slot_nonGlobal (by decide), slot_nonGlobal (by decide),
              slot_nonGlobal (by decide), slot_nonGlobal (by decide), slot_nonGlobal (by decide),
              arr_nonGlobal (by decide), sobj_nonGlobal (by decide), slot_nonGlobal (by decide),
              slot_nonGlobal (by decide), slot_nonGlobal (by decide), slot_nonGlobal (by decide),
              slot_nonGlobal (by decide), slot_nonGlobal (by decide), slot_nonGlobal (by decide),
              slot_nonGlobal (by decide), slot_nonGlobal (by decide), slot_nonGlobal (by decide),
              slot_nonGlobal (by decide), trivial⟩) hNoGlob)
        obtain ⟨wShr, hShrPost, hreShr⟩ := hS.head_elim
        rcases hShrPost with ⟨hlen0, rfl, hlEmp⟩ | ⟨hlenPos, rfl, hlKept⟩ | ⟨hlenPos, dbF, blkF, rfl, hszF, _, hcopyF, hlNew⟩
        · -- `len == 0` and `realloc` returned NULL (freed): `psl->dafsa = NULL`
          replace hS := (hreShr emp hlEmp).drop_emp (fun _ hh => hh)
          clear hreShr hlEmp
          have hlenEq0 : len = 0 := by rw [hlenToNat] at hlen0; exact hlen0
          c_steps
          · replace hS := hS.norm_ctxFull (i := 6) rfl (ctxRec_set_dafsa_and_size _ _ _ _ _ _ _ _ _)
            dsimp only [replaceAt] at hS
            rw [hlenBv] at hS
            exact psl_load_fp_finish_dafsa (L := L) hL hΓ hG hk (by omega) none hlenEq0 hS
          · exfalso; subst hlenEq0; exact hc rfl
        · -- `len > 0` and `realloc` returned NULL (kept `db`): `if (!len)` false
          replace hS := St.flat_head (hreShr _ hlKept)
          clear hreShr hlKept; simp only [List.cons_append, List.nil_append] at hS
          c_steps
          · exfalso; rw [hlenToNat] at hlenPos; omega
          · dsimp only [Option.getD]; c_steps
            replace hS := hS.norm_ctxFull (i := 7) rfl (ctxRec_set_dafsa_size _ _ _ _ _ _ _ _)
            dsimp only [replaceAt] at hS
            rw [hlenBv] at hS
            exact psl_load_fp_finish_dafsa (L := L) hL hΓ hG hk (by omega) (some (db, dblk'))
              ⟨by rw [hszEq', hszEq]; omega, fun i hi => by
                rw [hpres i (by simpa using hi)]; exact hinit i hi⟩ hS
        · -- `len > 0` and `realloc` returned `.ptr dbF 0`: `psl->dafsa = dbF`
          replace hS := St.flat_head (hreShr _ hlNew)
          clear hreShr hlNew; simp only [List.cons_append, List.nil_append] at hS
          c_steps
          replace hS := hS.norm_ctxFull (i := 7) rfl (ctxRec_set_dafsa_and_size _ _ _ _ _ _ _ _ _)
          dsimp only [replaceAt] at hS
          rw [hlenBv] at hS
          exact psl_load_fp_finish_dafsa (L := L) hL hΓ hG hk (by omega) (some (dbF, blkF))
            ⟨by rw [hszF, hlenToNat]; exact Nat.le_refl len, fun i hi => by
              rw [hcopyF i (by rw [hszEq', hszEq, hlenToNat]; omega),
                hpres i (by simpa using hi)]
              exact hinit i hi⟩ hS
  )

set_option maxHeartbeats 1500000 in
/-- Rule-insertion tail of the `psl_load_fp` text-list `do..while` loop:
`if (suffix_init(&suffix, p, linep - p) == 0) { ... }` followed by `hLoopCond`. -/
private theorem psl_load_fp_add_suffix {prog : Prog} {ext : ExtHandler} {G F : PMem}
    {isOpen : Stdio.OpenStream} {eBlk? : Option BlockId} {bBuiltin cb vb bFp : BlockId}
    {L : LoadFpLocals} {cf : Cont}
    {n : Nat} {mAdd : Mem} {osAdd : OSState}
    {entries : List BlockId} {ns' ne' nw' pIdx' lIdx : Nat} {u8 : BitVec 8}
    {valsZ : Nat → Option Val} {skipV' truncV isDafVal typeVal : BitVec 32}
    {sufpVal : Option Val} {flNew : BitVec 8}
    (hL : LoadFpLinked prog bBuiltin)
    (hΓ : TableValid prog strictC17 ext G (loadFpΓ isOpen eBlk? bBuiltin prog.tags) n)
    (hG : G.Sub F) (hNoGlob : NoGlobalAt eBlk? F)
    (hpLe : pIdx' ≤ lIdx) (hlLt : lIdx < 256)
    (_hns' : ns' ≤ 2147483647) (_hne' : ne' ≤ 2147483647) (_hnw' : nw' ≤ 2147483647)
    (hZ_at : valsZ lIdx = some (.int .i8 0))
    (hZ_lt : ∀ j, j < lIdx → ∃ x : BitVec 8, valsZ j = some (.int .i8 x) ∧ x.toNat ≠ 0)
    (hLoopCond : ∀ {mC : Mem} {osC : OSState} {entries' : List BlockId}
        {vSufp' : Option Val} {fl' : Option (BitVec 8)},
        St mC
          [arr prog.tags .stack L.bBuf (.int .i8) 256 valsZ,
           OwnedVec prog.tags vb entries',
           sobj prog.tags .heap cb ctxFullL (ctxRec (.ptr vb 0) .null 0 ns' ne' nw' u8),
           slot prog.tags .stack L.bIdna idnaP (some .null),
           slot prog.tags .stack L.bSkip (.int .i32) (some (.int .i32 skipV')),
           slot prog.tags .stack L.bTrunc (.int .i32) (some (.int .i32 truncV)),
           slot prog.tags .stack L.bIsDaf (.int .i32) (some (.int .i32 isDafVal)),
           slot prog.tags .stack L.bType (.int .i32) (some (.int .i32 typeVal)),
           slot prog.tags .stack L.bP (.ptr (.int .i8)) (some (.ptr L.bBuf (Int64.ofInt (pIdx' : Int)))),
           slot prog.tags .stack L.bLinep (.ptr (.int .i8)) (some (.ptr L.bBuf (Int64.ofInt (lIdx : Int)))),
           slot prog.tags .stack L.bSufp (.ptr entryT) vSufp',
           EntryRaw .stack L.bSuf fl',
           slot prog.tags .stack L.bPsl (.ptr (.typedef "psl_ctx_t" (.structTy "psl_ctx_st"))) (some (.ptr cb 0)),
           slot prog.tags .stack L.bFpSlot fileP (some (.ptr bFp 0))] F →
        SafeN prog strictC17 ext n
          (.running (.expr (.eval .rval (.var "fgets")
              (.callFnF loadFpFgetsArgs :: .assignRhsF .eq L.bLinep 0 (.ptr (.int .i8)) :: []))
            (.doWhileCond loadFpDoBody loadFpDoCond) []) (L.env prog) L.blks mC osC
            (.stmts loadFpAfterDo (.blockEnd (L.savedEnv prog) [L.bFpSlot] cf))))
    (hS : St mAdd
      [arr prog.tags .stack L.bBuf (.int .i8) 256 valsZ,
       OwnedVec prog.tags vb entries,
       sobj prog.tags .heap cb ctxFullL (ctxRec (.ptr vb 0) .null 0 ns' ne' nw' u8),
       slot prog.tags .stack L.bIdna idnaP (some .null),
       slot prog.tags .stack L.bSkip (.int .i32) (some (.int .i32 skipV')),
       slot prog.tags .stack L.bTrunc (.int .i32) (some (.int .i32 truncV)),
       slot prog.tags .stack L.bIsDaf (.int .i32) (some (.int .i32 isDafVal)),
       slot prog.tags .stack L.bType (.int .i32) (some (.int .i32 typeVal)),
       slot prog.tags .stack L.bP (.ptr (.int .i8)) (some (.ptr L.bBuf (Int64.ofInt (pIdx' : Int)))),
       slot prog.tags .stack L.bLinep (.ptr (.int .i8)) (some (.ptr L.bBuf (Int64.ofInt (lIdx : Int)))),
       slot prog.tags .stack L.bSufp (.ptr entryT) sufpVal,
       EntryRaw .stack L.bSuf (some flNew),
       slot prog.tags .stack L.bPsl (.ptr (.typedef "psl_ctx_t" (.structTy "psl_ctx_st"))) (some (.ptr cb 0)),
       slot prog.tags .stack L.bFpSlot fileP (some (.ptr bFp 0))] F) :
    SafeN prog strictC17 ext n
      (.running (.stmt (loadFpDoStmt 9)) (L.env prog) [] mAdd osAdd (.stmts [] (loadFpDoBlockCont prog L cf))) := by
  c_quiet (
  have hfl := hL.ctx_layout
  have hflE : HasLayout prog.tags entryT entryL := hasLayout_entryL prog.tags
  have ha128 : alignofTy prog.tags ((CTy.int .i8).array (some 128)) = 1 := by
    rw [alignofTy_array, alignofTy_scalar prog.tags (sk := .int .i8) rfl]; rfl
  have hp_sinit := hL.proto_suffix_init
  have hp_vadd := hL.proto_vector_add
  have hp_vget := hL.proto_vector_get
  have hp_puny := hL.proto_add_punycode
  have he_sinit := hL.no_enum "suffix_init" (by simp [loadFpCallees])
  have he_vadd := hL.no_enum "vector_add" (by simp [loadFpCallees])
  have he_vget := hL.no_enum "vector_get" (by simp [loadFpCallees])
  have he_puny := hL.no_enum "add_punycode_if_needed" (by simp [loadFpCallees])
  have hu_sinit := hL.unbound "suffix_init" (by simp [loadFpCallees])
  have hu_vadd := hL.unbound "vector_add" (by simp [loadFpCallees])
  have hu_vget := hL.unbound "vector_get" (by simp [loadFpCallees])
  have hu_puny := hL.unbound "add_punycode_if_needed" (by simp [loadFpCallees])
  dsimp only [loadFpDoStmt, loadFpDoBodyStmts, loadFpDoBody, loadFpStmts, pslTU_fn_psl_load_fp,
    List.drop, List.headD]
  c_steps
  c_fn_name []
  c_steps
  refine SafeN.arr_ptr_sub_i8 hS (by c_nth) rfl rfl hpLe (by omega) ?_
  c_steps
  have hsubToNat : (BitVec.ofInt 64 (Int64.ofInt ((lIdx - pIdx' : Nat) : Int)).toInt).toNat =
      lIdx - pIdx' := by
    have h1 : (Int64.ofInt ((lIdx - pIdx' : Nat) : Int)).toInt = ((lIdx - pIdx' : Nat) : Int) :=
      ofNat_off_toInt (o := lIdx - pIdx') (n := 256) (by omega) (by decide)
    rw [h1, BitVec.toNat_ofInt]; simp only [Nat.reducePow]; omega
  c_call_lend [11] (⟨L.bSuf, .stack, some flNew, L.bBuf, (pIdx' : Int), lIdx - pIdx'⟩ : SuffixInitG)
    (fun _ hl => ⟨⟨_, rfl, hsubToNat⟩, hl⟩)
    (fun _ hl2 _ => arr_fstr_sub hl2 (i := 0) rfl hpLe (by omega)
      ⟨0, hZ_at, rfl⟩ (fun j _ hj => hZ_lt j hj)
      (fun x bx hx => PMem.union_some.mpr (.inl hx)))
  obtain ⟨wSi, hSiPost, hreSi⟩ := hS.head_elim
  rcases hSiPost with ⟨rfl, hSiInit⟩ | ⟨rSi, rfl, hrSiNe, hSiRaw⟩
  · -- `suffix_init == 0`: add to vector and call `add_punycode_if_needed`!
    replace hS := St.flat_head (hreSi _ hSiInit)
    clear hreSi hSiInit; simp only [List.cons_append, List.nil_append] at hS
    obtain ⟨hOv, hRest, hOvP, hRestL, hdOv, hHOv⟩ := hS.focus (i := 2) rfl
    obtain ⟨hSh, hEnts, hdSE, rfl, hShP, hEntsP⟩ := sepList_append_iff.mp hOvP
    have hSh' : VecShell prog.tags vb entries hSh := by simpa [sepList, sep_emp_right] using hShP
    have hd1 : PMem.Disj hSh (PMem.union hEnts hRest) := fun x => by
      rcases hdSE x with h1 | h2
      · exact .inl h1
      · rcases hdOv x with hOvN | hRN
        · rw [PMem.union_none] at hOvN; exact .inl hOvN.1
        · rw [PMem.union_none]; exact .inr ⟨h2, hRN⟩
    have hd2 : PMem.Disj hEnts hRest := fun x => by
      rcases hdOv x with hOvN | hRN
      · rw [PMem.union_none] at hOvN; exact .inl hOvN.2
      · exact .inr hRN
    rw [PMem.union_assoc] at hHOv
    replace hS : St _ (VecShell prog.tags vb entries ::
        sepList (entries.map (OwnedEntry prog.tags)) ::
        removeAt _ 2) F :=
      St.of_cons hSh' (⟨hEnts, hRest, hd2, rfl, hEntsP, hRestL⟩) hd1 hHOv
    dsimp only [removeAt] at hS
    c_steps
    c_fn_name []
    c_steps
    c_fn_name []
    c_steps
    c_call_lend [0] (⟨vb, entries, L.bSuf, flNew⟩ : VecAddG)
      (fun _ hl => ⟨rfl, hl⟩)
      (fun _ hl2 _ => by
        refine ⟨noGlobalAt_of_sepList hl2
          (show AllNonGlobal _ from ⟨sepList_map_nonGlobal (fun _ => ownedEntry_nonGlobal) entries,
            entryInit_nonGlobal (by decide), arr_nonGlobal (by decide),
            sobj_nonGlobal (by decide), slot_nonGlobal (by decide),
            slot_nonGlobal (by decide), slot_nonGlobal (by decide),
            slot_nonGlobal (by decide), slot_nonGlobal (by decide),
            slot_nonGlobal (by decide), slot_nonGlobal (by decide),
            slot_nonGlobal (by decide), slot_nonGlobal (by decide),
            slot_nonGlobal (by decide), trivial⟩) hNoGlob, ?_⟩
        obtain ⟨h1, h2, _, heq, ⟨sblk, rfl, _, _, ⟨hsob⟩⟩, _⟩ :=
          (sepList_nth (i := 1) rfl).mp hl2
        exact ⟨sblk, PMem.union_some.mpr (.inl (heq ▸ PMem.union_some.mpr (.inl (PMem.single_self _ _)))),
          ⟨hsob⟩⟩)
    obtain ⟨wVa, hVaPost, hreVa⟩ := hS.head_elim
    rcases hVaPost with ⟨rfl, hlVa⟩ | ⟨bNew, rfl, hlVa⟩
    · -- `vector_add` returned `-1`
      replace hS := St.flat_head (hreVa _ hlVa)
      clear hreVa hlVa; simp only [List.cons_append, List.nil_append] at hS
      c_steps
      c_call_lend [] (vb, entries)
        (fun _ hl => ⟨⟨.ptr vb 0, BitVec.ofInt 32 (-1), rfl, .inr rfl⟩, hl⟩)
        (fun _ hl2 _ _ => vecShell_to_fVecShell hl2 (i := 0) rfl
          (fun x bx hx => PMem.union_some.mpr (.inl hx)))
      c_open ⟨hVgRes, hl⟩
      have hVgNull : rv = .null := by
        rcases hVgRes with ⟨habs, _⟩ | ⟨pos, hargs, hcase⟩
        · cases habs
        · injection hargs with _ h2; injection h2 with h3 _; injection h3 with _ hp
          subst hp
          rcases hcase with ⟨_, hnull⟩ | ⟨_, hge0, _⟩
          · exact hnull
          · exfalso; revert hge0; decide
      subst hVgNull
      c_steps
      replace hS := hS.merge01 (fun _ hl => by
        obtain ⟨h1, h2, hd, rfl, a1, a2⟩ := hl
        have a2' : sepList (entries.map (OwnedEntry prog.tags)) h2 := by
          simpa [sepList, sep_emp_right] using a2
        exact (sepList_append_iff (xs := [VecShell prog.tags vb entries])).mpr ⟨h1, h2, hd, rfl,
          by simpa [sepList, sep_emp_right] using a1, a2'⟩)
      obtain ⟨hEi, hR, hEip, hRest, hdE, hHE⟩ := hS.focus (i := 1) rfl
      replace hS := St.of_replace (i := 1) rfl hEip.toEntryRaw hRest hdE hHE
      dsimp only [replaceAt] at hS
      replace hS := hS.bring_front (i := 2) rfl; dsimp only [removeAt] at hS
      obtain ⟨hEr, hR, hErP, hRest, hdEr, hHEr⟩ := hS.focus (i := 2) rfl
      dsimp only [removeAt] at hRest
      have hS' : St _
          [arr prog.tags .stack L.bBuf (.int .i8) 256 valsZ,
           OwnedVec prog.tags vb entries,
           sobj prog.tags .heap cb ctxFullL (ctxRec (.ptr vb 0) .null 0 ns' ne' nw' u8),
           slot prog.tags .stack L.bIdna idnaP (some .null),
           slot prog.tags .stack L.bSkip (.int .i32) (some (.int .i32 skipV')),
           slot prog.tags .stack L.bTrunc (.int .i32) (some (.int .i32 truncV)),
           slot prog.tags .stack L.bIsDaf (.int .i32) (some (.int .i32 isDafVal)),
           slot prog.tags .stack L.bType (.int .i32) (some (.int .i32 typeVal)),
           slot prog.tags .stack L.bP (.ptr (.int .i8)) (some (.ptr L.bBuf (Int64.ofInt (pIdx' : Int)))),
           slot prog.tags .stack L.bLinep (.ptr (.int .i8)) (some (.ptr L.bBuf (Int64.ofInt (lIdx : Int)))),
           slot prog.tags .stack L.bSufp (.ptr entryT) (some .null),
           EntryRaw .stack L.bSuf (some flNew),
           slot prog.tags .stack L.bPsl (.ptr (.typedef "psl_ctx_t" (.structTy "psl_ctx_st"))) (some (.ptr cb 0)),
           slot prog.tags .stack L.bFpSlot fileP (some (.ptr bFp 0))] F :=
        ⟨_, (sepList_nth (i := 11) rfl).mpr ⟨hEr, hR, hdEr, rfl, hErP, hRest⟩, hHEr⟩
      exact hLoopCond hS'
    · -- `vector_add` returned `entries.length`, gave `[VecShell (entries ++ [bNew]), OwnedEntryAny bNew]`
      replace hS := St.flat_head (hreVa _ hlVa)
      clear hreVa hlVa; simp only [List.cons_append, List.nil_append] at hS
      have hLenBound : entries.length < 1073741824 := by
        obtain ⟨_, hlAll, _⟩ := hS
        obtain ⟨_, _, _, _, ⟨_, cap0, hcap0, hle0, _⟩, _⟩ := hlAll
        have hcapMax0 := hcap0.le_max
        simp at hle0; omega
      c_steps
      c_call_lend [] (vb, entries ++ [bNew])
        (fun _ hl => ⟨⟨.ptr vb 0, BitVec.ofInt 32 (entries.length : Int),
          by simp [ofIntCast, IntKind.signed, IntKind.bits, BitVec.ofInt_toInt], .inr rfl⟩, hl⟩)
        (fun _ hl2 _ _ => vecShell_to_fVecShell hl2 (i := 0) rfl
          (fun x bx hx => PMem.union_some.mpr (.inl hx)))
      c_open ⟨hVgRes, hl⟩
      have hVgPtr : rv = .ptr bNew 0 := by
        have hposToInt : (BitVec.ofInt 32 (entries.length : Int)).toInt = (entries.length : Int) :=
          ofInt32_toInt_of_range (by omega)
        rcases hVgRes with ⟨habs, _⟩ | ⟨pos, hargs, hcase⟩
        · cases habs
        · simp only [ofIntCast, IntKind.signed, IntKind.bits, BitVec.ofInt_toInt, ↓reduceIte,
            List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append] at hargs
          injection hargs with _ h2; injection h2 with h3 _; injection h3 with _ hp
          subst hp
          rcases hcase with ⟨hbad, _⟩ | ⟨hi, _, hrv⟩
          · exfalso; rw [hposToInt] at hbad; simp at hbad; omega
          · rw [hrv]; congr 1
            have hidx : (BitVec.ofInt 32 (entries.length : Int)).toInt.toNat = entries.length := by
              rw [hposToInt]; simp
            simp only [hidx]; simp
      subst hVgPtr
      c_steps
      simp only [ha128, memberBit, CTy.bitWidth?, alignUp, Int64.toInt_zero, Int.zero_add]
      refine SafeN.ownedEntryAny_set_label_self (mods := []) hS (by c_nth) (by simp [ModSet.conflicts]) ?_
      intro mLab hS
      dsimp only [replaceAt] at hS
      c_steps
      c_fn_name []
      c_steps
      obtain ⟨hBn0, hRBn0, ⟨flNew', hEiBn0⟩, hRestBn0, hdBn0, hHBn0⟩ := hS.focus (i := 1) rfl
      replace hS := St.of_replace (i := 1) rfl hEiBn0 hRestBn0 hdBn0 hHBn0
      dsimp only [replaceAt] at hS
      c_call_lend [0] (⟨.null, vb, entries ++ [bNew], bNew, flNew'⟩ : AddPunyG)
        (fun _ hl => ⟨rfl, hl⟩)
        (fun _ hl2 _ => by
          refine ⟨noGlobalAt_of_sepList hl2
            (show AllNonGlobal _ from ⟨entryInit_nonGlobal (by decide),
              sepList_map_nonGlobal (fun _ => ownedEntry_nonGlobal) entries,
              entryInit_nonGlobal (by decide), arr_nonGlobal (by decide),
              sobj_nonGlobal (by decide), slot_nonGlobal (by decide),
              slot_nonGlobal (by decide), slot_nonGlobal (by decide),
              slot_nonGlobal (by decide), slot_nonGlobal (by decide),
              slot_nonGlobal (by decide), slot_nonGlobal (by decide),
              slot_nonGlobal (by decide), slot_nonGlobal (by decide),
              slot_nonGlobal (by decide), trivial⟩) hNoGlob, ?_⟩
          obtain ⟨h1, h2, _, heq, ⟨eblk, rfl, _, _, ⟨hob⟩⟩, _⟩ :=
            (sepList_nth (i := 0) rfl).mp hl2
          exact ⟨eblk, PMem.union_some.mpr (.inl (heq ▸ PMem.union_some.mpr (.inl (PMem.single_self _ _)))),
            ⟨hob⟩⟩)
      obtain ⟨wAp, ⟨extra, hlAp⟩, hreAp⟩ := hS.head_elim
      have hlAp2 : sepList [VecShell prog.tags vb ((entries ++ [bNew]) ++ extra),
          sepList (extra.map (OwnedEntry prog.tags))] wAp := by
        obtain ⟨hSh, hEx, hd, rfl, hShP, hExP⟩ := sepList_append_iff.mp hlAp
        exact ⟨hSh, hEx, hd, rfl, by simpa [sepList, sep_emp_right] using hShP,
          by simpa [sepList, sep_emp_right] using hExP⟩
      replace hS := St.flat_head (hreAp _ hlAp2)
      clear hreAp hlAp hlAp2; simp only [List.cons_append, List.nil_append] at hS
      obtain ⟨hBn1, hRBn1, hEiBn1, hRestBn1, hdBn1, hHBn1⟩ := hS.focus (i := 2) rfl
      replace hS := St.of_replace (i := 2) (A' := OwnedEntry prog.tags bNew) rfl ⟨flNew', hEiBn1⟩
        hRestBn1 hdBn1 hHBn1
      dsimp only [replaceAt] at hS
      obtain ⟨hSh, hR1, hShP, hRest1, hd1, hH1⟩ := hS.focus (i := 0) rfl
      obtain ⟨hEx, hR2, hd2, rfl, hExP, ⟨hBn, hR3, hd3, rfl, hBnP, ⟨hEs, hR4, hd4, rfl, hEsP, hTail⟩⟩⟩ := hRest1
      have hAllEnts : sepList (((entries ++ [bNew]) ++ extra).map (OwnedEntry prog.tags))
          (PMem.union hEx (PMem.union hBn hEs)) := by
        have hdBnEs : PMem.Disj hBn hEs := fun x => by
          rcases hd3 x with h' | h'
          · exact .inl h'
          · rw [PMem.union_none] at h'; exact .inr h'.1
        have hdExBn : PMem.Disj hEx hBn := fun x => by
          rcases hd2 x with h' | h'
          · exact .inl h'
          · rw [PMem.union_none] at h'; exact .inr h'.1
        have hdExEs : PMem.Disj hEx hEs := fun x => by
          rcases hd2 x with h' | h'
          · exact .inl h'
          · obtain ⟨_, h2b⟩ := PMem.union_none.mp h'
            obtain ⟨h2c, _⟩ := PMem.union_none.mp h2b
            exact .inr h2c
        have hdEsBn : PMem.Disj hEs hBn := hdBnEs.symm
        have hEsBn : sepList ((entries ++ [bNew]).map (OwnedEntry prog.tags)) (PMem.union hEs hBn) := by
          rw [List.map_append, sepList_append_iff]
          exact ⟨hEs, hBn, hdEsBn, rfl, hEsP, by simpa [sepList, sep_emp_right] using hBnP⟩
        have hdEsBn_Ex : PMem.Disj (PMem.union hEs hBn) hEx := fun x => by
          rcases hdExEs x with h1 | h2
          · exact .inr h1
          · rcases hdExBn x with h3 | h4
            · exact .inr h3
            · rw [PMem.union_none]; exact .inl ⟨h2, h4⟩
        have hComm : PMem.union hEx (PMem.union hBn hEs) = PMem.union (PMem.union hEs hBn) hEx := by
          rw [PMem.union_comm hdBnEs, PMem.union_comm hdEsBn_Ex.symm]
        rw [hComm, List.map_append, sepList_append_iff]
        exact ⟨PMem.union hEs hBn, hEx, hdEsBn_Ex, rfl, hEsBn, hExP⟩
      have hdE_R4 : PMem.Disj (PMem.union hEx (PMem.union hBn hEs)) hR4 := fun x => by
        rcases hd4 x with hEsN | hR4N
        · rcases hd3 x with hBnN | h3N
          · rcases hd2 x with hExN | h2N
            · rw [PMem.union_none, PMem.union_none]; exact .inl ⟨hExN, hBnN, hEsN⟩
            · obtain ⟨_, h2b⟩ := PMem.union_none.mp h2N
              obtain ⟨_, h2c⟩ := PMem.union_none.mp h2b
              exact .inr h2c
          · rw [PMem.union_none] at h3N; exact .inr h3N.2
        · exact .inr hR4N
      have hdSh_E : PMem.Disj hSh (PMem.union hEx (PMem.union hBn hEs)) := fun x => by
        rcases hd1 x with h' | h'
        · exact .inl h'
        · obtain ⟨h1a, h1b⟩ := PMem.union_none.mp h'
          obtain ⟨h1c, h1d⟩ := PMem.union_none.mp h1b
          obtain ⟨h1e, _⟩ := PMem.union_none.mp h1d
          rw [PMem.union_none, PMem.union_none]; exact .inr ⟨h1a, h1c, h1e⟩
      have hdOv_R4 : PMem.Disj (PMem.union hSh (PMem.union hEx (PMem.union hBn hEs))) hR4 := fun x => by
        rcases hdE_R4 x with h1 | h2
        · rcases hd1 x with hShN | h1N
          · rw [PMem.union_none]; exact .inl ⟨hShN, h1⟩
          · obtain ⟨_, h1b⟩ := PMem.union_none.mp h1N
            obtain ⟨_, h1d⟩ := PMem.union_none.mp h1b
            obtain ⟨_, h1f⟩ := PMem.union_none.mp h1d
            exact .inr h1f
        · exact .inr h2
      have hOvNew : OwnedVec prog.tags vb ((entries ++ [bNew]) ++ extra)
          (PMem.union hSh (PMem.union hEx (PMem.union hBn hEs))) :=
        sepList_append_iff.mpr ⟨hSh, PMem.union hEx (PMem.union hBn hEs), hdSh_E, rfl,
          by simpa [sepList, sep_emp_right] using hShP, hAllEnts⟩
      have hAssoc : PMem.union hSh (PMem.union hEx (PMem.union hBn (PMem.union hEs hR4))) =
          PMem.union (PMem.union hSh (PMem.union hEx (PMem.union hBn hEs))) hR4 := by
        simp only [PMem.union_assoc]
      rw [hAssoc] at hH1
      replace hS : St _ (OwnedVec prog.tags vb ((entries ++ [bNew]) ++ extra) ::
          EntryInit prog.tags .stack L.bSuf true (some flNew) :: _) F :=
        St.of_cons hOvNew hTail hdOv_R4 hH1
      obtain ⟨hEi, hR, hEip, hRest, hdE, hHE⟩ := hS.focus (i := 1) rfl
      replace hS := St.of_replace (i := 1) rfl hEip.toEntryRaw hRest hdE hHE
      dsimp only [replaceAt] at hS
      replace hS := hS.bring_front (i := 2) rfl; dsimp only [removeAt] at hS
      c_steps
      obtain ⟨hEr, hR, hErP, hRest, hdEr, hHEr⟩ := hS.focus (i := 2) rfl
      dsimp only [removeAt] at hRest
      have hS' : St _
          [arr prog.tags .stack L.bBuf (.int .i8) 256 valsZ,
           OwnedVec prog.tags vb ((entries ++ [bNew]) ++ extra),
           sobj prog.tags .heap cb ctxFullL (ctxRec (.ptr vb 0) .null 0 ns' ne' nw' u8),
           slot prog.tags .stack L.bIdna idnaP (some .null),
           slot prog.tags .stack L.bSkip (.int .i32) (some (.int .i32 skipV')),
           slot prog.tags .stack L.bTrunc (.int .i32) (some (.int .i32 truncV)),
           slot prog.tags .stack L.bIsDaf (.int .i32) (some (.int .i32 isDafVal)),
           slot prog.tags .stack L.bType (.int .i32) (some (.int .i32 typeVal)),
           slot prog.tags .stack L.bP (.ptr (.int .i8)) (some (.ptr L.bBuf (Int64.ofInt (pIdx' : Int)))),
           slot prog.tags .stack L.bLinep (.ptr (.int .i8)) (some (.ptr L.bBuf (Int64.ofInt (lIdx : Int)))),
           slot prog.tags .stack L.bSufp (.ptr entryT) (some (.ptr bNew 0)),
           EntryRaw .stack L.bSuf (some flNew),
           slot prog.tags .stack L.bPsl (.ptr (.typedef "psl_ctx_t" (.structTy "psl_ctx_st"))) (some (.ptr cb 0)),
           slot prog.tags .stack L.bFpSlot fileP (some (.ptr bFp 0))] F :=
        ⟨_, (sepList_nth (i := 11) rfl).mpr ⟨hEr, hR, hdEr, rfl, hErP, hRest⟩, hHEr⟩
      exact hLoopCond hS'
  · -- `suffix_init != 0`: `EntryRaw` preserved at index 0; rotate back to index 11
    replace hS := St.flat_head (hreSi _ hSiRaw)
    clear hreSi hSiRaw; simp only [List.cons_append, List.nil_append] at hS
    c_steps
    · exact absurd (BitVec.eq_of_toInt_eq (hc.trans (by decide))) hrSiNe
    · dsimp only [Option.getD]; c_steps
      obtain ⟨hEr, hR, hErP, hRest, hdEr, hHEr⟩ := hS.focus (i := 0) rfl
      dsimp only [removeAt] at hRest
      have hS' : St _
          [arr prog.tags .stack L.bBuf (.int .i8) 256 valsZ,
           OwnedVec prog.tags vb entries,
           sobj prog.tags .heap cb ctxFullL (ctxRec (.ptr vb 0) .null 0 ns' ne' nw' u8),
           slot prog.tags .stack L.bIdna idnaP (some .null),
           slot prog.tags .stack L.bSkip (.int .i32) (some (.int .i32 skipV')),
           slot prog.tags .stack L.bTrunc (.int .i32) (some (.int .i32 truncV)),
           slot prog.tags .stack L.bIsDaf (.int .i32) (some (.int .i32 isDafVal)),
           slot prog.tags .stack L.bType (.int .i32) (some (.int .i32 typeVal)),
           slot prog.tags .stack L.bP (.ptr (.int .i8)) (some (.ptr L.bBuf (Int64.ofInt (pIdx' : Int)))),
           slot prog.tags .stack L.bLinep (.ptr (.int .i8)) (some (.ptr L.bBuf (Int64.ofInt (lIdx : Int)))),
           slot prog.tags .stack L.bSufp (.ptr entryT) sufpVal,
           EntryRaw .stack L.bSuf (some flNew),
           slot prog.tags .stack L.bPsl (.ptr (.typedef "psl_ctx_t" (.structTy "psl_ctx_st"))) (some (.ptr cb 0)),
           slot prog.tags .stack L.bFpSlot fileP (some (.ptr bFp 0))] F :=
        ⟨_, (sepList_nth (i := 11) rfl).mpr ⟨hEr, hR, hdEr, rfl, hErP, hRest⟩, hHEr⟩
      exact hLoopCond hS'
  )

set_option maxHeartbeats 2500000 in
/-- Text-list branch of `psl_load_fp` (entered at `if (is_dafsa) { ... }` when `is_dafsa == 0`). -/
private theorem psl_load_fp_text_branch {prog : Prog} {ext : ExtHandler} {G F : PMem}
    {isOpen : Stdio.OpenStream} {eBlk? : Option BlockId} {bBuiltin cb bFp : BlockId}
    {bIdna bSkip bTrunc bIsDaf bType bP bLinep bBuf bSufp bSuf bPsl bFpSlot : BlockId}
    {env : Env} {blks : List BlockId} {fs : List ExprFrame} {ctx : ExprCtx} {k : Cont}
    {n sn1 : Nat} {mT : Mem} {osT : OSState} {valsBuf1 : Nat → Option Val}
    (hL : LoadFpLinked prog bBuiltin) (hcbNe : cb ≠ bBuiltin)
    (hΓ : TableValid prog strictC17 ext G (loadFpΓ isOpen eBlk? bBuiltin prog.tags) n)
    (hG : G.Sub F) (hFStrm : FStream isOpen F bFp) (hNoGlob : NoGlobalAt eBlk? F)
    (hk : LoadFpPostCont prog ext F n env blks fs ctx k)
    (hsn1Lt : sn1 < 256) (hstr1 : IsStr valsBuf1 sn1)
    (hS : St mT
      [arr prog.tags .stack bBuf (.int .i8) 256 valsBuf1,
       sobj prog.tags .heap cb ctxFullL (ctxRec .null .null 0 0 0 0 0),
       slot prog.tags .stack bIdna idnaP none,
       slot prog.tags .stack bSkip (.int .i32) (some (.int .i32 (BitVec.ofInt 32 0))),
       slot prog.tags .stack bTrunc (.int .i32) none,
       slot prog.tags .stack bIsDaf (.int .i32) (some (.int .i32 (BitVec.ofInt 32 0))),
       slot prog.tags .stack bType (.int .i32) (some (.int .i32 (BitVec.ofInt 32 0))),
       slot prog.tags .stack bP (.ptr (.int .i8)) none,
       slot prog.tags .stack bLinep (.ptr (.int .i8)) (some (.ptr bBuf 0)),
       slot prog.tags .stack bSufp (.ptr entryT) none,
       slot prog.tags .stack bSuf entryT none,
       slot prog.tags .stack bPsl (.ptr (.typedef "psl_ctx_t" (.structTy "psl_ctx_st"))) (some (.ptr cb 0)),
       slot prog.tags .stack bFpSlot fileP (some (.ptr bFp 0))] F) :
    let L : LoadFpLocals := ⟨bIdna, bSkip, bTrunc, bIsDaf, bType, bP, bLinep, bBuf, bSufp, bSuf, bPsl, bFpSlot⟩
    SafeN prog strictC17 ext n
      (.running (.stmt loadFpIfDafsaStmt) (L.env prog) L.blks mT osT
        (.stmts loadFpAfterIfDafsa
          (.blockEnd (L.savedEnv prog) [L.bFpSlot]
            (.callFrame env blks (.ptr (.typedef "psl_ctx_t" (.structTy "psl_ctx_st")))
              pslTU_fn_psl_load_fp.body fs ctx k)))) := by
  c_quiet (
  let L : LoadFpLocals := ⟨bIdna, bSkip, bTrunc, bIsDaf, bType, bP, bLinep, bBuf, bSufp, bSuf, bPsl, bFpSlot⟩
  let cf : Cont := .callFrame env blks (.ptr (.typedef "psl_ctx_t" (.structTy "psl_ctx_st")))
    pslTU_fn_psl_load_fp.body fs ctx k
  have hfl := hL.ctx_layout
  have hsz256 : sizeofTy prog.tags ((CTy.int .i8).array (some 256)) = 256 := by
    rw [sizeofTy_array, sizeofTy_scalar prog.tags (sk := .int .i8) rfl]; decide
  have hsz128 : sizeofTy prog.tags ((CTy.int .i8).array (some 128)) = 128 := by
    rw [sizeofTy_array, sizeofTy_scalar prog.tags (sk := .int .i8) rfl]; decide
  have ha128 : alignofTy prog.tags ((CTy.int .i8).array (some 128)) = 1 := by
    rw [alignofTy_array, alignofTy_scalar prog.tags (sk := .int .i8) rfl]; rfl
  have hszPtr : sizeofTy prog.tags (CTy.int .i8).const_.ptr = 8 :=
    sizeofTy_scalar prog.tags (sk := .ptr) rfl
  have haPtr : alignofTy prog.tags (CTy.int .i8).const_.ptr = 8 :=
    alignofTy_scalar prog.tags (sk := .ptr) rfl
  have hszU16 : sizeofTy prog.tags (CTy.int .u16) = 2 :=
    sizeofTy_scalar prog.tags (sk := .int .u16) rfl
  have haU16 : alignofTy prog.tags (CTy.int .u16) = 2 :=
    alignofTy_scalar prog.tags (sk := .int .u16) rfl
  have hszU8 : sizeofTy prog.tags (CTy.int .u8) = 1 :=
    sizeofTy_scalar prog.tags (sk := .int .u8) rfl
  have haU8 : alignofTy prog.tags (CTy.int .u8) = 1 :=
    alignofTy_scalar prog.tags (sk := .int .u8) rfl
  have hp_fgets := hL.proto_fgets
  have hp_iopen := hL.proto_psl_idna_open
  have hp_valloc := hL.proto_vector_alloc
  have hp_strchr := hL.proto_strchr
  have hp_feof := hL.proto_feof
  have hp_issp := hL.proto_isspace_ascii
  have hp_strstr := hL.proto_strstr
  have hp_vsort := hL.proto_vector_sort
  have hp_smerge := hL.proto_suffix_merge_duplicates
  have hp_iclose := hL.proto_psl_idna_close
  have hp_scmpa := hL.proto_suffix_compare_array
  have he_fgets := hL.no_enum "fgets" (by simp [loadFpCallees])
  have he_iopen := hL.no_enum "psl_idna_open" (by simp [loadFpCallees])
  have he_valloc := hL.no_enum "vector_alloc" (by simp [loadFpCallees])
  have he_strchr := hL.no_enum "strchr" (by simp [loadFpCallees])
  have he_feof := hL.no_enum "feof" (by simp [loadFpCallees])
  have he_issp := hL.no_enum "isspace_ascii" (by simp [loadFpCallees])
  have he_strstr := hL.no_enum "strstr" (by simp [loadFpCallees])
  have he_vsort := hL.no_enum "vector_sort" (by simp [loadFpCallees])
  have he_smerge := hL.no_enum "suffix_merge_duplicates" (by simp [loadFpCallees])
  have he_iclose := hL.no_enum "psl_idna_close" (by simp [loadFpCallees])
  have he_scmpa := hL.no_enum "suffix_compare_array" (by simp [loadFpCallees])
  have hu_fgets := hL.unbound "fgets" (by simp [loadFpCallees])
  have hu_iopen := hL.unbound "psl_idna_open" (by simp [loadFpCallees])
  have hu_valloc := hL.unbound "vector_alloc" (by simp [loadFpCallees])
  have hu_strchr := hL.unbound "strchr" (by simp [loadFpCallees])
  have hu_feof := hL.unbound "feof" (by simp [loadFpCallees])
  have hu_issp := hL.unbound "isspace_ascii" (by simp [loadFpCallees])
  have hu_strstr := hL.unbound "strstr" (by simp [loadFpCallees])
  have hu_vsort := hL.unbound "vector_sort" (by simp [loadFpCallees])
  have hu_smerge := hL.unbound "suffix_merge_duplicates" (by simp [loadFpCallees])
  have hu_iclose := hL.unbound "psl_idna_close" (by simp [loadFpCallees])
  have hu_scmpa := hL.unbound "suffix_compare_array" (by simp [loadFpCallees])
  dsimp only [loadFpIfDafsaStmt, loadFpAfterIfDafsa, loadFpStmts, pslTU_fn_psl_load_fp,
    List.drop, List.headD]
  -- `if (is_dafsa)` is false (`0`), so step directly to `idna = psl_idna_open();`
  c_steps
  c_fn_name []
  c_steps
  c_call0 () (fun _ hl => ⟨rfl, hl⟩)
  c_open ⟨rfl, hl⟩
  c_steps
  -- `psl->suffixes = vector_alloc(8 * 1024, suffix_compare_array);`
  c_fn_name []
  c_steps
  c_fn_name []
  c_steps
  c_call_lend [] (8192 : Nat) (fun _ hl => ⟨⟨BitVec.ofInt 32 8192,
    by simp only [List.reverse_cons, List.reverse_nil, List.nil_append]; rfl,
    ⟨13, by decide, by decide⟩, by decide⟩, hl⟩)
    (fun _ hl2 _ => noGlobalAt_of_sepList hl2
      (show AllNonGlobal _ from ⟨arr_nonGlobal (by decide), sobj_nonGlobal (by decide),
        slot_nonGlobal (by decide), slot_nonGlobal (by decide), slot_nonGlobal (by decide),
        slot_nonGlobal (by decide), slot_nonGlobal (by decide), slot_nonGlobal (by decide),
        slot_nonGlobal (by decide), slot_nonGlobal (by decide), slot_nonGlobal (by decide),
        slot_nonGlobal (by decide), slot_nonGlobal (by decide), trivial⟩) hNoGlob)
  obtain ⟨wVa, hVaPost, hre⟩ := hS.head_elim
  rcases hVaPost with ⟨rfl, hlEmp⟩ | ⟨vb, rfl, hlShell⟩
  · -- `vector_alloc` returned NULL: `goto fail_idna;`
    replace hS := (hre emp hlEmp).drop_emp (fun _ hh => hh)
    clear hre hlEmp
    c_steps
    replace hS := hS.norm_ctxFull (i := 1) rfl (ctxRec_set_suffixes _ _ _ _ _ _ _ _)
    dsimp only [replaceAt] at hS
    replace hS := hS.swap01
    obtain ⟨hC, hR, hCs, hRest, hdC, hHC⟩ := hS.focus (i := 0) rfl
    replace hS := St.of_replace (i := 0) rfl (ctxFull_to_partial_empty hcbNe hCs) hRest hdC hHC
    dsimp only [replaceAt] at hS
    exact psl_load_fp_fail_idna hL hΓ hG hk hS
  · -- `vector_alloc` succeeded: `.ptr vb 0` with `VecShell prog.tags vb []`
    have hOv0 : OwnedVec prog.tags vb [] wVa := by
      unfold OwnedVec
      simpa [sepList, sep_emp_right] using hlShell
    replace hS := hre (OwnedVec prog.tags vb []) hOv0
    clear hre hlShell hOv0
    replace hS := hS.swap01
    c_steps
    replace hS := hS.norm_ctxFull (i := 2) rfl (ctxRec_set_suffixes _ _ _ _ _ _ _ _)
    dsimp only [replaceAt] at hS
    refine SafeN.arrow_lval rfl rfl (by simpa [fieldLayout?, CTy.unqual] using hL.ctx_utf8) ?_
    c_steps
    refine SafeN.ctxFull_assign_utf8 hS (by c_nth) rfl (by simp [ModSet.conflicts]) ?_
    intro u8Init _ mUtf hS
    dsimp only [replaceAt] at hS
    replace hS := hS.norm_ctxFull (i := 2) rfl (ctxRec_set_utf8 _ _ _ _ _ _ _ _)
    dsimp only [replaceAt] at hS
    obtain ⟨hSf, hR, hSfSlot, hRest, hdSf, hHSf⟩ := hS.focus (i := 11) rfl
    replace hS := St.of_replace (i := 11) rfl (slot_to_entryRaw hSfSlot) hRest hdSf hHSf
    dsimp only [replaceAt] at hS
    -- Enter `do { ... } while ((linep = fgets(buf, sizeof(buf), fp)));`
    c_steps
    c_step_core
    c_inv (fun (a : TextLoop) =>
      [arr prog.tags .stack bBuf (.int .i8) 256 a.valsBuf,
       OwnedVec prog.tags vb a.entries,
       sobj prog.tags .heap cb ctxFullL (ctxRec (.ptr vb 0) .null 0 a.ns a.ne a.nw a.u8),
       slot prog.tags .stack bIdna idnaP (some .null),
       slot prog.tags .stack bSkip (.int .i32) (some (.int .i32 a.skipVal)),
       slot prog.tags .stack bTrunc (.int .i32) a.truncVal,
       slot prog.tags .stack bIsDaf (.int .i32) (some (.int .i32 (BitVec.ofInt 32 0))),
       slot prog.tags .stack bType (.int .i32) (some (.int .i32 a.typeVal)),
       slot prog.tags .stack bP (.ptr (.int .i8)) a.pVal,
       slot prog.tags .stack bLinep (.ptr (.int .i8)) (some (.ptr bBuf 0)),
       slot prog.tags .stack bSufp (.ptr entryT) a.sufpVal,
       EntryRaw .stack bSuf a.fl?,
       slot prog.tags .stack bPsl (.ptr (.typedef "psl_ctx_t" (.structTy "psl_ctx_st"))) (some (.ptr cb 0)),
       slot prog.tags .stack bFpSlot fileP (some (.ptr bFp 0))])
      ⟨[], 0, 0, 0, by decide, by decide, by decide, u8Init, valsBuf1, sn1, hsn1Lt, hstr1,
       none, BitVec.ofInt 32 0, none, BitVec.ofInt 32 0, none, none⟩
    rename_i nDo _ _
    obtain ⟨entries, ns, ne, nw, hns, hne, hnw, u8, valsBuf, sn, hsn, hstr,
      pVal, typeVal, truncVal, skipVal, sufpVal, fl?⟩ := a
    dsimp only at hS
    -- Inside `c_inv`, the loop fuel is `nDo`, and `hΓ`, `hk`, `ih` are all at `nDo`.
    -- Helper for `goto fail_idna` inside the `do..while` loop (parameterized by fuel `mFuel ≤ nDo`)
    have hFailInLoop : ∀ {mFuel : Nat} (_ : mFuel ≤ nDo) {mF : Mem} {osF : OSState}
        {entries' : List BlockId} {ns' ne' nw' : Nat} {u8' : BitVec 8} {valsB' : Nat → Option Val}
        {vSkip' vTrunc' vType' vP' vLinep' vSufp' : Option Val} {fl' : Option (BitVec 8)},
        St mF
          [arr prog.tags .stack bBuf (.int .i8) 256 valsB',
           OwnedVec prog.tags vb entries',
           sobj prog.tags .heap cb ctxFullL (ctxRec (.ptr vb 0) .null 0 ns' ne' nw' u8'),
           slot prog.tags .stack bIdna idnaP (some .null),
           slot prog.tags .stack bSkip (.int .i32) vSkip',
           slot prog.tags .stack bTrunc (.int .i32) vTrunc',
           slot prog.tags .stack bIsDaf (.int .i32) (some (.int .i32 (BitVec.ofInt 32 0))),
           slot prog.tags .stack bType (.int .i32) vType',
           slot prog.tags .stack bP (.ptr (.int .i8)) vP',
           slot prog.tags .stack bLinep (.ptr (.int .i8)) vLinep',
           slot prog.tags .stack bSufp (.ptr entryT) vSufp',
           EntryRaw .stack bSuf fl',
           slot prog.tags .stack bPsl (.ptr (.typedef "psl_ctx_t" (.structTy "psl_ctx_st"))) (some (.ptr cb 0)),
           slot prog.tags .stack bFpSlot fileP (some (.ptr bFp 0))] F →
        SafeN prog strictC17 ext mFuel
          (.running (.expr (.eval .rval (.var "psl_idna_close") [.callFnF [.var "idna"]]) .discard [])
            (L.env prog) L.blks mF osF
            (.stmts [CStmt.labelStmt "fail" CStmt.nop, CStmt.expr ((CExpr.var "psl_free").call [CExpr.var "psl"]),
                CStmt.returnStmt (some (CExpr.cast CTy.void.ptr (CExpr.lit 0)).paren)]
              (.blockEnd (L.savedEnv prog) [L.bFpSlot] cf))) := by
      intro mFuel hmLe mF osF entries' ns' ne' nw' u8' valsB' vSkip' vTrunc' vType' vP' vLinep' vSufp' fl' hSF
      obtain ⟨hSf, hR, hSfRaw, hRest, hdSf, hHSf⟩ := hSF.focus (i := 11) rfl
      replace hSF := St.of_replace (i := 11) rfl (entryRaw_to_slot (tags := prog.tags) hSfRaw) hRest hdSf hHSf
      dsimp only [replaceAt] at hSF
      replace hSF := hSF.bring_front (i := 1) rfl; dsimp only [removeAt] at hSF
      replace hSF := hSF.bring_front (i := 2) rfl; dsimp only [removeAt] at hSF
      replace hSF := hSF.merge01 (fun _ hl => ctxFull_to_partial_vec hcbNe hl)
      exact psl_load_fp_fail_idna hL (TableValid.le hmLe hΓ) hG
        (fun rv m' os' h' hq hH' => SafeN.le hmLe (hk rv m' os' h' hq hH')) hSF
    -- Shared `do..while` condition handler (entered at `.var "fgets"` after `c_steps` past `continue;` / end-of-body)
    have hLoopCond : ∀ {mFuel : Nat} (_ : mFuel ≤ nDo) {mC : Mem} {osC : OSState}
        {entries' : List BlockId} {ns' ne' nw' : Nat}
        (_ : ns' ≤ 2147483647) (_ : ne' ≤ 2147483647) (_ : nw' ≤ 2147483647)
        {u8' : BitVec 8} {valsB' : Nat → Option Val}
        {vSkip' vType' : BitVec 32} {vTrunc' vP' vLinep' vSufp' : Option Val} {fl' : Option (BitVec 8)},
        St mC
          [arr prog.tags .stack bBuf (.int .i8) 256 valsB',
           OwnedVec prog.tags vb entries',
           sobj prog.tags .heap cb ctxFullL (ctxRec (.ptr vb 0) .null 0 ns' ne' nw' u8'),
           slot prog.tags .stack bIdna idnaP (some .null),
           slot prog.tags .stack bSkip (.int .i32) (some (.int .i32 vSkip')),
           slot prog.tags .stack bTrunc (.int .i32) vTrunc',
           slot prog.tags .stack bIsDaf (.int .i32) (some (.int .i32 (BitVec.ofInt 32 0))),
           slot prog.tags .stack bType (.int .i32) (some (.int .i32 vType')),
           slot prog.tags .stack bP (.ptr (.int .i8)) vP',
           slot prog.tags .stack bLinep (.ptr (.int .i8)) vLinep',
           slot prog.tags .stack bSufp (.ptr entryT) vSufp',
           EntryRaw .stack bSuf fl',
           slot prog.tags .stack bPsl (.ptr (.typedef "psl_ctx_t" (.structTy "psl_ctx_st"))) (some (.ptr cb 0)),
           slot prog.tags .stack bFpSlot fileP (some (.ptr bFp 0))] F →
        SafeN prog strictC17 ext mFuel
          (.running (.expr (.eval .rval (.var "fgets")
              (.callFnF loadFpFgetsArgs :: .assignRhsF .eq bLinep 0 (.ptr (.int .i8)) :: []))
            (.doWhileCond loadFpDoBody loadFpDoCond) []) (L.env prog) L.blks mC osC
            (.stmts loadFpAfterDo (.blockEnd (L.savedEnv prog) [L.bFpSlot] cf))) := by
      intro mFuel hmLe mC osC entries' ns' ne' nw' hns' hne' hnw' u8' valsB' vSkip' vType' vTrunc' vP' vLinep' vSufp' fl' hS
      refine SafeN.le hmLe ?_
      dsimp only [loadFpFgetsArgs, loadFpDoCond, loadFpDoBody, loadFpAfterDo, loadFpStmts,
        pslTU_fn_psl_load_fp, List.drop, List.headD]
      c_fn_name []
      c_steps
      c_call_lend [0] (⟨bBuf, .stack, 256, valsB', BitVec.ofInt 32 256, bFp⟩ : FgetsG)
        (fun _ hl => ⟨by
          simp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append]
          congr 1; congr 1
          simp only [bindingFn?, Option.map_none, Option.getD_none, hsz256]; decide,
          by dsimp only; decide, by dsimp only; decide, by dsimp only; decide, hl⟩)
        (fun _ hl2 hsub =>
          ⟨hFStrm.mono hsub,
           noGlobalAt_of_sepList hl2
             (show AllNonGlobal _ from ⟨ownedVec_nonGlobal, sobj_nonGlobal (by decide),
               slot_nonGlobal (by decide), slot_nonGlobal (by decide), slot_nonGlobal (by decide),
               slot_nonGlobal (by decide), slot_nonGlobal (by decide), slot_nonGlobal (by decide),
               slot_nonGlobal (by decide), slot_nonGlobal (by decide), entryRaw_nonGlobal (by decide),
               slot_nonGlobal (by decide), slot_nonGlobal (by decide), trivial⟩) hNoGlob⟩)
      obtain ⟨wFg2, hFg2Post, hre2⟩ := hS.head_elim
      rcases hFg2Post with ⟨rfl, valsNext, hlNext⟩ | ⟨rfl, valsNext, snNext, hsnNext, hstrNext, hlNext⟩
      · -- `fgets` returned NULL: exit `do..while` loop!
        replace hS := St.flat_head (hre2 _ hlNext)
        clear hre2 hlNext; simp only [List.cons_append, List.nil_append] at hS
        c_steps
        c_fn_name []
        c_steps
        c_call [1] (some (vb, entries')) (fun _ hl => ⟨rfl, hl⟩)
        obtain ⟨wVs, ⟨entries1, _, hlVs⟩, hreVs⟩ := hS.head_elim
        replace hS := St.flat_head (hreVs _ hlVs)
        clear hreVs hlVs; simp only [List.cons_append, List.nil_append] at hS
        c_steps
        c_fn_name []
        c_steps
        c_call [0] (some (vb, entries1)) (fun _ hl => ⟨rfl, hl⟩)
        obtain ⟨wSm, ⟨entries2, hlSm⟩, hreSm⟩ := hS.head_elim
        replace hS := St.flat_head (hreSm _ hlSm)
        clear hreSm hlSm; simp only [List.cons_append, List.nil_append] at hS
        c_steps
        c_fn_name []
        c_steps
        c_call_lend [] () (fun _ hl => ⟨⟨.null, rfl⟩, hl⟩) (fun _ _ _ => trivial)
        replace hS := hS.drop_emp (fun _ hh => hh)
        obtain ⟨hSf, hR, hSfRaw, hRest, hdSf, hHSf⟩ := hS.focus (i := 11) rfl
        replace hS := St.of_replace (i := 11) rfl (entryRaw_to_slot (tags := prog.tags) hSfRaw) hRest hdSf hHSf
        dsimp only [replaceAt] at hS
        replace hS := hS.bring_front (i := 2) rfl; dsimp only [removeAt] at hS
        replace hS := hS.merge01 (fun _ hl => ctxFull_to_loaded_vec hns' hne' hnw' hl)
        c_steps
        exact body_exit (S := pslLoadFpSpec isOpen eBlk? prog.tags) (g := some bFp)
          (args := [.ptr bFp 0]) hk hS (fun _ hl => .inr ⟨cb, rfl, hl⟩)
      · -- `fgets` returned `.ptr bBuf 0`: continue `do..while` loop!
        replace hS := St.flat_head (hre2 _ hlNext)
        clear hre2 hlNext; simp only [List.cons_append, List.nil_append] at hS
        have hsnNextLt : snNext < 256 := by
          dsimp only at hsnNext
          have : (BitVec.ofInt 32 256).toInt.toNat = 256 := by decide
          omega
        c_steps
        c_continue ⟨entries', ns', ne', nw', hns', hne', hnw', u8',
          valsNext, snNext, hsnNextLt, hstrNext, vP', vType', vTrunc', vSkip', vSufp', fl'⟩
    -- Now prove the `do..while` body!
    -- 1. `if (skip) { skip = !strchr(linep, '\x0a'); continue; }`
    c_steps
    · -- `skip != 0`
      c_fn_name []
      c_steps
      c_call_lend [] (⟨bBuf, 0, sn, BitVec.ofInt 32 10⟩ : StrChrG)
        (fun _ hl => ⟨rfl, hl⟩)
        (fun _ hl2 _ => (arr_cstr hl2 (i := 0) rfl ⟨rfl, rfl⟩ hsn hstr.1 hstr.2
          (fun x bx hx => PMem.union_some.mpr (.inl hx))).fstr)
      c_open ⟨hchr, hl⟩
      rcases hchr with rfl | ⟨j, rfl, _, _⟩
      · c_steps; exact hLoopCond (Nat.le_refl _) hns hne hnw hS
      · c_steps; exact hLoopCond (Nat.le_refl _) hns hne hnw hS
    · -- `skip == 0`: `truncated = !strchr(linep, '\x0a') && !feof(fp);`
      have hAfterTrunc : ∀ {mA : Mem} {osA : OSState} {truncV : BitVec 32},
          St mA
            [arr prog.tags .stack bBuf (.int .i8) 256 valsBuf,
             OwnedVec prog.tags vb entries,
             sobj prog.tags .heap cb ctxFullL (ctxRec (.ptr vb 0) .null 0 ns ne nw u8),
             slot prog.tags .stack bIdna idnaP (some .null),
             slot prog.tags .stack bSkip (.int .i32) (some (.int .i32 skipVal)),
             slot prog.tags .stack bTrunc (.int .i32) (some (.int .i32 truncV)),
             slot prog.tags .stack bIsDaf (.int .i32) (some (.int .i32 (BitVec.ofInt 32 0))),
             slot prog.tags .stack bType (.int .i32) (some (.int .i32 typeVal)),
             slot prog.tags .stack bP (.ptr (.int .i8)) pVal,
             slot prog.tags .stack bLinep (.ptr (.int .i8)) (some (.ptr bBuf 0)),
             slot prog.tags .stack bSufp (.ptr entryT) sufpVal,
             EntryRaw .stack bSuf fl?,
             slot prog.tags .stack bPsl (.ptr (.typedef "psl_ctx_t" (.structTy "psl_ctx_st"))) (some (.ptr cb 0)),
             slot prog.tags .stack bFpSlot fileP (some (.ptr bFp 0))] F →
          SafeN prog strictC17 ext nDo
            (.running (.stmt (loadFpDoStmt 2)) (L.env prog) [] mA osA
              (.stmts (loadFpDoTail 2) (loadFpDoBlockCont prog L cf))) := by
        intro mA osA truncV hS
        dsimp only [loadFpDoStmt, loadFpDoTail, loadFpDoBodyStmts, loadFpDoBody, loadFpStmts,
          pslTU_fn_psl_load_fp, List.drop, List.headD]
        -- Inner loop 1: `while (isspace_ascii(*linep)) linep++;`
        c_to_loop
        c_steps
        c_loop (fun (idx : { i : Nat // i ≤ sn }) =>
          [arr prog.tags .stack bBuf (.int .i8) 256 valsBuf,
           OwnedVec prog.tags vb entries,
           sobj prog.tags .heap cb ctxFullL (ctxRec (.ptr vb 0) .null 0 ns ne nw u8),
           slot prog.tags .stack bIdna idnaP (some .null),
           slot prog.tags .stack bSkip (.int .i32) (some (.int .i32 skipVal)),
           slot prog.tags .stack bTrunc (.int .i32) (some (.int .i32 truncV)),
           slot prog.tags .stack bIsDaf (.int .i32) (some (.int .i32 (BitVec.ofInt 32 0))),
           slot prog.tags .stack bType (.int .i32) (some (.int .i32 typeVal)),
           slot prog.tags .stack bP (.ptr (.int .i8)) pVal,
           slot prog.tags .stack bLinep (.ptr (.int .i8)) (some (.ptr bBuf (Int64.ofInt (idx.1 : Int)))),
           slot prog.tags .stack bSufp (.ptr entryT) sufpVal,
           EntryRaw .stack bSuf fl?,
           slot prog.tags .stack bPsl (.ptr (.typedef "psl_ctx_t" (.structTy "psl_ctx_st"))) (some (.ptr cb 0)),
           slot prog.tags .stack bFpSlot fileP (some (.ptr bFp 0))])
          ⟨0, Nat.zero_le sn⟩
        rename_i n1 _ _
        obtain ⟨idx, hidxLe⟩ := a
        dsimp only at hS
        have hle1 : n1 ≤ nDo := hle
        c_fn_name []
        c_steps
        obtain ⟨ch, hch, hch0⟩ := isStr_char_at hstr hidxLe
        refine SafeN.arr_ptr_deref_i8 hS (by c_nth) rfl rfl (by omega) hch ?_
        c_steps
        c_call_lend [] ch (fun _ hl => ⟨by
            simp only [List.reverse_cons, List.reverse_nil, List.nil_append,
              ofIntCast, IntKind.signed, IntKind.bits, ↓reduceIte, BitVec.ofInt_toInt], hl⟩)
          (fun _ _ _ => trivial)
        c_open ⟨⟨rSp, rfl, hrSp0⟩, hl⟩
        c_steps
        · -- `isspace_ascii(*linep) != 0`: `ch ≠ 0` so `idx < sn`; `linep++`
          have hchNe : ch ≠ 0 := fun h0 => by have h0' := hrSp0 h0; rw [h0'] at hc; exact hc rfl
          have hidxLt : idx < sn := Classical.byContradiction fun hge => by
            have hEq : idx = sn := by omega
            have h0 : ch.toNat = 0 := hch0.mpr hEq
            exact hchNe (BitVec.eq_of_toNat_eq h0)
          refine SafeN.arr_ptr_inc_i8 hS (by c_nth) (by c_nth) rfl rfl rfl
            (by simp [ModSet.conflicts]) rfl (.inr ⟨rfl, rfl⟩) (by omega) ?_
          intro mInc hS
          dsimp only [replaceAt] at hS
          c_steps
          c_continue ⟨idx + 1, by omega⟩
        · -- Exit whitespace loop: `if (!*linep) continue;`
          c_steps
          refine SafeN.arr_ptr_deref_i8 hS (by c_nth) rfl rfl (by omega) hch ?_
          c_steps
          · exact hLoopCond hle1 hns hne hnw hS
          · have hidxLt : idx < sn := Classical.byContradiction fun hge => by
              have hEq : idx = sn := by omega
              have h0 : ch.toNat = 0 := hch0.mpr hEq
              have h0i : ch.toInt = 0 := (toInt_eq_zero_iff8 ch).mpr h0
              omega
            have hParseRule : ∀ {mR : Mem} {osR : OSState},
                St mR
                  [arr prog.tags .stack bBuf (.int .i8) 256 valsBuf,
                   OwnedVec prog.tags vb entries,
                   sobj prog.tags .heap cb ctxFullL (ctxRec (.ptr vb 0) .null 0 ns ne nw u8),
                   slot prog.tags .stack bIdna idnaP (some .null),
                   slot prog.tags .stack bSkip (.int .i32) (some (.int .i32 skipVal)),
                   slot prog.tags .stack bTrunc (.int .i32) (some (.int .i32 truncV)),
                   slot prog.tags .stack bIsDaf (.int .i32) (some (.int .i32 (BitVec.ofInt 32 0))),
                   slot prog.tags .stack bType (.int .i32) (some (.int .i32 typeVal)),
                   slot prog.tags .stack bP (.ptr (.int .i8)) pVal,
                   slot prog.tags .stack bLinep (.ptr (.int .i8)) (some (.ptr bBuf (Int64.ofInt (idx : Int)))),
                   slot prog.tags .stack bSufp (.ptr entryT) sufpVal,
                   EntryRaw .stack bSuf fl?,
                   slot prog.tags .stack bPsl (.ptr (.typedef "psl_ctx_t" (.structTy "psl_ctx_st"))) (some (.ptr cb 0)),
                   slot prog.tags .stack bFpSlot fileP (some (.ptr bFp 0))] F →
                SafeN prog strictC17 ext n1
                  (.running (.stmt (loadFpDoStmt 5)) (L.env prog) [] mR osR
                    (.stmts (loadFpDoTail 5) (loadFpDoBlockCont prog L cf))) := by
              intro mR osR hS
              dsimp only [loadFpDoStmt, loadFpDoTail, loadFpDoBodyStmts, loadFpDoBody, loadFpStmts,
                pslTU_fn_psl_load_fp, List.drop, List.headD]
              c_to_loop
              c_steps
              c_loop (fun (lIdx : { l : Nat // idx ≤ l ∧ l ≤ sn }) =>
                [arr prog.tags .stack bBuf (.int .i8) 256 valsBuf,
                 OwnedVec prog.tags vb entries,
                 sobj prog.tags .heap cb ctxFullL (ctxRec (.ptr vb 0) .null 0 ns ne nw u8),
                 slot prog.tags .stack bIdna idnaP (some .null),
                 slot prog.tags .stack bSkip (.int .i32) (some (.int .i32 skipVal)),
                 slot prog.tags .stack bTrunc (.int .i32) (some (.int .i32 truncV)),
                 slot prog.tags .stack bIsDaf (.int .i32) (some (.int .i32 (BitVec.ofInt 32 0))),
                 slot prog.tags .stack bType (.int .i32) (some (.int .i32 typeVal)),
                 slot prog.tags .stack bP (.ptr (.int .i8)) (some (.ptr bBuf (Int64.ofInt (idx : Int)))),
                 slot prog.tags .stack bLinep (.ptr (.int .i8)) (some (.ptr bBuf (Int64.ofInt (lIdx.1 : Int)))),
                 slot prog.tags .stack bSufp (.ptr entryT) sufpVal,
                 EntryRaw .stack bSuf fl?,
                 slot prog.tags .stack bPsl (.ptr (.typedef "psl_ctx_t" (.structTy "psl_ctx_st"))) (some (.ptr cb 0)),
                 slot prog.tags .stack bFpSlot fileP (some (.ptr bFp 0))])
                ⟨idx, Nat.le_refl idx, Nat.le_of_lt hidxLt⟩
              rename_i n2 _ _
              obtain ⟨lIdx, hIdxLe, hlSn⟩ := a
              dsimp only at hS
              have hle2 : n2 ≤ nDo := Nat.le_trans hle hle1
              have hAfterScan : ∀ {mE : Mem} {osE : OSState},
                  St mE
                    [arr prog.tags .stack bBuf (.int .i8) 256 valsBuf,
                     OwnedVec prog.tags vb entries,
                     sobj prog.tags .heap cb ctxFullL (ctxRec (.ptr vb 0) .null 0 ns ne nw u8),
                     slot prog.tags .stack bIdna idnaP (some .null),
                     slot prog.tags .stack bSkip (.int .i32) (some (.int .i32 skipVal)),
                     slot prog.tags .stack bTrunc (.int .i32) (some (.int .i32 truncV)),
                     slot prog.tags .stack bIsDaf (.int .i32) (some (.int .i32 (BitVec.ofInt 32 0))),
                     slot prog.tags .stack bType (.int .i32) (some (.int .i32 typeVal)),
                     slot prog.tags .stack bP (.ptr (.int .i8)) (some (.ptr bBuf (Int64.ofInt (idx : Int)))),
                     slot prog.tags .stack bLinep (.ptr (.int .i8)) (some (.ptr bBuf (Int64.ofInt (lIdx : Int)))),
                     slot prog.tags .stack bSufp (.ptr entryT) sufpVal,
                     EntryRaw .stack bSuf fl?,
                     slot prog.tags .stack bPsl (.ptr (.typedef "psl_ctx_t" (.structTy "psl_ctx_st"))) (some (.ptr cb 0)),
                     slot prog.tags .stack bFpSlot fileP (some (.ptr bFp 0))] F →
                  SafeN prog strictC17 ext n2
                    (.running (.stmt (loadFpDoStmt 6)) (L.env prog) [] mE osE
                      (.stmts (loadFpDoTail 6) (loadFpDoBlockCont prog L cf))) := by
                intro mE osE hS
                dsimp only [loadFpDoStmt, loadFpDoTail, loadFpDoBodyStmts, loadFpDoBody, loadFpStmts,
                  pslTU_fn_psl_load_fp, List.drop, List.headD]
                c_join (fun (skipV' : BitVec 32) =>
                  [arr prog.tags .stack bBuf (.int .i8) 256 valsBuf,
                   OwnedVec prog.tags vb entries,
                   sobj prog.tags .heap cb ctxFullL (ctxRec (.ptr vb 0) .null 0 ns ne nw u8),
                   slot prog.tags .stack bIdna idnaP (some .null),
                   slot prog.tags .stack bSkip (.int .i32) (some (.int .i32 skipV')),
                   slot prog.tags .stack bTrunc (.int .i32) (some (.int .i32 truncV)),
                   slot prog.tags .stack bIsDaf (.int .i32) (some (.int .i32 (BitVec.ofInt 32 0))),
                   slot prog.tags .stack bType (.int .i32) (some (.int .i32 typeVal)),
                   slot prog.tags .stack bP (.ptr (.int .i8)) (some (.ptr bBuf (Int64.ofInt (idx : Int)))),
                   slot prog.tags .stack bLinep (.ptr (.int .i8)) (some (.ptr bBuf (Int64.ofInt (lIdx : Int)))),
                   slot prog.tags .stack bSufp (.ptr entryT) sufpVal,
                   EntryRaw .stack bSuf fl?,
                   slot prog.tags .stack bPsl (.ptr (.typedef "psl_ctx_t" (.structTy "psl_ctx_st"))) (some (.ptr cb 0)),
                   slot prog.tags .stack bFpSlot fileP (some (.ptr bFp 0))])
                  skipVal
                · -- After `if (truncated) { ... }`: `*linep = 0; ...`
                  rename_i skipV'
                  c_steps
                  refine SafeN.arr_ptr_write_i8_zero hS (by c_nth) rfl rfl rfl (by omega) ?_
                  intro mZ hS
                  dsimp only [replaceAt] at hS
                  let valsZ := setAt valsBuf lIdx (some (.int .i8 0))
                  have hZ_at : valsZ lIdx = some (.int .i8 0) := setAt_same _ _ _
                  have hZ_lt : ∀ j, j < lIdx → ∃ x : BitVec 8, valsZ j = some (.int .i8 x) ∧ x.toNat ≠ 0 := by
                    intro j hj
                    obtain ⟨x, hx, hxNe⟩ := hstr.2 j (by omega)
                    exact ⟨x, (setAt_ne _ _ (by omega)).trans hx, hxNe⟩
                  have hZ_char : ∀ q, q ≤ lIdx → ∃ x : BitVec 8, valsZ q = some (.int .i8 x) ∧ (x.toNat = 0 ↔ q = lIdx) := by
                    intro q hq
                    by_cases hEq : q = lIdx
                    · subst hEq; exact ⟨0, hZ_at, by simp⟩
                    · obtain ⟨x, hx, hxNe⟩ := hZ_lt q (by omega)
                      exact ⟨x, hx, ⟨fun h0 => absurd h0 hxNe, fun h => absurd h hEq⟩⟩
                  -- Dispatch on `*p == '!'` / `*p == '*'` / else!
                  c_steps
                  obtain ⟨chP, hchP, hchP0⟩ := hZ_char idx hIdxLe
                  refine SafeN.arr_ptr_deref_i8 hS (by c_nth) rfl rfl (by omega) hchP ?_
                  c_steps
                  · -- `*p == '!'`
                    have hidxLtL : idx < lIdx := Classical.byContradiction fun hge => by
                      have hEq : idx = lIdx := by omega
                      have h0 : chP.toNat = 0 := hchP0.mpr hEq
                      have h0i : chP.toInt = 0 := (toInt_eq_zero_iff8 chP).mpr h0
                      rw [h0i] at hc; exact absurd hc (by decide)
                    refine SafeN.arr_ptr_inc_i8 hS (by c_nth) (by c_nth) rfl rfl rfl
                      (by simp [ModSet.conflicts]) rfl (.inr ⟨rfl, rfl⟩) (by omega) ?_
                    intro mIncP hS
                    dsimp only [replaceAt] at hS
                    c_steps
                    simp only [hsz128, ha128, hszPtr, haPtr, hszU16, haU16, hszU8, haU8,
                      memberBit, CTy.bitWidth?, alignUp, Option.isSome, Option.getD,
                      Int64.toInt_zero, Int.zero_add, Bool.false_eq_true, ↓reduceIte]
                    refine SafeN.entryRaw_assign_flags (mods := []) hS (by c_nth)
                      (newFl := BitVec.ofInt 8 _)
                      (by simp only [castVal, CTy.unqual, CTy.isVoid, CTy.intKind?, IntKind.signed,
                            IntKind.bits, Bool.false_eq_true, ↓reduceIte, ofIntCast]; rfl)
                      (by simp [ModSet.conflicts]) ?_
                    intro mFl hS
                    dsimp only [replaceAt] at hS
                    have hneToInt : (BitVec.ofNat 32 ne).toInt = (ne : Int) := by
                      rw [← BitVec.ofInt_natCast]; exact ofInt32_toInt_of_range (by omega)
                    c_steps
                    · simp only [freeStack_nil]; exact hFailInLoop hle2 hS
                    · dsimp only [Option.getD]; c_steps
                      have hneLt : ne < 2147483647 := by omega
                      refine SafeN.ctxFull_inc_i32 (f := "nexceptions") (o := 28) hS (by c_nth) rfl rfl rfl rfl hneLt rfl ?_
                      intro mIncNe hS
                      dsimp only [replaceAt] at hS
                      replace hS := hS.norm_ctxFull (i := 2) rfl (ctxRec_set_ne _ _ _ _ _ _ _ _)
                      dsimp only [replaceAt] at hS
                      c_to_if
                      exact psl_load_fp_add_suffix (L := L) (cf := cf) hL hΓ hG hNoGlob
                        (by omega) (by omega) hns (by omega) hnw hZ_at hZ_lt
                        (fun hSC => hLoopCond hle2 hns (by omega) hnw hSC) hS
                  · -- `*p != '!'`: check `if (*p == '*')`
                    c_steps
                    refine SafeN.arr_ptr_deref_i8 hS (by c_nth) rfl rfl (by omega) hchP ?_
                    c_steps
                    · -- `*p == '*'`
                      have hidxLtL : idx < lIdx := Classical.byContradiction fun hge => by
                        have hEq : idx = lIdx := by omega
                        have h0 : chP.toNat = 0 := hchP0.mpr hEq
                        have h0i : chP.toInt = 0 := (toInt_eq_zero_iff8 chP).mpr h0
                        rw [h0i] at hc; exact absurd hc (by decide)
                      refine SafeN.arr_ptr_inc_i8 hS (by c_nth) (by c_nth) rfl rfl rfl
                        (by simp [ModSet.conflicts]) rfl (.inl ⟨rfl, rfl⟩) (by omega) ?_
                      intro mIncP hS
                      dsimp only [replaceAt] at hS
                      obtain ⟨chP1, hchP1, hchP1_0⟩ := hZ_char (idx + 1) (by omega)
                      have hnePBuf : L.bP ≠ bBuf := st_block_ne hS (i := 8) (j := 0) rfl rfl isBlock_slot isBlock_arr (by decide)
                      obtain ⟨hA0, hR0, hArr0, _, _, hH0⟩ := hS.focus (i := 0) rfl
                      unfold arr at hArr0
                      obtain ⟨blkBuf, rfl, hszB, _, _, _, hvalB⟩ := hArr0
                      have hbmB : mIncP.blocks bBuf = some blkBuf :=
                        hH0.block (PMem.union_some.mpr (.inl (PMem.single_self _ _)))
                      have hsz1 : sizeofTy prog.tags (.int .i8) = 1 :=
                        sizeofTy_scalar prog.tags (sk := .int .i8) rfl
                      have hrdP1 : readVal prog.tags mIncP bBuf (Int64.ofInt ((idx + 1 : Nat) : Int)) (.int .i8) =
                          some (.int .i8 chP1) := by
                        have := hvalB (idx + 1) (.int .i8 chP1) (by omega) hchP1 mIncP hbmB
                        rw [hsz1] at this
                        change readVal prog.tags mIncP bBuf (Int64.ofInt (((idx + 1 : Nat) : Int) * 1)) (.int .i8) = _ at this
                        rw [Int.mul_one] at this
                        exact this
                      refine SafeN.of_exprPure (by
                        unfold stepExprPure readPlace
                        simp only [CTy.unqual, ModSet.conflicts, List.any_cons, List.any_nil,
                          beq_false_of_ne hnePBuf, Bool.false_and, Bool.or_false, Bool.not_false,
                          guard_true, hrdP1, CTy.decay, Option.map_some, bind, Option.bind, pure, Pure.pure]; rfl) ?_
                      c_steps
                      · exact hLoopCond hle2 hns hne hnw hS
                      · dsimp only [Option.getD]; c_steps
                        have hidx1LtL : idx + 1 < lIdx := Classical.byContradiction fun hge => by
                          have hEq : idx + 1 = lIdx := by omega
                          have h0 : chP1.toNat = 0 := hchP1_0.mpr hEq
                          have h0i : chP1.toInt = 0 := (toInt_eq_zero_iff8 chP1).mpr h0
                          rw [h0i] at hc; exact absurd hc (by decide)
                        refine SafeN.arr_ptr_inc_i8 hS (by c_nth) (by c_nth) rfl rfl rfl
                          (by simp [ModSet.conflicts]) rfl (.inr ⟨rfl, rfl⟩) (by omega) ?_
                        intro mIncP2 hS
                        dsimp only [replaceAt] at hS
                        c_steps
                        simp only [hsz128, ha128, hszPtr, haPtr, hszU16, haU16, hszU8, haU8,
                          memberBit, CTy.bitWidth?, alignUp, Option.isSome, Option.getD,
                          Int64.toInt_zero, Int.zero_add, Bool.false_eq_true, ↓reduceIte]
                        refine SafeN.entryRaw_assign_flags (mods := []) hS (by c_nth)
                          (newFl := BitVec.ofInt 8 _)
                          (by simp only [castVal, CTy.unqual, CTy.isVoid, CTy.intKind?, IntKind.signed,
                                IntKind.bits, Bool.false_eq_true, ↓reduceIte, ofIntCast]; rfl)
                          (by simp [ModSet.conflicts]) ?_
                        intro mFl hS
                        dsimp only [replaceAt] at hS
                        have hnwToInt : (BitVec.ofNat 32 nw).toInt = (nw : Int) := by
                          rw [← BitVec.ofInt_natCast]; exact ofInt32_toInt_of_range (by omega)
                        have hnsToInt : (BitVec.ofNat 32 ns).toInt = (ns : Int) := by
                          rw [← BitVec.ofInt_natCast]; exact ofInt32_toInt_of_range (by omega)
                        c_steps
                        · simp only [freeStack_nil]; exact hFailInLoop hle2 hS
                        · c_steps
                          · simp only [freeStack_nil]; exact hFailInLoop hle2 hS
                          · dsimp only [Option.getD]; c_steps
                            have hnwLt : nw < 2147483647 := by omega
                            have hnsLt : ns < 2147483647 := by omega
                            refine SafeN.ctxFull_inc_i32 (f := "nwildcards") (o := 32) hS (by c_nth) rfl rfl rfl rfl hnwLt rfl ?_
                            intro mIncNw hS
                            dsimp only [replaceAt] at hS
                            replace hS := hS.norm_ctxFull (i := 2) rfl (ctxRec_set_nw _ _ _ _ _ _ _ _)
                            dsimp only [replaceAt] at hS
                            c_steps
                            refine SafeN.ctxFull_inc_i32 (f := "nsuffixes") (o := 24) hS (by c_nth) rfl rfl rfl rfl hnsLt rfl ?_
                            intro mIncNs hS
                            dsimp only [replaceAt] at hS
                            replace hS := hS.norm_ctxFull (i := 2) rfl (ctxRec_set_ns _ _ _ _ _ _ _ _)
                            dsimp only [replaceAt] at hS
                            c_to_if
                            exact psl_load_fp_add_suffix (L := L) (cf := cf) hL hΓ hG hNoGlob
                              (by omega) (by omega) (by omega) hne (by omega) hZ_at hZ_lt
                              (fun hSC => hLoopCond hle2 (by omega) hne (by omega) hSC) hS
                    · -- Normal rule
                      c_steps
                      simp only [hsz128, ha128, hszPtr, haPtr, hszU16, haU16, hszU8, haU8,
                        memberBit, CTy.bitWidth?, alignUp, Option.isSome, Option.getD,
                        Int64.toInt_zero, Int.zero_add, Bool.false_eq_true, ↓reduceIte]
                      refine SafeN.entryRaw_assign_flags (mods := []) hS (by c_nth)
                        (newFl := BitVec.ofInt 8 _)
                        (by simp only [castVal, CTy.unqual, CTy.isVoid, CTy.intKind?, IntKind.signed,
                              IntKind.bits, Bool.false_eq_true, ↓reduceIte, ofIntCast]; rfl)
                        (by simp [ModSet.conflicts]) ?_
                      intro mFl hS
                      dsimp only [replaceAt] at hS
                      have hnsToInt : (BitVec.ofNat 32 ns).toInt = (ns : Int) := by
                        rw [← BitVec.ofInt_natCast]; exact ofInt32_toInt_of_range (by omega)
                      c_steps
                      · simp only [freeStack_nil]; exact hFailInLoop hle2 hS
                      · dsimp only [Option.getD]; c_steps
                        have hnsLt : ns < 2147483647 := by omega
                        refine SafeN.ctxFull_inc_i32 (f := "nsuffixes") (o := 24) hS (by c_nth) rfl rfl rfl rfl hnsLt rfl ?_
                        intro mIncNs hS
                        dsimp only [replaceAt] at hS
                        replace hS := hS.norm_ctxFull (i := 2) rfl (ctxRec_set_ns _ _ _ _ _ _ _ _)
                        dsimp only [replaceAt] at hS
                        c_to_if
                        exact psl_load_fp_add_suffix (L := L) (cf := cf) hL hΓ hG hNoGlob
                          hIdxLe (by omega) (by omega) hne hnw hZ_at hZ_lt
                          (fun hSC => hLoopCond hle2 (by omega) hne hnw hSC) hS
                · -- Evaluate `if (truncated) { if (!*linep) goto fail_idna; skip = 1; }`
                  c_steps
                  · obtain ⟨chL, hchL, _⟩ := isStr_char_at hstr hlSn
                    refine SafeN.arr_ptr_deref_i8 hS (by c_nth) rfl rfl (by omega) hchL ?_
                    c_steps
                    · simp only [freeStack_nil]; exact hFailInLoop hle2 hS
                    · c_steps; c_joined (BitVec.ofInt 32 1)
                  · dsimp only [Option.getD]; c_steps; c_joined skipVal
              -- Loop condition of `for (p = linep; *linep && !isspace_ascii(*linep); ) linep++;`
              c_step_core
              c_steps
              obtain ⟨chL, hchL, hchL0⟩ := isStr_char_at hstr hlSn
              refine SafeN.arr_ptr_deref_i8 hS (by c_nth) rfl rfl (by omega) hchL ?_
              c_steps
              · have hlLt : lIdx < sn := Classical.byContradiction fun hge => by
                  have hEq : lIdx = sn := by omega
                  have h0 : chL.toNat = 0 := hchL0.mpr hEq
                  have h0i : chL.toInt = 0 := (toInt_eq_zero_iff8 chL).mpr h0
                  omega
                c_fn_name []
                c_steps
                refine SafeN.arr_ptr_deref_i8 hS (by c_nth) rfl rfl (by omega) hchL ?_
                c_steps
                c_call_lend [] chL (fun _ hl => ⟨by
                    simp only [List.reverse_cons, List.reverse_nil, List.nil_append,
                      ofIntCast, IntKind.signed, IntKind.bits, ↓reduceIte, BitVec.ofInt_toInt], hl⟩)
                  (fun _ _ _ => trivial)
                c_open ⟨⟨rSp2, rfl, _⟩, hl⟩
                c_steps
                · refine SafeN.arr_ptr_inc_i8 hS (by c_nth) (by c_nth) rfl rfl rfl
                    (by simp [ModSet.conflicts]) rfl (.inr ⟨rfl, rfl⟩) (by omega) ?_
                  intro mIncL hS
                  dsimp only [replaceAt] at hS
                  c_steps
                  c_continue ⟨lIdx + 1, by omega, by omega⟩
                · c_to_if; exact hAfterScan hS
              · c_exec_step; c_to_if; exact hAfterScan hS
            -- Back from `if (!*linep) continue;`: check `if (*linep == '/' && linep[1] == '/')`
            c_steps
            refine SafeN.arr_ptr_deref_i8 hS (by c_nth) rfl rfl (by omega) hch ?_
            c_steps
            · -- `*linep == '/'`: check `linep[1] == '/'`
              obtain ⟨ch1, hch1, hch1_0⟩ := isStr_char_at hstr (by omega : idx + 1 ≤ sn)
              refine SafeN.arr_ptr_index_i8 hS (by c_nth) rfl (by decide) rfl (by omega) hch1 ?_
              c_steps
              · -- `linep[1] == '/'` and `!type`: `'/' = 47 ≠ 0`, so `idx + 2 ≤ sn`!
                have htype0 : typeVal.toNat = 0 := hc
                have hch1Eq : ch1.toInt.bmod 4294967296 = 47 := by assumption
                have hidx2Le : idx + 2 ≤ sn := Classical.byContradiction fun hgt => by
                  have hEq : idx + 1 = sn := by omega
                  have h0 : ch1.toNat = 0 := hch1_0.mpr hEq
                  have h0i : ch1.toInt = 0 := (toInt_eq_zero_iff8 ch1).mpr h0
                  rw [h0i] at hch1Eq; exact absurd hch1Eq (by decide)
                c_fn_name []
                c_steps
                refine SafeN.arr_ptr_add_i8 (k := 2) hS (by c_nth) rfl (by decide) (by omega) ?_
                c_exec_step
                refine SafeN.str_lit_cstr (str := "===BEGIN ICANN DOMAINS===") (by decide) hS ?_
                intro bLit1 mL1 hS
                c_steps
                c_call_lend [] (⟨bBuf, ((idx + 2 : Nat) : Int), sn - (idx + 2), bLit1, 0,
                    "===BEGIN ICANN DOMAINS===".utf8ByteSize⟩ : StrCmpG)
                  (fun _ hl => ⟨rfl, hl⟩)
                  (fun _ hl2 _ =>
                    ⟨by simpa only [Int.zero_add] using fstr_shift (arr_cstr hl2 (i := 1) rfl ⟨rfl, rfl⟩ hsn hstr.1 hstr.2
                       (fun x bx hx => PMem.union_some.mpr (.inl hx))).fstr hidx2Le,
                     roStrLit_toFStr hl2 (i := 0) rfl
                       (fun x bx hx => PMem.union_some.mpr (.inl hx))
                       (noNul_strLit (by decide))⟩)
                c_open ⟨hSt1, hl⟩
                replace hS := hS.drop_head
                rcases hSt1 with rfl | ⟨_, _, rfl⟩
                · c_steps
                  · c_fn_name []
                    c_steps
                    refine SafeN.arr_ptr_add_i8 (k := 2) hS (by c_nth) rfl (by decide) (by omega) ?_
                    c_exec_step
                    refine SafeN.str_lit_cstr (str := "===BEGIN PRIVATE DOMAINS===") (by decide) hS ?_
                    intro bLit2 mL2 hS
                    c_steps
                    c_call_lend [] (⟨bBuf, ((idx + 2 : Nat) : Int), sn - (idx + 2), bLit2, 0,
                        "===BEGIN PRIVATE DOMAINS===".utf8ByteSize⟩ : StrCmpG)
                      (fun _ hl => ⟨rfl, hl⟩)
                      (fun _ hl2 _ =>
                        ⟨by simpa only [Int.zero_add] using fstr_shift (arr_cstr hl2 (i := 1) rfl ⟨rfl, rfl⟩ hsn hstr.1 hstr.2
                           (fun x bx hx => PMem.union_some.mpr (.inl hx))).fstr hidx2Le,
                         roStrLit_toFStr hl2 (i := 0) rfl
                           (fun x bx hx => PMem.union_some.mpr (.inl hx))
                           (noNul_strLit (by decide))⟩)
                    c_open ⟨hSt2, hl⟩
                    replace hS := hS.drop_head
                    rcases hSt2 with rfl | ⟨_, _, rfl⟩
                    · c_steps; exact hLoopCond hle1 hns hne hnw hS
                    · c_steps; exact hLoopCond hle1 hns hne hnw hS
                  · exact absurd htype0 hc
                · c_steps; exact hLoopCond hle1 hns hne hnw hS
              · -- `linep[1] == '/'` and `type != 0`
                have hch1Eq : ch1.toInt.bmod 4294967296 = 47 := by assumption
                have hidx2Le : idx + 2 ≤ sn := Classical.byContradiction fun hgt => by
                  have hEq : idx + 1 = sn := by omega
                  have h0 : ch1.toNat = 0 := hch1_0.mpr hEq
                  have h0i : ch1.toInt = 0 := (toInt_eq_zero_iff8 ch1).mpr h0
                  rw [h0i] at hch1Eq; exact absurd hch1Eq (by decide)
                c_steps
                · have htype4 := hc
                  c_fn_name []
                  c_steps
                  refine SafeN.arr_ptr_add_i8 (k := 2) hS (by c_nth) rfl (by decide) (by omega) ?_
                  c_exec_step
                  refine SafeN.str_lit_cstr (str := "===END ICANN DOMAINS===") (by decide) hS ?_
                  intro bLit3 mL3 hS
                  c_steps
                  c_call_lend [] (⟨bBuf, ((idx + 2 : Nat) : Int), sn - (idx + 2), bLit3, 0,
                      "===END ICANN DOMAINS===".utf8ByteSize⟩ : StrCmpG)
                    (fun _ hl => ⟨rfl, hl⟩)
                    (fun _ hl2 _ =>
                      ⟨by simpa only [Int.zero_add] using fstr_shift (arr_cstr hl2 (i := 1) rfl ⟨rfl, rfl⟩ hsn hstr.1 hstr.2
                         (fun x bx hx => PMem.union_some.mpr (.inl hx))).fstr hidx2Le,
                       roStrLit_toFStr hl2 (i := 0) rfl
                         (fun x bx hx => PMem.union_some.mpr (.inl hx))
                         (noNul_strLit (by decide))⟩)
                  c_open ⟨hSt3, hl⟩
                  replace hS := hS.drop_head
                  rcases hSt3 with rfl | ⟨_, _, rfl⟩
                  · c_steps
                    · exfalso; rw [htype4] at hc; exact absurd hc (by decide)
                    · c_exec_step; c_steps; exact hLoopCond hle1 hns hne hnw hS
                  · c_steps; exact hLoopCond hle1 hns hne hnw hS
                · c_exec_step; c_steps
                  · c_fn_name []
                    c_steps
                    refine SafeN.arr_ptr_add_i8 (k := 2) hS (by c_nth) rfl (by decide) (by omega) ?_
                    c_exec_step
                    refine SafeN.str_lit_cstr (str := "===END PRIVATE DOMAINS===") (by decide) hS ?_
                    intro bLit4 mL4 hS
                    c_steps
                    c_call_lend [] (⟨bBuf, ((idx + 2 : Nat) : Int), sn - (idx + 2), bLit4, 0,
                        "===END PRIVATE DOMAINS===".utf8ByteSize⟩ : StrCmpG)
                      (fun _ hl => ⟨rfl, hl⟩)
                      (fun _ hl2 _ =>
                        ⟨by simpa only [Int.zero_add] using fstr_shift (arr_cstr hl2 (i := 1) rfl ⟨rfl, rfl⟩ hsn hstr.1 hstr.2
                           (fun x bx hx => PMem.union_some.mpr (.inl hx))).fstr hidx2Le,
                         roStrLit_toFStr hl2 (i := 0) rfl
                           (fun x bx hx => PMem.union_some.mpr (.inl hx))
                           (noNul_strLit (by decide))⟩)
                    c_open ⟨hSt4, hl⟩
                    replace hS := hS.drop_head
                    rcases hSt4 with rfl | ⟨_, _, rfl⟩
                    · c_steps; exact hLoopCond hle1 hns hne hnw hS
                    · c_steps; exact hLoopCond hle1 hns hne hnw hS
                  · c_exec_step; c_steps; exact hLoopCond hle1 hns hne hnw hS
              · c_to_loop; exact hParseRule hS
            · c_exec_step; c_to_loop; exact hParseRule hS
      -- Compute `truncated = !strchr(linep, '\x0a') && !feof(fp);`
      dsimp only [Option.getD]; simp only [List.isEmpty, Bool.false_eq_true, ↓reduceIte]; c_steps
      c_fn_name []
      c_steps
      c_call_lend [] (⟨bBuf, 0, sn, BitVec.ofInt 32 10⟩ : StrChrG)
        (fun _ hl => ⟨rfl, hl⟩)
        (fun _ hl2 _ => (arr_cstr hl2 (i := 0) rfl ⟨rfl, rfl⟩ hsn hstr.1 hstr.2
          (fun x bx hx => PMem.union_some.mpr (.inl hx))).fstr)
      c_open ⟨hchr, hl⟩
      rcases hchr with rfl | ⟨j, rfl, _, _⟩
      · c_steps
        c_fn_name []
        c_steps
        c_call_lend [] bFp (fun _ hl => ⟨rfl, hl⟩) (fun _ _ hsub => hFStrm.mono hsub)
        c_open ⟨⟨rFeof, rfl⟩, hl⟩
        c_to_loop
        exact hAfterTrunc hS
      · c_to_loop
        exact hAfterTrunc hS
  )

set_option maxHeartbeats 1500000 in
theorem psl_load_fp_body {prog : Prog} {ext : ExtHandler} {G : PMem}
    {isOpen : Stdio.OpenStream} {eBlk? : Option BlockId} {bBuiltin : BlockId}
    (hL : LoadFpLinked prog bBuiltin) (hBuilt : ∃ blk, G bBuiltin = some blk) (n : Nat)
    (hΓ : TableValid prog strictC17 ext G (loadFpΓ isOpen eBlk? bBuiltin prog.tags) n) :
    BodyValid prog strictC17 ext G n "psl_load_fp" pslTU_fn_psl_load_fp
      (pslLoadFpSpec isOpen eBlk? prog.tags) := by
  c_quiet (
  have hfl := hL.ctx_layout
  have hszCtx := hL.ctx_size
  have hsz256 : sizeofTy prog.tags ((CTy.int .i8).array (some 256)) = 256 := by
    rw [sizeofTy_array, sizeofTy_scalar prog.tags (sk := .int .i8) rfl]; decide
  have hp_calloc := hL.proto_calloc
  have hp_fgets := hL.proto_fgets
  have hp_strlen := hL.proto_strlen
  have hp_strncmp := hL.proto_strncmp
  have he_calloc := hL.no_enum "calloc" (by simp [loadFpCallees])
  have he_fgets := hL.no_enum "fgets" (by simp [loadFpCallees])
  have he_strlen := hL.no_enum "strlen" (by simp [loadFpCallees])
  have he_strncmp := hL.no_enum "strncmp" (by simp [loadFpCallees])
  have hu_calloc := hL.unbound "calloc" (by simp [loadFpCallees])
  have hu_fgets := hL.unbound "fgets" (by simp [loadFpCallees])
  have hu_strlen := hL.unbound "strlen" (by simp [loadFpCallees])
  have hu_strncmp := hL.unbound "strncmp" (by simp [loadFpCallees])
  c_intro
  cases g with
  | none =>
    obtain ⟨rfl, hl⟩ := hpre
    refine body_enter (atoms0 := []) rfl rfl ⟨⟨_, rfl⟩, trivial⟩ hco hH hl ?_
    intro m1 hS
    c_steps
    refine SafeN.decl_storage rfl hS (by rw [entryT_sizeof]; decide) ?_
    intro mSuf hS
    c_steps
    c_exit (fun _ hl => .inl ⟨rfl, hl⟩)
  | some bFp =>
    obtain ⟨rfl, hl⟩ := hpre
    obtain ⟨hFStrm, hNoGlob⟩ := hro
    refine body_enter (atoms0 := []) rfl rfl ⟨⟨_, rfl⟩, trivial⟩ hco hH hl ?_
    intro m1 hS
    c_steps
    refine SafeN.decl_storage rfl hS (by rw [entryT_sizeof]; decide) ?_
    intro mSuf hS
    c_steps
    c_fn_name []
    c_steps
    have hcalArgs : [ofIntCast .u64 (if IntKind.u64.signed = true then (40#64).toInt else ↑(40#64).toNat),
      ofIntCast .u64 (if IntKind.i32.signed = true then (BitVec.ofInt 32 1).toInt else
        ↑(BitVec.ofInt 32 1).toNat)].reverse =
        [.int .u64 (BitVec.ofInt 64 1), .int .u64 (BitVec.ofInt 64 40)] := by decide
    c_call_lend [] () (fun _ hl => ⟨⟨BitVec.ofInt 64 1, BitVec.ofInt 64 40, hcalArgs, by decide, by decide⟩, hl⟩)
      (fun _ hl2 _ => noGlobalAt_of_sepList hl2
        (show AllNonGlobal _ from ⟨slot_nonGlobal (by decide), slot_nonGlobal (by decide),
          slot_nonGlobal (by decide), slot_nonGlobal (by decide), slot_nonGlobal (by decide),
          slot_nonGlobal (by decide), slot_nonGlobal (by decide), arr_nonGlobal (by decide),
          slot_nonGlobal (by decide), slot_nonGlobal (by decide), slot_nonGlobal (by decide),
          slot_nonGlobal (by decide), trivial⟩) hNoGlob)
    obtain ⟨wCal, hCalPost, hre⟩ := hS.head_elim
    rcases hCalPost with ⟨rfl, hlEmp⟩ | ⟨cb, aCal, bCal, hCalEq, rfl, hmbz⟩
    · replace hS := (hre emp hlEmp).drop_emp (fun _ hh => hh)
      clear hre hlEmp
      c_steps
      c_exit (fun _ hl => .inl ⟨rfl, hl⟩)
    · have hargs' : [Val.int .u64 (BitVec.ofInt 64 1), Val.int .u64 (BitVec.ofInt 64 40)] =
          [Val.int .u64 aCal, Val.int .u64 bCal] := hcalArgs.symm.trans hCalEq
      injection hargs' with haCal hbCal
      injection haCal with _ haEq
      injection hbCal with hbCal' _
      injection hbCal' with _ hbEq
      subst haEq hbEq
      have hsz40 : (BitVec.ofInt 64 1).toNat * (BitVec.ofInt 64 40).toNat = 40 := by decide
      change mblockZero cb ((BitVec.ofInt 64 1).toNat * (BitVec.ofInt 64 40).toNat) wCal at hmbz
      rw [hsz40] at hmbz
      replace hS := hre (sobj prog.tags .heap cb ctxFullL (ctxRec .null .null 0 0 0 0 0))
        (mblockZero_to_ctxFull hmbz)
      clear hre hmbz hCalEq
      have hcbNe : cb ≠ bBuiltin := by
        obtain ⟨blkB, hGB⟩ := hBuilt
        exact st_block_ne_frame hS (i := 0) rfl isBlock_sobj (hG bBuiltin blkB hGB)
      c_steps
      c_fn_name []
      c_steps
      c_call_lend [8] (⟨_, .stack, 256, fun _ => none, BitVec.ofInt 32 255, bFp⟩ : FgetsG)
        (fun _ hl => ⟨by
          simp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append]
          congr 1; congr 1
          simp only [bindingFn?, Option.map_none, Option.getD_none, hsz256]; decide,
          by dsimp only; decide, by dsimp only; decide, by dsimp only; decide, hl⟩)
        (fun _ hl2 hsub =>
          ⟨hFStrm.mono hsub,
           noGlobalAt_of_sepList hl2
             (show AllNonGlobal _ from ⟨sobj_nonGlobal (by decide),
               slot_nonGlobal (by decide), slot_nonGlobal (by decide), slot_nonGlobal (by decide),
               slot_nonGlobal (by decide), slot_nonGlobal (by decide), slot_nonGlobal (by decide),
               slot_nonGlobal (by decide), slot_nonGlobal (by decide), slot_nonGlobal (by decide),
               slot_nonGlobal (by decide), slot_nonGlobal (by decide), trivial⟩) hNoGlob⟩)
      obtain ⟨wFg, hFgPost, hre⟩ := hS.head_elim
      rcases hFgPost with ⟨rfl, valsBuf0, hlBuf0⟩ | ⟨rfl, valsBuf1, sn1, hsn1, hstr1, hlBuf1⟩
      · replace hS := St.flat_head (hre _ hlBuf0)
        clear hre hlBuf0; simp only [List.cons_append, List.nil_append] at hS
        c_steps
        replace hS := hS.swap01
        obtain ⟨hC, hR, hCs, hRest, hdC, hHC⟩ := hS.focus (i := 0) rfl
        replace hS := St.of_replace (i := 0) rfl (ctxFull_to_partial_empty hcbNe hCs) hRest hdC hHC
        dsimp only [replaceAt] at hS
        exact psl_load_fp_fail hL hΓ hG hk hS
      · replace hS := St.flat_head (hre _ hlBuf1)
        clear hre hlBuf1; simp only [List.cons_append, List.nil_append] at hS
        have hsn1Lt : sn1 < 256 := by
          dsimp only at hsn1
          have : (BitVec.ofInt 32 255).toInt.toNat = 255 := by decide
          omega
        c_steps
        c_fn_name []
        c_steps
        c_call_lend [] (⟨_, 0, sn1⟩ : StrG) (fun _ hl => ⟨rfl, hl⟩)
          (fun _ hl2 _ => (arr_cstr hl2 (i := 0) rfl ⟨rfl, rfl⟩ hsn1Lt hstr1.1 hstr1.2
            (fun x bx hx => PMem.union_some.mpr (.inl hx))).fstr)
        c_open ⟨⟨rLen, rfl, hrLen⟩, hl⟩
        c_steps
        · have hsn16 : sn1 = 16 := by omega
          c_fn_name []
          iterate 3 c_step_core
          refine SafeN.str_lit_cstr (str := ".DAFSA@PSL_") (by decide) hS ?_
          intro bDafLit mDL hS
          c_steps
          c_call_lend [] (⟨_, 0, bDafLit, 0, BitVec.ofInt 64 11⟩ : StrncmpG)
            (fun _ hl => ⟨by simp only [List.reverse_cons, List.reverse_nil, List.nil_append]; rfl, hl⟩)
            (fun _ hl2 _ =>
              ⟨arr_fbytes_isStr hl2 (i := 1) rfl hsn1Lt hstr1
                 (fun x bx hx => PMem.union_some.mpr (.inl hx))
                 (by dsimp only; have : (BitVec.ofInt 64 11).toNat = 11 := (by decide); omega),
               roStrLit_toFBytes hl2 (i := 0) rfl
                 (fun x bx hx => PMem.union_some.mpr (.inl hx)) (by dsimp only; decide)⟩)
          c_open ⟨⟨rCmp, rfl⟩, hl⟩
          replace hS := hS.drop_head
          c_to_if
          by_cases hrc : rCmp.toNat = 0
          · -- `rCmp == 0`: `is_dafsa = 1`, step to `if (is_dafsa)` -> `psl_load_fp_dafsa_branch`
            subst hsn16
            have h0 : (rCmp.toNat != 0) = false := by simp [hrc]
            have hv1 : (if ((if false = true then (0 : BitVec IntKind.i32.bits) else 1).toNat != 0) = true then (1 : BitVec IntKind.i32.bits) else 0) =
                BitVec.ofInt 32 1 := by
              change (if ((if false = true then (0 : BitVec 32) else 1).toNat != 0) = true then (1 : BitVec 32) else 0) = BitVec.ofInt 32 1
              decide
            simp only [BitVec.ofInt_toInt, h0, hv1] at hS
            exact psl_load_fp_dafsa_branch hL hcbNe hΓ hG hFStrm hNoGlob hk hstr1 hS
          · -- `rCmp != 0`: `is_dafsa = 0`, step to `if (is_dafsa)` -> `psl_load_fp_text_branch`
            have h1 : (rCmp.toNat != 0) = true := bne_iff_ne.mpr hrc
            have hv0 : (if ((if true = true then (0 : BitVec IntKind.i32.bits) else 1).toNat != 0) = true then (1 : BitVec IntKind.i32.bits) else 0) =
                BitVec.ofInt 32 0 := by
              change (if ((if true = true then (0 : BitVec 32) else 1).toNat != 0) = true then (1 : BitVec 32) else 0) = BitVec.ofInt 32 0
              decide
            simp only [BitVec.ofInt_toInt, h1, hv0] at hS
            exact psl_load_fp_text_branch hL hcbNe hΓ hG hFStrm hNoGlob hk hsn1Lt hstr1 hS
        · -- `strlen(buf) != 16`: short-circuit `is_dafsa = 0` -> `psl_load_fp_text_branch`
          c_exec_step
          c_to_if
          exact psl_load_fp_text_branch hL hcbNe hΓ hG hFStrm hNoGlob hk hsn1Lt hstr1 hS
  )

end Libpsl.PslSafety
