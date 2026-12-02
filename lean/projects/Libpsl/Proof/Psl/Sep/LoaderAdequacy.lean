import Libpsl.Proof.Psl.Sep.LatestApi
import Libpsl.Proof.Psl.Sep.QueryApi

/-!
# Whole-Loader Subsystem `TableValid` & Operational Adequacy (`Libpsl.Proof.Psl.Sep.LoaderAdequacy`)

Composes the complete separation-logic proofs of the entire `libpsl` loader & `psl_latest`
subsystem (`GetUtfMode`, `suffix_init`, `vector_alloc`, `vector_free`, `vector_get`, `vector_add`,
`suffix_merge_duplicates`, `vector_sort`, `add_punycode_if_needed`, `psl_free`, `psl_load_fp`,
`psl_load_file`, `insert_file`, `psl_latest`, plus all 47 functions from `QueryApi`) against
`initProg Libpsl.allFiles` and `Libpsl.External.RuntimeContracts`.

Exports:
1. `psl_load_fp_runtime_safe`: full operational adequacy of `psl_load_fp` (true post-state
   `Contract.loadedContextValid prog.tags m' ret`, `FramePreserved`, `VectorCountBounded`,
   `EntryLabelsDisjoint`).
2. `psl_load_file_runtime_safe`: full operational adequacy of `psl_load_file`.
3. `psl_latest_runtime_safe`: full operational adequacy of `psl_latest` (true post-state
   `Contract.contextValid prog.tags view m' ret`).
-/

namespace Libpsl.Proof.Psl

open Machine C99 C99.Sem C99.Spec C99.Proof C99.Logic Libpsl.Spec Libpsl.Psl Libpsl.External

set_option maxHeartbeats 2500000

/-! ## 1. External Symbols & `GlobalAt` / `errnoBlk` Preservation -/

/-- All 20 external libc / POSIX functions invoked across the loader, IDNA, sort, and `psl_latest`
subsystems. -/
def loaderExtSyms : List String :=
  ["strlen", "strchr", "memcpy", "memchr", "free", "malloc", "strcpy", "strcmp", "strncmp",
   "calloc", "realloc", "strstr", "atoi", "qsort", "fopen", "fclose", "feof", "fgets", "fread",
   "stat"]

theorem loaderExt_fn_none {gb sb lb : Nat → UInt64} {eb : UInt64}
    {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (init : initProg Libpsl.allFiles gb sb lb eb = some (prog, gEnv, m0, os0))
    {f : String} (hf : f ∈ loaderExtSyms) : prog.fns f = none := by
  have hpt := VCGen.Call.initProg_progOfTUs init
  rw [hpt.2.1]
  simp only [loaderExtSyms, List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

private theorem writeBytes_preserves_globalAt' {eBlk : BlockId} {m m' : Mem}
    {dst : BlockId} {off : Int64} {bs : List MemByte}
    (hg : GlobalAt eBlk m) (hw : m.writeBytes dst off bs = some m') :
    GlobalAt eBlk m' := by
  obtain ⟨blk, hb, hk⟩ := hg
  by_cases hEq : eBlk = dst
  · subst hEq; exact ⟨_, writeBytes_blocks_eq hb hw, hk⟩
  · exact ⟨blk, (writeBytes_blocks_ne hw hEq).trans hb, hk⟩

private theorem writeErrno_preserves_globalAt' {eBlk : BlockId} {m m' : Mem}
    {os : OSState} {e : Int32}
    (hg : GlobalAt eBlk m) (hw : Libc.writeErrno m os e = some m') :
    GlobalAt eBlk m' :=
  writeBytes_preserves_globalAt' hg hw

private theorem free_preserves_globalAt' {eBlk : BlockId} {m m' : Mem} {b : BlockId}
    (hg : GlobalAt eBlk m) (hf : m.free b = some m') :
    GlobalAt eBlk m' := by
  obtain ⟨blk, hb, hk⟩ := hg
  exact ⟨blk, free_preserves_global hb hk hf, hk⟩

private theorem alloc_preserves_globalAt' {eBlk : BlockId} {m : Mem} {sz al : Nat}
    {perm : Perm} {kind : AllocKind} {base : UInt64} {init : Nat → MemByte}
    {hsz : sz < ptrDiffLimit} {hal : 0 < al} {hba : base.toNat % al = 0}
    (hg : GlobalAt eBlk m) :
    GlobalAt eBlk (m.alloc sz al perm kind base init hsz hal hba).2 := by
  obtain ⟨blk, hb, hk⟩ := hg
  have hne : eBlk ≠ m.nextBlock := Nat.ne_of_lt (lt_nextBlock_of_some hb)
  exact ⟨blk, (alloc_blocks_ne _ _ _ _ _ _ _ _ _ _ hne).trans hb, hk⟩

private theorem extOk_os_globalAt' {eBlk : BlockId} {sym : String} {args : List Val}
    {m1 m2 : Mem} {o1 o2 : OSState} {rv : Val}
    (hok : Libc.ExtOk sym args m1 o1 rv m2 o2)
    (hnostr : sym ≠ "strerror") :
    o2.errnoBlk = o1.errnoBlk ∧ (GlobalAt eBlk m1 → GlobalAt eBlk m2) := by
  cases hok with
  | malloc_null | calloc_null | free_null | memcmp_ok | strlen_ok | memchr_ok =>
    exact ⟨rfl, id⟩
  | malloc_ok _ _ _ _ _ _ _ _ halloc =>
    have hm2 := (congrArg Prod.snd halloc).symm
    subst hm2; exact ⟨rfl, alloc_preserves_globalAt'⟩
  | calloc_ok _ _ _ _ _ _ _ _ _ halloc =>
    have hm2 := (congrArg Prod.snd halloc).symm
    subst hm2; exact ⟨rfl, alloc_preserves_globalAt'⟩
  | free_ok _ _ _ _ hfr =>
    exact ⟨rfl, fun hg => free_preserves_globalAt' hg hfr⟩
  | memcpy_ok _ _ _ _ _ _ _ _ _ _ _ hwr =>
    exact ⟨rfl, fun hg => writeBytes_preserves_globalAt' hg hwr⟩
  | memmove_ok _ _ _ _ _ _ _ _ _ _ hwr =>
    exact ⟨rfl, fun hg => writeBytes_preserves_globalAt' hg hwr⟩
  | memset_ok _ _ _ _ _ _ _ hwr =>
    exact ⟨rfl, fun hg => writeBytes_preserves_globalAt' hg hwr⟩
  | open_ok _ _ _ _ _ _ _ _ _ _ _ _ herr =>
    exact ⟨rfl, fun hg => writeErrno_preserves_globalAt' hg herr⟩
  | close_ok _ _ _ _ _ _ _ herr =>
    exact ⟨rfl, fun hg => writeErrno_preserves_globalAt' hg herr⟩
  | fcntl_ok _ _ _ _ _ _ _ _ herr =>
    exact ⟨rfl, fun hg => writeErrno_preserves_globalAt' hg herr⟩
  | lseek_ok _ _ _ _ _ _ _ _ _ _ _ herr =>
    exact ⟨rfl, fun hg => writeErrno_preserves_globalAt' hg herr⟩
  | read_fail _ _ _ _ _ _ _ _ _ herr =>
    exact ⟨rfl, fun hg => writeErrno_preserves_globalAt' hg herr⟩
  | read_ok _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hwr herr =>
    exact ⟨rfl, fun hg => writeErrno_preserves_globalAt' (writeBytes_preserves_globalAt' hg hwr) herr⟩
  | write_fail _ _ _ _ _ _ _ _ _ herr =>
    exact ⟨rfl, fun hg => writeErrno_preserves_globalAt' hg herr⟩
  | write_ok _ _ _ _ _ _ _ _ _ _ _ herr =>
    exact ⟨rfl, fun hg => writeErrno_preserves_globalAt' hg herr⟩
  | strerror_ok => exact absurd rfl hnostr
  | printf_zero _ _ _ _ _ _ _ _ _ _ _ _ _ herr =>
    exact ⟨rfl, fun hg => writeErrno_preserves_globalAt' hg herr⟩
  | printf_ok _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hwr herr =>
    exact ⟨rfl, fun hg => writeErrno_preserves_globalAt' (writeBytes_preserves_globalAt' hg hwr) herr⟩

private theorem stringStep_os_globalAt' {eBlk : BlockId} {fn : String} {args : List Val}
    {m1 m2 : Mem} {o1 o2 : OSState} {rv : Val}
    (hs : Strings.StringStep fn args m1 o1 rv m2 o2) :
    o2.errnoBlk = o1.errnoBlk ∧ (GlobalAt eBlk m1 → GlobalAt eBlk m2) := by
  cases hs with
  | strchr | strcmp | strncmp | strstr | atoi => exact ⟨rfl, id⟩
  | atoi_range _ _ _ _ _ _ _ _ herr _ => exact ⟨rfl, fun hg => writeErrno_preserves_globalAt' hg herr⟩

private theorem stdioStep_os_globalAt' {eBlk : BlockId} {isOpen : Stdio.OpenStream}
    {fn : String} {args : List Val} {m1 m2 : Mem} {o1 o2 : OSState} {rv : Val}
    (hs : Stdio.Step isOpen fn args m1 o1 rv m2 o2) :
    o2.errnoBlk = o1.errnoBlk ∧ (GlobalAt eBlk m1 → GlobalAt eBlk m2) := by
  cases hs with
  | fopen_fail _ _ _ _ _ _ _ herr =>
    rcases herr with rfl | ⟨_, _, _, hwr⟩
    · exact ⟨rfl, id⟩
    · exact ⟨rfl, fun hg => writeErrno_preserves_globalAt' hg hwr⟩
  | fopen_ok _ _ _ _ _ _ _ _ halloc _ =>
    have hm := (congrArg Prod.snd halloc).symm; subst hm; exact ⟨rfl, alloc_preserves_globalAt'⟩
  | fclose_ok _ _ _ _ _ hfr _ => exact ⟨rfl, fun hg => free_preserves_globalAt' hg hfr⟩
  | fclose_error _ _ _ _ _ _ _ _ hfr _ hwr =>
    exact ⟨rfl, fun hg => writeErrno_preserves_globalAt' (free_preserves_globalAt' hg hfr) hwr⟩
  | feof_ok => exact ⟨rfl, id⟩
  | fgets_error _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hwr herr _ hbud =>
    exact ⟨hbud.1, fun hg => writeErrno_preserves_globalAt' (writeBytes_preserves_globalAt' hg hwr) herr⟩
  | fgets_eof => exact ⟨rfl, id⟩
  | fgets_ok _ _ _ _ _ _ _ _ _ _ _ _ _ hwr _ hbud =>
    exact ⟨hbud.1, fun hg => writeBytes_preserves_globalAt' hg hwr⟩
  | fread _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hwr _ hbud =>
    refine ⟨hbud.1, fun hg => ?_⟩
    rcases hwr with ⟨_, _, rfl⟩ | ⟨_, _, _, hwb⟩
    · exact hg
    · exact writeBytes_preserves_globalAt' hg hwb
  | fread_eof => exact ⟨rfl, id⟩
  | fread_error _ _ _ _ _ _ _ _ _ _ _ herr _ =>
    exact ⟨rfl, fun hg => writeErrno_preserves_globalAt' hg herr⟩
  | stat_error _ _ _ _ _ _ _ _ _ _ _ _ _ hwr herr =>
    exact ⟨rfl, fun hg => writeErrno_preserves_globalAt' (writeBytes_preserves_globalAt' hg hwr) herr⟩
  | stat_error_unchanged _ _ _ _ _ _ _ _ herr =>
    rcases herr with rfl | ⟨_, _, _, hwr⟩
    · exact ⟨rfl, id⟩
    · exact ⟨rfl, fun hg => writeErrno_preserves_globalAt' hg hwr⟩
  | stat_ok _ _ _ _ _ _ _ _ _ _ _ hwr =>
    exact ⟨rfl, fun hg => writeBytes_preserves_globalAt' hg hwr⟩

theorem runtime_loaderExt_inv {prog : Prog} {ext : ExtHandler}
    {isOpen : Stdio.OpenStream} {eBlk : BlockId}
    (hRT : RuntimeContracts prog strictPointerConfig ext isOpen) :
    ∀ sym ∈ loaderExtSyms, ∀ args m1 o1 rv m2 o2,
      ext sym args m1 o1 (.ok rv m2 o2) →
      o2.errnoBlk = o1.errnoBlk ∧ (GlobalAt eBlk m1 → GlobalAt eBlk m2) := by
  intro sym hmem args m1 o1 rv m2 o2 hok
  simp only [loaderExtSyms, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact extOk_os_globalAt' ((hRT.coreLibc.strlen args m1 o1 (.ok rv m2 o2)).mp hok) (by decide)
  · exact stringStep_os_globalAt' (by simpa [Strings.StringOutcome] using (hRT.strings.strchr args m1 o1 (.ok rv m2 o2)).mp hok)
  · exact extOk_os_globalAt' ((hRT.coreLibc.memcpy args m1 o1 (.ok rv m2 o2)).mp hok) (by decide)
  · exact extOk_os_globalAt' ((hRT.coreLibc.memchr args m1 o1 (.ok rv m2 o2)).mp hok) (by decide)
  · exact extOk_os_globalAt' ((hRT.coreLibc.free args m1 o1 (.ok rv m2 o2)).mp hok) (by decide)
  · obtain ⟨rfl, hc⟩ := (hRT.coreLibc.malloc args m1 o1 (.ok rv m2 o2)).mp hok
    rcases hc with ⟨rfl, rfl | ⟨hwr, _⟩⟩ | ⟨_, _, rfl, hlib⟩
    · exact ⟨rfl, id⟩
    · exact ⟨rfl, fun hg => writeErrno_preserves_globalAt' hg hwr⟩
    · exact extOk_os_globalAt' hlib (by decide)
  · have hs : Strings.StrcpyStep args m1 o1 rv m2 o2 := by
      simpa [Strings.StringOutcome] using (hRT.strings.strcpy args m1 o1 (.ok rv m2 o2)).mp hok
    cases hs with
    | copy _ _ _ _ _ _ _ _ _ _ _ hwr _ => exact ⟨rfl, fun hg => writeBytes_preserves_globalAt' hg hwr⟩
  · exact stringStep_os_globalAt' (by simpa [Strings.StringOutcome] using (hRT.strings.strcmp args m1 o1 (.ok rv m2 o2)).mp hok)
  · exact stringStep_os_globalAt' (by simpa [Strings.StringOutcome] using (hRT.strings.strncmp args m1 o1 (.ok rv m2 o2)).mp hok)
  · obtain ⟨rfl, hc⟩ := (hRT.coreLibc.calloc args m1 o1 (.ok rv m2 o2)).mp hok
    rcases hc with ⟨rfl, rfl | ⟨hwr, _⟩⟩ | ⟨_, _, rfl, hlib⟩
    · exact ⟨rfl, id⟩
    · exact ⟨rfl, fun hg => writeErrno_preserves_globalAt' hg hwr⟩
    · exact extOk_os_globalAt' hlib (by decide)
  · obtain ⟨rfl, hc⟩ := (hRT.realloc.realloc args m1 o1 (.ok rv m2 o2)).mp hok
    have hROk : ∀ {rv0 mA mB}, ReallocOk args mA rv0 mB → GlobalAt eBlk mA → GlobalAt eBlk mB := by
      intro rv0 mA mB hr hg
      cases hr with
      | nullFailure | failure => exact hg
      | nullSuccess _ _ _ _ _ _ _ halloc =>
        have hm := (congrArg Prod.snd halloc).symm; subst hm; exact alloc_preserves_globalAt' hg
      | zeroSize _ _ _ _ _ _ hfr => exact free_preserves_globalAt' hg hfr
      | resize _ _ _ _ _ _ _ _ _ _ _ _ _ hfr halloc =>
        have hm1 := (congrArg Prod.snd halloc).symm; subst hm1
        exact alloc_preserves_globalAt' (free_preserves_globalAt' hg hfr)
    rcases hc with ⟨h1 | ⟨_, _, hr, hwr, _⟩, rfl⟩ | ⟨_, _, rfl, hr⟩
    · exact ⟨rfl, hROk h1⟩
    · exact ⟨rfl, fun hg => writeErrno_preserves_globalAt' (hROk hr hg) hwr⟩
    · exact ⟨rfl, hROk hr⟩
  · exact stringStep_os_globalAt' (by simpa [Strings.StringOutcome] using (hRT.strings.strstr args m1 o1 (.ok rv m2 o2)).mp hok)
  · exact stringStep_os_globalAt' (by simpa [Strings.StringOutcome] using (hRT.strings.atoi args m1 o1 (.ok rv m2 o2)).mp hok)
  · obtain ⟨_, ⟨a', _, _, _, _, rfl, rfl, _, _, _, _, _, hFrame⟩, _⟩ :=
      (hRT.sort.qsort args m1 o1 (.ok rv m2 o2)).mp hok
    obtain ⟨hOther, beforeB, afterB, hbBef, hbAft, _, _, _, hkindA, _, _⟩ := hFrame
    refine ⟨rfl, fun ⟨blk, hmb, hgk⟩ => ?_⟩
    by_cases hEq : eBlk = a'.block
    · subst hEq; rw [hmb] at hbBef; cases hbBef; exact ⟨afterB, hbAft, hkindA.trans hgk⟩
    · exact ⟨blk, (hOther _ hEq).trans hmb, hgk⟩
  · exact stdioStep_os_globalAt' ((hRT.stdio.fopen args m1 o1 (.ok rv m2 o2)).mp hok)
  · exact stdioStep_os_globalAt' ((hRT.stdio.fclose args m1 o1 (.ok rv m2 o2)).mp hok)
  · exact stdioStep_os_globalAt' ((hRT.stdio.feof args m1 o1 (.ok rv m2 o2)).mp hok)
  · exact stdioStep_os_globalAt' ((hRT.stdio.fgets args m1 o1 (.ok rv m2 o2)).mp hok)
  · exact stdioStep_os_globalAt' ((hRT.stdio.fread args m1 o1 (.ok rv m2 o2)).mp hok)
  · exact stdioStep_os_globalAt' ((hRT.stdio.stat args m1 o1 (.ok rv m2 o2)).mp hok)

/-! ## 2. Persistent Globals & All `Linked` Records for `Libpsl.allFiles` -/

private theorem initGlobs_lookup_none' {prog : Prog} {gb lb : Nat → UInt64}
    {name : String} {i n : Nat} {gs : List (Linkage × VarDecl)}
    {env env' : Env} {m m' : Mem} {n' : Nat}
    (hlookup : env.lookup name = none)
    (hnot : name ∉ gs.map (fun item => item.2.name))
    (hinit : initProg.initGlobs gb lb prog i n env m gs = some (env', m', n')) :
    env'.lookup name = none := by
  induction gs generalizing i n env m with
  | nil => cases hinit; exact hlookup
  | cons hd tl ih =>
    rcases hd with ⟨link, d⟩
    unfold initProg.initGlobs at hinit
    simp only [List.map_cons, List.mem_cons, not_or] at hnot
    split at hinit
    · exact ih hlookup hnot.2 hinit
    · cases h1 : allocVarInit prog env m gb lb i n d with
      | none => rw [h1] at hinit; cases hinit
      | some r =>
        rcases r with ⟨bid, ty, m1, n1⟩
        rw [h1] at hinit
        have hne : d.name ≠ name := fun heq => hnot.1 heq.symm
        exact ih (by simp [List.lookup, beq_false_of_ne hne.symm, hlookup]) hnot.2 hinit

private theorem allFiles_global_names' :
    (progOfTUs Libpsl.allFiles).globals.map (fun item => item.2.name) =
      ["multibyte_length_table", "kDafsa", "_psl_file_time", "_psl_nsuffixes",
       "_psl_nexceptions", "_psl_nwildcards", "_psl_sha1_checksum", "_psl_filename",
       "builtin_psl", "_psl_dist_filename", "maxint"] := by
  rw [Libpsl.Proof.linked_globalEntries, List.map_append, Libpsl.Proof.psl_globalNames]
  rfl

theorem gEnv_lookup_none' {gb sb lb : Nat → UInt64} {eb : UInt64}
    {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (init : initProg Libpsl.allFiles gb sb lb eb = some (prog, gEnv, m0, os0))
    {name : String} (hne : name ≠ "errno")
    (hnot : name ∉ ["multibyte_length_table", "kDafsa", "_psl_file_time", "_psl_nsuffixes",
       "_psl_nexceptions", "_psl_nwildcards", "_psl_sha1_checksum", "_psl_filename",
       "builtin_psl", "_psl_dist_filename", "maxint"]) :
    gEnv.lookup name = none := by
  obtain ⟨eBid, mE, env1, m1, ns1, _, _, _, hg, _, rfl, _, _, _, _⟩ :=
    Libpsl.Proof.initProg_stages init
  refine initGlobs_lookup_none' (by simp [List.lookup, beq_false_of_ne hne]) ?_ hg
  rwa [allFiles_global_names']

private def loaderGlobalsPMem (m0 : Mem) (blks : List BlockId) : PMem :=
  fun b => if b ∈ blks then m0.blocks b else none

private theorem arrBlk_of_tableReady' {tags : TypeEnv} {m : Mem} {bt : BlockId} {blk : Block}
    (hb : m.blocks bt = some blk) (ht : Libpsl.Proof.TableReady m bt) :
    ArrBlk tags (.const_ (.int .i8)) 16 blk := by
  obtain ⟨blk', hb', _, hhi, hby⟩ := ht
  rw [hb] at hb'; cases hb'
  rw [Int64.toInt_zero] at hhi
  have helSz : sizeofTy tags (.const_ (.int .i8)) = 1 :=
    sizeofTy_scalar tags (sk := .int .i8) rfl
  have hb1 : IntKind.i8.bytes = 1 := rfl
  refine ⟨by rw [helSz, Nat.mul_one]; omega, fun i hi m' b' hb' => ?_⟩
  rw [helSz, Int.ofNat_one, Int.mul_one]
  have hto : (Int64.ofInt (i : Int)).toInt = (i : Int) :=
    ofInt_off_toInt (n := blk.size) (by omega) (by omega) blk.sizeLt
  have hal : Mem.isAligned blk (Int64.ofInt (i : Int)) IntKind.i8.align = true := by
    rw [isAligned_iff]; refine ⟨by rw [hto]; omega, by decide, Nat.mod_one _⟩
  have hin : Mem.inBounds blk (Int64.ofInt (i : Int)) IntKind.i8.bytes = true := by
    rw [inBounds_iff, hb1]; refine ⟨by rw [hto]; omega, by rw [hto]; omega⟩
  obtain ⟨bv, hrd⟩ := readVal_int_of_bytes tags hb' hal hin (by
    intro j hj
    rw [hb1] at hj
    have hj0 : j = 0 := Nat.lt_one_iff.mp hj
    subst hj0
    simpa [hto, Int64.toInt_zero] using hby i hi)
  exact ⟨.int .i8 bv, by unfold Sem.readVal; exact hrd⟩

theorem init_all_loader_globals {gb sb lb : Nat → UInt64} {eb : UInt64}
    {prog : Prog} {gEnv : Env} {m0 m : Mem} {os0 : OSState}
    {isOpen : Stdio.OpenStream} {view : Libpsl.Contract.ApiView}
    (init : initProg Libpsl.allFiles gb sb lb eb = some (prog, gEnv, m0, os0))
    (hview : ApiViewBound prog m0 os0 isOpen view)
    (hkept : ApiGlobalsKept prog m0 m) :
    ∃ (bBuiltin : BlockId) (G : PMem),
      (∀ x, view.builtin x ↔ x = bBuiltin) ∧
      (∃ blkB, G bBuiltin = some blkB) ∧
      (∀ b blk, G b = some blk → m.blocks b = some blk ∧ b ≠ view.errnoBlock) ∧
      Libpsl.LookupSafety.Globals prog G ∧
      Libpsl.PslSafety.LSGlobals prog G bBuiltin ∧
      Libpsl.PslSafety.Globals prog G (Libpsl.PslSafety.queryCtxInv prog.tags bBuiltin) ∧
      (∃ bFt ftVal, (prog.fnStatics "insert_file" ++ prog.globalEnv).lookup "_psl_file_time" =
        some (bFt, Libpsl.PslSafety.timeT) ∧
        (prog.fnStatics "psl_latest" ++ prog.globalEnv).lookup "_psl_file_time" =
        some (bFt, Libpsl.PslSafety.timeT) ∧
        FVal prog.tags G bFt Libpsl.PslSafety.timeT (.int .i64 ftVal)) ∧
      (∃ bDf dfLen, (prog.fnStatics "psl_latest" ++ prog.globalEnv).lookup "_psl_dist_filename" =
        some (bDf, .array (.const_ (.int .i8)) (some 1)) ∧ FStr G bDf 0 dfLen) ∧
      (∃ bFn fnLen, (prog.fnStatics "psl_latest" ++ prog.globalEnv).lookup "_psl_filename" =
        some (bFn, .array (.const_ (.int .i8)) (some 23)) ∧ FStr G bFn 0 fnLen) := by
  obtain ⟨bBuilt, _, blkBuilt, hlkBuilt, hbBuilt0, hbBuiltK, hbBuiltP,
    ⟨eblk0, heblk0, _, heperm0⟩, hviewBuilt, _, herrnoEq⟩ := hview
  have hst : ∀ f, prog.fnStatics f = [] := fun f => Libpsl.Proof.initialized_static_env_empty init
  obtain ⟨bBuilt', hlkBuiltTy⟩ := init_psl_builtin_ty init
  have hbBuiltEq : bBuilt' = bBuilt := by
    rw [hst "psl_builtin", List.nil_append] at hlkBuilt
    rw [hlkBuiltTy] at hlkBuilt; cases hlkBuilt; rfl
  subst hbBuiltEq
  have hbuiltAll : ∀ f, (prog.fnStatics f ++ prog.globalEnv).lookup "builtin_psl" =
      some (bBuilt', Libpsl.PslSafety.builtinTy) := fun f => by
    rw [hst f, List.nil_append]; exact hlkBuiltTy
  obtain ⟨bt, _, tblk, hlkT, _, _, hbt0, htk, htp, htReady⟩ :=
    Libpsl.Proof.linked_init_table_env init
  obtain ⟨bk, kblk, hlkK, hbk0, hkk, hkp, hkArr⟩ := init_psl_kDafsa init
  obtain ⟨bm, mblk, hlkM, hbm0, hmk, hmp, hmRd⟩ := init_psl_maxint init
  obtain ⟨bNs, blkNs, hlkNs, hprivNs, hneNs, hbNs0, _, _, hrdNs⟩ := init_psl_nsuffixes init
  obtain ⟨bNe, blkNe, hlkNe, hprivNe, hneNe, hbNe0, _, _, hrdNe⟩ := init_psl_nexceptions init
  obtain ⟨bNw, blkNw, hlkNw, hprivNw, hneNw, hbNw0, _, _, hrdNw⟩ := init_psl_nwildcards init
  obtain ⟨bFt, blkFt, hlkFt, hprivFt, hneFt, hbFt0, _, _, hrdFt⟩ := init_psl_file_time init
  obtain ⟨bSha, tySha, hlkSha, htySha, _, _, _, _, _⟩ := Libpsl.Proof.init_sha1_cstring init
  obtain ⟨bFn, tyFn, hlkFn, htyFn, hcsFn, blkFn, hbFn0, hFnK, hFnP⟩ := Libpsl.Proof.init_filename_cstring init
  obtain ⟨bDf, tyDf, hlkDf, htyDf, hcsDf, blkDf, hbDf0, hDfK, hDfP⟩ := Libpsl.Proof.dist_init_cstring init
  have hpt := VCGen.Call.initProg_progOfTUs init
  have hroNe : ∀ {b blk}, m0.blocks b = some blk → blk.perm = .ro → b ≠ view.errnoBlock := by
    intro b blk hb hp heq
    subst heq; rw [heblk0] at hb; cases hb; rw [heperm0] at hp; cases hp
  let gBlks : List BlockId := [bBuilt', bFn, bDf, bt, bk, bm, bNs, bNe, bNw, bFt]
  let G : PMem := loaderGlobalsPMem m0 gBlks
  have hGin : ∀ b, b ∈ gBlks → G b = m0.blocks b := fun b hb => by simp [G, loaderGlobalsPMem, hb]
  obtain ⟨fnLen, hFStrFn, _⟩ := fstr_of_cString (F := G) hbFn0 (by rw [hGin bFn (by simp [gBlks])]; exact hbFn0) hcsFn
  obtain ⟨dfLen, hFStrDf, _⟩ := fstr_of_cString (F := G) hbDf0 (by rw [hGin bDf (by simp [gBlks])]; exact hbDf0) hcsDf
  rw [Int64.toInt_zero] at hFStrFn hFStrDf
  have hFnLen23 : Libpsl.Proof.builtinFilenameString.utf8ByteSize + 1 = 23 := by decide
  refine ⟨bBuilt', G, hviewBuilt, ⟨blkBuilt, by rw [hGin bBuilt' (by simp [gBlks])]; exact hbBuilt0⟩,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro b blk hGb
    simp only [G, loaderGlobalsPMem] at hGb
    split at hGb
    · rename_i hmem
      simp only [gBlks, List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · rw [hbBuilt0] at hGb; cases hGb; exact ⟨hkept.1 b blkBuilt hbBuilt0 hbBuiltK hbBuiltP, hroNe hbBuilt0 hbBuiltP⟩
      · rw [hbFn0] at hGb; cases hGb; exact ⟨hkept.1 b blkFn hbFn0 hFnK hFnP, hroNe hbFn0 hFnP⟩
      · rw [hbDf0] at hGb; cases hGb; exact ⟨hkept.1 b blkDf hbDf0 hDfK hDfP, hroNe hbDf0 hDfP⟩
      · rw [hbt0] at hGb; cases hGb; exact ⟨hkept.1 b tblk hbt0 htk htp, hroNe hbt0 htp⟩
      · rw [hbk0] at hGb; cases hGb; exact ⟨hkept.1 b kblk hbk0 hkk hkp, hroNe hbk0 hkp⟩
      · rw [hbm0] at hGb; cases hGb; exact ⟨hkept.1 b mblk hbm0 hmk hmp, hroNe hbm0 hmp⟩
      · rw [hbNs0] at hGb; cases hGb; exact ⟨hkept.2 b blkNs hprivNs hbNs0, herrnoEq ▸ hneNs⟩
      · rw [hbNe0] at hGb; cases hGb; exact ⟨hkept.2 b blkNe hprivNe hbNe0, herrnoEq ▸ hneNe⟩
      · rw [hbNw0] at hGb; cases hGb; exact ⟨hkept.2 b blkNw hprivNw hbNw0, herrnoEq ▸ hneNw⟩
      · rw [hbFt0] at hGb; cases hGb; exact ⟨hkept.2 b blkFt hprivFt hbFt0, herrnoEq ▸ hneFt⟩
    · cases hGb
  · refine ⟨bt, tblk, by rw [hst, List.nil_append]; exact hlkT,
      by rw [hGin bt (by simp [gBlks])]; exact hbt0, arrBlk_of_tableReady' hbt0 htReady⟩
  · refine ⟨hbuiltAll "lookup_suffix", bk, by rw [hst, List.nil_append]; exact hlkK,
      ⟨kblk, by rw [hGin bk (by simp [gBlks])]; exact hbk0, hkArr⟩⟩
  · refine {
      maxint := ⟨bm, by rw [hst, List.nil_append]; exact hlkM,
        fval_of_readVal (by rw [hGin bm (by simp [gBlks])]; exact hbm0) hbm0 hmRd⟩
      builtin := fun f _ => hbuiltAll f
      nsuffixes := ⟨bNs, BitVec.ofInt 32 10231, by rw [hst, List.nil_append]; exact hlkNs,
        fval_of_readVal (by rw [hGin bNs (by simp [gBlks])]; exact hbNs0) hbNs0 hrdNs⟩
      nexceptions := ⟨bNe, BitVec.ofInt 32 8, by rw [hst, List.nil_append]; exact hlkNe,
        fval_of_readVal (by rw [hGin bNe (by simp [gBlks])]; exact hbNe0) hbNe0 hrdNe⟩
      nwildcards := ⟨bNw, BitVec.ofInt 32 281, by rw [hst, List.nil_append]; exact hlkNw,
        fval_of_readVal (by rw [hGin bNw (by simp [gBlks])]; exact hbNw0) hbNw0 hrdNw⟩
      file_time := ⟨bFt, BitVec.ofInt 64 1784989194, by rw [hst, List.nil_append]; exact hlkFt,
        fval_of_readVal (by rw [hGin bFt (by simp [gBlks])]; exact hbFt0) hbFt0 hrdFt⟩
      sha1 := ⟨bSha, by
        rw [hst, List.nil_append, hpt.2.2.2]
        have hlen : Libpsl.Proof.builtinSha1String.utf8ByteSize + 1 = 41 := by decide
        simpa [htySha, hlen] using hlkSha⟩
      filename := ⟨bFn, by
        rw [hst, List.nil_append, hpt.2.2.2]
        simpa [htyFn, hFnLen23] using hlkFn⟩
      dist_filename := ⟨bDf, by
        rw [hst, List.nil_append, hpt.2.2.2]
        simpa [htyDf] using hlkDf⟩
    }
  · exact ⟨bFt, BitVec.ofInt 64 1784989194,
      by rw [hst, List.nil_append]; exact hlkFt,
      by rw [hst, List.nil_append]; exact hlkFt,
      fval_of_readVal (by rw [hGin bFt (by simp [gBlks])]; exact hbFt0) hbFt0 hrdFt⟩
  · exact ⟨bDf, dfLen, by rw [hst, List.nil_append, hpt.2.2.2]; simpa [htyDf] using hlkDf, hFStrDf⟩
  · exact ⟨bFn, fnLen, by rw [hst, List.nil_append, hpt.2.2.2]; simpa [htyFn, hFnLen23] using hlkFn, hFStrFn⟩

private theorem vecLinked_allFiles {gb sb lb : Nat → UInt64} {eb : UInt64}
    {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (init : initProg Libpsl.allFiles gb sb lb eb = some (prog, gEnv, m0, os0)) :
    Libpsl.PslSafety.VecLinked prog := by
  have hst : ∀ f, prog.fnStatics f = [] := fun f => Libpsl.Proof.initialized_static_env_empty init
  have hpt := VCGen.Call.initProg_progOfTUs init
  refine {
    proto_calloc := by rw [hpt.2.2.1]; rfl
    proto_malloc := by rw [hpt.2.2.1]; rfl
    proto_realloc := by rw [hpt.2.2.1]; rfl
    proto_free := by rw [hpt.2.2.1]; rfl
    proto_memcpy := by rw [hpt.2.2.1]; rfl
    proto_suffix_compare := by rw [hpt.2.2.1]; rfl
    no_enum := by
      intro x hx; rw [hpt.1, enumConst?_eq_C]
      simp only [Libpsl.PslSafety.vecCallees, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    unbound := by
      intro f x _ hx; rw [hst f, List.nil_append, hpt.2.2.2]
      simp only [Libpsl.PslSafety.vecCallees, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;>
        exact gEnv_lookup_none' init (by decide) (by decide)
  }

private theorem sortLinked_allFiles {gb sb lb : Nat → UInt64} {eb : UInt64}
    {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (init : initProg Libpsl.allFiles gb sb lb eb = some (prog, gEnv, m0, os0)) :
    Libpsl.PslSafety.SortLinked prog := by
  have hst : ∀ f, prog.fnStatics f = [] := fun f => Libpsl.Proof.initialized_static_env_empty init
  have hpt := VCGen.Call.initProg_progOfTUs init
  refine {
    fn_suffix_compare := by rw [hpt.2.1]; rfl
    fn_suffix_compare_array := by rw [hpt.2.1]; rfl
    proto_suffix_compare := by rw [hpt.2.2.1]; rfl
    proto_suffix_compare_array := by rw [hpt.2.2.1]; rfl
    fn_strncmp_none := by rw [hpt.2.1]; rfl
    proto_strncmp := by rw [hpt.2.2.1]; rfl
    enum_suffix_compare := by rw [hpt.1, enumConst?_eq_C]; decide
    enum_strncmp := by rw [hpt.1, enumConst?_eq_C]; decide
    unbound_cmp := by rw [hst, List.nil_append, hpt.2.2.2]; exact gEnv_lookup_none' init (by decide) (by decide)
    unbound_strncmp := by rw [hst, List.nil_append, hpt.2.2.2]; exact gEnv_lookup_none' init (by decide) (by decide)
  }

private theorem sortBodyLinked_allFiles {gb sb lb : Nat → UInt64} {eb : UInt64}
    {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} {bBuiltin : BlockId}
    (init : initProg Libpsl.allFiles gb sb lb eb = some (prog, gEnv, m0, os0))
    (hBuiltLk : prog.globalEnv.lookup "builtin_psl" = some (bBuiltin, Libpsl.PslSafety.builtinTy)) :
    Libpsl.PslSafety.SortBodyLinked prog bBuiltin := by
  have hst : ∀ f, prog.fnStatics f = [] := fun f => Libpsl.Proof.initialized_static_env_empty init
  have hpt := VCGen.Call.initProg_progOfTUs init
  refine {
    no_enum := by
      intro x hx; rw [hpt.1, enumConst?_eq_C]
      simp only [Libpsl.PslSafety.sortCallees, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    unbound := by
      intro f _ x hx; rw [hst f, List.nil_append, hpt.2.2.2]
      simp only [Libpsl.PslSafety.sortCallees, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        exact gEnv_lookup_none' init (by decide) (by decide)
    builtin_psl_free := by rw [hst, List.nil_append]; exact hBuiltLk
    no_enum_builtin := by rw [hpt.1, enumConst?_eq_C]; decide
    ctx_layout := by rw [hpt.1]; exact hasLayout_of_tags 4 rfl ⟨_, rfl⟩ rfl
    proto_qsort := by rw [hpt.2.2.1]; rfl
    proto_str_is_ascii := by rw [hpt.2.2.1]; rfl
    proto_psl_idna_toASCII := by rw [hpt.2.2.1]; rfl
    proto_strcmp := by rw [hpt.2.2.1]; rfl
    proto_strlen := by rw [hpt.2.2.1]; rfl
    proto_suffix_init := by rw [hpt.2.2.1]; rfl
    proto_vector_add := by rw [hpt.2.2.1]; rfl
    proto_vector_get := by rw [hpt.2.2.1]; rfl
    proto_vector_free := by rw [hpt.2.2.1]; rfl
    proto_free := by rw [hpt.2.2.1]; rfl
  }

private theorem allFiles_ctx_utf8_layout :
    HasLayout (progOfTUs Libpsl.allFiles).tags (.structTy "psl_ctx_st")
      ⟨40, 8, Libpsl.PslSafety.ctxL.cells ++ [("utf8", 36, .bitField (.int .u32) 1)]⟩ :=
  hasLayout_of_tags 4 rfl ⟨[], rfl⟩ rfl

private theorem allFiles_ctxTy_hasSize :
    HasSize (progOfTUs Libpsl.allFiles).tags Contract.ctxTy ⟨40, 8, []⟩ :=
  hasSize_of_tags 4 rfl rfl rfl rfl

theorem allFiles_stat_hasSize :
    HasSize (progOfTUs Libpsl.allFiles).tags (.structTy "stat") ⟨144, 8, []⟩ :=
  hasSize_of_tags 4 rfl rfl rfl rfl

theorem allFiles_stat_layout :
    HasLayout (progOfTUs Libpsl.allFiles).tags (.structTy "stat")
      ⟨144, 8,
        [("st_dev", 0, .typedef "__dev_t" (.int .u64)),
         ("st_ino", 8, .typedef "__ino_t" (.int .u64)),
         ("st_nlink", 16, .typedef "__nlink_t" (.int .u64)),
         ("st_mode", 24, .typedef "__mode_t" (.int .u32)),
         ("st_uid", 28, .typedef "__uid_t" (.int .u32)),
         ("st_gid", 32, .typedef "__gid_t" (.int .u32)),
         ("__pad0", 36, .int .i32),
         ("st_rdev", 40, .typedef "__dev_t" (.int .u64)),
         ("st_size", 48, .typedef "__off_t" (.int .i64)),
         ("st_blksize", 56, .typedef "__blksize_t" (.int .i64)),
         ("st_blocks", 64, .typedef "__blkcnt_t" (.int .i64)),
         ("st_atim", 72, .structTy "timespec"),
         ("st_mtim", 88, .structTy "timespec")]⟩ :=
  hasLayout_of_tags 4 rfl ⟨_, rfl⟩ rfl

theorem allFiles_timespec_layout :
    HasLayout (progOfTUs Libpsl.allFiles).tags (.structTy "timespec")
      ⟨16, 8, [("tv_sec", 0, Libpsl.PslSafety.tvSecTy)]⟩ :=
  hasLayout_of_tags 4 rfl ⟨_, rfl⟩ rfl

theorem allFiles_ctxTy_size :
    sizeofTy (progOfTUs Libpsl.allFiles).tags Contract.ctxTy = 40 :=
  allFiles_ctxTy_hasSize.size

theorem allFiles_ctxTy_align :
    alignofTy (progOfTUs Libpsl.allFiles).tags Contract.ctxTy = 8 :=
  allFiles_ctxTy_hasSize.align

private theorem loadFpLinked_allFiles {gb sb lb : Nat → UInt64} {eb : UInt64}
    {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} {bBuiltin : BlockId}
    (init : initProg Libpsl.allFiles gb sb lb eb = some (prog, gEnv, m0, os0)) :
    Libpsl.PslSafety.LoadFpLinked prog bBuiltin := by
  have hst : ∀ f, prog.fnStatics f = [] := fun f => Libpsl.Proof.initialized_static_env_empty init
  have hpt := VCGen.Call.initProg_progOfTUs init
  refine {
    no_enum := by
      intro x hx; rw [hpt.1, enumConst?_eq_C]
      simp only [Libpsl.PslSafety.loadFpCallees, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl <;> decide
    unbound := by
      intro x hx; rw [hst, List.nil_append, hpt.2.2.2]
      simp only [Libpsl.PslSafety.loadFpCallees, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl <;>
        exact gEnv_lookup_none' init (by decide) (by decide)
    ctx_layout := by rw [hpt.1]; exact hasLayout_of_tags 4 rfl ⟨_, rfl⟩ rfl
    ctx_size := by rw [hpt.1]; exact allFiles_ctxTy_size
    ctx_utf8 := by rw [hpt.1]; exact allFiles_ctx_utf8_layout.field "utf8" 36 (.bitField (.int .u32) 1) rfl
    proto_calloc := by rw [hpt.2.2.1]; rfl
    proto_fgets := by rw [hpt.2.2.1]; rfl
    proto_strlen := by rw [hpt.2.2.1]; rfl
    proto_strncmp := by rw [hpt.2.2.1]; rfl
    proto_atoi := by rw [hpt.2.2.1]; rfl
    proto_malloc := by rw [hpt.2.2.1]; rfl
    proto_memcpy := by rw [hpt.2.2.1]; rfl
    proto_fread := by rw [hpt.2.2.1]; rfl
    proto_realloc := by rw [hpt.2.2.1]; rfl
    proto_GetUtfMode := by rw [hpt.2.2.1]; rfl
    proto_psl_idna_open := by rw [hpt.2.2.1]; rfl
    proto_vector_alloc := by rw [hpt.2.2.1]; rfl
    proto_strchr := by rw [hpt.2.2.1]; rfl
    proto_feof := by rw [hpt.2.2.1]; rfl
    proto_isspace_ascii := by rw [hpt.2.2.1]; rfl
    proto_strstr := by rw [hpt.2.2.1]; rfl
    proto_suffix_init := by rw [hpt.2.2.1]; rfl
    proto_vector_add := by rw [hpt.2.2.1]; rfl
    proto_vector_get := by rw [hpt.2.2.1]; rfl
    proto_add_punycode := by rw [hpt.2.2.1]; rfl
    proto_vector_sort := by rw [hpt.2.2.1]; rfl
    proto_suffix_merge_duplicates := by rw [hpt.2.2.1]; rfl
    proto_psl_idna_close := by rw [hpt.2.2.1]; rfl
    proto_psl_free := by rw [hpt.2.2.1]; rfl
    proto_suffix_compare_array := by rw [hpt.2.2.1]; rfl
  }

theorem loadFileLinked_allFiles {gb sb lb : Nat → UInt64} {eb : UInt64}
    {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (init : initProg Libpsl.allFiles gb sb lb eb = some (prog, gEnv, m0, os0)) :
    Libpsl.PslSafety.LoadFileLinked prog := by
  have hst : ∀ f, prog.fnStatics f = [] := fun f => Libpsl.Proof.initialized_static_env_empty init
  have hpt := VCGen.Call.initProg_progOfTUs init
  refine {
    no_enum := by
      intro x hx; rw [hpt.1, enumConst?_eq_C]
      simp only [Libpsl.PslSafety.loadFileCallees, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl <;> decide
    unbound := by
      intro x hx; rw [hst, List.nil_append, hpt.2.2.2]
      simp only [Libpsl.PslSafety.loadFileCallees, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl <;>
        exact gEnv_lookup_none' init (by decide) (by decide)
    proto_fopen := by rw [hpt.2.2.1]; rfl
    proto_psl_load_fp := by rw [hpt.2.2.1]; rfl
    proto_fclose := by rw [hpt.2.2.1]; rfl
  }

/-! ## 3. Composed Loader & `psl_latest` `FnValid` Chain -/

theorem fnValid_of_body {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {G : PMem}
    {f : String} {fn : FnDef} {S : FnSpec}
    (hfn : prog.fns f = some fn) (hok : FnDefOK fn S)
    (hb : ∀ n, BodyValid prog cfg ext G n f fn S) :
    ∀ n, FnValid prog cfg ext G n f S
  | 0 => FnValid.zero f S
  | _ + 1 => fnValid_succ_of_body hfn hok (fun i _ => hb i)

/-- Bundle of the 19 external `FnValid`s needed to compose `psl_load_fp` (and `psl_builtin`). -/
structure LoadFpExtValids (prog : Prog) (ext : ExtHandler) (G : PMem)
    (isOpen : Stdio.OpenStream) (eBlk : BlockId) : Prop where
  strlen : ∀ n, FnValid prog strictPointerConfig ext G n "strlen" strlenSpec
  strchr : ∀ n, FnValid prog strictPointerConfig ext G n "strchr" strchrSpec
  memcpy : ∀ n, FnValid prog strictPointerConfig ext G n "memcpy" (Libpsl.PslSafety.memcpySpec prog.tags)
  memcpyRaw : ∀ n, FnValid prog strictPointerConfig ext G n "memcpy" Libpsl.PslSafety.memcpyRawSpec
  memchr : ∀ n, FnValid prog strictPointerConfig ext G n "memchr" (Libpsl.PslSafety.memchrSpec prog.tags)
  free : ∀ n, FnValid prog strictPointerConfig ext G n "free" freeSpec
  malloc : ∀ n, FnValid prog strictPointerConfig ext G n "malloc" (Libpsl.PslSafety.mallocSpecOpt (some eBlk))
  mallocA : ∀ n, FnValid prog strictPointerConfig ext G n "malloc" (Libpsl.PslSafety.mallocASpecOpt (some eBlk))
  calloc : ∀ n, FnValid prog strictPointerConfig ext G n "calloc" (Libpsl.PslSafety.callocZeroSpec (some eBlk))
  realloc : ∀ n, FnValid prog strictPointerConfig ext G n "realloc" (Libpsl.PslSafety.reallocRawSpec (some eBlk))
  strcpy : ∀ n, FnValid prog strictPointerConfig ext G n "strcpy" (Libpsl.PslSafety.strcpySpec prog.tags)
  strcmp : ∀ n, FnValid prog strictPointerConfig ext G n "strcmp" Libpsl.PslSafety.strcmpSpec
  strncmp : ∀ n, FnValid prog strictPointerConfig ext G n "strncmp" Libpsl.PslSafety.strncmpSpec
  strstr : ∀ n, FnValid prog strictPointerConfig ext G n "strstr" Libpsl.PslSafety.strstrSpec
  atoi : ∀ n, FnValid prog strictPointerConfig ext G n "atoi" Libpsl.PslSafety.atoiShortSpec
  qsort : ∀ n, FnValid prog strictPointerConfig ext G n "qsort" (Libpsl.PslSafety.qsortEntriesSpec prog.tags)
  feof : ∀ n, FnValid prog strictPointerConfig ext G n "feof" (Libpsl.PslSafety.feofSpec isOpen)
  fgets : ∀ n, FnValid prog strictPointerConfig ext G n "fgets" (Libpsl.PslSafety.fgetsSpec isOpen (some eBlk) prog.tags)
  fread : ∀ n, FnValid prog strictPointerConfig ext G n "fread" (Libpsl.PslSafety.freadSpec isOpen (some eBlk))

/-- Compose `psl_load_fp` (and `psl_builtin`) from any `LoadFpExtValids` bundle for any `extW`. -/
theorem psl_load_fp_fnValid_of_exts {gb sb lb : Nat → UInt64} {eb : UInt64}
    {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {extW : ExtHandler} {isOpen : Stdio.OpenStream}
    {G : PMem} {bBuiltin eBlk : BlockId}
    (init : initProg Libpsl.allFiles gb sb lb eb = some (prog, gEnv, m0, os0))
    (hBuiltG : ∃ blk, G bBuiltin = some blk)
    (hBuiltLk : prog.globalEnv.lookup "builtin_psl" = some (bBuiltin, Libpsl.PslSafety.builtinTy))
    (hGlL : Libpsl.LookupSafety.Globals prog G)
    (hGlLS : Libpsl.PslSafety.LSGlobals prog G bBuiltin)
    (hGlP : Libpsl.PslSafety.Globals prog G (Libpsl.PslSafety.queryCtxInv prog.tags bBuiltin))
    (hE : LoadFpExtValids prog extW G isOpen eBlk) :
    (∀ n, FnValid prog strictPointerConfig extW G n "psl_load_fp"
      (Libpsl.PslSafety.pslLoadFpSpec isOpen (some eBlk) prog.tags)) ∧
    (∀ n, FnValid prog strictPointerConfig extW G n "psl_builtin"
      (Libpsl.PslSafety.builtinSpec (Libpsl.PslSafety.queryCtxInv prog.tags bBuiltin))) := by
  have hpt := VCGen.Call.initProg_progOfTUs init
  have hst : ∀ f, prog.fnStatics f = [] := fun f => Libpsl.Proof.initialized_static_env_empty init
  have hAll47 := psl_all47_tableValid init hGlL hGlLS hGlP
    hE.strlen hE.strchr hE.memcpy hE.memchr hE.free hE.malloc hE.strcpy hE.strcmp hE.strncmp
  have hstrIsAscii : ∀ n, FnValid prog strictPointerConfig extW G n "str_is_ascii"
      (Libpsl.PslSafety.strIsAsciiSpec prog.tags) := fun n => hAll47 n "str_is_ascii" _ rfl
  have hidnaToAscii : ∀ n, FnValid prog strictPointerConfig extW G n "psl_idna_toASCII"
      (Libpsl.PslSafety.idnaToASCIISpec (some eBlk) prog.tags) := fun n => hAll47 n "psl_idna_toASCII" _ rfl
  have hisspace : ∀ n, FnValid prog strictPointerConfig extW G n "isspace_ascii"
      Libpsl.PslSafety.isspaceAsciiSpec := fun n => hAll47 n "isspace_ascii" _ rfl
  have hidnaOpen : ∀ n, FnValid prog strictPointerConfig extW G n "psl_idna_open"
      Libpsl.PslSafety.idnaOpenSpec := fun n => hAll47 n "psl_idna_open" _ rfl
  have hidnaClose : ∀ n, FnValid prog strictPointerConfig extW G n "psl_idna_close"
      Libpsl.PslSafety.idnaCloseSpec := fun n => hAll47 n "psl_idna_close" _ rfl
  have hbuiltin : ∀ n, FnValid prog strictPointerConfig extW G n "psl_builtin"
      (Libpsl.PslSafety.builtinSpec (Libpsl.PslSafety.queryCtxInv prog.tags bBuiltin)) :=
    fun n => hAll47 n "psl_builtin" _ rfl
  have hLSLinked : Libpsl.PslSafety.LSLinked prog := by
    refine {
      suffix_compare := by rw [hpt.2.1]; rfl
      suffix_compare_array := by rw [hpt.2.1]; rfl
      vector_get := by rw [hpt.2.1]; rfl
      vector_find := by rw [hpt.2.1]; rfl
      lookup_suffix := by rw [hpt.2.1]; rfl
      proto_strncmp := by rw [hpt.2.2.1]; rfl
      proto_suffix_compare := by rw [hpt.2.2.1]; rfl
      proto_vector_get := by rw [hpt.2.2.1]; rfl
      proto_vector_find := by rw [hpt.2.2.1]; rfl
      proto_LookupStringInFixedSet := by rw [hpt.2.2.1]; rfl
      proto_memchr := by rw [hpt.2.2.1]; rfl
      ctx_layout := by rw [hpt.1]; exact hasLayout_of_tags 4 rfl ⟨_, rfl⟩ rfl
      no_enum := by
        intro x hx; rw [hpt.1, enumConst?_eq_C]
        simp only [Libpsl.PslSafety.lsCallees, List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
      unbound := by
        intro f x _ hx; rw [hst f, List.nil_append, hpt.2.2.2]
        simp only [Libpsl.PslSafety.lsCallees, List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          exact gEnv_lookup_none' init (by decide) (by decide)
    }
  have hLookLinked : Libpsl.LookupSafety.Linked prog := {
    GetMultibyteLength := by rw [hpt.2.1]; rfl
    NextPos := by rw [hpt.2.1]; rfl
    GetNextOffset := by rw [hpt.2.1]; rfl
    IsEOL := by rw [hpt.2.1]; rfl
    IsMatchUnchecked := by rw [hpt.2.1]; rfl
    IsMatch := by rw [hpt.2.1]; rfl
    IsEndCharMatch := by rw [hpt.2.1]; rfl
    GetReturnValue := by rw [hpt.2.1]; rfl
    LookupStringInFixedSet := by rw [hpt.2.1]; rfl
    GetUtfMode := by rw [hpt.2.1]; rfl
    proto_GetMultibyteLength := by rw [hpt.2.2.1]; rfl
    proto_NextPos := by rw [hpt.2.2.1]; rfl
    proto_GetNextOffset := by rw [hpt.2.2.1]; rfl
    proto_IsEOL := by rw [hpt.2.2.1]; rfl
    proto_IsMatchUnchecked := by rw [hpt.2.2.1]; rfl
    proto_IsMatch := by rw [hpt.2.2.1]; rfl
    proto_IsEndCharMatch := by rw [hpt.2.2.1]; rfl
    proto_GetReturnValue := by rw [hpt.2.2.1]; rfl
    no_enum := by
      intro x hx; rw [hpt.1, enumConst?_eq_C]
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    unbound := by
      intro f x _ hx; rw [hst f, List.nil_append, hpt.2.2.2]
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        exact gEnv_lookup_none' init (by decide) (by decide)
  }
  have hLook : ∀ n, FnValid prog strictPointerConfig extW G n "LookupStringInFixedSet"
      (Libpsl.LookupSafety.lookupSpec prog.tags) := fun n =>
    Libpsl.LookupSafety.lookup_safety hLookLinked hGlL n "LookupStringInFixedSet" _ rfl
  have hsufCmp : ∀ n, FnValid prog strictPointerConfig extW G n "suffix_compare"
      (Libpsl.PslSafety.suffixCompareSpec prog.tags) := fun n =>
    Libpsl.PslSafety.lookup_suffix_tableValid hLSLinked hGlLS hLook hE.memchr hE.strncmp n
      "suffix_compare" _ rfl
  have hsufInit : ∀ n, FnValid prog strictPointerConfig extW G n "suffix_init"
      (Libpsl.PslSafety.suffixInitSpec prog.tags) :=
    fnValid_of_body (by rw [hpt.2.1]; rfl) ⟨rfl, rfl, rfl⟩ (fun n => Libpsl.PslSafety.suffix_init_body n)
  have hgetUtf : ∀ n, FnValid prog strictPointerConfig extW G n "GetUtfMode"
      Libpsl.PslSafety.getUtfModeSpec :=
    fnValid_of_body (by rw [hpt.2.1]; rfl) ⟨rfl, rfl, rfl⟩ (fun n => Libpsl.PslSafety.getUtfMode_body n)
  have hVecL := vecLinked_allFiles init
  have hVecTable : ∀ n, TableValid prog strictPointerConfig extW G (Libpsl.PslSafety.vecΓ prog.tags (some eBlk)) n :=
    table_valid_ofList (Libpsl.PslSafety.vecSpecs prog.tags (some eBlk))
      ⟨.valid hE.calloc, .valid hE.mallocA, .valid hE.realloc, .valid hE.free, .valid hE.memcpyRaw,
       .valid hsufCmp, trivial⟩
  have hvAlloc : ∀ n, FnValid prog strictPointerConfig extW G n "vector_alloc"
      (Libpsl.PslSafety.vectorAllocSpec prog.tags (some eBlk)) :=
    fnValid_of_body (by rw [hpt.2.1]; rfl) ⟨rfl, rfl, rfl⟩
      (fun n => Libpsl.PslSafety.vector_alloc_body hVecL n (hVecTable n))
  have hvFree : ∀ n, FnValid prog strictPointerConfig extW G n "vector_free"
      (Libpsl.PslSafety.vectorFreeSpec prog.tags) :=
    fnValid_of_body (by rw [hpt.2.1]; rfl) ⟨rfl, rfl, rfl⟩
      (fun n => Libpsl.PslSafety.vector_free_body hVecL n (hVecTable n))
  have hvGet : ∀ n, FnValid prog strictPointerConfig extW G n "vector_get"
      (Libpsl.PslSafety.vectorGetShellSpec prog.tags) :=
    fnValid_of_body (by rw [hpt.2.1]; rfl) ⟨rfl, rfl, rfl⟩
      (fun n => Libpsl.PslSafety.vector_get_shell_body n)
  have hvAdd : ∀ n, FnValid prog strictPointerConfig extW G n "vector_add"
      (Libpsl.PslSafety.vectorAddSpec prog.tags (some eBlk)) :=
    fnValid_of_body (by rw [hpt.2.1]; rfl) ⟨rfl, rfl, rfl⟩
      (fun n => Libpsl.PslSafety.vector_add_body hVecL n (hVecTable n))
  have hsMerge : ∀ n, FnValid prog strictPointerConfig extW G n "suffix_merge_duplicates"
      (Libpsl.PslSafety.suffixMergeDuplicatesSpec prog.tags) :=
    fnValid_of_body (by rw [hpt.2.1]; rfl) ⟨rfl, rfl, rfl⟩
      (fun n => Libpsl.PslSafety.suffix_merge_duplicates_body hVecL n (hVecTable n))
  have hSortBL := sortBodyLinked_allFiles init hBuiltLk
  have hSortTable : ∀ n, TableValid prog strictPointerConfig extW G (Libpsl.PslSafety.sortΓ prog.tags (some eBlk)) n :=
    table_valid_ofList (Libpsl.PslSafety.sortSpecs prog.tags (some eBlk))
      ⟨.valid hE.qsort, .valid hstrIsAscii, .valid hidnaToAscii, .valid hE.strcmp, .valid hE.strlen,
       .valid hsufInit, .valid hvAdd, .valid hvGet, .valid hvFree, .valid hE.free, trivial⟩
  have hvSort : ∀ n, FnValid prog strictPointerConfig extW G n "vector_sort"
      (Libpsl.PslSafety.vectorSortSpec prog.tags) :=
    fnValid_of_body (by rw [hpt.2.1]; rfl) ⟨rfl, rfl, rfl⟩
      (fun n => Libpsl.PslSafety.vector_sort_body hSortBL n (hSortTable n))
  have hAddPuny : ∀ n, FnValid prog strictPointerConfig extW G n "add_punycode_if_needed"
      (Libpsl.PslSafety.addPunycodeSpec prog.tags (some eBlk)) :=
    fnValid_of_body (by rw [hpt.2.1]; rfl) ⟨rfl, rfl, rfl⟩
      (fun n => Libpsl.PslSafety.add_punycode_if_needed_body hSortBL n (hSortTable n))
  have hPslFree : ∀ n, FnValid prog strictPointerConfig extW G n "psl_free"
      (Libpsl.PslSafety.pslFreeOwnedSpec prog.tags bBuiltin) :=
    fnValid_of_body (by rw [hpt.2.1]; rfl) ⟨rfl, rfl, rfl⟩
      (fun n => Libpsl.PslSafety.psl_free_owned_body hSortBL n (hSortTable n))
  have hFpL := loadFpLinked_allFiles (bBuiltin := bBuiltin) init
  have hFpTable : ∀ n, TableValid prog strictPointerConfig extW G
      (Libpsl.PslSafety.loadFpΓ isOpen (some eBlk) bBuiltin prog.tags) n :=
    table_valid_ofList (Libpsl.PslSafety.loadFpSpecs isOpen (some eBlk) bBuiltin prog.tags)
      ⟨.valid hE.calloc, .valid hE.fgets, .valid hE.strlen, .valid hE.strncmp, .valid hE.atoi,
       .valid hE.mallocA, .valid hE.memcpyRaw, .valid hE.fread, .valid hE.realloc, .valid hgetUtf,
       .valid hidnaOpen, .valid hvAlloc, .valid hE.strchr, .valid hE.feof, .valid hisspace,
       .valid hE.strstr, .valid hsufInit, .valid hvAdd, .valid hvGet, .valid hAddPuny,
       .valid hvSort, .valid hsMerge, .valid hidnaClose, .valid hPslFree, trivial⟩
  have hLoadFp : ∀ n, FnValid prog strictPointerConfig extW G n "psl_load_fp"
      (Libpsl.PslSafety.pslLoadFpSpec isOpen (some eBlk) prog.tags) :=
    fnValid_of_body (by rw [hpt.2.1]; rfl) ⟨rfl, rfl, rfl⟩
      (fun n => Libpsl.PslSafety.psl_load_fp_body hFpL hBuiltG n (hFpTable n))
  exact ⟨hLoadFp, hbuiltin⟩

/-- All 19 external `FnValid`s needed by `psl_load_fp`, verified against `RuntimeContracts` under
`withObserver (restrictExtErrnoGlobal ext loaderExtSyms eBlk) obs Q`. -/
theorem loadFp_ext_valids {gb sb lb : Nat → UInt64} {eb : UInt64}
    {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {ext : ExtHandler} {isOpen : Stdio.OpenStream}
    {G : PMem} {eBlk : BlockId} {obs : String} {Q : Val → Mem → OSState → Prop}
    (init : initProg Libpsl.allFiles gb sb lb eb = some (prog, gEnv, m0, os0))
    (hRT : RuntimeContracts prog strictPointerConfig ext isOpen)
    (hobs : obs ∉ loaderExtSyms) :
    LoadFpExtValids prog (withObserver (restrictExtErrnoGlobal ext loaderExtSyms eBlk) obs Q) G isOpen eBlk := by
  let extW := withObserver (restrictExtErrnoGlobal ext loaderExtSyms eBlk) obs Q
  have hne : ∀ s, s ∈ loaderExtSyms → s ≠ obs := fun s hs heq => hobs (heq ▸ hs)
  have hunwrap_ok : ∀ s (hs : s ∈ loaderExtSyms) args m os rv m' os',
      extW s args m os (.ok rv m' os') →
      os.errnoBlk = eBlk ∧ GlobalAt eBlk m ∧ ext s args m os (.ok rv m' os') := by
    intro s hs args m os rv m' os' h
    dsimp only [extW] at h
    rw [withObserver_ne _ _ _ (hne s hs)] at h
    simpa [restrictExtErrnoGlobal, hs] using h
  have hunwrap_ub : ∀ s (hs : s ∈ loaderExtSyms) args m os,
      extW s args m os .ub → ext s args m os .ub := by
    intro s hs args m os h
    dsimp only [extW] at h
    rw [withObserver_ne _ _ _ (hne s hs)] at h
    exact (by simpa [restrictExtErrnoGlobal, hs] using h : os.errnoBlk = eBlk ∧ GlobalAt eBlk m ∧ ext s args m os .ub).2.2
  refine {
    strlen := strlen_fnValid (loaderExt_fn_none init (by simp [loaderExtSyms]))
      (fun _ _ _ _ _ _ h => (hRT.coreLibc.strlen _ _ _ _).mp (hunwrap_ok "strlen" (by simp [loaderExtSyms]) _ _ _ _ _ _ h).2.2)
      (fun _ _ _ h => (hRT.coreLibc.strlen _ _ _ _).mp (hunwrap_ub "strlen" (by simp [loaderExtSyms]) _ _ _ h))
    strchr := strchr_fnValid (loaderExt_fn_none init (by simp [loaderExtSyms]))
      (fun _ _ _ _ _ _ h => by simpa [Strings.StringOutcome] using (hRT.strings.strchr _ _ _ _).mp (hunwrap_ok "strchr" (by simp [loaderExtSyms]) _ _ _ _ _ _ h).2.2)
      (fun _ _ _ h => by simpa [Strings.StringOutcome] using (hRT.strings.strchr _ _ _ _).mp (hunwrap_ub "strchr" (by simp [loaderExtSyms]) _ _ _ h))
    memcpy := psl_memcpy_fnValid (loaderExt_fn_none init (by simp [loaderExtSyms]))
      (fun _ _ _ _ _ _ h => (hRT.coreLibc.memcpy _ _ _ _).mp (hunwrap_ok "memcpy" (by simp [loaderExtSyms]) _ _ _ _ _ _ h).2.2)
      (fun _ _ _ h => (hRT.coreLibc.memcpy _ _ _ _).mp (hunwrap_ub "memcpy" (by simp [loaderExtSyms]) _ _ _ h))
    memcpyRaw := Libpsl.PslSafety.memcpy_raw_fnValid (loaderExt_fn_none init (by simp [loaderExtSyms]))
      (fun _ _ _ _ _ _ h => (hRT.coreLibc.memcpy _ _ _ _).mp (hunwrap_ok "memcpy" (by simp [loaderExtSyms]) _ _ _ _ _ _ h).2.2)
      (fun _ _ _ h => (hRT.coreLibc.memcpy _ _ _ _).mp (hunwrap_ub "memcpy" (by simp [loaderExtSyms]) _ _ _ h))
    memchr := psl_memchr_fnValid (loaderExt_fn_none init (by simp [loaderExtSyms]))
      (fun _ _ _ _ _ _ h => (hRT.coreLibc.memchr _ _ _ _).mp (hunwrap_ok "memchr" (by simp [loaderExtSyms]) _ _ _ _ _ _ h).2.2)
      (fun _ _ _ h => (hRT.coreLibc.memchr _ _ _ _).mp (hunwrap_ub "memchr" (by simp [loaderExtSyms]) _ _ _ h))
    free := free_fnValid (loaderExt_fn_none init (by simp [loaderExtSyms]))
      (fun _ _ _ _ _ _ h => (hRT.coreLibc.free _ _ _ _).mp (hunwrap_ok "free" (by simp [loaderExtSyms]) _ _ _ _ _ _ h).2.2)
      (fun _ _ _ h => (hRT.coreLibc.free _ _ _ _).mp (hunwrap_ub "free" (by simp [loaderExtSyms]) _ _ _ h))
    malloc := malloc_opt_errno_fnValid (loaderExt_fn_none init (by simp [loaderExtSyms]))
      (fun _ _ _ _ _ _ h => let ⟨h1, h2, h3⟩ := hunwrap_ok "malloc" (by simp [loaderExtSyms]) _ _ _ _ _ _ h;
        ⟨h1, h2, (hRT.coreLibc.malloc _ _ _ _).mp h3⟩)
      (fun _ _ _ h => (hRT.coreLibc.malloc _ _ _ _).mp (hunwrap_ub "malloc" (by simp [loaderExtSyms]) _ _ _ h))
    mallocA := Libpsl.PslSafety.mallocA_opt_errno_fnValid (loaderExt_fn_none init (by simp [loaderExtSyms]))
      (fun _ _ _ _ _ _ h => let ⟨h1, h2, h3⟩ := hunwrap_ok "malloc" (by simp [loaderExtSyms]) _ _ _ _ _ _ h;
        ⟨h1, h2, (hRT.coreLibc.malloc _ _ _ _).mp h3⟩)
      (fun _ _ _ h => (hRT.coreLibc.malloc _ _ _ _).mp (hunwrap_ub "malloc" (by simp [loaderExtSyms]) _ _ _ h))
    calloc := Libpsl.PslSafety.calloc_zero_errno_fnValid (loaderExt_fn_none init (by simp [loaderExtSyms]))
      (fun _ _ _ _ _ _ h => let ⟨h1, h2, h3⟩ := hunwrap_ok "calloc" (by simp [loaderExtSyms]) _ _ _ _ _ _ h;
        ⟨h1, h2, (hRT.coreLibc.calloc _ _ _ _).mp h3⟩)
      (fun _ _ _ h => (hRT.coreLibc.calloc _ _ _ _).mp (hunwrap_ub "calloc" (by simp [loaderExtSyms]) _ _ _ h))
    realloc := Libpsl.PslSafety.realloc_raw_errno_fnValid (loaderExt_fn_none init (by simp [loaderExtSyms]))
      (fun _ _ _ _ _ _ h => let ⟨h1, h2, h3⟩ := hunwrap_ok "realloc" (by simp [loaderExtSyms]) _ _ _ _ _ _ h;
        ⟨h1, h2, (hRT.realloc.realloc _ _ _ _).mp h3⟩)
      (fun _ _ _ h => (hRT.realloc.realloc _ _ _ _).mp (hunwrap_ub "realloc" (by simp [loaderExtSyms]) _ _ _ h))
    strcpy := psl_strcpy_fnValid (loaderExt_fn_none init (by simp [loaderExtSyms]))
      (fun _ _ _ _ _ _ h => by simpa [Strings.StringOutcome] using (hRT.strings.strcpy _ _ _ _).mp (hunwrap_ok "strcpy" (by simp [loaderExtSyms]) _ _ _ _ _ _ h).2.2)
      (fun _ _ _ h => by simpa [Strings.StringOutcome] using (hRT.strings.strcpy _ _ _ _).mp (hunwrap_ub "strcpy" (by simp [loaderExtSyms]) _ _ _ h))
    strcmp := psl_strcmp_fnValid (loaderExt_fn_none init (by simp [loaderExtSyms]))
      (fun _ _ _ _ _ _ h => by simpa [Strings.StringOutcome] using (hRT.strings.strcmp _ _ _ _).mp (hunwrap_ok "strcmp" (by simp [loaderExtSyms]) _ _ _ _ _ _ h).2.2)
      (fun _ _ _ h => by simpa [Strings.StringOutcome] using (hRT.strings.strcmp _ _ _ _).mp (hunwrap_ub "strcmp" (by simp [loaderExtSyms]) _ _ _ h))
    strncmp := strncmp_fnValid (loaderExt_fn_none init (by simp [loaderExtSyms]))
      (fun _ _ _ _ _ _ h => by simpa [Strings.StringOutcome] using (hRT.strings.strncmp _ _ _ _).mp (hunwrap_ok "strncmp" (by simp [loaderExtSyms]) _ _ _ _ _ _ h).2.2)
      (fun _ _ _ h => by simpa [Strings.StringOutcome] using (hRT.strings.strncmp _ _ _ _).mp (hunwrap_ub "strncmp" (by simp [loaderExtSyms]) _ _ _ h))
    strstr := Libpsl.PslSafety.strstr_fnValid (loaderExt_fn_none init (by simp [loaderExtSyms]))
      (fun _ _ _ _ _ _ h => by simpa [Strings.StringOutcome] using (hRT.strings.strstr _ _ _ _).mp (hunwrap_ok "strstr" (by simp [loaderExtSyms]) _ _ _ _ _ _ h).2.2)
      (fun _ _ _ h => by simpa [Strings.StringOutcome] using (hRT.strings.strstr _ _ _ _).mp (hunwrap_ub "strstr" (by simp [loaderExtSyms]) _ _ _ h))
    atoi := Libpsl.PslSafety.atoi_short_fnValid (loaderExt_fn_none init (by simp [loaderExtSyms]))
      (fun _ _ _ _ _ _ h => by simpa [Strings.StringOutcome] using (hRT.strings.atoi _ _ _ _).mp (hunwrap_ok "atoi" (by simp [loaderExtSyms]) _ _ _ _ _ _ h).2.2)
      (fun _ _ _ h => by simpa [Strings.StringOutcome] using (hRT.strings.atoi _ _ _ _).mp (hunwrap_ub "atoi" (by simp [loaderExtSyms]) _ _ _ h))
    qsort := Libpsl.PslSafety.qsort_entries_fnValid (sortLinked_allFiles init)
      (loaderExt_fn_none init (by simp [loaderExtSyms])) hRT.strings hRT.sort
      (fun _ _ _ _ _ _ h => (hunwrap_ok "qsort" (by simp [loaderExtSyms]) _ _ _ _ _ _ h).2.2)
      (fun _ _ _ h => hunwrap_ub "qsort" (by simp [loaderExtSyms]) _ _ _ h)
    feof := Libpsl.PslSafety.feof_fnValid hRT.stdio.tokenFrame (loaderExt_fn_none init (by simp [loaderExtSyms]))
      (fun _ _ _ _ _ _ h => (hRT.stdio.feof _ _ _ _).mp (hunwrap_ok "feof" (by simp [loaderExtSyms]) _ _ _ _ _ _ h).2.2)
      (fun _ _ _ h => (hRT.stdio.feof _ _ _ _).mp (hunwrap_ub "feof" (by simp [loaderExtSyms]) _ _ _ h))
    fgets := Libpsl.PslSafety.fgets_errno_fnValid hRT.stdio.tokenFrame (loaderExt_fn_none init (by simp [loaderExtSyms]))
      (fun _ _ _ _ _ _ h => let ⟨h1, h2, h3⟩ := hunwrap_ok "fgets" (by simp [loaderExtSyms]) _ _ _ _ _ _ h;
        ⟨h1, h2, (hRT.stdio.fgets _ _ _ _).mp h3⟩)
      (fun _ _ _ h => (hRT.stdio.fgets _ _ _ _).mp (hunwrap_ub "fgets" (by simp [loaderExtSyms]) _ _ _ h))
    fread := Libpsl.PslSafety.fread_errno_fnValid hRT.stdio.tokenFrame (loaderExt_fn_none init (by simp [loaderExtSyms]))
      (fun _ _ _ _ _ _ h => let ⟨h1, h2, h3⟩ := hunwrap_ok "fread" (by simp [loaderExtSyms]) _ _ _ _ _ _ h;
        ⟨h1, h2, (hRT.stdio.fread _ _ _ _).mp h3⟩)
      (fun _ _ _ h => (hRT.stdio.fread _ _ _ _).mp (hunwrap_ub "fread" (by simp [loaderExtSyms]) _ _ _ h))
  }

/-- Complete verified `FnValid` bundle for `psl_load_fp`, `psl_load_file`, and `psl_latest`
against `Libpsl.allFiles` and `RuntimeContracts` with `withObserver (restrictExtErrnoGlobal ...)`. -/
theorem loader_all_fnValid {gb sb lb : Nat → UInt64} {eb : UInt64}
    {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {ext : ExtHandler} {isOpen : Stdio.OpenStream}
    {G : PMem} {bBuiltin eBlk : BlockId} {obs : String} {Q : Val → Mem → OSState → Prop}
    (init : initProg Libpsl.allFiles gb sb lb eb = some (prog, gEnv, m0, os0))
    (hRT : RuntimeContracts prog strictPointerConfig ext isOpen)
    (hobs : obs ∉ loaderExtSyms)
    (hBuiltG : ∃ blk, G bBuiltin = some blk)
    (hBuiltLk : prog.globalEnv.lookup "builtin_psl" = some (bBuiltin, Libpsl.PslSafety.builtinTy))
    (hGlL : Libpsl.LookupSafety.Globals prog G)
    (hGlLS : Libpsl.PslSafety.LSGlobals prog G bBuiltin)
    (hGlP : Libpsl.PslSafety.Globals prog G (Libpsl.PslSafety.queryCtxInv prog.tags bBuiltin))
    (hFt : ∃ bFt ftVal, (prog.fnStatics "insert_file" ++ prog.globalEnv).lookup "_psl_file_time" =
        some (bFt, Libpsl.PslSafety.timeT) ∧
        (prog.fnStatics "psl_latest" ++ prog.globalEnv).lookup "_psl_file_time" =
        some (bFt, Libpsl.PslSafety.timeT) ∧
        FVal prog.tags G bFt Libpsl.PslSafety.timeT (.int .i64 ftVal))
    (hDf : ∃ bDf dfLen, (prog.fnStatics "psl_latest" ++ prog.globalEnv).lookup "_psl_dist_filename" =
        some (bDf, .array (.const_ (.int .i8)) (some 1)) ∧ FStr G bDf 0 dfLen)
    (hFn : ∃ bFn fnLen, (prog.fnStatics "psl_latest" ++ prog.globalEnv).lookup "_psl_filename" =
        some (bFn, .array (.const_ (.int .i8)) (some 23)) ∧ FStr G bFn 0 fnLen) :
    let extW := withObserver (restrictExtErrnoGlobal ext loaderExtSyms eBlk) obs Q
    (∀ n, FnValid prog strictPointerConfig extW G n "psl_load_fp"
      (Libpsl.PslSafety.pslLoadFpSpec isOpen (some eBlk) prog.tags)) ∧
    (∀ n, FnValid prog strictPointerConfig extW G n "psl_load_file"
      (Libpsl.PslSafety.pslLoadFileSpec (some eBlk) prog.tags)) ∧
    (∀ n, FnValid prog strictPointerConfig extW G n "psl_latest"
      (Libpsl.PslSafety.pslLatestSpec (some eBlk) bBuiltin prog.tags)) := by
  intro extW
  have hpt := VCGen.Call.initProg_progOfTUs init
  have hst : ∀ f, prog.fnStatics f = [] := fun f => Libpsl.Proof.initialized_static_env_empty init
  have hne : ∀ s, s ∈ loaderExtSyms → s ≠ obs := fun s hs heq => hobs (heq ▸ hs)
  have hunwrap_ok : ∀ s (hs : s ∈ loaderExtSyms) args m os rv m' os',
      extW s args m os (.ok rv m' os') →
      os.errnoBlk = eBlk ∧ GlobalAt eBlk m ∧ ext s args m os (.ok rv m' os') := by
    intro s hs args m os rv m' os' h
    dsimp only [extW] at h
    rw [withObserver_ne _ _ _ (hne s hs)] at h
    simpa [restrictExtErrnoGlobal, hs] using h
  have hunwrap_ub : ∀ s (hs : s ∈ loaderExtSyms) args m os,
      extW s args m os .ub → ext s args m os .ub := by
    intro s hs args m os h
    dsimp only [extW] at h
    rw [withObserver_ne _ _ _ (hne s hs)] at h
    exact (by simpa [restrictExtErrnoGlobal, hs] using h : os.errnoBlk = eBlk ∧ GlobalAt eBlk m ∧ ext s args m os .ub).2.2
  -- 1. `psl_load_fp` & `psl_builtin` via `loadFp_ext_valids` + `psl_load_fp_fnValid_of_exts`
  have hExtB := loadFp_ext_valids (G := G) (eBlk := eBlk) (obs := obs) (Q := Q) init hRT hobs
  obtain ⟨hLoadFp, hbuiltin⟩ := psl_load_fp_fnValid_of_exts init hBuiltG hBuiltLk hGlL hGlLS hGlP hExtB
  -- 2. `fopen`, `fclose`, `stat`
  have hfopen : ∀ n, FnValid prog strictPointerConfig extW G n "fopen" (Libpsl.PslSafety.fopenLitSpec isOpen (some eBlk)) :=
    Libpsl.PslSafety.fopen_lit_errno_fnValid hRT.stdio.tokenFrame (loaderExt_fn_none init (by simp [loaderExtSyms]))
      (fun _ _ _ _ _ _ h => let ⟨h1, h2, h3⟩ := hunwrap_ok "fopen" (by simp [loaderExtSyms]) _ _ _ _ _ _ h;
        ⟨h1, h2, (hRT.stdio.fopen _ _ _ _).mp h3⟩)
      (fun _ _ _ h => (hRT.stdio.fopen _ _ _ _).mp (hunwrap_ub "fopen" (by simp [loaderExtSyms]) _ _ _ h))
  have hfclose : ∀ n, FnValid prog strictPointerConfig extW G n "fclose" (Libpsl.PslSafety.fcloseSpec isOpen (some eBlk)) :=
    Libpsl.PslSafety.fclose_errno_fnValid hRT.stdio.tokenFrame (loaderExt_fn_none init (by simp [loaderExtSyms]))
      (fun _ _ _ _ _ _ h => let ⟨h1, h2, h3⟩ := hunwrap_ok "fclose" (by simp [loaderExtSyms]) _ _ _ _ _ _ h;
        ⟨h1, h2, (hRT.stdio.fclose _ _ _ _).mp h3⟩)
      (fun _ _ _ h => (hRT.stdio.fclose _ _ _ _).mp (hunwrap_ub "fclose" (by simp [loaderExtSyms]) _ _ _ h))
  have hstat : ∀ n, FnValid prog strictPointerConfig extW G n "stat" (Libpsl.PslSafety.statSpecOpt (some eBlk)) :=
    Libpsl.PslSafety.stat_opt_errno_fnValid (loaderExt_fn_none init (by simp [loaderExtSyms]))
      (fun _ _ _ _ _ _ h => let ⟨h1, h2, h3⟩ := hunwrap_ok "stat" (by simp [loaderExtSyms]) _ _ _ _ _ _ h;
        ⟨h1, h2, (hRT.stdio.stat _ _ _ _).mp h3⟩)
      (fun _ _ _ h => (hRT.stdio.stat _ _ _ _).mp (hunwrap_ub "stat" (by simp [loaderExtSyms]) _ _ _ h))
  -- 3. `psl_load_file` (`loadFileΓ`)
  have hFileL := loadFileLinked_allFiles init
  have hFileTable : ∀ n, TableValid prog strictPointerConfig extW G
      (Libpsl.PslSafety.loadFileΓ isOpen (some eBlk) prog.tags) n :=
    table_valid_ofList (Libpsl.PslSafety.loadFileSpecs isOpen (some eBlk) prog.tags)
      ⟨.valid hfopen, .valid hLoadFp, .valid hfclose, trivial⟩
  have hLoadFile : ∀ n, FnValid prog strictPointerConfig extW G n "psl_load_file"
      (Libpsl.PslSafety.pslLoadFileSpec (some eBlk) prog.tags) :=
    fnValid_of_body (by rw [hpt.2.1]; rfl) ⟨rfl, rfl, rfl⟩
      (fun n => Libpsl.PslSafety.psl_load_file_body hFileL n (hFileTable n))
  -- 9. `insert_file` & `psl_latest` (`latestΓ`)
  obtain ⟨bFt, ftVal, hFtIns, hFtLat, hFtG⟩ := hFt
  have hInsL : Libpsl.PslSafety.InsertFileLinked prog G := {
    no_enum_stat := by rw [hpt.1, enumConst?_eq_C]; decide
    no_enum_ft := by rw [hpt.1, enumConst?_eq_C]; decide
    unbound_stat := by rw [hst, List.nil_append, hpt.2.2.2]; exact gEnv_lookup_none' init (by decide) (by decide)
    proto_stat := by rw [hpt.2.2.1]; rfl
    stat_size := by rw [hpt.1]; exact allFiles_stat_hasSize.size
    stat_align := by rw [hpt.1]; exact allFiles_stat_hasSize.align
    stat_mtim := by rw [hpt.1]; exact allFiles_stat_layout.field "st_mtim" 88 (.structTy "timespec") rfl
    timespec_sec := by rw [hpt.1]; exact allFiles_timespec_layout.field "tv_sec" 0 Libpsl.PslSafety.tvSecTy rfl
    file_time := ⟨bFt, ftVal, hFtIns, hFtG⟩
  }
  have hInsTable : ∀ n, TableValid prog strictPointerConfig extW G
      (fun f => if f = "stat" then some (Libpsl.PslSafety.statSpecOpt (some eBlk)) else none) n := by
    intro n f S hf
    dsimp only at hf
    split at hf
    · rename_i hEq; subst hEq; cases hf; exact hstat n
    · cases hf
  have hInsertFile : ∀ n, FnValid prog strictPointerConfig extW G n "insert_file"
      (Libpsl.PslSafety.insertFileSpec (some eBlk) prog.tags) :=
    fnValid_of_body (by rw [hpt.2.1]; rfl) ⟨rfl, rfl, rfl⟩
      (fun n => Libpsl.PslSafety.insert_file_body hInsL n (hInsTable n))
  have hLatL : Libpsl.PslSafety.LatestLinked prog G bBuiltin := {
    no_enum := by
      intro x hx; rw [hpt.1, enumConst?_eq_C]
      simp only [Libpsl.PslSafety.latestCallees, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl <;> decide
    no_enum_ft := by rw [hpt.1, enumConst?_eq_C]; decide
    no_enum_fn := by rw [hpt.1, enumConst?_eq_C]; decide
    no_enum_dist := by rw [hpt.1, enumConst?_eq_C]; decide
    unbound := by
      intro x hx; rw [hst, List.nil_append, hpt.2.2.2]
      simp only [Libpsl.PslSafety.latestCallees, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl <;>
        exact gEnv_lookup_none' init (by decide) (by decide)
    proto_insert_file := by rw [hpt.2.2.1]; rfl
    proto_psl_load_file := by rw [hpt.2.2.1]; rfl
    proto_psl_builtin := by rw [hpt.2.2.1]; rfl
    file_time := ⟨bFt, ftVal, hFtLat, hFtG⟩
    dist_filename := hDf
    builtin_filename := hFn
  }
  have hLatTable : ∀ n, TableValid prog strictPointerConfig extW G
      (Libpsl.PslSafety.latestΓ (some eBlk) (Libpsl.PslSafety.queryCtxInv prog.tags bBuiltin) prog.tags) n :=
    table_valid_ofList (Libpsl.PslSafety.latestSpecs (some eBlk) (Libpsl.PslSafety.queryCtxInv prog.tags bBuiltin) prog.tags)
      ⟨.valid hInsertFile, .valid hLoadFile, .valid hbuiltin, trivial⟩
  have hLatest : ∀ n, FnValid prog strictPointerConfig extW G n "psl_latest"
      (Libpsl.PslSafety.pslLatestSpec (some eBlk) bBuiltin prog.tags) :=
    fnValid_of_body (by rw [hpt.2.1]; rfl) ⟨rfl, rfl, rfl⟩
      (fun n => Libpsl.PslSafety.psl_latest_body hLatL n (hLatTable n))
  exact ⟨hLoadFp, hLoadFile, hLatest⟩

/-! ## 4. Generic Adequacy Wrapper & Postcondition Bridges -/

theorem ownedLoadedCtx_to_entryLabelsDisjoint {tags : TypeEnv} {cb eBlk : BlockId}
    {h : PMem} {m : Mem}
    (hfl : HasLayout tags (.structTy "psl_ctx_st") Libpsl.PslSafety.ctxL)
    (hctx : Libpsl.PslSafety.OwnedLoadedCtx tags cb h)
    (hm : ∀ b blk, h b = some blk → m.blocks b = some blk)
    (hgl : GlobalAt eBlk m) :
    EntryLabelsDisjoint tags m (.ptr cb 0) eBlk := by
  intro v entries cnt i rule label lb lo hfv hfe hfc hi hsl hflab hptr
  obtain ⟨vals, _, _, _, hCase⟩ := hctx
  have hflSuf : fieldLayout? tags Contract.ctxTy "suffixes" = some (0, .ptr Libpsl.PslSafety.vectorT) := by
    simpa [Contract.ctxTy, fieldLayout?, CTy.unqual] using hfl.field "suffixes" 0 (.ptr Libpsl.PslSafety.vectorT) rfl
  rcases hCase with ⟨_, hsuf, hList⟩ | ⟨_, _, _, _, _, hsuf, hList⟩ | ⟨vb, entList, _, hsuf, hList⟩
  · have hs : sobj tags .heap cb Libpsl.PslSafety.ctxL vals h := by simpa [sepList, sep_emp_right] using hList
    unfold sobj at hs; obtain ⟨cblk, rfl, _, _, hcobj⟩ := hs
    have hcbM := hm cb cblk (PMem.single_self _ _)
    have hrd : Contract.field? tags m (.ptr cb 0) Contract.ctxTy "suffixes" = some .null := by
      simp only [Contract.field?, hflSuf, Int64.toInt_zero, Int.zero_add, bind, Option.bind]
      exact hcobj.read 0 "suffixes" (.ptr Libpsl.PslSafety.vectorT) .null rfl hsuf m hcbM
    rw [hrd] at hfv; cases hfv; simp [Contract.field?] at hfe
  · obtain ⟨h1, _, _, rfl, hs, _⟩ := hList
    unfold sobj at hs; obtain ⟨cblk, rfl, _, _, hcobj⟩ := hs
    have hcbM := hm cb cblk (PMem.union_some.mpr (.inl (PMem.single_self _ _)))
    have hrd : Contract.field? tags m (.ptr cb 0) Contract.ctxTy "suffixes" = some .null := by
      simp only [Contract.field?, hflSuf, Int64.toInt_zero, Int.zero_add, bind, Option.bind]
      exact hcobj.read 0 "suffixes" (.ptr Libpsl.PslSafety.vectorT) .null rfl hsuf m hcbM
    rw [hrd] at hfv; cases hfv; simp [Contract.field?] at hfe
  · obtain ⟨h1, h2, hd12, rfl, hs, hvList⟩ := hList
    unfold sobj at hs; obtain ⟨cblk, rfl, _, _, hcobj⟩ := hs
    have hcbM := hm cb cblk (PMem.union_some.mpr (.inl (PMem.single_self _ _)))
    have hrd : Contract.field? tags m (.ptr cb 0) Contract.ctxTy "suffixes" = some (.ptr vb 0) := by
      simp only [Contract.field?, hflSuf, Int64.toInt_zero, Int.zero_add, bind, Option.bind]
      exact hcobj.read 0 "suffixes" (.ptr Libpsl.PslSafety.vectorT) (.ptr vb 0) rfl hsuf m hcbM
    rw [hrd] at hfv; cases hfv
    have hv : Libpsl.PslSafety.OwnedVec tags vb entList h2 := by simpa [sepList, sep_emp_right] using hvList
    have hm2 : ∀ b blk, h2 b = some blk → m.blocks b = some blk := fun b blk hb2 => by
      rcases hd12 b with h1n | h2n
      · exact hm b blk (PMem.union_some.mpr (.inr ⟨h1n, hb2⟩))
      · rw [hb2] at h2n; cases h2n
    obtain ⟨hsh, hent, hdSE, rfl, hshList, hentList⟩ := sepList_append.mp hv
    have hsh' : Libpsl.PslSafety.VecShell tags vb entList hsh := by simpa [sepList, sep_emp_right] using hshList
    obtain ⟨ab, cap, hcap, hle, hv1, ha1, hdVA, rfl, hvs, haList⟩ := hsh'
    unfold sobj at hvs; obtain ⟨vblk, rfl, _, _, hvobj⟩ := hvs
    have hvbM : m.blocks vb = some vblk := hm2 vb vblk (PMem.union_some.mpr (.inl (PMem.union_some.mpr (.inl (PMem.single_self _ _)))))
    have hflCur : fieldLayout? tags Contract.vectorTy "cur" = some (20, .int .i32) :=
      (Libpsl.PslSafety.hasLayout_vecL tags).field "cur" 20 (.int .i32) rfl
    have hflEnt : fieldLayout? tags Contract.vectorTy "entry" = some (8, .ptr (.ptr Libpsl.PslSafety.entryT)) :=
      (Libpsl.PslSafety.hasLayout_vecL tags).field "entry" 8 (.ptr (.ptr Libpsl.PslSafety.entryT)) rfl
    have hcapMax := hcap.le_max
    have hcurRd : Contract.natField? tags m (.ptr vb 0) Contract.vectorTy "cur" = some entList.length := by
      simp only [Contract.natField?, Contract.field?, hflCur, Int64.toInt_zero, Int.zero_add, bind, Option.bind]
      rw [hvobj.read 20 "cur" (.int .i32) (.int .i32 (BitVec.ofInt 32 (entList.length : Int))) rfl rfl m hvbM]
      have hto : (BitVec.ofInt 32 (entList.length : Int)).toInt = (entList.length : Int) :=
        ofInt32_toInt_of_range (by omega)
      simp only [IntKind.signed, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      change (if 0 ≤ (BitVec.ofInt 32 (entList.length : Int)).toInt then
        some (BitVec.ofInt 32 (entList.length : Int)).toInt.toNat else none) = some entList.length
      rw [hto]; simp
    have hentRd : Contract.field? tags m (.ptr vb 0) Contract.vectorTy "entry" = some (.ptr ab 0) := by
      simp only [Contract.field?, hflEnt, Int64.toInt_zero, Int.zero_add, bind, Option.bind]
      exact hvobj.read 8 "entry" (.ptr (.ptr Libpsl.PslSafety.entryT)) (.ptr ab 0) rfl rfl m hvbM
    rw [hcurRd] at hfc; cases hfc
    rw [hentRd] at hfe; cases hfe
    have ha' : Libpsl.PslSafety.EntryPtrArr ab cap entList ha1 := by simpa [sepList, sep_emp_right] using haList
    obtain ⟨ablk, rfl, _, _, hablk⟩ := ha'
    have hv_ab : PMem.single vb vblk ab = none := by
      rcases hdVA ab with h1n | h2n
      · exact h1n
      · simp [PMem.single] at h2n
    have habM : m.blocks ab = some ablk :=
      hm2 ab ablk (PMem.union_some.mpr (.inl (PMem.union_some.mpr (.inr ⟨hv_ab, PMem.single_self _ _⟩))))
    have hslotRd : Contract.vectorSlot? tags m (.ptr ab 0) i = some (.ptr (entList[i]'hi) 0) := by
      have hsz8 : sizeofTy tags Contract.entryPtrTy = 8 := sizeofTy_scalar tags (sk := .ptr) rfl
      simp only [Contract.vectorSlot?, hsz8, Int64.toInt_zero, Int.zero_add, Int.natCast_mul]
      exact hablk.readVal_slot (tags := tags) habM hi
    rw [hslotRd] at hsl; cases hsl
    -- Entry block `entList[i]` has `selfLabel = true` -> `label = .ptr (entList[i]) 0` with `.heap` kind
    obtain ⟨rblk, hrMem, ⟨fl, rblk', hreq, hrk, _, ⟨hob⟩⟩⟩ :=
      Libpsl.PslSafety.sepList_map_mem_block (bOf := id)
        (fun _ _ ⟨_, blk, h, _⟩ => ⟨blk, h⟩) hentList (List.getElem_mem hi)
    dsimp only [id] at hrMem hreq hob
    have hrblkEq : rblk = rblk' := by
      have := PMem.single_self (entList[i]'hi) rblk
      rw [hreq] at this; rw [PMem.single_self] at this; exact Option.some.inj this.symm
    subst hrblkEq
    have hrbM : m.blocks (entList[i]'hi) = some rblk := by
      rcases hdSE (entList[i]'hi) with h1n | h2n
      · exact hm2 _ rblk (PMem.union_some.mpr (.inr ⟨h1n, hrMem⟩))
      · rw [hrMem] at h2n; cases h2n
    have hflLab : fieldLayout? tags Contract.entryTy "label" = some (128, Libpsl.PslSafety.strP) :=
      Libpsl.PslSafety.entryT_field_label tags
    have hlabRd : Contract.field? tags m (.ptr (entList[i]'hi) 0) Contract.entryTy "label" =
        some (.ptr (entList[i]'hi) 0) := by
      simp only [Contract.field?, hflLab, Int64.toInt_zero, Int.zero_add, bind, Option.bind]
      simpa [hob.selfLbl rfl] using hob.readLabel m hrbM
    rw [hlabRd] at hflab; cases hflab; cases hptr
    intro hEq; subst hEq
    obtain ⟨eblk, hebM, hek⟩ := hgl
    rw [hrbM] at hebM; cases hebM; rw [hrk] at hek; cases hek

private theorem loader_runtime_adequacy {gb sb lb : Nat → UInt64} {eb : UInt64}
    {prog : Prog} {gEnv : Env} {m0 m : Mem} {os0 os : OSState}
    {ext : ExtHandler} {isOpen : Stdio.OpenStream}
    {view : Libpsl.Contract.ApiView} {fnName : String} {S : FnSpec}
    {args : List Val} {s0 : RunState} {G : PMem}
    (init : initProg Libpsl.allFiles gb sb lb eb = some (prog, gEnv, m0, os0))
    (hRT : RuntimeContracts prog strictPointerConfig ext isOpen)
    (hG_ok : ∀ b blk, G b = some blk → m.blocks b = some blk ∧ b ≠ view.errnoBlock)
    (hFnV : ∀ obs Q, obs ∉ loaderExtSyms → ∀ n,
      FnValid prog strictPointerConfig
        (withObserver (restrictExtErrnoGlobal ext loaderExtSyms view.errnoBlock) obs Q) G n fnName S)
    (hproto : prog.fnProtos fnName = some (S.retTy, S.paramTys, S.variadic))
    (hnonva : S.variadic = false)
    (hparamKind : ∀ ty ∈ S.paramTys, match ty.unqual with
      | .int _ | .enumTy _ _ | .ptr _ | .fnPtr _ _ _ | .vaList | .void => True
      | _ => False)
    (herrno : os.errnoBlk = view.errnoBlock)
    (hgl_e : GlobalAt view.errnoBlock m)
    (htyped : ArgsWellTyped S.paramTys args)
    (hcs : callState prog gEnv m os fnName args = some s0)
    (g : S.ghost)
    (hSpre : S.pre g args PMem.empty)
    (hSro : S.ro g args (frameOutside m (Contract.freshErrno view m)))
    (hret : ∀ rv h' m', S.post g args rv h' →
      S.retTy.isVoid = true ∨ ∃ cv, castVal m' S.retTy rv = some cv) :
    Safe prog strictPointerConfig ext s0 ∧
    ∀ ret m' os', Star (Step prog strictPointerConfig ext) s0 (.returned ret m' os') →
      os'.errnoBlk = view.errnoBlock ∧
      GlobalAt view.errnoBlock m' ∧
      RetPost S g args (frameOutside m (Contract.freshErrno view m)) ret m' ∧
      FramePreserved m m' (Contract.freshErrno view m) := by
  obtain ⟨defs, hundef⟩ := initProg_fin_fns init
  let reserved := defs ++ loaderExtSyms
  have hundefR : ∀ obs, obs ∉ reserved → prog.fns obs = none :=
    fun obs hnr => hundef obs (fun hm => hnr (List.mem_append_left _ hm))
  let Γ1 : SpecTable := fun f => if f = fnName then some S else none
  have hΓR : ∀ obs Q, obs ∉ reserved → ∀ n,
      TableValid prog strictPointerConfig
        (withObserver (restrictExtErrnoGlobal ext loaderExtSyms view.errnoBlock) obs Q) G Γ1 n := by
    intro obs Q hnr n f S' hf
    dsimp only [Γ1] at hf
    split at hf
    · rename_i hEq; subst hEq; cases hf
      exact hFnV obs Q (fun hm => hnr (List.mem_append_right _ hm)) n
    · cases hf
  have hco : coerceCallArgs m S.paramTys S.variadic (args.map (·, .void)) = some args := by
    rw [hnonva]; exact coerceCallArgs_of_valHasCTy m htyped.1 hparamKind htyped.2
  let allowed := Contract.freshErrno view m
  let F := frameOutside m allowed
  have hH : Holds m PMem.empty F := holds_frameOutside (fun _ _ hb => by cases hb)
  have hGSub : PMem.Sub G F := sub_frameOutside (fun b blk hb => by
    obtain ⟨hmb, hne⟩ := hG_ok b blk hb
    exact ⟨hmb, by simp [allowed, Contract.freshErrno, hmb, hne]⟩)
  have hd := stepDet_of_callState (cfg := strictPointerConfig) hproto hcs
  obtain ⟨hsafe_r, hres_r⟩ := tableValid_adequacy
    (cfg := strictPointerConfig)
    (ext := restrictExtErrnoGlobal ext loaderExtSyms view.errnoBlock)
    (G := G) (Γ := Γ1) (f := fnName) (S := S)
    reserved hundefR hΓR (by simp [Γ1]) hd rfl hco hSpre hSro hH hGSub hret
  have hExtInv := runtime_loaderExt_inv (eBlk := view.errnoBlock) hRT
  have hstar_lift : ∀ s, Star (Step prog strictPointerConfig ext) s0 s →
      Star (Step prog strictPointerConfig (restrictExtErrnoGlobal ext loaderExtSyms view.errnoBlock)) s0 s ∧
      (∀ ret m' os', s = .returned ret m' os' → os'.errnoBlk = view.errnoBlock ∧ GlobalAt view.errnoBlock m') := by
    intro s hstar
    obtain ⟨hr, hos, hgl⟩ := star_restrictExtErrnoGlobal_of_safe hExtInv hsafe_r
      (by unfold callState at hcs; rw [hproto] at hcs; simp only [bind, Option.bind, pure, Pure.pure] at hcs
          cases hrev : args.reverse <;> rw [hrev] at hcs <;>
          · simp only [Option.some.injEq] at hcs; subst s0; intro _ h; cases h; exact herrno)
      (by unfold callState at hcs; rw [hproto] at hcs; simp only [bind, Option.bind, pure, Pure.pure] at hcs
          cases hrev : args.reverse <;> rw [hrev] at hcs <;>
          · simp only [Option.some.injEq] at hcs; subst s0; intro _ h; cases h; exact hgl_e)
      hstar
    exact ⟨hr, fun _ _ _ heq => by subst heq; exact ⟨hos _ rfl, hgl _ rfl⟩⟩
  refine ⟨fun s' hstar => hsafe_r s' (hstar_lift s' hstar).1,
    fun ret m' os' hstar => ?_⟩
  obtain ⟨hstar_r, hret_osgl⟩ := hstar_lift (.returned ret m' os') hstar
  obtain ⟨hos', hgl'⟩ := hret_osgl ret m' os' rfl
  have hretPost := hres_r ret m' os' hstar_r
  have hpreex : ∀ b, (m.blocks b).isSome → b ≠ view.errnoBlock → m'.blocks b = m.blocks b := by
    intro b hsome hne
    obtain ⟨_, h', _, hH', _⟩ := hretPost
    exact holds_frameOutside_preexisting hH' b hsome (by
      obtain ⟨blk, hmb⟩ := Option.isSome_iff_exists.mp hsome
      simp [Contract.freshErrno, hmb, hne])
  refine ⟨hos', hgl', hretPost, ?_, ?_⟩
  · intro b hsome hnot
    exact hpreex b hsome (fun heq => hnot (.inr heq))
  · intro b _ hnone _ hnot
    exact absurd (.inl (by simp [hnone])) hnot

private theorem frameOutside_freshErrno_noGlobal' {m : Mem} {view : Contract.ApiView} :
    Libpsl.PslSafety.NoGlobalAt (some view.errnoBlock) (frameOutside m (Contract.freshErrno view m)) := by
  intro blk hb
  unfold frameOutside at hb
  split at hb
  · cases hb
  · rename_i hnot
    exact absurd (Or.inr rfl) hnot

theorem castVal_ctxPtr_self (m : Mem) (v : Val)
    (hv : v = .null ∨ ∃ b, v = .ptr b 0) :
    castVal m (.ptr (.typedef "psl_ctx_t" (.structTy "psl_ctx_st"))) v = some v := by
  rcases hv with rfl | ⟨b, rfl⟩ <;> simp [castVal, CTy.isVoid, CTy.unqual, CTy.intKind?]

/-! ## 5. Exported Operational Adequacy Theorems for `psl_load_fp`, `psl_load_file`, `psl_latest` -/

/-- Full operational adequacy of `psl_load_fp` under `RuntimeContracts` with true post-state `m'`
validity (`ret = .null ∨ Contract.loadedContextValid prog.tags m' ret`), `FramePreserved`,
and `EntryLabelsDisjoint`. -/
theorem psl_load_fp_runtime_safe {gb sb lb : Nat → UInt64} {eb : UInt64}
    {prog : Prog} {gEnv : Env} {m0 m : Mem} {os0 os : OSState}
    {ext : ExtHandler} {isOpen : Stdio.OpenStream}
    {view : Libpsl.Contract.ApiView} {args : List Val} {s0 : RunState}
    (init : initProg Libpsl.allFiles gb sb lb eb = some (prog, gEnv, m0, os0))
    (hRT : RuntimeContracts prog strictPointerConfig ext isOpen)
    (hview : ApiViewBound prog m0 os0 isOpen view)
    (hkept : ApiGlobalsKept prog m0 m)
    (hgl_e : GlobalAt view.errnoBlock m)
    (herrno : os.errnoBlk = view.errnoBlock)
    (hpre : psl_load_fp_contract.pre prog.tags (fun _ => False) view m args)
    (htyped : ArgsWellTyped psl_load_fp_contract.paramTys args)
    (hcs : callState prog gEnv m os "psl_load_fp" args = some s0) :
    Safe prog strictPointerConfig ext s0 ∧
    ∀ ret m' os', Star (Step prog strictPointerConfig ext) s0 (.returned ret m' os') →
      os'.errnoBlk = view.errnoBlock ∧
      (ret = .null ∨ (Contract.loadedContextValid prog.tags m' ret ∧
        EntryLabelsDisjoint prog.tags m' ret view.errnoBlock)) ∧
      FramePreserved m m' (psl_load_fp_contract.modSet prog.tags (fun _ => False) view m args) := by
  obtain ⟨bBuiltin, G, _, hBuiltG, hG_ok, hGlL, hGlLS, hGlP, hFt, hDf, hFn⟩ :=
    init_all_loader_globals init hview hkept
  have hBuiltLk : prog.globalEnv.lookup "builtin_psl" = some (bBuiltin, Libpsl.PslSafety.builtinTy) := by
    have hst := Libpsl.Proof.initialized_static_env_empty init (name := "psl_builtin")
    have := hGlP.builtin "psl_builtin" (by simp [Libpsl.PslSafety.builtinUsers])
    rwa [hst, List.nil_append] at this
  have hpt := VCGen.Call.initProg_progOfTUs init
  have hlen := htyped.1
  rcases args with _ | ⟨fpv, _ | _⟩ <;>
    try (simp [psl_load_fp_contract, pslTU_fn_psl_load_fp] at hlen)
  have hpre' : fpv = .null ∨ Contract.streamValid view m fpv := by
    simpa [psl_load_fp_contract] using hpre
  let F := frameOutside m (Contract.freshErrno view m)
  have hGex : ∃ g : Option BlockId,
      (Libpsl.PslSafety.pslLoadFpSpec isOpen (some view.errnoBlock) prog.tags).pre g [fpv] PMem.empty ∧
      (Libpsl.PslSafety.pslLoadFpSpec isOpen (some view.errnoBlock) prog.tags).ro g [fpv] F := by
    rcases hpre' with rfl | ⟨bFp, rfl, hopen⟩
    · exact ⟨none, ⟨rfl, rfl⟩, trivial⟩
    · obtain ⟨_, _, _, _, _, _, _, _, _, hopenEq, _⟩ := hview
      have hopenIs : isOpen m bFp := hopenEq ▸ hopen
      obtain ⟨blk, hmb, hkindFp⟩ := hRT.stdio.tokenLive m bFp hopenIs
      have hne : bFp ≠ view.errnoBlock := by
        intro hEq; subst hEq
        obtain ⟨eblk, hme, hke⟩ := hgl_e
        rw [hmb] at hme; cases hme; rw [hkindFp] at hke; cases hke
      have hFb : F bFp = some blk := by
        dsimp only [F]
        rw [frameOutside_of_not_allowed (by simp [Contract.freshErrno, hmb, hne]), hmb]
      have hopen' : isOpen (memOfBlock bFp blk) bFp :=
        (hRT.stdio.tokenFrame (by rw [hmb, memOfBlock_blocks])).mp hopenIs
      exact ⟨some bFp, ⟨rfl, rfl⟩, ⟨blk, hFb, hopen'⟩, frameOutside_freshErrno_noGlobal'⟩
  obtain ⟨g, hSpre, hSro⟩ := hGex
  obtain ⟨hsafe, hres⟩ := loader_runtime_adequacy init hRT hG_ok
    (fun obs Q hnr => (loader_all_fnValid init hRT hnr hBuiltG hBuiltLk hGlL hGlLS hGlP hFt hDf hFn).1)
    (by rw [hpt.2.2.1]; rfl) rfl
    (by simp [Libpsl.PslSafety.pslLoadFpSpec, Libpsl.PslSafety.fileP, CTy.unqual])
    herrno hgl_e htyped hcs g hSpre hSro
    (fun rv _ m' hpost => .inr ⟨rv, castVal_ctxPtr_self m' rv (by
      rcases hpost with ⟨rfl, _⟩ | ⟨cb, rfl, _⟩
      · exact .inl rfl
      · exact .inr ⟨cb, rfl⟩)⟩)
  refine ⟨hsafe, fun ret m' os' hstar => ?_⟩
  obtain ⟨hos', hgl', ⟨rv, h', hpost, hH', hcast⟩, hframe⟩ := hres ret m' os' hstar
  have hframe' : FramePreserved m m' (psl_load_fp_contract.modSet prog.tags (fun _ => False) view m [fpv]) := by
    refine ⟨fun b hs hnot => hframe.1 b hs (fun hfr => hnot (.inl hfr)),
            fun b blk hnone hsome hnot => hframe.2 b blk hnone hsome (fun hfr => hnot (.inl hfr))⟩
  dsimp only [Libpsl.PslSafety.pslLoadFpSpec, CTy.isVoid, Bool.false_eq_true, ↓reduceIte] at hcast
  rcases hpost with ⟨rfl, _⟩ | ⟨cb, rfl, hctxList⟩
  · rw [castVal_ctxPtr_self m' .null (.inl rfl)] at hcast; cases hcast
    exact ⟨hos', .inl rfl, hframe'⟩
  · rw [castVal_ctxPtr_self m' (.ptr cb 0) (.inr ⟨cb, rfl⟩)] at hcast; cases hcast
    have hctx : Libpsl.PslSafety.OwnedLoadedCtx prog.tags cb h' := by simpa [sepList, sep_emp_right] using hctxList
    have hfl : HasLayout prog.tags (.structTy "psl_ctx_st") Libpsl.PslSafety.ctxL := by
      rw [hpt.1]; exact hasLayout_of_tags 4 rfl ⟨_, rfl⟩ rfl
    have hszC : sizeofTy prog.tags Contract.ctxTy = 40 := by rw [hpt.1]; exact allFiles_ctxTy_size
    have halC : alignofTy prog.tags Contract.ctxTy = 8 := by rw [hpt.1]; exact allFiles_ctxTy_align
    have hm' : ∀ b blk, h' b = some blk → m'.blocks b = some blk := fun b blk hb => hH'.2 b blk (.inl hb)
    exact ⟨hos', .inr ⟨hctx.toContractLoadedContextValid hfl hszC halC hm',
      ownedLoadedCtx_to_entryLabelsDisjoint hfl hctx hm' hgl'⟩, hframe'⟩

/-- Full `ApiCallSafeAt` for `psl_load_fp` under `RuntimeContracts` and `GlobalAt view.errnoBlock m`. -/
theorem psl_load_fp_api_safe {gb sb lb : Nat → UInt64} {eb : UInt64}
    {prog : Prog} {gEnv : Env} {m0 m : Mem} {os0 : OSState}
    {ext : ExtHandler} {isOpen : Stdio.OpenStream}
    {view : Libpsl.Contract.ApiView}
    (init : initProg Libpsl.allFiles gb sb lb eb = some (prog, gEnv, m0, os0))
    (hRT : RuntimeContracts prog strictPointerConfig ext isOpen)
    (hview : ApiViewBound prog m0 os0 isOpen view)
    (hkept : ApiGlobalsKept prog m0 m)
    (hgl_e : GlobalAt view.errnoBlock m) :
    ApiCallSafeAt prog gEnv ext view m psl_load_fp_contract := by
  intro os args s0 herrno hpre htyped hcs
  obtain ⟨hsafe, hres⟩ := psl_load_fp_runtime_safe init hRT hview hkept hgl_e herrno hpre htyped hcs
  refine ⟨hsafe, fun ret m' os' hstar => ?_⟩
  obtain ⟨hos', hret, hframe⟩ := hres ret m' os' hstar
  refine ⟨hos', ?_, hframe⟩
  have hlen := htyped.1
  rcases args with _ | ⟨fpv, _ | _⟩ <;>
    try (simp [psl_load_fp_contract, pslTU_fn_psl_load_fp] at hlen)
  simp only [psl_load_fp_contract]
  exact ⟨hret.imp id (fun h => .inr h.1), trivial⟩

/-- Full operational adequacy of `psl_load_file` under `RuntimeContracts` with true post-state `m'`
validity (`ret = .null ∨ Contract.loadedContextValid prog.tags m' ret`), `FramePreserved`,
and `EntryLabelsDisjoint`. -/
theorem psl_load_file_runtime_safe {gb sb lb : Nat → UInt64} {eb : UInt64}
    {prog : Prog} {gEnv : Env} {m0 m : Mem} {os0 os : OSState}
    {ext : ExtHandler} {isOpen : Stdio.OpenStream}
    {view : Libpsl.Contract.ApiView} {args : List Val} {s0 : RunState}
    (init : initProg Libpsl.allFiles gb sb lb eb = some (prog, gEnv, m0, os0))
    (hRT : RuntimeContracts prog strictPointerConfig ext isOpen)
    (hview : ApiViewBound prog m0 os0 isOpen view)
    (hkept : ApiGlobalsKept prog m0 m)
    (hgl_e : GlobalAt view.errnoBlock m)
    (herrno : os.errnoBlk = view.errnoBlock)
    (hpre : psl_load_file_contract.pre prog.tags (fun _ => False) view m args)
    (htyped : ArgsWellTyped psl_load_file_contract.paramTys args)
    (hcs : callState prog gEnv m os "psl_load_file" args = some s0)
    (hfnameNe : ∀ b o, args[0]? = some (.ptr b o) → b ≠ view.errnoBlock) :
    Safe prog strictPointerConfig ext s0 ∧
    ∀ ret m' os', Star (Step prog strictPointerConfig ext) s0 (.returned ret m' os') →
      os'.errnoBlk = view.errnoBlock ∧
      (ret = .null ∨ (Contract.loadedContextValid prog.tags m' ret ∧
        EntryLabelsDisjoint prog.tags m' ret view.errnoBlock)) ∧
      FramePreserved m m' (psl_load_file_contract.modSet prog.tags (fun _ => False) view m args) := by
  obtain ⟨bBuiltin, G, _, hBuiltG, hG_ok, hGlL, hGlLS, hGlP, hFt, hDf, hFn⟩ :=
    init_all_loader_globals init hview hkept
  have hBuiltLk : prog.globalEnv.lookup "builtin_psl" = some (bBuiltin, Libpsl.PslSafety.builtinTy) := by
    have hst := Libpsl.Proof.initialized_static_env_empty init (name := "psl_builtin")
    have := hGlP.builtin "psl_builtin" (by simp [Libpsl.PslSafety.builtinUsers])
    rwa [hst, List.nil_append] at this
  have hpt := VCGen.Call.initProg_progOfTUs init
  have hlen := htyped.1
  rcases args with _ | ⟨fnv, _ | _⟩ <;>
    try (simp [psl_load_file_contract, pslTU_fn_psl_load_file] at hlen)
  have hpre' : fnv = .null ∨ C99.Spec.CString m fnv := by
    simpa [psl_load_file_contract] using hpre
  let F := frameOutside m (Contract.freshErrno view m)
  have hGex : ∃ g : Option StrG,
      (Libpsl.PslSafety.pslLoadFileSpec (some view.errnoBlock) prog.tags).pre g [fnv] PMem.empty ∧
      (Libpsl.PslSafety.pslLoadFileSpec (some view.errnoBlock) prog.tags).ro g [fnv] F := by
    rcases hpre' with rfl | hcsFn
    · exact ⟨none, ⟨rfl, rfl⟩, trivial⟩
    · obtain ⟨fb, fo, fn, rfl, hsl⟩ := hcsFn
      have hmb : ∃ blk, m.blocks fb = some blk := by
        unfold Mem.strlenAt at hsl
        cases h : m.blocks fb with
        | none => simp [h] at hsl
        | some blk => exact ⟨blk, rfl⟩
      obtain ⟨blk, hmb⟩ := hmb
      have hne := hfnameNe fb fo rfl
      have hFb : F fb = some blk := by
        dsimp only [F]
        rw [frameOutside_of_not_allowed (by simp [Contract.freshErrno, hmb, hne]), hmb]
      obtain ⟨sn, hfstr, _⟩ := fstr_of_cString hmb hFb ⟨fb, fo, fn, rfl, hsl⟩
      exact ⟨some ⟨fb, fo.toInt, sn⟩, ⟨by dsimp only; rw [int64_ofInt_toInt_self], rfl⟩,
        hfstr, frameOutside_freshErrno_noGlobal'⟩
  obtain ⟨g, hSpre, hSro⟩ := hGex
  obtain ⟨hsafe, hres⟩ := loader_runtime_adequacy init hRT hG_ok
    (fun obs Q hnr => (loader_all_fnValid init hRT hnr hBuiltG hBuiltLk hGlL hGlLS hGlP hFt hDf hFn).2.1)
    (by rw [hpt.2.2.1]; rfl) rfl
    (by simp [Libpsl.PslSafety.pslLoadFileSpec, Libpsl.PslSafety.strP, CTy.unqual])
    herrno hgl_e htyped hcs g hSpre hSro
    (fun rv _ m' hpost => .inr ⟨rv, castVal_ctxPtr_self m' rv (by
      rcases hpost with ⟨rfl, _⟩ | ⟨cb, rfl, _⟩
      · exact .inl rfl
      · exact .inr ⟨cb, rfl⟩)⟩)
  refine ⟨hsafe, fun ret m' os' hstar => ?_⟩
  obtain ⟨hos', hgl', ⟨rv, h', hpost, hH', hcast⟩, hframe⟩ := hres ret m' os' hstar
  dsimp only [Libpsl.PslSafety.pslLoadFileSpec, CTy.isVoid, Bool.false_eq_true, ↓reduceIte] at hcast
  rcases hpost with ⟨rfl, _⟩ | ⟨cb, rfl, hctxList⟩
  · rw [castVal_ctxPtr_self m' .null (.inl rfl)] at hcast; cases hcast
    exact ⟨hos', .inl rfl, by simpa [psl_load_file_contract] using hframe⟩
  · rw [castVal_ctxPtr_self m' (.ptr cb 0) (.inr ⟨cb, rfl⟩)] at hcast; cases hcast
    have hctx : Libpsl.PslSafety.OwnedLoadedCtx prog.tags cb h' := by simpa [sepList, sep_emp_right] using hctxList
    have hfl : HasLayout prog.tags (.structTy "psl_ctx_st") Libpsl.PslSafety.ctxL := by
      rw [hpt.1]; exact hasLayout_of_tags 4 rfl ⟨_, rfl⟩ rfl
    have hszC : sizeofTy prog.tags Contract.ctxTy = 40 := by rw [hpt.1]; exact allFiles_ctxTy_size
    have halC : alignofTy prog.tags Contract.ctxTy = 8 := by rw [hpt.1]; exact allFiles_ctxTy_align
    have hm' : ∀ b blk, h' b = some blk → m'.blocks b = some blk := fun b blk hb => hH'.2 b blk (.inl hb)
    exact ⟨hos', .inr ⟨hctx.toContractLoadedContextValid hfl hszC halC hm',
      ownedLoadedCtx_to_entryLabelsDisjoint hfl hctx hm' hgl'⟩,
      by simpa [psl_load_file_contract] using hframe⟩

/-- Full operational adequacy of `psl_latest` under `RuntimeContracts` with true post-state `m'`
validity (`Contract.contextValid prog.tags view m' ret`), `FramePreserved`, `VectorCountBounded`,
and `EntryLabelsDisjoint`. -/
theorem psl_latest_runtime_safe {gb sb lb : Nat → UInt64} {eb : UInt64}
    {prog : Prog} {gEnv : Env} {m0 m : Mem} {os0 os : OSState}
    {ext : ExtHandler} {isOpen : Stdio.OpenStream}
    {view : Libpsl.Contract.ApiView} {args : List Val} {s0 : RunState}
    (init : initProg Libpsl.allFiles gb sb lb eb = some (prog, gEnv, m0, os0))
    (hRT : RuntimeContracts prog strictPointerConfig ext isOpen)
    (hview : ApiViewBound prog m0 os0 isOpen view)
    (hkept : ApiGlobalsKept prog m0 m)
    (hgl_e : GlobalAt view.errnoBlock m)
    (herrno : os.errnoBlk = view.errnoBlock)
    (hpre : psl_latest_contract.pre prog.tags (fun _ => False) view m args)
    (htyped : ArgsWellTyped psl_latest_contract.paramTys args)
    (hcs : callState prog gEnv m os "psl_latest" args = some s0)
    (hfnameNe : ∀ b o, args[0]? = some (.ptr b o) → b ≠ view.errnoBlock) :
    Safe prog strictPointerConfig ext s0 ∧
    ∀ ret m' os', Star (Step prog strictPointerConfig ext) s0 (.returned ret m' os') →
      os'.errnoBlk = view.errnoBlock ∧
      Contract.contextValid prog.tags view m' ret ∧
      FramePreserved m m' (psl_latest_contract.modSet prog.tags (fun _ => False) view m args) := by
  obtain ⟨bBuiltin, G, hviewBuilt, hBuiltG, hG_ok, hGlL, hGlLS, hGlP, hFt, hDf, hFn⟩ :=
    init_all_loader_globals init hview hkept
  have hBuiltLk : prog.globalEnv.lookup "builtin_psl" = some (bBuiltin, Libpsl.PslSafety.builtinTy) := by
    have hst := Libpsl.Proof.initialized_static_env_empty init (name := "psl_builtin")
    have := hGlP.builtin "psl_builtin" (by simp [Libpsl.PslSafety.builtinUsers])
    rwa [hst, List.nil_append] at this
  have hpt := VCGen.Call.initProg_progOfTUs init
  have hlen := htyped.1
  rcases args with _ | ⟨fnv, _ | _⟩ <;>
    try (simp [psl_latest_contract, pslTU_fn_psl_latest] at hlen)
  have hpre' : fnv = .null ∨ C99.Spec.CString m fnv := by
    simpa [psl_latest_contract] using hpre
  let F := frameOutside m (Contract.freshErrno view m)
  have hGex : ∃ g : Option StrG,
      (Libpsl.PslSafety.pslLatestSpec (some view.errnoBlock) bBuiltin prog.tags).pre g [fnv] PMem.empty ∧
      (Libpsl.PslSafety.pslLatestSpec (some view.errnoBlock) bBuiltin prog.tags).ro g [fnv] F := by
    rcases hpre' with rfl | hcsFn
    · exact ⟨none, ⟨rfl, rfl⟩, frameOutside_freshErrno_noGlobal', trivial⟩
    · obtain ⟨fb, fo, fn, rfl, hsl⟩ := hcsFn
      have hmb : ∃ blk, m.blocks fb = some blk := by
        unfold Mem.strlenAt at hsl
        cases h : m.blocks fb with
        | none => simp [h] at hsl
        | some blk => exact ⟨blk, rfl⟩
      obtain ⟨blk, hmb⟩ := hmb
      have hne := hfnameNe fb fo rfl
      have hFb : F fb = some blk := by
        dsimp only [F]
        rw [frameOutside_of_not_allowed (by simp [Contract.freshErrno, hmb, hne]), hmb]
      obtain ⟨sn, hfstr, _⟩ := fstr_of_cString hmb hFb ⟨fb, fo, fn, rfl, hsl⟩
      exact ⟨some ⟨fb, fo.toInt, sn⟩, ⟨by dsimp only; rw [int64_ofInt_toInt_self], rfl⟩,
        frameOutside_freshErrno_noGlobal', hfstr⟩
  obtain ⟨g, hSpre, hSro⟩ := hGex
  obtain ⟨hsafe, hres⟩ := loader_runtime_adequacy init hRT hG_ok
    (fun obs Q hnr => (loader_all_fnValid init hRT hnr hBuiltG hBuiltLk hGlL hGlLS hGlP hFt hDf hFn).2.2)
    (by rw [hpt.2.2.1]; rfl) rfl
    (by simp [Libpsl.PslSafety.pslLatestSpec, Libpsl.PslSafety.strP, CTy.unqual])
    herrno hgl_e htyped hcs g hSpre hSro
    (fun rv _ m' hpost => .inr ⟨rv, castVal_ctxPtr_self m' rv (by
      rcases hpost with ⟨rfl, _⟩ | ⟨cb, rfl, _⟩
      · exact .inr ⟨bBuiltin, rfl⟩
      · exact .inr ⟨cb, rfl⟩)⟩)
  refine ⟨hsafe, fun ret m' os' hstar => ?_⟩
  obtain ⟨hos', _, ⟨rv, h', hpost, hH', hcast⟩, hframe⟩ := hres ret m' os' hstar
  dsimp only [Libpsl.PslSafety.pslLatestSpec, CTy.isVoid, Bool.false_eq_true, ↓reduceIte] at hcast
  rcases hpost with ⟨rfl, _⟩ | ⟨cb, rfl, hctxList⟩
  · rw [castVal_ctxPtr_self m' (.ptr bBuiltin 0) (.inr ⟨bBuiltin, rfl⟩)] at hcast; cases hcast
    exact ⟨hos', .inl ⟨bBuiltin, rfl, (hviewBuilt bBuiltin).mpr rfl⟩,
      by simpa [psl_latest_contract] using hframe⟩
  · rw [castVal_ctxPtr_self m' (.ptr cb 0) (.inr ⟨cb, rfl⟩)] at hcast; cases hcast
    have hctx : Libpsl.PslSafety.OwnedLoadedCtx prog.tags cb h' := by simpa [sepList, sep_emp_right] using hctxList
    have hfl : HasLayout prog.tags (.structTy "psl_ctx_st") Libpsl.PslSafety.ctxL := by
      rw [hpt.1]; exact hasLayout_of_tags 4 rfl ⟨_, rfl⟩ rfl
    have hszC : sizeofTy prog.tags Contract.ctxTy = 40 := by rw [hpt.1]; exact allFiles_ctxTy_size
    have halC : alignofTy prog.tags Contract.ctxTy = 8 := by rw [hpt.1]; exact allFiles_ctxTy_align
    have hm' : ∀ b blk, h' b = some blk → m'.blocks b = some blk := fun b blk hb => hH'.2 b blk (.inl hb)
    exact ⟨hos', .inr (hctx.toContractLoadedContextValid hfl hszC halC hm'),
      by simpa [psl_latest_contract] using hframe⟩

end Libpsl.Proof.Psl
