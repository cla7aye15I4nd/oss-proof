import Libpsl.Proof.Psl.Sep.LoaderFp

/-!
# `psl.c`: `insert_file` and `psl_latest` (`Libpsl.Proof.Psl.Sep.LatestApi`)

Memory-safety proofs for:
- `insert_file`: calls `stat(fname, &st)` into a stack `struct stat`, compares `st.st_mtim.tv_sec`
  with global `_psl_file_time`, and performs insertion sort into `psl_fname[0..n]` /
  `psl_mtime[0..n]` (`n < 3`).
- `psl_latest`: inserts `fname`, `_psl_dist_filename`, and `_psl_filename`, tries
  `psl_load_file(psl_fname[it])` in descending mtime order, and falls back to `psl_builtin()`.
-/

namespace Libpsl.PslSafety

open C99 Machine C99.Sem C99.Proof C99.Logic Libpsl.Psl Libpsl.External

/-! ## 1. `struct stat` Stack Allocation, Popping, and `st.st_mtim.tv_sec` Stepping -/

theorem isBlock_statBufL {b : BlockId} {sec? : Option (BitVec 64)} :
    IsBlock b (statBufL b sec?) := fun _ ⟨blk, h, _⟩ => ⟨blk, h⟩

theorem PopSlots.cons_statBufL {tags : TypeEnv} {b : BlockId} {bs : List BlockId}
    {sec? : Option (BitVec 64)} {atoms atoms' : List HProp} {i : Nat}
    (hi : nth? atoms i = some (statBufL b sec?))
    (h : PopSlots tags bs (removeAt atoms i) atoms') :
    PopSlots tags (b :: bs) atoms atoms' :=
  ⟨i, _, hi, isBlock_statBufL, h⟩

/-- Allocate an uninitialized stack `struct stat` directly as `statBufL m.nextBlock none`. -/
theorem SafeN.decl_statBufL {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler}
    {n : Nat} {s : RunState} {d : VarDecl} {rest : List VarDecl}
    {atoms : List HProp} {F : PMem}
    {env : Env} {blks : List BlockId} {m : Mem} {os : OSState} {k : Cont}
    (hd : stepDet prog cfg s = some (.allocLocal d none rest env blks m os k))
    (hty : d.ty = .structTy "stat")
    (hsz : sizeofTy prog.tags (.structTy "stat") = 144)
    (hal : alignofTy prog.tags (.structTy "stat") = 8)
    (hS : St m atoms F)
    (hk : ∀ m1, St m1 (statBufL m.nextBlock none :: atoms) F →
      SafeN prog cfg ext n
        (.running (.stmt (.decls rest)) ((d.name, m.nextBlock, d.ty) :: env)
          (m.nextBlock :: blks) m1 os k)) :
    SafeN prog cfg ext n s := by
  have hszLt : max 1 (sizeofTy prog.tags d.ty) < ptrDiffLimit := by
    rw [hty, hsz]; decide
  have halPos : 0 < max 1 (alignofTy prog.tags d.ty) := by
    rw [hty, hal]; decide
  refine SafeN.of_localDecl_none hd hszLt halPos ?_
  intro base bid m1 hba halloc
  have h1 : bid = m.nextBlock := (congrArg Prod.fst halloc).symm
  have h2 : m1 = (m.alloc (max 1 (sizeofTy prog.tags d.ty)) (max 1 (alignofTy prog.tags d.ty))
      .rw .stack base (fun _ => .undef) hszLt halPos hba).2 := (congrArg Prod.snd halloc).symm
  subst h1 h2
  obtain ⟨h, hl, hH⟩ := hS
  obtain ⟨hH', hdisj⟩ := hH.add_fresh (m.fresh _ (Nat.le_refl _))
    (fun x hx => alloc_blocks_ne m _ _ _ _ _ _ hszLt halPos hba hx)
    (alloc_blocks_eq m _ _ _ _ _ _ hszLt halPos hba)
  exact hk _ (St.of_cons
    (⟨_, rfl, rfl, rfl, by dsimp only; rw [hty, hsz]; rfl, by dsimp only; rw [hty, hal]; rfl,
      fun _ hnone => by cases hnone⟩ : statBufL m.nextBlock none _) hl hdisj hH')

/-- Step `st.st_mtim.tv_sec` (two member accesses from lval `(b, 0, struct stat)`) reading
`sec` from `statBufL b (some sec)`. -/
theorem SafeN.statBufL_read_tv_sec {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler}
    {n : Nat} {b : BlockId} {sec : BitVec 64} {i : Nat} {atoms : List HProp} {F : PMem}
    {fs : List ExprFrame} {ctx : ExprCtx} {mods : ModSet} {env : Env} {blks : List BlockId}
    {m : Mem} {os : OSState} {kc : Cont}
    (hS : St m atoms F) (hi : nth? atoms i = some (statBufL b (some sec)))
    (hflM : fieldLayout? prog.tags (.structTy "stat") "st_mtim" = some (88, .structTy "timespec"))
    (hflS : fieldLayout? prog.tags (.structTy "timespec") "tv_sec" = some (0, tvSecTy))
    (hmods : mods.conflicts b (Int64.ofInt 88) (sizeofTy prog.tags tvSecTy) = false)
    (hk : SafeN prog cfg ext n
      (.running (.expr (.ret (.rval (.int .i64 sec) (.int .i64)) fs) ctx mods) env blks m os kc)) :
    SafeN prog cfg ext n
      (.running (.expr (.ret (.lval b 0 (.structTy "stat"))
        (.memberF .lval "st_mtim" :: .memberF .rval "tv_sec" :: fs)) ctx mods)
        env blks m os kc) := by
  obtain ⟨_, _, ⟨blk, rfl, _, _, _, _, hrd⟩, _, _, hH⟩ := hS.focus hi
  have hbm : m.blocks b = some blk := hH.block (PMem.union_some.mpr (.inl (PMem.single_self _ _)))
  have h1 : stepExprPure prog cfg env m mods
      (.ret (.lval b 0 (.structTy "stat")) (.memberF .lval "st_mtim" :: .memberF .rval "tv_sec" :: fs)) =
      some (.ret (.lval b (Int64.ofInt 88) (.structTy "timespec")) (.memberF .rval "tv_sec" :: fs), m, mods) := by
    unfold stepExprPure
    simp only [hflM, Int64.toInt_zero, Int.zero_add, readPlace, bind, Option.bind, pure, Pure.pure]
    rfl
  refine SafeN.of_exprPure h1 ?_
  have h88 : (Int64.ofInt 88).toInt + (0 : Nat) = 88 := by decide
  have h2 : stepExprPure prog cfg env m mods
      (.ret (.lval b (Int64.ofInt 88) (.structTy "timespec")) (.memberF .rval "tv_sec" :: fs)) =
      some (.ret (.rval (.int .i64 sec) (.int .i64)) fs, m, mods) := by
    unfold stepExprPure
    simp only [hflS, h88, readPlace, CTy.unqual, CTy.decay, hmods, Bool.not_false, guard_true,
      hrd sec rfl prog.tags m hbm, Option.map_some, bind, Option.bind, pure, Pure.pure]
  exact SafeN.of_exprPure h2 hk

private theorem send_back {m : Mem} {A : HProp} {atoms : List HProp} {F : PMem}
    (hS : St m (A :: atoms) F) : St m (atoms ++ [A]) F := by
  obtain ⟨h, ⟨h1, h2, hd, rfl, hA, hl⟩, hH⟩ := hS
  have hl' : sepList (atoms ++ [A]) (PMem.union h2 h1) :=
    sepList_append_iff.mpr ⟨h2, h1, hd.symm, rfl, hl, by simpa [sepList, sep_emp_right] using hA⟩
  rw [PMem.union_comm hd] at hH
  exact ⟨PMem.union h2 h1, hl', hH⟩

private theorem add_emp {m : Mem} {atoms : List HProp} {F : PMem}
    (hS : St m atoms F) : St m (emp :: atoms) F := by
  obtain ⟨hAll, hlAll, hHAll⟩ := hS
  exact ⟨hAll, ⟨PMem.empty, hAll, PMem.disj_empty_left _, (PMem.union_empty_left _).symm, rfl, hlAll⟩, hHAll⟩

private theorem body_exit_i32 {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler}
    {S : FnSpec} {g : S.ghost} {args : List Val} {F : PMem} {n : Nat}
    {env : Env} {blks : List BlockId} {fs : List ExprFrame} {ctx : ExprCtx}
    {k : Cont} {m' : Mem} {os' : OSState} {atoms : List HProp}
    {x : BitVec 32}
    (hk : ∀ rv m' os' h', S.post g args rv h' → Holds m' h' F →
      SafeN prog cfg ext n (.running (.expr (.ret (.rval rv S.retTy) fs) ctx []) env blks m' os' k))
    (hrt : S.retTy = .int .i32)
    (hS : St m' atoms F)
    (hpost : ∀ h, sepList atoms h → S.post g args (.int .i32 x) h) :
    SafeN prog cfg ext n
      (.running (.expr (.ret (.rval (ofIntCast .i32 (if IntKind.i32.signed = true then @BitVec.toInt IntKind.i32.bits x else (@BitVec.toNat IntKind.i32.bits x : Int))) (.int .i32)) fs) ctx []) env blks m' os' k) := by
  have heq : ofIntCast .i32 (if IntKind.i32.signed = true then @BitVec.toInt IntKind.i32.bits x else (@BitVec.toNat IntKind.i32.bits x : Int)) = .int .i32 x := by
    simp only [IntKind.signed, ↓reduceIte, ofIntCast]
    exact congrArg (Val.int .i32) BitVec.ofInt_toInt
  rw [heq, ← hrt]
  exact body_exit hk hS hpost

private theorem castVal_i32_ofInt (m : Mem) (z : Int) :
    castVal m (.int .i32) (.int .i32 (BitVec.ofInt 32 z)) = some (.int .i32 (BitVec.ofInt 32 z)) := by
  simp only [castVal, CTy.unqual, CTy.isVoid, CTy.intKind?, IntKind.signed,
    Bool.false_eq_true, ↓reduceIte, ofIntCast]
  exact congrArg (fun bv => some (Val.int .i32 bv)) BitVec.ofInt_toInt

private theorem castVal_ptr_self (m : Mem) (t : CTy) (b : BlockId) (o : Int64) :
    castVal m (.ptr t) (.ptr b o) = some (.ptr b o) := rfl

/-! ## 2. `insert_file` Specification & Body Proof -/

/-- Valid entries in `psl_fname[0..cnt]` and `psl_mtime[0..cnt]`: every `i < cnt` holds a
`FStr` pointer in `F` and a concrete `time_t` (`i64`) timestamp. -/
def ValidFileSlots (F : PMem) (cnt : Nat)
    (fnVals mtVals : Nat → Option Val) : Prop :=
  (∀ i, i < cnt → ∃ fb fo fn, fnVals i = some (.ptr fb (Int64.ofInt fo)) ∧ FStr F fb fo fn) ∧
  (∀ i, i < cnt → ∃ t : BitVec 64, mtVals i = some (.int .i64 t))

structure InsertFileG where
  fname? : Option StrG
  bFn : BlockId
  fnVals : Nat → Option Val
  bMt : BlockId
  mtVals : Nat → Option Val
  cnt : Nat

def insertFileSpec (eBlk? : Option BlockId) (tags : TypeEnv) : FnSpec where
  paramTys := [strP, .ptr strP, .ptr timeT, .int .i32]
  retTy := .int .i32
  ghost := InsertFileG
  pre := fun g args h =>
    args = [match g.fname? with | none => .null | some sg => .ptr sg.b (Int64.ofInt sg.o),
            .ptr g.bFn 0, .ptr g.bMt 0, .int .i32 (BitVec.ofInt 32 (g.cnt : Int))] ∧
    g.cnt < 3 ∧
    sepList [arr tags .stack g.bFn strP 3 g.fnVals,
             arr tags .stack g.bMt timeT 3 g.mtVals] h
  ro := fun g _ F =>
    ValidFileSlots F g.cnt g.fnVals g.mtVals ∧
    NoGlobalAt eBlk? F ∧
    match g.fname? with
    | none => True
    | some sg => FStr F sg.b sg.o sg.n
  post := fun g _ rv h =>
    ∃ (cnt' : Nat) (fnVals' mtVals' : Nat → Option Val),
      rv = .int .i32 (BitVec.ofInt 32 (cnt' : Int)) ∧
      g.cnt ≤ cnt' ∧ cnt' ≤ g.cnt + 1 ∧
      (∀ F, ValidFileSlots F g.cnt g.fnVals g.mtVals →
        (match g.fname? with | none => True | some sg => FStr F sg.b sg.o sg.n) →
        ValidFileSlots F cnt' fnVals' mtVals') ∧
      sepList [arr tags .stack g.bFn strP 3 fnVals',
               arr tags .stack g.bMt timeT 3 mtVals'] h

structure InsertFileLinked (prog : Prog) (G : PMem) : Prop where
  no_enum_stat : enumConst? prog.tags "stat" = none
  no_enum_ft : enumConst? prog.tags "_psl_file_time" = none
  unbound_stat : (prog.fnStatics "insert_file" ++ prog.globalEnv).lookup "stat" = none
  proto_stat : prog.fnProtos "stat" = some (.int .i32, [strP, statP], false)
  stat_size : sizeofTy prog.tags (.structTy "stat") = 144
  stat_align : alignofTy prog.tags (.structTy "stat") = 8
  stat_mtim : fieldLayout? prog.tags (.structTy "stat") "st_mtim" = some (88, .structTy "timespec")
  timespec_sec : fieldLayout? prog.tags (.structTy "timespec") "tv_sec" = some (0, tvSecTy)
  file_time : ∃ (b : BlockId) (x : BitVec 64),
    (prog.fnStatics "insert_file" ++ prog.globalEnv).lookup "_psl_file_time" = some (b, timeT) ∧
    FVal prog.tags G b timeT (.int .i64 x)

private structure InsSortLoop (cnt : Nat) (fn0 mt0 : Nat → Option Val)
    (fb : BlockId) (fo : Int) (fn : Nat) where
  it : Int
  fnVals : Nat → Option Val
  mtVals : Nat → Option Val
  hitLo : -1 ≤ it
  hitHi : it + 1 < cnt + 1
  hvalid : ∀ F', ValidFileSlots F' cnt fn0 mt0 → FStr F' fb fo fn →
    ValidFileSlots F' (cnt + 1) fnVals mtVals

private theorem insert_file_read_first_byte {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler}
    {n : Nat} {fb : BlockId} {fo : Int} {fn : Nat} {atoms : List HProp} {F : PMem}
    {fs : List ExprFrame} {ctx : ExprCtx} {mods : ModSet} {env : Env} {blks : List BlockId}
    {m : Mem} {os : OSState} {kc : Cont}
    (hS : St m atoms F) (hfstr : FStr F fb fo fn) (hmods : mods = [])
    (hk : ∀ c : BitVec 8,
      SafeN prog cfg ext n (.running (.expr (.ret (.rval (.int .i8 c) (.int .i8)) fs) ctx mods)
        env blks m os kc)) :
    SafeN prog cfg ext n
      (.running (.expr (.ret (.rval (.ptr fb (Int64.ofInt fo)) strP) (.derefF .rval :: fs)) ctx mods)
        env blks m os kc) := by
  subst hmods
  obtain ⟨h0, blk, hFb, hsz, hnz, hnul⟩ := hfstr
  have hbm : m.blocks fb = some blk := by
    obtain ⟨_, _, hH⟩ := hS
    exact hH.2 fb blk (.inr hFb)
  have hto : (Int64.ofInt fo).toInt = fo :=
    ofInt_off_toInt (n := blk.size) h0 (by omega) blk.sizeLt
  have hbyte : ∃ u : UInt8, blk.bytes fo.toNat = .byte u := by
    by_cases hfn0 : fn = 0
    · subst hfn0; exact ⟨0, by simpa using hnul⟩
    · obtain ⟨u, hu, _⟩ := hnz 0 (by omega); exact ⟨u, by simpa using hu⟩
  obtain ⟨u, hu⟩ := hbyte
  have hin : Mem.inBounds blk (Int64.ofInt fo) 1 = true := by
    rw [inBounds_iff, hto]; omega
  have hrb : m.readBytes fb (Int64.ofInt fo) 1 = some [.byte u] := by
    rw [readBytes_of_bounds hbm hin]; simp [hto, hu]
  have hrd : readVal prog.tags m fb (Int64.ofInt fo) (.const_ (.int .i8)) =
      some (.int .i8 (BitVec.ofNat 8 u.toNat)) := by
    have hal : Mem.isAligned blk (Int64.ofInt fo) IntKind.i8.align = true :=
      isAligned_one (by rw [hto]; omega)
    have hbytes : IntKind.i8.bytes = 1 := rfl
    have hdec : Mem.decodeInt .i8 [.byte u] = some (BitVec.ofNat IntKind.i8.bits u.toNat) := by
      simp [Mem.decodeInt, Mem.decodeInt.go, IntKind.bytes, IntKind.bits, guard]
    unfold readVal
    simp only [CTy.intKind?, CTy.unqual, hbm, hal, guard_true, hbytes, hrb, hdec,
      bind, Option.bind, pure, Pure.pure]
    rfl
  refine SafeN.of_exprPure ?_ (hk (BitVec.ofNat 8 u.toNat))
  unfold stepExprPure
  simp only [CTy.unqual, readPlace, ModSet.conflicts, List.any_nil, Bool.not_false, guard_true,
    hrd, CTy.decay, Option.map_some, bind, Option.bind, pure, Pure.pure]

set_option maxHeartbeats 2000000 in
theorem insert_file_body {prog : Prog} {ext : ExtHandler} {G : PMem}
    {eBlk? : Option BlockId}
    (hL : InsertFileLinked prog G) (n : Nat)
    (hΓ : TableValid prog strictC17 ext G (fun f => if f = "stat" then some (statSpecOpt eBlk?) else none) n) :
    BodyValid prog strictC17 ext G n "insert_file" pslTU_fn_insert_file
      (insertFileSpec eBlk? prog.tags) := by
  have hp_stat := hL.proto_stat
  have he_stat := hL.no_enum_stat
  have he_ft := hL.no_enum_ft
  have hu_stat := hL.unbound_stat
  obtain ⟨bFt, ftVal, hftLook, hftG⟩ := hL.file_time
  c_intro
  obtain ⟨fname?, bFn, fnVals, bMt, mtVals, cnt⟩ := g
  obtain ⟨rfl, hcntLt, hl⟩ := hpre
  dsimp only at hcntLt
  obtain ⟨hValid0, hNoGlob, hFnameRo⟩ := hro
  have hftF : FVal prog.tags F bFt timeT (.int .i64 ftVal) := hftG.mono hG
  have hcntToInt : (BitVec.ofInt 32 (cnt : Int)).toInt = (cnt : Int) :=
    ofInt32_toInt_of_range (by omega)
  refine body_enter (atoms0 := [arr prog.tags .stack bFn strP 3 fnVals,
      arr prog.tags .stack bMt timeT 3 mtVals]) rfl rfl
    ⟨⟨_, rfl⟩, ⟨_, rfl⟩, ⟨_, rfl⟩, ⟨_, rfl⟩, trivial⟩ hco hH hl ?_
  intro m1 hS
  -- Allocate `struct stat st;` via `SafeN.decl_statBufL`, then `int it;` via `c_steps`
  c_steps
  refine SafeN.decl_statBufL rfl rfl hL.stat_size hL.stat_align hS ?_
  intro mSt hS
  let bSt : BlockId := m1.nextBlock
  c_steps
  -- Atoms: 0:slot bIt, 1:statBufL bSt none, 2:slot bN, 3:slot bMtP, 4:slot bFnP, 5:slot bFname, 6:arr bFn, 7:arr bMt
  cases fname? with
  | none =>
    -- `fname == NULL`: `if` is false, `return n;`
    c_steps
    dsimp only [unwindReturn, Cont.topRetTy]
    have hS' := (hS.pops (PopSlots.cons (i := 0) rfl (PopSlots.cons_statBufL (i := 0) rfl PopSlots.nil))).pops
      (PopSlots.cons (i := 0) rfl (PopSlots.cons (i := 0) rfl
        (PopSlots.cons (i := 0) rfl (PopSlots.cons (i := 0) rfl PopSlots.nil))))
    exact body_exit_i32 hk rfl hS' (fun _ hl => ⟨cnt, fnVals, mtVals, rfl, Nat.le_refl _,
      Nat.le_succ _, fun _ hv _ => hv, hl⟩)
  | some sg =>
    obtain ⟨fb, fo, fn⟩ := sg
    dsimp only at hS hFnameRo
    -- `fname != NULL`: read `*fname`
    c_steps
    refine insert_file_read_first_byte hS hFnameRo rfl ?_
    intro c0
    c_steps
    · -- `*fname != 0`: call `stat(fname, &st)` consuming `statBufL bSt none` (index 1)
      c_fn_name []
      c_steps
      c_call_lend [1] (⟨fb, fo, fn, bSt⟩ : StatOptG)
        (fun _ hl => ⟨rfl, hl⟩)
        (fun _ hl2 hsub =>
          ⟨hFnameRo.mono hsub,
           noGlobalAt_of_sepList hl2
             (show AllNonGlobal _ from ⟨slot_nonGlobal (by decide), slot_nonGlobal (by decide),
               slot_nonGlobal (by decide), slot_nonGlobal (by decide), slot_nonGlobal (by decide),
               arr_nonGlobal (by decide), arr_nonGlobal (by decide), trivial⟩) hNoGlob⟩)
      obtain ⟨wSt, hStPost, hre⟩ := hS.head_elim
      rcases hStPost with ⟨rfl, sec, hStOk⟩ | ⟨rSt, rfl, hrStNe, hStFail⟩
      · -- `stat == 0`: `statBufL bSt (some sec)` at head -> move to index 7 (end)
        replace hS := St.flat_head (hre _ hStOk)
        clear hre; dsimp only [removeAt, List.cons_append, List.nil_append] at hS
        replace hS := send_back hS
        dsimp only [List.cons_append, List.nil_append] at hS
        -- Atoms: 0:slot bIt, 1:slot bN, 2:slot bMtP, 3:slot bFnP, 4:slot bFname, 5:arr bFn, 6:arr bMt, 7:statBufL bSt (some sec)
        c_steps
        -- Read `st.st_mtim.tv_sec` and `_psl_file_time`
        refine SafeN.statBufL_read_tv_sec hS (i := 7) rfl hL.stat_mtim hL.timespec_sec
          (by simp [ModSet.conflicts]) ?_
        c_steps
        c_read_global hftF
        c_steps
        · -- `sec > _psl_file_time`: `psl_fname[n] = fname; psl_mtime[n++] = sec;` then insertion sort!
          c_steps
          -- Now at `psl_mtime[n++] = st.st_mtim.tv_sec;`: RHS reads `st.st_mtim.tv_sec`
          refine SafeN.statBufL_read_tv_sec hS (i := 7) rfl hL.stat_mtim hL.timespec_sec
            (by
              have hneN : m.nextBlock + 1 + 1 + 1 ≠ m1.nextBlock :=
                st_block_ne hS (i := 1) (j := 7) rfl rfl isBlock_slot isBlock_statBufL (by decide)
              simp only [ModSet.conflicts, List.any_cons, List.any_nil,
                beq_false_of_ne hneN, Bool.false_and, Bool.or_false]) ?_
          have hcnt1ToInt : (BitVec.ofInt 32 ((BitVec.ofInt 32 (cnt : Int)).toInt + 1)).toInt =
              ((cnt + 1 : Nat) : Int) := by
            rw [hcntToInt]; push_cast; exact ofInt32_toInt_of_range (by omega)
          have h2ToInt : (BitVec.ofInt 32 2).toInt = 2 := by decide
          c_steps <;> try (rw [hcnt1ToInt, h2ToInt]; omega)
          -- Normalize `bN`, `bIt`, and array indices
          have hcnt1Eq : BitVec.ofInt 32 ((BitVec.ofInt 32 (cnt : Int)).toInt + 1) =
              BitVec.ofInt 32 ((cnt + 1 : Nat) : Int) := by
            rw [hcntToInt]; push_cast; rfl
          have hcntIdx : (BitVec.ofInt 32 (cnt : Int)).toInt.toNat = cnt := by
            rw [hcntToInt]; exact Int.toNat_natCast cnt
          simp only [hcnt1Eq, hcntIdx] at hS
          have hValidInit : ∀ F', ValidFileSlots F' cnt fnVals mtVals → FStr F' fb fo fn →
              ValidFileSlots F' (cnt + 1)
                (setAt fnVals cnt (some (.ptr fb (Int64.ofInt fo))))
                (setAt mtVals cnt (some (.int .i64 sec))) := by
            intro F' hv hf
            refine ⟨fun i hi => ?_, fun i hi => ?_⟩
            · by_cases hiEq : i = cnt
              · subst hiEq; exact ⟨fb, fo, fn, setAt_same _ _ _, hf⟩
              · rw [setAt_ne _ _ hiEq]; exact hv.1 i (by omega)
            · by_cases hiEq : i = cnt
              · subst hiEq; exact ⟨sec, setAt_same _ _ _⟩
              · rw [setAt_ne _ _ hiEq]; exact hv.2 i (by omega)
          have hcnt1ToInt' : (BitVec.ofInt 32 ((cnt + 1 : Nat) : Int)).toInt = ((cnt + 1 : Nat) : Int) :=
            ofInt32_toInt_of_range (by omega)
          have hitInit1 : BitVec.ofInt 32 ((BitVec.ofInt 32 ((cnt + 1 : Nat) : Int)).toInt - (BitVec.ofInt 32 2).toInt) =
              BitVec.ofInt 32 ((cnt : Int) - 1) := by
            rw [hcnt1ToInt', h2ToInt]; congr 1; omega
          have hitInit2 : BitVec.ofInt 32 ((BitVec.ofInt 32 ((cnt + 1 : Nat) : Int)).toInt - 2) =
              BitVec.ofInt 32 ((cnt : Int) - 1) := by
            rw [hcnt1ToInt']; congr 1; omega
          try rw [hitInit1] at hS
          try rw [hitInit2] at hS
          simp only [BitVec.ofInt_toInt] at hS
          c_loop (fun (a : InsSortLoop cnt fnVals mtVals fb fo fn) =>
            [slot prog.tags .stack _ (.int .i32) (some (.int .i32 (BitVec.ofInt 32 a.it))),
             slot prog.tags .stack _ (.int .i32) (some (.int .i32 (BitVec.ofInt 32 ((cnt + 1 : Nat) : Int)))),
             slot prog.tags .stack _ (.ptr timeT) (some (.ptr bMt 0)),
             slot prog.tags .stack _ (.ptr strP) (some (.ptr bFn 0)),
             slot prog.tags .stack _ strP (some (.ptr fb (Int64.ofInt fo))),
             arr prog.tags .stack bFn strP 3 a.fnVals,
             arr prog.tags .stack bMt timeT 3 a.mtVals,
             statBufL bSt (some sec)])
            ⟨(cnt : Int) - 1,
             setAt fnVals cnt (some (.ptr fb (Int64.ofInt fo))),
             setAt mtVals cnt (some (.int .i64 sec)),
             by omega, by omega, hValidInit⟩
          obtain ⟨itV, fnL, mtL, hitLo, hitHi, hvalidL⟩ := a
          dsimp only at hS
          have hitToInt : (BitVec.ofInt 32 itV).toInt = itV := ofInt32_toInt_of_range (by omega)
          c_step_core
          c_steps
          · -- `it >= 0`: `0 ≤ itV < cnt ≤ 2`, read `st.st_mtim.tv_sec > psl_mtime[it]`
            have hitGe0 : 0 ≤ itV := by
              have hbmod : itV.bmod 4294967296 = itV := by simpa [BitVec.toInt_ofInt] using hitToInt
              omega
            have hitLt : itV.toNat < cnt + 1 := by omega
            have hValidCur := hvalidL F hValid0 hFnameRo
            obtain ⟨tIt, htIt⟩ := hValidCur.2 itV.toNat hitLt
            refine SafeN.statBufL_read_tv_sec hS (i := 7) rfl hL.stat_mtim hL.timespec_sec
              (by simp [ModSet.conflicts]) ?_
            c_steps
            refine SafeN.arr_index_read hS (i := 6) rfl rfl rfl rfl (.inl ⟨rfl, hitToInt.symm⟩) rfl
              (by omega) (by omega) rfl htIt ?_
            have h1ToInt : (BitVec.ofInt 32 1).toInt = 1 := by decide
            c_steps <;> try (rw [hitToInt, h1ToInt]; omega)
            · -- `sec > psl_mtime[it]`: swap `[it+1] = [it]; [it] = fname / sec; it--`
              obtain ⟨fbi, foi, fni, hfnIt, _⟩ := hValidCur.1 itV.toNat hitLt
              c_steps <;> try (rw [hitToInt, h1ToInt]; omega)
              refine SafeN.arr_index_read hS (i := 5) rfl rfl rfl rfl (.inl ⟨rfl, hitToInt.symm⟩) rfl
                (by omega) (by omega) rfl hfnIt ?_
              c_steps <;> try (rw [hitToInt, h1ToInt]; omega)
              refine SafeN.arr_index_read hS (i := 6) rfl rfl rfl rfl (.inl ⟨rfl, hitToInt.symm⟩) rfl
                (by omega) (by omega) rfl htIt ?_
              c_steps <;> try (rw [hitToInt, h1ToInt]; omega)
              refine SafeN.statBufL_read_tv_sec hS (i := 7) rfl hL.stat_mtim hL.timespec_sec
                (by simp [ModSet.conflicts]) ?_
              c_steps
              have hit1Idx : (BitVec.ofInt 32 ((BitVec.ofInt 32 itV).toInt + (BitVec.ofInt 32 1).toInt)).toInt.toNat =
                  itV.toNat + 1 := by
                rw [hitToInt, h1ToInt, ofInt32_toInt_of_range (by omega)]; omega
              have hitIdx : (BitVec.ofInt 32 itV).toInt.toNat = itV.toNat := by rw [hitToInt]
              have hitDec : BitVec.ofInt 32 ((BitVec.ofInt 32 itV).toInt + -1) =
                  BitVec.ofInt 32 (itV - 1) := by rw [hitToInt]; rfl
              simp only [hit1Idx, hitIdx, hitDec, BitVec.ofInt_toInt, ← hfnIt, ← htIt] at hS
              have hValidNext : ∀ F', ValidFileSlots F' cnt fnVals mtVals → FStr F' fb fo fn →
                  ValidFileSlots F' (cnt + 1)
                    (setAt (setAt fnL (itV.toNat + 1) (fnL itV.toNat)) itV.toNat
                      (some (.ptr fb (Int64.ofInt fo))))
                    (setAt (setAt mtL (itV.toNat + 1) (mtL itV.toNat)) itV.toNat
                      (some (.int .i64 sec))) := by
                intro F' hv hf
                have hvc := hvalidL F' hv hf
                refine ⟨fun i hi => ?_, fun i hi => ?_⟩
                · by_cases h1 : i = itV.toNat
                  · subst h1; exact ⟨fb, fo, fn, setAt_same _ _ _, hf⟩
                  · rw [setAt_ne _ _ h1]
                    by_cases h2 : i = itV.toNat + 1
                    · subst h2; rw [setAt_same]; exact hvc.1 itV.toNat (by omega)
                    · rw [setAt_ne _ _ h2]; exact hvc.1 i hi
                · by_cases h1 : i = itV.toNat
                  · subst h1; exact ⟨sec, setAt_same _ _ _⟩
                  · rw [setAt_ne _ _ h1]
                    by_cases h2 : i = itV.toNat + 1
                    · subst h2; rw [setAt_same]; exact hvc.2 itV.toNat (by omega)
                    · rw [setAt_ne _ _ h2]; exact hvc.2 i hi
              exact ih ⟨itV - 1, _, _, by omega, by omega, hValidNext⟩ _ _ hS
            · -- `sec <= psl_mtime[it]`: loop exits, `return n;`
              c_steps
              dsimp only [unwindReturn, Cont.topRetTy]
              have hS' := (hS.pops (PopSlots.cons (i := 0) rfl (PopSlots.cons_statBufL (i := 6) rfl PopSlots.nil))).pops
                (PopSlots.cons (i := 0) rfl (PopSlots.cons (i := 0) rfl
                  (PopSlots.cons (i := 0) rfl (PopSlots.cons (i := 0) rfl PopSlots.nil))))
              exact body_exit_i32 hk rfl hS' (fun _ hl => ⟨cnt + 1, fnL, mtL, rfl, Nat.le_succ _,
                Nat.le_refl _, fun F' hv hf => hvalidL F' hv hf, hl⟩)
          · -- `it < 0`: loop exits, `return n;`
            c_steps
            dsimp only [unwindReturn, Cont.topRetTy]
            have hS' := (hS.pops (PopSlots.cons (i := 0) rfl (PopSlots.cons_statBufL (i := 6) rfl PopSlots.nil))).pops
              (PopSlots.cons (i := 0) rfl (PopSlots.cons (i := 0) rfl
                (PopSlots.cons (i := 0) rfl (PopSlots.cons (i := 0) rfl PopSlots.nil))))
            exact body_exit_i32 hk rfl hS' (fun _ hl => ⟨cnt + 1, fnL, mtL, rfl, Nat.le_succ _,
              Nat.le_refl _, fun F' hv hf => hvalidL F' hv hf, hl⟩)
        · -- `sec <= _psl_file_time`: `return n;`
          c_steps
          dsimp only [unwindReturn, Cont.topRetTy]
          have hS' := (hS.pops (PopSlots.cons (i := 0) rfl (PopSlots.cons_statBufL (i := 6) rfl PopSlots.nil))).pops
            (PopSlots.cons (i := 0) rfl (PopSlots.cons (i := 0) rfl
              (PopSlots.cons (i := 0) rfl (PopSlots.cons (i := 0) rfl PopSlots.nil))))
          exact body_exit_i32 hk rfl hS' (fun _ hl => ⟨cnt, fnVals, mtVals, rfl, Nat.le_refl _,
            Nat.le_succ _, fun _ hv _ => hv, hl⟩)
      · -- `stat != 0`: `return n;`
        replace hS := St.flat_head (hre _ hStFail)
        clear hre; dsimp only [removeAt, List.cons_append, List.nil_append] at hS
        replace hS := send_back hS
        dsimp only [List.cons_append, List.nil_append] at hS
        c_steps
        · exact absurd (BitVec.eq_of_toInt_eq (hc.trans (by decide))) hrStNe
        · c_steps
          dsimp only [unwindReturn, Cont.topRetTy]
          have hS' := (hS.pops (PopSlots.cons (i := 0) rfl (PopSlots.cons_statBufL (i := 6) rfl PopSlots.nil))).pops
            (PopSlots.cons (i := 0) rfl (PopSlots.cons (i := 0) rfl
              (PopSlots.cons (i := 0) rfl (PopSlots.cons (i := 0) rfl PopSlots.nil))))
          exact body_exit_i32 hk rfl hS' (fun _ hl => ⟨cnt, fnVals, mtVals, rfl, Nat.le_refl _,
            Nat.le_succ _, fun _ hv _ => hv, hl⟩)
    · -- `*fname == 0`: `return n;`
      c_steps
      dsimp only [unwindReturn, Cont.topRetTy]
      have hS' := (hS.pops (PopSlots.cons (i := 0) rfl (PopSlots.cons_statBufL (i := 0) rfl PopSlots.nil))).pops
        (PopSlots.cons (i := 0) rfl (PopSlots.cons (i := 0) rfl
          (PopSlots.cons (i := 0) rfl (PopSlots.cons (i := 0) rfl PopSlots.nil))))
      exact body_exit_i32 hk rfl hS' (fun _ hl => ⟨cnt, fnVals, mtVals, rfl, Nat.le_refl _,
        Nat.le_succ _, fun _ hv _ => hv, hl⟩)

/-! ## 3. `psl_latest` Specification & Body Proof -/

def pslLatestSpec (eBlk? : Option BlockId) (bBuiltin : BlockId) (tags : TypeEnv) : FnSpec where
  paramTys := [strP]
  retTy := .ptr (.typedef "psl_ctx_t" (.structTy "psl_ctx_st"))
  ghost := Option StrG
  pre := fun g args h =>
    (match g with | none => args = [.null] | some sg => args = [.ptr sg.b (Int64.ofInt sg.o)]) ∧
    sepList [] h
  ro := fun g _ F =>
    NoGlobalAt eBlk? F ∧
    match g with
    | none => True
    | some sg => FStr F sg.b sg.o sg.n
  post := fun _ _ rv h =>
    (rv = .ptr bBuiltin 0 ∧ sepList [] h) ∨
    (∃ cb, rv = .ptr cb 0 ∧ sepList [OwnedLoadedCtx tags cb] h)

def latestCallees : List String := ["insert_file", "psl_load_file", "psl_builtin"]

structure LatestLinked (prog : Prog) (G : PMem) (bBuiltin : BlockId) : Prop where
  no_enum : ∀ x, x ∈ latestCallees → enumConst? prog.tags x = none
  no_enum_ft : enumConst? prog.tags "_psl_file_time" = none
  no_enum_fn : enumConst? prog.tags "_psl_filename" = none
  no_enum_dist : enumConst? prog.tags "_psl_dist_filename" = none
  unbound : ∀ x, x ∈ latestCallees →
    (prog.fnStatics "psl_latest" ++ prog.globalEnv).lookup x = none
  proto_insert_file : prog.fnProtos "insert_file" =
    some (.int .i32, [strP, .ptr strP, .ptr timeT, .int .i32], false)
  proto_psl_load_file : prog.fnProtos "psl_load_file" =
    some (.ptr (.typedef "psl_ctx_t" (.structTy "psl_ctx_st")), [strP], false)
  proto_psl_builtin : prog.fnProtos "psl_builtin" =
    some (.ptr (.const_ (.typedef "psl_ctx_t" (.structTy "psl_ctx_st"))), [], false)
  file_time : ∃ (b : BlockId) (x : BitVec 64),
    (prog.fnStatics "psl_latest" ++ prog.globalEnv).lookup "_psl_file_time" = some (b, timeT) ∧
    FVal prog.tags G b timeT (.int .i64 x)
  dist_filename : ∃ (b : BlockId) (n : Nat),
    (prog.fnStatics "psl_latest" ++ prog.globalEnv).lookup "_psl_dist_filename" =
      some (b, .array (.const_ (.int .i8)) (some 1)) ∧
    FStr G b 0 n
  builtin_filename : ∃ (b : BlockId) (n : Nat),
    (prog.fnStatics "psl_latest" ++ prog.globalEnv).lookup "_psl_filename" =
      some (b, .array (.const_ (.int .i8)) (some 23)) ∧
    FStr G b 0 n

def latestSpecs (eBlk? : Option BlockId) (I : CtxInv) (tags : TypeEnv) : List (String × FnSpec) :=
  [("insert_file", insertFileSpec eBlk? tags),
   ("psl_load_file", pslLoadFileSpec eBlk? tags),
   ("psl_builtin", builtinSpec I)]

def latestΓ (eBlk? : Option BlockId) (I : CtxInv) (tags : TypeEnv) : SpecTable :=
  fun f => (latestSpecs eBlk? I tags).lookup f

private def optStrVal : Option StrG → Val
  | none => .null
  | some sg => .ptr sg.b (Int64.ofInt sg.o)

private theorem castVal_strP_optStrVal (m : Mem) (g : Option StrG) :
    castVal m strP (optStrVal g) = some (optStrVal g) := by
  cases g <;> rfl

private structure LatestLoop (ntimes : Nat) where
  it : Nat
  hit : it ≤ ntimes

set_option maxHeartbeats 2000000 in
theorem psl_latest_body {prog : Prog} {ext : ExtHandler} {G : PMem}
    {eBlk? : Option BlockId} {I : CtxInv}
    (hL : LatestLinked prog G I.builtin) (n : Nat)
    (hΓ : TableValid prog strictC17 ext G (latestΓ eBlk? I prog.tags) n) :
    BodyValid prog strictC17 ext G n "psl_latest" pslTU_fn_psl_latest
      (pslLatestSpec eBlk? I.builtin prog.tags) := by
  have hp_ins := hL.proto_insert_file
  have hp_load := hL.proto_psl_load_file
  have hp_bui := hL.proto_psl_builtin
  have he_ins := hL.no_enum "insert_file" (by simp [latestCallees])
  have he_load := hL.no_enum "psl_load_file" (by simp [latestCallees])
  have he_bui := hL.no_enum "psl_builtin" (by simp [latestCallees])
  have he_ft := hL.no_enum_ft
  have he_fn := hL.no_enum_fn
  have he_dist := hL.no_enum_dist
  have hu_ins := hL.unbound "insert_file" (by simp [latestCallees])
  have hu_load := hL.unbound "psl_load_file" (by simp [latestCallees])
  have hu_bui := hL.unbound "psl_builtin" (by simp [latestCallees])
  obtain ⟨bFt, ftVal, hftLook, hftG⟩ := hL.file_time
  obtain ⟨bDist, distLen, hdistLook, hdistG⟩ := hL.dist_filename
  obtain ⟨bFname, fnameLen, hfnameLook, hfnameG⟩ := hL.builtin_filename
  c_intro
  obtain ⟨hargs, hl⟩ := hpre
  have hargs' : args = [optStrVal g] := by cases g <;> exact hargs
  rw [hargs'] at hco hk ⊢
  obtain ⟨hNoGlob, hFnameRo⟩ := hro
  have hftF : FVal prog.tags F bFt timeT (.int .i64 ftVal) := hftG.mono hG
  have hdistF : FStr F bDist 0 distLen := hdistG.mono hG
  have hfnameF : FStr F bFname 0 fnameLen := hfnameG.mono hG
  refine body_enter (atoms0 := []) rfl rfl ⟨⟨_, rfl⟩, trivial⟩ hco hH hl ?_
  intro m1 hS
  -- Allocate `psl`, `psl_fname[3]`, `psl_mtime[3]`, `it`, `ntimes`; set `psl_fname[0] = NULL`
  c_steps
  -- Atoms: 0:bNtimes, 1:bIt, 2:arr bMt, 3:arr bFn, 4:bPsl, 5:bFnameParam
  -- 1. `ntimes = insert_file(fname, psl_fname, psl_mtime, 0);`
  c_fn_name []
  c_steps
  apply SafeN.call_lend (⟨g, _, _, _, _, 0⟩ : InsertFileG)
    (hd := stepDet_callArg_last ..) (hΓ := hΓ _ _ rfl) (hS := hS) (hG := hG)
  · rfl
  · exact coerce_of (CoerceArgs.cons (castVal_strP_optStrVal _ g)
      (CoerceArgs.cons (castVal_ptr_self _ _ _ _)
        (CoerceArgs.cons (castVal_ptr_self _ _ _ _)
          (CoerceArgs.cons (castVal_i32_ofInt _ 0) CoerceArgs.nil))))
  · exact Pick.cons (i := 3) rfl (Pick.cons (i := 2) rfl Pick.nil)
  · exact fun _ hl => ⟨by cases g <;> rfl, by dsimp only; decide, hl⟩
  · exact fun _ hl2 hsub =>
      ⟨⟨(fun _ hi => nomatch hi), (fun _ hi => nomatch hi)⟩,
       noGlobalAt_of_sepList hl2
         (show AllNonGlobal _ from ⟨slot_nonGlobal (by decide), slot_nonGlobal (by decide),
           slot_nonGlobal (by decide), slot_nonGlobal (by decide), trivial⟩) hNoGlob,
       by cases g with | none => trivial | some sg => exact hFnameRo.mono hsub⟩
  clear hS; intro rv _ _ hS
  obtain ⟨w1, ⟨n1, fn1, mt1, rfl, _, hn1Le, hv1, hl1⟩, hre⟩ := hS.head_elim
  dsimp only at hn1Le hv1
  have hValid1 : ValidFileSlots F n1 fn1 mt1 :=
    hv1 F ⟨(fun _ hi => nomatch hi), (fun _ hi => nomatch hi)⟩ hFnameRo
  replace hS := St.flat_head (hre _ hl1)
  clear hre hl1; simp only [List.cons_append, List.nil_append] at hS
  -- Atoms: 0:arr bFn fn1, 1:arr bMt mt1, 2:bNtimes, 3:bIt, 4:bPsl, 5:bFnameParam
  c_steps
  simp only [BitVec.ofInt_toInt] at hS
  -- 2. `ntimes = insert_file(_psl_dist_filename, psl_fname, psl_mtime, ntimes);`
  c_fn_name []
  c_steps
  apply SafeN.call_lend (⟨some ⟨bDist, 0, distLen⟩, _, fn1, _, mt1, n1⟩ : InsertFileG)
    (hd := stepDet_callArg_last ..) (hΓ := hΓ _ _ rfl) (hS := hS) (hG := hG)
  · rfl
  · exact coerce_of (CoerceArgs.cons (castVal_ptr_self _ _ _ _)
      (CoerceArgs.cons (castVal_ptr_self _ _ _ _)
        (CoerceArgs.cons (castVal_ptr_self _ _ _ _)
          (CoerceArgs.cons (castVal_i32_ofInt _ (n1 : Int)) CoerceArgs.nil))))
  · exact Pick.cons (i := 0) rfl (Pick.cons (i := 0) rfl Pick.nil)
  · exact fun _ hl => ⟨rfl, by dsimp only; omega, hl⟩
  · exact fun _ hl2 hsub =>
      ⟨⟨fun i hi => let ⟨a, b, c, h1, h2⟩ := hValid1.1 i hi; ⟨a, b, c, h1, h2.mono hsub⟩, hValid1.2⟩,
       noGlobalAt_of_sepList hl2
         (show AllNonGlobal _ from ⟨slot_nonGlobal (by decide), slot_nonGlobal (by decide),
           slot_nonGlobal (by decide), slot_nonGlobal (by decide), trivial⟩) hNoGlob,
       hdistF.mono hsub⟩
  clear hS; intro rv _ _ hS
  obtain ⟨w2, ⟨n2, fn2, mt2, rfl, _, hn2Le, hv2, hl2⟩, hre⟩ := hS.head_elim
  dsimp only at hn2Le hv2
  have hValid2 : ValidFileSlots F n2 fn2 mt2 := hv2 F hValid1 hdistF
  replace hS := St.flat_head (hre _ hl2)
  clear hre hl2; simp only [List.cons_append, List.nil_append] at hS
  c_steps
  simp only [BitVec.ofInt_toInt] at hS
  -- 3. `ntimes = insert_file(_psl_filename, psl_fname, psl_mtime, ntimes);`
  c_fn_name []
  c_steps
  apply SafeN.call_lend (⟨some ⟨bFname, 0, fnameLen⟩, _, fn2, _, mt2, n2⟩ : InsertFileG)
    (hd := stepDet_callArg_last ..) (hΓ := hΓ _ _ rfl) (hS := hS) (hG := hG)
  · rfl
  · exact coerce_of (CoerceArgs.cons (castVal_ptr_self _ _ _ _)
      (CoerceArgs.cons (castVal_ptr_self _ _ _ _)
        (CoerceArgs.cons (castVal_ptr_self _ _ _ _)
          (CoerceArgs.cons (castVal_i32_ofInt _ (n2 : Int)) CoerceArgs.nil))))
  · exact Pick.cons (i := 0) rfl (Pick.cons (i := 0) rfl Pick.nil)
  · exact fun _ hl => ⟨rfl, by dsimp only; omega, hl⟩
  · exact fun _ hl2 hsub =>
      ⟨⟨fun i hi => let ⟨a, b, c, h1, h2⟩ := hValid2.1 i hi; ⟨a, b, c, h1, h2.mono hsub⟩, hValid2.2⟩,
       noGlobalAt_of_sepList hl2
         (show AllNonGlobal _ from ⟨slot_nonGlobal (by decide), slot_nonGlobal (by decide),
           slot_nonGlobal (by decide), slot_nonGlobal (by decide), trivial⟩) hNoGlob,
       hfnameF.mono hsub⟩
  clear hS; intro rv _ _ hS
  obtain ⟨w3, ⟨n3, fn3, mt3, rfl, _, hn3Le, hv3, hl3⟩, hre⟩ := hS.head_elim
  dsimp only at hn3Le hv3
  have hValid3 : ValidFileSlots F n3 fn3 mt3 := hv3 F hValid2 hfnameF
  replace hS := St.flat_head (hre _ hl3)
  clear hre hl3; simp only [List.cons_append, List.nil_append] at hS
  have hn3ToInt : (BitVec.ofInt 32 (n3 : Int)).toInt = (n3 : Int) := ofInt32_toInt_of_range (by omega)
  -- Join right after `for (psl = NULL, it = 0; it < ntimes; it++)` (reached via break or loop exit)
  c_to_loop
  simp only [BitVec.ofInt_toInt] at hS
  replace hS := add_emp hS
  c_join_via (fun (s : Option BlockId × Option Val × Option Val) =>
    [(match s.1 with | none => emp | some cb => OwnedLoadedCtx prog.tags cb),
     arr prog.tags .stack _ strP 3 fn3,
     arr prog.tags .stack _ timeT 3 mt3,
     slot prog.tags .stack _ (.int .i32) (some (.int .i32 (BitVec.ofInt 32 (n3 : Int)))),
     slot prog.tags .stack _ (.int .i32) s.2.2,
     slot prog.tags .stack _ (.ptr (.typedef "psl_ctx_t" (.structTy "psl_ctx_st"))) s.2.1,
     slot prog.tags .stack _ strP (some (optStrVal g))])
    ((none, none, none) : Option BlockId × Option Val × Option Val)
    (fun (p : Option BlockId × BitVec 32) =>
      (p.1, some (match p.1 with | none => .null | some cb => .ptr cb 0), some (.int .i32 p.2)))
  · -- After loop: `return psl ? psl : (psl_ctx_t *)psl_builtin();`
    obtain ⟨res?, itEnd⟩ := a
    cases res? with
    | none =>
      dsimp only at hS
      replace hS := hS.drop_emp (fun _ hh => hh)
      c_steps
      c_fn_name []
      c_steps
      c_call0 () (fun _ hl => ⟨rfl, hl⟩)
      c_open ⟨rfl, hl⟩
      c_steps
      c_exit (fun _ hl => .inl ⟨rfl, hl⟩)
    | some cb =>
      dsimp only at hS
      c_steps
      c_exit (fun _ hl => .inr ⟨cb, rfl, hl⟩)
  · -- Loop `for (psl = NULL, it = 0; it < ntimes; it++)`
    replace hS := hS.drop_emp (fun _ hh => hh)
    c_steps
    c_loop (fun (a : LatestLoop n3) =>
      [arr prog.tags .stack _ strP 3 fn3,
       arr prog.tags .stack _ timeT 3 mt3,
       slot prog.tags .stack _ (.int .i32) (some (.int .i32 (BitVec.ofInt 32 (n3 : Int)))),
       slot prog.tags .stack _ (.int .i32) (some (.int .i32 (BitVec.ofInt 32 (a.it : Int)))),
       slot prog.tags .stack _ (.ptr (.typedef "psl_ctx_t" (.structTy "psl_ctx_st"))) (some .null),
       slot prog.tags .stack _ strP (some (optStrVal g))])
      ⟨0, Nat.zero_le n3⟩
    obtain ⟨itV, hitLe⟩ := a
    dsimp only at hS
    have hitToInt : (BitVec.ofInt 32 (itV : Int)).toInt = (itV : Int) := ofInt32_toInt_of_range (by omega)
    have hitInc : BitVec.ofInt 32 ((BitVec.ofInt 32 (itV : Int)).toInt + 1) =
        BitVec.ofInt 32 ((itV + 1 : Nat) : Int) := by
      rw [hitToInt]; push_cast; rfl
    c_step_core
    c_steps
    · -- Body: `itV < n3`, check `if (psl_mtime[it] > _psl_file_time)`
      have hitLt : itV < n3 := by
        rw [← BitVec.ofInt_natCast, ← BitVec.ofInt_natCast, hitToInt, hn3ToInt] at hc
        omega
      obtain ⟨fbi, foi, fni, hfnIt, hfstrIt⟩ := hValid3.1 itV hitLt
      obtain ⟨tIt, htIt⟩ := hValid3.2 itV hitLt
      c_steps
      refine SafeN.arr_index_read hS (by c_nth) rfl rfl rfl (.inl ⟨rfl, hitToInt.symm⟩) rfl
        (by omega) (by omega) rfl htIt ?_
      c_steps
      c_read_global hftF
      c_steps
      · -- `psl_mtime[it] > _psl_file_time`: call `psl_load_file(psl_fname[it])`
        c_fn_name []
        c_steps
        refine SafeN.arr_index_read hS (by c_nth) rfl rfl rfl (.inl ⟨rfl, hitToInt.symm⟩) rfl
          (by omega) (by omega) rfl hfnIt ?_
        c_steps
        c_call_lend [] (some ⟨fbi, foi, fni⟩) (fun _ hl => ⟨rfl, hl⟩)
          (fun _ hl2 hsub =>
            ⟨hfstrIt.mono hsub,
             noGlobalAt_of_sepList hl2
               (show AllNonGlobal _ from ⟨arr_nonGlobal (by decide), arr_nonGlobal (by decide),
                 slot_nonGlobal (by decide), slot_nonGlobal (by decide),
                 slot_nonGlobal (by decide), slot_nonGlobal (by decide), trivial⟩) hNoGlob⟩)
        obtain ⟨wLd, hLdPost, hre⟩ := hS.head_elim
        rcases hLdPost with ⟨rfl, hlEmp⟩ | ⟨cb, rfl, hlCtx⟩
        · -- `psl_load_file` returned NULL: continue `it++`
          replace hS := (hre emp hlEmp).drop_emp (fun _ hh => hh)
          clear hre hlEmp
          c_steps
          dsimp only [Option.getD]
          c_steps
          simp only [hitInc] at hS
          exact ih ⟨itV + 1, by omega⟩ _ _ hS
        · -- `psl_load_file` returned `.ptr cb 0` with `OwnedLoadedCtx prog.tags cb`: `break;` -> join `(some cb, ...)`
          replace hS := St.flat_head (hre _ hlCtx)
          clear hre hlCtx; simp only [List.cons_append, List.nil_append] at hS
          c_steps
          c_joined (some cb, BitVec.ofInt 32 (itV : Int))
      · -- `psl_mtime[it] <= _psl_file_time`: continue `it++`
        dsimp only [Option.getD]
        c_steps
        simp only [hitInc] at hS
        exact ih ⟨itV + 1, by omega⟩ _ _ hS
    · -- Exit loop (`it == ntimes`): join `(none, ...)` (with `emp` added at head)
      exact hjoin (none, BitVec.ofInt 32 (itV : Int)) _ _ (add_emp hS)

end Libpsl.PslSafety
