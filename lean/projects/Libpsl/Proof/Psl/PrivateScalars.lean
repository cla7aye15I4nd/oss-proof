import Libpsl.Proof.Psl.Counters
import Libpsl.Proof.Psl.ApiView
import Libpsl.Proof.Psl.SepBridge
import C99.Proof.InitContents
import SepLogic.Global
import SepLogic.Tactic

/-!
# Initialized Private Static Scalars and Public Counter / File-Time APIs

Establishes initialized values and preservation under `PrivateStaticScalarsKept` for the
four private writable static scalar globals (`_psl_nsuffixes`, `_psl_nexceptions`,
`_psl_nwildcards`, `_psl_file_time`), and closes the complete `ApiCallSafeAt` theorems for:

- `psl_suffix_count`
- `psl_suffix_exception_count`
- `psl_suffix_wildcard_count`
- `psl_builtin_file_time`
-/

namespace Libpsl.Proof.Psl

open Machine C99 C99.Sem C99.Spec C99.Proof C99.Logic Libpsl.Spec Libpsl.Psl Libpsl.Proof

private theorem initStatics_mem_eq {staticBase strBase : Nat → UInt64}
    {prog0 : Prog} {gEnv : Env} {idx ns : Nat} {m m' : Mem}
    {acc acc' : List (String × Env)} {fns : List FnDef}
    (hno : ∀ f ∈ fns, collectFnStatics f.body = [])
    (hinit : initProg.initStatics staticBase strBase prog0 gEnv idx ns m acc fns =
      some (acc', m')) : m' = m := by
  induction fns generalizing idx ns m m' acc acc' with
  | nil =>
    simp only [initProg.initStatics, Option.some.injEq, Prod.mk.injEq] at hinit
    exact hinit.2.symm
  | cons f rest ih =>
    unfold initProg.initStatics at hinit
    rw [hno f (.head _)] at hinit
    simp only [List.foldlM_nil, bind, Option.bind, pure, Pure.pure] at hinit
    exact ih (fun g hg => hno g (.tail _ hg)) hinit

private theorem allocVarInit_int_scalar {prog : Prog} {env : Env} {m m' : Mem}
    {base strBase : Nat → UInt64} {idx ns ns' : Nat} {d : VarDecl} {bid : BlockId}
    {ty : CTy} {k : IntKind} {v : Int} {eBid : BlockId} {eblk : Block}
    (heblk : m.blocks eBid = some eblk)
    (hinit : d.init? = some (.expr (.lit v .i32)))
    (hres : resolveDeclTy d.ty d.init? = d.ty)
    (hunqual : d.ty.unqual = .int k)
    (hnotro : d.ty.isReadOnly = false)
    (hsrc : valAsInt? (ofIntCast .i32 v) = some (.i32, v))
    (htgt : valAsInt? (.int k (BitVec.ofInt k.bits v)) = some (k, v))
    (halloc : allocVarInit prog env m base strBase idx ns d = some (bid, ty, m', ns')) :
    ty = d.ty ∧ bid ≠ eBid ∧
    ∃ blk, m'.blocks bid = some blk ∧ blk.kind = .global ∧ blk.perm = .rw ∧
      Sem.readVal prog.tags m' bid 0 d.ty = some (.int k (BitVec.ofInt k.bits v)) := by
  obtain ⟨m1, m2, ns1, hchecked, hwrite, hty, hblockOut⟩ :=
    allocVarInit_writeInitVal hinit halloc
  have hbid : bid = m.nextBlock := allocChecked_bid_eq_nextBlock hchecked
  have hne : bid ≠ eBid := by
    rw [hbid]
    exact Nat.ne_of_gt (lt_nextBlock_of_some heblk)
  obtain ⟨blk0, hblk0, _, _, hperm0, hkind0, _, _⟩ := allocChecked_new_block_contents hchecked
  have hwrite' : writeInitVal prog env m1 strBase bid 0 d.ty (.expr (.lit v .i32)) ns =
      some (m2, ns1) := by simpa [hres] using hwrite
  have hnotStr : ∀ (s : String) (elem : CTy) (len : Option Nat),
      d.ty.unqual = .array elem len → CExpr.lit v .i32 ≠ .strLit s := by
    intro s elem len harr; rw [hunqual] at harr; cases harr
  have hnotBytes : ∀ (bs : List UInt8) (elem : CTy) (len : Option Nat),
      d.ty.unqual = .array elem len → CExpr.lit v .i32 ≠ .bytesLit bs := by
    intro bs elem len harr; rw [hunqual] at harr; cases harr
  rw [writeInitVal.eq_3 prog env m1 strBase bid 0 d.ty ns (.lit v .i32) hnotStr hnotBytes] at hwrite'
  simp only [evalConstExpr, bind, Option.bind, Option.map_eq_some_iff, Prod.mk.injEq] at hwrite'
  rcases hwrite' with ⟨mw, hwr, rfl, rfl⟩
  have hrd2 : Sem.readVal prog.tags mw bid 0 d.ty = some (.int k (BitVec.ofInt k.bits v)) :=
    readVal_writeVal_int_source hunqual hsrc htgt hblk0 hwr
  obtain ⟨blkW, hblkW, hmetaW⟩ := writeVal_preserves_metadata hblk0 hwr
  have hblkFinal : m'.blocks bid = some blkW := by
    rw [hblockOut, hres, hnotro]
    simpa using hblkW
  have hrdFinal : Sem.readVal prog.tags m' bid 0 d.ty = some (.int k (BitVec.ofInt k.bits v)) := by
    rw [readVal_eq_of_block_eq (m := m') (n := mw) (by rw [hblkFinal, hblkW])]
    exact hrd2
  exact ⟨hty.trans hres, hne, blkW, hblkFinal, hmetaW.2.2.2.1.trans hkind0,
    hmetaW.2.2.1.trans hperm0, hrdFinal⟩

private theorem init_private_scalar {gb sb lb : Nat → UInt64} {eb : UInt64}
    {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {name : String} {decl : VarDecl} {k : IntKind} {v : Int}
    (hinit : initProg Libpsl.allFiles gb sb lb eb = some (prog, gEnv, m0, os0))
    (hnotErrno : name ≠ "errno")
    (hmem : name ∈ (progOfTUs Libpsl.allFiles).globals.map (fun item => item.2.name))
    (hstaticDecl : (.static_, decl) ∈ (progOfTUs Libpsl.allFiles).globals)
    (hunique : ∀ {link : Linkage} {d : VarDecl},
      (link, d) ∈ (progOfTUs Libpsl.allFiles).globals → d.name = name → d = decl)
    (hdeclName : decl.name = name)
    (hdeclInit : decl.init? = some (.expr (.lit v .i32)))
    (hdeclRes : resolveDeclTy decl.ty decl.init? = decl.ty)
    (hdeclUnqual : decl.ty.unqual = .int k)
    (hdeclIntLike : decl.ty.isIntLike = true)
    (hdeclNotRo : decl.ty.isReadOnly = false)
    (hsrc : valAsInt? (ofIntCast .i32 v) = some (.i32, v))
    (htgt : valAsInt? (.int k (BitVec.ofInt k.bits v)) = some (k, v)) :
    ∃ b blk, prog.globalEnv.lookup name = some (b, decl.ty) ∧
      PrivateStaticScalarBlock prog b ∧
      b ≠ os0.errnoBlk ∧
      m0.blocks b = some blk ∧ blk.kind = .global ∧ blk.perm = .rw ∧
      Sem.readVal prog.tags m0 b 0 decl.ty = some (.int k (BitVec.ofInt k.bits v)) := by
  obtain ⟨eBid, mE, env1, m1, ns1, fnStat, m2, he, hg, hs, rfl, rfl, her, hgenv, hglobs⟩ :=
    initProg_stages hinit
  have hm01 : m0 = m1 := initStatics_mem_eq allFiles_noStatics hs
  obtain ⟨eblk, heblk, _, _⟩ := allocChecked_new_block_contents he
  have hprogTags : prog.tags = (progOfTUs Libpsl.allFiles).tags :=
    (VCGen.Call.initProg_progOfTUs hinit).1
  let P : BlockId → CTy → Mem → Prop := fun bid ty mem =>
    ty = decl.ty ∧ bid ≠ eBid ∧
    ∃ blk, mem.blocks bid = some blk ∧ blk.kind = .global ∧ blk.perm = .rw ∧
      Sem.readVal (progOfTUs Libpsl.allFiles).tags mem bid 0 decl.ty =
        some (.int k (BitVec.ofInt k.bits v))
  -- Track both `P` and `mem.blocks eBid = some eblk` across `initGlobs`.
  let Q : BlockId → CTy → Mem → Prop := fun bid ty mem =>
    P bid ty mem ∧ mem.blocks eBid = some eblk
  have hnew : ∀ {e : Env} {mem : Mem} {i n : Nat} {link : Linkage} {d : VarDecl}
      {bid : BlockId} {ty : CTy} {mm : Mem} {nn : Nat},
      (link, d) ∈ (progOfTUs Libpsl.allFiles).globals → d.name = name →
      mem.blocks eBid = some eblk →
      allocVarInit (progOfTUs Libpsl.allFiles) e mem gb lb i n d = some (bid, ty, mm, nn) →
        Q bid ty mm := by
    intro e mem i n link d bid ty mm nn hmember hname heM halloc
    have hd := hunique hmember hname
    subst d
    refine ⟨allocVarInit_int_scalar heM hdeclInit hdeclRes hdeclUnqual hdeclNotRo hsrc htgt halloc,
      allocVarInit_preserves_block heM halloc⟩
  have hkeep : ∀ {e : Env} {mem : Mem} {i n : Nat} {link : Linkage} {d : VarDecl}
      {bid : BlockId} {ty : CTy} {newBid : BlockId} {newTy : CTy} {mm : Mem} {nn : Nat},
      (link, d) ∈ (progOfTUs Libpsl.allFiles).globals → Q bid ty mem →
      allocVarInit (progOfTUs Libpsl.allFiles) e mem gb lb i n d =
        some (newBid, newTy, mm, nn) → Q bid ty mm := by
    intro e mem i n link d bid ty newBid newTy mm nn _ ⟨⟨hty, hne, blk, hblk, hkind, hperm, hrd⟩, heM⟩ halloc
    have hblk' := allocVarInit_preserves_block hblk halloc
    have hrd' : Sem.readVal (progOfTUs Libpsl.allFiles).tags mm bid 0 decl.ty =
        some (.int k (BitVec.ofInt k.bits v)) := by
      rw [readVal_eq_of_block_eq (m := mm) (n := mem) (by rw [hblk', hblk])]
      exact hrd
    exact ⟨⟨hty, hne, blk, hblk', hkind, hperm, hrd'⟩, allocVarInit_preserves_block heM halloc⟩
  -- Prove `eBid` stays live at every step of `initGlobs` and extract `Q` on `name`.
  have hwalk : ∀ {items : List (Linkage × VarDecl)} {idx ns : Nat} {e e' : Env}
      {mem mem' : Mem} {ns' : Nat},
      (∀ item ∈ items, item ∈ (progOfTUs Libpsl.allFiles).globals) →
      mem.blocks eBid = some eblk →
      (∀ {bid ty}, e.lookup name = some (bid, ty) → Q bid ty mem) →
      initProg.initGlobs gb lb (progOfTUs Libpsl.allFiles) idx ns e mem items =
        some (e', mem', ns') →
      ∀ {bid ty}, e'.lookup name = some (bid, ty) → Q bid ty mem' := by
    intro items
    induction items with
    | nil =>
      intro idx ns e e' mem mem' ns' _ _ hin hgo
      simp only [initProg.initGlobs, Option.some.injEq, Prod.mk.injEq] at hgo
      rcases hgo with ⟨rfl, rfl, rfl⟩
      exact hin
    | cons item rest ih =>
      intro idx ns e e' mem mem' ns' hsub heM hin hgo
      rcases item with ⟨link, d⟩
      unfold initProg.initGlobs at hgo
      split at hgo
      · exact ih (fun x hx => hsub x (.tail _ hx)) heM hin hgo
      · simp only [bind, Option.bind] at hgo
        cases ha : allocVarInit (progOfTUs Libpsl.allFiles)
            ((progOfTUs Libpsl.allFiles).globalFnScope d.name ++ e) mem gb lb idx ns d with
        | none => simp [ha] at hgo
        | some res =>
          rcases res with ⟨newBid, newTy, mNext, nsNext⟩
          simp only [ha] at hgo
          have heNext := allocVarInit_preserves_block heM ha
          refine fun {bid ty} => ih (fun x hx => hsub x (.tail _ hx)) heNext ?_ hgo
          intro bid' ty' hlk
          simp only [List.lookup] at hlk
          by_cases hdn : name = d.name
          · have hbeq : (name == d.name) = true := beq_iff_eq.mpr hdn
            simp only [hbeq] at hlk
            cases hlk
            exact hnew (hsub (link, d) (.head _)) hdn.symm heM ha
          · have hbeq : (name == d.name) = false := beq_false_of_ne hdn
            simp only [hbeq] at hlk
            exact hkeep (hsub (link, d) (.head _)) (hin hlk) ha
  have hin : ∀ {bid ty}, [("errno", eBid, .int .i32)].lookup name = some (bid, ty) → Q bid ty mE := by
    intro bid ty hlk
    simp [List.lookup, hnotErrno] at hlk
  have hQfinal : ∀ {bid ty}, gEnv.lookup name = some (bid, ty) → Q bid ty m1 :=
    fun {bid ty} => hwalk (fun _ h => h) heblk hin hg
  have hsome := initProg_global_lookup_isSome_of_mem hmem hinit
  obtain ⟨⟨bid, ty⟩, hbind⟩ := Option.isSome_iff_exists.mp hsome
  obtain ⟨⟨rfl, hne, blk, hblk1, hkind, hperm, hrd1⟩, _⟩ := hQfinal hbind
  have hbindProg : prog.globalEnv.lookup name = some (bid, decl.ty) := by rw [hgenv]; exact hbind
  have hpriv : PrivateStaticScalarBlock prog bid :=
    ⟨decl, decl.ty, hglobs ▸ hstaticDecl, hdeclIntLike, hdeclNotRo, hdeclName ▸ hbindProg⟩
  refine ⟨bid, blk, hbindProg, hpriv, by rw [her]; exact hne,
    by rw [hm01]; exact hblk1, hkind, hperm, ?_⟩
  rw [hprogTags, hm01]
  exact hrd1

private theorem linked_psl_global_decl {link : Linkage} {d : VarDecl}
    (hmem : (link, d) ∈ (progOfTUs Libpsl.allFiles).globals) :
    d = Libpsl.Lookup.lookupTU_global_multibyte_length_table ∨
    d = pslTU_global_kDafsa ∨
    d = pslTU_global__psl_file_time ∨
    d = pslTU_global__psl_nsuffixes ∨
    d = pslTU_global__psl_nexceptions ∨
    d = pslTU_global__psl_nwildcards ∨
    d = pslTU_global__psl_sha1_checksum ∨
    d = pslTU_global__psl_filename ∨
    d = pslTU_global_builtin_psl ∨
    d = pslTU_global__psl_dist_filename ∨
    d = pslTU_global_maxint := by
  rw [linked_globalEntries, psl_globalEntries] at hmem
  simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with h | h | h | h | h | h | h | h | h | h | h <;> cases h <;> simp

private theorem mem_linked_globals_names {name : String}
    (h : name = "_psl_file_time" ∨ name = "_psl_nsuffixes" ∨
      name = "_psl_nexceptions" ∨ name = "_psl_nwildcards") :
    name ∈ (progOfTUs Libpsl.allFiles).globals.map (fun item => item.2.name) := by
  rw [linked_globalEntries, psl_globalEntries]
  rcases h with rfl | rfl | rfl | rfl <;>
    simp [pslTU_global__psl_file_time, pslTU_global__psl_nsuffixes,
      pslTU_global__psl_nexceptions, pslTU_global__psl_nwildcards]

private theorem linked_static_mem {d : VarDecl}
    (h : d = pslTU_global__psl_file_time ∨ d = pslTU_global__psl_nsuffixes ∨
      d = pslTU_global__psl_nexceptions ∨ d = pslTU_global__psl_nwildcards) :
    (.static_, d) ∈ (progOfTUs Libpsl.allFiles).globals := by
  rw [linked_globalEntries, psl_globalEntries]
  rcases h with rfl | rfl | rfl | rfl <;> simp

private theorem unique_scalar_decl {name : String} {decl : VarDecl}
    (hd : (name = "_psl_file_time" ∧ decl = pslTU_global__psl_file_time) ∨
      (name = "_psl_nsuffixes" ∧ decl = pslTU_global__psl_nsuffixes) ∨
      (name = "_psl_nexceptions" ∧ decl = pslTU_global__psl_nexceptions) ∨
      (name = "_psl_nwildcards" ∧ decl = pslTU_global__psl_nwildcards))
    {link : Linkage} {d : VarDecl}
    (hmem : (link, d) ∈ (progOfTUs Libpsl.allFiles).globals) (hname : d.name = name) :
    d = decl := by
  rcases linked_psl_global_decl hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
  rcases hd with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
  first
  | rfl
  | (simp [Libpsl.Lookup.lookupTU_global_multibyte_length_table,
      pslTU_global_kDafsa, pslTU_global__psl_file_time, pslTU_global__psl_nsuffixes,
      pslTU_global__psl_nexceptions, pslTU_global__psl_nwildcards,
      pslTU_global__psl_sha1_checksum, pslTU_global__psl_filename,
      pslTU_global_builtin_psl, pslTU_global__psl_dist_filename, pslTU_global_maxint] at hname)

/-- `_psl_nsuffixes` is initialized as a private static `int` global with value `10231`. -/
theorem init_psl_nsuffixes {gb sb lb : Nat → UInt64} {eb : UInt64}
    {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (init : initProg Libpsl.allFiles gb sb lb eb = some (prog, gEnv, m0, os0)) :
    ∃ b blk, prog.globalEnv.lookup "_psl_nsuffixes" = some (b, .int .i32) ∧
      PrivateStaticScalarBlock prog b ∧ b ≠ os0.errnoBlk ∧
      m0.blocks b = some blk ∧ blk.kind = .global ∧ blk.perm = .rw ∧
      Sem.readVal prog.tags m0 b 0 (.int .i32) = some (.int .i32 (BitVec.ofInt 32 10231)) :=
  init_private_scalar (decl := pslTU_global__psl_nsuffixes) (k := .i32) (v := 10231) init
    (by decide) (mem_linked_globals_names (.inr (.inl rfl)))
    (linked_static_mem (.inr (.inl rfl)))
    (unique_scalar_decl (.inr (.inl ⟨rfl, rfl⟩)))
    rfl rfl rfl rfl rfl rfl (by decide) (by decide)

/-- `_psl_nexceptions` is initialized as a private static `int` global with value `8`. -/
theorem init_psl_nexceptions {gb sb lb : Nat → UInt64} {eb : UInt64}
    {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (init : initProg Libpsl.allFiles gb sb lb eb = some (prog, gEnv, m0, os0)) :
    ∃ b blk, prog.globalEnv.lookup "_psl_nexceptions" = some (b, .int .i32) ∧
      PrivateStaticScalarBlock prog b ∧ b ≠ os0.errnoBlk ∧
      m0.blocks b = some blk ∧ blk.kind = .global ∧ blk.perm = .rw ∧
      Sem.readVal prog.tags m0 b 0 (.int .i32) = some (.int .i32 (BitVec.ofInt 32 8)) :=
  init_private_scalar (decl := pslTU_global__psl_nexceptions) (k := .i32) (v := 8) init
    (by decide) (mem_linked_globals_names (.inr (.inr (.inl rfl))))
    (linked_static_mem (.inr (.inr (.inl rfl))))
    (unique_scalar_decl (.inr (.inr (.inl ⟨rfl, rfl⟩))))
    rfl rfl rfl rfl rfl rfl (by decide) (by decide)

/-- `_psl_nwildcards` is initialized as a private static `int` global with value `281`. -/
theorem init_psl_nwildcards {gb sb lb : Nat → UInt64} {eb : UInt64}
    {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (init : initProg Libpsl.allFiles gb sb lb eb = some (prog, gEnv, m0, os0)) :
    ∃ b blk, prog.globalEnv.lookup "_psl_nwildcards" = some (b, .int .i32) ∧
      PrivateStaticScalarBlock prog b ∧ b ≠ os0.errnoBlk ∧
      m0.blocks b = some blk ∧ blk.kind = .global ∧ blk.perm = .rw ∧
      Sem.readVal prog.tags m0 b 0 (.int .i32) = some (.int .i32 (BitVec.ofInt 32 281)) :=
  init_private_scalar (decl := pslTU_global__psl_nwildcards) (k := .i32) (v := 281) init
    (by decide) (mem_linked_globals_names (.inr (.inr (.inr rfl))))
    (linked_static_mem (.inr (.inr (.inr rfl))))
    (unique_scalar_decl (.inr (.inr (.inr ⟨rfl, rfl⟩))))
    rfl rfl rfl rfl rfl rfl (by decide) (by decide)

/-- `_psl_file_time` is initialized as a private static `time_t` (`i64`) global with value `1784989194`. -/
theorem init_psl_file_time {gb sb lb : Nat → UInt64} {eb : UInt64}
    {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (init : initProg Libpsl.allFiles gb sb lb eb = some (prog, gEnv, m0, os0)) :
    ∃ b blk, prog.globalEnv.lookup "_psl_file_time" =
        some (b, .typedef "time_t" (.typedef "__time_t" (.int .i64))) ∧
      PrivateStaticScalarBlock prog b ∧ b ≠ os0.errnoBlk ∧
      m0.blocks b = some blk ∧ blk.kind = .global ∧ blk.perm = .rw ∧
      Sem.readVal prog.tags m0 b 0 (.typedef "time_t" (.typedef "__time_t" (.int .i64))) =
        some (.int .i64 (BitVec.ofInt 64 1784989194)) :=
  init_private_scalar (decl := pslTU_global__psl_file_time) (k := .i64) (v := 1784989194) init
    (by decide) (mem_linked_globals_names (.inl rfl))
    (linked_static_mem (.inl rfl))
    (unique_scalar_decl (.inl ⟨rfl, rfl⟩))
    rfl rfl rfl rfl rfl rfl (by decide) (by decide)

/-! ## Complete `ApiCallSafeAt` for the three suffix counters -/

/-- Complete public safety for `psl_suffix_count` at any memory preserving private static scalars. -/
theorem psl_suffix_count_api_safe {gb sb lb : Nat → UInt64} {eb : UInt64}
    {prog : Prog} {gEnv : Env} {m0 m : Mem} {os0 : OSState}
    {isOpen : Libpsl.External.Stdio.OpenStream} {view : Libpsl.Contract.ApiView}
    {ext : ExtHandler}
    (init : initProg Libpsl.allFiles gb sb lb eb = some (prog, gEnv, m0, os0))
    (viewBound : ApiViewBound prog m0 os0 isOpen view)
    (hkeep : PrivateStaticScalarsKept prog m0 m) :
    ApiCallSafeAt prog gEnv ext view m psl_suffix_count_contract := by
  obtain ⟨b, blk, hlk, hpriv, _, hblk0, _, _, hrd0⟩ := init_psl_nsuffixes init
  have hblk : m.blocks b = some blk := hkeep b blk hpriv hblk0
  have hstat := initialized_static_env_empty (name := "psl_suffix_count") init
  exact Libpsl.Proof.psl_suffix_count_api_safe_of_ready init viewBound
    ⟨b, blk, BitVec.ofInt 32 10231, by simpa [hstat] using hlk, hblk, by
      rw [readVal_eq_of_block_eq (m := m) (n := m0) (by rw [hblk, hblk0])]; exact hrd0⟩

/-- Complete public safety for `psl_suffix_exception_count` at any memory preserving private static scalars. -/
theorem psl_suffix_exception_count_api_safe {gb sb lb : Nat → UInt64} {eb : UInt64}
    {prog : Prog} {gEnv : Env} {m0 m : Mem} {os0 : OSState}
    {isOpen : Libpsl.External.Stdio.OpenStream} {view : Libpsl.Contract.ApiView}
    {ext : ExtHandler}
    (init : initProg Libpsl.allFiles gb sb lb eb = some (prog, gEnv, m0, os0))
    (viewBound : ApiViewBound prog m0 os0 isOpen view)
    (hkeep : PrivateStaticScalarsKept prog m0 m) :
    ApiCallSafeAt prog gEnv ext view m psl_suffix_exception_count_contract := by
  obtain ⟨b, blk, hlk, hpriv, _, hblk0, _, _, hrd0⟩ := init_psl_nexceptions init
  have hblk : m.blocks b = some blk := hkeep b blk hpriv hblk0
  have hstat := initialized_static_env_empty (name := "psl_suffix_exception_count") init
  exact Libpsl.Proof.psl_suffix_exception_count_api_safe_of_ready init viewBound
    ⟨b, blk, BitVec.ofInt 32 8, by simpa [hstat] using hlk, hblk, by
      rw [readVal_eq_of_block_eq (m := m) (n := m0) (by rw [hblk, hblk0])]; exact hrd0⟩

/-- Complete public safety for `psl_suffix_wildcard_count` at any memory preserving private static scalars. -/
theorem psl_suffix_wildcard_count_api_safe {gb sb lb : Nat → UInt64} {eb : UInt64}
    {prog : Prog} {gEnv : Env} {m0 m : Mem} {os0 : OSState}
    {isOpen : Libpsl.External.Stdio.OpenStream} {view : Libpsl.Contract.ApiView}
    {ext : ExtHandler}
    (init : initProg Libpsl.allFiles gb sb lb eb = some (prog, gEnv, m0, os0))
    (viewBound : ApiViewBound prog m0 os0 isOpen view)
    (hkeep : PrivateStaticScalarsKept prog m0 m) :
    ApiCallSafeAt prog gEnv ext view m psl_suffix_wildcard_count_contract := by
  obtain ⟨b, blk, hlk, hpriv, _, hblk0, _, _, hrd0⟩ := init_psl_nwildcards init
  have hblk : m.blocks b = some blk := hkeep b blk hpriv hblk0
  have hstat := initialized_static_env_empty (name := "psl_suffix_wildcard_count") init
  exact Libpsl.Proof.psl_suffix_wildcard_count_api_safe_of_ready init viewBound
    ⟨b, blk, BitVec.ofInt 32 281, by simpa [hstat] using hlk, hblk, by
      rw [readVal_eq_of_block_eq (m := m) (n := m0) (by rw [hblk, hblk0])]; exact hrd0⟩

/-! ## `psl_builtin_file_time`: SepLogic body + complete `ApiCallSafeAt` -/

private abbrev timeTy : CTy := .typedef "time_t" (.typedef "__time_t" (.int .i64))

private def fileTimeSpec : FnSpec where
  paramTys := []
  retTy := timeTy
  pre := fun _ args h => args = [] ∧ sepList [] h
  post := fun _ _ rv h => (∃ x : BitVec 64, rv = .int .i64 x) ∧ sepList [] h

theorem psl_builtin_file_time_body {prog : Prog} {ext : ExtHandler} {G : PMem}
    {b : BlockId} {x : BitVec 64}
    (hlook : (prog.fnStatics "psl_builtin_file_time" ++ prog.globalEnv).lookup "_psl_file_time" =
      some (b, timeTy))
    (hval : FVal prog.tags G b timeTy (.int .i64 x))
    (n : Nat) :
    BodyValid prog strictPointerConfig ext G n "psl_builtin_file_time"
      pslTU_fn_psl_builtin_file_time fileTimeSpec := by
  c_intro
  obtain ⟨rfl, hl⟩ := hpre
  have hF := hval.mono hG
  refine body_enter (atoms0 := []) rfl rfl trivial hco hH hl ?_
  intro m1 hS
  c_steps
  c_read_global hF
  c_steps
  c_exit (fun _ hl => ⟨⟨_, rfl⟩, hl⟩)

/-- Complete public safety for `psl_builtin_file_time` at any memory preserving private static scalars. -/
theorem psl_builtin_file_time_api_safe {gb sb lb : Nat → UInt64} {eb : UInt64}
    {prog : Prog} {gEnv : Env} {m0 m : Mem} {os0 : OSState}
    {view : Libpsl.Contract.ApiView} {ext : ExtHandler}
    (init : initProg Libpsl.allFiles gb sb lb eb = some (prog, gEnv, m0, os0))
    (hkeep : PrivateStaticScalarsKept prog m0 m) :
    ApiCallSafeAt prog gEnv ext view m psl_builtin_file_time_contract := by
  obtain ⟨b, blk, hlk, hpriv, _, hblk0, _, _, hrd0⟩ := init_psl_file_time init
  have hblk : m.blocks b = some blk := hkeep b blk hpriv hblk0
  have hstat := initialized_static_env_empty (name := "psl_builtin_file_time") init
  have hlook : (prog.fnStatics "psl_builtin_file_time" ++ prog.globalEnv).lookup "_psl_file_time" =
      some (b, timeTy) := by simpa [hstat] using hlk
  have hprog := VCGen.Call.initProg_progOfTUs init
  have hfn : prog.fns "psl_builtin_file_time" = some pslTU_fn_psl_builtin_file_time := by
    rw [hprog.2.1, C99.Sem.progOfTUs, Libpsl.Proof.allFiles_noFunctionAliases]; rfl
  have hproto : prog.fnProtos "psl_builtin_file_time" =
      some (fileTimeSpec.retTy, fileTimeSpec.paramTys, fileTimeSpec.variadic) := by
    rw [hprog.2.2.1, C99.Sem.progOfTUs, Libpsl.Proof.allFiles_noFunctionAliases]; rfl
  let G : PMem := PMem.single b blk
  have hGval : FVal prog.tags G b timeTy (.int .i64 (BitVec.ofInt 64 1784989194)) :=
    fval_of_readVal (by simp [G]) hblk0 hrd0
  refine apiCallSafe_of_pure_body (G := G) (S := fileTimeSpec)
    init rfl hfn hproto ⟨rfl, rfl, rfl⟩ rfl rfl (by simp [fileTimeSpec])
    (fun ext' n => psl_builtin_file_time_body hlook hGval n) ?_
  intro os args herrno _ htyped
  have hnil : args = [] := List.eq_nil_of_length_eq_zero htyped.1
  subst args
  refine ⟨(), PMem.empty, ⟨rfl, rfl⟩, (fun _ _ hb => by cases hb), trivial, ?_, ?_, ?_⟩
  · intro b' blk' hb'
    simp only [G, PMem.single] at hb'
    split at hb'
    · rename_i heq
      cases hb'
      subst heq
      exact ⟨hblk, by simp [psl_builtin_file_time_contract]⟩
    · cases hb'
  · rintro rv h' m' ⟨⟨x, rfl⟩, _⟩
    exact .inr ⟨_, C99.Logic.castVal_int_self (k := .i64) x rfl⟩
  · rintro ret m' ⟨rv, h', ⟨⟨x, rfl⟩, _⟩, _, hcast⟩
    simp only [fileTimeSpec, timeTy, CTy.isVoid, CTy.unqual, Bool.false_eq_true, ↓reduceIte] at hcast
    rw [C99.Logic.castVal_int_self (ty := timeTy) (k := .i64) x rfl] at hcast
    cases hcast
    simp [psl_builtin_file_time_contract]

end Libpsl.Proof.Psl
