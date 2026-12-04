import Libpsl.Proof.Handles.FreeString
import Libpsl.Proof.Handles.FreeStatic
import Libpsl.Proof.Handles.FreeContext
import Libpsl.Proof.Psl.ApiView
import C99.Proof.InitContents
import SepLogic.Layout
import VCGen.AutoCore
import VCGen.Call
import VCGen.LibcSpecs

/-!
# Complete Public API Safety for `psl_free` (`Libpsl.Proof.Handles.FreeApi`)

Closes the public `psl_free_contract` (`ApiCallSafeAt`) for all three valid input cases:
- `psl = NULL` (delegates to `FreeStatic.free_static_call`)
- `psl = &builtin_psl` (delegates to `FreeStatic.free_static_call`, plus proof that the
  zero-initialized global `builtin_psl` owns no heap blocks in `contextBlockSet`)
- `loadedContextValid` (verifies `vector_free` with an explicit loop invariant and measure
  and composes it with `free(psl->dafsa)` and `free(psl)` via `VCGen.CallSpec.of_vcFn` and
  `WPTerm.callState_of_vcFn`).
-/

namespace Libpsl.Proof.Handles

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Proof.ExtLibc VCGen VCGen.Call Libpsl.Psl Libpsl.Spec Libpsl.Contract

set_option maxRecDepth 2000000
set_option maxHeartbeats 2000000

/-! ## 1. Layout, Linkage, and Zero-Initialized `builtin_psl` Facts -/

private theorem freeLayoutFacts :
    fieldLayout? (progOfTUs Libpsl.allFiles).tags ctxTy "suffixes" = some (0, .ptr vectorTy) ∧
    fieldLayout? (progOfTUs Libpsl.allFiles).tags ctxTy "dafsa" = some (8, .ptr (.int .u8)) ∧
    fieldLayout? (progOfTUs Libpsl.allFiles).tags vectorTy "entry" = some (8, .ptr entryPtrTy) ∧
    fieldLayout? (progOfTUs Libpsl.allFiles).tags vectorTy "cur" = some (20, .int .i32) ∧
    sizeofTy (progOfTUs Libpsl.allFiles).tags entryPtrTy = 8 := by
  let tags := (progOfTUs Libpsl.allFiles).tags
  have hctx : C99.Logic.HasLayout tags (.structTy "psl_ctx_st")
      ⟨40, 8, [("suffixes", 0, .ptr vectorTy), ("dafsa", 8, .ptr (.int .u8))]⟩ :=
    C99.Logic.hasLayout_of_tags 4 rfl ⟨_, rfl⟩ rfl
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact hctx.field "suffixes" 0 (.ptr vectorTy) rfl
  · exact hctx.field "dafsa" 8 (.ptr (.int .u8)) rfl
  · simp [vectorTy, fieldLayout?, CTy.unqual, findStructField, sizeofTy, alignofTy]; decide
  · simp [vectorTy, fieldLayout?, CTy.unqual, findStructField, sizeofTy, alignofTy]; decide
  · simp [entryPtrTy, sizeofTy]

private theorem allFiles_no_free_or_vecfree_global :
    "free" ∉ (progOfTUs Libpsl.allFiles).globals.map (fun item => item.2.name) ∧
    "vector_free" ∉ (progOfTUs Libpsl.allFiles).globals.map (fun item => item.2.name) := by
  rw [Libpsl.Proof.linked_globalEntries, List.map_append, Libpsl.Proof.psl_globalNames]
  simp [Libpsl.Lookup.lookupTU_global_multibyte_length_table]

private theorem initGlobs_lookup_none' {prog : Prog} {base strBase : Nat → UInt64}
    {idx ns : Nat} {env env' : Env} {m m' : Mem} {ns' : Nat}
    {items : List (Linkage × VarDecl)} {name : String}
    (hnot : name ∉ items.map (fun item => item.2.name))
    (hbase : env.lookup name = none)
    (hinit : Sem.initProg.initGlobs base strBase prog idx ns env m items = some (env', m', ns')) :
    env'.lookup name = none := by
  induction items generalizing idx ns env env' m m' ns' with
  | nil =>
      simp only [Sem.initProg.initGlobs, Option.some.injEq, Prod.mk.injEq] at hinit
      obtain ⟨rfl, rfl, rfl⟩ := hinit
      exact hbase
  | cons item rest ih =>
      rcases item with ⟨link, d⟩
      simp only [List.map_cons, List.mem_cons, not_or] at hnot
      unfold Sem.initProg.initGlobs at hinit
      simp only [bind, Option.bind] at hinit
      split at hinit
      · exact ih hnot.2 hbase hinit
      · split at hinit
        · cases hinit
        · next a halloc =>
            rcases a with ⟨bid, ty, m1, ns1⟩
            change Sem.initProg.initGlobs base strBase prog (idx + 1) ns1
              ((d.name, bid, ty) :: env) m1 rest = some (env', m', ns') at hinit
            have hbase' : ((d.name, bid, ty) :: env).lookup name = none := by
              simp [List.lookup_cons, hnot.1, hbase]
            exact ih hnot.2 hbase' hinit

private theorem psl_free_linkage {gb sb lb : Nat → UInt64} {eb : UInt64}
    {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (hinit : initProg Libpsl.allFiles gb sb lb eb = some (prog, gEnv, m0, os0)) :
    prog.fns "free" = none ∧
    prog.fns "vector_free" = some pslTU_fn_vector_free ∧
    prog.fns "psl_free" = some pslTU_fn_psl_free ∧
    prog.fnProtos "free" = some (.void, [.ptr .void], false) ∧
    prog.fnProtos "vector_free" = some (pslTU_fn_vector_free.retTy,
      pslTU_fn_vector_free.params.map (·.ty), false) ∧
    prog.fnProtos "psl_free" = some (pslTU_fn_psl_free.retTy,
      pslTU_fn_psl_free.params.map (·.ty), false) ∧
    Sem.enumConst? prog.tags "free" = none ∧
    Sem.enumConst? prog.tags "vector_free" = none ∧
    (prog.fnStatics "vector_free" ++ prog.globalEnv).lookup "free" = none ∧
    (prog.fnStatics "psl_free" ++ prog.globalEnv).lookup "free" = none ∧
    (prog.fnStatics "psl_free" ++ prog.globalEnv).lookup "vector_free" = none := by
  have hp := VCGen.Call.initProg_progOfTUs hinit
  obtain ⟨eBid, mE, env1, m1, ns1, fnStat, m2, _, hg, _, _, _, _, hglobalEnv, _⟩ :=
    Libpsl.Proof.initProg_stages hinit
  have hnoFree : prog.globalEnv.lookup "free" = none := by
    rw [hglobalEnv]
    exact initGlobs_lookup_none' allFiles_no_free_or_vecfree_global.1 (by simp [List.lookup]) hg
  have hnoVF : prog.globalEnv.lookup "vector_free" = none := by
    rw [hglobalEnv]
    exact initGlobs_lookup_none' allFiles_no_free_or_vecfree_global.2 (by simp [List.lookup]) hg
  have hstVF : prog.fnStatics "vector_free" = [] :=
    Libpsl.Proof.initialized_static_env_empty hinit
  have hstPF : prog.fnStatics "psl_free" = [] :=
    Libpsl.Proof.initialized_static_env_empty hinit
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hp.2.1]; decide
  · rw [hp.2.1]; rfl
  · rw [hp.2.1]; rfl
  · rw [hp.2.2.1]; rfl
  · rw [hp.2.2.1]; rfl
  · rw [hp.2.2.1]; rfl
  · rw [hp.1]
    simp [Sem.progOfTUs, Sem.progOfScopedTUs, Libpsl.allFiles, Libpsl.lookupFiles,
      Libpsl.Psl.libcABI, Libpsl.Lookup.lookupTU, Libpsl.Psl.pslTU,
      Sem.enumConst?, Sem.enumConst?.scan, collectTagEnv]
  · rw [hp.1]
    simp [Sem.progOfTUs, Sem.progOfScopedTUs, Libpsl.allFiles, Libpsl.lookupFiles,
      Libpsl.Psl.libcABI, Libpsl.Lookup.lookupTU, Libpsl.Psl.pslTU,
      Sem.enumConst?, Sem.enumConst?.scan, collectTagEnv]
  · rw [hstVF]; simpa using hnoFree
  · rw [hstPF]; simpa using hnoFree
  · rw [hstPF]; simpa using hnoVF

private theorem builtin_decl_of_mem {link : Linkage} {d : VarDecl}
    (hmem : (link, d) ∈ (progOfTUs Libpsl.allFiles).globals)
    (hname : d.name = "builtin_psl") : d = pslTU_global_builtin_psl := by
  rw [Libpsl.Proof.linked_globalEntries] at hmem
  rcases List.mem_append.mp hmem with htable | hpsl
  · simp only [List.mem_singleton] at htable
    cases htable; simp [Lookup.lookupTU_global_multibyte_length_table] at hname
  · rw [Libpsl.Proof.psl_globalEntries] at hpsl
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hpsl
    rcases hpsl with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9
    · cases h0; simp [pslTU_global_kDafsa] at hname
    · cases h1; simp [pslTU_global__psl_file_time] at hname
    · cases h2; simp [pslTU_global__psl_nsuffixes] at hname
    · cases h3; simp [pslTU_global__psl_nexceptions] at hname
    · cases h4; simp [pslTU_global__psl_nwildcards] at hname
    · cases h5; simp [pslTU_global__psl_sha1_checksum] at hname
    · cases h6; simp [pslTU_global__psl_filename] at hname
    · cases h7; rfl
    · cases h8; simp [pslTU_global__psl_dist_filename] at hname
    · cases h9; simp [pslTU_global_maxint] at hname

private theorem allocVarInit_noInit_zeroBytes' {prog : Prog} {env : Env} {m m' : Mem}
    {base strBase : Nat → UInt64} {idx ns ns' : Nat} {d : VarDecl}
    {bid : BlockId} {ty : CTy} (hno : d.init? = none)
    (hinit : allocVarInit prog env m base strBase idx ns d = some (bid, ty, m', ns')) :
    ∃ blk, m'.blocks bid = some blk ∧ blk.kind = .global ∧
      (blk.perm = .ro ↔ (resolveDeclTy d.ty none).isReadOnly = true) ∧
      ∀ i, blk.bytes i = .byte 0 := by
  have hbody := hinit
  unfold allocVarInit at hbody
  simp only [hno, bind, Option.bind, pure, Pure.pure] at hbody
  cases ha : allocChecked m (max 1 (sizeofTy prog.tags (resolveDeclTy d.ty none)))
      (max 1 (alignofTy prog.tags (resolveDeclTy d.ty none))) .rw .global (base idx)
      (fun _ => .byte 0) with
  | none => simp [ha] at hbody
  | some pair =>
      rcases pair with ⟨bid0, m1⟩
      simp only [ha, Option.some.injEq, Prod.mk.injEq] at hbody
      rcases hbody with ⟨rfl, rfl, rfl, rfl⟩
      obtain ⟨blk, hb, _, _, hperm, hkind, _, hzero⟩ :=
        C99.Proof.allocChecked_new_block_contents ha
      let outBlk : Block := if (resolveDeclTy d.ty none).isReadOnly then
        { blk with perm := .ro } else blk
      refine ⟨outBlk, ?_, ?_, ?_, ?_⟩
      · by_cases hro : (resolveDeclTy d.ty none).isReadOnly = true <;>
          simp [outBlk, hb, hro]
      · by_cases hro : (resolveDeclTy d.ty none).isReadOnly = true <;>
          simp [outBlk, hkind, hro]
      · by_cases hro : (resolveDeclTy d.ty none).isReadOnly = true <;>
          simp [outBlk, hro, hperm]
      · intro i
        by_cases hro : (resolveDeclTy d.ty none).isReadOnly = true <;>
          simp [outBlk, hro, hzero i]

private theorem initStatics_mem_eq {sb lb : Nat → UInt64} {prog0 : Prog} {gEnv : Env}
    {idx ns : Nat} {m m' : Mem} {acc acc' : List (String × Env)} {fns : List FnDef}
    (hno : ∀ f ∈ fns, collectFnStatics f.body = [])
    (hinit : initProg.initStatics sb lb prog0 gEnv idx ns m acc fns = some (acc', m')) :
    m' = m := by
  induction fns generalizing idx ns m m' acc acc' with
  | nil =>
      simp only [initProg.initStatics, Option.some.injEq, Prod.mk.injEq] at hinit
      exact hinit.2.symm
  | cons f rest ih =>
      unfold initProg.initStatics at hinit
      rw [hno f (.head _)] at hinit
      simp only [List.foldlM_nil, bind, Option.bind, pure, Pure.pure] at hinit
      exact ih (fun g hg => hno g (.tail _ hg)) hinit

private theorem init_builtin_psl_zeroBytes {gb sb lb : Nat → UInt64} {eb : UInt64}
    {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (hinit : initProg Libpsl.allFiles gb sb lb eb = some (prog, gEnv, m0, os0)) :
    ∀ b ty, (prog.fnStatics "psl_free" ++ prog.globalEnv).lookup "builtin_psl" = some (b, ty) →
      ∃ blk, m0.blocks b = some blk ∧ blk.kind = .global ∧ blk.perm = .ro ∧
        ∀ i, blk.bytes i = .byte 0 := by
  obtain ⟨eBid, mE, env1, m1, ns1, fnStat, m2, _, hg, hs, _, hm02, _, hglobalEnv, _⟩ :=
    Libpsl.Proof.initProg_stages hinit
  have hm01 : m0 = m1 := hm02.trans (initStatics_mem_eq Libpsl.Proof.allFiles_noStatics hs)
  let P : BlockId → CTy → Mem → Prop := fun b ty mem =>
    (∃ blk, mem.blocks b = some blk ∧ blk.kind = .global ∧ blk.perm = .ro ∧
      ∀ i, blk.bytes i = .byte 0) ∧ ty = ty
  have hnew : ∀ {e : Env} {mem : Mem} {i n : Nat} {link : Linkage} {d : VarDecl}
      {bid : BlockId} {ty : CTy} {mm : Mem} {nn : Nat},
      (link, d) ∈ (progOfTUs Libpsl.allFiles).globals → d.name = "builtin_psl" →
      allocVarInit (progOfTUs Libpsl.allFiles) e mem gb lb i n d = some (bid, ty, mm, nn) →
      P bid ty mm := by
    intro e mem i n link d bid ty mm nn hmem hname halloc
    have hd : d = pslTU_global_builtin_psl := builtin_decl_of_mem hmem hname
    have hno : d.init? = none := by rw [hd]; rfl
    have hro : (resolveDeclTy d.ty none).isReadOnly = true := by rw [hd]; rfl
    obtain ⟨blk, hblk, hkind, hperm, hzero⟩ := allocVarInit_noInit_zeroBytes' hno halloc
    exact ⟨⟨blk, hblk, hkind, hperm.mpr hro, hzero⟩, rfl⟩
  have hkeep : ∀ {e : Env} {mem : Mem} {i n : Nat} {link : Linkage} {d : VarDecl}
      {bid : BlockId} {ty : CTy} {newBid : BlockId} {newTy : CTy} {mm : Mem} {nn : Nat},
      (link, d) ∈ (progOfTUs Libpsl.allFiles).globals → P bid ty mem →
      allocVarInit (progOfTUs Libpsl.allFiles) e mem gb lb i n d = some (newBid, newTy, mm, nn) →
      P bid ty mm := by
    intro e mem i n link d bid ty newBid newTy mm nn _ hP halloc
    obtain ⟨⟨blk, hblk, hkind, hperm, hzero⟩, _⟩ := hP
    exact ⟨⟨blk, C99.Proof.allocVarInit_preserves_block hblk halloc, hkind, hperm, hzero⟩, rfl⟩
  have hin : ∀ {bid : BlockId} {ty : CTy},
      [("errno", eBid, CTy.int .i32)].lookup "builtin_psl" = some (bid, ty) → P bid ty mE := by
    intro _ _ h; simp [List.lookup] at h
  have hPfinal : ∀ {bid : BlockId} {ty : CTy},
      prog.globalEnv.lookup "builtin_psl" = some (bid, ty) → P bid ty m1 := by
    intro bid ty hlk
    rw [hglobalEnv] at hlk
    exact C99.Proof.initGlobs_binding_property (P := P) hnew hkeep hin hg hlk
  have hst : prog.fnStatics "psl_free" = [] := Libpsl.Proof.initialized_static_env_empty hinit
  intro b ty hlook
  rw [hst, List.nil_append] at hlook
  obtain ⟨⟨blk, hblk, hkind, hperm, hzero⟩, _⟩ := hPfinal hlook
  exact ⟨blk, hm01 ▸ hblk, hkind, hperm, hzero⟩

private theorem readVal_ptr_zeroBytes {tags : TypeEnv} {m : Mem} {b : BlockId} {off : Int64}
    {ty inner : CTy} {blk : Block} {v : Val}
    (hb : m.blocks b = some blk) (hzero : ∀ i, blk.bytes i = .byte 0)
    (hunq : ty.unqual = .ptr inner)
    (hrd : Sem.readVal tags m b off ty = some v) : v = .null := by
  unfold Sem.readVal at hrd
  rw [hunq] at hrd
  simp only [hb, bind, Option.bind, pure, Pure.pure] at hrd
  split at hrd
  · cases hrd
  · cases hrb : m.readBytes b off 8 with
    | none => simp [hrb] at hrd
    | some bs =>
        rw [hrb] at hrd
        have hall : bs.all (· == MemByte.byte 0) = true := by
          unfold Mem.readBytes at hrb
          rw [hb] at hrb
          simp only [bind, Option.bind, pure, Pure.pure] at hrb
          split at hrb
          · cases hrb
          · simp only [Option.some.injEq] at hrb
            subst bs
            simp [List.all_map, hzero]
        have hlen : bs.length = 8 := by
          unfold Mem.readBytes at hrb
          rw [hb] at hrb
          simp only [bind, Option.bind, pure, Pure.pure] at hrb
          split at hrb
          · cases hrb
          · simp only [Option.some.injEq] at hrb
            subst bs; simp
        have hdec : Mem.decodePtr bs = some .null := by
          unfold Mem.decodePtr
          simp [hlen, hall]
        simp only [hdec, Option.some.injEq] at hrd
        exact hrd.symm

private theorem contextBlockSet_null_empty (tags : TypeEnv) (m : Mem) (b : BlockId) :
    ¬ contextBlockSet tags m .null b := by
  rintro ⟨hcb, _⟩
  rcases hcb with h | ⟨_, h, _⟩ | ⟨_, _, _, _, h, _⟩ | ⟨_, _, _, _, _, h, _⟩ | ⟨_, _, h, _⟩
  · cases h
  · simp [field?] at h
  · simp [field?] at h
  · simp [field?] at h
  · simp [field?] at h

private theorem contextBlockSet_builtin_empty {tags : TypeEnv} {m : Mem} {bBuiltin : BlockId}
    {blk : Block}
    (htags : tags = (progOfTUs Libpsl.allFiles).tags)
    (hb : m.blocks bBuiltin = some blk) (hkind : blk.kind = .global)
    (hzero : ∀ i, blk.bytes i = .byte 0) :
    ∀ b, ¬ contextBlockSet tags m (.ptr bBuiltin 0) b := by
  have ⟨hSuf, hDaf, _, _, _⟩ := freeLayoutFacts
  rw [← htags] at hSuf hDaf
  intro b ⟨hcb, blkB, hbB, hheapB⟩
  rcases hcb with h | ⟨v, hf, hv⟩ | ⟨v, _, _, _, hf, hmax, _⟩ |
      ⟨v, _, _, _, _, hf, hcur, _⟩ | ⟨data, _, hf, _, hd⟩
  · cases h; rw [hb] at hbB; cases hbB; simp [hkind] at hheapB
  · simp only [field?, hSuf, bind, Option.bind] at hf
    have hnull := readVal_ptr_zeroBytes hb hzero (by rfl) hf
    rw [hnull] at hv; cases hv
  · simp only [field?, hSuf, bind, Option.bind] at hf
    have hnull := readVal_ptr_zeroBytes hb hzero (by rfl) hf
    subst v; simp [natField?, field?] at hmax
  · simp only [field?, hSuf, bind, Option.bind] at hf
    have hnull := readVal_ptr_zeroBytes hb hzero (by rfl) hf
    subst v; simp [natField?, field?] at hcur
  · simp only [field?, hDaf, bind, Option.bind] at hf
    have hnull := readVal_ptr_zeroBytes hb hzero (by rfl) hf
    rw [hnull] at hd; cases hd

/-! ## 2. Block-Preservation Helpers for `readVal` / `field?` / `vectorReadable` -/

private theorem readVal_of_blocks_eq {tags : TypeEnv} {m1 m2 : Mem} {b : BlockId} {off : Int64}
    {ty : CTy} (heq : m2.blocks b = m1.blocks b) :
    Sem.readVal tags m2 b off ty = Sem.readVal tags m1 b off ty := by
  unfold Sem.readVal Mem.readBytes
  rw [heq]

private theorem field?_of_blocks_eq {tags : TypeEnv} {m1 m2 : Mem} {b : BlockId} {off : Int64}
    {ty : CTy} {name : String} (heq : m2.blocks b = m1.blocks b) :
    field? tags m2 (.ptr b off) ty name = field? tags m1 (.ptr b off) ty name := by
  unfold field?
  cases fieldLayout? tags ty name with
  | none => rfl
  | some p => exact readVal_of_blocks_eq heq

private theorem natField?_of_blocks_eq {tags : TypeEnv} {m1 m2 : Mem} {b : BlockId} {off : Int64}
    {ty : CTy} {name : String} (heq : m2.blocks b = m1.blocks b) :
    natField? tags m2 (.ptr b off) ty name = natField? tags m1 (.ptr b off) ty name := by
  unfold natField?
  rw [field?_of_blocks_eq heq]

private theorem vectorSlot?_of_blocks_eq {tags : TypeEnv} {m1 m2 : Mem} {ab : BlockId}
    {off : Int64} {i : Nat} (heq : m2.blocks ab = m1.blocks ab) :
    vectorSlot? tags m2 (.ptr ab off) i = vectorSlot? tags m1 (.ptr ab off) i := by
  unfold vectorSlot?
  exact readVal_of_blocks_eq heq

/-! ## 3. Ownership Predicate and Annotated `vector_free` Verification -/

/-- Heap blocks owned by a vector `sv` (`sv = .null` owns nothing; `sv = .ptr vb 0` owns `vb`,
its entry array `ab`, and all `count` rule entries `entry[i]`). -/
def vecOwned (tags : TypeEnv) (m : Mem) (sv : Val) (b : BlockId) : Prop :=
  (sv = .ptr b 0) ∨
  (∃ entries, field? tags m sv vectorTy "entry" = some entries ∧ entries = .ptr b 0) ∨
  (∃ count entries i rule,
    natField? tags m sv vectorTy "cur" = some count ∧
    field? tags m sv vectorTy "entry" = some entries ∧
    i < count ∧ vectorSlot? tags m entries i = some rule ∧ rule = .ptr b 0)

/-- Precondition for `vector_free(psl_vector_t **v)` called with `&psl->suffixes`. -/
def vectorFreePre (tags : TypeEnv) (m : Mem) (_ : OSState) (args : List Val) : Prop :=
  ∃ cb cblk sv,
    args = [.ptr cb 0] ∧
    m.blocks cb = some cblk ∧ cblk.kind = .heap ∧
    Sem.readVal tags m cb 0 (.ptr vectorTy) = some sv ∧
    (sv = .null ∨
      (vectorReadable tags m sv ∧
       (∀ vb, blockAtZero? sv = some vb → vb ≠ cb) ∧
       (∀ entries eb, field? tags m sv vectorTy "entry" = some entries →
         blockAtZero? entries = some eb → eb ≠ cb) ∧
       (∀ count entries i rule rb,
         natField? tags m sv vectorTy "cur" = some count →
         field? tags m sv vectorTy "entry" = some entries →
         i < count → vectorSlot? tags m entries i = some rule →
         blockAtZero? rule = some rb → rb ≠ cb)))

/-- Postcondition for `vector_free`: frees every block in `vecOwned` and leaves all other
blocks (including `cb` and all stack/global blocks) unchanged. -/
def vectorFreePost (tags : TypeEnv) (m : Mem) (os : OSState) (args : List Val)
    (rv : Val) (m' : Mem) (os' : OSState) : Prop :=
  rv = .void ∧ os' = os ∧ m.nextBlock ≤ m'.nextBlock ∧
  ∀ cb sv, args = [.ptr cb 0] →
    Sem.readVal tags m cb 0 (.ptr vectorTy) = some sv →
    (∀ b, vecOwned tags m sv b → m'.blocks b = none) ∧
    (∀ b, ¬ vecOwned tags m sv b → m'.blocks b = m.blocks b)

/-- Loop invariant for `for (it = 0; it < (*v)->cur; it++) free((*v)->entry[it]);`. -/
private def vecFreeLoopInv (tags : TypeEnv) (initial : SymState) (nFuel : Nat)
    (s : SymState) : Prop :=
  ∃ (cb vb ab : BlockId) (cap count : Nat) (curBv : BitVec IntKind.i32.bits) (k : Nat),
    RegEnv.lookup initial.regs "v" = some (.ptr cb 0, .ptr (.ptr vectorTy)) ∧
    s.regs = [("it", .int .i32 (BitVec.ofNat IntKind.i32.bits k), .int .i32), ("v", .ptr cb 0, .ptr (.ptr vectorTy))] ∧
    s.stack = [] ∧
    s.os = initial.os ∧
    initial.mem.nextBlock ≤ s.mem.nextBlock ∧
    vectorReadable tags initial.mem (.ptr vb 0) ∧
    Sem.readVal tags initial.mem cb 0 (.ptr vectorTy) = some (.ptr vb 0) ∧
    field? tags initial.mem (.ptr vb 0) vectorTy "entry" = some (.ptr ab 0) ∧
    field? tags initial.mem (.ptr vb 0) vectorTy "cur" = some (.int .i32 curBv) ∧
    0 ≤ curBv.toInt ∧ curBv.toInt.toNat = count ∧
    natField? tags initial.mem (.ptr vb 0) vectorTy "max" = some cap ∧
    count ≤ cap ∧ vb ≠ ab ∧ vb ≠ cb ∧ ab ≠ cb ∧
    (∃ blk, initial.mem.blocks ab = some blk ∧ blk.kind = .heap ∧
      Mem.inBounds blk 0 (cap * sizeofTy tags entryPtrTy) = true ∧
      Mem.isAligned blk 0 (alignofTy tags entryPtrTy) = true) ∧
    (∀ i, i < count → ∃ rb rblk,
      vectorSlot? tags initial.mem (.ptr ab 0) i = some (.ptr rb 0) ∧
      initial.mem.blocks rb = some rblk ∧ rblk.kind = .heap ∧
      rb ≠ vb ∧ rb ≠ ab ∧ rb ≠ cb ∧
      ∀ j, j < i → ∀ prev, vectorSlot? tags initial.mem (.ptr ab 0) j = some prev →
        prev ≠ .ptr rb 0) ∧
    k ≤ count ∧ nFuel = count - k ∧
    (∀ i, i < k → ∀ rb, vectorSlot? tags initial.mem (.ptr ab 0) i = some (.ptr rb 0) →
      s.mem.blocks rb = none) ∧
    (∀ x, (∀ i, i < k → vectorSlot? tags initial.mem (.ptr ab 0) i ≠ some (.ptr x 0)) →
      s.mem.blocks x = initial.mem.blocks x)

/-- Loop measure `cur - it`. -/
private def vecFreeLoopMeas (tags : TypeEnv) (s : SymState) : Nat :=
  match RegEnv.lookup s.regs "v", RegEnv.lookup s.regs "it" with
  | some (.ptr cb co, _), some (.int .i32 itBv, _) =>
      if co == 0 then
        match Sem.readVal tags s.mem cb 0 (.ptr vectorTy) with
        | some (.ptr vb vo) =>
            if vo == 0 then
              match natField? tags s.mem (.ptr vb 0) vectorTy "cur" with
              | some count => count - itBv.toNat
              | none => 0
            else 0
        | _ => 0
      else 0
  | _, _ => 0

private def vectorFreeAnnCfg (tags : TypeEnv) : AnnConfig :=
  { loops := fun
      | 0 => some ⟨vecFreeLoopInv tags, vecFreeLoopMeas tags⟩
      | _ => none }

/-- Annotated body of `vector_free` attaching `vecFreeLoopInv` and `vecFreeLoopMeas` to the
single `for` loop. -/
private def vectorFreeAnnBody (tags : TypeEnv) : AnnStmt :=
  annotateCStmt (vectorFreeAnnCfg tags) pslTU_fn_vector_free.body

private theorem vectorFreeAnnBody_erase (tags : TypeEnv) :
    (vectorFreeAnnBody tags).erase = pslTU_fn_vector_free.body :=
  erase_annotateCStmt (vectorFreeAnnCfg tags) pslTU_fn_vector_free.body

private theorem vecFreeLoopMeas_eval {tags : TypeEnv} {s : SymState} {cb vb : BlockId}
    {k count : Nat} (hk32 : k < 2 ^ 32)
    (hv : RegEnv.lookup s.regs "v" = some (.ptr cb 0, .ptr (.ptr vectorTy)))
    (hit : RegEnv.lookup s.regs "it" = some (.int .i32 (BitVec.ofNat IntKind.i32.bits k), .int .i32))
    (hrv : Sem.readVal tags s.mem cb 0 (.ptr vectorTy) = some (.ptr vb 0))
    (hcur : natField? tags s.mem (.ptr vb 0) vectorTy "cur" = some count) :
    vecFreeLoopMeas tags s = count - k := by
  unfold vecFreeLoopMeas
  rw [hv, hit]
  simp only [beq_self_eq_true, ↓reduceIte, hrv, hcur]
  have hto : (BitVec.ofNat IntKind.i32.bits k).toNat = k := by
    simp [IntKind.bits, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hk32]
  show count - (BitVec.ofNat IntKind.i32.bits k).toNat = count - k
  rw [hto]

private theorem curField_extract {tags : TypeEnv} {m : Mem} {vb : BlockId} {count : Nat}
    (htags : tags = (progOfTUs Libpsl.allFiles).tags)
    (hnat : natField? tags m (.ptr vb 0) vectorTy "cur" = some count) :
    ∃ curBv : BitVec IntKind.i32.bits,
      field? tags m (.ptr vb 0) vectorTy "cur" = some (.int .i32 curBv) ∧
      0 ≤ curBv.toInt ∧ curBv.toInt.toNat = count ∧
      Sem.readVal tags m vb (Int64.ofInt 20) (.int .i32) = some (.int .i32 curBv) := by
  have ⟨_, _, _, hCurFld, _⟩ := freeLayoutFacts
  rw [← htags] at hCurFld
  unfold natField? at hnat
  cases hf : field? tags m (.ptr vb 0) vectorTy "cur" with
  | none => simp [hf] at hnat
  | some v =>
      rw [hf] at hnat
      have hrd : Sem.readVal tags m vb (Int64.ofInt 20) (.int .i32) = some v := by
        simpa [field?, hCurFld] using hf
      have hty : ∃ curBv : BitVec IntKind.i32.bits, v = .int .i32 curBv := by
        have hrd0 := hrd
        unfold Sem.readVal at hrd0
        simp only [CTy.unqual, CTy.intKind?, bind, Option.bind, pure, Pure.pure] at hrd0
        cases hm : m.blocks vb with
        | none => simp [hm] at hrd0
        | some blk =>
            rw [hm] at hrd0; dsimp only at hrd0
            cases hal : Mem.isAligned blk (Int64.ofInt 20) IntKind.i32.align with
            | false =>
                rw [hal] at hrd0
                simp [guard] at hrd0
            | true =>
                simp only [hal, guard_true] at hrd0
                cases hrb : m.readBytes vb (Int64.ofInt 20) IntKind.i32.bytes with
                | none =>
                    rw [hrb] at hrd0; cases hrd0
                | some bs =>
                    rw [hrb] at hrd0; dsimp only at hrd0
                    cases hdec : Mem.decodeInt .i32 bs with
                    | none =>
                        rw [hdec] at hrd0; cases hrd0
                    | some curBv =>
                        rw [hdec] at hrd0; dsimp only at hrd0
                        simp only [Option.some.injEq] at hrd0
                        exact ⟨curBv, hrd0.symm⟩
      obtain ⟨curBv, rfl⟩ := hty
      simp only [bind, Option.bind, IntKind.signed, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hnat
      split at hnat
      · rename_i hge
        simp only [Option.some.injEq] at hnat
        exact ⟨curBv, rfl, hge, hnat, hrd⟩
      · cases hnat

private theorem vector_free_vcFn {prog : Prog} {ext : ExtHandler}
    (htags : prog.tags = (progOfTUs Libpsl.allFiles).tags)
    (hfree : prog.fns "free" = none)
    (hlookup : (prog.fnStatics "vector_free" ++ prog.globalEnv).lookup "free" = none)
    (hproto : prog.fnProtos "free" = some (.void, [.ptr .void], false))
    (henum : Sem.enumConst? prog.tags "free" = none)
    (hc : Libpsl.External.CoreLibcContracts ext) :
    vcFn prog strictPointerConfig (freeStringSpecs hfree hc) pslTU_fn_vector_free
      (vectorFreeAnnBody prog.tags)
      (vectorFreePre prog.tags) (vectorFreePost prog.tags) := by
  have ⟨_, _, hEntFld, hCurFld, hEntPtrSz⟩ := freeLayoutFacts
  rw [← htags] at hEntFld hCurFld hEntPtrSz
  intro m os args htyped hlen hpre
  obtain ⟨cb, cblk, sv, rfl, hcb, hcbHeap, hreadSv, hcase⟩ := hpre
  dsimp only [pslTU_fn_vector_free, vectorFreeAnnBody, vectorFreeAnnCfg, annotateCStmt,
    annotateCStmtAux, annotateCStmtListAux, fnEntryPost, fnEntryState,
    List.length_cons, List.length_nil, List.take_succ_cons, List.take_zero,
    List.zip, List.zipWith, List.reverse, List.reverseAux, List.map]
  rcases hcase with rfl | ⟨hvr, hvbNeCb, habNeCb, hrbNeCb⟩
  · -- `*v == NULL`: `if (v && *v)` is false, return immediately
    have hreadSvE := hreadSv
    dsimp only [vectorTy, entryPtrTy, entryTy] at hreadSvE
    vc_unfold; vc_unfold; vc_unfold; vc_unfold; vc_unfold
    simp only [hcb, hreadSvE]
    vc_unfold; vc_unfold; vc_unfold
    simp only [Option.some.injEq, exists_eq', true_and, ne_eq, not_true_eq_false,
      false_implies, not_false_eq_true, forall_const, and_true]
    refine ⟨rfl, rfl, Nat.le_refl _, ?_⟩
    intro cb' sv' harg hrd'
    cases harg
    rw [hreadSv] at hrd'; cases hrd'
    refine ⟨fun b hb => ?_, fun _ _ => rfl⟩
    rcases hb with h | ⟨_, h, _⟩ | ⟨_, _, _, _, h, _⟩
    · cases h
    · simp [field?] at h
    · simp [natField?, field?] at h
  · -- `*v == .ptr vb 0` with `vectorReadable`
    have hvr0 := hvr
    obtain ⟨hvbBounds, cap, count, entries, vb, ab, rfl, rfl, hvbNeAb, _, hmax, hcur,
      hcntLeCap, hent, ⟨ablk, habl, hablHeap, hablIn, hablAl⟩, hslots⟩ := hvr
    obtain ⟨vb', vblk, hvbEq, hvbBlk, hvbHeap, _, _⟩ := hvbBounds
    cases hvbEq
    have hvbNeCb' : vb ≠ cb := hvbNeCb vb rfl
    have habNeCb' : ab ≠ cb := habNeCb (.ptr ab 0) ab hent rfl
    obtain ⟨curBv, hcurFld, hcurGe, hcurNat, hreadCur⟩ := curField_extract htags hcur
    have hcurMax : count < 2 ^ 31 := by
      have hlt : curBv.toInt < 2 ^ 31 := curBv.toInt_lt; omega
    have hreadEnt : Sem.readVal prog.tags m vb (Int64.ofInt 8) (.ptr entryPtrTy) =
        some (.ptr ab 0) := by
      simpa [field?, hEntFld] using hent
    have hreadSvE := hreadSv
    have hreadEntE := hreadEnt
    have hEntFldE := hEntFld
    have hCurFldE := hCurFld
    dsimp only [vectorTy, entryPtrTy, entryTy] at hreadSvE hreadEntE hEntFldE hCurFldE
    have hslots' : ∀ i, i < count → ∃ rb rblk,
        vectorSlot? prog.tags m (.ptr ab 0) i = some (.ptr rb 0) ∧
        m.blocks rb = some rblk ∧ rblk.kind = .heap ∧
        rb ≠ vb ∧ rb ≠ ab ∧ rb ≠ cb ∧
        ∀ j, j < i → ∀ prev, vectorSlot? prog.tags m (.ptr ab 0) j = some prev →
          prev ≠ .ptr rb 0 := by
      intro i hi
      obtain ⟨rule, hslot, hentR, hneVb, hneAb, huniq⟩ := hslots i hi
      obtain ⟨⟨rb, rblk, rfl, hrbBlk, hrbHeap, _, _⟩, _⟩ := hentR
      have hneVb' : rb ≠ vb := fun h => hneVb (by simp [blockAtZero?, h])
      have hneAb' : rb ≠ ab := fun h => hneAb (by simp [blockAtZero?, h])
      have hneCb' : rb ≠ cb := hrbNeCb count (.ptr ab 0) i (.ptr rb 0) rb hcur hent hi hslot rfl
      exact ⟨rb, rblk, hslot, hrbBlk, hrbHeap, hneVb', hneAb', hneCb', huniq⟩
    -- Unfold `if (v && *v)` and `if ((*v)->entry)` and `int it;` up to the `for` loop
    vc_unfold; vc_unfold; vc_unfold; vc_unfold; vc_unfold
    simp only [hcb, hreadSvE]
    vc_unfold; vc_unfold; vc_unfold; vc_unfold; vc_unfold; vc_unfold
    simp only [hcb, hreadSvE, hEntFldE, hvbBlk, CTy.unqual]
    have h8eq : Int64.ofInt (Int64.toInt 0 + (8 : Nat)) = Int64.ofInt 8 := by decide
    simp only [h8eq, hreadEntE, Option.some.injEq, exists_eq', true_and, ne_eq,
      not_false_eq_true, not_true_eq_false, forall_const, false_implies, and_true]
    refine ⟨fun _ => ?_, fun h => absurd (by decide) h⟩
    vc_unfold; vc_unfold; vc_unfold
    simp only [List.contains, List.elem, Bool.false_eq_true, ↓reduceIte]
    vc_unfold; vc_unfold; vc_unfold; vc_unfold; vc_unfold
    -- Close `if ((*v)->entry)` else-branch, then discharge `int it;` decl checks
    refine ⟨?_, fun h => absurd trivial h⟩
    refine ⟨by simp [sizeofTy, IntKind.bytes, IntKind.bits, ptrDiffLimit_val],
      by simp [alignofTy, IntKind.align, IntKind.bytes, IntKind.bits], ?_⟩
    -- Now at the `for` loop conjunction: (1) init establishes Inv, (2) loop step & exit
    constructor
    · -- (1) Loop initialization: `it = 0`
      refine ⟨⟨_, rfl⟩, fun bv' hbv => ?_⟩
      subst hbv
      have hmeas0 : vecFreeLoopMeas prog.tags
          { mem := m, os := os,
            regs := [("it", .int .i32 0, .int .i32), ("v", .ptr cb 0, .ptr (.ptr vectorTy))],
            stack := [] } = count - 0 :=
        vecFreeLoopMeas_eval (by decide) (by rfl) (by rfl) hreadSv hcur
      dsimp only [vectorTy, entryPtrTy, entryTy] at hmeas0
      rw [hmeas0]
      exact ⟨cb, vb, ab, cap, count, curBv, 0,
        rfl, rfl, rfl, rfl, Nat.le_refl _, hvr0,
        hreadSv, hent, hcurFld, hcurGe, hcurNat, hmax, hcntLeCap,
        hvbNeAb, hvbNeCb', habNeCb', ⟨ablk, habl, hablHeap, hablIn, hablAl⟩,
        hslots', Nat.zero_le _, rfl,
        (fun _ h => by omega), (fun _ _ => rfl)⟩
    · -- (2) Loop invariant preservation & exit
      intro nFuel s1 hInv
      obtain ⟨cb1, vb1, ab1, cap1, count1, curBv1, k, hvInit, hregsEq, hstkEq, hosEq, hnextLe,
        hvr1, hreadSv1, hent1, hcurFld1, hcurGe1, hcurNat1, hmax1, hcntLeCap1,
        hvbNeAb1, hvbNeCb1, habNeCb1, ⟨ablk1, habl1, hablHeap1, hablIn1, hablAl1⟩,
        hslots1, hkLe, hfuelEq, hfreedPrev, hkeptOther⟩ := hInv
      have hcbEq1 : cb1 = cb := by
        simp only [RegEnv.lookup] at hvInit
        cases hvInit; rfl
      subst cb1
      have hcurMax1 : count1 < 2 ^ 31 := by have hlt : curBv1.toInt < 2 ^ 31 := curBv1.toInt_lt; omega
      have hcbSame : s1.mem.blocks cb = m.blocks cb := hkeptOther cb fun i hi hslot => by
        obtain ⟨rb, _, hslot', _, _, _, _, hneCb, _⟩ := hslots1 i (Nat.lt_of_lt_of_le hi hkLe)
        rw [hslot'] at hslot; cases hslot; exact hneCb rfl
      have hvbSame : s1.mem.blocks vb1 = m.blocks vb1 := hkeptOther vb1 fun i hi hslot => by
        obtain ⟨rb, _, hslot', _, _, hneVb, _, _, _⟩ := hslots1 i (Nat.lt_of_lt_of_le hi hkLe)
        rw [hslot'] at hslot; cases hslot; exact hneVb rfl
      have habSame : s1.mem.blocks ab1 = m.blocks ab1 := hkeptOther ab1 fun i hi hslot => by
        obtain ⟨rb, _, hslot', _, _, _, hneAb, _, _⟩ := hslots1 i (Nat.lt_of_lt_of_le hi hkLe)
        rw [hslot'] at hslot; cases hslot; exact hneAb rfl
      have hvr1_keep := hvr1
      obtain ⟨⟨vb1', vblk1, hvb1Eq, hvblk1, hvb1Heap, _, _⟩, _⟩ := hvr1
      cases hvb1Eq
      have hcbLive_s1 : s1.mem.blocks cb = some cblk := hcbSame.trans hcb
      have hvbLive_s1 : s1.mem.blocks vb1 = some vblk1 := hvbSame.trans hvblk1
      have hreadSv_s1 : Sem.readVal prog.tags s1.mem cb 0 (.ptr vectorTy) = some (.ptr vb1 0) :=
        (readVal_of_blocks_eq hcbSame).trans hreadSv1
      have hreadCur_m : Sem.readVal prog.tags m vb1 (Int64.ofInt 20) (.int .i32) =
          some (.int .i32 curBv1) := by simpa [field?, hCurFld] using hcurFld1
      have hreadCur_s1 : Sem.readVal prog.tags s1.mem vb1 (Int64.ofInt 20) (.int .i32) =
          some (.int .i32 curBv1) := (readVal_of_blocks_eq hvbSame).trans hreadCur_m
      have hreadEnt_m : Sem.readVal prog.tags m vb1 (Int64.ofInt 8) (.ptr entryPtrTy) =
          some (.ptr ab1 0) := by simpa [field?, hEntFld] using hent1
      have hreadEnt_s1 : Sem.readVal prog.tags s1.mem vb1 (Int64.ofInt 8) (.ptr entryPtrTy) =
          some (.ptr ab1 0) := (readVal_of_blocks_eq hvbSame).trans hreadEnt_m
      rcases s1 with ⟨r1, stk1, m1, os1⟩
      dsimp only at hregsEq hstkEq hosEq hnextLe hfreedPrev hkeptOther hcbSame hvbSame habSame hcbLive_s1 hvbLive_s1 hreadSv_s1 hreadCur_s1 hreadEnt_s1 ⊢
      subst r1 stk1 os1
      -- Evaluate condition `it < (*v)->cur`
      vc_unfold; vc_unfold; vc_unfold; vc_unfold; vc_unfold; vc_unfold; vc_unfold; vc_unfold
      simp only [hcbLive_s1, hreadSv_s1, hCurFld, hvbLive_s1, Option.some.injEq, exists_eq', true_and]
      have h20eq : Int64.ofInt (Int64.toInt 0 + (20 : Nat)) = Int64.ofInt 20 := by decide
      simp only [h20eq, hreadCur_s1]
      vc_unfold; vc_unfold; vc_unfold
      have hkToInt : (BitVec.ofNat IntKind.i32.bits k).toInt = (k : Int) := by
        rw [BitVec.toInt_eq_toNat_cond]
        have hk31 : k < 2 ^ 31 := by omega
        have hk32 : k < 2 ^ 32 := by omega
        simp [IntKind.bits, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hk32, show 2 * k < 2 ^ 32 by omega]
      have hcurToInt : curBv1.toInt = (count1 : Int) := by omega
      simp only [hkToInt, hcurToInt]
      by_cases hkLt : k < count1
      · -- Branch `it < (*v)->cur` is true (`k < count1`)
        have hdecT : decide ((k : Int) < (count1 : Int)) = true := by
          simp only [decide_eq_true_eq]; omega
        simp only [hdecT, ↓reduceIte]
        refine ⟨fun _ => ?_, fun h => absurd (by decide) h⟩
        obtain ⟨rb, rblk, hslotK, hrbBlk, hrbHeap, hrbNeVb, hrbNeAb, hrbNeCb, hrbUniq⟩ :=
          hslots1 k hkLt
        have hrbSame : m1.blocks rb = m.blocks rb := hkeptOther rb fun i hi hslotI =>
          hrbUniq i hi (.ptr rb 0) hslotI rfl
        have hrbLive : m1.blocks rb = some rblk := hrbSame.trans hrbBlk
        -- Evaluate `free((*v)->entry[it])`
        vc_unfold; vc_unfold; vc_unfold; vc_unfold; vc_unfold; vc_unfold
        simp only [hlookup, henum, hproto]
        vc_unfold; vc_unfold; vc_unfold; vc_unfold
        simp only [hEntFld, h8eq, hreadEnt_s1]
        vc_unfold; vc_unfold; vc_unfold
        have habBlk_s1 : m1.blocks ab1 = some ablk1 := habSame.trans habl1
        have habSz : cap1 * 8 ≤ ablk1.size := by
          have := (inBounds_iff.mp hablIn1).2
          simpa [hEntPtrSz] using this
        have hptrAdd : evalPtrAdd strictPointerConfig prog.tags m1 (.ptr ab1 0) entryPtrTy (k : Int) =
            some (.ptr ab1 (Int64.ofInt ((k * 8 : Nat) : Int))) := by
          unfold evalPtrAdd
          simp only [habBlk_s1, hEntPtrSz, Int64.toInt_zero, Int.zero_add,
            strictPointerConfig, Bool.and_false, Bool.false_eq_true, ↓reduceIte,
            bind, Option.bind, pure, Pure.pure]
          have hbd : (0 ≤ (k : Int) * 8 ∧ (k : Int) * 8 ≤ (ablk1.size : Int)) := by omega
          simp only [show max (1 : Int) (8 : Nat) = 8 from rfl, hbd.1, hbd.2, decide_true,
            Bool.and_self, guard_true]
          have hcast : ((k : Int) * 8) = ((k * 8 : Nat) : Int) := by push_cast; rfl
          rw [hcast]
        have hreadSlot_s1 : Sem.readVal prog.tags m1 ab1
            (Int64.ofInt ((k * 8 : Nat) : Int)) entryPtrTy = some (.ptr rb 0) := by
          have h0 := (vectorSlot?_of_blocks_eq habSame).trans hslotK
          simpa [vectorSlot?, hEntPtrSz] using h0
        simp only [hptrAdd, habBlk_s1, hreadSlot_s1, Option.some.injEq, exists_eq', true_and]
        simp only [freeStringSpecs, SpecEnv.insert, VCGen.freeSpec, CallSpec.of_ext,
          beq_self_eq_true, ↓reduceIte, Option.map_some, CTy.unqual,
          List.map_cons, List.map_nil, true_and]
        have hcastVoid : Sem.castVal m1 (.ptr .void) (.ptr rb 0) = some (.ptr rb 0) :=
          castVal_ptr_eq rfl rb 0
        rw [coerceCallArgs_1 hcastVoid]
        dsimp only
        refine ⟨rfl, Or.inr ⟨rb, rfl, rblk, hrbLive, hrbHeap⟩, ?_⟩
        intro rvFree m2 os2 hfreePost
        obtain ⟨rfl, hos2, hnext2, _, hfreePtr⟩ := hfreePost
        subst os2
        obtain ⟨hm2Rb, hm2Other⟩ := hfreePtr rb rfl
        -- Execute `it++`
        have h1toInt : (BitVec.ofInt IntKind.i32.bits 1).toInt = 1 := by decide
        have hmin32 : IntKind.i32.minVal = -(2 ^ 31 : Int) := by decide
        have hmax32 : IntKind.i32.maxVal = 2 ^ 31 - 1 := by decide
        refine ⟨⟨by simp only [hmin32, h1toInt, decide_eq_true_eq]; omega,
          by simp only [hmax32, h1toInt, decide_eq_true_eq]; omega⟩, ⟨_, rfl⟩, fun bv' hbv' => ?_⟩
        have hbvEq : bv' = BitVec.ofNat IntKind.i32.bits (k + 1) := by
          rw [hbv']
          apply BitVec.eq_of_toNat_eq
          change (BitVec.ofNat 32 k + BitVec.ofInt 32 1).toNat = (BitVec.ofNat 32 (k + 1)).toNat
          simp only [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofInt]
          omega
        rw [hbvEq]
        have hcbSame2 : m2.blocks cb = m.blocks cb := (hm2Other cb hrbNeCb.symm).trans hcbSame
        have hvbSame2 : m2.blocks vb1 = m.blocks vb1 := (hm2Other vb1 hrbNeVb.symm).trans hvbSame
        have hreadSv_m2 : Sem.readVal prog.tags m2 cb 0 (.ptr vectorTy) = some (.ptr vb1 0) :=
          (readVal_of_blocks_eq hcbSame2).trans hreadSv1
        have hcur_m2 : natField? prog.tags m2 (.ptr vb1 0) vectorTy "cur" = some count1 := by
          rw [natField?_of_blocks_eq hvbSame2]
          unfold natField?
          simp [hcurFld1, IntKind.signed, hcurGe1, hcurNat1]
        have hmeas2 : vecFreeLoopMeas prog.tags
            { regs := [("it", .int .i32 (BitVec.ofNat IntKind.i32.bits (k + 1)), .int .i32), ("v", .ptr cb 0, .ptr (.ptr vectorTy))],
              stack := [], mem := m2, os := os } =
            count1 - (k + 1) :=
          vecFreeLoopMeas_eval (by omega) rfl rfl hreadSv_m2 hcur_m2
        rw [hmeas2]
        refine ⟨by omega, cb, vb1, ab1, cap1, count1, curBv1, k + 1,
          hvInit, rfl, rfl, rfl, Nat.le_trans hnextLe hnext2,
          hvr1_keep, hreadSv1, hent1, hcurFld1, hcurGe1, hcurNat1, hmax1, hcntLeCap1,
          hvbNeAb1, hvbNeCb1, habNeCb1, ⟨ablk1, habl1, hablHeap1, hablIn1, hablAl1⟩,
          hslots1, by omega, rfl, ?_, ?_⟩
        · -- All `i < k + 1` freed in `m2`
          intro i hi rb' hslotI
          by_cases hik : i < k
          · have hne : rb' ≠ rb := fun heq => by
              subst rb'; exact hrbUniq i hik (.ptr rb 0) hslotI rfl
            exact (hm2Other rb' hne).trans (hfreedPrev i hik rb' hslotI)
          · have hieq : i = k := by omega
            subst hieq
            rw [hslotK] at hslotI; cases hslotI
            exact hm2Rb
        · -- All other blocks unchanged
          intro x hnot
          have hneRb : x ≠ rb := fun heq => by
            subst heq; exact hnot k (Nat.lt_succ_self k) hslotK
          exact (hm2Other x hneRb).trans (hkeptOther x fun i hi => hnot i (Nat.lt_succ_of_lt hi))
      · -- Branch `it < (*v)->cur` is false (`k = count1`): exit loop, free `(*v)->entry` and `*v`
        have hdecF : decide ((k : Int) < (count1 : Int)) = false := by
          simp only [decide_eq_false_iff_not]; omega
        simp only [hdecF, Bool.false_eq_true, ↓reduceIte]
        refine ⟨fun h => absurd rfl h, fun _ => ?_⟩
        have hkEq : k = count1 := by omega
        subst k
        -- `free((*v)->entry)` then `free(*v)`
        vc_unfold; vc_unfold; vc_unfold; vc_unfold
        simp only [hlookup, henum, hproto]
        vc_unfold; vc_unfold; vc_unfold; vc_unfold
        simp only [hEntFld, h8eq, hreadEnt_s1]
        simp only [freeStringSpecs, SpecEnv.insert, VCGen.freeSpec, CallSpec.of_ext,
          beq_self_eq_true, ↓reduceIte, Option.map_some, CTy.unqual, CTy.decay,
          List.map_cons, List.map_nil, true_and]
        have hcastAb : Sem.castVal m1 (.ptr .void) (.ptr ab1 0) = some (.ptr ab1 0) :=
          castVal_ptr_eq rfl ab1 0
        rw [coerceCallArgs_1 hcastAb]
        dsimp only
        have hablLive : m1.blocks ab1 = some ablk1 := habSame.trans habl1
        refine ⟨Or.inr ⟨ab1, rfl, ablk1, hablLive, hablHeap1⟩, ?_⟩
        intro rv1 m2 os2 hfreeAb
        obtain ⟨rfl, rfl, hnext2, _, hfreeAbPtr⟩ := hfreeAb
        obtain ⟨hm2Ab, hm2Other⟩ := hfreeAbPtr ab1 rfl
        have hcbSame2 : m2.blocks cb = m.blocks cb := (hm2Other cb habNeCb1.symm).trans hcbSame
        have hvbSame2 : m2.blocks vb1 = m.blocks vb1 := (hm2Other vb1 hvbNeAb1).trans hvbSame
        have hcbLive_m2 : m2.blocks cb = some cblk := hcbSame2.trans hcb
        have hreadSv_m2 : Sem.readVal prog.tags m2 cb 0 (.ptr vectorTy) = some (.ptr vb1 0) :=
          (readVal_of_blocks_eq hcbSame2).trans hreadSv1
        -- `free(*v)`
        vc_unfold; vc_unfold; vc_unfold; vc_unfold
        simp only [hcbLive_m2, hreadSv_m2, Option.some.injEq, exists_eq', true_and]
        have hcastVb : Sem.castVal m2 (.ptr .void) (.ptr vb1 0) = some (.ptr vb1 0) :=
          castVal_ptr_eq rfl vb1 0
        rw [coerceCallArgs_1 hcastVb]
        dsimp only
        have hvblkLive : m2.blocks vb1 = some vblk1 := hvbSame2.trans hvblk1
        refine ⟨Or.inr ⟨vb1, rfl, vblk1, hvblkLive, hvb1Heap⟩, ?_⟩
        intro rv2 m3 os3 hfreeVb
        obtain ⟨rfl, rfl, hnext3, _, hfreeVbPtr⟩ := hfreeVb
        obtain ⟨hm3Vb, hm3Other⟩ := hfreeVbPtr vb1 rfl
        vc_unfold; vc_unfold
        -- Establish `vectorFreePost`
        have hvbEq2 : vb1 = vb := by
          rw [hreadSv] at hreadSv1; cases hreadSv1; rfl
        subst vb1
        have habEq2 : ab1 = ab := by
          rw [hent] at hent1; cases hent1; rfl
        subst ab1
        have hcntEq2 : count1 = count := by
          have h1 : natField? prog.tags m (.ptr vb 0) vectorTy "cur" = some count1 := by
            unfold natField?; simp [hcurFld1, IntKind.signed, hcurGe1, hcurNat1]
          rw [hcur] at h1; cases h1; rfl
        rw [hcntEq2] at hslots1 hfreedPrev hkeptOther
        refine ⟨rfl, rfl, Nat.le_trans hnextLe (Nat.le_trans hnext2 hnext3), ?_⟩
        intro cb' sv' harg hrd'
        cases harg
        rw [hreadSv] at hrd'; cases hrd'
        constructor
        · -- Every block in `vecOwned` is `none` in `m3`
          intro b hb
          rcases hb with h | ⟨entries', hent', heq⟩ | ⟨cnt', entries', i, rule, hcnt', hent', hi, hslot', hreq⟩
          · cases h; exact hm3Vb
          · rw [hent] at hent'; cases hent'; cases heq
            exact (hm3Other ab hvbNeAb.symm).trans hm2Ab
          · rw [hcur] at hcnt'; cases hcnt'
            rw [hent] at hent'; cases hent'
            subst hreq
            obtain ⟨rb', _, hslot'', _, _, hrbNeVb', hrbNeAb', _, _⟩ := hslots1 i hi
            rw [hslot''] at hslot'; cases hslot'
            exact (hm3Other b hrbNeVb').trans
              ((hm2Other b hrbNeAb').trans (hfreedPrev i hi b hslot''))
        · -- Every block outside `vecOwned` is unchanged in `m3`
          intro b hnot
          have hneVb : b ≠ vb := fun h => hnot (.inl (by rw [h]))
          have hneAb : b ≠ ab := fun h => hnot (.inr (.inl ⟨.ptr ab 0, hent, by rw [h]⟩))
          have hnotSlot : ∀ i, i < count → vectorSlot? prog.tags m (.ptr ab 0) i ≠ some (.ptr b 0) :=
            fun i hi hs => hnot (.inr (.inr ⟨count, .ptr ab 0, i, .ptr b 0, hcur, hent, hi, hs, rfl⟩))
          exact (hm3Other b hneVb).trans ((hm2Other b hneAb).trans (hkeptOther b hnotSlot))

private theorem vecOwned_heap_kind {tags : TypeEnv} {m : Mem} {cb sv b : BlockId}
    (hpre : vectorFreePre tags m os [.ptr cb 0])
    (hread : Sem.readVal tags m cb 0 (.ptr vectorTy) = some (.ptr sv 0))
    (hmem : vecOwned tags m (.ptr sv 0) b) :
    ∃ blk, m.blocks b = some blk ∧ blk.kind = .heap := by
  obtain ⟨cb', cblk', sv', harg, _, _, hrd', hcase⟩ := hpre
  cases harg
  rw [hread] at hrd'; cases hrd'
  rcases hcase with h | ⟨hvr, _⟩
  · cases h
  · obtain ⟨⟨vb', vblk, hvbEq, hvblk, hvbHeap, _, _⟩,
      cap, count, entries, vb, ab, hsvEq, rfl, _, _, _, hcur, _, hent,
      ⟨ablk, habl, hablHeap, _, _⟩, hslots⟩ := hvr
    cases hsvEq; cases hvbEq
    rcases hmem with h | ⟨entries', hent', heq⟩ | ⟨cnt', entries', i, rule, hcnt', hent', hi, hslot', hreq⟩
    · cases h; exact ⟨vblk, hvblk, hvbHeap⟩
    · rw [hent] at hent'; cases hent'; cases heq; exact ⟨ablk, habl, hablHeap⟩
    · rw [hcur] at hcnt'; cases hcnt'
      rw [hent] at hent'; cases hent'
      obtain ⟨rule', hslot'', ⟨⟨rb', rblk, rfl, hrbBlk, hrbHeap, _, _⟩, _⟩, _⟩ := hslots i hi
      rw [hslot''] at hslot'; cases hslot'; cases hreq
      exact ⟨rblk, hrbBlk, hrbHeap⟩

private theorem vecOwned_of_pre_blocks_eq {tags : TypeEnv} {m_clean m : Mem} {os : OSState}
    {cb : BlockId} {sv : Val} {b : BlockId}
    (hpre : vectorFreePre tags m_clean os [.ptr cb 0])
    (hsame : ∀ x blk, m_clean.blocks x = some blk → m.blocks x = some blk)
    (hrd : Sem.readVal tags m_clean cb 0 (.ptr vectorTy) = some sv) :
    vecOwned tags m sv b ↔ vecOwned tags m_clean sv b := by
  obtain ⟨cb', cblk, sv', harg, _, _, hrd', hcase⟩ := hpre
  cases harg; rw [hrd] at hrd'; cases hrd'
  rcases hcase with rfl | ⟨hvr, _⟩
  · unfold vecOwned; simp [field?, natField?]
  · obtain ⟨⟨vb, vblk, hvbEq, hvblk, _, _, _⟩,
      _, count, _, vb2, ab, hvbEq2, rfl, _, _, _, hcur, _, hent,
      ⟨ablk, habl, _, _, _⟩, _⟩ := hvr
    subst hvbEq; cases hvbEq2
    have hvbEqM : m.blocks vb = m_clean.blocks vb := (hsame vb vblk hvblk).trans hvblk.symm
    have habEqM : m.blocks ab = m_clean.blocks ab := (hsame ab ablk habl).trans habl.symm
    have hfEnt : field? tags m (.ptr vb 0) vectorTy "entry" =
        field? tags m_clean (.ptr vb 0) vectorTy "entry" := field?_of_blocks_eq hvbEqM
    have hfCur : natField? tags m (.ptr vb 0) vectorTy "cur" =
        natField? tags m_clean (.ptr vb 0) vectorTy "cur" := natField?_of_blocks_eq hvbEqM
    unfold vecOwned
    constructor
    · rintro (h | ⟨e, he, hbe⟩ | ⟨cnt, e, i, r, hcnt, he, hi, hsl, hr⟩)
      · exact .inl h
      · rw [hfEnt] at he; exact .inr (.inl ⟨e, he, hbe⟩)
      · rw [hfCur] at hcnt; rw [hfEnt] at he
        have heEq : e = .ptr ab 0 := by rw [hent] at he; cases he; rfl
        subst heEq
        rw [vectorSlot?_of_blocks_eq habEqM] at hsl
        exact .inr (.inr ⟨cnt, .ptr ab 0, i, r, hcnt, he, hi, hsl, hr⟩)
    · rintro (h | ⟨e, he, hbe⟩ | ⟨cnt, e, i, r, hcnt, he, hi, hsl, hr⟩)
      · exact .inl h
      · exact .inr (.inl ⟨e, hfEnt.trans he, hbe⟩)
      · have heEq : e = .ptr ab 0 := by rw [hent] at he; cases he; rfl
        subst heEq
        exact .inr (.inr ⟨cnt, .ptr ab 0, i, r, hfCur.trans hcnt, hfEnt.trans he, hi,
          (vectorSlot?_of_blocks_eq habEqM).trans hsl, hr⟩)

private def vectorFreeCallSpec {prog : Prog} {ext : ExtHandler}
    (htags : prog.tags = (progOfTUs Libpsl.allFiles).tags)
    (hfree : prog.fns "free" = none)
    (hvfFn : prog.fns "vector_free" = some pslTU_fn_vector_free)
    (hlookup : (prog.fnStatics "vector_free" ++ prog.globalEnv).lookup "free" = none)
    (hproto : prog.fnProtos "free" = some (.void, [.ptr .void], false))
    (henum : Sem.enumConst? prog.tags "free" = none)
    (hc : Libpsl.External.CoreLibcContracts ext) :
    CallSpec prog strictPointerConfig ext :=
  CallSpec.of_vcFn_frame (freeStringSpecs hfree hc) pslTU_fn_vector_free (vectorFreeAnnBody prog.tags)
    (vectorFreePre prog.tags) (vectorFreePost prog.tags)
    hvfFn (vectorFreeAnnBody_erase prog.tags)
    (by simp [pslTU_fn_vector_free, isScalarPlaceTy, CTy.unqual])
    (.inr ⟨rfl, fun _ _ _ _ _ _ hp => hp.1⟩)
    (fun m0 os0 args rv m1 m2 os' hnext hblks hp => by
      obtain ⟨hrv, hos, hnl, hfn⟩ := hp
      refine ⟨hrv, hos, Nat.le_trans hnl hnext, fun cb sv harg hrd => ?_⟩
      obtain ⟨hf, hk⟩ := hfn cb sv harg hrd
      exact ⟨fun b hb => (hblks b).trans (hf b hb), fun b hb => (hblks b).trans (hk b hb)⟩)
    (fun {m_clean m os args} bs _ hnone hother _ _ hpre => by
      have hsame_of_some : ∀ {x blk}, m_clean.blocks x = some blk → m.blocks x = some blk := by
        intro x blk hx
        have hnot : x ∉ bs := fun hm => by rw [hnone x hm] at hx; cases hx
        exact (hother x hnot).trans hx
      obtain ⟨cb, cblk, sv, rfl, hcb, hcbHeap, hreadSv, hcase⟩ := hpre
      have hcb' : m.blocks cb = some cblk := hsame_of_some hcb
      have hcbEq : m.blocks cb = m_clean.blocks cb := hcb'.trans hcb.symm
      have hreadSv' : Sem.readVal prog.tags m cb 0 (.ptr vectorTy) = some sv :=
        (readVal_of_blocks_eq hcbEq).trans hreadSv
      refine ⟨cb, cblk, sv, rfl, hcb', hcbHeap, hreadSv', ?_⟩
      rcases hcase with rfl | ⟨hvr, hvbNe, habNe, hrbNe⟩
      · exact .inl rfl
      · obtain ⟨⟨vb, vblk, hvbEq0, hvblk, hvbHeap, hvbIn, hvbAl⟩,
          cap, count, entries, vb2, ab, hvbEq, rfl, hvbNeAb, hcmp, hmax, hcur, hcntLe, hent,
          ⟨ablk, habl, hablHeap, hablIn, hablAl⟩, hslots⟩ := hvr
        subst hvbEq0; cases hvbEq
        have hvblk' : m.blocks vb = some vblk := hsame_of_some hvblk
        have hvbEqM : m.blocks vb = m_clean.blocks vb := hvblk'.trans hvblk.symm
        have habl' : m.blocks ab = some ablk := hsame_of_some habl
        have habEqM : m.blocks ab = m_clean.blocks ab := habl'.trans habl.symm
        refine .inr ⟨⟨⟨vb, vblk, rfl, hvblk', hvbHeap, hvbIn, hvbAl⟩,
          cap, count, .ptr ab 0, vb, ab, rfl, rfl, hvbNeAb,
          (field?_of_blocks_eq hvbEqM).trans hcmp,
          (natField?_of_blocks_eq hvbEqM).trans hmax,
          (natField?_of_blocks_eq hvbEqM).trans hcur, hcntLe,
          (field?_of_blocks_eq hvbEqM).trans hent,
          ⟨ablk, habl', hablHeap, hablIn, hablAl⟩, ?_⟩, hvbNe, ?_, ?_⟩
        · intro i hi
          obtain ⟨rule, hslot, ⟨⟨rb, rblk, rfl, hrbBlk, hrbHeap, hrbIn, hrbAl⟩,
            lbl, len, nlab, flg, hlbl, hlen, hreadLbl, hnlab, hflg⟩, hneVb, hneAb, huniq⟩ :=
            hslots i hi
          have hrbBlk' : m.blocks rb = some rblk := hsame_of_some hrbBlk
          have hrbEqM : m.blocks rb = m_clean.blocks rb := hrbBlk'.trans hrbBlk.symm
          have hreadLbl' : Readable m lbl (len + 1) := by
            obtain ⟨lb, lo, lblk, rfl, hlb, hin, hinit⟩ := hreadLbl
            exact ⟨lb, lo, lblk, rfl, hsame_of_some hlb, hin, hinit⟩
          refine ⟨.ptr rb 0, (vectorSlot?_of_blocks_eq habEqM).trans hslot,
            ⟨⟨rb, rblk, rfl, hrbBlk', hrbHeap, hrbIn, hrbAl⟩,
              lbl, len, nlab, flg, (field?_of_blocks_eq hrbEqM).trans hlbl,
              (natField?_of_blocks_eq hrbEqM).trans hlen, hreadLbl',
              (field?_of_blocks_eq hrbEqM).trans hnlab,
              (field?_of_blocks_eq hrbEqM).trans hflg⟩, hneVb, hneAb, ?_⟩
          intro j hj prev hprev
          rw [vectorSlot?_of_blocks_eq habEqM] at hprev
          exact huniq j hj prev hprev
        · intro e eb he heb
          rw [field?_of_blocks_eq hvbEqM] at he
          exact habNe e eb he heb
        · intro cnt e i r rb hcnt' he' hi hslot' hrb'
          rw [natField?_of_blocks_eq hvbEqM] at hcnt'
          rw [field?_of_blocks_eq hvbEqM] at he'
          have heEq : e = .ptr ab 0 := by rw [hent] at he'; cases he'; rfl
          subst heEq
          rw [vectorSlot?_of_blocks_eq habEqM] at hslot'
          exact hrbNe cnt (.ptr ab 0) i r rb hcnt' hent hi hslot' hrb')
    (fun {m_clean m m' os os' args rv} bs _ hnone hother _ _ hpre hp => by
      have hsame_of_some : ∀ x blk, m_clean.blocks x = some blk → m.blocks x = some blk := by
        intro x blk hx
        have hnot : x ∉ bs := fun hm => by rw [hnone x hm] at hx; cases hx
        exact (hother x hnot).trans hx
      have hpre0 := hpre
      obtain ⟨cb, cblk, sv, rfl, hcb, _, hreadSv, _⟩ := hpre
      have hcbEq : m.blocks cb = m_clean.blocks cb := (hsame_of_some cb cblk hcb).trans hcb.symm
      have hreadSvM : Sem.readVal prog.tags m cb 0 (.ptr vectorTy) = some sv :=
        (readVal_of_blocks_eq hcbEq).trans hreadSv
      obtain ⟨_, _, hnl, hfn⟩ := hp
      obtain ⟨_, hkept⟩ := hfn cb sv rfl hreadSvM
      have hnotOwn : ∀ b blk, m.blocks b = some blk → blk.kind = .stack → ¬ vecOwned prog.tags m sv b := by
        intro b blk hblk hstk hown
        rw [vecOwned_of_pre_blocks_eq hpre0 hsame_of_some hreadSv] at hown
        cases sv with
        | null =>
            rcases hown with h | ⟨_, h, _⟩ | ⟨_, _, _, _, h, _⟩
            · cases h
            · simp [field?] at h
            · simp [natField?, field?] at h
        | ptr vb off =>
            by_cases hoff : off = 0
            · subst hoff
              obtain ⟨blkH, hblkH, hheapH⟩ := vecOwned_heap_kind hpre0 hreadSv hown
              have hblkHM := hsame_of_some b blkH hblkH
              rw [hblkHM] at hblk; cases hblk; simp [hheapH] at hstk
            · rcases hpre0 with ⟨_, _, _, harg2, _, _, hreadSv2, hcase2⟩
              cases harg2
              rw [hreadSv] at hreadSv2; cases hreadSv2
              rcases hcase2 with h | ⟨hvr2, _⟩
              · cases h
              · obtain ⟨⟨_, _, hEq, _⟩, _⟩ := hvr2; cases hEq; exact absurd rfl hoff
        | _ =>
            rcases hpre0 with ⟨_, _, _, harg2, _, _, hreadSv2, hcase2⟩
            cases harg2
            rw [hreadSv] at hreadSv2; cases hreadSv2
            rcases hcase2 with h | ⟨hvr2, _⟩
            · cases h
            · obtain ⟨⟨_, _, hEq, _⟩, _⟩ := hvr2; cases hEq
      refine ⟨hnl, fun b _ blk hblk hstk => (hkept b (hnotOwn b blk hblk hstk)).trans hblk,
        fun b blk hblk hstk => ⟨blk, (hkept b (hnotOwn b blk hblk hstk)).trans hblk, hstk⟩⟩)
    (fun {m_clean m m_after os os' args rv} bs hnext hnone hother _ _ hpre hp => by
      have hsame_of_some : ∀ x blk, m_clean.blocks x = some blk → m.blocks x = some blk := by
        intro x blk hx
        have hnot : x ∉ bs := fun hm => by rw [hnone x hm] at hx; cases hx
        exact (hother x hnot).trans hx
      have hpre0 := hpre
      obtain ⟨cb, cblk, sv, rfl, hcb, _, hreadSv, _⟩ := hpre
      have hcbEq : m.blocks cb = m_clean.blocks cb := (hsame_of_some cb cblk hcb).trans hcb.symm
      have hreadSvM : Sem.readVal prog.tags m cb 0 (.ptr vectorTy) = some sv :=
        (readVal_of_blocks_eq hcbEq).trans hreadSv
      obtain ⟨hrv, hos, hnl, hfn⟩ := hp
      obtain ⟨hfreed, hkept⟩ := hfn cb sv rfl hreadSvM
      refine ⟨hrv, hos, Nat.le_trans hnext hnl, fun cb' sv' harg hrd' => ?_⟩
      cases harg; rw [hreadSv] at hrd'; cases hrd'
      constructor
      · intro b hb
        have hbM : vecOwned prog.tags m sv b :=
          (vecOwned_of_pre_blocks_eq hpre0 hsame_of_some hreadSv).mpr hb
        by_cases hmem : b ∈ bs
        · simp [dropBlks, hmem]
        · simp [dropBlks, hmem, hfreed b hbM]
      · intro b hnot
        have hnotM : ¬ vecOwned prog.tags m sv b := fun hm =>
          hnot ((vecOwned_of_pre_blocks_eq hpre0 hsame_of_some hreadSv).mp hm)
        by_cases hmem : b ∈ bs
        · simp [dropBlks, hmem, hnone b hmem]
        · simp [dropBlks, hmem, hkept b hnotM, hother b hmem])
    (vector_free_vcFn htags hfree hlookup hproto henum hc)

/-! ## 4. `psl_free` Verification for Loaded Contexts & Complete Public API Theorem -/

private def pslFreeSpecs {prog : Prog} {ext : ExtHandler}
    (htags : prog.tags = (progOfTUs Libpsl.allFiles).tags)
    (hfree : prog.fns "free" = none)
    (hvfFn : prog.fns "vector_free" = some pslTU_fn_vector_free)
    (hlookupVF : (prog.fnStatics "vector_free" ++ prog.globalEnv).lookup "free" = none)
    (hprotoFree : prog.fnProtos "free" = some (.void, [.ptr .void], false))
    (henumFree : Sem.enumConst? prog.tags "free" = none)
    (hc : Libpsl.External.CoreLibcContracts ext) :
    SpecEnv prog strictPointerConfig ext :=
  SpecEnv.insert (vectorFreeCallSpec htags hfree hvfFn hlookupVF hprotoFree henumFree hc)
    (freeStringSpecs hfree hc)

private def loadedFreePre (tags : TypeEnv) (bBuiltin : BlockId) : Mem → OSState → List Val → Prop :=
  fun m _ args => ∃ cb, args = [.ptr cb 0] ∧ cb ≠ bBuiltin ∧ loadedContextValid tags m (.ptr cb 0)

private def loadedFreePost (tags : TypeEnv) :
    Mem → OSState → List Val → Val → Mem → OSState → Prop :=
  fun m os args rv m' os' =>
    rv = .void ∧ os' = os ∧
    ∀ cb, args = [.ptr cb 0] →
      contextFreed tags m m' (.ptr cb 0) ∧
      FramePreserved m m' (contextBlockSet tags m (.ptr cb 0))

private theorem psl_free_loaded_vcFn {prog : Prog} {ext : ExtHandler}
    {bBuiltin : BlockId} {tyBuiltin : CTy}
    (htags : prog.tags = (progOfTUs Libpsl.allFiles).tags)
    (hfree : prog.fns "free" = none)
    (hvfFn : prog.fns "vector_free" = some pslTU_fn_vector_free)
    (hlookupVF_free : (prog.fnStatics "vector_free" ++ prog.globalEnv).lookup "free" = none)
    (hlookupPF_free : (prog.fnStatics "psl_free" ++ prog.globalEnv).lookup "free" = none)
    (hlookupPF_vf : (prog.fnStatics "psl_free" ++ prog.globalEnv).lookup "vector_free" = none)
    (hlookupPF_bi : (prog.fnStatics "psl_free" ++ prog.globalEnv).lookup "builtin_psl" =
      some (bBuiltin, tyBuiltin))
    (objectType : bindingFn? prog.fnProtos tyBuiltin = none)
    (hprotoFree : prog.fnProtos "free" = some (.void, [.ptr .void], false))
    (hprotoVF : prog.fnProtos "vector_free" = some (pslTU_fn_vector_free.retTy,
      pslTU_fn_vector_free.params.map (·.ty), false))
    (henumFree : Sem.enumConst? prog.tags "free" = none)
    (henumVF : Sem.enumConst? prog.tags "vector_free" = none)
    (hc : Libpsl.External.CoreLibcContracts ext) :
    vcFn prog strictPointerConfig
      (pslFreeSpecs htags hfree hvfFn hlookupVF_free hprotoFree henumFree hc)
      pslTU_fn_psl_free (annotateCStmt {} pslTU_fn_psl_free.body)
      (loadedFreePre prog.tags bBuiltin) (loadedFreePost prog.tags) := by
  have ⟨hSufFld, hDafFld, _, _, _⟩ := freeLayoutFacts
  rw [← htags] at hSufFld hDafFld
  intro m os args htyped hlen hpre
  obtain ⟨cb, rfl, hcbNeBi, hvalid⟩ := hpre
  obtain ⟨⟨cb', cblk, hcbEq, hcbBlk, hcbHeap, _, _⟩, cb2, hcbEq2, dafsa, suffixes,
    hdafFld, hsufFld, _, _, _, hmode⟩ := hvalid
  cases hcbEq; cases hcbEq2
  have hreadSuf : Sem.readVal prog.tags m cb 0 (.ptr vectorTy) = some suffixes := by
    simpa [field?, hSufFld] using hsufFld
  have hreadDaf : Sem.readVal prog.tags m cb (Int64.ofInt 8) (.ptr (.int .u8)) = some dafsa := by
    simpa [field?, hDafFld] using hdafFld
  have hvfPre : vectorFreePre prog.tags m os [.ptr cb 0] := by
    refine ⟨cb, cblk, suffixes, rfl, hcbBlk, hcbHeap, hreadSuf, ?_⟩
    rcases hmode with ⟨_, hsufNullOrVr, habNeCb, hrbNeCb⟩ | ⟨hsufNull, _⟩
    · rcases hsufNullOrVr with rfl | ⟨hvr, hvbNeCb⟩
      · exact .inl rfl
      · exact .inr ⟨hvr,
          fun vb hvb => hvbNeCb suffixes vb ⟨rfl, hvb⟩,
          fun e eb he heb => habNeCb suffixes e eb ⟨rfl, he, heb⟩,
          fun cnt e i r rb hcnt he hi hslot hrb =>
            hrbNeCb suffixes e cnt i r rb ⟨rfl, hcnt, he, hi, hslot, hrb⟩⟩
    · exact .inl hsufNull
  have hcbNotVec : ¬ vecOwned prog.tags m suffixes cb := by
    rcases hmode with ⟨_, hsufNullOrVr, habNeCb, hrbNeCb⟩ | ⟨rfl, _⟩
    · rcases hsufNullOrVr with rfl | ⟨_, hvbNeCb⟩
      · rintro (h | ⟨_, h, _⟩ | ⟨_, _, _, _, h, _⟩)
        · cases h
        · simp [field?] at h
        · simp [natField?, field?] at h
      · rintro (h | ⟨e, he, hcbE⟩ | ⟨cnt, e, i, r, hcnt, he, hi, hslot, hcbR⟩)
        · exact hvbNeCb suffixes cb ⟨rfl, by simp [blockAtZero?, h]⟩ rfl
        · exact habNeCb suffixes e cb ⟨rfl, he, by simp [blockAtZero?, hcbE]⟩ rfl
        · exact hrbNeCb suffixes e cnt i r cb ⟨rfl, hcnt, he, hi, hslot, by simp [blockAtZero?, hcbR]⟩ rfl
    · rintro (h | ⟨_, h, _⟩ | ⟨_, _, _, _, h, _⟩)
      · cases h
      · simp [field?] at h
      · simp [natField?, field?] at h
  have hSufFldE := hSufFld
  have hDafFldE := hDafFld
  dsimp only [ctxTy, vectorTy, entryPtrTy, entryTy] at hSufFldE hDafFldE
  dsimp only [pslTU_fn_psl_free, annotateCStmt, annotateCStmtAux, annotateCStmtListAux,
    fnEntryPost, fnEntryState, List.length_cons, List.length_nil, List.take_succ_cons,
    List.take_zero, List.zip, List.zipWith, List.reverse, List.reverseAux, List.map]
  -- Evaluate `if (psl && psl != &builtin_psl)` -> true because `cb ≠ bBuiltin`
  vc_unfold; vc_unfold; vc_unfold; vc_unfold; vc_unfold
  simp only [hlookupPF_bi, addressOf, objectType, Option.getD_none]
  vc_unfold; vc_unfold; vc_unfold
  have hbeqFalse : (cb == bBuiltin) = false := beq_false_of_ne hcbNeBi
  simp only [hbeqFalse, Bool.not_false, ↓reduceIte]
  -- Call `vector_free(&psl->suffixes)`
  vc_unfold; vc_unfold; vc_unfold; vc_unfold; vc_unfold
  simp only [hlookupPF_vf, henumVF, hprotoVF]
  vc_unfold; vc_unfold
  simp only [hSufFldE, ne_eq, not_false_eq_true, not_true_eq_false,
    forall_const, false_implies, and_true, true_and]
  refine ⟨fun _ => ⟨fun _ => ?_, fun h => absurd (by decide) h⟩, fun h => absurd (by decide) h⟩
  simp only [pslFreeSpecs, SpecEnv.insert, vectorFreeCallSpec, CallSpec.of_vcFn_frame,
    pslTU_fn_vector_free, beq_self_eq_true, ↓reduceIte, Option.map_some]
  have h0eq : Int64.ofInt (Int64.toInt 0 + (0 : Nat)) = 0 := by decide
  simp only [h0eq, List.map_cons, List.map_nil, true_and]
  have hcastVF : Sem.castVal m (.ptr (.ptr vectorTy)) (.ptr cb 0) = some (.ptr cb 0) :=
    castVal_ptr_eq rfl cb 0
  have hcastVFE := hcastVF
  dsimp only [vectorTy, entryPtrTy, entryTy] at hcastVFE
  simp only [bindingFn?, Option.getD_none]
  rw [coerceCallArgs_1 hcastVFE]
  refine ⟨hvfPre, ?_⟩
  intro rv1 m1 os1 hvfPost
  obtain ⟨rfl, rfl, _, hvfMem⟩ := hvfPost
  obtain ⟨hm1Freed, hm1Kept⟩ := hvfMem cb suffixes rfl hreadSuf
  have hcbSame1 : m1.blocks cb = m.blocks cb := hm1Kept cb hcbNotVec
  have hcbLive1 : m1.blocks cb = some cblk := hcbSame1.trans hcbBlk
  have hreadDaf1 : Sem.readVal prog.tags m1 cb (Int64.ofInt 8) (.ptr (.int .u8)) = some dafsa :=
    (readVal_of_blocks_eq hcbSame1).trans hreadDaf
  -- Call `free(psl->dafsa)`
  vc_unfold; vc_unfold; vc_unfold; vc_unfold; vc_unfold
  simp only [hlookupPF_free, henumFree, hprotoFree, hDafFldE, hcbLive1]
  have h8eq : Int64.ofInt (Int64.toInt 0 + (8 : Nat)) = Int64.ofInt 8 := by decide
  simp only [h8eq, hreadDaf1]
  simp only [SpecEnv.insert, freeStringSpecs, VCGen.freeSpec, CallSpec.of_ext,
    beq_self_eq_true, ↓reduceIte, Option.map_some, CTy.unqual, CTy.decay,
    List.map_cons, List.map_nil, Option.some.injEq, exists_eq', true_and]
  -- Split on `dafsa = .null` vs `dafsa = .ptr db 0`
  rcases hmode with ⟨rfl, hsufMode, _, _⟩ | ⟨rfl, _, dafSz, hdsz, ⟨db, dblk, rfl, hdbNeCb, hdbBlk, hdbHeap⟩, _⟩
  · -- `dafsa = .null`: `free(.null)` then `free(psl)`
    have hcastNull : Sem.castVal m1 (.ptr .void) .null = some .null := by
      simp [Sem.castVal, CTy.unqual, CTy.intKind?, CTy.isVoid]
    rw [coerceCallArgs_1 hcastNull]
    dsimp only
    refine ⟨Or.inl rfl, ?_⟩
    intro rv2 m2 os2 hfreeDaf
    obtain ⟨rfl, rfl, _, hm2Eq, _⟩ := hfreeDaf
    have hm2All : ∀ x, m2.blocks x = m1.blocks x := hm2Eq rfl
    -- Call `free(psl)`
    have hcastCb : Sem.castVal m2 (.ptr .void) (.ptr cb 0) = some (.ptr cb 0) :=
      castVal_ptr_eq rfl cb 0
    rw [coerceCallArgs_1 hcastCb]
    dsimp only
    have hcbLive2 : m2.blocks cb = some cblk := (hm2All cb).trans (hcbSame1.trans hcbBlk)
    refine ⟨Or.inr ⟨cb, rfl, cblk, hcbLive2, hcbHeap⟩, ?_⟩
    intro rv3 m3 os3 hfreeCb
    obtain ⟨rfl, rfl, _, _, hfreeCbPtr⟩ := hfreeCb
    obtain ⟨hm3Cb, hm3Other⟩ := hfreeCbPtr cb rfl
    vc_unfold; vc_unfold
    refine ⟨rfl, rfl, fun cb'' harg => ?_⟩
    cases harg
    constructor
    · -- `contextFreed`
      intro b ⟨hcbM, _⟩
      rcases hcbM with h | ⟨v, hv, hvb⟩ | ⟨v, _, _, e, hv, _, _, he, heb⟩ |
          ⟨v, cnt, e, i, r, hv, hcnt, he, hi, hslot, hrb⟩ | ⟨data, _, hd, _, hdb⟩
      · cases h; exact hm3Cb
      · rw [hsufFld] at hv; cases hv
        have hown : vecOwned prog.tags m suffixes b := .inl hvb
        have hneCb : b ≠ cb := fun heq => hcbNotVec (heq ▸ hown)
        exact (hm3Other b hneCb).trans ((hm2All b).trans (hm1Freed b hown))
      · rw [hsufFld] at hv; cases hv
        have hown : vecOwned prog.tags m suffixes b := .inr (.inl ⟨e, he, heb⟩)
        have hneCb : b ≠ cb := fun heq => hcbNotVec (heq ▸ hown)
        exact (hm3Other b hneCb).trans ((hm2All b).trans (hm1Freed b hown))
      · rw [hsufFld] at hv; cases hv
        have hown : vecOwned prog.tags m suffixes b := .inr (.inr ⟨cnt, e, i, r, hcnt, he, hi, hslot, hrb⟩)
        have hneCb : b ≠ cb := fun heq => hcbNotVec (heq ▸ hown)
        exact (hm3Other b hneCb).trans ((hm2All b).trans (hm1Freed b hown))
      · rw [hdafFld] at hd; cases hd; cases hdb
    · -- `FramePreserved`
      apply FramePreserved.of_unchanged
      intro b hnot
      have hneCb : b ≠ cb := fun heq => by
        subst heq; exact hnot ⟨.inl rfl, cblk, hcbBlk, hcbHeap⟩
      have hnotOwn : ¬ vecOwned prog.tags m suffixes b := by
        intro hown
        have hheapB : ∃ blk, m.blocks b = some blk ∧ blk.kind = .heap := by
          rcases hsufMode with rfl | ⟨hvr, _⟩
          · rcases hown with h | ⟨_, h, _⟩ | ⟨_, _, _, _, h, _⟩
            · cases h
            · simp [field?] at h
            · simp [natField?, field?] at h
          · obtain ⟨⟨_, _, hEq, _⟩, _⟩ := hvr
            exact vecOwned_heap_kind hvfPre (hEq ▸ hreadSuf) (hEq ▸ hown)
        rcases hown with hvb | ⟨e, he, heb⟩ | ⟨cnt, e, i, r, hcnt, he, hi, hslot, hrb⟩
        · exact hnot ⟨.inr (.inl ⟨suffixes, hsufFld, hvb⟩), hheapB⟩
        · rcases hsufMode with rfl | ⟨hvr, _⟩
          · simp [field?] at he
          · obtain ⟨_, cap, cnt, _, _, _, _, _, _, _, hmax, hcur, _, _, _, _⟩ := hvr
            exact hnot ⟨.inr (.inr (.inl ⟨suffixes, cap, cnt, e, hsufFld, hmax, hcur, he, heb⟩)), hheapB⟩
        · exact hnot ⟨.inr (.inr (.inr (.inl ⟨suffixes, cnt, e, i, r, hsufFld, hcnt, he, hi, hslot, hrb⟩))), hheapB⟩
      exact (hm3Other b hneCb).trans ((hm2All b).trans (hm1Kept b hnotOwn))
  · -- `suffixes = .null`, `dafsa = .ptr db 0`: `free(db)` then `free(psl)`
    have hnotVecAll : ∀ x, ¬ vecOwned prog.tags m .null x := by
      rintro x (h | ⟨_, h, _⟩ | ⟨_, _, _, _, h, _⟩)
      · cases h
      · simp [field?] at h
      · simp [natField?, field?] at h
    have hm1All : ∀ x, m1.blocks x = m.blocks x := fun x => hm1Kept x (hnotVecAll x)
    have hcastDb : Sem.castVal m1 (.ptr .void) (.ptr db 0) = some (.ptr db 0) :=
      castVal_ptr_eq rfl db 0
    rw [coerceCallArgs_1 hcastDb]
    dsimp only
    have hdbLive1 : m1.blocks db = some dblk := (hm1All db).trans hdbBlk
    refine ⟨Or.inr ⟨db, rfl, dblk, hdbLive1, hdbHeap⟩, ?_⟩
    intro rv2 m2 os2 hfreeDaf
    obtain ⟨rfl, rfl, _, _, hfreeDbPtr⟩ := hfreeDaf
    obtain ⟨hm2Db, hm2Other⟩ := hfreeDbPtr db rfl
    -- Call `free(psl)`
    have hcastCb : Sem.castVal m2 (.ptr .void) (.ptr cb 0) = some (.ptr cb 0) :=
      castVal_ptr_eq rfl cb 0
    rw [coerceCallArgs_1 hcastCb]
    dsimp only
    have hcbLive2 : m2.blocks cb = some cblk :=
      (hm2Other cb hdbNeCb.symm).trans ((hm1All cb).trans hcbBlk)
    refine ⟨Or.inr ⟨cb, rfl, cblk, hcbLive2, hcbHeap⟩, ?_⟩
    intro rv3 m3 os3 hfreeCb
    obtain ⟨rfl, rfl, _, _, hfreeCbPtr⟩ := hfreeCb
    obtain ⟨hm3Cb, hm3Other⟩ := hfreeCbPtr cb rfl
    vc_unfold; vc_unfold
    refine ⟨rfl, rfl, fun cb'' harg => ?_⟩
    cases harg
    constructor
    · -- `contextFreed`
      intro b ⟨hcbM, _⟩
      rcases hcbM with h | ⟨v, hv, hvb⟩ | ⟨v, _, _, _, hv, hmax, _⟩ |
          ⟨v, _, _, _, _, hv, hcur, _⟩ | ⟨data, _, hd, _, hdb⟩
      · cases h; exact hm3Cb
      · rw [hsufFld] at hv; cases hv; cases hvb
      · rw [hsufFld] at hv; cases hv; simp [natField?, field?] at hmax
      · rw [hsufFld] at hv; cases hv; simp [natField?, field?] at hcur
      · rw [hdafFld] at hd; cases hd; cases hdb
        exact (hm3Other db hdbNeCb).trans hm2Db
    · -- `FramePreserved`
      apply FramePreserved.of_unchanged
      intro b hnot
      have hneCb : b ≠ cb := fun heq => by
        subst heq; exact hnot ⟨.inl rfl, cblk, hcbBlk, hcbHeap⟩
      have hneDb : b ≠ db := fun heq => by
        subst b
        exact hnot ⟨.inr (.inr (.inr (.inr ⟨.ptr db 0, dafSz, hdafFld, hdsz, rfl⟩))), dblk, hdbBlk, hdbHeap⟩
      exact (hm3Other b hneCb).trans ((hm2Other b hneDb).trans (hm1All b))

/-- Complete terminating safety for `psl_free` under `RuntimeContracts`, `ApiViewBound` (modulo
per-thread `view.builtin = baseView.builtin`), and `RoGlobalsKept`. Covers `psl = NULL`,
`psl = &builtin_psl`, and every `loadedContextValid` handle. -/
theorem psl_free_terminates_safe {gb sb lb : Nat → UInt64} {eb : UInt64}
    {prog : Prog} {gEnv : Env} {m0 m : Mem} {os0 : OSState}
    {ext : ExtHandler} {isOpen : Libpsl.External.Stdio.OpenStream}
    {baseView view : Libpsl.Contract.ApiView}
    (init : initProg Libpsl.allFiles gb sb lb eb = some (prog, gEnv, m0, os0))
    (runtime : Libpsl.External.RuntimeContracts prog strictPointerConfig ext isOpen)
    (viewBound : ApiViewBound prog m0 os0 isOpen baseView)
    (hbuiltEq : view.builtin = baseView.builtin)
    (hkeep : RoGlobalsKept m0 m)
    {os : OSState} {args : List Val} {s0 : RunState}
    (herr : os.errnoBlk = view.errnoBlock)
    (hpre : psl_free_contract.pre prog.tags (fun _ => False) view m args)
    (htyped : ArgsWellTyped psl_free_contract.paramTys args)
    (henter : callState prog gEnv m os "psl_free" args = some s0) :
    TerminatesSafely prog strictPointerConfig ext s0 ∧
    ∀ rv m' os', Star (Step prog strictPointerConfig ext) s0 (.returned rv m' os') →
      os'.errnoBlk = view.errnoBlock ∧
      psl_free_contract.post prog.tags (fun _ => False) view m args rv m' view ∧
      FramePreserved m m' (psl_free_contract.modSet prog.tags (fun _ => False) view m args) := by
  have hp := VCGen.Call.initProg_progOfTUs init
  obtain ⟨hfree, hvfFn, hpfFn, hprotoFree, hprotoVF, hprotoPF, henumFree, henumVF,
    hlookVF_free, hlookPF_free, hlookPF_vf⟩ := psl_free_linkage init
  obtain ⟨bBi, tyBi, bBiBlk, hBiBind, hBiMem0, hBiKind, hBiRo, _, hBiView, _, _⟩ := viewBound
  have hstBi : prog.fnStatics "psl_builtin" = [] := Libpsl.Proof.initialized_static_env_empty init
  have hstPf : prog.fnStatics "psl_free" = [] := Libpsl.Proof.initialized_static_env_empty init
  have hBiLookPF : (prog.fnStatics "psl_free" ++ prog.globalEnv).lookup "builtin_psl" =
      some (bBi, tyBi) := by
    rw [hstPf, List.nil_append]
    simpa [hstBi] using hBiBind
  obtain ⟨bBiBlk', hBiMem0', hBiKind', hBiRo', hBiZero⟩ :=
    init_builtin_psl_zeroBytes init bBi tyBi hBiLookPF
  rw [hBiMem0] at hBiMem0'; cases hBiMem0'
  have hBiMemM : m.blocks bBi = some bBiBlk := hkeep bBi bBiBlk hBiMem0 hBiKind hBiRo
  cases args with
  | nil =>
      have hlen := htyped.1
      simp [psl_free_contract, pslTU_fn_psl_free] at hlen
  | cons psl rest =>
      cases rest with
      | cons _ _ =>
          have hlen := htyped.1
          simp [psl_free_contract, pslTU_fn_psl_free] at hlen
      | nil =>
          dsimp only [psl_free_contract] at hpre
          rcases hpre with rfl | (⟨b, rfl, hviewB⟩ | hloaded)
          · -- Case 1: `psl = NULL`
            have hwp := Libpsl.Proof.free_static_call (cfg := strictPointerConfig) (ext := ext)
              hpfFn hprotoPF hBiLookPF (initialized_bindingFn_none init _) (.inl rfl) henter
            refine ⟨hwp.terminatesSafely, fun rv m' os' hrun => ?_⟩
            obtain ⟨rfl, hblks, rfl⟩ := hwp.post hrun
            refine ⟨herr, ⟨?_, rfl⟩, FramePreserved.of_unchanged (fun x _ => hblks x)⟩
            intro x hx
            exact False.elim (contextBlockSet_null_empty prog.tags m x hx)
          · -- Case 2: `psl = &builtin_psl`
            have hbEq : b = bBi := (hBiView b).mp (hbuiltEq ▸ hviewB)
            subst hbEq
            have hwp := Libpsl.Proof.free_static_call (cfg := strictPointerConfig) (ext := ext)
              hpfFn hprotoPF hBiLookPF (initialized_bindingFn_none init _) (.inr rfl) henter
            refine ⟨hwp.terminatesSafely, fun rv m' os' hrun => ?_⟩
            obtain ⟨rfl, hblks, rfl⟩ := hwp.post hrun
            refine ⟨herr, ⟨?_, rfl⟩, FramePreserved.of_unchanged (fun x _ => hblks x)⟩
            intro x hx
            exact False.elim (contextBlockSet_builtin_empty hp.1 hBiMemM hBiKind hBiZero x hx)
          · -- Case 3: `loadedContextValid`
            have hloaded0 := hloaded
            obtain ⟨⟨cb, cblk, rfl, hcbBlk, hcbHeap, _, _⟩, _⟩ := hloaded
            have hcbNeBi : cb ≠ bBi := fun heq => by
              subst heq; rw [hBiMemM] at hcbBlk; cases hcbBlk; simp [hBiKind] at hcbHeap
            have hbody := psl_free_loaded_vcFn hp.1 hfree hvfFn hlookVF_free hlookPF_free
              hlookPF_vf hBiLookPF (initialized_bindingFn_none init _) hprotoFree hprotoVF henumFree henumVF runtime.coreLibc
            have hptys : psl_free_contract.paramTys = pslTU_fn_psl_free.params.map (·.ty) := rfl
            have hsc : ∀ p ∈ pslTU_fn_psl_free.params, isScalarPlaceTy p.ty = true := by
              simp [pslTU_fn_psl_free, isScalarPlaceTy, CTy.unqual]
            have hlen : ([Val.ptr cb 0]).length = pslTU_fn_psl_free.params.length := rfl
            have hvt : ∀ pv ∈ pslTU_fn_psl_free.params.zip [Val.ptr cb 0],
                ValScalarTyped pv.1.ty pv.2 :=
              paramsScalarTyped_of_valHasCTy hsc (by rw [← hptys]; exact htyped.2)
            have hwp : WPTerm prog strictPointerConfig ext
                (loadedFreePost prog.tags m os [.ptr cb 0]) s0 := by
              apply WPTerm.callState_of_vcFn (fn := pslTU_fn_psl_free) hpfFn hprotoPF rfl
                (erase_annotateCStmt {} _) hsc _ _ hbody hlen hvt
                ⟨cb, rfl, hcbNeBi, hloaded0⟩ henter
              · exact .inl ⟨rfl, fun _ _ _ _ _ _ hp => hp.1⟩
              · intro mA osA argsA rv m1 m2 osB _ hblks hp
                obtain ⟨hrv, hos, hfn⟩ := hp
                refine ⟨hrv, hos, fun cb' harg => ?_⟩
                obtain ⟨hcf, hfp⟩ := hfn cb' harg
                exact ⟨fun x hx => (hblks x).trans (hcf x hx),
                  FramePreserved.of_blocks_eq hblks hfp⟩
            refine ⟨hwp.terminatesSafely, fun rv m' os' hrun => ?_⟩
            obtain ⟨rfl, rfl, hfn⟩ := hwp.post hrun
            obtain ⟨hcf, hfp⟩ := hfn cb rfl
            exact ⟨herr, ⟨hcf, rfl⟩, hfp⟩

/-- Complete public API safety for `psl_free` under `RuntimeContracts`, `ApiViewBound`, and
`ApiGlobalsKept`. Covers `psl = NULL`, `psl = &builtin_psl`, and every `loadedContextValid`
handle (empty, DAFSA-backed, or vector-backed with arbitrary `0 ≤ cur ≤ max`). -/
theorem psl_free_api_safe {gb sb lb : Nat → UInt64} {eb : UInt64}
    {prog : Prog} {gEnv : Env} {m0 m : Mem} {os0 : OSState}
    {ext : ExtHandler} {isOpen : Libpsl.External.Stdio.OpenStream}
    {view : Libpsl.Contract.ApiView}
    (init : initProg Libpsl.allFiles gb sb lb eb = some (prog, gEnv, m0, os0))
    (runtime : Libpsl.External.RuntimeContracts prog strictPointerConfig ext isOpen)
    (viewBound : ApiViewBound prog m0 os0 isOpen view)
    (hkeep : ApiGlobalsKept prog m0 m) :
    ApiCallSafeAt prog gEnv ext view m psl_free_contract := by
  intro os args s0 herr hpre htyped henter
  have h := psl_free_terminates_safe init runtime viewBound rfl hkeep.1 herr hpre htyped henter
  exact ⟨h.1.1, h.2⟩

end Libpsl.Proof.Handles

