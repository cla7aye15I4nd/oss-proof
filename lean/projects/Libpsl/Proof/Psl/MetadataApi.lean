import Libpsl.Proof.InitBuiltin
import Libpsl.Proof.LinkedLookup
import Libpsl.Proof.Concurrency.Metadata
import C99.Proof.InitContents
import VCGen.AutoCore

namespace Libpsl.Proof

open C99 Machine C99.Sem C99.Spec C99.Proof VCGen VCGen.Call Libpsl.Spec Libpsl.Psl

private theorem allocVarInit_string_cstring {prog : Prog} {env : Env} {m m' : Mem}
    {base strBase : Nat → UInt64} {idx ns ns' n : Nat} {d : VarDecl} {bid : BlockId}
    {ty : CTy} {s : String}
    (hinit : d.init? = some (.expr (.strLit s)))
    (hty : resolveDeclTy d.ty d.init? = .array (.const_ (.int .i8)) (some n))
    (hlen : n = s.utf8ByteSize + 1)
    (hnonnul : ∀ i < s.utf8ByteSize, (s.toUTF8[i]?).getD 0 ≠ 0)
    (hend : (s.toUTF8[s.utf8ByteSize]?).getD 0 = 0)
    (halloc : allocVarInit prog env m base strBase idx ns d = some (bid, ty, m', ns')) :
    ty = .array (.const_ (.int .i8)) (some n) ∧ CString m' (.ptr bid 0) ∧
      ∃ blk, m'.blocks bid = some blk ∧ blk.kind = .global ∧ blk.perm = .ro := by
  obtain ⟨m1, m2, ns1, hchecked, hwrite, hresultTy, hblockOut⟩ :=
    allocVarInit_writeInitVal hinit halloc
  have hres : resolveDeclTy d.ty d.init? = .array (.const_ (.int .i8)) (some n) := hty
  have hsize : sizeofTy prog.tags (.array (.const_ (.int .i8)) (some n)) = n := by
    simp [sizeofTy, IntKind.bytes, IntKind.bits]
  have halign : alignofTy prog.tags (.array (.const_ (.int .i8)) (some n)) = 1 := by
    simp [alignofTy, IntKind.align, IntKind.bytes, IntKind.bits]
  have hn : 1 ≤ n := by rw [hlen]; omega
  have hchecked' : allocChecked m n 1 .rw .global (base idx) (fun _ => .byte 0) =
      some (bid, m1) := by
    simpa [hres, hsize, halign, Nat.max_eq_right hn] using hchecked
  obtain ⟨blk0, hblk0, hsize0, _, _, hkind0, _, hbytes0⟩ :=
    allocChecked_new_block_contents hchecked'
  have hwrite' : writeInitVal prog env m1 strBase bid 0
      (.array (.const_ (.int .i8)) (some (s.utf8ByteSize + 1)))
      (.expr (.strLit s)) ns = some (m2, ns1) := by
    rw [hres] at hwrite
    simpa [hlen] using hwrite
  obtain ⟨blkW, hblkW, hsizeW, hmetaW, hbytesW⟩ :=
    writeInitVal_str_block (s := s) (el := .const_ (.int .i8)) hblk0
      (by simpa [hlen] using hsize0) (by intro i; simpa using hbytes0 i) hwrite'
  have hblockFinal : m'.blocks bid = some { blkW with perm := .ro } := by
    rw [hblockOut, hres]
    have hro : (CTy.array (CTy.const_ (CTy.int .i8)) (some n)).isReadOnly = true := by rfl
    simp [hro, hblkW]
  have hkindW : blkW.kind = .global := hmetaW.2.2.2.1.trans hkind0
  have hcs : CString m' (.ptr bid 0) := by
    refine CString.of_block_string hblockFinal (by simpa [hlen] using hsizeW) hbytesW
      hnonnul hend
  exact ⟨hresultTy.trans hty, hcs,
    ⟨{ blkW with perm := .ro }, hblockFinal, hkindW, rfl⟩⟩

private theorem dist_alloc_cstring {env : Env} {m m' : Mem} {gb lb : Nat → UInt64}
    {idx ns ns' : Nat} {bid : BlockId} {ty : CTy}
    (h : allocVarInit (progOfTUs Libpsl.allFiles) env m gb lb idx ns
      pslTU_global__psl_dist_filename = some (bid, ty, m', ns')) :
    ty = CTy.array (CTy.const_ (CTy.int .i8)) (some 1) ∧ CString m' (.ptr bid 0) ∧
      ∃ blk, m'.blocks bid = some blk ∧ blk.kind = .global ∧ blk.perm = .ro := by
  simp only [pslTU_global__psl_dist_filename] at h
  unfold allocVarInit at h
  simp only [resolveDeclTy] at h
  let arr : CTy := CTy.array (CTy.const_ (CTy.int .i8)) (some 1)
  have hsize : sizeofTy (progOfTUs Libpsl.allFiles).tags arr = 1 := by
    simp [arr, sizeofTy, IntKind.bytes, IntKind.bits]
  have halign : alignofTy (progOfTUs Libpsl.allFiles).tags arr = 1 := by
    simp [arr, alignofTy, IntKind.align, IntKind.bytes, IntKind.bits]
  have hsize' : sizeofTy (progOfTUs Libpsl.allFiles).tags
      (CTy.array (CTy.const_ (CTy.int .i8)) (some 1)) = 1 := by simpa [arr] using hsize
  have halign' : alignofTy (progOfTUs Libpsl.allFiles).tags
      (CTy.array (CTy.const_ (CTy.int .i8)) (some 1)) = 1 := by simpa [arr] using halign
  rw [hsize', halign'] at h
  simp only [Nat.max_self, bind, Option.bind] at h
  cases ha : allocChecked m 1 1 .rw .global (gb idx) (fun _ => .byte 0) with
  | none => simp [ha] at h
  | some pair =>
      rcases pair with ⟨bid0, m1⟩
      simp only [ha] at h
      cases hw : writeInitVal (progOfTUs Libpsl.allFiles) env m1 lb bid0 0 arr
          (.expr (.strLit "")) ns with
      | none => simp [hw, arr] at h
      | some out =>
          rcases out with ⟨m2, ns2⟩
          simp only [hw, arr, pure, Pure.pure, CTy.isReadOnly] at h
          simp only [Option.some.injEq, Prod.mk.injEq] at h
          rcases h with ⟨rfl, rfl, hmEq, rfl⟩
          have hsz : 1 < ptrDiffLimit := by decide
          have hal : 0 < 1 := by decide
          have hbase : (gb idx).toNat % 1 = 0 := by omega
          have halloc : m.alloc 1 1 .rw .global (gb idx) (fun _ => .byte 0)
              hsz hal hbase = (bid0, m1) := by
            simpa [allocChecked, hsz, hal, hbase] using ha
          have hbid : bid0 = m.nextBlock := allocChecked_bid_eq_nextBlock ha
          let blk0 : Block := ⟨1, 1, .rw, .global, gb idx, (fun _ => .byte 0), hsz, hal, hbase⟩
          have hblkAlloc := alloc_blocks_eq m 1 1 .rw .global (gb idx)
            (fun _ => .byte 0) hsz hal hbase
          have hblk : m1.blocks bid0 = some blk0 := by
            have hm1 : m1 = (m.alloc 1 1 .rw .global (gb idx) (fun _ => .byte 0)
                hsz hal hbase).2 := (congrArg Prod.snd halloc).symm
            rw [hm1, hbid]
            simpa [blk0] using hblkAlloc
          have hlen : ("" : String).utf8ByteSize = 0 := by decide
          have hw' : writeInitVal (progOfTUs Libpsl.allFiles) env m1 lb bid0 0
              (.array (.const_ (.int .i8)) (some ("".utf8ByteSize + 1)))
              (.expr (.strLit "")) ns = some (m2, ns2) := by simpa [arr, hlen] using hw
          obtain ⟨blkW, hblkW, hsizeW, hmetaW, hbytesW⟩ :=
            writeInitVal_str_block (strBase := lb) (s := "") (el := .const_ (.int .i8))
              hblk (by simp [blk0, hlen]) (by intro i; rfl) hw'
          have hblkFinal : m'.blocks bid0 = some { blkW with perm := .ro } := by
            rw [← hmEq]
            simp only [beq_self_eq_true, ↓reduceIte, hblkW, Option.map_some]
          have hterm : ("" : String).utf8ByteSize = 0 := by decide
          have hnul : ("" : String).toUTF8[0]?.getD 0 = 0 := by decide
          have hcs : CString m' (.ptr bid0 0) := by
            refine CString.of_block_string hblkFinal (by simpa [hterm] using hsizeW) ?_ ?_ hnul
            · intro i
              simpa using hbytesW i
            · intro i hi
              omega
          rcases hmetaW with ⟨_, _, _, hkindW, _⟩
          have hkind : blkW.kind = .global := by
            simpa [blk0] using hkindW
          have hro : ({ blkW with perm := .ro } : Block).perm = .ro := rfl
          exact ⟨rfl, hcs, { blkW with perm := .ro }, hblkFinal, hkind, hro⟩


private theorem linked_dist_decl {link : Linkage} {d : VarDecl}
    (hmem : (link, d) ∈ (progOfTUs Libpsl.allFiles).globals)
    (hname : d.name = "_psl_dist_filename") :
    d = pslTU_global__psl_dist_filename := by
  rw [linked_globalEntries] at hmem
  rcases List.mem_append.mp hmem with htable | hpsl
  · simp only [List.mem_singleton] at htable
    cases htable
    simp [Libpsl.Lookup.lookupTU_global_multibyte_length_table] at hname
  · have entries : globalEntries Libpsl.Psl.pslTU =
        [(.static_, Libpsl.Psl.pslTU_global_kDafsa),
         (.static_, Libpsl.Psl.pslTU_global__psl_file_time),
         (.static_, Libpsl.Psl.pslTU_global__psl_nsuffixes),
         (.static_, Libpsl.Psl.pslTU_global__psl_nexceptions),
         (.static_, Libpsl.Psl.pslTU_global__psl_nwildcards),
         (.static_, Libpsl.Psl.pslTU_global__psl_sha1_checksum),
         (.static_, Libpsl.Psl.pslTU_global__psl_filename),
         (.static_, Libpsl.Psl.pslTU_global_builtin_psl),
         (.static_, Libpsl.Psl.pslTU_global__psl_dist_filename),
         (.static_, Libpsl.Psl.pslTU_global_maxint)] := by rfl
    rw [entries] at hpsl
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hpsl
    rcases hpsl with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9
    · cases h0; simp [pslTU_global_kDafsa] at hname
    · cases h1; simp [pslTU_global__psl_file_time] at hname
    · cases h2; simp [pslTU_global__psl_nsuffixes] at hname
    · cases h3; simp [pslTU_global__psl_nexceptions] at hname
    · cases h4; simp [pslTU_global__psl_nwildcards] at hname
    · cases h5; simp [pslTU_global__psl_sha1_checksum] at hname
    · cases h6; simp [pslTU_global__psl_filename] at hname
    · cases h7; simp [pslTU_global_builtin_psl] at hname
    · cases h8; rfl
    · cases h9; simp [pslTU_global_maxint] at hname

private theorem init_stages {gb sb lb : Nat → UInt64} {eb : UInt64}
    {p : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (hinit : initProg Libpsl.allFiles gb sb lb eb = some (p, gEnv, m0, os0)) :
    ∃ eBid mE env1 m1 ns1 fnStat m2,
      allocChecked Mem.empty 4 4 .rw .global eb (fun _ => .byte 0) = some (eBid, mE) ∧
      initProg.initGlobs gb lb (progOfTUs Libpsl.allFiles) 0 0
        [("errno", eBid, .int .i32)] mE (progOfTUs Libpsl.allFiles).globals =
        some (env1, m1, ns1) ∧
      initProg.initStatics sb lb (progOfTUs Libpsl.allFiles) env1 0 ns1 m1 []
        ((Libpsl.allFiles.flatMap (·.items)).filterMap fun
          | .fnDef f => some f
          | _ => none) = some (fnStat, m2) ∧
      gEnv = env1 ∧ m0 = m2 := by
  unfold initProg at hinit
  simp only [bind, Option.bind] at hinit
  split at hinit
  · cases hinit
  · next pe halloc =>
      rcases pe with ⟨eBid, mE⟩
      dsimp only at hinit
      split at hinit
      · cases hinit
      · next pg hg =>
          rcases pg with ⟨env1, m1, ns1⟩
          dsimp only at hinit
          split at hinit
          · cases hinit
          · next ps hs =>
              rcases ps with ⟨fnStat, m2⟩
              dsimp only at hinit
              simp only [pure, Pure.pure, Option.some.injEq, Prod.mk.injEq] at hinit
              rcases hinit with ⟨rfl, rfl, rfl, rfl⟩
              exact ⟨eBid, mE, env1, m1, ns1, fnStat, m2, halloc, hg, hs, rfl, rfl⟩

private theorem initStatics_unchanged {staticBase strBase : Nat → UInt64}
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

private theorem dist_init_cstring {gb sb lb : Nat → UInt64} {eb : UInt64}
    {p : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (hinit : initProg Libpsl.allFiles gb sb lb eb = some (p, gEnv, m0, os0)) :
    ∃ bid ty, gEnv.lookup "_psl_dist_filename" = some (bid, ty) ∧
      ty = CTy.array (CTy.const_ (CTy.int .i8)) (some 1) ∧ CString m0 (.ptr bid 0) ∧
      ∃ blk, m0.blocks bid = some blk ∧ blk.kind = .global ∧ blk.perm = .ro := by
  obtain ⟨eBid, mE, env1, m1, ns1, fnStat, m2, he, hg, hs, rfl, rfl⟩ :=
    init_stages hinit
  have hstatics : m0 = m1 := by
    have hno : ∀ f ∈ (Libpsl.allFiles.flatMap (·.items)).filterMap
        (fun | .fnDef f => some f | _ => none), collectFnStatics f.body = [] :=
      Libpsl.Proof.allFiles_noStatics
    exact initStatics_unchanged hno hs
  let name := "_psl_dist_filename"
  let arrTy := CTy.array (CTy.const_ (CTy.int .i8)) (some 1)
  let P : BlockId → CTy → Mem → Prop := fun bid ty mem =>
    ty = arrTy ∧ CString mem (.ptr bid 0) ∧
      ∃ blk, mem.blocks bid = some blk ∧ blk.kind = .global ∧ blk.perm = .ro
  have hnew : ∀ {e : Env} {mem : Mem} {i n : Nat} {link : Linkage} {d : VarDecl}
      {bid : BlockId} {ty : CTy} {mm : Mem} {nn : Nat},
      (link, d) ∈ (progOfTUs Libpsl.allFiles).globals → d.name = name →
      allocVarInit (progOfTUs Libpsl.allFiles) e mem gb lb i n d =
        some (bid, ty, mm, nn) → P bid ty mm := by
    intro e mem i n link d bid ty mm nn hmem hname halloc
    have hd : d = pslTU_global__psl_dist_filename := linked_dist_decl hmem hname
    subst d
    obtain ⟨hty, hcs, hblk⟩ := dist_alloc_cstring halloc
    exact ⟨hty, hcs, hblk⟩
  have hkeep : ∀ {e : Env} {mem : Mem} {i n : Nat} {link : Linkage} {d : VarDecl}
      {bid : BlockId} {ty : CTy} {newBid : BlockId} {newTy : CTy} {mm : Mem} {nn : Nat},
      (link, d) ∈ (progOfTUs Libpsl.allFiles).globals → P bid ty mem →
      allocVarInit (progOfTUs Libpsl.allFiles) e mem gb lb i n d =
        some (newBid, newTy, mm, nn) → P bid ty mm := by
    intro e mem i n link d bid ty newBid newTy mm nn hmem hP halloc
    obtain ⟨hty, hcs, blk, hblk, hkind, hperm⟩ := hP
    have hblk' := allocVarInit_preserves_block hblk halloc
    rcases hcs with ⟨b, off, len, hptr, hstrlen⟩
    have hcs' : CString mm (.ptr bid 0) := by
      refine ⟨b, off, len, hptr, ?_⟩
      have hptrEq : bid = b ∧ (0 : Int64) = off := by
        injection hptr with hbid hoff
        exact ⟨hbid, hoff⟩
      rcases hptrEq with ⟨hbid, hoff⟩
      rw [hbid.symm, hoff.symm] at hstrlen ⊢
      unfold Mem.strlenAt at hstrlen ⊢
      rw [hblk] at hstrlen
      rw [hblk']
      exact hstrlen
    exact ⟨hty, hcs', blk, hblk', hkind, hperm⟩
  have hin : ∀ {bid : BlockId} {ty : CTy},
      [("errno", eBid, CTy.int .i32)].lookup name = some (bid, ty) → P bid ty mE := by
    intro bid ty hlookup
    simp [List.lookup, name] at hlookup
  have hfinal : ∀ {bid : BlockId} {ty : CTy},
      gEnv.lookup name = some (bid, ty) → P bid ty m1 :=
    C99.Proof.initGlobs_binding_property (name := name) P hnew hkeep hin hg
  have hmem : name ∈ (progOfTUs Libpsl.allFiles).globals.map (fun item => item.2.name) := by
    rw [linked_globalEntries]
    have entries : globalEntries Libpsl.Psl.pslTU =
        [(.static_, Libpsl.Psl.pslTU_global_kDafsa),
         (.static_, Libpsl.Psl.pslTU_global__psl_file_time),
         (.static_, Libpsl.Psl.pslTU_global__psl_nsuffixes),
         (.static_, Libpsl.Psl.pslTU_global__psl_nexceptions),
         (.static_, Libpsl.Psl.pslTU_global__psl_nwildcards),
         (.static_, Libpsl.Psl.pslTU_global__psl_sha1_checksum),
         (.static_, Libpsl.Psl.pslTU_global__psl_filename),
         (.static_, Libpsl.Psl.pslTU_global_builtin_psl),
         (.static_, Libpsl.Psl.pslTU_global__psl_dist_filename),
         (.static_, Libpsl.Psl.pslTU_global_maxint)] := by rfl
    rw [entries]
    simp [name, Libpsl.Lookup.lookupTU_global_multibyte_length_table,
      pslTU_global__psl_dist_filename]
  have hsome := initProg_global_lookup_isSome_of_mem hmem hinit
  obtain ⟨entry, hbinding⟩ := Option.isSome_iff_exists.mp hsome
  rcases entry with ⟨bid, ty⟩
  have ⟨hty, hcs, blk, hblk, hkind, hperm⟩ := hfinal hbinding
  refine ⟨bid, ty, ?_, ?_, ?_, ?_⟩
  · simpa using hbinding
  · exact hty
  · simpa [hstatics] using hcs
  · refine ⟨blk, ?_, hkind, hperm⟩
    simpa [hstatics] using hblk

private theorem dist_vc {p : Prog} {ext : ExtHandler} {b : BlockId} {ty : CTy}
    (bind : (p.fnStatics "psl_dist_filename" ++ p.globalEnv).lookup
      "_psl_dist_filename" = some (b, ty))
    (hty : ty = .array (.const_ (.int .i8)) (some 1)) :
    vcFn p strictPointerConfig (SpecEnv.empty p strictPointerConfig ext)
      pslTU_fn_psl_dist_filename (annotateCStmt {} pslTU_fn_psl_dist_filename.body)
      (fun _ _ args => args = [])
      (fun m os _ rv m' os' => rv = .ptr b 0 ∧ (∀ id, m'.blocks id = m.blocks id) ∧ os' = os) := by
  intro m os args _ _ h
  subst args
  dsimp only [pslTU_fn_psl_dist_filename, annotateCStmt, annotateCStmtAux,
    annotateCStmtListAux, fnEntryState, fnEntryPost, List.length_nil, List.take_zero,
    List.zip, List.zipWith, List.reverse, List.reverseAux, List.map]
  vc_unfold
  unfold vcVarCont
  simp only [bind]
  rw [hty]
  simp [vcReadHeapPlace, vcCast, vcPureCast?, CTy.isVoid, CTy.intKind?, CTy.unqual]

private theorem initDist_definition_and_prototype
    {gb sb lb : Nat → UInt64} {eb : UInt64} {p : Prog} {gEnv : Env}
    {m0 : Mem} {os0 : OSState}
    (init : initProg Libpsl.allFiles gb sb lb eb = some (p, gEnv, m0, os0)) :
    p.fns "psl_dist_filename" = some pslTU_fn_psl_dist_filename ∧
    p.fnProtos "psl_dist_filename" = some (pslTU_fn_psl_dist_filename.retTy,
      pslTU_fn_psl_dist_filename.params.map (·.ty), false) := by
  have h := initProg_progOfTUs init
  constructor
  · rw [h.2.1]
    rfl
  · rw [h.2.2.1]
    rfl

/-- The linked distribution-filename getter returns the initialized empty source array.
    The initializer's read-only global block is preserved across the caller history. -/
theorem psl_dist_filename_api_safe {gb sb lb : Nat → UInt64} {eb : UInt64}
    {p : Prog} {gEnv : Env} {m₀ : Mem} {os₀ : OSState} {view : Libpsl.Contract.ApiView}
    {ext : ExtHandler} {m : Mem}
    (init : initProg Libpsl.allFiles gb sb lb eb = some (p, gEnv, m₀, os₀))
    (hkeep : RoGlobalsKept m₀ m) :
    ApiCallSafeAt p gEnv ext view m psl_dist_filename_contract := by
  obtain ⟨b, ty, hglobalBind, hty, hcs0, blk, hblk0, hkind, hro⟩ := dist_init_cstring init
  have hblk : m.blocks b = some blk := hkeep b blk hblk0 hkind hro
  have hcs : CString m (.ptr b 0) := by
    rcases hcs0 with ⟨bid, off, len, hptr, hstrlen⟩
    have hb : b = bid ∧ (0 : Int64) = off := by
      injection hptr with hbid hoff
      exact ⟨hbid, hoff⟩
    refine ⟨bid, off, len, hptr, ?_⟩
    rw [hb.1.symm, hb.2.symm] at hstrlen ⊢
    unfold Mem.strlenAt at hstrlen ⊢
    rw [hblk0] at hstrlen
    rw [hblk]
    exact hstrlen
  obtain ⟨found, sig⟩ := initDist_definition_and_prototype init
  have hstatic := initialized_static_env_empty (name := "psl_dist_filename") init
  have hprog := initProg_progOfTUs init
  have hbind : (p.fnStatics "psl_dist_filename" ++ p.globalEnv).lookup
      "_psl_dist_filename" = some (b, ty) := by
    rw [hstatic, List.nil_append, hprog.2.2.2]
    exact hglobalBind
  intro os args s errno _ typed enter
  have nil : args = [] := List.eq_nil_of_length_eq_zero typed.1
  subst args
  have call : WPTerm p strictPointerConfig ext
      (fun rv m' os' => rv = .ptr b 0 ∧ (∀ id, m'.blocks id = m.blocks id) ∧ os' = os) s := by
    apply WPTerm.callState_of_vcFn (fn := pslTU_fn_psl_dist_filename) found sig rfl
      (erase_annotateCStmt {} _) _ _ _ (dist_vc hbind hty) _ _ rfl enter
    · intro param member
      cases member
    · refine Or.inr ⟨rfl, ?_⟩
      intro _ _ _ rv _ _ post
      rw [post.1]
      simp [ValScalarTyped, pslTU_fn_psl_dist_filename, CTy.unqual]
    · intro _ _ _ _ _ _ _ _ equal post
      exact ⟨post.1, fun id => (equal id).trans (post.2.1 id), post.2.2⟩
    · rfl
    · intro _ member
      cases member
  refine ⟨call.safe, ?_⟩
  intro rv m' os' exec
  obtain ⟨rfl, same, rfl⟩ := call.post exec
  refine ⟨errno, ?_, ?_⟩
  · refine ⟨?_, rfl⟩
    rcases hcs with ⟨bid, off, len, hptr, hstrlen⟩
    refine ⟨bid, off, len, hptr, ?_⟩
    unfold Mem.strlenAt at hstrlen ⊢
    rw [same bid]
    exact hstrlen
  · refine ⟨fun id _ _ => same id, ?_⟩
    intro id blk hnone hnew _
    rw [same id, hnone] at hnew
    cases hnew

end Libpsl.Proof
