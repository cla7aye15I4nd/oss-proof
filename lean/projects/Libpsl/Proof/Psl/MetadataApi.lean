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
    have hro : (CTy.array (CTy.const_ (CTy.int .i8)) (some n)).isReadOnly = true := rfl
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

private theorem linked_filename_decl {link : Linkage} {d : VarDecl}
    (hmem : (link, d) ∈ (progOfTUs Libpsl.allFiles).globals)
    (hname : d.name = "_psl_filename") : d = pslTU_global__psl_filename := by
  rw [linked_globalEntries] at hmem
  rcases List.mem_append.mp hmem with htable | hpsl
  · simp only [List.mem_singleton] at htable
    cases htable
    simp [Libpsl.Lookup.lookupTU_global_multibyte_length_table] at hname
  · have entries : globalEntries Libpsl.Psl.pslTU =
        [(.static_, pslTU_global_kDafsa), (.static_, pslTU_global__psl_file_time),
         (.static_, pslTU_global__psl_nsuffixes), (.static_, pslTU_global__psl_nexceptions),
         (.static_, pslTU_global__psl_nwildcards), (.static_, pslTU_global__psl_sha1_checksum),
         (.static_, pslTU_global__psl_filename), (.static_, pslTU_global_builtin_psl),
         (.static_, pslTU_global__psl_dist_filename), (.static_, pslTU_global_maxint)] := by rfl
    rw [entries] at hpsl
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hpsl
    rcases hpsl with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9
    · cases h0; simp [pslTU_global_kDafsa] at hname
    · cases h1; simp [pslTU_global__psl_file_time] at hname
    · cases h2; simp [pslTU_global__psl_nsuffixes] at hname
    · cases h3; simp [pslTU_global__psl_nexceptions] at hname
    · cases h4; simp [pslTU_global__psl_nwildcards] at hname
    · cases h5; simp [pslTU_global__psl_sha1_checksum] at hname
    · cases h6; rfl
    · cases h7; simp [pslTU_global_builtin_psl] at hname
    · cases h8; simp [pslTU_global__psl_dist_filename] at hname
    · cases h9; simp [pslTU_global_maxint] at hname

private theorem linked_sha1_decl {link : Linkage} {d : VarDecl}
    (hmem : (link, d) ∈ (progOfTUs Libpsl.allFiles).globals)
    (hname : d.name = "_psl_sha1_checksum") : d = pslTU_global__psl_sha1_checksum := by
  rw [linked_globalEntries] at hmem
  rcases List.mem_append.mp hmem with htable | hpsl
  · simp only [List.mem_singleton] at htable
    cases htable
    simp [Libpsl.Lookup.lookupTU_global_multibyte_length_table] at hname
  · have entries : globalEntries Libpsl.Psl.pslTU =
        [(.static_, pslTU_global_kDafsa), (.static_, pslTU_global__psl_file_time),
         (.static_, pslTU_global__psl_nsuffixes), (.static_, pslTU_global__psl_nexceptions),
         (.static_, pslTU_global__psl_nwildcards), (.static_, pslTU_global__psl_sha1_checksum),
         (.static_, pslTU_global__psl_filename), (.static_, pslTU_global_builtin_psl),
         (.static_, pslTU_global__psl_dist_filename), (.static_, pslTU_global_maxint)] := by rfl
    rw [entries] at hpsl
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hpsl
    rcases hpsl with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9
    · cases h0; simp [pslTU_global_kDafsa] at hname
    · cases h1; simp [pslTU_global__psl_file_time] at hname
    · cases h2; simp [pslTU_global__psl_nsuffixes] at hname
    · cases h3; simp [pslTU_global__psl_nexceptions] at hname
    · cases h4; simp [pslTU_global__psl_nwildcards] at hname
    · cases h5; rfl
    · cases h6; simp [pslTU_global__psl_filename] at hname
    · cases h7; simp [pslTU_global_builtin_psl] at hname
    · cases h8; simp [pslTU_global__psl_dist_filename] at hname
    · cases h9; simp [pslTU_global_maxint] at hname

private theorem linked_string_global_name_mem {name : String}
    (hname : name = "_psl_filename" ∨ name = "_psl_sha1_checksum") :
    name ∈ (progOfTUs Libpsl.allFiles).globals.map (fun item => item.2.name) := by
  rw [linked_globalEntries]
  have entries : globalEntries Libpsl.Psl.pslTU =
        [(.static_, pslTU_global_kDafsa), (.static_, pslTU_global__psl_file_time),
         (.static_, pslTU_global__psl_nsuffixes), (.static_, pslTU_global__psl_nexceptions),
         (.static_, pslTU_global__psl_nwildcards), (.static_, pslTU_global__psl_sha1_checksum),
         (.static_, pslTU_global__psl_filename), (.static_, pslTU_global_builtin_psl),
         (.static_, pslTU_global__psl_dist_filename), (.static_, pslTU_global_maxint)] := by rfl
  rw [entries]
  rcases hname with h | h <;> subst name <;>
    simp [Libpsl.Lookup.lookupTU_global_multibyte_length_table,
      pslTU_global_kDafsa, pslTU_global__psl_file_time, pslTU_global__psl_nsuffixes,
      pslTU_global__psl_nexceptions, pslTU_global__psl_nwildcards,
      pslTU_global__psl_sha1_checksum, pslTU_global__psl_filename,
      pslTU_global_builtin_psl, pslTU_global__psl_dist_filename, pslTU_global_maxint]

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
              rw [C99.Proof.linkTUs_of_noFunctionAliases allFiles_noFunctionAliases] at hs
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

private theorem init_global_string {gb sb lb : Nat → UInt64} {eb : UInt64}
    {p : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {name : String} {decl : VarDecl} {s : String}
    (hinit : initProg Libpsl.allFiles gb sb lb eb = some (p, gEnv, m0, os0))
    (hnotErrno : name ≠ "errno")
    (hmem : name ∈ (progOfTUs Libpsl.allFiles).globals.map (fun item => item.2.name))
    (hunique : ∀ {link : Linkage} {d : VarDecl},
      (link, d) ∈ (progOfTUs Libpsl.allFiles).globals → d.name = name → d = decl)
    (hdeclInit : decl.init? = some (.expr (.strLit s)))
    (hdeclTy : resolveDeclTy decl.ty decl.init? =
      .array (.const_ (.int .i8)) (some (s.utf8ByteSize + 1)))
    (hnonnul : ∀ i < s.utf8ByteSize, (s.toUTF8[i]?).getD 0 ≠ 0)
    (hend : (s.toUTF8[s.utf8ByteSize]?).getD 0 = 0) :
    ∃ bid ty, gEnv.lookup name = some (bid, ty) ∧
      ty = .array (.const_ (.int .i8)) (some (s.utf8ByteSize + 1)) ∧ CString m0 (.ptr bid 0) ∧
      ∃ blk, m0.blocks bid = some blk ∧ blk.kind = .global ∧ blk.perm = .ro := by
  obtain ⟨eBid, mE, env1, m1, ns1, fnStat, m2, he, hg, hs, rfl, rfl⟩ := init_stages hinit
  have hstatics : m0 = m1 := by
    have hno : ∀ f ∈ (Libpsl.allFiles.flatMap (·.items)).filterMap
        (fun | .fnDef f => some f | _ => none), collectFnStatics f.body = [] :=
      Libpsl.Proof.allFiles_noStatics
    exact initStatics_unchanged hno hs
  let arr := CTy.array (CTy.const_ (CTy.int .i8)) (some (s.utf8ByteSize + 1))
  let P : BlockId → CTy → Mem → Prop := fun bid ty mem =>
    ty = arr ∧ CString mem (.ptr bid 0) ∧
      ∃ blk, mem.blocks bid = some blk ∧ blk.kind = .global ∧ blk.perm = .ro
  have hnew : ∀ {e : Env} {mem : Mem} {i n : Nat} {link : Linkage} {d : VarDecl}
      {bid : BlockId} {ty : CTy} {mm : Mem} {nn : Nat},
      (link, d) ∈ (progOfTUs Libpsl.allFiles).globals → d.name = name →
      allocVarInit (progOfTUs Libpsl.allFiles) e mem gb lb i n d = some (bid, ty, mm, nn) →
        P bid ty mm := by
    intro e mem i n link d bid ty mm nn hmember hname halloc
    have hd := hunique hmember hname
    subst d
    have hty' : resolveDeclTy decl.ty decl.init? = arr := by simpa [arr] using hdeclTy
    exact allocVarInit_string_cstring hdeclInit hty' rfl hnonnul hend halloc
  have hkeep : ∀ {e : Env} {mem : Mem} {i n : Nat} {link : Linkage} {d : VarDecl}
      {bid : BlockId} {ty : CTy} {newBid : BlockId} {newTy : CTy} {mm : Mem} {nn : Nat},
      (link, d) ∈ (progOfTUs Libpsl.allFiles).globals → P bid ty mem →
      allocVarInit (progOfTUs Libpsl.allFiles) e mem gb lb i n d =
        some (newBid, newTy, mm, nn) → P bid ty mm := by
    intro e mem i n link d bid ty newBid newTy mm nn _ ⟨hty, hcs, blk, hblk, hkind, hperm⟩ halloc
    have hblk' := allocVarInit_preserves_block hblk halloc
    rcases hcs with ⟨b, off, len, hptr, hstrlen⟩
    have hptrEq : bid = b ∧ (0 : Int64) = off := by
      injection hptr with hbid hoff
      exact ⟨hbid, hoff⟩
    rcases hptrEq with ⟨hbid, hoff⟩
    have hcs' : CString mm (.ptr bid 0) := by
      refine ⟨b, off, len, hptr, ?_⟩
      rw [hbid.symm, hoff.symm] at hstrlen ⊢
      unfold Mem.strlenAt at hstrlen ⊢
      rw [hblk] at hstrlen
      rw [hblk']
      exact hstrlen
    exact ⟨hty, hcs', blk, hblk', hkind, hperm⟩
  have hin : ∀ {bid : BlockId} {ty : CTy},
      [("errno", eBid, .int .i32)].lookup name = some (bid, ty) → P bid ty mE := by
    intro bid ty hlookup
    simp [List.lookup, hnotErrno] at hlookup
  have hfinal : ∀ {bid : BlockId} {ty : CTy},
      gEnv.lookup name = some (bid, ty) → P bid ty m1 :=
    C99.Proof.initGlobs_binding_property (name := name) P hnew hkeep hin hg
  have hsome := initProg_global_lookup_isSome_of_mem hmem hinit
  obtain ⟨entry, hbinding⟩ := Option.isSome_iff_exists.mp hsome
  rcases entry with ⟨bid, ty⟩
  have ⟨hty, hcs, blk, hblk, hkind, hperm⟩ := hfinal hbinding
  exact ⟨bid, ty, hbinding, hty, by simpa [hstatics] using hcs,
    blk, by simpa [hstatics] using hblk, hkind, hperm⟩

theorem dist_init_cstring {gb sb lb : Nat → UInt64} {eb : UInt64}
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

def builtinFilenameString : String := "public_suffix_list.dat"
def builtinSha1String : String := "ecd73e513368ee32a1d0c8b3efac6c838fa02540"

private def fileTimeTy : CTy :=
  .typedef "time_t" (.typedef "__time_t" (.int .i64))

private theorem linked_fileTime_decl {link : Linkage} {d : VarDecl}
    (hmem : (link, d) ∈ (progOfTUs Libpsl.allFiles).globals)
    (hname : d.name = "_psl_file_time") : d = pslTU_global__psl_file_time := by
  rw [linked_globalEntries] at hmem
  rcases List.mem_append.mp hmem with htable | hpsl
  · simp only [List.mem_singleton] at htable
    cases htable
    simp [Libpsl.Lookup.lookupTU_global_multibyte_length_table] at hname
  · have entries : globalEntries Libpsl.Psl.pslTU =
        [(.static_, pslTU_global_kDafsa), (.static_, pslTU_global__psl_file_time),
         (.static_, pslTU_global__psl_nsuffixes), (.static_, pslTU_global__psl_nexceptions),
         (.static_, pslTU_global__psl_nwildcards), (.static_, pslTU_global__psl_sha1_checksum),
         (.static_, pslTU_global__psl_filename), (.static_, pslTU_global_builtin_psl),
         (.static_, pslTU_global__psl_dist_filename), (.static_, pslTU_global_maxint)] := by rfl
    rw [entries] at hpsl
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hpsl
    rcases hpsl with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9
    · cases h0; simp [pslTU_global_kDafsa] at hname
    · cases h1; rfl
    · cases h2; simp [pslTU_global__psl_nsuffixes] at hname
    · cases h3; simp [pslTU_global__psl_nexceptions] at hname
    · cases h4; simp [pslTU_global__psl_nwildcards] at hname
    · cases h5; simp [pslTU_global__psl_sha1_checksum] at hname
    · cases h6; simp [pslTU_global__psl_filename] at hname
    · cases h7; simp [pslTU_global_builtin_psl] at hname
    · cases h8; simp [pslTU_global__psl_dist_filename] at hname
    · cases h9; simp [pslTU_global_maxint] at hname

private theorem fileTime_write_readback {prog : Prog} {env : Env} {m m' : Mem}
    {strBase : Nat → UInt64} {b : BlockId} {blk : Block} {ns ns' : Nat}
    (hblk : m.blocks b = some blk)
    (hwrite : writeInitVal prog env m strBase b 0 fileTimeTy
      (.expr (.lit 1784989194)) ns = some (m', ns')) :
    readVal prog.tags m' b 0 fileTimeTy =
      some (.int .i64 (BitVec.ofInt 64 1784989194)) := by
  have hnot : ∀ (s : String) (elem : CTy) (len : Option Nat),
      fileTimeTy.unqual = .array elem len → CExpr.lit 1784989194 ≠ .strLit s := by
    intro s elem len hty
    simp [fileTimeTy, CTy.unqual] at hty
  have hnot2 : ∀ (bs : List UInt8) (elem : CTy) (len : Option Nat),
      fileTimeTy.unqual = .array elem len → CExpr.lit 1784989194 ≠ .bytesLit bs := by
    intro bs elem len hty
    simp [fileTimeTy, CTy.unqual] at hty
  rw [writeInitVal.eq_3 prog env m strBase b 0 fileTimeTy ns
    (.lit 1784989194) hnot hnot2] at hwrite
  simp only [evalConstExpr, bind, Option.bind] at hwrite
  simp only [Option.map_eq_some_iff, Prod.mk.injEq] at hwrite
  rcases hwrite with ⟨mw, hwr, rfl, rfl⟩
  have hsrc : valAsInt? (ofIntCast .i32 1784989194) = some (.i32, 1784989194) := by
    decide
  have hdst : valAsInt? (.int .i64 (BitVec.ofInt 64 1784989194)) =
      some (.i64, 1784989194) := by decide
  exact readVal_writeVal_int_source (ty := fileTimeTy) (k := .i64)
    (ks := .i32) (iv := 1784989194) (by simp [fileTimeTy, CTy.unqual])
    hsrc hdst hblk hwr

private theorem init_fileTime_readback {gb sb lb : Nat → UInt64} {eb : UInt64}
    {p : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (hinit : initProg Libpsl.allFiles gb sb lb eb = some (p, gEnv, m0, os0)) :
    ∃ bid, gEnv.lookup "_psl_file_time" = some (bid, fileTimeTy) ∧
      ∃ blk, m0.blocks bid = some blk ∧ blk.kind = .global ∧ blk.perm = .rw ∧
        readVal p.tags m0 bid 0 fileTimeTy =
          some (.int .i64 (BitVec.ofInt 64 1784989194)) := by
  obtain ⟨eBid, mE, env1, m1, ns1, fnStat, m2, he, hg, hs, rfl, rfl⟩ := init_stages hinit
  have hstatics : m0 = m1 := by
    have hno : ∀ f ∈ (Libpsl.allFiles.flatMap (·.items)).filterMap
        (fun | .fnDef f => some f | _ => none), collectFnStatics f.body = [] :=
      Libpsl.Proof.allFiles_noStatics
    exact initStatics_unchanged hno hs
  let name := "_psl_file_time"
  let P : BlockId → CTy → Mem → Prop := fun bid ty mem =>
    ty = fileTimeTy ∧ ∃ blk, mem.blocks bid = some blk ∧ blk.kind = .global ∧
      blk.perm = .rw ∧ readVal (progOfTUs Libpsl.allFiles).tags mem bid 0 fileTimeTy =
        some (.int .i64 (BitVec.ofInt 64 1784989194))
  have hnew : ∀ {e : Env} {mem : Mem} {i n : Nat} {link : Linkage} {d : VarDecl}
      {bid : BlockId} {ty : CTy} {mm : Mem} {nn : Nat},
      (link, d) ∈ (progOfTUs Libpsl.allFiles).globals → d.name = name →
      allocVarInit (progOfTUs Libpsl.allFiles) e mem gb lb i n d = some (bid, ty, mm, nn) →
        P bid ty mm := by
    intro e mem i n link d bid ty mm nn hmember hname halloc
    have hd := linked_fileTime_decl hmember hname
    subst d
    have hdeclInit : pslTU_global__psl_file_time.init? = some (.expr (.lit 1784989194)) := rfl
    obtain ⟨mA, mW, nsW, hallocChecked, hwrite, hresultTy, hblockOut⟩ :=
      C99.Proof.allocVarInit_writeInitVal hdeclInit halloc
    have hresultTy' : ty = fileTimeTy := by
      simpa [fileTimeTy, pslTU_global__psl_file_time, resolveDeclTy] using hresultTy
    obtain ⟨blk0, hblk0, _, _, hperm0, hkind0, _, _⟩ :=
      C99.Proof.allocChecked_new_block_contents hallocChecked
    have hreadW : readVal (progOfTUs Libpsl.allFiles).tags mW bid 0 fileTimeTy =
        some (.int .i64 (BitVec.ofInt 64 1784989194)) := by
      have hwrite' : writeInitVal (progOfTUs Libpsl.allFiles) e mA lb bid 0 fileTimeTy
          (.expr (.lit 1784989194)) n = some (mW, nsW) := by
        simpa [fileTimeTy, pslTU_global__psl_file_time, resolveDeclTy] using hwrite
      exact fileTime_write_readback hblk0 hwrite'
    obtain ⟨blkW, hblkW, hmetaW⟩ :=
      writeInitVal_preserves_metadata hwrite blk0 hblk0
    have hblockFinal : mm.blocks bid = mW.blocks bid := by
      have hro : (resolveDeclTy pslTU_global__psl_file_time.ty
          pslTU_global__psl_file_time.init?).isReadOnly = false := by
        decide
      simpa [hro] using hblockOut
    have hreadFinal := readVal_eq_of_block_eq (tags := (progOfTUs Libpsl.allFiles).tags)
      (m := mm) (n := mW) (b := bid) (off := 0) (ty := fileTimeTy) hblockFinal
    refine ⟨hresultTy', ?_⟩
    refine ⟨blkW, ?_, ?_, ?_, ?_⟩
    · simpa [hblockFinal] using hblkW
    · exact hmetaW.2.2.2.1.trans hkind0
    · exact hmetaW.2.2.1.trans hperm0
    · simpa [hreadW] using hreadFinal
  have hkeep : ∀ {e : Env} {mem : Mem} {i n : Nat} {link : Linkage} {d : VarDecl}
      {bid : BlockId} {ty : CTy} {newBid : BlockId} {newTy : CTy} {mm : Mem} {nn : Nat},
      (link, d) ∈ (progOfTUs Libpsl.allFiles).globals → P bid ty mem →
      allocVarInit (progOfTUs Libpsl.allFiles) e mem gb lb i n d =
        some (newBid, newTy, mm, nn) → P bid ty mm := by
    intro e mem i n link d bid ty newBid newTy mm nn _ hP halloc
    rcases hP with ⟨hty, blk, hblk, hkind, hperm, hread⟩
    subst ty
    have hblk' := allocVarInit_preserves_block hblk halloc
    refine ⟨rfl, blk, hblk', hkind, hperm, ?_⟩
    exact (readVal_eq_of_block_eq (hblk.trans hblk'.symm)).symm.trans hread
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
        [(.static_, pslTU_global_kDafsa), (.static_, pslTU_global__psl_file_time),
         (.static_, pslTU_global__psl_nsuffixes), (.static_, pslTU_global__psl_nexceptions),
         (.static_, pslTU_global__psl_nwildcards), (.static_, pslTU_global__psl_sha1_checksum),
         (.static_, pslTU_global__psl_filename), (.static_, pslTU_global_builtin_psl),
         (.static_, pslTU_global__psl_dist_filename), (.static_, pslTU_global_maxint)] := by rfl
    rw [entries]
    simp [name, Libpsl.Lookup.lookupTU_global_multibyte_length_table, pslTU_global__psl_file_time]
  obtain ⟨entry, hbinding⟩ := Option.isSome_iff_exists.mp
    (initProg_global_lookup_isSome_of_mem hmem hinit)
  rcases entry with ⟨bid, ty⟩
  obtain ⟨rfl, blk, hblk, hkind, hperm, hread⟩ := hfinal hbinding
  exact ⟨bid, hbinding, blk, by simpa [hstatics] using hblk, hkind, hperm,
    by simpa [hstatics, (initProg_progOfTUs hinit).1] using hread⟩

private theorem fileTime_definition_and_prototype
    {gb sb lb : Nat → UInt64} {eb : UInt64} {p : Prog} {gEnv : Env}
    {m0 : Mem} {os0 : OSState}
    (init : initProg Libpsl.allFiles gb sb lb eb = some (p, gEnv, m0, os0)) :
    p.fns "psl_builtin_file_time" = some pslTU_fn_psl_builtin_file_time ∧
    p.fnProtos "psl_builtin_file_time" = some (pslTU_fn_psl_builtin_file_time.retTy,
      pslTU_fn_psl_builtin_file_time.params.map (·.ty), false) := by
  have h := initProg_progOfTUs init
  constructor
  · rw [h.2.1, progOfTUs, allFiles_noFunctionAliases]; rfl
  · rw [h.2.2.1, progOfTUs, allFiles_noFunctionAliases]; rfl

private theorem fileTime_vcFn {p : Prog} {ext : ExtHandler} {b : BlockId} {ty : CTy}
    (hbind : (p.fnStatics "psl_builtin_file_time" ++ p.globalEnv).lookup
      "_psl_file_time" = some (b, ty)) :
    vcFn p strictPointerConfig (SpecEnv.empty p strictPointerConfig ext)
      pslTU_fn_psl_builtin_file_time
      (annotateCStmt {} pslTU_fn_psl_builtin_file_time.body)
      (fun m _ args => args = [] ∧ ty = fileTimeTy ∧
        ∃ blk, m.blocks b = some blk ∧
          readVal p.tags m b 0 ty = some (.int .i64 (BitVec.ofInt 64 1784989194)))
      (fun m os _ rv m' os' => rv = .int .i64 (BitVec.ofInt 64 1784989194) ∧
        FramePreserved m m' (fun _ => False) ∧ os' = os) := by
  intro m os args htyped hlen hargs
  simp only [pslTU_fn_psl_builtin_file_time] at hlen
  match args, hlen with
  | [], _ =>
      rcases hargs with ⟨_, rfl, blk, hblk, hread⟩
      simp only [fileTimeTy] at hread
      dsimp only [pslTU_fn_psl_builtin_file_time, annotateCStmt, annotateCStmtAux,
        annotateCStmtListAux, fnEntryState, fnEntryPost, List.length_nil,
        List.take_zero, List.zip, List.zipWith, List.reverse, List.reverseAux, List.map]
      vc_unfold
      simp [hbind, hblk, hread, vcVarCont, vcReadBaseVar, bindingFn?, vcReadHeapPlace, vcCast, vcPureCast?,
        fileTimeTy, CTy.unqual, CTy.isVoid, CTy.intKind?, isNonAggRvalTy, ofIntCast,
        FramePreserved.refl]
      rfl

theorem init_filename_cstring {gb sb lb : Nat → UInt64} {eb : UInt64}
    {p : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (hinit : initProg Libpsl.allFiles gb sb lb eb = some (p, gEnv, m0, os0)) :
    ∃ bid ty, gEnv.lookup "_psl_filename" = some (bid, ty) ∧
      ty = .array (.const_ (.int .i8)) (some (builtinFilenameString.utf8ByteSize + 1)) ∧
      CString m0 (.ptr bid 0) ∧
      ∃ blk, m0.blocks bid = some blk ∧ blk.kind = .global ∧ blk.perm = .ro := by
  have hlenLit : "public_suffix_list.dat".utf8ByteSize = 22 := by decide
  have hlen : builtinFilenameString.utf8ByteSize = 22 := by
    simpa only [builtinFilenameString] using hlenLit
  have hdeclInit : pslTU_global__psl_filename.init? =
      some (.expr (.strLit builtinFilenameString)) := by
    simp [pslTU_global__psl_filename, builtinFilenameString]
  have hdeclTy : resolveDeclTy pslTU_global__psl_filename.ty
      pslTU_global__psl_filename.init? =
      .array (.const_ (.int .i8)) (some (builtinFilenameString.utf8ByteSize + 1)) := by
    simp [pslTU_global__psl_filename, resolveDeclTy, builtinFilenameString, hlenLit]
  have hmem : "_psl_filename" ∈
      (progOfTUs Libpsl.allFiles).globals.map (fun item => item.2.name) :=
    linked_string_global_name_mem (Or.inl rfl)
  have hnonnul : ∀ i < builtinFilenameString.utf8ByteSize,
      (builtinFilenameString.toUTF8[i]?).getD 0 ≠ 0 := by
    intro i hi
    have hi' : i < 22 := by omega
    have hcases : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 ∨ i = 16 ∨ i = 17 ∨ i = 18 ∨ i = 19 ∨ i = 20 ∨ i = 21 := by omega
    rcases hcases with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15 | h16 | h17 | h18 | h19 | h20 | h21 <;> subst i <;> decide
  have hend : (builtinFilenameString.toUTF8[builtinFilenameString.utf8ByteSize]?).getD 0 = 0 := by
    simp [builtinFilenameString]
  obtain ⟨bid, ty, hbinding, hty, hcs, blk, hblk, hkind, hperm⟩ :=
    init_global_string hinit (by decide) hmem linked_filename_decl hdeclInit hdeclTy hnonnul hend
  exact ⟨bid, ty, hbinding, hty, hcs, blk, hblk, hkind, hperm⟩

theorem init_sha1_cstring {gb sb lb : Nat → UInt64} {eb : UInt64}
    {p : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (hinit : initProg Libpsl.allFiles gb sb lb eb = some (p, gEnv, m0, os0)) :
    ∃ bid ty, gEnv.lookup "_psl_sha1_checksum" = some (bid, ty) ∧
      ty = .array (.const_ (.int .i8)) (some (builtinSha1String.utf8ByteSize + 1)) ∧
      CString m0 (.ptr bid 0) ∧
      ∃ blk, m0.blocks bid = some blk ∧ blk.kind = .global ∧ blk.perm = .ro := by
  have hlenLit : "ecd73e513368ee32a1d0c8b3efac6c838fa02540".utf8ByteSize = 40 := by decide
  have hlen : builtinSha1String.utf8ByteSize = 40 := by
    simpa only [builtinSha1String] using hlenLit
  have hdeclInit : pslTU_global__psl_sha1_checksum.init? =
      some (.expr (.strLit builtinSha1String)) := by
    simp [pslTU_global__psl_sha1_checksum, builtinSha1String]
  have hdeclTy : resolveDeclTy pslTU_global__psl_sha1_checksum.ty
      pslTU_global__psl_sha1_checksum.init? =
      .array (.const_ (.int .i8)) (some (builtinSha1String.utf8ByteSize + 1)) := by
    simp [pslTU_global__psl_sha1_checksum, resolveDeclTy, builtinSha1String, hlenLit]
  have hmem : "_psl_sha1_checksum" ∈
      (progOfTUs Libpsl.allFiles).globals.map (fun item => item.2.name) :=
    linked_string_global_name_mem (Or.inr rfl)
  have hnonnul : ∀ i < builtinSha1String.utf8ByteSize,
      (builtinSha1String.toUTF8[i]?).getD 0 ≠ 0 := by
    intro i hi
    have hi' : i < 40 := by omega
    have hcases : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 ∨ i = 16 ∨ i = 17 ∨ i = 18 ∨ i = 19 ∨ i = 20 ∨ i = 21 ∨ i = 22 ∨ i = 23 ∨ i = 24 ∨ i = 25 ∨ i = 26 ∨ i = 27 ∨ i = 28 ∨ i = 29 ∨ i = 30 ∨ i = 31 ∨ i = 32 ∨ i = 33 ∨ i = 34 ∨ i = 35 ∨ i = 36 ∨ i = 37 ∨ i = 38 ∨ i = 39 := by omega
    rcases hcases with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15 | h16 | h17 | h18 | h19 | h20 | h21 | h22 | h23 | h24 | h25 | h26 | h27 | h28 | h29 | h30 | h31 | h32 | h33 | h34 | h35 | h36 | h37 | h38 | h39 <;> subst i <;> decide
  have hend : (builtinSha1String.toUTF8[builtinSha1String.utf8ByteSize]?).getD 0 = 0 := by
    simp [builtinSha1String]
  obtain ⟨bid, ty, hbinding, hty, hcs, blk, hblk, hkind, hperm⟩ :=
    init_global_string hinit (by decide) hmem linked_sha1_decl hdeclInit hdeclTy hnonnul hend
  exact ⟨bid, ty, hbinding, hty, hcs, blk, hblk, hkind, hperm⟩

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
  simp [vcReadBaseVar, bindingFn?, vcReadHeapPlace, vcCast, vcPureCast?, CTy.isVoid, CTy.intKind?, CTy.unqual]

private theorem filename_vc {p : Prog} {ext : ExtHandler} {b : BlockId} {ty : CTy}
    (bind : (p.fnStatics "psl_builtin_filename" ++ p.globalEnv).lookup
      "_psl_filename" = some (b, ty))
    (hty : ty = .array (.const_ (.int .i8)) (some 23)) :
    vcFn p strictPointerConfig (SpecEnv.empty p strictPointerConfig ext)
      pslTU_fn_psl_builtin_filename (annotateCStmt {} pslTU_fn_psl_builtin_filename.body)
      (fun _ _ args => args = [])
      (fun m os _ rv m' os' => rv = .ptr b 0 ∧ (∀ id, m'.blocks id = m.blocks id) ∧ os' = os) := by
  intro m os args _ _ h
  subst args
  dsimp only [pslTU_fn_psl_builtin_filename, annotateCStmt, annotateCStmtAux,
    annotateCStmtListAux, fnEntryState, fnEntryPost, List.length_nil, List.take_zero,
    List.zip, List.zipWith, List.reverse, List.reverseAux, List.map]
  vc_unfold
  unfold vcVarCont
  simp only [bind]
  rw [hty]
  simp [vcReadBaseVar, bindingFn?, vcReadHeapPlace, vcCast, vcPureCast?, CTy.isVoid, CTy.intKind?, CTy.unqual]

private theorem sha1_vc {p : Prog} {ext : ExtHandler} {b : BlockId} {ty : CTy}
    (bind : (p.fnStatics "psl_builtin_sha1sum" ++ p.globalEnv).lookup
      "_psl_sha1_checksum" = some (b, ty))
    (hty : ty = .array (.const_ (.int .i8)) (some 41)) :
    vcFn p strictPointerConfig (SpecEnv.empty p strictPointerConfig ext)
      pslTU_fn_psl_builtin_sha1sum (annotateCStmt {} pslTU_fn_psl_builtin_sha1sum.body)
      (fun _ _ args => args = [])
      (fun m os _ rv m' os' => rv = .ptr b 0 ∧ (∀ id, m'.blocks id = m.blocks id) ∧ os' = os) := by
  intro m os args _ _ h
  subst args
  dsimp only [pslTU_fn_psl_builtin_sha1sum, annotateCStmt, annotateCStmtAux,
    annotateCStmtListAux, fnEntryState, fnEntryPost, List.length_nil, List.take_zero,
    List.zip, List.zipWith, List.reverse, List.reverseAux, List.map]
  vc_unfold
  unfold vcVarCont
  simp only [bind]
  rw [hty]
  simp [vcReadBaseVar, bindingFn?, vcReadHeapPlace, vcCast, vcPureCast?, CTy.isVoid, CTy.intKind?, CTy.unqual]

private theorem initFilename_definition_and_prototype
    {gb sb lb : Nat → UInt64} {eb : UInt64} {p : Prog} {gEnv : Env}
    {m0 : Mem} {os0 : OSState}
    (init : initProg Libpsl.allFiles gb sb lb eb = some (p, gEnv, m0, os0)) :
    p.fns "psl_builtin_filename" = some pslTU_fn_psl_builtin_filename ∧
    p.fnProtos "psl_builtin_filename" = some (pslTU_fn_psl_builtin_filename.retTy,
      pslTU_fn_psl_builtin_filename.params.map (·.ty), false) := by
  have h := initProg_progOfTUs init
  constructor
  · rw [h.2.1, progOfTUs, allFiles_noFunctionAliases]
    rfl
  · rw [h.2.2.1, progOfTUs, allFiles_noFunctionAliases]
    rfl

/-- The initialized built-in filename getter returns the exact source global C string and
preserves its read-only block throughout sequential API histories. -/
theorem psl_builtin_filename_api_safe {gb sb lb : Nat → UInt64} {eb : UInt64}
    {p : Prog} {gEnv : Env} {m₀ : Mem} {os₀ : OSState} {view : Libpsl.Contract.ApiView}
    {ext : ExtHandler} {m : Mem}
    (init : initProg Libpsl.allFiles gb sb lb eb = some (p, gEnv, m₀, os₀))
    (hkeep : RoGlobalsKept m₀ m) :
    ApiCallSafeAt p gEnv ext view m psl_builtin_filename_contract := by
  obtain ⟨b, ty, hglobalBind, hty, hcs0, blk, hblk0, hkind, hro⟩ := init_filename_cstring init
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
  obtain ⟨found, sig⟩ := initFilename_definition_and_prototype init
  have hstatic := initialized_static_env_empty (name := "psl_builtin_filename") init
  have hprog := initProg_progOfTUs init
  have hbind : (p.fnStatics "psl_builtin_filename" ++ p.globalEnv).lookup
      "_psl_filename" = some (b, ty) := by
    rw [hstatic, List.nil_append, hprog.2.2.2]
    exact hglobalBind
  intro os args s errno _ typed enter
  have nil : args = [] := List.eq_nil_of_length_eq_zero typed.1
  subst args
  have call : WPTerm p strictPointerConfig ext
      (fun rv m' os' => rv = .ptr b 0 ∧ (∀ id, m'.blocks id = m.blocks id) ∧ os' = os) s := by
    apply WPTerm.callState_of_vcFn (fn := pslTU_fn_psl_builtin_filename) found sig rfl
      (erase_annotateCStmt {} _) _ _ _ (filename_vc hbind hty) _ _ rfl enter
    · intro param member
      cases member
    · refine Or.inr ⟨rfl, ?_⟩
      intro _ _ _ rv _ _ post
      rw [post.1]
      simp [ValScalarTyped, pslTU_fn_psl_builtin_filename, CTy.unqual]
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

private theorem initDist_definition_and_prototype
    {gb sb lb : Nat → UInt64} {eb : UInt64} {p : Prog} {gEnv : Env}
    {m0 : Mem} {os0 : OSState}
    (init : initProg Libpsl.allFiles gb sb lb eb = some (p, gEnv, m0, os0)) :
    p.fns "psl_dist_filename" = some pslTU_fn_psl_dist_filename ∧
    p.fnProtos "psl_dist_filename" = some (pslTU_fn_psl_dist_filename.retTy,
      pslTU_fn_psl_dist_filename.params.map (·.ty), false) := by
  have h := initProg_progOfTUs init
  constructor
  · rw [h.2.1, progOfTUs, allFiles_noFunctionAliases]
    rfl
  · rw [h.2.2.1, progOfTUs, allFiles_noFunctionAliases]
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


private theorem initSha1_definition_and_prototype
    {gb sb lb : Nat → UInt64} {eb : UInt64} {p : Prog} {gEnv : Env}
    {m0 : Mem} {os0 : OSState}
    (init : initProg Libpsl.allFiles gb sb lb eb = some (p, gEnv, m0, os0)) :
    p.fns "psl_builtin_sha1sum" = some pslTU_fn_psl_builtin_sha1sum ∧
    p.fnProtos "psl_builtin_sha1sum" = some (pslTU_fn_psl_builtin_sha1sum.retTy,
      pslTU_fn_psl_builtin_sha1sum.params.map (·.ty), false) := by
  have h := initProg_progOfTUs init
  constructor
  · rw [h.2.1, progOfTUs, allFiles_noFunctionAliases]
    rfl
  · rw [h.2.2.1, progOfTUs, allFiles_noFunctionAliases]
    rfl

/-- The initialized built-in SHA-1 checksum getter returns the exact source global C string and
preserves its read-only block throughout sequential API histories. -/
theorem psl_builtin_sha1sum_api_safe {gb sb lb : Nat → UInt64} {eb : UInt64}
    {p : Prog} {gEnv : Env} {m₀ : Mem} {os₀ : OSState} {view : Libpsl.Contract.ApiView}
    {ext : ExtHandler} {m : Mem}
    (init : initProg Libpsl.allFiles gb sb lb eb = some (p, gEnv, m₀, os₀))
    (hkeep : RoGlobalsKept m₀ m) :
    ApiCallSafeAt p gEnv ext view m psl_builtin_sha1sum_contract := by
  obtain ⟨b, ty, hglobalBind, hty, hcs0, blk, hblk0, hkind, hro⟩ := init_sha1_cstring init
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
  obtain ⟨found, sig⟩ := initSha1_definition_and_prototype init
  have hstatic := initialized_static_env_empty (name := "psl_builtin_sha1sum") init
  have hprog := initProg_progOfTUs init
  have hbind : (p.fnStatics "psl_builtin_sha1sum" ++ p.globalEnv).lookup
      "_psl_sha1_checksum" = some (b, ty) := by
    rw [hstatic, List.nil_append, hprog.2.2.2]
    exact hglobalBind
  intro os args s errno _ typed enter
  have nil : args = [] := List.eq_nil_of_length_eq_zero typed.1
  subst args
  have call : WPTerm p strictPointerConfig ext
      (fun rv m' os' => rv = .ptr b 0 ∧ (∀ id, m'.blocks id = m.blocks id) ∧ os' = os) s := by
    apply WPTerm.callState_of_vcFn (fn := pslTU_fn_psl_builtin_sha1sum) found sig rfl
      (erase_annotateCStmt {} _) _ _ _ (sha1_vc hbind hty) _ _ rfl enter
    · intro param member
      cases member
    · refine Or.inr ⟨rfl, ?_⟩
      intro _ _ _ rv _ _ post
      rw [post.1]
      simp [ValScalarTyped, pslTU_fn_psl_builtin_sha1sum, CTy.unqual]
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
