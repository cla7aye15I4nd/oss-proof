import Libpsl.Proof.Psl.MetadataApi
import Libpsl.Proof.Psl.PrivateScalars
import Libpsl.Proof.Psl.SepErrno
import SepLogic.Layout
import SepLogic.Global
import SepLogic.Tactic

/-!
# Complete Public API Safety for `psl_builtin_outdated` (`Libpsl.Proof.Psl.OutdatedApi`)

Verifies `psl_builtin_outdated` in `SepLogic` against the `Stdio.StdioContracts.stat`
contract in `Libpsl.External.RuntimeContracts`, using `SepErrno.apiCallSafe_of_restrict_errno_table`
to pin `os.errnoBlk = view.errnoBlock` and prove full `ApiCallSafeAt` preservation of
`errno_only()`.
-/

namespace Libpsl.Proof.Psl

open Machine C99 C99.Sem C99.Spec C99.Proof C99.Logic Libpsl.Spec Libpsl.Psl Libpsl.Proof

private abbrev timeTyO : CTy := .typedef "time_t" (.typedef "__time_t" (.int .i64))
private abbrev tvSecTy : CTy := .typedef "__time_t" (.int .i64)
private abbrev filenameArrTy : CTy := .array (.const_ (.int .i8)) (some 23)

/-! ## Layout and linking facts for `struct stat` and `"stat"` -/

private theorem statLayoutFacts :
    sizeofTy (progOfTUs Libpsl.allFiles).tags (.structTy "stat") = 144 ∧
    alignofTy (progOfTUs Libpsl.allFiles).tags (.structTy "stat") = 8 ∧
    fieldLayout? (progOfTUs Libpsl.allFiles).tags (.structTy "stat") "st_mtim" =
      some (88, .structTy "timespec") ∧
    fieldLayout? (progOfTUs Libpsl.allFiles).tags (.structTy "timespec") "tv_sec" =
      some (0, tvSecTy) := by
  have hsz : HasSize (progOfTUs Libpsl.allFiles).tags (.structTy "stat") ⟨144, 8, []⟩ :=
    hasSize_of_tags 4 rfl rfl rfl rfl
  let tags := (progOfTUs Libpsl.allFiles).tags
  let statFlds := match tags.lookup "stat" with | some (.structDef flds) => flds | _ => []
  have hstatL : HasLayout tags (.structTy "stat") ⟨144, 8, (membersC (szalC tags 4) 0 statFlds).1⟩ :=
    hasLayout_of_tags 4 rfl ⟨[], List.append_nil _⟩ rfl
  have htsL : HasLayout tags (.structTy "timespec") ⟨16, 8, [("tv_sec", 0, tvSecTy)]⟩ :=
    hasLayout_of_tags 4 rfl ⟨_, rfl⟩ rfl
  exact ⟨hsz.size, hsz.align, hstatL.field "st_mtim" 88 (.structTy "timespec") rfl,
    htsL.field "tv_sec" 0 tvSecTy rfl⟩

private theorem stat_not_defined :
    (progOfTUs Libpsl.allFiles).fns "stat" = none := by
  simp [progOfTUs, Libpsl.allFiles, Libpsl.lookupFiles,
    Libpsl.Psl.libcABI, Libpsl.Lookup.lookupTU, Libpsl.Psl.pslTU,
    pslTU_fn_vector_alloc, pslTU_fn_vector_free, pslTU_fn_vector_get, pslTU_fn_vector_find,
    pslTU_fn_vector_add, pslTU_fn_vector_sort, pslTU_fn_suffix_compare,
    pslTU_fn_suffix_compare_array, pslTU_fn_suffix_merge_duplicates, pslTU_fn_suffix_init,
    pslTU_fn_psl_strdup, pslTU_fn_encode_digit, pslTU_fn_adapt, pslTU_fn_punycode_encode,
    pslTU_fn_utf8_to_utf32, pslTU_fn_mem_is_ascii, pslTU_fn_domain_to_punycode,
    pslTU_fn_isspace_ascii, pslTU_fn_str_is_ascii, pslTU_fn_psl_idna_open,
    pslTU_fn_psl_idna_close, pslTU_fn_psl_idna_toASCII, pslTU_fn_add_punycode_if_needed,
    pslTU_fn_lookup_suffix, pslTU_fn_is_public_suffix, pslTU_fn_psl_is_public_suffix,
    pslTU_fn_psl_is_public_suffix2, pslTU_fn_psl_unregistrable_domain,
    pslTU_fn_psl_registrable_domain, pslTU_fn_psl_load_file, pslTU_fn_psl_load_fp,
    pslTU_fn_psl_free, pslTU_fn_psl_builtin, pslTU_fn_psl_suffix_count,
    pslTU_fn_psl_suffix_exception_count, pslTU_fn_psl_suffix_wildcard_count,
    pslTU_fn_psl_builtin_file_time, pslTU_fn_psl_builtin_sha1sum,
    pslTU_fn_psl_builtin_filename, pslTU_fn_psl_builtin_outdated,
    pslTU_fn_psl_dist_filename, pslTU_fn_psl_get_version, pslTU_fn_psl_check_version_number,
    pslTU_fn_is_ip4, pslTU_fn_hexval, pslTU_fn_is_ip6, pslTU_fn_isip,
    pslTU_fn_psl_is_cookie_domain_acceptable, pslTU_fn_psl_free_string,
    pslTU_fn_psl_str_to_utf8lower, pslTU_fn_insert_file, pslTU_fn_psl_latest,
    Libpsl.Lookup.lookupTU_fn_GetMultibyteLength, Libpsl.Lookup.lookupTU_fn_NextPos,
    Libpsl.Lookup.lookupTU_fn_GetNextOffset, Libpsl.Lookup.lookupTU_fn_IsEOL,
    Libpsl.Lookup.lookupTU_fn_IsMatchUnchecked, Libpsl.Lookup.lookupTU_fn_IsMatch,
    Libpsl.Lookup.lookupTU_fn_IsEndCharMatch, Libpsl.Lookup.lookupTU_fn_GetReturnValue,
    Libpsl.Lookup.lookupTU_fn_LookupStringInFixedSet, Libpsl.Lookup.lookupTU_fn_GetUtfMode]

private theorem stat_not_enum :
    enumConst? (progOfTUs Libpsl.allFiles).tags "stat" = none := by
  simp [progOfTUs, Libpsl.allFiles, Libpsl.lookupFiles,
    Libpsl.Psl.libcABI, Libpsl.Lookup.lookupTU, Libpsl.Psl.pslTU,
    enumConst?, enumConst?.scan, collectTagEnv]

private theorem stat_not_in_globalEnv {gb sb lb : Nat → UInt64} {eb : UInt64}
    {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (init : initProg Libpsl.allFiles gb sb lb eb = some (prog, gEnv, m0, os0)) :
    prog.globalEnv.lookup "stat" = none := by
  obtain ⟨eBid, mE, env1, m1, ns1, fnStat, m2, he, hg, hs, rfl, rfl, _, hgenv, _⟩ :=
    initProg_stages init
  rw [hgenv]
  have hnot : "stat" ∉ (progOfTUs Libpsl.allFiles).globals.map (fun item => item.2.name) := by
    rw [linked_globalEntries, psl_globalEntries]
    simp [Libpsl.Lookup.lookupTU_global_multibyte_length_table,
      pslTU_global_kDafsa, pslTU_global__psl_file_time, pslTU_global__psl_nsuffixes,
      pslTU_global__psl_nexceptions, pslTU_global__psl_nwildcards,
      pslTU_global__psl_sha1_checksum, pslTU_global__psl_filename,
      pslTU_global_builtin_psl, pslTU_global__psl_dist_filename, pslTU_global_maxint]
  have hwalk : ∀ {items : List (Linkage × VarDecl)} {idx ns : Nat} {e e' : Env}
      {mem mem' : Mem} {ns' : Nat},
      "stat" ∉ items.map (fun item => item.2.name) →
      e.lookup "stat" = none →
      initProg.initGlobs gb lb (progOfTUs Libpsl.allFiles) idx ns e mem items =
        some (e', mem', ns') →
      e'.lookup "stat" = none := by
    intro items
    induction items with
    | nil =>
      intro idx ns e e' mem mem' ns' _ hnone hgo
      simp only [initProg.initGlobs, Option.some.injEq, Prod.mk.injEq] at hgo
      rcases hgo with ⟨rfl, rfl, rfl⟩
      exact hnone
    | cons item rest ih =>
      intro idx ns e e' mem mem' ns' hnm hnone hgo
      rcases item with ⟨link, d⟩
      simp only [List.map_cons, List.mem_cons, not_or] at hnm
      unfold initProg.initGlobs at hgo
      split at hgo
      · exact ih hnm.2 hnone hgo
      · simp only [bind, Option.bind] at hgo
        cases ha : allocVarInit (progOfTUs Libpsl.allFiles) e mem gb lb idx ns d with
        | none => simp [ha] at hgo
        | some res =>
          rcases res with ⟨bid, ty, mNext, nsNext⟩
          simp only [ha] at hgo
          refine ih hnm.2 ?_ hgo
          have hne : ("stat" == d.name) = false := beq_false_of_ne hnm.1
          simp [List.lookup, hne, hnone]
  exact hwalk hnot (by simp [List.lookup]) hg

/-! ## Stack `struct stat` heaplet atom and `stat` FnSpec -/

/-- Owned stack `struct stat` buffer (144 bytes, 8-byte aligned). When `sec? = some sec`,
offset 88 holds `st_mtim.tv_sec = sec`. -/
def statBuf (b : BlockId) (sec? : Option (BitVec 64)) : HProp := fun h =>
  ∃ blk, h = PMem.single b blk ∧ blk.kind = .stack ∧ blk.perm = .rw ∧
    blk.size = 144 ∧ blk.align = 8 ∧
    ∀ sec, sec? = some sec →
      ∀ (tags : TypeEnv) (m : Mem), m.blocks b = some blk →
        readVal tags m b (Int64.ofInt 88) tvSecTy = some (.int .i64 sec)

structure StatG where
  fb : BlockId
  fo : Int
  fn : Nat
  sb : BlockId

def statSpec (errnoBlk : BlockId) : FnSpec where
  paramTys := [.ptr (.const_ (.int .i8)), .ptr (.structTy "stat")]
  retTy := .int .i32
  ghost := StatG
  pre := fun g args h =>
    args = [.ptr g.fb (Int64.ofInt g.fo), .ptr g.sb 0] ∧ sepList [statBuf g.sb none] h
  ro := fun g _ F => FStr F g.fb g.fo g.fn ∧ F errnoBlk = none
  post := fun g _ rv h =>
    (rv = .int .i32 0 ∧ ∃ sec, sepList [statBuf g.sb (some sec)] h) ∨
    (∃ r : BitVec 32, rv = .int .i32 r ∧ r ≠ 0 ∧ sepList [statBuf g.sb none] h)

private theorem readVal_stat_mtime {tags : TypeEnv} {m m' : Mem} {b : BlockId} {blk blk' : Block}
    {bytes : List MemByte} {sec : BitVec IntKind.i64.bits} {preBytes postBytes : List MemByte}
    (hb : m.blocks b = some blk)
    (hsize : blk.size = 144) (halign : blk.align = 8)
    (hbytes : bytes = preBytes ++ Mem.encodeInt .i64 sec ++ postBytes)
    (hpre : preBytes.length = 88) (hpost : postBytes.length = 48)
    (hwr : m.writeBytes b 0 bytes = some m')
    (hb' : m'.blocks b = some blk') :
    ∀ m1, m1.blocks b = some blk' →
      readVal tags m1 b (Int64.ofInt 88) tvSecTy = some (.int .i64 sec) := by
  have hencLen : (Mem.encodeInt .i64 sec).length = 8 := by
    rw [C99.Proof.encodeInt_length]; rfl
  have hlen : bytes.length = 144 := by
    rw [hbytes, List.length_append, List.length_append, hpre, hencLen, hpost]
  have hblkEq := writeBytes_blocks_eq hb hwr
  rw [hb', Option.some.injEq] at hblkEq
  subst blk'
  intro m1 hm1
  have h88 : (Int64.ofInt 88).toInt = 88 := by decide
  have h88nat : (Int64.ofInt 88).toInt.toNat = 88 := by decide
  have hal : Mem.isAligned { blk with bytes := (fun i =>
      if (Int64.toInt 0).toNat ≤ i ∧ i < (Int64.toInt 0).toNat + bytes.length then
        bytes[i - (Int64.toInt 0).toNat]?.getD .undef
      else blk.bytes i) }
      (Int64.ofInt 88) IntKind.i64.align = true := by
    rw [isAligned_iff]
    refine ⟨by rw [h88]; omega, by decide, ?_⟩
    have hbase : blk.baseAddr.toNat % 8 = 0 := halign ▸ blk.baseAligned
    rw [h88nat]
    change (blk.baseAddr.toNat + 88) % 8 = 0
    omega
  have hin : Mem.inBounds { blk with bytes := (fun i =>
      if (Int64.toInt 0).toNat ≤ i ∧ i < (Int64.toInt 0).toNat + bytes.length then
        bytes[i - (Int64.toInt 0).toNat]?.getD .undef
      else blk.bytes i) }
      (Int64.ofInt 88) IntKind.i64.bytes = true := by
    rw [inBounds_iff]
    refine ⟨by rw [h88]; omega, ?_⟩
    rw [h88nat, hsize]
    decide
  have hrb : m1.readBytes b (Int64.ofInt 88) IntKind.i64.bytes = some (Mem.encodeInt .i64 sec) := by
    rw [readBytes_of_bounds hm1 hin]
    congr 1
    apply List.ext_getElem
    · simp only [List.length_map, List.length_range, hencLen]; rfl
    · intro i hi1 hi2
      simp only [List.getElem_map, List.getElem_range, Int64.toInt_zero, Int.toNat_zero,
        Nat.zero_add, Nat.sub_zero, Nat.zero_le, true_and, h88nat]
      have hi8 : i < 8 := by simpa [hencLen] using hi2
      have hlt144 : 88 + i < bytes.length := by omega
      simp only [hlt144, ↓reduceIte]
      have hget : bytes[88 + i]? = some (Mem.encodeInt .i64 sec)[i] := by
        rw [List.getElem?_eq_getElem hlt144]
        congr 1
        have h1 : preBytes.length ≤ 88 + i := by omega
        have h2 : 88 + i - preBytes.length < (Mem.encodeInt .i64 sec).length := by omega
        have h3 : 88 + i - preBytes.length = i := by omega
        simp only [hbytes, List.append_assoc]
        rw [List.getElem_append_right h1, List.getElem_append_left h2]
        congr 1
      rw [hget]
      rfl
  unfold readVal
  simp only [CTy.unqual, CTy.intKind?, hm1, hal, hrb, guard_true, bind, Option.bind,
    pure, Pure.pure, C99.Proof.decodeInt_encodeInt]

private theorem holds_after_writeBytes_owned {m m' : Mem} {b : BlockId} {blk blk' : Block}
    {off : Int64} {bytes : List MemByte} {F : PMem}
    (hH : Holds m (PMem.single b blk) F)
    (hwr : m.writeBytes b off bytes = some m')
    (hb' : m'.blocks b = some blk') :
    Holds m' (PMem.single b blk') F := by
  refine ⟨?_, ?_⟩
  · intro x
    rcases hH.1 x with hl | hr
    · by_cases hx : x = b
      · subst hx; simp [PMem.single] at hl
      · exact .inl (by simp [PMem.single, hx])
    · exact .inr hr
  · intro x bx hmem
    rcases hmem with hl | hr
    · simp only [PMem.single] at hl
      split at hl
      · rename_i heq; cases hl; subst heq; exact hb'
      · cases hl
    · have hne : x ≠ b := by
        intro heq; subst heq
        rcases hH.1 x with h1 | h2
        · simp [PMem.single] at h1
        · rw [h2] at hr; cases hr
      rw [writeBytes_blocks_ne hwr hne]
      exact hH.2 x bx (.inr hr)

private theorem writeErrno_preserves_statBuf_and_F {m m' : Mem} {b eBlk : BlockId}
    {blk : Block} {os : OSState} {e : Int32} {F : PMem}
    (hos : os.errnoBlk = eBlk) (hFe : F eBlk = none)
    (hH : Holds m (PMem.single b blk) F)
    (hkind : blk.kind = .stack) (hperm : blk.perm = .rw) (hsize : blk.size = 144) (halign : blk.align = 8)
    (herr : Libc.writeErrno m os e = some m') :
    ∃ blk', m'.blocks b = some blk' ∧
      blk'.kind = .stack ∧ blk'.perm = .rw ∧ blk'.size = 144 ∧ blk'.align = 8 ∧
      Holds m' (PMem.single b blk') F := by
  unfold Libc.writeErrno at herr
  rw [hos] at herr
  by_cases hbe : b = eBlk
  · subst b
    have hb : m.blocks eBlk = some blk := hH.2 eBlk blk (.inl (by simp [PMem.single]))
    obtain ⟨blk', hb', hmeta⟩ := writeBytes_preserves_metadata hb herr
    refine ⟨blk', hb', hmeta.2.2.2.1.trans hkind, hmeta.2.2.1.trans hperm,
      hmeta.1.trans hsize, hmeta.2.1.trans halign, holds_after_writeBytes_owned hH herr hb'⟩
  · refine ⟨blk, (writeBytes_blocks_ne herr hbe).trans (hH.2 b blk (.inl (by simp [PMem.single]))),
      hkind, hperm, hsize, halign, ?_, ?_⟩
    · exact hH.1
    · intro x bx hmem
      rcases hmem with hl | hr
      · simp only [PMem.single] at hl
        split at hl
        · rename_i heq; cases hl; subst x
          exact (writeBytes_blocks_ne herr hbe).trans (hH.2 b blk (.inl (by simp [PMem.single])))
        · cases hl
      · have hne : x ≠ eBlk := by intro heq; subst heq; rw [hFe] at hr; cases hr
        exact (writeBytes_blocks_ne herr hne).trans (hH.2 x bx (.inr hr))

/-- Invert `Stdio.Step` specialized to `"stat"`. -/
private theorem stdio_step_stat_inv {isOpen : Libpsl.External.Stdio.OpenStream}
    {args : List Val} {m m' : Mem} {os os' : OSState} {rv : Val}
    (h : Libpsl.External.Stdio.Step isOpen "stat" args m os rv m' os') :
    os' = os ∧
    ((rv = .int .i32 0 ∧
      ∃ path sb so bytes, args = [path, .ptr sb so] ∧
        Libpsl.External.Stdio.HasStatMtime bytes ∧ m.writeBytes sb so bytes = some m') ∨
     (rv = .int .i32 (BitVec.ofInt 32 (-1)) ∧
      ∃ path sb so, args = [path, .ptr sb so] ∧
        ((∃ m1 bytes e, m.writeBytes sb so bytes = some m1 ∧ Libc.writeErrno m1 os e = some m') ∨
         Libpsl.External.Stdio.ErrnoEffect m m' os))) := by
  generalize hf : "stat" = fn at h
  cases h with
  | stat_ok path sb so _ _ _ bytes _ _ _ htime hwr =>
    exact ⟨rfl, .inl ⟨rfl, path, sb, so, bytes, rfl, htime, hwr⟩⟩
  | stat_error path sb so _ m1 _ _ e _ _ _ bytes _ hwr herr =>
    exact ⟨rfl, .inr ⟨rfl, path, sb, so, rfl, .inl ⟨m1, bytes, e, hwr, herr⟩⟩⟩
  | stat_error_unchanged path sb so _ _ _ _ _ he =>
    exact ⟨rfl, .inr ⟨rfl, path, sb, so, rfl, .inr he⟩⟩
  | fopen_fail _ _ _ _ _ _ _ _ => exact absurd hf (by decide)
  | fopen_ok _ _ _ _ _ _ _ _ _ _ => exact absurd hf (by decide)
  | fclose_ok _ _ _ _ _ _ _ => exact absurd hf (by decide)
  | fclose_error _ _ _ _ _ _ _ _ _ _ _ => exact absurd hf (by decide)
  | feof_ok _ _ _ _ _ _ => exact absurd hf (by decide)
  | fgets_error _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => exact absurd hf (by decide)
  | fgets_eof _ _ _ _ _ _ _ _ _ => exact absurd hf (by decide)
  | fgets_ok _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => exact absurd hf (by decide)
  | fread _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => exact absurd hf (by decide)
  | fread_eof _ _ _ _ _ _ _ _ => exact absurd hf (by decide)
  | fread_error _ _ _ _ _ _ _ _ _ _ _ _ _ => exact absurd hf (by decide)

/-- `stat` satisfies `statSpec eBlk` against `RuntimeContracts.stdio.stat` under
`withObserver (restrictExtErrno ext ["stat"] eBlk) obs Q`. -/
theorem stat_fnValid {prog : Prog} {ext : ExtHandler} {isOpen : Libpsl.External.Stdio.OpenStream}
    {G : PMem} {eBlk : BlockId} {obs : String} {Q : Val → Mem → OSState → Prop}
    (hnfn : prog.fns "stat" = none)
    (hobs : obs ≠ "stat")
    (hstat : ∀ args m os out, ext "stat" args m os out ↔
      Libpsl.External.Stdio.Outcome isOpen "stat" args m os out)
    (n : Nat) :
    FnValid prog strictPointerConfig
      (withObserver (restrictExtErrno ext ["stat"] eBlk) obs Q) G n "stat" (statSpec eBlk) := by
  intro j _ s fnTy argVals fs ctx env blks m os k args g h F hd hsig hco hpre hro hH _ hk
  obtain ⟨rfl, hsep⟩ := hpre
  obtain ⟨hfstr, hFe⟩ := hro
  have hstatBuf : statBuf g.sb none h := by simpa [sepList, sep_emp_right] using hsep
  obtain ⟨blk, rfl, hkind, hperm, hsize, halign, _⟩ := hstatBuf
  have hvalid : Libpsl.External.Stdio.ValidCall isOpen "stat"
      [.ptr g.fb (Int64.ofInt g.fo), .ptr g.sb 0] m := by
    refine ⟨cString_of_fstr hH hfstr, g.sb, 0, rfl, g.sb, 0, blk, rfl,
      hH.2 g.sb blk (.inl (by simp [PMem.single])), hperm, ?_⟩
    simp [Mem.inBounds, hsize]
  refine SafeN.of_call_ext hd hnfn hsig hco ?_ ?_
  · intro hub
    simp only [withObserver, hobs.symm, ↓reduceIte, restrictExtErrno, List.mem_singleton] at hub
    rw [hstat] at hub
    exact hub.2 hvalid
  · intro rv m' os' hok
    simp only [withObserver, hobs.symm, ↓reduceIte, restrictExtErrno, List.mem_singleton] at hok
    obtain ⟨hos_eq, hext⟩ := hok
    rw [hstat] at hext
    obtain ⟨rfl, hcase⟩ := stdio_step_stat_inv hext
    rcases hcase with ⟨rfl, path, sb, so, bytes, hargsEq, htime, hwr⟩ |
        ⟨rfl, path, sb, so, hargsEq, herrCase⟩
    · simp only [List.cons.injEq, Val.ptr.injEq, and_true] at hargsEq
      obtain ⟨_, rfl, rfl⟩ := hargsEq
      obtain ⟨preB, postB, sec, hbytes, hpreLen, hpostLen⟩ := htime
      have hb : m.blocks g.sb = some blk := hH.2 g.sb blk (.inl (by simp [PMem.single]))
      obtain ⟨blk', hb', hmeta⟩ := writeBytes_preserves_metadata hb hwr
      have hH' := holds_after_writeBytes_owned hH hwr hb'
      have hpost : (statSpec eBlk).post g [.ptr g.fb (Int64.ofInt g.fo), .ptr g.sb 0]
          (.int .i32 0) (PMem.single g.sb blk') := by
        left
        refine ⟨rfl, sec, ?_⟩
        simp only [sepList, sep_emp_right]
        exact ⟨blk', rfl, hmeta.2.2.2.1.trans hkind, hmeta.2.2.1.trans hperm,
          hmeta.1.trans hsize, hmeta.2.1.trans halign, fun s hs tags m1 hm1 => by
            cases hs
            exact readVal_stat_mtime (tags := tags) hb hsize halign hbytes hpreLen hpostLen hwr hb' m1 hm1⟩
      exact hk (.int .i32 0) m' os' (PMem.single g.sb blk') hpost hH'
    · simp only [List.cons.injEq, Val.ptr.injEq, and_true] at hargsEq
      obtain ⟨_, rfl, rfl⟩ := hargsEq
      rcases herrCase with ⟨m1, bytes, e, hwr, herr⟩ | he
      · have hb : m.blocks g.sb = some blk := hH.2 g.sb blk (.inl (by simp [PMem.single]))
        obtain ⟨blk1, hb1, hmeta1⟩ := writeBytes_preserves_metadata hb hwr
        have hH1 := holds_after_writeBytes_owned hH hwr hb1
        obtain ⟨blk', _, hkind', hperm', hsize', halign', hH'⟩ :=
          writeErrno_preserves_statBuf_and_F hos_eq hFe hH1
            (hmeta1.2.2.2.1.trans hkind) (hmeta1.2.2.1.trans hperm)
            (hmeta1.1.trans hsize) (hmeta1.2.1.trans halign) herr
        have hpost : (statSpec eBlk).post g [.ptr g.fb (Int64.ofInt g.fo), .ptr g.sb 0]
            (.int .i32 (BitVec.ofInt 32 (-1))) (PMem.single g.sb blk') := by
          right
          refine ⟨BitVec.ofInt 32 (-1), rfl, by decide, ?_⟩
          simp only [sepList, sep_emp_right]
          exact ⟨blk', rfl, hkind', hperm', hsize', halign', fun _ h => by cases h⟩
        exact hk (.int .i32 (BitVec.ofInt 32 (-1))) m' os' (PMem.single g.sb blk') hpost hH'
      · rcases he with rfl | ⟨e, _, _, herr⟩
        · have hpost : (statSpec eBlk).post g [.ptr g.fb (Int64.ofInt g.fo), .ptr g.sb 0]
              (.int .i32 (BitVec.ofInt 32 (-1))) (PMem.single g.sb blk) := by
            right
            refine ⟨BitVec.ofInt 32 (-1), rfl, by decide, ?_⟩
            simp only [sepList, sep_emp_right]
            exact ⟨blk, rfl, hkind, hperm, hsize, halign, fun _ h => by cases h⟩
          exact hk (.int .i32 (BitVec.ofInt 32 (-1))) m' os' (PMem.single g.sb blk) hpost hH
        · obtain ⟨blk', _, hkind', hperm', hsize', halign', hH'⟩ :=
            writeErrno_preserves_statBuf_and_F hos_eq hFe hH hkind hperm hsize halign herr
          have hpost : (statSpec eBlk).post g [.ptr g.fb (Int64.ofInt g.fo), .ptr g.sb 0]
              (.int .i32 (BitVec.ofInt 32 (-1))) (PMem.single g.sb blk') := by
            right
            refine ⟨BitVec.ofInt 32 (-1), rfl, by decide, ?_⟩
            simp only [sepList, sep_emp_right]
            exact ⟨blk', rfl, hkind', hperm', hsize', halign', fun _ h => by cases h⟩
          exact hk (.int .i32 (BitVec.ofInt 32 (-1))) m' os' (PMem.single g.sb blk') hpost hH'

/-! ## `psl_builtin_outdated` body proof in SepLogic -/

private def outdatedSpec (errnoBlk : BlockId) : FnSpec where
  paramTys := []
  retTy := .int .i32
  pre := fun _ args h => args = [] ∧ sepList [] h
  ro := fun _ _ F => F errnoBlk = none
  post := fun _ _ rv h => (∃ r : BitVec 32, rv = .int .i32 r) ∧ sepList [] h

private def outdatedTable (errnoBlk : BlockId) : List (String × FnSpec) :=
  [("stat", statSpec errnoBlk),
   ("psl_builtin_outdated", outdatedSpec errnoBlk)]

private theorem st_alloc_statBuf {m m1 : Mem} {F : PMem} {base : UInt64} {bid : BlockId}
    {hsz : 144 < ptrDiffLimit} {hal : 0 < 8} {hba : base.toNat % 8 = 0}
    (hS : St m [] F)
    (halloc : m.alloc 144 8 .rw .stack base (fun _ => .undef) hsz hal hba = (bid, m1)) :
    St m1 [statBuf bid none] F := by
  have hbid : bid = m.nextBlock := (congrArg Prod.fst halloc).symm
  have hm1 : m1 = (m.alloc 144 8 .rw .stack base (fun _ => .undef) hsz hal hba).2 :=
    (congrArg Prod.snd halloc).symm
  subst hbid hm1
  let blk : Block := ⟨144, 8, .rw, .stack, base, (fun _ => .undef), hsz, hal, hba⟩
  obtain ⟨h0, hsep0, hH0⟩ := hS
  have h0e : h0 = PMem.empty := hsep0
  subst h0e
  refine ⟨PMem.single m.nextBlock blk, ?_, ?_⟩
  · simp only [sepList, sep_emp_right]
    exact ⟨blk, rfl, rfl, rfl, rfl, rfl, fun _ h => by cases h⟩
  · refine ⟨?_, ?_⟩
    · intro x
      by_cases hx : x = m.nextBlock
      · subst hx
        right
        cases hFx : F m.nextBlock with
        | none => rfl
        | some fblk =>
          have hm := hH0.2 m.nextBlock fblk (.inr hFx)
          have hfresh := m.fresh m.nextBlock (Nat.le_refl _)
          rw [hfresh] at hm; cases hm
      · exact .inl (by simp [PMem.single, hx])
    · intro x bx hmem
      rcases hmem with hl | hr
      · simp only [PMem.single] at hl
        split at hl
        · rename_i heq; cases hl; subst heq
          exact alloc_blocks_eq _ _ _ _ _ _ _ _ _ _
        · cases hl
      · have hne : x ≠ m.nextBlock := by
          intro heq; subst heq
          have hm := hH0.2 m.nextBlock bx (.inr hr)
          have hfresh := m.fresh m.nextBlock (Nat.le_refl _)
          rw [hfresh] at hm; cases hm
        rw [alloc_blocks_ne _ _ _ _ _ _ _ _ _ _ hne]
        exact hH0.2 x bx (.inr hr)

private theorem st_free_statBuf {m : Mem} {b : BlockId} {sec? : Option (BitVec 64)} {F : PMem}
    (hS : St m [statBuf b sec?] F) :
    St (m.freeStack [b]) [] F := by
  obtain ⟨h, hsep, hH⟩ := hS
  have hsb : statBuf b sec? h := by simpa [sepList, sep_emp_right] using hsep
  obtain ⟨blk, rfl, hkind, _, _, _, _⟩ := hsb
  refine ⟨PMem.empty, rfl, ⟨fun _ => .inl rfl, ?_⟩⟩
  intro x bx hmem
  rcases hmem with hl | hr
  · cases hl
  · have hne : x ≠ b := by
      intro heq; subst heq
      rcases hH.1 x with h1 | h2
      · simp [PMem.single] at h1
      · rw [h2] at hr; cases hr
    have hblk := hH.2 x bx (.inr hr)
    dsimp only [Mem.freeStack]
    simp [hne, hblk]

theorem psl_builtin_outdated_body {prog : Prog} {ext : ExtHandler} {G : PMem}
    {eBlk bFile bTime : BlockId} {nFile : Nat} {xTime : BitVec 64}
    (htags : prog.tags = (progOfTUs Libpsl.allFiles).tags)
    (hprotoStat : prog.fnProtos "stat" =
      some (.int .i32, [.ptr (.const_ (.int .i8)), .ptr (.structTy "stat")], false))
    (henumStat : enumConst? prog.tags "stat" = none)
    (hunbStat : (prog.fnStatics "psl_builtin_outdated" ++ prog.globalEnv).lookup "stat" = none)
    (hfileLook : (prog.fnStatics "psl_builtin_outdated" ++ prog.globalEnv).lookup "_psl_filename" =
      some (bFile, filenameArrTy))
    (hfileStr : FStr G bFile 0 nFile)
    (htimeLook : (prog.fnStatics "psl_builtin_outdated" ++ prog.globalEnv).lookup "_psl_file_time" =
      some (bTime, timeTyO))
    (htimeVal : FVal prog.tags G bTime timeTyO (.int .i64 xTime))
    (n : Nat) (hΓ : TableValid prog strictPointerConfig ext G (SpecTable.ofList (outdatedTable eBlk)) n) :
    BodyValid prog strictPointerConfig ext G n "psl_builtin_outdated"
      pslTU_fn_psl_builtin_outdated (outdatedSpec eBlk) := by
  have ⟨hStatSz, hStatAl, hMtimFld, hSecFld⟩ := statLayoutFacts
  rw [← htags] at hStatSz hStatAl hMtimFld hSecFld
  c_intro
  obtain ⟨rfl, hl⟩ := hpre
  have hFe : F eBlk = none := hro
  have hFileF : FStr F bFile 0 nFile := hfileStr.mono hG
  have hTimeF : FVal prog.tags F bTime timeTyO (.int .i64 xTime) := htimeVal.mono hG
  refine body_enter (atoms0 := []) rfl rfl trivial hco hH hl ?_
  intro m1 hS
  dsimp only [pslTU_fn_psl_builtin_outdated, paramEnv, paramBlks, List.zip, List.zipWith] at hS ⊢
  c_steps
  -- Allocate `struct stat st` (size 144, align 8)
  refine SafeN.of_localDecl_none rfl (by rw [hStatSz]; decide) (by rw [hStatAl]; decide) ?_
  intro base bs m2 hba halloc
  dsimp only at hba halloc ⊢
  have hba8 : base.toNat % 8 = 0 := by simpa [hStatAl] using hba
  have halloc' : m1.alloc 144 8 .rw .stack base (fun _ => .undef) (by decide) (by decide) hba8 =
      (bs, m2) := by simpa [hStatSz, hStatAl] using halloc
  have hS2 : St m2 [statBuf bs none] F := st_alloc_statBuf hS halloc'
  clear hS
  rename St m2 _ F => hS
  c_steps
  -- Resolve function name `"stat"`, then `c_steps` evaluates `_psl_filename` and `&st`
  have hlookStat : (("st", bs, CTy.structTy "stat") ::
      (prog.fnStatics "psl_builtin_outdated" ++ prog.globalEnv)).lookup "stat" = none := by
    simp [List.lookup, hunbStat]
  refine SafeN.of_exprPure (by unfold stepExprPure; simp [hlookStat, henumStat, hprotoStat]; exact ⟨rfl, rfl, rfl⟩) ?_
  c_steps
  -- Call `stat(_psl_filename, &st)` via `hΓ`
  have hstatFn := hΓ "stat" (statSpec eBlk) (by rfl)
  obtain ⟨hOwn, hSepOwn, hHOwn⟩ := hS
  refine hstatFn n (Nat.le_refl n) _ _ _ _ _ _ _ _ _ _
    [.ptr bFile 0, .ptr bs 0] ⟨bFile, 0, nFile, bs⟩ hOwn F
    rfl rfl rfl
    ⟨rfl, hSepOwn⟩ ⟨hFileF, hFe⟩ hHOwn hG ?_
  intro rv m3 os3 h3 hPostStat hH3
  rcases hPostStat with ⟨rfl, sec, hSep3⟩ | ⟨r, rfl, hrne, hSep3⟩
  · -- `stat` returned 0: evaluate `0 == 0` -> true -> `st.st_mtim.tv_sec > _psl_file_time`
    have hS3 : St m3 [statBuf bs (some sec)] F := ⟨h3, hSep3, hH3⟩
    clear hH3 hSep3 hOwn hHOwn hSepOwn
    c_steps
    -- Evaluate `.st_mtim` as lval -> `(bs, 88, struct timespec)`
    refine SafeN.of_exprPure (by unfold stepExprPure; simp [hMtimFld]; rfl) ?_
    -- Evaluate `.tv_sec` as rval -> reads `readVal prog.tags m3 bs 88 tvSecTy = some (.int .i64 sec)`
    have hrdSec : readVal prog.tags m3 bs (Int64.ofInt 88) tvSecTy = some (.int .i64 sec) := by
      obtain ⟨h3', hsep3', hH3'⟩ := hS3
      have hsb : statBuf bs (some sec) h3' := by simpa [sepList, sep_emp_right] using hsep3'
      obtain ⟨blk3, rfl, _, _, _, _, hsec⟩ := hsb
      exact hsec sec rfl prog.tags m3 (hH3'.2 bs blk3 (.inl (by simp [PMem.single])))
    refine SafeN.of_exprPure (by
      unfold stepExprPure
      simp only [hSecFld, bind, Option.bind, pure, Pure.pure]
      have h88eq : Int64.ofInt (Int64.toInt 88 + (0 : Nat)) = Int64.ofInt 88 := by decide
      rw [h88eq]
      have hsk : scalarKind? tvSecTy = some (.int .i64) := rfl
      rw [readPlace_scalar (mods := []) hsk rfl hrdSec]) ?_
    c_steps
    -- Read global `_psl_file_time`
    have hlookTime : (("st", bs, CTy.structTy "stat") ::
        (prog.fnStatics "psl_builtin_outdated" ++ prog.globalEnv)).lookup "_psl_file_time" =
        some (bTime, timeTyO) := by
      simp [List.lookup, htimeLook]
    obtain ⟨blkT, hFT, hrdT⟩ := hTimeF
    refine SafeN.of_exprPure (by
      unfold stepExprPure
      simp only [hlookTime]
      have hsk : scalarKind? timeTyO = some (.int .i64) := rfl
      rw [readPlace_scalar (mods := []) hsk rfl (hrdT m3 (hS3.frame_block hFT))]
      rfl) ?_
    c_steps
    -- Finish comparison `>` and both return branches (`return 1` / `return 0`)
    · -- `return 1;`
      have hSfree := st_free_statBuf hS3
      obtain ⟨hf, hsepf, hHf⟩ := hSfree
      exact hk _ _ _ hf ⟨⟨_, rfl⟩, hsepf⟩ hHf
    · -- `return 0;`
      c_steps
      have hSfree := st_free_statBuf hS3
      obtain ⟨hf, hsepf, hHf⟩ := hSfree
      exact hk _ _ _ hf ⟨⟨_, rfl⟩, hsepf⟩ hHf
  · -- `stat` returned `r ≠ 0`: `r == 0` is false, short-circuit `&&`, `return 0;`
    have hS3 : St m3 [statBuf bs none] F := ⟨h3, hSep3, hH3⟩
    clear hH3 hSep3 hOwn hHOwn hSepOwn
    c_steps
    · exfalso
      have h0 : r.toInt = 0 := by
        have hb := toInt_bmod32 r
        omega
      exact hrne (BitVec.eq_of_toInt_eq h0)
    · c_steps
      have hSfree := st_free_statBuf hS3
      obtain ⟨hf, hsepf, hHf⟩ := hSfree
      exact hk _ _ _ hf ⟨⟨_, rfl⟩, hsepf⟩ hHf

private theorem writeBytes_existing_block {ma mb : Mem} {x b : BlockId} {off : Int64}
    {bs : List MemByte} {bk : Block}
    (hw : ma.writeBytes x off bs = some mb) (hs : mb.blocks b = some bk) :
    ∃ old, ma.blocks b = some old ∧ bk.kind = old.kind ∧ bk.perm = old.perm := by
  by_cases hx : b = x
  · subst hx
    have hhw := hw
    unfold Mem.writeBytes at hhw
    split at hhw
    · cases hhw
    · rename_i old hma
      obtain ⟨bk', hbk', hmeta⟩ := writeBytes_preserves_metadata hma hw
      rw [hs] at hbk'; cases hbk'
      exact ⟨old, hma, hmeta.2.2.2.1, hmeta.2.2.1⟩
  · rw [writeBytes_blocks_ne hw hx] at hs
    exact ⟨bk, hs, rfl, rfl⟩

/-- Complete public API safety for `psl_builtin_outdated` together with safety under the
`["stat"]`-restricted errno-pinned external handler. -/
theorem psl_builtin_outdated_api_safe_with_restrict {gb sb lb : Nat → UInt64} {eb : UInt64}
    {prog : Prog} {gEnv : Env} {m0 m : Mem} {os0 : OSState}
    {isOpen : Libpsl.External.Stdio.OpenStream} {view : Libpsl.Contract.ApiView}
    {ext : ExtHandler}
    (init : initProg Libpsl.allFiles gb sb lb eb = some (prog, gEnv, m0, os0))
    (runtime : Libpsl.External.RuntimeContracts prog strictPointerConfig ext isOpen)
    (viewBound : ApiViewBound prog m0 os0 isOpen view)
    (hkeep : ApiGlobalsKept prog m0 m) :
    ApiCallSafeAt prog gEnv ext view m psl_builtin_outdated_contract ∧
    (∀ os args s0, os.errnoBlk = view.errnoBlock →
      psl_builtin_outdated_contract.pre prog.tags (fun _ => False) view m args →
      ArgsWellTyped psl_builtin_outdated_contract.paramTys args →
      callState prog gEnv m os "psl_builtin_outdated" args = some s0 →
      Safe prog strictPointerConfig (restrictExtErrno ext ["stat"] view.errnoBlock) s0) := by
  have hprog := VCGen.Call.initProg_progOfTUs init
  obtain ⟨_, _, _, _, _, _, _, ⟨eblk, heblk0, _, heperm⟩, _, _, herrView⟩ := viewBound
  obtain ⟨bFile, tyFile, hlkFile0, htyFile, hcsFile0, blkFile, hblkFile0, hkindFile, hroFile⟩ :=
    init_filename_cstring init
  have hFileSize : builtinFilenameString.utf8ByteSize = 22 := by decide
  have htyFile' : tyFile = filenameArrTy := by rw [htyFile, hFileSize]
  subst htyFile'
  have hblkFile : m.blocks bFile = some blkFile := hkeep.1 bFile blkFile hblkFile0 hkindFile hroFile
  have hFileNeErrno : bFile ≠ view.errnoBlock := by
    intro heq; subst heq
    rw [heblk0] at hblkFile0; cases hblkFile0; simp [hroFile] at heperm
  obtain ⟨bTime, blkTime, hlkTime, hprivTime, hTimeNeOs0, hblkTime0, _, hpermTime, hrdTime0⟩ :=
    init_psl_file_time init
  have hblkTime : m.blocks bTime = some blkTime := hkeep.2 bTime blkTime hprivTime hblkTime0
  have hTimeNeErrno : bTime ≠ view.errnoBlock := herrView ▸ hTimeNeOs0
  have hFileNeTime : bFile ≠ bTime := by
    intro heq; subst heq
    rw [hblkTime0] at hblkFile0; cases hblkFile0; simp [hroFile] at hpermTime
  let G : PMem := fun b => if b = bFile then some blkFile else if b = bTime then some blkTime else none
  have hGbFile : G bFile = some blkFile := by simp [G]
  have hGbTime : G bTime = some blkTime := by simp [G, hFileNeTime.symm]
  obtain ⟨nFile, hFileStr, _⟩ := fstr_of_cString hblkFile0 hGbFile hcsFile0
  have hTimeVal : FVal prog.tags G bTime timeTyO (.int .i64 (BitVec.ofInt 64 1784989194)) :=
    fval_of_readVal hGbTime hblkTime0 hrdTime0
  have hstatEmpty := initialized_static_env_empty (name := "psl_builtin_outdated") init
  have hlookFile : (prog.fnStatics "psl_builtin_outdated" ++ prog.globalEnv).lookup "_psl_filename" =
      some (bFile, filenameArrTy) := by rw [hstatEmpty, List.nil_append, hprog.2.2.2]; exact hlkFile0
  have hlookTime : (prog.fnStatics "psl_builtin_outdated" ++ prog.globalEnv).lookup "_psl_file_time" =
      some (bTime, timeTyO) := by rw [hstatEmpty, List.nil_append]; exact hlkTime
  have hunbStat : (prog.fnStatics "psl_builtin_outdated" ++ prog.globalEnv).lookup "stat" = none := by
    rw [hstatEmpty, List.nil_append]; exact stat_not_in_globalEnv init
  have hfnOut : prog.fns "psl_builtin_outdated" = some pslTU_fn_psl_builtin_outdated := by
    rw [hprog.2.1]; rfl
  have hprotoOut : prog.fnProtos "psl_builtin_outdated" =
      some ((outdatedSpec view.errnoBlock).retTy, (outdatedSpec view.errnoBlock).paramTys,
        (outdatedSpec view.errnoBlock).variadic) := by
    rw [hprog.2.2.1]; rfl
  have hprotoStat : prog.fnProtos "stat" =
      some (.int .i32, [.ptr (.const_ (.int .i8)), .ptr (.structTy "stat")], false) := by
    rw [hprog.2.2.1]; rfl
  have hnfnStat : prog.fns "stat" = none := by rw [hprog.2.1]; exact stat_not_defined
  have henumStat : enumConst? prog.tags "stat" = none := by rw [hprog.1]; exact stat_not_enum
  let Γ : SpecTable := SpecTable.ofList (outdatedTable view.errnoBlock)
  have hΓ : ∀ obs Q, obs ∉ ["stat"] → prog.fns obs = none →
      ∀ n, TableValid prog strictPointerConfig
        (withObserver (restrictExtErrno ext ["stat"] view.errnoBlock) obs Q) G Γ n := by
    intro obs Q hobs _
    have hne : obs ≠ "stat" := by simpa using hobs
    exact table_valid_ofList (outdatedTable view.errnoBlock)
      ⟨.valid (stat_fnValid hnfnStat hne runtime.stdio.stat),
       .body pslTU_fn_psl_builtin_outdated hfnOut ⟨rfl, rfl, rfl⟩
         (fun n hT => psl_builtin_outdated_body hprog.1 hprotoStat henumStat hunbStat
           hlookFile hFileStr hlookTime hTimeVal n hT),
       trivial⟩
  have hOS_ext : ∀ sym ∈ ["stat"], ∀ args' m1 o1 rv m2 o2,
      ext sym args' m1 o1 (.ok rv m2 o2) → o2.errnoBlk = o1.errnoBlk := by
    intro sym hmem args' m1 o1 rv m2 o2 hok
    simp only [List.mem_singleton] at hmem; subst hmem
    rw [runtime.stdio.stat] at hok
    exact congrArg OSState.errnoBlk (stdio_step_stat_inv hok).1
  have hG_ok : ∀ b' blk', G b' = some blk' → m.blocks b' = some blk' ∧
      ¬ psl_builtin_outdated_contract.modSet prog.tags (fun _ => False) view m [] b' := by
    intro b' blk' hb'
    simp only [G] at hb'
    by_cases h1 : b' = bFile
    · subst h1; simp only [↓reduceIte, Option.some.injEq] at hb'; subst hb'
      exact ⟨hblkFile, by simp [psl_builtin_outdated_contract, Libpsl.Contract.errnoOnly, hFileNeErrno]⟩
    · simp only [h1, ↓reduceIte] at hb'
      by_cases h2 : b' = bTime
      · subst h2; simp only [↓reduceIte, Option.some.injEq] at hb'; subst hb'
        exact ⟨hblkTime, by simp [psl_builtin_outdated_contract, Libpsl.Contract.errnoOnly, hTimeNeErrno]⟩
      · simp [h2] at hb'
  constructor
  · refine apiCallSafe_of_restrict_errno_table (Γ := Γ) (S := outdatedSpec view.errnoBlock) (G := G)
      init ["stat"] hΓ (by rfl) hprotoOut rfl rfl (by simp [outdatedSpec]) hOS_ext ?_
    intro os args herrno _ htyped
    have hnil : args = [] := List.eq_nil_of_length_eq_zero htyped.1
    subst args
    have hNew : ExtNewBlocksOkOn ext ["stat"]
        (psl_builtin_outdated_contract.modSet prog.tags (fun _ => False) view m []) := by
      intro sym hmem args' m1 o1 rv m2 o2 hok b blk hsome
      simp only [List.mem_singleton] at hmem; subst hmem
      rw [runtime.stdio.stat] at hok
      obtain ⟨_, hcase⟩ := stdio_step_stat_inv hok
      rcases hcase with ⟨_, _, sb, so, bytes, _, _, hwr⟩ | ⟨_, _, sb, so, _, herrCase⟩
      · exact .inl (writeBytes_existing_block hwr hsome)
      · rcases herrCase with ⟨mMid, bytes, e, hwr, herr⟩ | he
        · obtain ⟨midBlk, hmid, hk2, hp2⟩ := writeBytes_existing_block herr hsome
          obtain ⟨oldBlk, hold, hk1, hp1⟩ := writeBytes_existing_block hwr hmid
          exact .inl ⟨oldBlk, hold, hk2.trans hk1, hp2.trans hp1⟩
        · rcases he with rfl | ⟨_, _, _, herr⟩
          · exact .inl ⟨blk, hsome, rfl, rfl⟩
          · exact .inl (writeBytes_existing_block herr hsome)
    refine ⟨hNew, (), PMem.empty, ⟨rfl, rfl⟩, (fun _ _ hb => by cases hb), ?_, hG_ok, ?_, ?_⟩
    · exact frameOutside_of_allowed (by simp [psl_builtin_outdated_contract, Libpsl.Contract.errnoOnly])
    · rintro rv h' m' ⟨⟨r, rfl⟩, _⟩
      exact .inr ⟨_, C99.Logic.castVal_int_self (ty := .int .i32) (k := .i32) r rfl⟩
    · rintro ret m' ⟨rv, h', ⟨⟨r, rfl⟩, _⟩, _, hcast⟩
      simp only [outdatedSpec, CTy.isVoid, CTy.unqual, Bool.false_eq_true, ↓reduceIte] at hcast
      rw [C99.Logic.castVal_int_self (ty := .int .i32) (k := .i32) r rfl] at hcast
      cases hcast
      simp [psl_builtin_outdated_contract]
  · intro os args s0 _ _ htyped hcs
    have hnil : args = [] := List.eq_nil_of_length_eq_zero htyped.1
    subst args
    obtain ⟨defs, hundef⟩ := initProg_fin_fns init
    let reserved := defs ++ ["stat"]
    have hundefR : ∀ obs, obs ∉ reserved → prog.fns obs = none :=
      fun obs hnr => hundef obs (fun hm => hnr (List.mem_append_left _ hm))
    have hΓR : ∀ obs Q, obs ∉ reserved → ∀ n,
        TableValid prog strictPointerConfig
          (withObserver (restrictExtErrno ext ["stat"] view.errnoBlock) obs Q) G Γ n :=
      fun obs Q hnr => hΓ obs Q (fun hm => hnr (List.mem_append_right _ hm)) (hundefR obs hnr)
    let F := frameOutside m (psl_builtin_outdated_contract.modSet prog.tags (fun _ => False) view m [])
    have hd := stepDet_of_callState (cfg := strictPointerConfig) hprotoOut hcs
    exact (tableValid_adequacy (cfg := strictPointerConfig)
      (ext := restrictExtErrno ext ["stat"] view.errnoBlock)
      (G := G) (Γ := Γ) (f := "psl_builtin_outdated") (S := outdatedSpec view.errnoBlock)
      (g := ()) (h := PMem.empty) (F := F)
      reserved hundefR hΓR (by rfl) hd rfl rfl ⟨rfl, rfl⟩
      (frameOutside_of_allowed (by simp [psl_builtin_outdated_contract, Libpsl.Contract.errnoOnly]))
      (holds_frameOutside (fun _ _ hb => by cases hb))
      (sub_frameOutside hG_ok)
      (fun rv _ _ hpost => by
        obtain ⟨⟨r, rfl⟩, _⟩ := hpost
        exact .inr ⟨_, C99.Logic.castVal_int_self (ty := .int .i32) (k := .i32) r rfl⟩)).1

/-- Complete public API safety for `psl_builtin_outdated` under `RuntimeContracts` and
`ApiGlobalsKept`. -/
theorem psl_builtin_outdated_api_safe {gb sb lb : Nat → UInt64} {eb : UInt64}
    {prog : Prog} {gEnv : Env} {m0 m : Mem} {os0 : OSState}
    {isOpen : Libpsl.External.Stdio.OpenStream} {view : Libpsl.Contract.ApiView}
    {ext : ExtHandler}
    (init : initProg Libpsl.allFiles gb sb lb eb = some (prog, gEnv, m0, os0))
    (runtime : Libpsl.External.RuntimeContracts prog strictPointerConfig ext isOpen)
    (viewBound : ApiViewBound prog m0 os0 isOpen view)
    (hkeep : ApiGlobalsKept prog m0 m) :
    ApiCallSafeAt prog gEnv ext view m psl_builtin_outdated_contract :=
  (psl_builtin_outdated_api_safe_with_restrict init runtime viewBound hkeep).1

end Libpsl.Proof.Psl
