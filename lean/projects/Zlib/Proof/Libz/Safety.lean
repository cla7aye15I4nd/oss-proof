import Zlib.Proof.Libz.Sequencing
import Zlib.Proof.Core.Invariant
import Zlib.Proof.Core.FrozenSpecs
import Zlib.Proof.Gzlib.Basic
import Zlib.Proof.Compress.Basic
import Zlib.Proof.Uncompr.Basic
import Zlib.Proof.Gzclose.Basic

/-!
# End-to-end `Goal.libz_safety` from the five frozen export bundles

`libz_safety_of_frozen` proves the top-level whole-library claim `Zlib.Spec.Goal.libz_safety`
with invariant `ZlibInv`, assuming only producers of the five still-uninhabited frozen bundles
(`FrozenInflateExportSpecs`, `FrozenDeflateExportSpecs`, `FrozenInfbackSpecs`,
`FrozenGzreadSpecs`, `FrozenGzwriteSpecs`). Every other contract is closed from existing proofs.
-/

namespace Zlib.Proof.LibzSafety

open C99 Machine C99.Sem Zlib.Spec Zlib.Proof

/-- The per-call client obligation of `Goal.libz_safety`. -/
abbrev UserCallbacksCb (prog : Prog) (m0 : Mem) (userWrite userIn : BlockSet) (userExt : ExtHandler) :
    ClientView → BlockSet → Mem → List Val → Prop :=
  fun v owned m args =>
    DisjointSets owned userWrite ∧ DisjointSets userIn userWrite ∧
    SafeUserCallbacks prog.tags m0 v owned userWrite userIn userExt ∧
    (∀ sp b, args[0]? = some sp →
      PtrBlock ((readField? prog.tags m sp "z_stream_s" "next_in").getD .null) = some b →
      ¬ userWrite b)

/-- A contract proved for an arbitrary client write set holds under any per-call obligation. -/
theorem _root_.Zlib.Spec.ContractSafe.toCb {cb : ClientView → BlockSet → Mem → List Val → Prop}
    {prog : Prog} {gEnv : Env} {ext : ExtHandler} {Inv : ClientView → BlockSet → Mem → OSState → Prop}
    {userWrite : BlockSet} {c : FnContract ClientView}
    (h : ContractSafe prog gEnv ext Inv userWrite c) : ContractSafeCb cb prog gEnv ext Inv userWrite c :=
  fun v owned m os args s0 hinv _ => h v owned m os args s0 hinv

/-- Shape of a producer for one callback-free frozen bundle: available for every initialised
library, every external handler and every client write set. -/
abbrev BundleProducer
    (B : Prog → Env → Mem → OSState → BlockSet → ExtHandler → Type) : Type :=
  ∀ prog gEnv m0 os0, InitLibzAllProps prog gEnv m0 os0 →
    ∀ (userExt : ExtHandler) (userWrite : BlockSet), B prog gEnv m0 os0 userWrite userExt

/-- Producer shape for the `inflateBack` bundle (callback write set and callback input set). -/
abbrev InfbackBundleProducer : Type :=
  ∀ prog gEnv m0 os0, InitLibzAllProps prog gEnv m0 os0 →
    ∀ (userExt : ExtHandler) (userWrite userIn : BlockSet),
      FrozenInfbackSpecs prog gEnv m0 os0 userWrite userIn userExt

theorem forall_mem_append {α : Type _} {P : α → Prop} {l₁ l₂ : List α}
    (h₁ : ∀ c ∈ l₁, P c) (h₂ : ∀ c ∈ l₂, P c) : ∀ c ∈ l₁ ++ l₂, P c :=
  fun c hc => (List.mem_append.mp hc).elim (h₁ c) (h₂ c)

section PerTU

variable {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
  {userWrite : BlockSet} {userExt : ExtHandler}

local notation "CS" => Zlib.Spec.ContractSafe prog gEnv (Zlib.Spec.zlibExt userExt)
  (ZlibInv prog gEnv m0 os0) userWrite

theorem gzclose_ok (h : InitLibzAllProps prog gEnv m0 os0)
    (hr : FrozenGzreadSpecs prog gEnv m0 os0 userWrite userExt)
    (hw : FrozenGzwriteSpecs prog gEnv m0 os0 userWrite userExt) :
    ∀ c ∈ Zlib.Gzclose.gzcloseTUContracts, CS c := by
  intro c hc
  simp only [Zlib.Gzclose.gzcloseTUContracts, List.mem_cons, List.not_mem_nil, or_false] at hc
  subst hc
  exact gzclose_safe h hr hw

theorem zutil_ok (h : InitLibzAllProps prog gEnv m0 os0) :
    ∀ c ∈ Zlib.Zutil.zutilTUContracts, CS c := by
  intro c hc
  simp only [Zlib.Zutil.zutilTUContracts, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl
  · exact zlibVersion_zlibInv_safe h.base
  · exact zlibCompileFlags_zlibInv_safe h.base

theorem adler32_ok (h : InitLibzAllProps prog gEnv m0 os0) :
    ∀ c ∈ Zlib.Adler32.adler32TUContracts, CS c := by
  intro c hc
  simp only [Zlib.Adler32.adler32TUContracts, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl
  · exact adler32_z_zlibInv_safe h.base
  · exact adler32_zlibInv_safe h.base
  · exact adler32_combine_zlibInv_safe h.base
  · exact adler32_combine64_zlibInv_safe h.base

theorem compress_ok (h : InitLibzAllProps prog gEnv m0 os0)
    (hd : FrozenDeflateExportSpecs prog gEnv m0 os0 userWrite userExt) :
    ∀ c ∈ Zlib.Compress.compressTUContracts, CS c := by
  intro c hc
  simp only [Zlib.Compress.compressTUContracts, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl
  · exact compress2_z_safe h hd
  · exact compress2_safe h hd
  · exact compress_z_safe h hd
  · exact compress_safe h hd
  · exact compressBound_z_zlibInv_safe h.base
  · exact compressBound_zlibInv_safe h.base

theorem uncompr_ok (h : InitLibzAllProps prog gEnv m0 os0)
    (hi : FrozenInflateExportSpecs prog gEnv m0 os0 userWrite userExt) :
    ∀ c ∈ Zlib.Uncompr.uncomprTUContracts, CS c := by
  intro c hc
  simp only [Zlib.Uncompr.uncomprTUContracts, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl
  · exact uncompress2_z_safe h hi
  · exact uncompress2_safe h hi
  · exact uncompress_z_safe h hi
  · exact uncompress_safe h hi

theorem inftrees_ok : ∀ c ∈ Zlib.Inftrees.inftreesTUContracts, CS c := by
  intro c hc
  simp [Zlib.Inftrees.inftreesTUContracts] at hc

theorem inffast_ok : ∀ c ∈ Zlib.Inffast.inffastTUContracts, CS c := by
  intro c hc
  simp [Zlib.Inffast.inffastTUContracts] at hc

theorem trees_ok : ∀ c ∈ Zlib.Trees.treesTUContracts, CS c := by
  intro c hc
  simp [Zlib.Trees.treesTUContracts] at hc

theorem crc32_ok (h : InitLibzAllProps prog gEnv m0 os0) :
    ∀ c ∈ Zlib.Crc32.crc32TUContracts, CS c := by
  intro c hc
  simp only [Zlib.Crc32.crc32TUContracts, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact crc32_z_zlibInv_safe h.base
  · exact crc32_zlibInv_safe h.base
  · exact crc32_combine_gen64_zlibInv_safe h.base
  · exact crc32_combine_gen_zlibInv_safe h.base
  · exact crc32_combine_op_zlibInv_safe h.base
  · exact crc32_combine64_zlibInv_safe h.base
  · exact crc32_combine_zlibInv_safe h.base

theorem infback_ok {userIn : BlockSet} (hb : FrozenInfbackSpecs prog gEnv m0 os0 userWrite userIn userExt) :
    ∀ c ∈ Zlib.Infback.infbackTUContracts,
      ContractSafeCb (UserCallbacksCb prog m0 userWrite userIn userExt) prog gEnv (zlibExt userExt)
        (ZlibInv prog gEnv m0 os0) (fun b => userWrite b ∨ userIn b) c := by
  intro c hc
  simp only [Zlib.Infback.infbackTUContracts, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl
  · exact hb.inflateBackInit__safe.toCb
  · exact hb.inflateBack_safe
  · exact hb.inflateBackEnd_safe.toCb

theorem inflate_ok (hi : FrozenInflateExportSpecs prog gEnv m0 os0 userWrite userExt) :
    ∀ c ∈ Zlib.Inflate.inflateTUContracts, CS c := by
  intro c hc
  simp only [Zlib.Inflate.inflateTUContracts, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact hi.inflateReset_safe
  · exact hi.inflateReset2_safe
  · exact hi.inflateInit2__safe
  · exact hi.inflateInit__safe
  · exact hi.inflatePrime_safe
  · exact hi.inflate_safe
  · exact hi.inflateEnd_safe
  · exact hi.inflateGetDictionary_safe
  · exact hi.inflateSetDictionary_safe
  · exact hi.inflateGetHeader_safe
  · exact hi.inflateSync_safe
  · exact hi.inflateCopy_safe
  · exact hi.inflateMark_safe

theorem deflate_ok (hd : FrozenDeflateExportSpecs prog gEnv m0 os0 userWrite userExt) :
    ∀ c ∈ Zlib.Deflate.deflateTUContracts, CS c := by
  intro c hc
  simp only [Zlib.Deflate.deflateTUContracts, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl
  · exact hd.deflateInit__safe
  · exact hd.deflateInit2__safe
  · exact hd.deflateSetDictionary_safe
  · exact hd.deflateGetDictionary_safe
  · exact hd.deflateReset_safe
  · exact hd.deflateSetHeader_safe
  · exact hd.deflatePending_safe
  · exact hd.deflateUsed_safe
  · exact hd.deflatePrime_safe
  · exact hd.deflateParams_safe
  · exact hd.deflateTune_safe
  · exact hd.deflateBound_z_safe
  · exact hd.deflateBound_safe
  · exact hd.deflate_safe
  · exact hd.deflateEnd_safe
  · exact hd.deflateCopy_safe

theorem gzlib_ok (h : InitLibzAllProps prog gEnv m0 os0) :
    ∀ c ∈ Zlib.Gzlib.gzlibTUContracts, CS c := by
  have g : FrozenGzlibSpecs prog gEnv m0 os0 userWrite userExt := frozenGzlibSpecs h
  intro c hc
  simp only [Zlib.Gzlib.gzlibTUContracts, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact g.gzopen_safe
  · exact g.gzopen64_safe
  · exact g.gzdopen_safe
  · exact g.gzbuffer_safe
  · exact g.gzrewind_safe
  · exact g.gzseek64_safe
  · exact g.gzseek_safe
  · exact g.gztell64_safe
  · exact g.gztell_safe
  · exact g.gzoffset64_safe
  · exact g.gzoffset_safe
  · exact g.gzeof_safe
  · exact g.gzerror_safe
  · exact g.gzclearerr_safe

theorem gzread_ok (hr : FrozenGzreadSpecs prog gEnv m0 os0 userWrite userExt) :
    ∀ c ∈ Zlib.Gzread.gzreadTUContracts, CS c := by
  intro c hc
  simp only [Zlib.Gzread.gzreadTUContracts, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact hr.gzread_safe
  · exact hr.gzfread_safe
  · exact hr.gzgetc_safe
  · exact hr.gzgetc__safe
  · exact hr.gzungetc_safe
  · exact hr.gzgets_safe
  · exact hr.gzdirect_safe
  · exact hr.gzclose_r_safe

theorem gzwrite_ok (hw : FrozenGzwriteSpecs prog gEnv m0 os0 userWrite userExt) :
    ∀ c ∈ Zlib.Gzwrite.gzwriteTUContracts, CS c := by
  intro c hc
  simp only [Zlib.Gzwrite.gzwriteTUContracts, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact hw.gzwrite_safe
  · exact hw.gzfwrite_safe
  · exact hw.gzputc_safe
  · exact hw.gzputs_safe
  · exact hw.gzprintf_safe
  · exact hw.gzflush_safe
  · exact hw.gzsetparams_safe
  · exact hw.gzclose_w_safe

theorem cb_of_cs {cb : ClientView → BlockSet → Mem → List Val → Prop} {l : List (FnContract ClientView)}
    (h : ∀ c ∈ l, CS c) :
    ∀ c ∈ l, ContractSafeCb cb prog gEnv (zlibExt userExt) (ZlibInv prog gEnv m0 os0) userWrite c :=
  fun c hc => (h c hc).toCb

end PerTU

/-- All 86 contracts from the five frozen bundles plus existing proofs. -/
theorem allContracts_ok {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {userWrite userIn : BlockSet} {userExt : ExtHandler}
    (h : InitLibzAllProps prog gEnv m0 os0)
    (hi : FrozenInflateExportSpecs prog gEnv m0 os0 (fun b => userWrite b ∨ userIn b) userExt)
    (hd : FrozenDeflateExportSpecs prog gEnv m0 os0 (fun b => userWrite b ∨ userIn b) userExt)
    (hb : FrozenInfbackSpecs prog gEnv m0 os0 userWrite userIn userExt)
    (hr : FrozenGzreadSpecs prog gEnv m0 os0 (fun b => userWrite b ∨ userIn b) userExt)
    (hw : FrozenGzwriteSpecs prog gEnv m0 os0 (fun b => userWrite b ∨ userIn b) userExt) :
    ∀ c ∈ Zlib.allContracts,
      ContractSafeCb (UserCallbacksCb prog m0 userWrite userIn userExt) prog gEnv (zlibExt userExt)
        (ZlibInv prog gEnv m0 os0) (fun b => userWrite b ∨ userIn b) c := by
  unfold Zlib.allContracts
  exact forall_mem_append (forall_mem_append (forall_mem_append (forall_mem_append
    (forall_mem_append (forall_mem_append (forall_mem_append (forall_mem_append
    (forall_mem_append (forall_mem_append (forall_mem_append (forall_mem_append
    (forall_mem_append (forall_mem_append
      (cb_of_cs (gzclose_ok h hr hw)) (cb_of_cs (zutil_ok h))) (cb_of_cs (adler32_ok h)))
      (cb_of_cs (compress_ok h hd))) (cb_of_cs (uncompr_ok h hi)))
      (cb_of_cs inftrees_ok)) (cb_of_cs inffast_ok)) (cb_of_cs (crc32_ok h))) (cb_of_cs trees_ok))
      (infback_ok hb)) (cb_of_cs (inflate_ok hi)))
      (cb_of_cs (deflate_ok hd))) (cb_of_cs (gzlib_ok h))) (cb_of_cs (gzread_ok hr))) (cb_of_cs (gzwrite_ok hw))



/-- The three `ZlibInv` obligations of `Goal.libz_safety` beyond `ContractSafe`. -/
theorem zlibInv_wellFormed {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {v : ClientView} {owned : BlockSet} {m : Mem} {os : OSState}
    (hinv : ZlibInv prog gEnv m0 os0 v owned m os) :
    os.errnoBlk = os0.errnoBlk ∧
    (∀ b, owned b → (m.blocks b).isSome = true) ∧
    (∀ b, os.strerrorBlk = some b →
      ∃ blk, m.blocks b = some blk ∧ blk.kind = .global ∧ blk.perm = .ro) := by
  have hbase := hinv.toBaseInv
  rcases hinv with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, hstr, _⟩
  exact ⟨hbase.errnoBlkEq, hbase.ownedActive, fun b hb => (hstr b hb).2.2.2⟩

/-- `Goal.libz_safety` from producers of the five not-yet-inhabited frozen export bundles. -/
theorem libz_safety_of_frozen
    (mkInflate : BundleProducer FrozenInflateExportSpecs)
    (mkDeflate : BundleProducer FrozenDeflateExportSpecs)
    (mkInfback : InfbackBundleProducer)
    (mkGzread : BundleProducer FrozenGzreadSpecs)
    (mkGzwrite : BundleProducer FrozenGzwriteSpecs) :
    Zlib.Spec.Goal.libz_safety := by
  intro globBase staticBase strBase errnoBase prog gEnv m0 os0 hinit
  have h : InitLibzAllProps prog gEnv m0 os0 := initLibz_allProps hinit
  refine ⟨ZlibInv prog gEnv m0 os0, ZlibInv.init hinit, ?_, ?_, ?_⟩
  · intro v owned m os hinv
    exact zlibInv_wellFormed hinv
  · intro v owned m m' os os' hinv hcf
    exact ZlibInv.clientFrame hinv hcf
  · intro userExt userWrite userIn c hc
    apply checkOperandContract h.base
    exact allContracts_ok h
      (mkInflate prog gEnv m0 os0 h userExt _)
      (mkDeflate prog gEnv m0 os0 h userExt _)
      (mkInfback prog gEnv m0 os0 h userExt userWrite userIn)
      (mkGzread prog gEnv m0 os0 h userExt _)
      (mkGzwrite prog gEnv m0 os0 h userExt _) c hc

end Zlib.Proof.LibzSafety
