import Zlib.Proof.Deflate.Main.Gz.Bytes

/-!
# `deflate()` GZIP_STATE: `strm->adler = crc32(0L, Z_NULL, 0);` (`Zlib.Proof.DeflateMainGzCrc`)

`DMGzCrc` is NOT provable against the frozen `deflateMainSpecs` (finding Z6, `dmg_z6_crc32_params`): the
`crc32` entry has the definition's parameter types, not the prototype's. `DMGzCrcPure` is the pure part a proof
would use once the spec environment inserts `crc32ProtoCallSpec`; `dm_ctr_crc` is the contract lookup.
-/

namespace Zlib.Proof.DeflateMainGz

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Deflate Zlib.Proof Zlib.Proof.DeflateMainTrl

set_option maxRecDepth 200000
set_option maxHeartbeats 1600000
set_option linter.unusedSimpArgs false

local macro "vc_steps" : tactic => `(tactic| (
  vc_unfold_to_loop
  try simp only [forall_eq, eq_self, true_and, and_true]
  vc_unfold_to_loop
  try simp only [forall_eq, eq_self, true_and, and_true]
  vc_unfold_to_loop
  try simp only [forall_eq, eq_self, true_and, and_true]
  vc_unfold_to_loop
  try simp only [forall_eq, eq_self, true_and, and_true]))

/-- Named hypothesis (pure) for the `crc32` assignment. -/
def DMGzCrcPure (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) : Prop :=
  ∀ (m mc m3 : Mem) (os : OSState) (sb : BlockId) (soff : Int64) (flush : BitVec IntKind.i32.bits)
    (st : BlockId) (lf : Int) (dw : DeflateWitness),
    DMGzCtx prog gEnv m0 os0 m mc m3 os sb soff flush st lf dw →
    ∀ mm, DMGzInv prog gEnv m0 os0 m3 mm os sb soff flush dw lf →
    readIntField? prog.tags mm (.ptr st 0) "internal_state" "status" = some 57 →
    TypedCell prog.tags mm (.ptr sb soff) (.structTy "z_stream_s") ∧
    ∀ m7 m1, ROExt mm m7 → MemMutRange m7 m1 sb (soff.toInt.toNat + 96) (soff.toInt.toNat + 104) →
      (∃ c, readNatField? prog.tags m1 (.ptr sb soff) "z_stream_s" "adler" = some c) →
      DeflateStateInv prog.tags gEnv m1 (.ptr sb soff) dw ∧ LibGlobalsOk prog gEnv m0 os0 m1 os

theorem dm_ctr_crc {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler) (B : DeflateBlockFns prog gEnv m0 os0 userExt) :
    (deflateMainSpecs h userExt B).toContracts "crc32" =
      some (crc32ProtoCallSpec (ext := zlibExt userExt) h.base).toCallContract := by
  have e1 : B.huff.spec.sym = "deflate_huff" := B.huff.sym_eq
  have e2 : B.rle.spec.sym = "deflate_rle" := B.rle.sym_eq
  have e3 : B.slow.spec.sym = "deflate_slow" := B.slow.sym_eq
  have e4 : B.fast.spec.sym = "deflate_fast" := B.fast.sym_eq
  have e5 : B.stored.spec.sym = "deflate_stored" := B.stored.sym_eq
  have ec : (crc32ProtoCallSpec (ext := zlibExt userExt) h.base).sym = "crc32" := rfl
  simp only [deflateMainSpecs, SpecEnv.toContracts_apply]
  rw [Zlib.Proof.SpecEnv.insert_ne _ _ (by rw [e1]; decide)]
  rw [Zlib.Proof.SpecEnv.insert_ne _ _ (by rw [e2]; decide)]
  rw [Zlib.Proof.SpecEnv.insert_ne _ _ (by rw [e3]; decide)]
  rw [Zlib.Proof.SpecEnv.insert_ne _ _ (by rw [e4]; decide)]
  rw [Zlib.Proof.SpecEnv.insert_ne _ _ (by rw [e5]; decide)]
  rw [Zlib.Proof.SpecEnv.insert_ne _ _ (by show "crc32" ≠ "memset"; decide)]
  rw [Zlib.Proof.SpecEnv.insert_ne _ _ (by show "crc32" ≠ "memcpy"; decide)]
  rw [Zlib.Proof.SpecEnv.insert_ne _ _ (by show "crc32" ≠ "crc32_z"; decide)]
  rw [← ec, Zlib.Proof.SpecEnv.insert_self]
  rfl

/-- Finding Z6 (formal witness): the `crc32` contract inserted in `deflateMainSpecs` (`w1.crc32`, built from the
definition `crc32(uLong, const unsigned char *, uInt)`) has parameter types that differ, after `unqual`, from the
prototype `crc32(uLong, const Bytef *, uInt)` through which `deflate()` calls it; the call-site check
(`paramTys` of the looked-up contract = prototype `paramTys`) therefore fails at every `crc32(…)` call in
`deflate()`. `deflateResetKeepSpecs` uses `crc32ProtoCallSpec` for this reason. -/
theorem dmg_z6_crc32_params :
    List.map CTy.unqual crc32ProtoParamTys ≠
      List.map CTy.unqual (Zlib.Crc32.crc32TU_fn_crc32.params.map (·.ty)) := by
  intro heq
  simp [crc32ProtoParamTys, Zlib.Crc32.crc32TU_fn_crc32, CTy.unqual] at heq

theorem dmg_z6_crc32_entry {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler) :
    (wave1FrozenSpecs h.base userExt).crc32.paramTys = Zlib.Crc32.crc32TU_fn_crc32.params.map (·.ty) := rfl

/-- Z6 also for `crc32_z` (used by `HCRC_UPDATE` and the gzip header CRC): definition
`crc32_z(uLong, const unsigned char *, z_size_t)` vs prototype `crc32_z(uLong, const Bytef *, z_size_t)`. -/
theorem dmg_z6_crc32z_params :
    List.map CTy.unqual crc32_zProtoSig.2.1 ≠
      List.map CTy.unqual (Zlib.Crc32.crc32TU_fn_crc32_z.params.map (·.ty)) := by
  intro heq
  simp [crc32_zProtoSig, Zlib.Crc32.crc32TU_fn_crc32_z, CTy.unqual] at heq

theorem dmg_z6_crc32z_entry {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler) :
    (wave1FrozenSpecs h.base userExt).crc32_z.paramTys = Zlib.Crc32.crc32TU_fn_crc32_z.params.map (·.ty) := rfl

end Zlib.Proof.DeflateMainGz
