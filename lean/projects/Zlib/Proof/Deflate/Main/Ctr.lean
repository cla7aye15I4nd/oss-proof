import Zlib.Proof.Deflate.Main.Spec

/-!
# `deflate()` callee lookups (`Zlib.Proof.DeflateMainCtr`)
-/

namespace Zlib.Proof

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Deflate

set_option hygiene false in
local macro "dm_ctr" key:term : tactic => `(tactic| (
  have e1 : B.huff.spec.sym = "deflate_huff" := B.huff.sym_eq
  have e2 : B.rle.spec.sym = "deflate_rle" := B.rle.sym_eq
  have e3 : B.slow.spec.sym = "deflate_slow" := B.slow.sym_eq
  have e4 : B.fast.spec.sym = "deflate_fast" := B.fast.sym_eq
  have e5 : B.stored.spec.sym = "deflate_stored" := B.stored.sym_eq
  have e6 : (TreesCore.trStoredBlockSpec' h userExt).spec.sym = "_tr_stored_block" :=
    (TreesCore.trStoredBlockSpec' h userExt).sym_eq
  have e7 : (TreesCore.trAlignSpec' h userExt).spec.sym = "_tr_align" := (TreesCore.trAlignSpec' h userExt).sym_eq
  have e8 : (putShortMSBSpec h userExt).spec.sym = "putShortMSB" := (putShortMSBSpec h userExt).sym_eq
  have e9 : (flushPendingSpec h userExt).spec.sym = "flush_pending" := (flushPendingSpec h userExt).sym_eq
  have e10 : (deflateStateCheckSpec h userExt).spec.sym = "deflateStateCheck" :=
    (deflateStateCheckSpec h userExt).sym_eq
  simp only [deflateMainSpecs, SpecEnv.toContracts_apply]
  rw [Zlib.Proof.SpecEnv.insert_ne _ _ (by rw [e1]; decide)]
  try rw [Zlib.Proof.SpecEnv.insert_ne _ _ (by rw [e2]; decide)]
  try rw [Zlib.Proof.SpecEnv.insert_ne _ _ (by rw [e3]; decide)]
  try rw [Zlib.Proof.SpecEnv.insert_ne _ _ (by rw [e4]; decide)]
  try rw [Zlib.Proof.SpecEnv.insert_ne _ _ (by rw [e5]; decide)]
  try rw [Zlib.Proof.SpecEnv.insert_ne _ _ (by show _ ≠ "memset"; decide)]
  try rw [Zlib.Proof.SpecEnv.insert_ne _ _ (by show _ ≠ "memcpy"; decide)]
  try rw [Zlib.Proof.SpecEnv.insert_ne _ _ (by show _ ≠ "crc32_z"; decide)]
  try rw [Zlib.Proof.SpecEnv.insert_ne _ _ (by show _ ≠ "crc32"; decide)]
  try rw [Zlib.Proof.SpecEnv.insert_ne _ _ (by show _ ≠ "adler32"; decide)]
  try rw [Zlib.Proof.SpecEnv.insert_ne _ _ (by rw [e6]; decide)]
  try rw [Zlib.Proof.SpecEnv.insert_ne _ _ (by rw [e7]; decide)]
  try rw [Zlib.Proof.SpecEnv.insert_ne _ _ (by rw [e8]; decide)]
  try rw [Zlib.Proof.SpecEnv.insert_ne _ _ (by rw [e9]; decide)]
  rw [← $key, Zlib.Proof.SpecEnv.insert_self]
  rfl))

theorem dm_ctr_chk {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler) (B : DeflateBlockFns prog gEnv m0 os0 userExt) :
    (deflateMainSpecs h userExt B).toContracts "deflateStateCheck" =
      some (deflateStateCheckSpec h userExt).spec.toCallContract := by
  dm_ctr e10

theorem dm_ctr_fp {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler) (B : DeflateBlockFns prog gEnv m0 os0 userExt) :
    (deflateMainSpecs h userExt B).toContracts "flush_pending" =
      some (flushPendingSpec h userExt).spec.toCallContract := by
  dm_ctr e9

theorem dm_ctr_psm {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler) (B : DeflateBlockFns prog gEnv m0 os0 userExt) :
    (deflateMainSpecs h userExt B).toContracts "putShortMSB" =
      some (putShortMSBSpec h userExt).spec.toCallContract := by
  dm_ctr e8

end Zlib.Proof
