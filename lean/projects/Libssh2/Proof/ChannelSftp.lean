import Libssh2.Proof.Common

set_option maxRecDepth 200000
set_option maxHeartbeats 8000000

/-!
# Verified `SepLogic.PCM` + `AutoPCM` Proofs for `channel.c`, `sftp.c`, `userauth.c`, `agent.c`, `openssl.c` (10 Public APIs)

1. `libssh2_channel_get_exit_status` (`src/channel.c`)
2. `libssh2_channel_has_exit_status` (`src/channel.c`)
3. `libssh2_channel_window_write_ex` (`src/channel.c`)
4. `libssh2_sftp_tell` (`src/sftp.c`)
5. `libssh2_sftp_tell64` (`src/sftp.c`)
6. `libssh2_sftp_last_error` (`src/sftp.c`)
7. `libssh2_sftp_get_channel` (`src/sftp.c`)
8. `libssh2_userauth_authenticated` (`src/userauth.c`)
9. `libssh2_agent_get_identity_path` (`src/agent.c`)
10. `ssh2_crypto_init` (`src/openssl.c`)
-/

namespace Libssh2.Proof.ChannelSftp

open Machine C99 C99.Sem C99.Spec C99.Proof C99.Logic VCGen.Call SepLogic.PCM
open Libssh2.Spec Libssh2.Proof Libssh2.Proof.PCM Libssh2.Proof.LoopFreeTerm Libssh2.Proof.Common

/-! ## 1. Function & Prototype Lookups on `baseProg` -/

private theorem fn_chan_exit : baseProg.fns "libssh2_channel_get_exit_status" =
    some Channel.sourceTU_fn_libssh2_channel_get_exit_status := by cbv
private theorem proto_chan_exit : baseProg.fnProtos "libssh2_channel_get_exit_status" =
    some (Channel.sourceTU_fn_libssh2_channel_get_exit_status.retTy,
      Channel.sourceTU_fn_libssh2_channel_get_exit_status.params.map (·.ty), false) := by cbv

private theorem fn_chan_has_exit : baseProg.fns "libssh2_channel_has_exit_status" =
    some Channel.sourceTU_fn_libssh2_channel_has_exit_status := by cbv
private theorem proto_chan_has_exit : baseProg.fnProtos "libssh2_channel_has_exit_status" =
    some (Channel.sourceTU_fn_libssh2_channel_has_exit_status.retTy,
      Channel.sourceTU_fn_libssh2_channel_has_exit_status.params.map (·.ty), false) := by cbv

private theorem fn_chan_win_write : baseProg.fns "libssh2_channel_window_write_ex" =
    some Channel.sourceTU_fn_libssh2_channel_window_write_ex := by cbv
private theorem proto_chan_win_write : baseProg.fnProtos "libssh2_channel_window_write_ex" =
    some (Channel.sourceTU_fn_libssh2_channel_window_write_ex.retTy,
      Channel.sourceTU_fn_libssh2_channel_window_write_ex.params.map (·.ty), false) := by cbv

private theorem fn_sftp_tell : baseProg.fns "libssh2_sftp_tell" =
    some Sftp.sourceTU_fn_libssh2_sftp_tell := by cbv
private theorem proto_sftp_tell : baseProg.fnProtos "libssh2_sftp_tell" =
    some (Sftp.sourceTU_fn_libssh2_sftp_tell.retTy,
      Sftp.sourceTU_fn_libssh2_sftp_tell.params.map (·.ty), false) := by cbv

private theorem fn_sftp_tell64 : baseProg.fns "libssh2_sftp_tell64" =
    some Sftp.sourceTU_fn_libssh2_sftp_tell64 := by cbv
private theorem proto_sftp_tell64 : baseProg.fnProtos "libssh2_sftp_tell64" =
    some (Sftp.sourceTU_fn_libssh2_sftp_tell64.retTy,
      Sftp.sourceTU_fn_libssh2_sftp_tell64.params.map (·.ty), false) := by cbv

private theorem fn_sftp_last_err : baseProg.fns "libssh2_sftp_last_error" =
    some Sftp.sourceTU_fn_libssh2_sftp_last_error := by cbv
private theorem proto_sftp_last_err : baseProg.fnProtos "libssh2_sftp_last_error" =
    some (Sftp.sourceTU_fn_libssh2_sftp_last_error.retTy,
      Sftp.sourceTU_fn_libssh2_sftp_last_error.params.map (·.ty), false) := by cbv

private theorem fn_sftp_get_chan : baseProg.fns "libssh2_sftp_get_channel" =
    some Sftp.sourceTU_fn_libssh2_sftp_get_channel := by cbv
private theorem proto_sftp_get_chan : baseProg.fnProtos "libssh2_sftp_get_channel" =
    some (Sftp.sourceTU_fn_libssh2_sftp_get_channel.retTy,
      Sftp.sourceTU_fn_libssh2_sftp_get_channel.params.map (·.ty), false) := by cbv

private theorem fn_userauth_auth : baseProg.fns "libssh2_userauth_authenticated" =
    some Userauth.sourceTU_fn_libssh2_userauth_authenticated := by cbv
private theorem proto_userauth_auth : baseProg.fnProtos "libssh2_userauth_authenticated" =
    some (Userauth.sourceTU_fn_libssh2_userauth_authenticated.retTy,
      Userauth.sourceTU_fn_libssh2_userauth_authenticated.params.map (·.ty), false) := by cbv

private theorem fn_agent_path : baseProg.fns "libssh2_agent_get_identity_path" =
    some Agent.sourceTU_fn_libssh2_agent_get_identity_path := by cbv
private theorem proto_agent_path : baseProg.fnProtos "libssh2_agent_get_identity_path" =
    some (Agent.sourceTU_fn_libssh2_agent_get_identity_path.retTy,
      Agent.sourceTU_fn_libssh2_agent_get_identity_path.params.map (·.ty), false) := by cbv

private theorem fn_crypto_init : baseProg.fns "ssh2_crypto_init" =
    some Openssl.sourceTU_fn_ssh2_crypto_init := by cbv
private theorem proto_crypto_init : baseProg.fnProtos "ssh2_crypto_init" =
    some (Openssl.sourceTU_fn_ssh2_crypto_init.retTy,
      Openssl.sourceTU_fn_ssh2_crypto_init.params.map (·.ty), false) := by cbv

/-! ## 2. Byte-Disjoint Multi-Atom PCM Builder for `libssh2_channel_window_write_ex` -/

private theorem of_frameHalf_chanWin {tags : TypeEnv} {m : Mem}
    {bc bo : BlockId} {oc oo : Int64} {wi w : BitVec 32}
    {blkc blko : Block}
    (hmbc : m.blocks bc = some blkc) (hloC : 0 ≤ oc.toInt) (hhiC : oc.toInt.toNat + 792 ≤ blkc.size)
    (hwi : Sem.readVal tags m bc (Int64.ofInt ((oc.toInt.toNat + 60 : Nat) : Int)) (.int .u32) = some (.int .u32 wi))
    (hw : Sem.readVal tags m bc (Int64.ofInt ((oc.toInt.toNat + 64 : Nat) : Int)) (.int .u32) = some (.int .u32 w))
    (hmbo : m.blocks bo = some blko) (hrwo : blko.perm = .rw) (hloO : 0 ≤ oo.toInt)
    (hhiO : oo.toInt.toNat + 8 ≤ blko.size) (halO : (blko.baseAddr.toNat + oo.toInt.toNat) % 8 = 0)
    (hdisj : bc ≠ bo ∨ oc.toInt + 792 ≤ oo.toInt ∨ oo.toInt + 8 ≤ oc.toInt) :
    PCMSt m
      (PointsTo tags bc (oc.toInt.toNat + 60) Frac.half (.int .u32) (.int .u32 wi) ∗
       PointsTo tags bc (oc.toInt.toNat + 64) Frac.half (.int .u32) (.int .u32 w) ∗
       PointsToAny tags bo oo.toInt.toNat (.int .u64))
      (frameHalfPCM m (writes [.ptr bo oo])) := by
  have hlim60 : oc.toInt.toNat + 60 < ptrDiffLimit := by have := blkc.sizeLt; omega
  have hlim64 : oc.toInt.toNat + 64 < ptrDiffLimit := by have := blkc.sizeLt; omega
  obtain ⟨blkc1, hmb1, _, _, _, hs1⟩ := of_frameHalf_readVal (allowed := writes [.ptr bo oo]) (ty := .int .u32) rfl hwi
  obtain ⟨blkc2, hmb2, _, _, _, hs2⟩ := of_frameHalf_readVal (allowed := writes [.ptr bo oo]) (ty := .int .u32) rfl hw
  rw [hmbc, Option.some.injEq] at hmb1 hmb2; subst hmb1 hmb2
  rw [show (Int64.ofInt ((oc.toInt.toNat + 60 : Nat) : Int)).toInt.toNat = oc.toInt.toNat + 60 by
    rw [int64_ofNat_toInt_lt hlim60]; omega] at hs1
  rw [show (Int64.ofInt ((oc.toInt.toNat + 64 : Nat) : Int)).toInt.toNat = oc.toInt.toNat + 64 by
    rw [int64_ofNat_toInt_lt hlim64]; omega] at hs2
  obtain ⟨h1, hP1, hc1F, hv1F⟩ := hs1
  obtain ⟨h2, hP2, hc2F, hv2F⟩ := hs2
  have hallO : writes [.ptr bo oo] bo := ⟨.ptr bo oo, List.Mem.head _, rfl⟩
  have hsO : PCMSt m (PointsToAny tags bo oo.toInt.toNat (.int .u64)) (frameHalfPCM m (writes [.ptr bo oo])) := by
    have hsz64 : sizeofTy tags (.int .u64) = 8 := by unfold sizeofTy sizeofAux; rfl
    have hal64 : alignofTy tags (.int .u64) = 8 := by unfold alignofTy alignofAux; rfl
    have hf := of_frameHalf_fullSlice (allowed := writes [.ptr bo oo]) hallO hmbo hhiO
    refine hf.conseq ?_
    unfold PointsToAny; rw [hsz64, hal64]
    exact pexists_intro (BlockMeta.ofBlock blko) (psep_pure_intro_left ⟨hrwo, halO, hhiO⟩ (Entails.refl _))
  obtain ⟨h3, hP3, hc3F, hv3F⟩ := hsO
  -- Extract exact support bounds of h1, h2, h3
  have h1_supp : ∀ x i q v, h1.bytes (x, i) = some (q, v) → x = bc ∧ oc.toInt.toNat + 60 ≤ i ∧ i < oc.toInt.toNat + 64 := by
    rcases hP1 with ⟨bm, bs, ha, hb, _, hop, ⟨⟨henc, _, _⟩, rfl⟩, hb1, hb2, _, hopb, rfl, hraw⟩
    intro x i q v e
    have hlen4 : bs.length = 4 := by
      unfold encodeTyped? scalarKind? encodeScalar? Mem.encodeInt at henc
      simp only [Option.bind, IntKind.bytes, IntKind.bits] at henc
      injection henc with hbs; rw [← hbs]; simp
    have hraw_eq : hb2 = Heaplet.bytesSlice bc (oc.toInt.toNat + 60) Frac.half bs := hraw
    subst hop; subst hopb; subst hraw_eq
    simp only [Heaplet.op, Heaplet.empty, Heaplet.metaOnly, Heaplet.bytesSlice, hlen4] at e
    split at e
    · next hc => omega
    · cases e
  have h2_supp : ∀ x i q v, h2.bytes (x, i) = some (q, v) → x = bc ∧ oc.toInt.toNat + 64 ≤ i ∧ i < oc.toInt.toNat + 68 := by
    rcases hP2 with ⟨bm, bs, ha, hb, _, hop, ⟨⟨henc, _, _⟩, rfl⟩, hb1, hb2, _, hopb, rfl, hraw⟩
    intro x i q v e
    have hlen4 : bs.length = 4 := by
      unfold encodeTyped? scalarKind? encodeScalar? Mem.encodeInt at henc
      simp only [Option.bind, IntKind.bytes, IntKind.bits] at henc
      injection henc with hbs; rw [← hbs]; simp
    have hraw_eq : hb2 = Heaplet.bytesSlice bc (oc.toInt.toNat + 64) Frac.half bs := hraw
    subst hop; subst hopb; subst hraw_eq
    simp only [Heaplet.op, Heaplet.empty, Heaplet.metaOnly, Heaplet.bytesSlice, hlen4] at e
    split at e
    · next hc => omega
    · cases e
  have h3_supp : ∀ x i q v, h3.bytes (x, i) = some (q, v) → x = bo ∧ oo.toInt.toNat ≤ i ∧ i < oo.toInt.toNat + 8 := by
    rcases hP3 with ⟨bm, ha, hb, _, hop, ⟨_, rfl⟩, hb1, hb2, _, hopb, rfl, bs, hu1, hu2, _, hopu, ⟨hlen, rfl⟩, hraw⟩
    intro x i q v e
    have hsz8 : sizeofTy tags (.int .u64) = 8 := by unfold sizeofTy sizeofAux; rfl
    rw [hsz8] at hlen
    have hraw_eq : hu2 = Heaplet.bytesSlice bo oo.toInt.toNat Frac.full bs := hraw
    subst hop; subst hopb; subst hopu; subst hraw_eq
    simp only [Heaplet.op, Heaplet.empty, Heaplet.metaOnly, Heaplet.bytesSlice, hlen] at e
    split at e
    · next hc => omega
    · cases e
  have h1_nd : ∀ x, h1.dealloc x = none := by
    rcases hP1 with ⟨bm, bs, ha, hb, _, hop, ⟨_, rfl⟩, hb1, hb2, _, hopb, rfl, hraw⟩
    have hraw_eq : hb2 = Heaplet.bytesSlice bc (oc.toInt.toNat + 60) Frac.half bs := hraw
    intro x; subst hop; subst hopb; subst hraw_eq; simp [Heaplet.op, Heaplet.empty, Heaplet.metaOnly, Heaplet.bytesSlice]
  have h2_nd : ∀ x, h2.dealloc x = none := by
    rcases hP2 with ⟨bm, bs, ha, hb, _, hop, ⟨_, rfl⟩, hb1, hb2, _, hopb, rfl, hraw⟩
    have hraw_eq : hb2 = Heaplet.bytesSlice bc (oc.toInt.toNat + 64) Frac.half bs := hraw
    intro x; subst hop; subst hopb; subst hraw_eq; simp [Heaplet.op, Heaplet.empty, Heaplet.metaOnly, Heaplet.bytesSlice]
  have h3_nd : ∀ x, h3.dealloc x = none := by
    rcases hP3 with ⟨bm, ha, hb, _, hop, ⟨_, rfl⟩, hb1, hb2, _, hopb, rfl, bs, hu1, hu2, _, hopu, ⟨_, rfl⟩, hraw⟩
    have hraw_eq : hu2 = Heaplet.bytesSlice bo oo.toInt.toNat Frac.full bs := hraw
    intro x; subst hop; subst hopb; subst hopu; subst hraw_eq; simp [Heaplet.op, Heaplet.empty, Heaplet.metaOnly, Heaplet.bytesSlice]
  have hv1 : Heaplet.ValidIn m h1 := ((Heaplet.ValidIn.op_iff hc1F).mp hv1F).1
  have hv2 : Heaplet.ValidIn m h2 := ((Heaplet.ValidIn.op_iff hc2F).mp hv2F).1
  have hv3 : Heaplet.ValidIn m h3 := ((Heaplet.ValidIn.op_iff hc3F).mp hv3F).1
  have hvF : Heaplet.ValidIn m (frameHalfPCM m (writes [.ptr bo oo])) := ((Heaplet.ValidIn.op_iff hc1F).mp hv1F).2
  have h1_bm : ∀ x bm, h1.blockMeta x = some bm → x = bc ∧ bm = BlockMeta.ofBlock blkc := by
    intro x bm e
    have hx : x = bc := by
      rcases hP1 with ⟨bm', bs, ha, hb, _, hop, ⟨_, rfl⟩, hb1, hb2, _, hopb, rfl, hraw⟩
      have hraw_eq : hb2 = Heaplet.bytesSlice bc (oc.toInt.toNat + 60) Frac.half bs := hraw
      subst hop; subst hopb; subst hraw_eq
      simp only [Heaplet.op, Heaplet.empty, Heaplet.metaOnly, Heaplet.bytesSlice] at e
      by_cases hxb : x = bc
      · exact hxb
      · simp [hxb] at e
    subst hx
    exact ⟨rfl, ((hv1.2.1 x bm e).2 blkc hmbc).symm⟩
  have h2_bm : ∀ x bm, h2.blockMeta x = some bm → x = bc ∧ bm = BlockMeta.ofBlock blkc := by
    intro x bm e
    have hx : x = bc := by
      rcases hP2 with ⟨bm', bs, ha, hb, _, hop, ⟨_, rfl⟩, hb1, hb2, _, hopb, rfl, hraw⟩
      have hraw_eq : hb2 = Heaplet.bytesSlice bc (oc.toInt.toNat + 64) Frac.half bs := hraw
      subst hop; subst hopb; subst hraw_eq
      simp only [Heaplet.op, Heaplet.empty, Heaplet.metaOnly, Heaplet.bytesSlice] at e
      by_cases hxb : x = bc
      · exact hxb
      · simp [hxb] at e
    subst hx
    exact ⟨rfl, ((hv2.2.1 x bm e).2 blkc hmbc).symm⟩
  have h3_bm : ∀ x bm, h3.blockMeta x = some bm → x = bo ∧ bm = BlockMeta.ofBlock blko := by
    intro x bm e
    have hx : x = bo := by
      rcases hP3 with ⟨bm', ha, hb, _, hop, ⟨_, rfl⟩, hb1, hb2, _, hopb, rfl, bs, hu1, hu2, _, hopu, ⟨_, rfl⟩, hraw⟩
      have hraw_eq : hu2 = Heaplet.bytesSlice bo oo.toInt.toNat Frac.full bs := hraw
      subst hop; subst hopb; subst hopu; subst hraw_eq
      simp only [Heaplet.op, Heaplet.empty, Heaplet.metaOnly, Heaplet.bytesSlice] at e
      by_cases hxb : x = bo
      · exact hxb
      · simp [hxb] at e
    subst hx
    exact ⟨rfl, ((hv3.2.1 x bm e).2 blko hmbo).symm⟩
  have hc23 : Heaplet.Compat h2 h3 := by
    refine ⟨?_, ?_, fun x => Or.inl (h2_nd x)⟩
    · intro ⟨x, i⟩ q1 v1 q2 v2 e1 e2
      obtain ⟨rfl, _, _⟩ := h2_supp x i q1 v1 e1
      obtain ⟨heq, _, _⟩ := h3_supp x i q2 v2 e2
      subst heq; rcases hdisj with hne | hle | hle
      · exact absurd rfl hne
      · omega
      · omega
    · intro x bm1 bm2 e1 e2
      obtain ⟨rfl, rfl⟩ := h2_bm x bm1 e1
      obtain ⟨heq, rfl⟩ := h3_bm x bm2 e2
      subst heq; rw [hmbc, Option.some.injEq] at hmbo; subst hmbo; rfl
  have hc1_23 : Heaplet.Compat h1 (Heaplet.op h2 h3) := by
    refine ⟨?_, ?_, fun x => Or.inl (h1_nd x)⟩
    · intro ⟨x, i⟩ q1 v1 q2 v2 e1 e2
      obtain ⟨rfl, _, _⟩ := h1_supp x i q1 v1 e1
      simp only [Heaplet.op] at e2
      cases eh2 : h2.bytes (x, i) with
      | some p2 =>
        obtain ⟨_, _, _⟩ := h2_supp x i p2.1 p2.2 eh2; omega
      | none =>
        rw [eh2] at e2
        obtain ⟨heq, _, _⟩ := h3_supp x i q2 v2 e2
        subst heq; rcases hdisj with hne | hle | hle
        · exact absurd rfl hne
        · omega
        · omega
    · intro x bm1 bm2 e1 e2
      obtain ⟨rfl, rfl⟩ := h1_bm x bm1 e1
      simp only [Heaplet.op] at e2
      cases eh2 : h2.blockMeta x with
      | some b2 =>
        rw [eh2, Option.some.injEq] at e2; subst e2
        exact (h2_bm x b2 eh2).2.symm
      | none =>
        rw [eh2] at e2
        obtain ⟨heq, rfl⟩ := h3_bm x bm2 e2
        subst heq; rw [hmbc, Option.some.injEq] at hmbo; subst hmbo; rfl
  have hcAll_F : Heaplet.Compat (Heaplet.op h1 (Heaplet.op h2 h3)) (frameHalfPCM m (writes [.ptr bo oo])) := by
    refine ⟨?_, ?_, fun x => Or.inl (by simp [Heaplet.op, h1_nd, h2_nd, h3_nd])⟩
    · intro p q1 v1 q2 v2 e1 e2
      simp only [Heaplet.op] at e1
      cases eh1 : h1.bytes p with
      | some p1 =>
        rw [eh1] at e1
        have hnone2 : h2.bytes p = none ∧ h3.bytes p = none := by
          constructor
          · cases eh2 : h2.bytes p with
            | none => rfl
            | some q2' =>
              exfalso; rcases p with ⟨x, i⟩
              obtain ⟨rfl, _, _⟩ := h1_supp x i p1.1 p1.2 eh1
              obtain ⟨_, _, _⟩ := h2_supp x i q2'.1 q2'.2 eh2; omega
          · cases eh3 : h3.bytes p with
            | none => rfl
            | some q3' =>
              exfalso; rcases p with ⟨x, i⟩
              obtain ⟨rfl, _, _⟩ := h1_supp x i p1.1 p1.2 eh1
              obtain ⟨heq, _, _⟩ := h3_supp x i q3'.1 q3'.2 eh3
              subst heq; rcases hdisj with hne | hle | hle
              · exact absurd rfl hne
              · omega
              · omega
        rw [hnone2.1, hnone2.2] at e1; injection e1 with hp; subst hp
        exact hc1F.1 p q1 v1 q2 v2 eh1 e2
      | none =>
        rw [eh1] at e1
        cases eh2 : h2.bytes p with
        | some p2 =>
          rw [eh2] at e1
          have hnone3 : h3.bytes p = none := by
            cases eh3 : h3.bytes p with
            | none => rfl
            | some p3 =>
              exfalso; rcases p with ⟨x, i⟩
              obtain ⟨rfl, _, _⟩ := h2_supp x i p2.1 p2.2 eh2
              obtain ⟨heq, _, _⟩ := h3_supp x i p3.1 p3.2 eh3
              subst heq; rcases hdisj with hne | hle | hle
              · exact absurd rfl hne
              · omega
              · omega
          rw [hnone3] at e1; injection e1 with hp; subst hp
          exact hc2F.1 p q1 v1 q2 v2 eh2 e2
        | none =>
          rw [eh2] at e1
          exact hc3F.1 p q1 v1 q2 v2 e1 e2
    · intro x bm1 bm2 e1 e2
      simp only [Heaplet.op] at e1
      cases eh1 : h1.blockMeta x with
      | some b1 => rw [eh1, Option.some.injEq] at e1; subst e1; exact hc1F.2.1 x b1 bm2 eh1 e2
      | none =>
        rw [eh1] at e1
        cases eh2 : h2.blockMeta x with
        | some b2 => rw [eh2, Option.some.injEq] at e1; subst e1; exact hc2F.2.1 x b2 bm2 eh2 e2
        | none => rw [eh2] at e1; exact hc3F.2.1 x bm1 bm2 e1 e2
  have hv23 : Heaplet.ValidIn m (Heaplet.op h2 h3) := (Heaplet.ValidIn.op_iff hc23).mpr ⟨hv2, hv3⟩
  have hv123 : Heaplet.ValidIn m (Heaplet.op h1 (Heaplet.op h2 h3)) := (Heaplet.ValidIn.op_iff hc1_23).mpr ⟨hv1, hv23⟩
  exact ⟨Heaplet.op h1 (Heaplet.op h2 h3),
    ⟨h1, Heaplet.op h2 h3, hc1_23, rfl, hP1, ⟨h2, h3, hc23, rfl, hP2, hP3⟩⟩,
    hcAll_F, (Heaplet.ValidIn.op_iff hcAll_F).mpr ⟨hv123, hvF⟩⟩

/-! ## 3. `SepLogic.PCM` Specs & `AutoPCM` Body Proofs -/

/-! ### 3.1 `libssh2_channel_get_exit_status` -/

private def chanExitSpec (tags : TypeEnv) : PCMFnSpec where
  paramTys := Channel.sourceTU_fn_libssh2_channel_get_exit_status.params.map (·.ty)
  retTy := Channel.sourceTU_fn_libssh2_channel_get_exit_status.retTy
  ghost := Option (BlockId × Nat) × BitVec 32
  pre := fun g args =>
    match g.1 with
    | none => ⌜args = [.null]⌝
    | some (b, o) => ⌜args = [.ptr b (Int64.ofInt (o : Int))] ∧ o + 40 < ptrDiffLimit⌝ ∗
        PointsTo tags b (o + 40) Frac.half (.int .i32) (.int .i32 g.2)
  post := fun g _ rv =>
    match g.1 with
    | none => ⌜rv = .int .i32 0⌝
    | some (b, o) => ⌜rv = .int .i32 g.2⌝ ∗
        PointsTo tags b (o + 40) Frac.half (.int .i32) (.int .i32 g.2)

private theorem chan_exit_body {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (_hfl : fieldLayout? prog.tags (.structTy "_LIBSSH2_CHANNEL") "exit_status" = some (40, .int .i32)) :
    PCMBodyValid prog cfg ext n "libssh2_channel_get_exit_status"
      Channel.sourceTU_fn_libssh2_channel_get_exit_status (chanExitSpec prog.tags) := by
  pcm_enter
  rcases _g with ⟨none | ⟨b, o⟩, v⟩
  · have ⟨heq, _hSt⟩ := (_hSt.conseq (psep_comm _ _).mp).elim_pure_left
    injection heq with h1; subst h1
    pcm_steps; cases _hptr
  · have ⟨⟨heq, _hlim⟩, _hSt⟩ := _hSt.elim_pure_sep_right
    injection heq with h1; subst h1
    refine WP.of_det rfl (wp_if_not_ptr_skip rfl rfl rfl (_hSt.conseq (psep_assoc _ _ _).mp) ?_)
    pcm_steps

/-! ### 3.2 `libssh2_channel_has_exit_status` -/

private def chanHasExitSpec (tags : TypeEnv) : PCMFnSpec where
  paramTys := Channel.sourceTU_fn_libssh2_channel_has_exit_status.params.map (·.ty)
  retTy := Channel.sourceTU_fn_libssh2_channel_has_exit_status.retTy
  ghost := Option (BlockId × Nat) × BitVec 32
  pre := fun g args =>
    match g.1 with
    | none => ⌜args = [.null]⌝
    | some (b, o) => ⌜args = [.ptr b (Int64.ofInt (o : Int))] ∧ o + 44 < ptrDiffLimit⌝ ∗
        PointsTo tags b (o + 44) Frac.half (.int .i32) (.int .i32 g.2)
  post := fun g _ rv =>
    match g.1 with
    | none => ⌜rv = .int .i32 0⌝
    | some (b, o) => ⌜rv = .int .i32 g.2⌝ ∗
        PointsTo tags b (o + 44) Frac.half (.int .i32) (.int .i32 g.2)

private theorem chan_has_exit_body {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (_hfl : fieldLayout? prog.tags (.structTy "_LIBSSH2_CHANNEL") "exit_status_received" = some (44, .int .i32)) :
    PCMBodyValid prog cfg ext n "libssh2_channel_has_exit_status"
      Channel.sourceTU_fn_libssh2_channel_has_exit_status (chanHasExitSpec prog.tags) := by
  pcm_enter
  rcases _g with ⟨none | ⟨b, o⟩, v⟩
  · have ⟨heq, _hSt⟩ := (_hSt.conseq (psep_comm _ _).mp).elim_pure_left
    injection heq with h1; subst h1
    pcm_steps; cases _hptr
  · have ⟨⟨heq, _hlim⟩, _hSt⟩ := _hSt.elim_pure_sep_right
    injection heq with h1; subst h1
    refine WP.of_det rfl (wp_if_not_ptr_skip rfl rfl rfl (_hSt.conseq (psep_assoc _ _ _).mp) ?_)
    pcm_steps

/-! ### 3.3 `libssh2_channel_window_write_ex` -/

private abbrev u32Ty : CTy := .typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))
private abbrev u64Ty : CTy := .typedef "libssh2_uint64_t" (.typedef "unsigned long long" (.int .u64))
private abbrev chanPtrTy : CTy := .ptr (.typedef "LIBSSH2_CHANNEL" (.structTy "_LIBSSH2_CHANNEL"))

private def chanWinWriteSpec (tags : TypeEnv) : PCMFnSpec where
  paramTys := Channel.sourceTU_fn_libssh2_channel_window_write_ex.params.map (·.ty)
  retTy := Channel.sourceTU_fn_libssh2_channel_window_write_ex.retTy
  ghost := Option (BlockId × Nat) × Option (BlockId × Nat) × BitVec 32 × BitVec 32 × Val
  pre := fun g args =>
    let (ch?, out?, wi, w, outRaw) := g
    match ch? with
    | none => ⌜args = [.null, outRaw]⌝
    | some (bc, oc) =>
      match out? with
      | none =>
        ⌜args = [.ptr bc (Int64.ofInt (oc : Int)), .null] ∧ oc + 64 < ptrDiffLimit⌝ ∗
        PointsTo tags bc (oc + 56 + 8) Frac.half u32Ty (.int .u32 w)
      | some (bo, oo) =>
        ⌜args = [.ptr bc (Int64.ofInt (oc : Int)), .ptr bo (Int64.ofInt (oo : Int))] ∧
          oc + 64 < ptrDiffLimit ∧ oo < ptrDiffLimit⌝ ∗
        PointsTo tags bc (oc + 56 + 4) Frac.half u32Ty (.int .u32 wi) ∗
        PointsTo tags bc (oc + 56 + 8) Frac.half u32Ty (.int .u32 w) ∗
        PointsToAny tags bo oo (.int .u64)
  post := fun g _ rv =>
    let (ch?, out?, wi, w, _) := g
    match ch? with
    | none => ⌜rv = .int .u64 0⌝
    | some (bc, oc) =>
      match out? with
      | none =>
        ⌜rv = .int .u64 (BitVec.ofInt 64 (w.toNat : Int))⌝ ∗
        PointsTo tags bc (oc + 56 + 8) Frac.half u32Ty (.int .u32 w)
      | some (bo, oo) =>
        ⌜rv = .int .u64 (BitVec.ofInt 64 (w.toNat : Int))⌝ ∗
        PointsTo tags bc (oc + 56 + 4) Frac.half u32Ty (.int .u32 wi) ∗
        PointsTo tags bc (oc + 56 + 8) Frac.half u32Ty (.int .u32 w) ∗
        PointsToRW tags bo oo (.int .u64) (.int .u64 (BitVec.ofInt 64 (wi.toNat : Int)))

private theorem chan_win_write_body {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (_hflLocal : fieldLayout? prog.tags (.structTy "_LIBSSH2_CHANNEL") "local" = some (56, .structTy "channel_data"))
    (_hflInit : fieldLayout? prog.tags (.structTy "channel_data") "window_size_initial" = some (4, u32Ty))
    (_hflSize : fieldLayout? prog.tags (.structTy "channel_data") "window_size" = some (8, u32Ty)) :
    PCMBodyValid prog cfg ext n "libssh2_channel_window_write_ex"
      Channel.sourceTU_fn_libssh2_channel_window_write_ex (chanWinWriteSpec prog.tags) := by
  pcm_enter
  rename_i bCh _hcan0
  rcases _g with ⟨none | ⟨bc, oc⟩, none | ⟨bo, oo⟩, wi, w, outRaw⟩
  · have ⟨heq, _hSt⟩ := (_hSt.conseq (psep_comm _ _).mp).elim_pure_left
    injection heq with h1 h2; injection h2 with h2'; subst h1 h2'
    refine WP.of_det rfl (wp_if_not_ptr_take rfl rfl rfl (_hSt.conseq (psep_assoc _ _ _).mp) ?_)
    pcm_steps
  · have ⟨heq, _hSt⟩ := (_hSt.conseq (psep_comm _ _).mp).elim_pure_left
    injection heq with h1 h2; injection h2 with h2'; subst h1 h2'
    refine WP.of_det rfl (wp_if_not_ptr_take rfl rfl rfl (_hSt.conseq (psep_assoc _ _ _).mp) ?_)
    pcm_steps
  · have ⟨⟨heq, _hlim⟩, _hSt⟩ := _hSt.elim_pure_sep_right
    injection heq with h1 h2; injection h2 with h2'; subst h1 h2'
    refine WP.of_det rfl (wp_if_not_ptr_skip rfl rfl rfl (_hSt.conseq (psep_assoc _ _ _).mp) ?_)
    refine WP.of_det rfl (wp_if_ptr_skip rfl rfl rfl
      (_hSt.conseq ((psep_assoc _ _ _).mp.trans ((psep_comm _ _).mp.trans ((psep_assoc _ _ _).mp.trans (psep_assoc _ _ _).mp)))) ?_)
    pcm_steps
    have _hStW : PCMSt _m (PointsTo prog.tags bc (oc + 56 + 8) Frac.half u32Ty (.int .u32 w) ∗
        (StackSlot prog.tags bCh (.ptr (.typedef "LIBSSH2_CHANNEL" (.structTy "_LIBSSH2_CHANNEL"))) (.ptr bc (Int64.ofInt (oc : Int))) ∗
         StackSlot prog.tags _b (.ptr (.int .u64)) .null ∗ pemp)) _F := by
      rw [show oc + 56 + 8 = oc + 64 by omega]; exact _hSt.conseq (by pcm_cancel)
    refine wp_member_read_pointsTo _hflSize (by omega) rfl rfl rfl _hStW fun _ => ?_
    pcm_steps
  · have ⟨⟨heq, _hlimC, _hlimO⟩, _hSt⟩ := _hSt.elim_pure_sep_right
    injection heq with h1 h2; injection h2 with h2'; subst h1 h2'
    refine WP.of_det rfl (wp_if_not_ptr_skip rfl rfl rfl (_hSt.conseq (psep_assoc _ _ _).mp) ?_)
    refine WP.of_det rfl (wp_if_ptr_take rfl rfl rfl
      (_hSt.conseq ((psep_assoc _ _ _).mp.trans ((psep_comm _ _).mp.trans ((psep_assoc _ _ _).mp.trans (psep_assoc _ _ _).mp)))) ?_)
    pcm_steps
    have _hStI : PCMSt _m (PointsTo prog.tags bc (oc + 56 + 4) Frac.half u32Ty (.int .u32 wi) ∗
        (StackSlot prog.tags bCh (.ptr (.typedef "LIBSSH2_CHANNEL" (.structTy "_LIBSSH2_CHANNEL"))) (.ptr bc (Int64.ofInt (oc : Int))) ∗
         StackSlot prog.tags _b (.ptr (.int .u64)) (.ptr bo (Int64.ofInt (oo : Int))) ∗
         PointsTo prog.tags bc (oc + 64) Frac.half u32Ty (.int .u32 w) ∗
         PointsToAny prog.tags bo oo (.int .u64))) _F := by
      rw [show oc + 56 + 4 = oc + 60 by omega]; exact _hSt.conseq (by pcm_cancel)
    refine wp_member_read_pointsTo _hflInit (by omega) rfl rfl rfl _hStI fun _ => ?_
    pcm_steps
    have _hStW := _hSt.conseq (Q := PointsTo prog.tags bc (oc + 56 + 8) Frac.half u32Ty (.int .u32 w) ∗
        (StackSlot prog.tags bCh (.ptr (.typedef "LIBSSH2_CHANNEL" (.structTy "_LIBSSH2_CHANNEL"))) (.ptr bc (Int64.ofInt (oc : Int))) ∗
         StackSlot prog.tags _b (.ptr (.int .u64)) (.ptr bo (Int64.ofInt (oo : Int))) ∗
         PointsTo prog.tags bc (oc + 60) Frac.half u32Ty (.int .u32 wi) ∗
         PointsToRW prog.tags bo oo (.int .u64) (.int .u64 (BitVec.ofInt 64 (wi.toNat : Int)))))
      (by rw [show oc + 56 + 8 = oc + 64 by omega]; pcm_cancel)
    refine wp_member_read_pointsTo _hflSize (by omega) rfl rfl rfl _hStW fun _ => ?_
    pcm_steps

/-! ### 3.4 `libssh2_sftp_tell` & 3.5 `libssh2_sftp_tell64` -/

private def sftpTellSpec (tags : TypeEnv) : PCMFnSpec where
  paramTys := Sftp.sourceTU_fn_libssh2_sftp_tell.params.map (·.ty)
  retTy := Sftp.sourceTU_fn_libssh2_sftp_tell.retTy
  ghost := Option (BlockId × Nat) × BitVec 64
  pre := fun g args =>
    match g.1 with
    | none => ⌜args = [.null]⌝
    | some (b, o) => ⌜args = [.ptr b (Int64.ofInt (o : Int))] ∧ o + 4144 < ptrDiffLimit⌝ ∗
        PointsTo tags b (o + 4144) Frac.half u64Ty (.int .u64 g.2)
  post := fun g _ rv =>
    match g.1 with
    | none => ⌜rv = .int .u64 0⌝
    | some (b, o) => ⌜rv = .int .u64 g.2⌝ ∗
        PointsTo tags b (o + 4144) Frac.half u64Ty (.int .u64 g.2)

private theorem sftp_tell_body {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (_hflU : fieldLayout? prog.tags (.structTy "_LIBSSH2_SFTP_HANDLE") "u" = some (4144, .unionTy "ssh2_sftp_handle_data"))
    (_hflF : fieldLayout? prog.tags (.unionTy "ssh2_sftp_handle_data") "file" = some (0, .structTy "ssh2_sftp_handle_file_data"))
    (_hflO : fieldLayout? prog.tags (.structTy "ssh2_sftp_handle_file_data") "offset" = some (0, u64Ty)) :
    PCMBodyValid prog cfg ext n "libssh2_sftp_tell"
      Sftp.sourceTU_fn_libssh2_sftp_tell (sftpTellSpec prog.tags) := by
  pcm_enter
  rcases _g with ⟨none | ⟨b, o⟩, v⟩
  · have ⟨heq, _hSt⟩ := (_hSt.conseq (psep_comm _ _).mp).elim_pure_left
    injection heq with h1; subst h1
    pcm_steps; cases _hptr
  · have ⟨⟨heq, _hlim⟩, _hSt⟩ := _hSt.elim_pure_sep_right
    injection heq with h1; subst h1
    refine WP.of_det rfl (wp_if_not_ptr_skip rfl rfl rfl (_hSt.conseq (psep_assoc _ _ _).mp) ?_)
    pcm_steps
    refine wp_member_lval _hflF _hlim ?_
    have _hStO : PCMSt _m (PointsTo prog.tags b (o + 4144 + 0 + 0) Frac.half u64Ty (.int .u64 v) ∗
        (StackSlot prog.tags _b (.ptr (.typedef "LIBSSH2_SFTP_HANDLE" (.structTy "_LIBSSH2_SFTP_HANDLE"))) (.ptr b (Int64.ofInt (o : Int))) ∗ pemp)) _F := by
      rw [Nat.add_zero, Nat.add_zero]; exact _hSt.conseq (by pcm_cancel)
    refine wp_member_read_pointsTo _hflO (by omega) rfl rfl rfl _hStO fun _ => ?_
    pcm_steps

private def sftpTell64Spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := Sftp.sourceTU_fn_libssh2_sftp_tell64.params.map (·.ty)
  retTy := Sftp.sourceTU_fn_libssh2_sftp_tell64.retTy
  ghost := Option (BlockId × Nat) × BitVec 64
  pre := fun g args =>
    match g.1 with
    | none => ⌜args = [.null]⌝
    | some (b, o) => ⌜args = [.ptr b (Int64.ofInt (o : Int))] ∧ o + 4144 < ptrDiffLimit⌝ ∗
        PointsTo tags b (o + 4144) Frac.half u64Ty (.int .u64 g.2)
  post := fun g _ rv =>
    match g.1 with
    | none => ⌜rv = .int .u64 0⌝
    | some (b, o) => ⌜rv = .int .u64 g.2⌝ ∗
        PointsTo tags b (o + 4144) Frac.half u64Ty (.int .u64 g.2)

private theorem sftp_tell64_body {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (_hflU : fieldLayout? prog.tags (.structTy "_LIBSSH2_SFTP_HANDLE") "u" = some (4144, .unionTy "ssh2_sftp_handle_data"))
    (_hflF : fieldLayout? prog.tags (.unionTy "ssh2_sftp_handle_data") "file" = some (0, .structTy "ssh2_sftp_handle_file_data"))
    (_hflO : fieldLayout? prog.tags (.structTy "ssh2_sftp_handle_file_data") "offset" = some (0, u64Ty)) :
    PCMBodyValid prog cfg ext n "libssh2_sftp_tell64"
      Sftp.sourceTU_fn_libssh2_sftp_tell64 (sftpTell64Spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨none | ⟨b, o⟩, v⟩
  · have ⟨heq, _hSt⟩ := (_hSt.conseq (psep_comm _ _).mp).elim_pure_left
    injection heq with h1; subst h1
    pcm_steps; cases _hptr
  · have ⟨⟨heq, _hlim⟩, _hSt⟩ := _hSt.elim_pure_sep_right
    injection heq with h1; subst h1
    refine WP.of_det rfl (wp_if_not_ptr_skip rfl rfl rfl (_hSt.conseq (psep_assoc _ _ _).mp) ?_)
    pcm_steps
    refine wp_member_lval _hflF _hlim ?_
    have _hStO : PCMSt _m (PointsTo prog.tags b (o + 4144 + 0 + 0) Frac.half u64Ty (.int .u64 v) ∗
        (StackSlot prog.tags _b (.ptr (.typedef "LIBSSH2_SFTP_HANDLE" (.structTy "_LIBSSH2_SFTP_HANDLE"))) (.ptr b (Int64.ofInt (o : Int))) ∗ pemp)) _F := by
      rw [Nat.add_zero, Nat.add_zero]; exact _hSt.conseq (by pcm_cancel)
    refine wp_member_read_pointsTo _hflO (by omega) rfl rfl rfl _hStO fun _ => ?_
    pcm_steps

/-! ### 3.6 `libssh2_sftp_last_error` -/

private def sftpLastErrSpec (tags : TypeEnv) : PCMFnSpec where
  paramTys := Sftp.sourceTU_fn_libssh2_sftp_last_error.params.map (·.ty)
  retTy := Sftp.sourceTU_fn_libssh2_sftp_last_error.retTy
  ghost := Option (BlockId × Nat) × BitVec 32
  pre := fun g args =>
    match g.1 with
    | none => ⌜args = [.null]⌝
    | some (b, o) => ⌜args = [.ptr b (Int64.ofInt (o : Int))] ∧ o + 72 < ptrDiffLimit⌝ ∗
        PointsTo tags b (o + 72) Frac.half u32Ty (.int .u32 g.2)
  post := fun g _ rv =>
    match g.1 with
    | none => ⌜rv = .int .u64 0⌝
    | some (b, o) => ⌜rv = .int .u64 (BitVec.ofInt 64 (g.2.toNat : Int))⌝ ∗
        PointsTo tags b (o + 72) Frac.half u32Ty (.int .u32 g.2)

private theorem sftp_last_err_body {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (_hfl : fieldLayout? prog.tags (.structTy "_LIBSSH2_SFTP") "last_errno" = some (72, u32Ty)) :
    PCMBodyValid prog cfg ext n "libssh2_sftp_last_error"
      Sftp.sourceTU_fn_libssh2_sftp_last_error (sftpLastErrSpec prog.tags) := by
  pcm_enter
  rcases _g with ⟨none | ⟨b, o⟩, v⟩
  · have ⟨heq, _hSt⟩ := (_hSt.conseq (psep_comm _ _).mp).elim_pure_left
    injection heq with h1; subst h1
    pcm_steps; cases _hptr
  · have ⟨⟨heq, _hlim⟩, _hSt⟩ := _hSt.elim_pure_sep_right
    injection heq with h1; subst h1
    refine WP.of_det rfl (wp_if_not_ptr_skip rfl rfl rfl (_hSt.conseq (psep_assoc _ _ _).mp) ?_)
    pcm_steps

/-! ### 3.7 `libssh2_sftp_get_channel` -/

private def sftpGetChanSpec (tags : TypeEnv) : PCMFnSpec where
  paramTys := Sftp.sourceTU_fn_libssh2_sftp_get_channel.params.map (·.ty)
  retTy := Sftp.sourceTU_fn_libssh2_sftp_get_channel.retTy
  ghost := Option (BlockId × Nat) × Val
  pre := fun g args =>
    match g.1 with
    | none => ⌜args = [.null]⌝
    | some (b, o) => ⌜args = [.ptr b (Int64.ofInt (o : Int))] ∧ o < ptrDiffLimit⌝ ∗
        PointsTo tags b o Frac.half chanPtrTy g.2
  post := fun g _ rv =>
    match g.1 with
    | none => ⌜rv = .null⌝
    | some (b, o) => ⌜rv = g.2⌝ ∗
        PointsTo tags b o Frac.half chanPtrTy g.2

private theorem sftp_get_chan_body {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (_hfl : fieldLayout? prog.tags (.structTy "_LIBSSH2_SFTP") "channel" = some (0, chanPtrTy)) :
    PCMBodyValid prog cfg ext n "libssh2_sftp_get_channel"
      Sftp.sourceTU_fn_libssh2_sftp_get_channel (sftpGetChanSpec prog.tags) := by
  pcm_enter
  rcases _g with ⟨none | ⟨b, o⟩, v⟩
  · have ⟨heq, _hSt⟩ := (_hSt.conseq (psep_comm _ _).mp).elim_pure_left
    injection heq with h1; subst h1
    pcm_steps; cases _hptr
  · have ⟨⟨heq, _hlim⟩, _hSt⟩ := _hSt.elim_pure_sep_right
    injection heq with h1; subst h1
    refine WP.of_det rfl (wp_if_not_ptr_skip rfl rfl rfl (_hSt.conseq (psep_assoc _ _ _).mp) ?_)
    pcm_steps

/-! ### 3.8 `libssh2_userauth_authenticated` -/

private def userauthAuthSpec (tags : TypeEnv) : PCMFnSpec where
  paramTys := Userauth.sourceTU_fn_libssh2_userauth_authenticated.params.map (·.ty)
  retTy := Userauth.sourceTU_fn_libssh2_userauth_authenticated.retTy
  ghost := Option (BlockId × Nat) × BitVec 32
  pre := fun g args =>
    match g.1 with
    | none => ⌜args = [.null]⌝
    | some (b, o) => ⌜args = [.ptr b (Int64.ofInt (o : Int))] ∧ o + 128 < ptrDiffLimit⌝ ∗
        PointsTo tags b (o + 128) Frac.half (.int .i32) (.int .i32 g.2)
  post := fun g _ rv =>
    match g.1 with
    | none => ⌜rv = .int .i32 0⌝
    | some (b, o) => ⌜rv = .int .i32 (if (g.2 &&& 8#32) != 0 then 1 else 0)⌝ ∗
        PointsTo tags b (o + 128) Frac.half (.int .i32) (.int .i32 g.2)

private theorem userauth_auth_body {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (_hfl : fieldLayout? prog.tags (.structTy "_LIBSSH2_SESSION") "state" = some (128, .int .i32)) :
    PCMBodyValid prog cfg ext n "libssh2_userauth_authenticated"
      Userauth.sourceTU_fn_libssh2_userauth_authenticated (userauthAuthSpec prog.tags) := by
  pcm_enter
  rcases _g with ⟨none | ⟨b, o⟩, v⟩
  · have ⟨heq, _hSt⟩ := (_hSt.conseq (psep_comm _ _).mp).elim_pure_left
    injection heq with h1; subst h1
    pcm_steps; cases _hptr
  · have ⟨⟨heq, _hlim⟩, _hSt⟩ := _hSt.elim_pure_sep_right
    injection heq with h1; subst h1
    refine WP.of_det rfl (wp_if_not_ptr_skip rfl rfl rfl (_hSt.conseq (psep_assoc _ _ _).mp) ?_)
    refine WP.of_det rfl (WP.of_det rfl (WP.of_exprPure rfl (WP.of_exprPure rfl (WP.of_exprPure rfl (WP.of_exprPure rfl ?_)))))
    refine WP.read_var_stackSlot (mods := []) rfl rfl rfl rfl (_hSt.conseq (psep_assoc _ _ _).mp) fun _ => ?_
    have _hStPt : PCMSt _m (PointsTo prog.tags b (o + 128) Frac.half (.int .i32) (.int .i32 v) ∗
        (StackSlot prog.tags _b (.ptr (.typedef "LIBSSH2_SESSION" (.structTy "_LIBSSH2_SESSION")))
          (.ptr b (Int64.ofInt (o : Int))) ∗ pemp)) _F :=
      _hSt.conseq (by pcm_cancel)
    refine WP.arrow_read_pointsTo rfl _hfl (by omega) rfl rfl rfl _hStPt fun _ => ?_
    refine WP.of_exprPure rfl (WP.of_exprPure rfl ?_)
    have hand : applyBinary cfg prog.tags _m .bitAnd (.int .i32 v) (CTy.int .i32).decay (ofIntCast .i32 8) (.int .i32) =
        some (.int .i32 (v &&& 8#32), .int .i32) := by
      unfold applyBinary evalIntBinary
      have hua : IntKind.i32.usualArith .i32 = .i32 := rfl
      have hs32 : IntKind.i32.signed = true := rfl
      simp only [CTy.decay, CTy.isPtr, CTy.unqual, Bool.or_self, Bool.false_eq_true, ↓reduceIte,
        ofIntCast, valAsInt?, hua, hs32, bind, Option.bind, pure, Pure.pure, Option.some.injEq]
      change (Val.int .i32 (BitVec.ofInt 32 v.toInt &&& BitVec.ofInt 32 (BitVec.ofInt 32 8).toInt), CTy.int .i32) = _
      have h1 : BitVec.ofInt 32 v.toInt = v := BitVec.ofInt_toInt
      rw [h1]; rfl
    refine WP.of_exprPure (es' := .ret (.rval (.int .i32 (v &&& 8#32)) (.int .i32)) [.condF (.lit 1 .i32) (.lit 0 .i32)])
      (m' := _m) (mods' := []) (by simp [stepExprPure, hand]) ?_
    by_cases hv8 : v &&& 8#32 = 0#32
    · rw [hv8]
      refine WP.of_exprPure (es' := .eval .rval (.lit 0 .i32) []) (m' := _m) (mods' := [])
        (by unfold stepExprPure; simp [isTruthy]) ?_
      refine WP.of_exprPure rfl ?_
      refine WP.return_val_pcm rfl rfl (Common.castVal_int_self (k := .i32) rfl) rfl
        (PCMSt.free_stackSlot (_hSt.conseq (psep_assoc _ _ _).mp)) fun hfr =>
        hk _ _ _ (hfr.conseq (psep_pure_intro_left (by simp [hv8]) (psep_emp_left _).mp)) trivial
    · have hne0 : (v &&& 8#32).toNat ≠ 0 := fun h0 => hv8 (BitVec.eq_of_toNat_eq (by simpa using h0))
      refine WP.of_exprPure (es' := .eval .rval (.lit 1 .i32) []) (m' := _m) (mods' := [])
        (by unfold stepExprPure; simp [isTruthy]; exact hne0) ?_
      refine WP.of_exprPure rfl ?_
      refine WP.return_val_pcm rfl rfl (Common.castVal_int_self (k := .i32) rfl) rfl
        (PCMSt.free_stackSlot (_hSt.conseq (psep_assoc _ _ _).mp)) fun hfr =>
        hk _ _ _ (hfr.conseq (psep_pure_intro_left (by simp [hv8]) (psep_emp_left _).mp)) trivial

/-! ### 3.9 `libssh2_agent_get_identity_path` -/

private def agentPathSpec (tags : TypeEnv) : PCMFnSpec where
  paramTys := Agent.sourceTU_fn_libssh2_agent_get_identity_path.params.map (·.ty)
  retTy := Agent.sourceTU_fn_libssh2_agent_get_identity_path.retTy
  ghost := Option (BlockId × Nat) × Val
  pre := fun g args =>
    match g.1 with
    | none => ⌜args = [.null]⌝
    | some (b, o) => ⌜args = [.ptr b (Int64.ofInt (o : Int))] ∧ o + 96 < ptrDiffLimit⌝ ∗
        PointsTo tags b (o + 96) Frac.half (.ptr (.int .i8)) g.2
  post := fun g _ rv =>
    match g.1 with
    | none => ⌜rv = .null⌝
    | some (b, o) => ⌜rv = g.2⌝ ∗
        PointsTo tags b (o + 96) Frac.half (.ptr (.int .i8)) g.2

private theorem agent_path_body {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (_hfl : fieldLayout? prog.tags (.structTy "_LIBSSH2_AGENT") "identity_agent_path" = some (96, .ptr (.int .i8))) :
    PCMBodyValid prog cfg ext n "libssh2_agent_get_identity_path"
      Agent.sourceTU_fn_libssh2_agent_get_identity_path (agentPathSpec prog.tags) := by
  pcm_enter
  rcases _g with ⟨none | ⟨b, o⟩, v⟩
  · have ⟨heq, _hSt⟩ := (_hSt.conseq (psep_comm _ _).mp).elim_pure_left
    injection heq with h1; subst h1
    pcm_steps; cases _hptr
  · have ⟨⟨heq, _hlim⟩, _hSt⟩ := _hSt.elim_pure_sep_right
    injection heq with h1; subst h1
    refine WP.of_det rfl (wp_if_not_ptr_skip rfl rfl rfl (_hSt.conseq (psep_assoc _ _ _).mp) ?_)
    pcm_steps

/-! ### 3.10 `ssh2_crypto_init` -/

private def cryptoInitSpec : PCMFnSpec where
  paramTys := Openssl.sourceTU_fn_ssh2_crypto_init.params.map (·.ty)
  retTy := Openssl.sourceTU_fn_ssh2_crypto_init.retTy
  ghost := Unit
  pre := fun _ args => ⌜args = []⌝
  post := fun _ _ _ => pemp

private theorem crypto_init_body {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "ssh2_crypto_init"
      Openssl.sourceTU_fn_ssh2_crypto_init cryptoInitSpec := by
  pcm_enter
  have ⟨_, _hSt⟩ := (_hSt.conseq (psep_comm _ _).mp).elim_pure_left
  pcm_steps

/-! ## 4. Public Contract Discharge for All 10 Functions -/

private theorem readU64_of_pointsToRW {tags : TypeEnv} {m : Mem} {b : BlockId} {off : Int64}
    {v : BitVec 64} {R : PProp} {F : Heaplet}
    (hlo : 0 ≤ off.toInt)
    (hs : PCMSt m (PointsToRW tags b off.toInt.toNat (.int .u64) (.int .u64 v) ∗ R) F) :
    readU64? m (.ptr b off) = some v.toNat := by
  have hr := PCMSt.readPointsToRW (lty := .int .u64) rfl hs
  rw [int64_ofInt_toInt_toNat hlo] at hr
  have hrEmpty : Sem.readVal [] m b off (.int .u64) = some (.int .u64 v) := by
    unfold Sem.readVal at hr ⊢; exact hr
  unfold readU64?
  simp only [hrEmpty, bind, Option.bind]; rfl

theorem channel_sftp_contracts {prog : Prog} {env : Env} {m0 : Mem} {os0 : OSState}
    (htags : prog.tags = baseProg.tags)
    (hfns : prog.fns = baseProg.fns)
    (hprotos : prog.fnProtos = baseProg.fnProtos) :
    ∀ c ∈ Channel.sourceTUContracts ++ Sftp.sourceTUContracts ++
          Userauth.sourceTUContracts ++ Agent.sourceTUContracts ++ Openssl.sourceTUContracts,
      ContractProved prog env m0 os0 c := by
  intro c hc m os args kept hlen htyped hpre
  change c ∈ [Channel.libssh2_channel_get_exit_status_contract,
    Channel.libssh2_channel_has_exit_status_contract,
    Channel.libssh2_channel_window_write_ex_contract,
    Sftp.libssh2_sftp_tell_contract,
    Sftp.libssh2_sftp_tell64_contract,
    Sftp.libssh2_sftp_last_error_contract,
    Sftp.libssh2_sftp_get_channel_contract,
    Userauth.libssh2_userauth_authenticated_contract,
    Agent.libssh2_agent_get_identity_path_contract,
    Openssl.ssh2_crypto_init_contract] at hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · -- 1. libssh2_channel_get_exit_status
    change args.length = 1 at hlen
    obtain ⟨p, rfl⟩ : ∃ p, args = [p] := by
      cases args with | nil => simp at hlen | cons a tl => cases tl with | nil => exact ⟨a, rfl⟩ | cons _ _ => simp at hlen
    have hfl : fieldLayout? prog.tags (.structTy "_LIBSSH2_CHANNEL") "exit_status" = some (40, .int .i32) := by
      rw [htags]; exact fl_channel_exit_status
    have hmp : memberPath? prog.tags (.structTy "_LIBSSH2_CHANNEL") ["exit_status"] = some (40, .int .i32) := by
      simp [memberPath?, hfl]
    have hvalid : ∀ n, PCMFnValid prog strict emptyExt n "libssh2_channel_get_exit_status" (chanExitSpec prog.tags) :=
      PCMBodyValid.to_fnValid (by rw [hfns]; exact fn_chan_exit) ⟨rfl, rfl, rfl⟩ (fun _ => chan_exit_body hfl)
    rcases hpre with rfl | hobj
    · have hprePCM : PCMSt m ((chanExitSpec prog.tags).pre (none, 0) [.null]) (frameHalfPCM m (fun _ => False)) :=
        (of_frameHalf_emp m _).conseq (psep_pure_intro_left rfl (Entails.refl _) |>.trans (psep_emp_right _).mp)
      obtain ⟨s0, hcs, hterm, hpost⟩ := exec_pcm_nonvoid (ok := fun _ => false)
        (by rw [hfns]; exact fn_chan_exit) (by rw [hprotos]; exact proto_chan_exit) rfl rfl rfl rfl
        hvalid (by decide) (fun _ _ => rfl) (fun _ h => by cases h) (fun _ h => by cases h)
        (fun _ h => by cases h) (coerceCallArgs_of_argsOk (by decide) hlen htyped) hprePCM trivial
        (fun rv _ _ hp _ => by obtain ⟨rfl, _⟩ := (hp.conseq (psep_emp_right _).mpr).elim_pure_left; exact ⟨_, rfl, rfl⟩)
      refine ⟨s0, hcs, hterm.1, hterm, fun rv m' os' hstar => ?_⟩
      obtain ⟨hp, _, hfr⟩ := hpost rv m' os' hstar
      obtain ⟨rfl, _⟩ := (hp.conseq (psep_emp_right _).mpr).elim_pure_left
      exact ⟨⟨0, rfl⟩, Or.inl ⟨rfl, rfl⟩, hfr, globalsKept_of_frame_empty kept hfr⟩
    · obtain ⟨b, off, blk, rfl, hmb, hin, hal, hall⟩ := hobj
      obtain ⟨v, _, _, hlo, hlim, hrp, _, hsF⟩ := of_structObj_field (allowed := fun _ => False)
        ⟨b, off, blk, rfl, hmb, hin, hal, hall⟩ hmp rfl (by rw [htags, sz_channel]; decide)
      obtain ⟨bv, rfl⟩ := val_int_of_canon (PointsTo_canon (sk := .int .i32) rfl (hsF.conseq (psep_emp_right _).mpr))
      have hprePCM : PCMSt m ((chanExitSpec prog.tags).pre (some (b, off.toInt.toNat), bv) [.ptr b off])
          (frameHalfPCM m (fun _ => False)) := by
        refine hsF.conseq (psep_pure_intro_left ⟨?_, hlim⟩ (Entails.refl _))
        rw [int64_ofInt_toInt_toNat hlo]
      obtain ⟨s0, hcs, hterm, hpost⟩ := exec_pcm_nonvoid (ok := fun _ => false)
        (by rw [hfns]; exact fn_chan_exit) (by rw [hprotos]; exact proto_chan_exit) rfl rfl rfl rfl
        hvalid (by decide) (fun _ _ => rfl) (fun _ h => by cases h) (fun _ h => by cases h)
        (fun _ h => by cases h) (coerceCallArgs_of_argsOk (by decide) hlen htyped) hprePCM trivial
        (fun rv _ _ hp _ => by obtain ⟨rfl, _⟩ := hp.elim_pure_left; exact ⟨_, castVal_int_self rfl, rfl⟩)
      refine ⟨s0, hcs, hterm.1, hterm, fun rv m' os' hstar => ?_⟩
      obtain ⟨hp, _, hfr⟩ := hpost rv m' os' hstar
      obtain ⟨rfl, _⟩ := hp.elim_pure_left
      exact ⟨⟨bv, rfl⟩, Or.inr ⟨(by intro h; cases h), readPath_of_frame_empty hrp hfr⟩, hfr,
        globalsKept_of_frame_empty kept hfr⟩
  · -- 2. libssh2_channel_has_exit_status
    change args.length = 1 at hlen
    obtain ⟨p, rfl⟩ : ∃ p, args = [p] := by
      cases args with | nil => simp at hlen | cons a tl => cases tl with | nil => exact ⟨a, rfl⟩ | cons _ _ => simp at hlen
    have hfl : fieldLayout? prog.tags (.structTy "_LIBSSH2_CHANNEL") "exit_status_received" = some (44, .int .i32) := by
      rw [htags]; exact fl_channel_exit_status_received
    have hmp : memberPath? prog.tags (.structTy "_LIBSSH2_CHANNEL") ["exit_status_received"] = some (44, .int .i32) := by
      simp [memberPath?, hfl]
    have hvalid : ∀ n, PCMFnValid prog strict emptyExt n "libssh2_channel_has_exit_status" (chanHasExitSpec prog.tags) :=
      PCMBodyValid.to_fnValid (by rw [hfns]; exact fn_chan_has_exit) ⟨rfl, rfl, rfl⟩ (fun _ => chan_has_exit_body hfl)
    rcases hpre with rfl | hobj
    · have hprePCM : PCMSt m ((chanHasExitSpec prog.tags).pre (none, 0) [.null]) (frameHalfPCM m (fun _ => False)) :=
        (of_frameHalf_emp m _).conseq (psep_pure_intro_left rfl (Entails.refl _) |>.trans (psep_emp_right _).mp)
      obtain ⟨s0, hcs, hterm, hpost⟩ := exec_pcm_nonvoid (ok := fun _ => false)
        (by rw [hfns]; exact fn_chan_has_exit) (by rw [hprotos]; exact proto_chan_has_exit) rfl rfl rfl rfl
        hvalid (by decide) (fun _ _ => rfl) (fun _ h => by cases h) (fun _ h => by cases h)
        (fun _ h => by cases h) (coerceCallArgs_of_argsOk (by decide) hlen htyped) hprePCM trivial
        (fun rv _ _ hp _ => by obtain ⟨rfl, _⟩ := (hp.conseq (psep_emp_right _).mpr).elim_pure_left; exact ⟨_, castVal_int_self rfl, rfl⟩)
      refine ⟨s0, hcs, hterm.1, hterm, fun rv m' os' hstar => ?_⟩
      obtain ⟨hp, _, hfr⟩ := hpost rv m' os' hstar
      obtain ⟨rfl, _⟩ := (hp.conseq (psep_emp_right _).mpr).elim_pure_left
      exact ⟨⟨0, rfl⟩, Or.inl ⟨rfl, rfl⟩, hfr, globalsKept_of_frame_empty kept hfr⟩
    · obtain ⟨b, off, blk, rfl, hmb, hin, hal, hall⟩ := hobj
      obtain ⟨v, _, _, hlo, hlim, hrp, _, hsF⟩ := of_structObj_field (allowed := fun _ => False)
        ⟨b, off, blk, rfl, hmb, hin, hal, hall⟩ hmp rfl (by rw [htags, sz_channel]; decide)
      obtain ⟨bv, rfl⟩ := val_int_of_canon (PointsTo_canon (sk := .int .i32) rfl (hsF.conseq (psep_emp_right _).mpr))
      have hprePCM : PCMSt m ((chanHasExitSpec prog.tags).pre (some (b, off.toInt.toNat), bv) [.ptr b off])
          (frameHalfPCM m (fun _ => False)) := by
        refine hsF.conseq (psep_pure_intro_left ⟨?_, hlim⟩ (Entails.refl _))
        rw [int64_ofInt_toInt_toNat hlo]
      obtain ⟨s0, hcs, hterm, hpost⟩ := exec_pcm_nonvoid (ok := fun _ => false)
        (by rw [hfns]; exact fn_chan_has_exit) (by rw [hprotos]; exact proto_chan_has_exit) rfl rfl rfl rfl
        hvalid (by decide) (fun _ _ => rfl) (fun _ h => by cases h) (fun _ h => by cases h)
        (fun _ h => by cases h) (coerceCallArgs_of_argsOk (by decide) hlen htyped) hprePCM trivial
        (fun rv _ _ hp _ => by obtain ⟨rfl, _⟩ := hp.elim_pure_left; exact ⟨_, castVal_int_self rfl, rfl⟩)
      refine ⟨s0, hcs, hterm.1, hterm, fun rv m' os' hstar => ?_⟩
      obtain ⟨hp, _, hfr⟩ := hpost rv m' os' hstar
      obtain ⟨rfl, _⟩ := hp.elim_pure_left
      exact ⟨⟨bv, rfl⟩, Or.inr ⟨(by intro h; cases h), readPath_of_frame_empty hrp hfr⟩, hfr,
        globalsKept_of_frame_empty kept hfr⟩
  · -- 3. libssh2_channel_window_write_ex
    change args.length = 2 at hlen
    obtain ⟨ch, out, rfl⟩ : ∃ ch out, args = [ch, out] := by
      cases args with | nil => simp at hlen | cons a tl => cases tl with | nil => simp at hlen | cons b tl2 => cases tl2 with | nil => exact ⟨a, b, rfl⟩ | cons _ _ => simp at hlen
    obtain ⟨hch, hout, hdisjGlob, hdisjByte⟩ := hpre
    have hflLoc : fieldLayout? prog.tags (.structTy "_LIBSSH2_CHANNEL") "local" = some (56, .structTy "channel_data") := by
      rw [htags]; exact fl_channel_local
    have hflInit : fieldLayout? prog.tags (.structTy "channel_data") "window_size_initial" = some (4, u32Ty) := by
      rw [htags]; exact fl_channel_data_win_init
    have hflSize : fieldLayout? prog.tags (.structTy "channel_data") "window_size" = some (8, u32Ty) := by
      rw [htags]; exact fl_channel_data_win_size
    have hmpInit : memberPath? prog.tags (.structTy "_LIBSSH2_CHANNEL") ["local", "window_size_initial"] = some (60, u32Ty) := by
      simp [memberPath?, hflLoc, hflInit]
    have hmpSize : memberPath? prog.tags (.structTy "_LIBSSH2_CHANNEL") ["local", "window_size"] = some (64, u32Ty) := by
      simp [memberPath?, hflLoc, hflSize]
    have hvalid : ∀ n, PCMFnValid prog strict emptyExt n "libssh2_channel_window_write_ex" (chanWinWriteSpec prog.tags) :=
      PCMBodyValid.to_fnValid (by rw [hfns]; exact fn_chan_win_write) ⟨rfl, rfl, rfl⟩ (fun _ => chan_win_write_body hflLoc hflInit hflSize)
    rcases hch with rfl | hobj
    · have hprePCM : PCMSt m ((chanWinWriteSpec prog.tags).pre (none, none, 0, 0, out) [.null, out])
          (frameHalfPCM m (writes [out])) :=
        (of_frameHalf_emp m _).conseq (psep_pure_intro_left rfl (Entails.refl _) |>.trans (psep_emp_right _).mp)
      obtain ⟨s0, hcs, hterm, hpost⟩ := exec_pcm_nonvoid (ok := fun _ => false)
        (by rw [hfns]; exact fn_chan_win_write) (by rw [hprotos]; exact proto_chan_win_write) rfl rfl rfl rfl
        hvalid (by decide) (fun _ _ => rfl) (fun _ h => by cases h) (fun _ h => by cases h)
        (fun _ h => by cases h) (coerceCallArgs_of_argsOk (by decide) hlen htyped) hprePCM trivial
        (fun rv _ _ hp _ => by obtain ⟨rfl, _⟩ := (hp.conseq (psep_emp_right _).mpr).elim_pure_left; exact ⟨_, castVal_int_self rfl, rfl⟩)
      refine ⟨s0, hcs, hterm.1, hterm, fun rv m' os' hstar => ?_⟩
      obtain ⟨hp, _, hfr⟩ := hpost rv m' os' hstar
      obtain ⟨rfl, _⟩ := (hp.conseq (psep_emp_right _).mpr).elim_pure_left
      exact ⟨⟨0, rfl⟩, Or.inl ⟨rfl, rfl⟩, hfr, globalsKept_of_frame_disjoint kept hdisjGlob hfr⟩
    · obtain ⟨bc, oc, blkc, rfl, hmbc, hinC, halC, hallC⟩ := hobj
      obtain ⟨hloC, hhiC⟩ := inBounds_iff.mp hinC
      rw [htags, sz_channel] at hhiC
      obtain ⟨vw, _, _, _, hlim64, hrpW, hrvW, hsW⟩ := of_structObj_field (allowed := writes [out])
        ⟨bc, oc, blkc, rfl, hmbc, hinC, halC, hallC⟩ hmpSize rfl (by rw [htags, sz_channel]; decide)
      obtain ⟨w, rfl⟩ := val_int_of_canon (PointsTo_canon (sk := .int .u32) rfl (hsW.conseq (psep_emp_right _).mpr))
      rcases hout with rfl | htcO
      · have hprePCM : PCMSt m ((chanWinWriteSpec prog.tags).pre (some (bc, oc.toInt.toNat), none, 0, w, .null) [.ptr bc oc, .null])
            (frameHalfPCM m (writes [.null])) := by
          have hsW' : PCMSt m (PointsTo prog.tags bc (oc.toInt.toNat + 56 + 8) Frac.half u32Ty.stripConst (.int .u32 w))
              (frameHalfPCM m (writes [.null])) := by
            rw [Nat.add_assoc]; exact hsW
          refine hsW'.conseq ((PointsTo_unqual_iff rfl).mp.trans (psep_pure_intro_left ⟨?_, hlim64⟩ (Entails.refl _)))
          rw [int64_ofInt_toInt_toNat hloC]
        obtain ⟨s0, hcs, hterm, hpost⟩ := exec_pcm_nonvoid (ok := fun _ => false)
          (by rw [hfns]; exact fn_chan_win_write) (by rw [hprotos]; exact proto_chan_win_write) rfl rfl rfl rfl
          hvalid (by decide) (fun _ _ => rfl) (fun _ h => by cases h) (fun _ h => by cases h)
          (fun _ h => by cases h) (coerceCallArgs_of_argsOk (by decide) hlen htyped) hprePCM trivial
          (fun rv _ _ hp _ => by obtain ⟨rfl, _⟩ := hp.elim_pure_left; exact ⟨_, castVal_int_self rfl, rfl⟩)
        refine ⟨s0, hcs, hterm.1, hterm, fun rv m' os' hstar => ?_⟩
        obtain ⟨hp, _, hfr⟩ := hpost rv m' os' hstar
        obtain ⟨rfl, _⟩ := hp.elim_pure_left
        exact ⟨⟨_, rfl⟩, Or.inr ⟨(by intro h; cases h), ⟨w, hrpW, bv_u32_to_u64_toNat w⟩, Or.inl rfl⟩,
          hfr, globalsKept_of_frame_disjoint kept hdisjGlob hfr⟩
      · obtain ⟨bo, oo, blko, rfl, hmbo, hrwo, hinO, halO⟩ := htcO
        obtain ⟨hloO, hhiO⟩ := inBounds_iff.mp hinO
        have hsz64 : sizeofTy prog.tags (.int .u64) = 8 := by unfold sizeofTy sizeofAux; rfl
        have hal64 : alignofTy prog.tags (.int .u64) = 8 := by unfold alignofTy alignofAux; rfl
        rw [hsz64] at hhiO; rw [hal64] at halO
        have halO' : (blko.baseAddr.toNat + oo.toInt.toNat) % 8 = 0 := by
          unfold Mem.isAligned at halO; simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at halO; exact halO.2
        have hlimO : oo.toInt.toNat < ptrDiffLimit := by have := blko.sizeLt; omega
        obtain ⟨vwi, _, _, _, _, hrpWI, hrvWI, hsWI⟩ := of_structObj_field (allowed := writes [.ptr bo oo])
          ⟨bc, oc, blkc, rfl, hmbc, hinC, halC, hallC⟩ hmpInit rfl (by rw [htags, sz_channel]; decide)
        obtain ⟨wi, rfl⟩ := val_int_of_canon (PointsTo_canon (sk := .int .u32) rfl (hsWI.conseq (psep_emp_right _).mpr))
        have hrvWI' : Sem.readVal prog.tags m bc (Int64.ofInt ((oc.toInt.toNat + 60 : Nat) : Int)) (.int .u32) = some (.int .u32 wi) := by
          rw [← int64_add_off_eq hloC]
          unfold Sem.readVal at hrvWI ⊢; exact hrvWI
        have hrvW' : Sem.readVal prog.tags m bc (Int64.ofInt ((oc.toInt.toNat + 64 : Nat) : Int)) (.int .u32) = some (.int .u32 w) := by
          rw [← int64_add_off_eq hloC]
          unfold Sem.readVal at hrvW ⊢; exact hrvW
        have hdisj' := hdisjByte bc oc bo oo rfl rfl
        rw [htags, sz_channel] at hdisj'
        have hs3 := of_frameHalf_chanWin hmbc hloC hhiC hrvWI' hrvW' hmbo hrwo hloO hhiO halO' hdisj'
        have hprePCM : PCMSt m ((chanWinWriteSpec prog.tags).pre (some (bc, oc.toInt.toNat), some (bo, oo.toInt.toNat), wi, w, .ptr bo oo)
            [.ptr bc oc, .ptr bo oo]) (frameHalfPCM m (writes [.ptr bo oo])) := by
          have hs3' : PCMSt m (PointsTo prog.tags bc (oc.toInt.toNat + 56 + 4) Frac.half (.int .u32) (.int .u32 wi) ∗
              PointsTo prog.tags bc (oc.toInt.toNat + 56 + 8) Frac.half (.int .u32) (.int .u32 w) ∗
              PointsToAny prog.tags bo oo.toInt.toNat (.int .u64))
              (frameHalfPCM m (writes [.ptr bo oo])) := by
            simp only [Nat.add_assoc]; exact hs3
          refine hs3'.conseq (psep_pure_intro_left ⟨?_, hlim64, hlimO⟩
            (psep_mono (PointsTo_unqual_iff (ty1 := .int .u32) (ty2 := u32Ty) rfl).mp
              (psep_mono (PointsTo_unqual_iff (ty1 := .int .u32) (ty2 := u32Ty) rfl).mp (Entails.refl _))))
          rw [int64_ofInt_toInt_toNat hloC, int64_ofInt_toInt_toNat hloO]
        obtain ⟨s0, hcs, hterm, hpost⟩ := exec_pcm_nonvoid (ok := fun _ => false)
          (by rw [hfns]; exact fn_chan_win_write) (by rw [hprotos]; exact proto_chan_win_write) rfl rfl rfl rfl
          hvalid (by decide) (fun _ _ => rfl) (fun _ h => by cases h) (fun _ h => by cases h)
          (fun _ h => by cases h) (coerceCallArgs_of_argsOk (by decide) hlen htyped) hprePCM trivial
          (fun rv _ _ hp _ => by obtain ⟨rfl, _⟩ := hp.elim_pure_left; exact ⟨_, castVal_int_self rfl, rfl⟩)
        refine ⟨s0, hcs, hterm.1, hterm, fun rv m' os' hstar => ?_⟩
        obtain ⟨hp, _, hfr⟩ := hpost rv m' os' hstar
        obtain ⟨rfl, hpRest⟩ := hp.elim_pure_left
        have hru := readU64_of_pointsToRW (tags := prog.tags) (b := bo) (v := BitVec.ofInt 64 (wi.toNat : Int)) hloO
          (R := PointsTo prog.tags bc (oc.toInt.toNat + 56 + 4) Frac.half u32Ty (.int .u32 wi) ∗
                PointsTo prog.tags bc (oc.toInt.toNat + 56 + 8) Frac.half u32Ty (.int .u32 w))
          (hpRest.conseq (by pcm_cancel))
        exact ⟨⟨_, rfl⟩, Or.inr ⟨(by intro h; cases h), ⟨w, hrpW, bv_u32_to_u64_toNat w⟩,
          Or.inr ⟨wi, hrpWI, by rw [hru]; exact congrArg some (bv_u32_to_u64_toNat wi)⟩⟩,
          hfr, globalsKept_of_frame_disjoint kept hdisjGlob hfr⟩
  · -- 4. libssh2_sftp_tell
    change args.length = 1 at hlen
    obtain ⟨p, rfl⟩ : ∃ p, args = [p] := by
      cases args with | nil => simp at hlen | cons a tl => cases tl with | nil => exact ⟨a, rfl⟩ | cons _ _ => simp at hlen
    have hflU : fieldLayout? prog.tags (.structTy "_LIBSSH2_SFTP_HANDLE") "u" = some (4144, .unionTy "ssh2_sftp_handle_data") := by
      rw [htags]; exact fl_sftp_handle_u
    have hflF : fieldLayout? prog.tags (.unionTy "ssh2_sftp_handle_data") "file" = some (0, .structTy "ssh2_sftp_handle_file_data") := by
      rw [htags]; exact fl_sftp_handle_u_file
    have hflO : fieldLayout? prog.tags (.structTy "ssh2_sftp_handle_file_data") "offset" = some (0, u64Ty) := by
      rw [htags]; exact fl_sftp_handle_file_offset
    have hmp : memberPath? prog.tags (.structTy "_LIBSSH2_SFTP_HANDLE") ["u", "file", "offset"] = some (4144, u64Ty) := by
      simp [memberPath?, hflU, hflF, hflO]
    have hvalid : ∀ n, PCMFnValid prog strict emptyExt n "libssh2_sftp_tell" (sftpTellSpec prog.tags) :=
      PCMBodyValid.to_fnValid (by rw [hfns]; exact fn_sftp_tell) ⟨rfl, rfl, rfl⟩ (fun _ => sftp_tell_body hflU hflF hflO)
    rcases hpre with rfl | ⟨b, off, blk, rfl, hmb, hin, _, hsome⟩
    · have hprePCM : PCMSt m ((sftpTellSpec prog.tags).pre (none, 0) [.null]) (frameHalfPCM m (fun _ => False)) :=
        (of_frameHalf_emp m _).conseq (psep_pure_intro_left rfl (Entails.refl _) |>.trans (psep_emp_right _).mp)
      obtain ⟨s0, hcs, hterm, hpost⟩ := exec_pcm_nonvoid (ok := fun _ => false)
        (by rw [hfns]; exact fn_sftp_tell) (by rw [hprotos]; exact proto_sftp_tell) rfl rfl rfl rfl
        hvalid (by decide) (fun _ _ => rfl) (fun _ h => by cases h) (fun _ h => by cases h)
        (fun _ h => by cases h) (coerceCallArgs_of_argsOk (by decide) hlen htyped) hprePCM trivial
        (fun rv _ _ hp _ => by obtain ⟨rfl, _⟩ := (hp.conseq (psep_emp_right _).mpr).elim_pure_left; exact ⟨_, castVal_int_self rfl, rfl⟩)
      refine ⟨s0, hcs, hterm.1, hterm, fun rv m' os' hstar => ?_⟩
      obtain ⟨hp, _, hfr⟩ := hpost rv m' os' hstar
      obtain ⟨rfl, _⟩ := (hp.conseq (psep_emp_right _).mpr).elim_pure_left
      exact ⟨⟨0, rfl⟩, Or.inl ⟨rfl, rfl⟩, hfr, globalsKept_of_frame_empty kept hfr⟩
    · obtain ⟨hlo, hhi⟩ := inBounds_iff.mp hin
      rw [htags, sz_sftp_handle] at hhi
      have hlim : off.toInt.toNat + 4144 < ptrDiffLimit := by have := blk.sizeLt; omega
      rcases Option.isSome_iff_exists.mp hsome with ⟨v, hrp⟩
      have hrv : Sem.readVal prog.tags m b (Int64.ofInt ((off.toInt.toNat + 4144 : Nat) : Int)) u64Ty = some v := by
        unfold readPath? at hrp; simp only [hmp, bind, Option.bind] at hrp; rwa [← int64_add_off_eq hlo]
      obtain ⟨blk', hmb', _, _, _, hsF⟩ := of_frameHalf_readVal (allowed := fun _ => False) rfl hrv
      rw [hmb, Option.some.injEq] at hmb'; subst hmb'
      rw [show (Int64.ofInt ((off.toInt.toNat + 4144 : Nat) : Int)).toInt.toNat = off.toInt.toNat + 4144 by
        rw [int64_ofNat_toInt_lt hlim]; omega] at hsF
      obtain ⟨bv, rfl⟩ := val_int_of_canon (PointsTo_canon (sk := .int .u64) rfl (hsF.conseq (psep_emp_right _).mpr))
      have hprePCM : PCMSt m ((sftpTellSpec prog.tags).pre (some (b, off.toInt.toNat), bv) [.ptr b off])
          (frameHalfPCM m (fun _ => False)) := by
        refine hsF.conseq ((PointsTo_unqual_iff rfl).mp.trans (psep_pure_intro_left ⟨?_, hlim⟩ (Entails.refl _)))
        rw [int64_ofInt_toInt_toNat hlo]
      obtain ⟨s0, hcs, hterm, hpost⟩ := exec_pcm_nonvoid (ok := fun _ => false)
        (by rw [hfns]; exact fn_sftp_tell) (by rw [hprotos]; exact proto_sftp_tell) rfl rfl rfl rfl
        hvalid (by decide) (fun _ _ => rfl) (fun _ h => by cases h) (fun _ h => by cases h)
        (fun _ h => by cases h) (coerceCallArgs_of_argsOk (by decide) hlen htyped) hprePCM trivial
        (fun rv _ _ hp _ => by obtain ⟨rfl, _⟩ := hp.elim_pure_left; exact ⟨_, castVal_int_self rfl, rfl⟩)
      refine ⟨s0, hcs, hterm.1, hterm, fun rv m' os' hstar => ?_⟩
      obtain ⟨hp, _, hfr⟩ := hpost rv m' os' hstar
      obtain ⟨rfl, _⟩ := hp.elim_pure_left
      exact ⟨⟨bv, rfl⟩, Or.inr ⟨(by intro h; cases h), readPath_of_frame_empty hrp hfr⟩, hfr,
        globalsKept_of_frame_empty kept hfr⟩
  · -- 5. libssh2_sftp_tell64
    change args.length = 1 at hlen
    obtain ⟨p, rfl⟩ : ∃ p, args = [p] := by
      cases args with | nil => simp at hlen | cons a tl => cases tl with | nil => exact ⟨a, rfl⟩ | cons _ _ => simp at hlen
    have hflU : fieldLayout? prog.tags (.structTy "_LIBSSH2_SFTP_HANDLE") "u" = some (4144, .unionTy "ssh2_sftp_handle_data") := by
      rw [htags]; exact fl_sftp_handle_u
    have hflF : fieldLayout? prog.tags (.unionTy "ssh2_sftp_handle_data") "file" = some (0, .structTy "ssh2_sftp_handle_file_data") := by
      rw [htags]; exact fl_sftp_handle_u_file
    have hflO : fieldLayout? prog.tags (.structTy "ssh2_sftp_handle_file_data") "offset" = some (0, u64Ty) := by
      rw [htags]; exact fl_sftp_handle_file_offset
    have hmp : memberPath? prog.tags (.structTy "_LIBSSH2_SFTP_HANDLE") ["u", "file", "offset"] = some (4144, u64Ty) := by
      simp [memberPath?, hflU, hflF, hflO]
    have hvalid : ∀ n, PCMFnValid prog strict emptyExt n "libssh2_sftp_tell64" (sftpTell64Spec prog.tags) :=
      PCMBodyValid.to_fnValid (by rw [hfns]; exact fn_sftp_tell64) ⟨rfl, rfl, rfl⟩ (fun _ => sftp_tell64_body hflU hflF hflO)
    rcases hpre with rfl | ⟨b, off, blk, rfl, hmb, hin, _, hsome⟩
    · have hprePCM : PCMSt m ((sftpTell64Spec prog.tags).pre (none, 0) [.null]) (frameHalfPCM m (fun _ => False)) :=
        (of_frameHalf_emp m _).conseq (psep_pure_intro_left rfl (Entails.refl _) |>.trans (psep_emp_right _).mp)
      obtain ⟨s0, hcs, hterm, hpost⟩ := exec_pcm_nonvoid (ok := fun _ => false)
        (by rw [hfns]; exact fn_sftp_tell64) (by rw [hprotos]; exact proto_sftp_tell64) rfl rfl rfl rfl
        hvalid (by decide) (fun _ _ => rfl) (fun _ h => by cases h) (fun _ h => by cases h)
        (fun _ h => by cases h) (coerceCallArgs_of_argsOk (by decide) hlen htyped) hprePCM trivial
        (fun rv _ _ hp _ => by obtain ⟨rfl, _⟩ := (hp.conseq (psep_emp_right _).mpr).elim_pure_left; exact ⟨_, castVal_int_self rfl, rfl⟩)
      refine ⟨s0, hcs, hterm.1, hterm, fun rv m' os' hstar => ?_⟩
      obtain ⟨hp, _, hfr⟩ := hpost rv m' os' hstar
      obtain ⟨rfl, _⟩ := (hp.conseq (psep_emp_right _).mpr).elim_pure_left
      exact ⟨⟨0, rfl⟩, Or.inl ⟨rfl, rfl⟩, hfr, globalsKept_of_frame_empty kept hfr⟩
    · obtain ⟨hlo, hhi⟩ := inBounds_iff.mp hin
      rw [htags, sz_sftp_handle] at hhi
      have hlim : off.toInt.toNat + 4144 < ptrDiffLimit := by have := blk.sizeLt; omega
      rcases Option.isSome_iff_exists.mp hsome with ⟨v, hrp⟩
      have hrv : Sem.readVal prog.tags m b (Int64.ofInt ((off.toInt.toNat + 4144 : Nat) : Int)) u64Ty = some v := by
        unfold readPath? at hrp; simp only [hmp, bind, Option.bind] at hrp; rwa [← int64_add_off_eq hlo]
      obtain ⟨blk', hmb', _, _, _, hsF⟩ := of_frameHalf_readVal (allowed := fun _ => False) rfl hrv
      rw [hmb, Option.some.injEq] at hmb'; subst hmb'
      rw [show (Int64.ofInt ((off.toInt.toNat + 4144 : Nat) : Int)).toInt.toNat = off.toInt.toNat + 4144 by
        rw [int64_ofNat_toInt_lt hlim]; omega] at hsF
      obtain ⟨bv, rfl⟩ := val_int_of_canon (PointsTo_canon (sk := .int .u64) rfl (hsF.conseq (psep_emp_right _).mpr))
      have hprePCM : PCMSt m ((sftpTell64Spec prog.tags).pre (some (b, off.toInt.toNat), bv) [.ptr b off])
          (frameHalfPCM m (fun _ => False)) := by
        refine hsF.conseq ((PointsTo_unqual_iff rfl).mp.trans (psep_pure_intro_left ⟨?_, hlim⟩ (Entails.refl _)))
        rw [int64_ofInt_toInt_toNat hlo]
      obtain ⟨s0, hcs, hterm, hpost⟩ := exec_pcm_nonvoid (ok := fun _ => false)
        (by rw [hfns]; exact fn_sftp_tell64) (by rw [hprotos]; exact proto_sftp_tell64) rfl rfl rfl rfl
        hvalid (by decide) (fun _ _ => rfl) (fun _ h => by cases h) (fun _ h => by cases h)
        (fun _ h => by cases h) (coerceCallArgs_of_argsOk (by decide) hlen htyped) hprePCM trivial
        (fun rv _ _ hp _ => by obtain ⟨rfl, _⟩ := hp.elim_pure_left; exact ⟨_, castVal_int_self rfl, rfl⟩)
      refine ⟨s0, hcs, hterm.1, hterm, fun rv m' os' hstar => ?_⟩
      obtain ⟨hp, _, hfr⟩ := hpost rv m' os' hstar
      obtain ⟨rfl, _⟩ := hp.elim_pure_left
      exact ⟨⟨bv, rfl⟩, Or.inr ⟨(by intro h; cases h), readPath_of_frame_empty hrp hfr⟩, hfr,
        globalsKept_of_frame_empty kept hfr⟩
  · -- 6. libssh2_sftp_last_error
    change args.length = 1 at hlen
    obtain ⟨p, rfl⟩ : ∃ p, args = [p] := by
      cases args with | nil => simp at hlen | cons a tl => cases tl with | nil => exact ⟨a, rfl⟩ | cons _ _ => simp at hlen
    have hfl : fieldLayout? prog.tags (.structTy "_LIBSSH2_SFTP") "last_errno" = some (72, u32Ty) := by
      rw [htags]; exact fl_sftp_last_errno
    have hmp : memberPath? prog.tags (.structTy "_LIBSSH2_SFTP") ["last_errno"] = some (72, u32Ty) := by
      simp [memberPath?, hfl]
    have hvalid : ∀ n, PCMFnValid prog strict emptyExt n "libssh2_sftp_last_error" (sftpLastErrSpec prog.tags) :=
      PCMBodyValid.to_fnValid (by rw [hfns]; exact fn_sftp_last_err) ⟨rfl, rfl, rfl⟩ (fun _ => sftp_last_err_body hfl)
    rcases hpre with rfl | hobj
    · have hprePCM : PCMSt m ((sftpLastErrSpec prog.tags).pre (none, 0) [.null]) (frameHalfPCM m (fun _ => False)) :=
        (of_frameHalf_emp m _).conseq (psep_pure_intro_left rfl (Entails.refl _) |>.trans (psep_emp_right _).mp)
      obtain ⟨s0, hcs, hterm, hpost⟩ := exec_pcm_nonvoid (ok := fun _ => false)
        (by rw [hfns]; exact fn_sftp_last_err) (by rw [hprotos]; exact proto_sftp_last_err) rfl rfl rfl rfl
        hvalid (by decide) (fun _ _ => rfl) (fun _ h => by cases h) (fun _ h => by cases h)
        (fun _ h => by cases h) (coerceCallArgs_of_argsOk (by decide) hlen htyped) hprePCM trivial
        (fun rv _ _ hp _ => by obtain ⟨rfl, _⟩ := (hp.conseq (psep_emp_right _).mpr).elim_pure_left; exact ⟨_, castVal_int_self rfl, rfl⟩)
      refine ⟨s0, hcs, hterm.1, hterm, fun rv m' os' hstar => ?_⟩
      obtain ⟨hp, _, hfr⟩ := hpost rv m' os' hstar
      obtain ⟨rfl, _⟩ := (hp.conseq (psep_emp_right _).mpr).elim_pure_left
      exact ⟨⟨0, rfl⟩, Or.inl ⟨rfl, rfl⟩, hfr, globalsKept_of_frame_empty kept hfr⟩
    · obtain ⟨b, off, blk, rfl, hmb, hin, hal, hall⟩ := hobj
      obtain ⟨v, _, _, hlo, hlim, hrp, _, hsF⟩ := of_structObj_field (allowed := fun _ => False)
        ⟨b, off, blk, rfl, hmb, hin, hal, hall⟩ hmp rfl (by rw [htags, sz_sftp]; decide)
      obtain ⟨bv, rfl⟩ := val_int_of_canon (PointsTo_canon (sk := .int .u32) rfl (hsF.conseq (psep_emp_right _).mpr))
      have hprePCM : PCMSt m ((sftpLastErrSpec prog.tags).pre (some (b, off.toInt.toNat), bv) [.ptr b off])
          (frameHalfPCM m (fun _ => False)) := by
        refine hsF.conseq ((PointsTo_unqual_iff rfl).mp.trans (psep_pure_intro_left ⟨?_, hlim⟩ (Entails.refl _)))
        rw [int64_ofInt_toInt_toNat hlo]
      obtain ⟨s0, hcs, hterm, hpost⟩ := exec_pcm_nonvoid (ok := fun _ => false)
        (by rw [hfns]; exact fn_sftp_last_err) (by rw [hprotos]; exact proto_sftp_last_err) rfl rfl rfl rfl
        hvalid (by decide) (fun _ _ => rfl) (fun _ h => by cases h) (fun _ h => by cases h)
        (fun _ h => by cases h) (coerceCallArgs_of_argsOk (by decide) hlen htyped) hprePCM trivial
        (fun rv _ _ hp _ => by obtain ⟨rfl, _⟩ := hp.elim_pure_left; exact ⟨_, castVal_int_self rfl, rfl⟩)
      refine ⟨s0, hcs, hterm.1, hterm, fun rv m' os' hstar => ?_⟩
      obtain ⟨hp, _, hfr⟩ := hpost rv m' os' hstar
      obtain ⟨rfl, _⟩ := hp.elim_pure_left
      exact ⟨⟨_, rfl⟩, Or.inr ⟨(by intro h; cases h), bv, readPath_of_frame_empty hrp hfr, bv_u32_to_u64_toNat bv⟩,
        hfr, globalsKept_of_frame_empty kept hfr⟩
  · -- 7. libssh2_sftp_get_channel
    change args.length = 1 at hlen
    obtain ⟨p, rfl⟩ : ∃ p, args = [p] := by
      cases args with | nil => simp at hlen | cons a tl => cases tl with | nil => exact ⟨a, rfl⟩ | cons _ _ => simp at hlen
    have hfl : fieldLayout? prog.tags (.structTy "_LIBSSH2_SFTP") "channel" = some (0, chanPtrTy) := by
      rw [htags]; exact fl_sftp_channel
    have hmp : memberPath? prog.tags (.structTy "_LIBSSH2_SFTP") ["channel"] = some (0, chanPtrTy) := by
      simp [memberPath?, hfl]
    have hvalid : ∀ n, PCMFnValid prog strict emptyExt n "libssh2_sftp_get_channel" (sftpGetChanSpec prog.tags) :=
      PCMBodyValid.to_fnValid (by rw [hfns]; exact fn_sftp_get_chan) ⟨rfl, rfl, rfl⟩ (fun _ => sftp_get_chan_body hfl)
    rcases hpre with rfl | hobj
    · have hprePCM : PCMSt m ((sftpGetChanSpec prog.tags).pre (none, .null) [.null]) (frameHalfPCM m (fun _ => False)) :=
        (of_frameHalf_emp m _).conseq (psep_pure_intro_left rfl (Entails.refl _) |>.trans (psep_emp_right _).mp)
      obtain ⟨s0, hcs, hterm, hpost⟩ := exec_pcm_nonvoid (ok := fun _ => false)
        (by rw [hfns]; exact fn_sftp_get_chan) (by rw [hprotos]; exact proto_sftp_get_chan) rfl rfl rfl rfl
        hvalid (by decide) (fun _ _ => rfl) (fun _ h => by cases h) (fun _ h => by cases h)
        (fun _ h => by cases h) (coerceCallArgs_of_argsOk (by decide) hlen htyped) hprePCM trivial
        (fun rv _ _ hp _ => by obtain ⟨rfl, _⟩ := (hp.conseq (psep_emp_right _).mpr).elim_pure_left; exact ⟨_, castVal_ptr_self rfl (Or.inl rfl), rfl⟩)
      refine ⟨s0, hcs, hterm.1, hterm, fun rv m' os' hstar => ?_⟩
      obtain ⟨hp, _, hfr⟩ := hpost rv m' os' hstar
      obtain ⟨rfl, _⟩ := (hp.conseq (psep_emp_right _).mpr).elim_pure_left
      exact ⟨Or.inl rfl, Or.inl ⟨rfl, rfl⟩, hfr, globalsKept_of_frame_empty kept hfr⟩
    · obtain ⟨b, off, blk, rfl, hmb, hin, hal, hall⟩ := hobj
      obtain ⟨v, _, _, hlo, hlim, hrp, _, hsF⟩ := of_structObj_field (allowed := fun _ => False)
        ⟨b, off, blk, rfl, hmb, hin, hal, hall⟩ hmp rfl (by rw [htags, sz_sftp]; decide)
      have hvPtr : v = .null ∨ ∃ pb po, v = .ptr pb po :=
        val_ptr_of_canon (PointsTo_canon (sk := .ptr) rfl (hsF.conseq (psep_emp_right _).mpr))
      have hprePCM : PCMSt m ((sftpGetChanSpec prog.tags).pre (some (b, off.toInt.toNat), v) [.ptr b off])
          (frameHalfPCM m (fun _ => False)) := by
        have hsF0 : PCMSt m (PointsTo prog.tags b off.toInt.toNat Frac.half chanPtrTy.stripConst v)
            (frameHalfPCM m (fun _ => False)) := by simpa only [Nat.add_zero] using hsF
        refine hsF0.conseq ((PointsTo_unqual_iff rfl).mp.trans (psep_pure_intro_left ⟨?_, by omega⟩ (Entails.refl _)))
        rw [int64_ofInt_toInt_toNat hlo]
      obtain ⟨s0, hcs, hterm, hpost⟩ := exec_pcm_nonvoid (ok := fun _ => false)
        (by rw [hfns]; exact fn_sftp_get_chan) (by rw [hprotos]; exact proto_sftp_get_chan) rfl rfl rfl rfl
        hvalid (by decide) (fun _ _ => rfl) (fun _ h => by cases h) (fun _ h => by cases h)
        (fun _ h => by cases h) (coerceCallArgs_of_argsOk (by decide) hlen htyped) hprePCM trivial
        (fun rv _ _ hp _ => by obtain ⟨rfl, _⟩ := hp.elim_pure_left; exact ⟨_, castVal_ptr_self rfl hvPtr, rfl⟩)
      refine ⟨s0, hcs, hterm.1, hterm, fun rv m' os' hstar => ?_⟩
      obtain ⟨hp, _, hfr⟩ := hpost rv m' os' hstar
      obtain ⟨rfl, _⟩ := hp.elim_pure_left
      exact ⟨hvPtr, Or.inr ⟨(by intro h; cases h), readPath_of_frame_empty hrp hfr⟩, hfr,
        globalsKept_of_frame_empty kept hfr⟩
  · -- 8. libssh2_userauth_authenticated
    change args.length = 1 at hlen
    obtain ⟨p, rfl⟩ : ∃ p, args = [p] := by
      cases args with | nil => simp at hlen | cons a tl => cases tl with | nil => exact ⟨a, rfl⟩ | cons _ _ => simp at hlen
    have hfl : fieldLayout? prog.tags (.structTy "_LIBSSH2_SESSION") "state" = some (128, .int .i32) := by
      rw [htags]; exact fl_session_state
    have hmp : memberPath? prog.tags (.structTy "_LIBSSH2_SESSION") ["state"] = some (128, .int .i32) := by
      simp [memberPath?, hfl]
    have hvalid : ∀ n, PCMFnValid prog strict emptyExt n "libssh2_userauth_authenticated" (userauthAuthSpec prog.tags) :=
      PCMBodyValid.to_fnValid (by rw [hfns]; exact fn_userauth_auth) ⟨rfl, rfl, rfl⟩ (fun _ => userauth_auth_body hfl)
    rcases hpre with rfl | hobj
    · have hprePCM : PCMSt m ((userauthAuthSpec prog.tags).pre (none, 0) [.null]) (frameHalfPCM m (fun _ => False)) :=
        (of_frameHalf_emp m _).conseq (psep_pure_intro_left rfl (Entails.refl _) |>.trans (psep_emp_right _).mp)
      obtain ⟨s0, hcs, hterm, hpost⟩ := exec_pcm_nonvoid (ok := fun _ => false)
        (by rw [hfns]; exact fn_userauth_auth) (by rw [hprotos]; exact proto_userauth_auth) rfl rfl rfl rfl
        hvalid (by decide) (fun _ _ => rfl) (fun _ h => by cases h) (fun _ h => by cases h)
        (fun _ h => by cases h) (coerceCallArgs_of_argsOk (by decide) hlen htyped) hprePCM trivial
        (fun rv _ _ hp _ => by obtain ⟨rfl, _⟩ := (hp.conseq (psep_emp_right _).mpr).elim_pure_left; exact ⟨_, castVal_int_self rfl, rfl⟩)
      refine ⟨s0, hcs, hterm.1, hterm, fun rv m' os' hstar => ?_⟩
      obtain ⟨hp, _, hfr⟩ := hpost rv m' os' hstar
      obtain ⟨rfl, _⟩ := (hp.conseq (psep_emp_right _).mpr).elim_pure_left
      exact ⟨⟨0, rfl⟩, Or.inl ⟨rfl, rfl⟩, hfr, globalsKept_of_frame_empty kept hfr⟩
    · obtain ⟨b, off, blk, rfl, hmb, hin, hal, hall⟩ := hobj
      obtain ⟨v, _, _, hlo, hlim, hrp, _, hsF⟩ := of_structObj_field (allowed := fun _ => False)
        ⟨b, off, blk, rfl, hmb, hin, hal, hall⟩ hmp rfl (by rw [htags, sz_session]; decide)
      obtain ⟨bv, rfl⟩ := val_int_of_canon (PointsTo_canon (sk := .int .i32) rfl (hsF.conseq (psep_emp_right _).mpr))
      have hprePCM : PCMSt m ((userauthAuthSpec prog.tags).pre (some (b, off.toInt.toNat), bv) [.ptr b off])
          (frameHalfPCM m (fun _ => False)) := by
        refine hsF.conseq (psep_pure_intro_left ⟨?_, hlim⟩ (Entails.refl _))
        rw [int64_ofInt_toInt_toNat hlo]
      obtain ⟨s0, hcs, hterm, hpost⟩ := exec_pcm_nonvoid (ok := fun _ => false)
        (by rw [hfns]; exact fn_userauth_auth) (by rw [hprotos]; exact proto_userauth_auth) rfl rfl rfl rfl
        hvalid (by decide) (fun _ _ => rfl) (fun _ h => by cases h) (fun _ h => by cases h)
        (fun _ h => by cases h) (coerceCallArgs_of_argsOk (by decide) hlen htyped) hprePCM trivial
        (fun rv _ _ hp _ => by obtain ⟨rfl, _⟩ := hp.elim_pure_left; exact ⟨_, castVal_int_self rfl, rfl⟩)
      refine ⟨s0, hcs, hterm.1, hterm, fun rv m' os' hstar => ?_⟩
      obtain ⟨hp, _, hfr⟩ := hpost rv m' os' hstar
      obtain ⟨rfl, _⟩ := hp.elim_pure_left
      let bv32 : BitVec 32 := bv
      have hresEq : Int32.ofBitVec (if (bv32 &&& 8#32 != 0) = true then 1 else 0) =
          if (bv32 &&& 8#32 != 0) = true then 1 else 0 := by
        by_cases h : bv32 &&& 8#32 = 0#32 <;> simp [h] <;> rfl
      exact ⟨⟨_, rfl⟩, Or.inr ⟨(by intro h; cases h), bv, readPath_of_frame_empty hrp hfr, hresEq⟩,
        hfr, globalsKept_of_frame_empty kept hfr⟩
  · -- 9. libssh2_agent_get_identity_path
    change args.length = 1 at hlen
    obtain ⟨p, rfl⟩ : ∃ p, args = [p] := by
      cases args with | nil => simp at hlen | cons a tl => cases tl with | nil => exact ⟨a, rfl⟩ | cons _ _ => simp at hlen
    have hfl : fieldLayout? prog.tags (.structTy "_LIBSSH2_AGENT") "identity_agent_path" = some (96, .ptr (.int .i8)) := by
      rw [htags]; exact fl_agent_path
    have hmp : memberPath? prog.tags (.structTy "_LIBSSH2_AGENT") ["identity_agent_path"] = some (96, .ptr (.int .i8)) := by
      simp [memberPath?, hfl]
    have hvalid : ∀ n, PCMFnValid prog strict emptyExt n "libssh2_agent_get_identity_path" (agentPathSpec prog.tags) :=
      PCMBodyValid.to_fnValid (by rw [hfns]; exact fn_agent_path) ⟨rfl, rfl, rfl⟩ (fun _ => agent_path_body hfl)
    rcases hpre with rfl | hobj
    · have hprePCM : PCMSt m ((agentPathSpec prog.tags).pre (none, .null) [.null]) (frameHalfPCM m (fun _ => False)) :=
        (of_frameHalf_emp m _).conseq (psep_pure_intro_left rfl (Entails.refl _) |>.trans (psep_emp_right _).mp)
      obtain ⟨s0, hcs, hterm, hpost⟩ := exec_pcm_nonvoid (ok := fun _ => false)
        (by rw [hfns]; exact fn_agent_path) (by rw [hprotos]; exact proto_agent_path) rfl rfl rfl rfl
        hvalid (by decide) (fun _ _ => rfl) (fun _ h => by cases h) (fun _ h => by cases h)
        (fun _ h => by cases h) (coerceCallArgs_of_argsOk (by decide) hlen htyped) hprePCM trivial
        (fun rv _ _ hp _ => by obtain ⟨rfl, _⟩ := (hp.conseq (psep_emp_right _).mpr).elim_pure_left; exact ⟨_, castVal_ptr_self rfl (Or.inl rfl), rfl⟩)
      refine ⟨s0, hcs, hterm.1, hterm, fun rv m' os' hstar => ?_⟩
      obtain ⟨hp, _, hfr⟩ := hpost rv m' os' hstar
      obtain ⟨rfl, _⟩ := (hp.conseq (psep_emp_right _).mpr).elim_pure_left
      exact ⟨Or.inl rfl, Or.inl ⟨rfl, rfl⟩, hfr, globalsKept_of_frame_empty kept hfr⟩
    · obtain ⟨b, off, blk, rfl, hmb, hin, hal, hall⟩ := hobj
      obtain ⟨v, _, _, hlo, hlim, hrp, _, hsF⟩ := of_structObj_field (allowed := fun _ => False)
        ⟨b, off, blk, rfl, hmb, hin, hal, hall⟩ hmp rfl (by rw [htags, sz_agent]; decide)
      have hvPtr : v = .null ∨ ∃ pb po, v = .ptr pb po :=
        val_ptr_of_canon (PointsTo_canon (sk := .ptr) rfl (hsF.conseq (psep_emp_right _).mpr))
      have hprePCM : PCMSt m ((agentPathSpec prog.tags).pre (some (b, off.toInt.toNat), v) [.ptr b off])
          (frameHalfPCM m (fun _ => False)) := by
        refine hsF.conseq (psep_pure_intro_left ⟨?_, hlim⟩ (Entails.refl _))
        rw [int64_ofInt_toInt_toNat hlo]
      obtain ⟨s0, hcs, hterm, hpost⟩ := exec_pcm_nonvoid (ok := fun _ => false)
        (by rw [hfns]; exact fn_agent_path) (by rw [hprotos]; exact proto_agent_path) rfl rfl rfl rfl
        hvalid (by decide) (fun _ _ => rfl) (fun _ h => by cases h) (fun _ h => by cases h)
        (fun _ h => by cases h) (coerceCallArgs_of_argsOk (by decide) hlen htyped) hprePCM trivial
        (fun rv _ _ hp _ => by obtain ⟨rfl, _⟩ := hp.elim_pure_left; exact ⟨_, castVal_ptr_self rfl hvPtr, rfl⟩)
      refine ⟨s0, hcs, hterm.1, hterm, fun rv m' os' hstar => ?_⟩
      obtain ⟨hp, _, hfr⟩ := hpost rv m' os' hstar
      obtain ⟨rfl, _⟩ := hp.elim_pure_left
      exact ⟨hvPtr, Or.inr ⟨(by intro h; cases h), readPath_of_frame_empty hrp hfr⟩, hfr,
        globalsKept_of_frame_empty kept hfr⟩
  · -- 10. ssh2_crypto_init
    obtain rfl : args = [] := List.eq_nil_of_length_eq_zero hlen
    have hprePCM : PCMSt m (cryptoInitSpec.pre () []) (frameHalfPCM m (fun _ => False)) :=
      (of_frameHalf_emp m _).conseq (psep_pure_intro_left rfl (Entails.refl _) |>.trans (psep_emp_right _).mp)
    have hvalid : ∀ n, PCMFnValid prog strict emptyExt n "ssh2_crypto_init" cryptoInitSpec :=
      PCMBodyValid.to_fnValid (by rw [hfns]; exact fn_crypto_init) ⟨rfl, rfl, rfl⟩ (fun _ => crypto_init_body)
    obtain ⟨s0, hcs, hterm, hpost⟩ := exec_pcm_void (ok := fun _ => false)
      (by rw [hfns]; exact fn_crypto_init) (by rw [hprotos]; exact proto_crypto_init) rfl rfl rfl rfl
      hvalid (by decide) (fun _ _ => rfl) (fun _ h => by cases h) (fun _ h => by cases h)
      (fun _ h => by cases h) (coerceCallArgs_of_argsOk (by decide) hlen htyped) hprePCM trivial
    refine ⟨s0, hcs, hterm.1, hterm, fun rv m' os' hstar => ?_⟩
    obtain ⟨rfl, _, hfr⟩ := hpost rv m' os' hstar
    exact ⟨rfl, trivial, hfr, globalsKept_of_frame_empty kept hfr⟩

end Libssh2.Proof.ChannelSftp
