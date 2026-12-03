import Libssh2.Proof.Init
import Libssh2.Proof.Inferred
import Libssh2.Proof.Session
import Libssh2.Proof.ChannelSftp
import Libssh2.Proof.Misc
import Libssh2.Proof.TimingsafeBcmp
import VCGen.AutoCore
import Libssh2.Proof.Inferred2

namespace Libssh2.Proof

open C99 Machine C99.Sem C99.Spec C99.Proof VCGen VCGen.Call Libssh2.Spec Libssh2.Version

private theorem version_literal (m : Mem) (b : BlockId) (hle : m.nextBlock ≤ b) (base : UInt64)
    (hsz : VersionString.utf8ByteSize + 1 < ptrDiffLimit) :
    let m' := allocAt m b hle (VersionString.utf8ByteSize + 1) 1 .ro .global base
      (fun i => .byte ((VersionString.toUTF8[i]?).getD 0)) hsz (by decide) (Nat.mod_one _)
    ConstCString m' VersionString (.ptr b 0) ∧ FramePreserved m m' (fun _ => False) := by
  dsimp only
  constructor
  · exact ⟨b, _, rfl, allocAt_blocks_eq .., rfl, rfl, rfl, fun _ _ => rfl, rfl⟩
  · constructor
    · intro old present _
      apply allocAt_blocks_ne
      rintro rfl
      simp [m.fresh _ hle] at present
    · intro new blk absent live _
      by_cases h : new = b
      · subst new
        rw [allocAt_blocks_eq] at live
        cases live
        exact ⟨rfl, rfl⟩
      · rw [allocAt_blocks_ne (hne := h), absent] at live
        cases live

private theorem version_body (prog : Prog) (n : BitVec IntKind.i32.bits) :
    vcFn prog strict (SpecEnv.empty prog strict Libc.ExtStep) versionTU_fn_libssh2_version
      (annotateCStmt {} versionTU_fn_libssh2_version.body)
      (fun _ _ args => args = [.int .i32 n])
      (fun m _ _ rv m' _ => VersionResult m' (Int32.ofBitVec n) rv ∧
        FramePreserved m m' (fun _ => False)) := by
  intro m os args _ _ hargs
  subst args
  dsimp only [versionTU_fn_libssh2_version, annotateCStmt, annotateCStmtAux, annotateCStmtListAux,
    fnEntryState, fnEntryPost, List.length_cons, List.length_nil, List.take_succ_cons,
    List.take_zero, List.zip, List.zipWith, List.reverse, List.reverseAux, List.map]
  vc_unfold
  vc_unfold
  vc_unfold
  vc_unfold
  rw [show (BitVec.ofInt IntKind.i32.bits 68353).toInt = (68353 : Int) from rfl]
  by_cases h : n.toInt ≤ 68353
  · constructor
    · intro _
      refine ⟨by decide, ?_⟩
      intro b hle base
      have hlit := version_literal m b hle base (by decide)
      refine ⟨?_, hlit.2⟩
      unfold VersionResult
      change (if n.toInt ≤ 68353 then _ else _)
      simp [h]
      exact hlit.1
    · intro hc
      simp_all [IntKind.bits]
  · constructor
    · intro hc
      simp [h] at hc
    · intro _
      refine ⟨?_, FramePreserved.of_unchanged (fun _ _ => rfl)⟩
      unfold VersionResult
      change (if n.toInt ≤ 68353 then _ else _)
      simp [h]

private theorem crypto_engine_body (prog : Prog)
    (hlu : (prog.fnStatics "libssh2_crypto_engine" ++ prog.globalEnv).lookup "libssh2_openssl" = none)
    (henum : enumConst? prog.tags "libssh2_openssl" = some 1) :
    vcFn prog strict (SpecEnv.empty prog strict Libc.ExtStep) versionTU_fn_libssh2_crypto_engine
      (annotateCStmt {} versionTU_fn_libssh2_crypto_engine.body)
      (fun _ _ args => args = [])
      (fun m _ _ rv m' _ => rv = .int .u32 1 ∧ ∀ b, m'.blocks b = m.blocks b) := by
  intro m os args _ _ hargs
  subst args
  dsimp only [versionTU_fn_libssh2_crypto_engine, annotateCStmt, annotateCStmtAux,
    annotateCStmtListAux, fnEntryState, fnEntryPost]
  vc_unfold
  vc_unfold
  rw [hlu, henum]
  exact ⟨rfl, fun _ => rfl⟩

private theorem build_options_body (prog : Prog) (m0 : Mem) (errno : BlockId)
    (hlu : (prog.fnStatics "libssh2_build_options" ++ prog.globalEnv).lookup "ssh2_build_options" = some (1, strPtrTy))
    (hread : ∀ m, GlobalsKept errno m0 m →
      (∃ blk, m.blocks 1 = some blk) ∧ readVal prog.tags m 1 0 strPtrTy = some (.ptr 2 0)) :
    vcFn prog strict (SpecEnv.empty prog strict Libc.ExtStep) versionTU_fn_libssh2_build_options
      (annotateCStmt {} versionTU_fn_libssh2_build_options.body)
      (fun m _ args => args = [] ∧ GlobalsKept errno m0 m)
      (fun m _ _ rv m' _ => rv = .ptr 2 0 ∧ ∀ b, m'.blocks b = m.blocks b) := by
  intro m os args _ _ ⟨hargs, kept⟩
  subst args
  dsimp only [versionTU_fn_libssh2_build_options, annotateCStmt, annotateCStmtAux,
    annotateCStmtListAux, fnEntryState, fnEntryPost]
  vc_unfold
  vc_unfold
  rw [hlu]
  obtain ⟨hlive, hval⟩ := hread m kept
  dsimp only
  rw [hval]
  exact ⟨rfl, hlive, rfl, fun _ => rfl⟩

private theorem globalsKept_of_frame {errno : BlockId} {m0 m m' : Mem}
    (kept : GlobalsKept errno m0 m) (hframe : FramePreserved m m' (fun _ => False)) :
    GlobalsKept errno m0 m' := by
  intro b blk hb hne hk
  have hm := kept b blk hb hne hk
  have hsome : (m.blocks b).isSome = true := by simp [hm]
  exact (hframe.1 b hsome (fun h => h)).trans hm

theorem safety : Goal.safety := by
  refine ⟨init_exists, ?_⟩
  intro gb sb str eb prog env m0 os0 hi c hc m os args kept hlen htyped hpre
  obtain ⟨htags, hfns, hprotos, _⟩ := VCGen.Call.initProg_progOfTUs hi
  have hmem : c ∈ Libssh2.Version.versionTUContracts ∨
      c ∈ (Libssh2.Session.sourceTUContracts ++ Libssh2.Keepalive.sourceTUContracts) ∨
      c ∈ Libssh2.Misc.sourceTUContracts ∨
      c ∈ (Libssh2.Channel.sourceTUContracts ++ Libssh2.Sftp.sourceTUContracts ++
           Libssh2.Userauth.sourceTUContracts ++ Libssh2.Agent.sourceTUContracts ++
           Libssh2.Openssl.sourceTUContracts) := by
    change c ∈ Libssh2.Version.versionTUContracts ++ Libssh2.Session.sourceTUContracts ++
        Libssh2.Keepalive.sourceTUContracts ++ Libssh2.Misc.sourceTUContracts ++
        Libssh2.Channel.sourceTUContracts ++ Libssh2.Sftp.sourceTUContracts ++
        Libssh2.Userauth.sourceTUContracts ++ Libssh2.Agent.sourceTUContracts ++
        Libssh2.Openssl.sourceTUContracts at hc
    simp only [List.mem_append] at hc ⊢
    rcases hc with (((((((h | h) | h) | h) | h) | h) | h) | h) | h
    · exact Or.inl h
    · exact Or.inr (Or.inl (Or.inl h))
    · exact Or.inr (Or.inl (Or.inr h))
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl h))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inl (Or.inl (Or.inl (Or.inr h))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inl (Or.inl (Or.inr h)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inl (Or.inr h))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr h)))
  rcases hmem with hcV | hcS | hcM | hcC
  · obtain ⟨hf1, hp1, hf2, hp2, hf3, hp3, hluE, henum, hluO, hreadO, hstrO⟩ := init_version_facts hi
    change c ∈ [libssh2_version_contract, libssh2_crypto_engine_contract, libssh2_build_options_contract] at hcV
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hcV
    rcases hcV with rfl | rfl | rfl
    · have h1 : args.length = 1 := hlen
      obtain ⟨v, rfl⟩ : ∃ v, args = [v] := by
        cases args with
        | nil => simp at h1
        | cons a tl =>
          cases tl with
          | nil => exact ⟨a, rfl⟩
          | cons _ _ => simp at h1
      obtain ⟨n, rfl⟩ := htyped _ _ (List.Mem.head (as := []))
      have hcall : callState prog env m os "libssh2_version" [.int .i32 n] =
          some (.running (.expr (.ret (.rval (.int .i32 n) .void)
            [.callArgF "libssh2_version" (.fnPtr versionTU_fn_libssh2_version.retTy [.int .i32] false) [] []])
            .returnVal []) env [] m os (.stop versionTU_fn_libssh2_version.retTy)) := by
        unfold callState; rw [hp1]; rfl
      have wp := WPTerm.callState_of_vcFn (fn := versionTU_fn_libssh2_version) hf1 hp1 rfl
        (erase_annotateCStmt {} _) (fun p h => by
          change p ∈ [⟨"req_version_num", .int .i32⟩] at h
          rw [List.mem_singleton] at h; subst p; rfl)
        (Or.inr ⟨rfl, fun _ _ _ rv _ _ h => by
          have hv := h.1
          unfold VersionResult at hv
          split at hv
          · obtain ⟨b, _, rfl, _⟩ := hv; exact Or.inr ⟨b, 0, rfl⟩
          · exact Or.inl hv⟩)
        (fun _ _ _ _ _ _ _ _ eq h => by
          refine ⟨?_, h.2.of_blocks_eq eq⟩
          have hv := h.1
          unfold VersionResult at hv ⊢
          by_cases hle : (Int32.ofBitVec n).toInt ≤ 0x010b01
          · simp only [hle, ↓reduceIte] at hv ⊢
            obtain ⟨b, blk, rfl, live, hk, hp, hsz, hbytes, hnul⟩ := hv
            exact ⟨b, blk, rfl, (eq b).trans live, hk, hp, hsz, hbytes, hnul⟩
          · simp only [hle, ↓reduceIte] at hv ⊢
            exact hv)
        (version_body prog n) rfl (fun pv h => by
          change pv ∈ [(⟨"req_version_num", .int .i32⟩, .int .i32 n)] at h
          rw [List.mem_singleton] at h; subst pv; exact ⟨n, rfl⟩) rfl hcall
      refine ⟨_, hcall, wp.safe, wp.terminatesSafely, ?_⟩
      intro rv m' os' hr
      obtain ⟨hpost, hframe⟩ := wp.post hr
      refine ⟨?_, hpost, hframe, globalsKept_of_frame kept hframe⟩
      unfold VersionResult at hpost
      split at hpost
      · obtain ⟨b, _, rfl, _⟩ := hpost; exact Or.inr ⟨b, 0, rfl⟩
      · exact Or.inl hpost
    · obtain rfl : args = [] := List.eq_nil_of_length_eq_zero hlen
      have hcall : ∃ s, callState prog env m os "libssh2_crypto_engine" [] = some s := by
        unfold callState; rw [hp2]; exact ⟨_, rfl⟩
      obtain ⟨s, hcs⟩ := hcall
      have wp := WPTerm.callState_of_vcFn (fn := versionTU_fn_libssh2_crypto_engine) hf2 hp2 rfl
        (erase_annotateCStmt {} _) (by simp [versionTU_fn_libssh2_crypto_engine])
        (Or.inr ⟨rfl, fun _ _ _ rv _ _ h => by rw [h.1]; exact ⟨1, rfl⟩⟩)
        (fun _ _ _ _ _ _ _ _ eq h => ⟨h.1, fun b => (eq b).trans (h.2 b)⟩)
        (crypto_engine_body prog hluE henum) rfl (by simp) rfl hcs
      refine ⟨s, hcs, wp.safe, wp.terminatesSafely, ?_⟩
      intro rv m' os' hr
      obtain ⟨rfl, heq⟩ := wp.post hr
      have hframe : FramePreserved m m' (fun _ => False) := FramePreserved.of_unchanged (fun b _ => heq b)
      exact ⟨⟨1, rfl⟩, rfl, hframe, globalsKept_of_frame kept hframe⟩
    · obtain rfl : args = [] := List.eq_nil_of_length_eq_zero hlen
      have hcall : ∃ s, callState prog env m os "libssh2_build_options" [] = some s := by
        unfold callState; rw [hp3]; exact ⟨_, rfl⟩
      obtain ⟨s, hcs⟩ := hcall
      have wp := WPTerm.callState_of_vcFn (fn := versionTU_fn_libssh2_build_options) hf3 hp3 rfl
        (erase_annotateCStmt {} _) (by simp [versionTU_fn_libssh2_build_options])
        (Or.inr ⟨rfl, fun _ _ _ rv _ _ h => by rw [h.1]; exact Or.inr ⟨2, 0, rfl⟩⟩)
        (fun _ _ _ _ _ _ _ _ eq h => ⟨h.1, fun b => (eq b).trans (h.2 b)⟩)
        (build_options_body prog m0 os0.errnoBlk hluO hreadO) rfl (by simp) ⟨rfl, kept⟩ hcs
      refine ⟨s, hcs, wp.safe, wp.terminatesSafely, ?_⟩
      intro rv m' os' hr
      obtain ⟨rfl, heq⟩ := wp.post hr
      have hframe : FramePreserved m m' (fun _ => False) := FramePreserved.of_unchanged (fun b _ => heq b)
      have kept' := globalsKept_of_frame kept hframe
      exact ⟨Or.inr ⟨2, 0, rfl⟩, hstrO m' kept', hframe, kept'⟩
  · obtain ⟨hluSB, henumSB⟩ := init_lookup_none_set_blocking hi
    exact Libssh2.Proof.Session.session_keepalive_contracts htags hfns hprotos hluSB henumSB c hcS m os args kept hlen htyped hpre
  · exact Libssh2.Proof.Misc.misc_contracts htags hfns hprotos c hcM m os args kept hlen htyped hpre
  · exact Libssh2.Proof.ChannelSftp.channel_sftp_contracts htags hfns hprotos c hcC m os args kept hlen htyped hpre

end Libssh2.Proof
