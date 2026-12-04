import Nghttp2.Proof.ObjectLinkage
import Nghttp2.Proof.Init
import Nghttp2.Proof.Callbacks
import Nghttp2.Proof.Option
import Nghttp2.Proof.Simple
import Nghttp2.Proof.Stream
import Nghttp2.Proof.CheckAuthority
import Nghttp2.Proof.DataStructs
import Nghttp2.Proof.OutboundItem
import Nghttp2.Proof.Frame
import Nghttp2.Proof.MemBufSubmit
import Nghttp2.Proof.HelperCore
import Nghttp2.Proof.HttpCore
import Nghttp2.Proof.SessionCore
import Nghttp2.Proof.Lws
import VCGen.AutoCore
import Nghttp2.Proof.Inferred

namespace Nghttp2.Proof

open C99 Machine C99.Sem C99.Spec C99.Proof VCGen VCGen.Call Nghttp2.Spec Nghttp2.Version

private def answer (n : BitVec IntKind.i32.bits) : Val :=
  if n.toInt > 0x01475a then .null else .ptr 1 0

private theorem version_body (prog : Prog) (n : BitVec IntKind.i32.bits)
    (lookup : (prog.fnStatics "nghttp2_version" ++ prog.globalEnv).lookup "version" = some (1, versionTy)) :
    vcFn prog strict (SpecEnv.empty prog strict Libc.ExtStep) versionTU_fn_nghttp2_version
      (annotateCStmt {} versionTU_fn_nghttp2_version.body)
      (fun _ _ args => args = [.int .i32 n])
      (fun m _ _ rv m' _ => rv = answer n ∧ ∀ b, m'.blocks b = m.blocks b) := by
  intro m os args _ _ hargs
  subst args
  dsimp only [versionTU_fn_nghttp2_version, annotateCStmt, annotateCStmtAux, annotateCStmtListAux,
    fnEntryState, fnEntryPost, List.length_cons, List.length_nil, List.take_succ_cons,
    List.take_zero, List.zip, List.zipWith, List.reverse, List.reverseAux, List.map]
  vc_unfold
  vc_unfold
  vc_unfold
  vc_unfold
  rw [lookup]
  rw [show (BitVec.ofInt IntKind.i32.bits 83802).toInt = (83802 : Int) from rfl]
  by_cases h : n.toInt > 83802 <;> simp_all [answer, IntKind.bits]

private theorem version_calls {gb sb str eb prog env m0 os0}
    (hi : initProg Nghttp2.contractedFiles gb sb str eb = some (prog, env, m0, os0))
    (c : FnContract Unit) (hc : c ∈ versionTUContracts)
    (m : Mem) (kept : GlobalsKept os0.errnoBlk m0 m) (os : OSState) (args : List Val)
    (hlen : args.length = c.paramTys.length)
    (hty : ∀ ty a, (ty, a) ∈ c.paramTys.zip args → ValHasCTy ty a) :
    ∃ s, callState prog env m os c.fnName args = some s ∧
      Safe prog strict Libc.ExtStep s ∧
      TerminatesSafely prog strict Libc.ExtStep s ∧
      ∀ rv m' os', Star (Step prog strict Libc.ExtStep) s (.returned rv m' os') →
        (c.fnName = "nghttp2_version" → rv = .null ∨ ∃ b ty,
          (prog.fnStatics c.fnName ++ prog.globalEnv).lookup "version" = some (b, ty) ∧ rv = .ptr b 0) ∧
        ValHasCTy c.retTy rv ∧
        c.post prog.tags (LibGlobals os0.errnoBlk m0) () m args rv m' () ∧
        FramePreserved m m' (c.modSet prog.tags (LibGlobals os0.errnoBlk m0) () m args) ∧
        GlobalsKept os0.errnoBlk m0 m' := by
  simp only [versionTUContracts, List.mem_singleton] at hc
  subst c
  dsimp only [nghttp2_version_contract] at hlen hty ⊢
  rcases args with _ | ⟨arg0, _ | _⟩ <;> try cases hlen
  obtain ⟨n, rfl⟩ : ∃ n, arg0 = .int .i32 n := by
    simpa [ValHasCTy, CTy.unqual] using hty _ _ (List.Mem.head _)
  obtain ⟨hf, hp, lookup, info⟩ := init_facts hi
  have hc : ∃ s, callState prog env m os "nghttp2_version" [.int .i32 n] = some s := by
    unfold callState; rw [hp]; exact ⟨_, rfl⟩
  obtain ⟨s, hcall⟩ := hc
  refine ⟨s, hcall, ?_⟩
  have wp := WPTerm.callState_of_vcFn (fn := versionTU_fn_nghttp2_version) hf hp rfl
    (erase_annotateCStmt {} _) (fun p h => by
      change p ∈ [⟨"least_version", .int .i32⟩] at h
      rw [List.mem_singleton] at h
      subst p; rfl)
    (Or.inr ⟨rfl, fun _ _ _ rv _ _ h => by
      rw [h.1]; unfold answer; split
      · exact Or.inl rfl
      · exact Or.inr ⟨_, _, rfl⟩⟩)
    (fun _ _ _ _ _ _ _ _ heq h => ⟨h.1, fun b => (heq b).trans (h.2 b)⟩)
    (version_body prog n lookup) (by rfl) (fun pv h => by
      change pv ∈ [(⟨"least_version", .int .i32⟩, .int .i32 n)] at h
      rw [List.mem_singleton] at h
      subst pv; exact ⟨n, rfl⟩) rfl hcall
  refine ⟨wp.safe, wp.terminatesSafely, ?_⟩
  intro rv m' os' hr
  obtain ⟨rfl, unchanged⟩ := wp.post hr
  have kept' : GlobalsKept os0.errnoBlk m0 m' :=
    fun b blk hb hne hk => (unchanged b).trans (kept b blk hb hne hk)
  have hretTy : ValHasCTy (.ptr (.typedef "nghttp2_info" (.structTy "nghttp2_info"))) (answer n) := by
    unfold answer; split
    · exact Or.inl rfl
    · exact Or.inr ⟨1, 0, rfl⟩
  refine ⟨?_, hretTy, ?_, FramePreserved.of_unchanged (fun b _ => unchanged b), kept'⟩
  · intro _
    unfold answer; split
    · exact Or.inl rfl
    · exact Or.inr ⟨1, versionTy, lookup, rfl⟩
  change VersionResult prog.tags m' (Int32.ofBitVec n) (answer n)
  unfold VersionResult answer
  change (if n.toInt > 83802 then _ else _)
  split <;> rename_i h
  · simp
  · simpa [h] using info m' kept'

theorem safety : Goal.safety := by
  refine ⟨init_exists, ?_⟩
  intro gb sb str eb prog env m0 os0 hi c hc m kept os args hlen hty hpre
  obtain ⟨_, _, rfl⟩ := init_linked hi
  simp only [Nghttp2.allContracts, List.mem_append] at hc
  rcases hc with (((((((((((((((((((hc | hc) | hc) | hc) | hc) | hc) | hc) | hc) | hc) | hc) | hc) | hc) | hc) | hc) | hc) | hc) | hc) | hc) | hc) | hc) | hc
  · exact version_calls hi c hc m kept os args hlen hty
  · exact Simple.debug_calls hi c hc m kept os args hlen hty hpre
  · exact Callbacks.callbacks_calls hi c hc m kept os args hlen hty hpre
  · exact Option.option_calls hi c hc m kept os args hlen hty hpre
  · exact Simple.prioritySpec_calls hi c hc m kept os args hlen hty hpre
  · exact Simple.ratelim_calls hi c hc m kept os args hlen hty hpre
  · exact Simple.extpri_calls hi c hc m kept os args hlen hty hpre
  · exact Stream.stream_calls hi c hc m kept os args hlen hty hpre
  · exact DataStructs.rcbuf_calls hi c hc m kept os args hlen hty hpre
  · exact DataStructs.pq_calls hi c hc m kept os args hlen hty hpre
  · exact DataStructs.queue_calls hi c hc m kept os args hlen hty hpre
  · exact DataStructs.map_calls hi c hc m kept os args hlen hty hpre
  · exact DataStructs.hdHuffman_calls hi c hc m kept os args hlen hty hpre
  · exact OutboundItem.outboundItem_calls hi c hc m kept os args hlen hty hpre
  · exact Frame.frame_calls hi c hc m kept os args hlen hty hpre
  · exact MemBufSubmit.mem_calls hi c hc m kept os args hlen hty hpre
  · exact MemBufSubmit.buf_calls hi c hc m kept os args hlen hty hpre
  · simp only [Lib.Session.sessionTUContracts, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact MemBufSubmit.session_calls hi _ (by simp) m kept os args hlen hty hpre
    · exact SessionCore.session_calls_new hi _ (by simp) m kept os args hlen hty hpre
    · exact SessionCore.session_calls_new hi _ (by simp) m kept os args hlen hty hpre
    · exact SessionCore.session_calls_new hi _ (by simp) m kept os args hlen hty hpre
    · exact SessionCore.session_calls_new hi _ (by simp) m kept os args hlen hty hpre
    · exact SessionCore.session_calls_new hi _ (by simp) m kept os args hlen hty hpre
    · exact SessionCore.session_calls_new hi _ (by simp) m kept os args hlen hty hpre
    · exact SessionCore.session_calls_new hi _ (by simp) m kept os args hlen hty hpre
    · exact MemBufSubmit.session_calls hi _ (by simp) m kept os args hlen hty hpre
    · exact SessionCore.session_calls_new hi _ (by simp) m kept os args hlen hty hpre
    · exact MemBufSubmit.session_calls hi _ (by simp) m kept os args hlen hty hpre
    · exact MemBufSubmit.session_calls hi _ (by simp) m kept os args hlen hty hpre
  · exact MemBufSubmit.submit_calls hi c hc m kept os args hlen hty hpre
  · exact HelperCore.helper_calls hi c hc m kept os args hlen hty hpre
  · exact HttpCore.http_calls hi c hc m kept os args hlen hty hpre

end Nghttp2.Proof
