import C99.Proof.InitNames
import Brotli.Proof.Context
import Brotli.Proof.Platform
import Brotli.Proof.Utf8Util
import Brotli.Proof.Encode
import Brotli.Proof.Transform
import VCGen.Stateless
import Brotli.Proof.Inferred
import Brotli.Proof.Inferred2

set_option maxRecDepth 32768

namespace Brotli.Proof
open C99 Machine C99.Sem C99.Spec C99.Proof VCGen VCGen.Call Brotli.Spec Brotli.Platform Brotli.DecStaticInit Brotli.Context

private theorem externals {gb sb str eb prog env m os} (hi : initProg Brotli.contractedFiles gb sb str eb = some (prog,env,m,os)) :
    (prog.fnStatics "BrotliDefaultAllocFunc" ++ prog.globalEnv).lookup "malloc" = none ∧
    (prog.fnStatics "BrotliDefaultFreeFunc" ++ prog.globalEnv).lookup "free" = none := by
  exact ⟨initProg_lookup_none _ _ hi (by decide) (by decide) (by cbv),
    initProg_lookup_none _ _ hi (by decide) (by decide) (by cbv)⟩

private theorem alloc_frame {m m' : Mem} {n rv} (h : Allocation m m' n rv) :
    FramePreserved m m' (fun b => m.blocks b = none ∧ rv = .ptr b 0) := by
  rcases h with ⟨_, same⟩ | ⟨b, blk, rfl, fresh, _, _, _, _, _, other⟩
  · exact FramePreserved.of_unchanged fun k _ => same k
  constructor
  · intro k live _
    apply other
    rintro rfl
    simp [fresh] at live
  · intro k data absent present outside
    by_cases same : k = b
    · exact False.elim (outside ⟨absent, by rw [same]⟩)
    · rw [other k same, absent] at present
      contradiction

private theorem free_frame {m m' : Mem} {addr} (ready : Freeable m addr) (h : Released m m' addr) :
    FramePreserved m m' (writes [addr]) := by
  rcases ready with rfl | ⟨b, blk, rfl, live, _⟩
  · exact FramePreserved.of_unchanged fun k _ => h.1 rfl k
  · have result := h.2 b rfl
    constructor
    · intro k _ outside
      apply result.2
      rintro rfl
      exact outside ⟨_, List.Mem.head _, rfl⟩
    · intro k data absent present _
      have ne : k ≠ b := by rintro rfl; rw [live] at absent; contradiction
      rw [result.2 k ne, absent] at present
      contradiction

private theorem calls : Goal.calls := by
  refine ⟨⟨fun _ => 0, fun _ => 0, fun _ => 0, 0, by first | rfl | cbv⟩, ?_⟩
  intro gb sb str eb prog env m0 os0 init c hc
  have link := initProg_progOfTUs init
  have names := externals init
  have hm : prog.fns "malloc" = none := by rw [link.2.1]; rfl
  have hf : prog.fns "free" = none := by rw [link.2.1]; rfl
  change c ∈ [BrotliDefaultAllocFunc_contract, BrotliDefaultFreeFunc_contract, BrotliDecoderEnsureStaticInit_contract] at hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl
  case inl =>
    intro m os args _ len typed _
    have two : args.length = 2 := len
    obtain ⟨u, v, rfl⟩ := (show ∃ a b, args = [a, b] from ⟨_, _, List.eq_getElem_of_length_eq_two args two⟩)
    have hu := typed _ _ (List.Mem.head (as := [_]))
    obtain ⟨n, rfl⟩ := typed _ _ (List.Mem.tail _ (List.Mem.head (as := [])))
    have fn : prog.fns "BrotliDefaultAllocFunc" = some platformTU_fn_BrotliDefaultAllocFunc := by rw [link.2.1]; rfl
    have sig : prog.fnProtos "BrotliDefaultAllocFunc" = some (platformTU_fn_BrotliDefaultAllocFunc.retTy,
        platformTU_fn_BrotliDefaultAllocFunc.params.map (·.ty), false) := by rw [link.2.2.1]; rfl
    have call : ∃ s, callState prog env m os "BrotliDefaultAllocFunc" [u, .int .u64 n] = some s := by
      unfold callState; rw [sig]; exact ⟨_, rfl⟩
    obtain ⟨s, hs⟩ := call
    have wp := WPTerm.callState_of_vcFn (fn := platformTU_fn_BrotliDefaultAllocFunc)
      fn sig rfl (erase_annotateCStmt {} _)
      (by intro p h; simp [platformTU_fn_BrotliDefaultAllocFunc] at h; rcases h with rfl | rfl <;> rfl)
      (Or.inr ⟨rfl, fun _ _ _ rv _ _ h => by
        rcases h with ⟨hn, _⟩ | ⟨b, _, hp, _⟩
        · exact Or.inl hn
        · exact Or.inr ⟨b, 0, hp⟩⟩)
      (fun _ _ _ _ _ _ _ _ same h => by
        rcases h with ⟨hr, eq⟩ | ⟨b, blk, hr, fresh, live, kind, perm, size, align, other⟩
        · exact Or.inl ⟨hr, fun k => (same k).trans (eq k)⟩
        · exact Or.inr ⟨b, blk, hr, fresh, (same b).trans live, kind, perm, size, align,
            fun k ne => (same k).trans (other k ne)⟩)
      (alloc_body prog hm hf u n (by rw [link.2.2.1]; rfl) (by rw [link.1]; cbv) names.1)
      rfl (by intro pv h; simp [platformTU_fn_BrotliDefaultAllocFunc] at h
              rcases h with rfl | rfl
              · exact hu
              · exact ⟨_, rfl⟩) rfl hs
    refine ⟨s, hs, wp.safe, wp.terminatesSafely, ?_⟩
    intro rv m' os' hr
    have h := wp.post hr
    have rt : ValHasCTy (.ptr .void) rv := by
      rcases h with ⟨hn, _⟩ | ⟨b, _, hp, _⟩
      · exact Or.inl hn
      · exact Or.inr ⟨b, 0, hp⟩
    exact ⟨rt, h, (alloc_frame h).mono (fun _ allowed => Or.inr ⟨rfl, allowed⟩)⟩
  case inr.inl =>
    intro m os args _ len typed pre
    have two : args.length = 2 := len
    obtain ⟨u, addr, rfl⟩ := (show ∃ a b, args = [a, b] from ⟨_, _, List.eq_getElem_of_length_eq_two args two⟩)
    have hu := typed _ _ (List.Mem.head (as := [_]))
    have ha := typed _ _ (List.Mem.tail _ (List.Mem.head (as := [])))
    have ready : Freeable m addr := pre
    have fn : prog.fns "BrotliDefaultFreeFunc" = some platformTU_fn_BrotliDefaultFreeFunc := by rw [link.2.1]; rfl
    have sig : prog.fnProtos "BrotliDefaultFreeFunc" = some (platformTU_fn_BrotliDefaultFreeFunc.retTy,
        platformTU_fn_BrotliDefaultFreeFunc.params.map (·.ty), false) := by rw [link.2.2.1]; rfl
    have call : ∃ s, callState prog env m os "BrotliDefaultFreeFunc" [u, addr] = some s := by
      unfold callState; rw [sig]; exact ⟨_, rfl⟩
    obtain ⟨s, hs⟩ := call
    have wp := WPTerm.callState_of_vcFn (fn := platformTU_fn_BrotliDefaultFreeFunc)
      fn sig rfl (erase_annotateCStmt {} _)
      (by intro p h; simp [platformTU_fn_BrotliDefaultFreeFunc] at h; rcases h with rfl | rfl <;> rfl)
      (Or.inl ⟨rfl, fun _ _ _ _ _ _ h => h.1⟩)
      (fun _ _ _ _ _ _ _ _ same h => ⟨h.1, fun hn k => (same k).trans (h.2.1 hn k),
        fun b hp => ⟨(same b).trans (h.2.2 b hp).1, fun k ne => (same k).trans ((h.2.2 b hp).2 k ne)⟩⟩)
      (free_body prog hm hf u addr (by rw [link.2.2.1]; rfl) (by rw [link.1]; cbv) names.2)
      rfl (by intro pv h; simp [platformTU_fn_BrotliDefaultFreeFunc] at h
              rcases h with rfl | rfl
              · exact hu
              · exact ha) ⟨rfl, ready⟩ hs
    refine ⟨s, hs, wp.safe, wp.terminatesSafely, ?_⟩
    intro rv m' os' hr
    obtain ⟨rfl, h⟩ := wp.post hr
    exact ⟨rfl, h, (free_frame ready h).mono fun _ allowed => Or.inl allowed⟩
  case inr.inr =>
    apply statelessCall_of_constQuery (c := BrotliDecoderEnsureStaticInit_contract) (fn := initTU_fn_BrotliDecoderEnsureStaticInit) (v := .int .i32 1)
      (by rw [link.2.1]; rfl) (by rw [link.2.2.1]; rfl) rfl rfl rfl rfl rfl
      ⟨_, rfl⟩ ⟨_, rfl⟩ (by intros; rfl)
    intro m os args _ _ ha
    subst args
    dsimp only [initTU_fn_BrotliDecoderEnsureStaticInit, annotateCStmt, annotateCStmtAux,
      annotateCStmtListAux, fnEntryState, fnEntryPost]
    vc_unfold
    vc_unfold
    decide

theorem safety : Goal.safety := ⟨calls, contextLookup⟩

end Brotli.Proof
