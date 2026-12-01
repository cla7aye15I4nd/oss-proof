import C99.Proof.InitNames
import Libidn2.Safety
import VCGen.Call
import VCGen.AutoCore
import VCGen.LibcSpecs

namespace Libidn2.Proof

open C99 Machine C99.Sem C99.Spec C99.Proof VCGen VCGen.Call Libidn2.Spec Libidn2.Free

private def freeSpecs (prog : Prog) (hf : prog.fns "free" = none) :
    SpecEnv prog strict Libc.ExtStep
  | "free" => some (freeSpec hf fun _ _ _ _ => Iff.rfl)
  | _ => none

private theorem free_body (prog : Prog) (hf : prog.fns "free" = none) (ptr : Val)
    (hp : prog.fnProtos "free" = some (.void, [.ptr .void], false))
    (noEnum : enumConst? prog.tags "free" = none)
    (symbol : (prog.fnStatics "idn2_free" ++ prog.globalEnv).lookup "free" = none) :
    vcFn prog strict (freeSpecs prog hf) freeTU_fn_idn2_free
      (annotateCStmt {} freeTU_fn_idn2_free.body)
      (fun m _ args => args = [ptr] ∧ Freeable m ptr)
      (fun m _ _ rv m' _ => rv = .void ∧ Released m m' ptr) := by
  intro m os args ht _ ha
  obtain ⟨rfl, ready⟩ := ha
  have ptrTyped := ht _ (List.Mem.head (as := []))
  change ptr = .null ∨ ∃ b off, ptr = .ptr b off at ptrTyped
  have castArgs : coerceCallArgs m [.ptr .void] false [(ptr, .ptr .void)] = some [ptr] := by
    rcases ptrTyped with rfl | ⟨b, off, rfl⟩ <;> rfl
  have definedPtr : ptr ≠ .undef := by
    rcases ptrTyped with rfl | ⟨b, off, rfl⟩ <;> intro h <;> cases h
  dsimp only [freeTU_fn_idn2_free, annotateCStmt, annotateCStmtAux, annotateCStmtListAux,
    fnEntryState, fnEntryPost, List.take_succ_cons, List.take_zero, List.length_cons,
    List.length_nil]
  vc_unfold
  vc_unfold
  vc_unfold
  simp only [symbol, noEnum, hp, Option.map_some, freeSpecs, freeSpec, CallSpec.of_ext]
  vc_unfold
  vc_unfold
  refine ⟨definedPtr, ?_⟩
  rw [castArgs]
  constructor
  · rcases ready with rfl | ⟨b, blk, rfl, live, kind⟩
    · exact Or.inl rfl
    · exact Or.inr ⟨b, rfl, blk, live, kind⟩
  · intro rv m' os' post
    exact ⟨fun h => post.2.2.2.1 (by rw [h]), fun b h => post.2.2.2.2 b (by rw [h])⟩

private theorem free_frame {m m' : Mem} {ptr : Val} (ready : Freeable m ptr)
    (h : Released m m' ptr) :
    FramePreserved m m' (writes [ptr]) := by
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

theorem safety : Goal.safety := by
  refine ⟨⟨fun _ => 0, fun _ => 0, fun _ => 0, 0, by first | rfl | cbv⟩, ?_⟩
  intro gb sb str eb prog env m0 os0 init c hc
  have link := initProg_progOfTUs init
  have hf : prog.fns "free" = none := by rw [link.2.1]; rfl
  have symbol : (prog.fnStatics "idn2_free" ++ prog.globalEnv).lookup "free" = none :=
    initProg_lookup_none _ _ init (by decide) (by decide) (by cbv)
  have contracts : Libidn2.allContracts = [idn2_free_contract] := rfl
  rw [contracts, List.mem_singleton] at hc
  subst c
  intro m os args _ len typed pre
  have h1 : args.length = 1 := len
  obtain ⟨ptr, rfl⟩ : ∃ v, args = [v] := by
    cases args with
    | nil => simp at h1
    | cons a tl =>
      cases tl with
      | nil => exact ⟨a, rfl⟩
      | cons _ _ => simp at h1
  have hp := typed _ _ (List.Mem.head (as := []))
  have ready : Freeable m ptr := pre
  have fn : prog.fns "idn2_free" = some freeTU_fn_idn2_free := by rw [link.2.1]; rfl
  have sig : prog.fnProtos "idn2_free" = some (freeTU_fn_idn2_free.retTy,
      freeTU_fn_idn2_free.params.map (·.ty), false) := by rw [link.2.2.1]; rfl
  have call : ∃ s, callState prog env m os "idn2_free" [ptr] = some s := by
    unfold callState; rw [sig]; exact ⟨_, rfl⟩
  obtain ⟨s, hs⟩ := call
  have wp := WPTerm.callState_of_vcFn (fn := freeTU_fn_idn2_free)
    fn sig rfl (erase_annotateCStmt {} _)
    (fun p h => by
      change p ∈ [⟨"ptr", .ptr .void⟩] at h
      rw [List.mem_singleton] at h; subst p; rfl)
    (Or.inl ⟨rfl, fun _ _ _ _ _ _ h => h.1⟩)
    (fun _ _ _ _ _ _ _ _ same h => ⟨h.1, fun hn k => (same k).trans (h.2.1 hn k),
      fun b hptr => ⟨(same b).trans (h.2.2 b hptr).1, fun k ne => (same k).trans ((h.2.2 b hptr).2 k ne)⟩⟩)
    (free_body prog hf ptr (by rw [link.2.2.1]; rfl) (by rw [link.1]; cbv) symbol)
    rfl (fun pv h => by
      change pv ∈ [(⟨"ptr", .ptr .void⟩, ptr)] at h
      rw [List.mem_singleton] at h; subst pv; exact hp)
    ⟨rfl, ready⟩ hs
  refine ⟨s, hs, wp.safe, wp.terminatesSafely, ?_⟩
  intro rv m' os' hr
  obtain ⟨rfl, h⟩ := wp.post hr
  exact ⟨rfl, h, (free_frame ready h).mono fun _ allowed => Or.inl allowed⟩

end Libidn2.Proof
