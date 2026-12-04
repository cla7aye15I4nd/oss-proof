import C99.Proof.InitNames
import OpenSSL.Safety
import VCGen.Call
import VCGen.AutoCore
import OpenSSL.Proof.Inferred

namespace OpenSSL.Proof

open C99 Machine C99.Sem C99.Spec C99.Proof VCGen VCGen.Call OpenSSL.Spec OpenSSL.AesMisc

/-- Dispatch ID 1026 in the provider and ID 9 in the cipher each point to the file-local callback. -/
private def dispatchTarget (prog : Prog) (table : String) (slot : Nat) : Option String := do
  let (_, d) ← prog.globals.find? fun (_, d) => d.name == table
  let .list entries ← d.init? | none
  let .list [_, .expr expr] ← entries[slot]? | none
  let (.fnPtr fn, _, _, _) ← evalConstExpr prog (prog.globalFnScope table) Mem.empty (fun _ => 0) 0 expr | none
  return fn

private def providerDispatchLinked (files : List TU) : Bool := Id.run do
  let prog := progOfTUs files
  let some provider := dispatchTarget prog "null_dispatch_table" 1 | return false
  let some cipher := dispatchTarget prog "ossl_null_functions" 8 | return false
  return provider != cipher &&
    ((prog.fns provider).map (·.params.length)) == some 2 &&
    ((prog.fns cipher).map (·.params.length)) == some 1

section
set_option maxHeartbeats 10000000
set_option maxRecDepth 10000
example : providerDispatchLinked [OpenSSL.Providers.Nullprov.sourceTU, OpenSSL.ProvidersImplementationsCiphers.CipherNull.sourceTU] = true := by cbv
example : providerDispatchLinked [OpenSSL.ProvidersImplementationsCiphers.CipherNull.sourceTU, OpenSSL.Providers.Nullprov.sourceTU] = true := by cbv
end

private theorem aes_options_literal (m : Mem) (b : BlockId) (hle : m.nextBlock ≤ b) (base : UInt64)
    (hsz : AesOptionsString.utf8ByteSize + 1 < ptrDiffLimit) :
    let m' := allocAt m b hle (AesOptionsString.utf8ByteSize + 1) 1 .ro .global base
      (fun i => .byte ((AesOptionsString.toUTF8[i]?).getD 0)) hsz (by decide) (Nat.mod_one _)
    AesOptionsResult m' (.ptr b 0) ∧ FramePreserved m m' (fun _ => False) := by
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

private theorem aes_options_body (prog : Prog) :
    vcFn prog strict (SpecEnv.empty prog strict Libc.ExtStep) aesMiscTU_fn_AES_options
      (annotateCStmt {} aesMiscTU_fn_AES_options.body)
      (fun _ _ args => args = [])
      (fun m _ _ rv m' _ => AesOptionsResult m' rv ∧ FramePreserved m m' (fun _ => False)) := by
  intro m os args _ _ hargs
  subst args
  dsimp only [aesMiscTU_fn_AES_options, annotateCStmt, annotateCStmtAux, annotateCStmtListAux,
    fnEntryState, fnEntryPost]
  vc_unfold
  vc_unfold
  refine ⟨by decide, fun b hle base => aes_options_literal m b hle base (by decide)⟩

theorem safety : Goal.safety := by
  refine ⟨⟨fun _ => 0, fun _ => 0, fun _ => 0, 0, by first | rfl | cbv⟩, ?_⟩
  intro gb sb str eb prog env m0 os0 init c hc
  have link := initProg_progOfTUs init
  have contracts : OpenSSL.allContracts = [AES_options_contract] := rfl
  rw [contracts, List.mem_singleton] at hc
  subst c
  intro m os args _ len _ _
  obtain rfl : args = [] := List.eq_nil_of_length_eq_zero len
  have fn : prog.fns "AES_options" = some aesMiscTU_fn_AES_options := by rw [link.2.1]; rfl
  have sig : prog.fnProtos "AES_options" = some (aesMiscTU_fn_AES_options.retTy,
      aesMiscTU_fn_AES_options.params.map (·.ty), false) := by rw [link.2.2.1]; rfl
  have hcall : ∃ s, callState prog env m os "AES_options" [] = some s := by
    unfold callState; rw [sig]; exact ⟨_, rfl⟩
  obtain ⟨s, hs⟩ := hcall
  have wp := WPTerm.callState_of_vcFn (fn := aesMiscTU_fn_AES_options)
    fn sig rfl (erase_annotateCStmt {} _) (by simp [aesMiscTU_fn_AES_options])
    (Or.inr ⟨rfl, fun _ _ _ rv _ _ h => by
      obtain ⟨b, _, rfl, _⟩ := h.1
      exact Or.inr ⟨b, 0, rfl⟩⟩)
    (fun _ _ _ _ _ _ _ _ eq h => by
      refine ⟨?_, h.2.of_blocks_eq eq⟩
      obtain ⟨b, blk, rfl, live, hk, hp, hsz, hbytes, hnul⟩ := h.1
      exact ⟨b, blk, rfl, (eq b).trans live, hk, hp, hsz, hbytes, hnul⟩)
    (aes_options_body prog) rfl (by simp) rfl hs
  refine ⟨s, hs, wp.safe, wp.terminatesSafely, ?_⟩
  intro rv m' os' hr
  obtain ⟨hpost, hframe⟩ := wp.post hr
  refine ⟨?_, hpost, hframe.mono fun _ h => False.elim h⟩
  obtain ⟨b, _, rfl, _⟩ := hpost
  exact Or.inr ⟨b, 0, rfl⟩

end OpenSSL.Proof
