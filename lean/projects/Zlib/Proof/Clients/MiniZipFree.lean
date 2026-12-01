import Zlib.Proof.Zutil.Alloc
import Zlib.Proof.Clients.Contrib
import Zlib.Code.contrib.minizip.«zip.c»
import VCGen.Gen
namespace Zlib.Proof.Clients.MiniZipFree
open C99 Machine C99.Sem C99.Proof VCGen Zlib.Spec Zlib.Proof
set_option maxRecDepth 200000
set_option maxHeartbeats 8000000
set_option cbv.maxSteps 4000000
private theorem blockId_lt_add2 {b n0 n1 n2 : Nat}
    (h1 : n1 = n0 + 1) (h2 : n2 = n1 + 1) (hlt : b < n2) (hge : ¬ b < n0) :
    b = n0 ∨ b = n1 := by omega

theorem set_free_body {prog : Prog} {userExt : ExtHandler}
    (hfns : prog.fns "free" = none)
    (hproto : prog.fnProtos "free" = some (.void, [.ptr .void], false))
    (henum : enumConst? prog.tags "free" = none)
    (hstat : (prog.fnStatics "set_free").lookup "free" = none)
    (hglob : prog.globalEnv.lookup "free" = none) :
    HeapBodySpec prog zlibPointerConfig (Zlib.Spec.zlibExt userExt) Zlib.MiniZip.zip.sourceTU_fn_set_free
      (fun m args => ∃ op ptr,
        args = [op, ptr] ∧ (op = .null ∨ ∃ b off, op = .ptr b off) ∧ FreePre m ptr)
      (fun m args ret m' => match args with
        | [_, ptr] => ZcfreePost m ptr ret m'
        | _ => False) := by
  intro args env blks m m1 os base callEnv callBlks fs ctx k Q hpre _ hpush hcont
  rcases hpre with ⟨op, ptr, rfl, hop, hptr⟩
  have hptr_val : ptr = .null ∨ ∃ pb poff, ptr = .ptr pb poff := by
    rcases hptr with rfl | ⟨b, _, rfl, _⟩
    · exact Or.inl rfl
    · exact Or.inr ⟨b, 0, rfl⟩
  have hf1 : LocalFrameMem m m1 callBlks :=
    pushCallParams_localFrameMem (LocalFrameMem.init m) hpush
  dsimp only [Zlib.MiniZip.zip.sourceTU_fn_set_free] at hpush
  rw [List.zip_cons_cons, List.zip_cons_cons, List.zip_nil_right] at hpush
  obtain ⟨hsz0, hal0, hba0, m_op, hwr0, hpush1⟩ := pushCallParams_cons_inv hpush
  obtain ⟨hsz1, hal1, hba1, m_ptr, hwr1, hpush2⟩ := pushCallParams_cons_inv hpush1
  simp only [pushCallParams_zero, Option.some.injEq, Prod.mk.injEq] at hpush2
  rcases hpush2 with ⟨rfl, hcallBlks, hm1_eq⟩
  subst m_ptr
  have hm_op_next : m_op.nextBlock = m.nextBlock + 1 := by
    rw [writeVal_nextBlock hwr0, alloc_snd_nextBlock]
  have hm1_next : m1.nextBlock = m_op.nextBlock + 1 := by
    rw [writeVal_nextBlock hwr1, alloc_snd_nextBlock]
  have hlt01 : m.nextBlock < m_op.nextBlock := hm_op_next ▸ Nat.lt_succ_self _
  have hne01 : m.nextBlock ≠ m_op.nextBlock := Nat.ne_of_lt hlt01
  have hrd_op_0 : Sem.readVal prog.tags m_op m.nextBlock 0 (.ptr (.typedef "set_t" (.structTy "set_s"))) = some op :=
    readVal_ptr_of_write_fresh rfl hop hwr0
  have hrd_op : Sem.readVal prog.tags m1 m.nextBlock 0 (.ptr (.typedef "set_t" (.structTy "set_s"))) = some op := by
    have heq : m1.blocks m.nextBlock = m_op.blocks m.nextBlock := by
      rw [writeVal_blocks_ne hwr1 hne01, alloc_blocks_ne _ _ _ _ _ _ _ _ _ _ hne01]
    rw [readVal_eq_of_blocks_eq prog.tags heq]; exact hrd_op_0
  have hrd_ptr : Sem.readVal prog.tags m1 m_op.nextBlock 0 (.ptr .void) = some ptr :=
    readVal_ptr_of_write_fresh rfl hptr_val hwr1
  -- Step `(void)opaque;`
  wp_steps
  refine WPTerm.of_exprPure
    (es' := .ret (.rval op (.ptr (.typedef "set_t" (.structTy "set_s")))) [.castF .void]) (m' := m1) (mods' := []) ?_ ?_
  · unfold Sem.stepExprPure Sem.readPlace
    simp [List.lookup, ModSet.conflicts, hrd_op, CTy.decay, CTy.unqual]
  have hcast_void : Sem.castVal m1 .void op = some .void := by
    simp [Sem.castVal, CTy.unqual, CTy.isVoid]
  refine WPTerm.of_exprPure
    (es' := .ret (.rval .void .void) []) (m' := m1) (mods' := []) ?_ ?_
  · unfold Sem.stepExprPure; dsimp only; rw [hcast_void]; rfl
  -- Step `free(ptr);`
  wp_steps
  have hluNone : ((("ptr", m_op.nextBlock, CTy.ptr .void) ::
      ("set", m.nextBlock, CTy.ptr (.typedef "set_t" (.structTy "set_s"))) ::
      (prog.fnStatics "set_free" ++ prog.globalEnv)).lookup "free") = none := by
    simp only [List.lookup, show ("free" == "ptr") = false from rfl,
      show ("free" == "set") = false from rfl]
    rw [lookup_append_none hstat, hglob]
  refine WPTerm.of_exprPure
    (es' := .ret (.rval (.fnPtr "free") (.fnPtr .void [.ptr .void] false))
      [.callFnF [.var "ptr"]]) (m' := m1) (mods' := []) ?_ ?_
  · unfold Sem.stepExprPure
    simp [hluNone, henum, hproto]
  wp_steps
  refine WPTerm.of_exprPure
    (es' := .ret (.rval ptr (.ptr .void))
      [.callArgF "free" (.fnPtr .void [.ptr .void] false) [] []]) (m' := m1) (mods' := []) ?_ ?_
  · unfold Sem.stepExprPure Sem.readPlace
    simp [List.lookup, ModSet.conflicts, hrd_ptr, CTy.decay, CTy.unqual]
  have hcoerce : Sem.coerceCallArgs m1 [.ptr .void] false [(ptr, .ptr .void)] = some [ptr] := by
    refine coerceCallArgs_cons_nonvariadic ?_ (coerceCallArgs_nil m1)
    rcases hptr_val with rfl | ⟨pb, poff, rfl⟩ <;> simp
  have hfreePre_m1 : FreePre m1 ptr := by
    rcases hptr with rfl | ⟨b, blk, rfl, hb, hk⟩
    · exact Or.inl rfl
    · have hlt : b < m.nextBlock := lt_nextBlock_of_some hb
      exact Or.inr ⟨b, blk, rfl, by rw [hf1.2.1 b hlt, hb], hk⟩
  obtain ⟨ret0, m0', os0', hex0⟩ := extStep_free_has_outcome os hfreePre_m1
  have hnoub : ¬ Zlib.Spec.zlibExt userExt "free" [ptr] m1 os .ub := by
    rw [zlibExt_free]
    exact extStep_free_not_ub os hfreePre_m1
  let env1 : Env :=
    ("ptr", m_op.nextBlock, CTy.ptr .void) ::
    ("set", m.nextBlock, CTy.ptr (.typedef "set_t" (.structTy "set_s"))) ::
    (prog.fnStatics "set_free" ++ prog.globalEnv)
  let k1 : Cont := .stmts [] (.blockEnd env1 callBlks
    (.callFrame env blks Zlib.MiniZip.zip.sourceTU_fn_set_free.retTy
      Zlib.MiniZip.zip.sourceTU_fn_set_free.body fs ctx k))
  have hdet_of : ∀ v : Val, v = .null ∨ (∃ pb poff, v = .ptr pb poff) →
      Sem.stepDet prog zlibPointerConfig
        (.running (.expr (.ret (.rval v (.ptr .void))
            [.callArgF "free" (.fnPtr .void [.ptr .void] false) [] []]) .discard [])
          env1 [] m1 os k1) =
        some (.callFn "free" (.fnPtr .void [.ptr .void] false) [(v, .ptr .void)] [] .discard
          env1 [] m1 os k1) := by
    rintro v (rfl | ⟨pb, poff, rfl⟩) <;> rfl
  have hdet := hdet_of ptr hptr_val
  refine WPTerm.of_call_ext (fnTy := .fnPtr .void [.ptr .void] false)
    hdet hfns rfl hcoerce
    ⟨ret0, m0', os0', by rw [zlibExt_free]; exact hex0⟩ hnoub ?_
  intro ret m2 os2 hext
  rw [zlibExt_free] at hext
  obtain ⟨rfl, hos2, hfreeOut⟩ := extStep_free_ok_inv hext
  subst os2
  wp_steps
  rcases hfreeOut with ⟨rfl, hm2_eq⟩ | ⟨b, blk, rfl, hm1_b, hk, hfree, hm2_next, hm2_none, hm2_ne⟩
  · -- `ptr = .null`
    subst m2
    have hro : ROExt m (m1.freeStack callBlks) := LocalFrameMem.roExt_freeStack hf1
    have hblks : ∀ b', (m1.freeStack callBlks).blocks b' = m.blocks b' := by
      intro b'
      by_cases hlt : b' < m.nextBlock
      · exact hro.2.1 b' hlt
      · have hm_none : m.blocks b' = none := m.fresh b' (Nat.le_of_not_lt hlt)
        rw [hm_none]
        by_cases hm1 : b' < m1.nextBlock
        · have hnat := blockId_lt_add2 hm_op_next hm1_next hm1 hlt
          rcases hnat with h | h
          · have hmem : b' ∈ callBlks := by rw [← hcallBlks, h]; exact .tail _ (.head _)
            obtain ⟨_, blk0, hb0, hk0⟩ := hf1.2.2.2.1 b' hmem
            exact freeStack_blocks_mem_stack m1 callBlks hmem hb0 hk0
          · have hmem : b' ∈ callBlks := by rw [← hcallBlks, h]; exact .head _
            obtain ⟨_, blk0, hb0, hk0⟩ := hf1.2.2.2.1 b' hmem
            exact freeStack_blocks_mem_stack m1 callBlks hmem hb0 hk0
        · exact (m1.freeStack callBlks).fresh b' (Nat.le_of_not_lt hm1)
    exact hcont .void (m1.freeStack callBlks) ⟨rfl, Or.inl ⟨rfl, hro, hblks⟩⟩
  · -- `ptr = .ptr b 0`
    rcases hptr with hcontra | ⟨b', blk', heq', hm_b, hk'⟩
    · cases hcontra
    · cases heq'
      have hfree_eq : ∀ b', (m2.freeStack callBlks).blocks b' =
          if b' = b then none else m.blocks b' := by
        intro b'
        by_cases hbb : b' = b
        · rw [hbb]
          simp only [↓reduceIte]
          by_cases hmem : b ∈ callBlks
          · have hlt := lt_nextBlock_of_some hm_b
            have hge := (hf1.2.2.2.1 b hmem).1
            exact False.elim (Nat.not_lt_of_le hge hlt)
          · rw [freeStack_blocks_not_mem m2 callBlks hmem, hm2_none]
        · simp only [hbb, ↓reduceIte]
          by_cases hmem : b' ∈ callBlks
          · obtain ⟨_, blk0, hb0, hk0⟩ := hf1.2.2.2.1 b' hmem
            have hge := (hf1.2.2.2.1 b' hmem).1
            have hlt_b : b < m.nextBlock := lt_nextBlock_of_some hm_b
            have hneb' : b' ≠ b := by omega
            have hm2_b' : m2.blocks b' = some blk0 := by rw [hm2_ne b' hneb', hb0]
            rw [freeStack_blocks_mem_stack m2 callBlks hmem hm2_b' hk0]
            exact (m.fresh b' hge).symm
          · rw [freeStack_blocks_not_mem m2 callBlks hmem, hm2_ne b' hbb]
            by_cases hlt : b' < m.nextBlock
            · exact hf1.2.1 b' hlt
            · have hm_none' : m.blocks b' = none := m.fresh b' (Nat.le_of_not_lt hlt)
              rw [hm_none']
              by_cases hm1 : b' < m1.nextBlock
              · exfalso
                have hnat := blockId_lt_add2 hm_op_next hm1_next hm1 hlt
                rw [← hcallBlks] at hmem
                rcases hnat with rfl | rfl
                · exact hmem (.tail _ (.head _))
                · exact hmem (.head _)
              · exact m1.fresh b' (Nat.le_of_not_lt hm1)
      have hpost : ZcfreePost m (.ptr b 0) .void (m2.freeStack callBlks) := by
        refine ⟨rfl, Or.inr ⟨b, blk', rfl, hm_b, hk', ?_, ?_, ?_⟩⟩
        · rw [freeStack_nextBlock, hm2_next]; exact hf1.1
        · simp only [hfree_eq b, ↓reduceIte]
        · intro b' hne; simp only [hfree_eq b', hne, ↓reduceIte]
      exact hcont .void (m2.freeStack callBlks) hpost


theorem set_free_entry {prog : Prog} {m : Mem} {os : OSState} {set ptr : Val}
    (userExt : ExtHandler)
    (hfns : prog.fns "free" = none)
    (hproto : prog.fnProtos "free" = some (.void, [.ptr .void], false))
    (henum : enumConst? prog.tags "free" = none)
    (hstat : (prog.fnStatics "set_free").lookup "free" = none)
    (hglob : prog.globalEnv.lookup "free" = none)
    (hfn : prog.fns "set_free" = some Zlib.MiniZip.zip.sourceTU_fn_set_free)
    (hset : set = .null ∨ ∃ b off, set = .ptr b off)
    (hptr : FreePre m ptr) :
    WPTerm prog zlibPointerConfig (zlibExt userExt)
      (fun rv m' os' => os' = os ∧ ZcfreePost m ptr rv m')
      (callEntryState Zlib.MiniZip.zip.sourceTU_fn_set_free m os [set, ptr]) := by
  let fn := Zlib.MiniZip.zip.sourceTU_fn_set_free
  have hp : ptr = .null ∨ ∃ b off, ptr = .ptr b off := by
    rcases hptr with hnull | ⟨b, blk, h, hb, hk⟩
    · exact Or.inl hnull
    · exact Or.inr ⟨b, 0, h⟩
  have hco : Sem.coerceCallArgs m (fn.params.map (·.ty)) false
      ([(set, .void), (ptr, .void)] : List (Val × CTy)) = some [set, ptr] := by
    change Sem.coerceCallArgs m (fn.params.map (·.ty)) false
      (([set, ptr] : List Val).map (fun v => (v, CTy.void))) = some [set, ptr]
    apply coerceCallArgs_of_valScalarTyped (params := fn.params) (args := [set, ptr]) (by rfl)
    intro pv hm
    simp [fn, Zlib.MiniZip.zip.sourceTU_fn_set_free] at hm
    rcases hm with rfl | rfl
    · exact hset.elim (fun h => Or.inl h) (fun h => Or.inr h)
    · exact hp.elim (fun h => Or.inl h) (fun h => Or.inr h)
  have hd : Sem.stepDet prog zlibPointerConfig (callEntryState fn m os [set, ptr]) =
      some (.callFn "set_free" (.fnPtr fn.retTy (fn.params.map (·.ty)) fn.variadic)
        [(set, .void), (ptr, .void)] [] .returnVal [] [] m os (.stop fn.retTy)) := by
    rcases hp with rfl | ⟨b, off, rfl⟩ <;> rfl
  have hsimp : ∀ p ∈ fn.params, IsSimpleParamTy p.ty := by
    intro p hp
    simp only [fn, Zlib.MiniZip.zip.sourceTU_fn_set_free, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl <;> simp [IsSimpleParamTy, CTy.unqual]
  apply (set_free_body hfns hproto henum hstat hglob).call hd hfn rfl rfl hco
    ⟨set, ptr, rfl, hset, hptr⟩ hsimp
  intro rv m' hpost
  have hret : rv = .void := hpost.1
  subst rv
  apply WPTerm.of_det_state (s' := .returned .void m' os) _ (WPTerm.returned ⟨rfl, hpost⟩)
  rfl

def miniZipFreeProg : Prog := Sem.progOfTUs (Zlib.allFiles ++ Zlib.Clients.MiniZipCommand.minizip.units)

theorem linked_set_free : miniZipFreeProg.fns "set_free" = some Zlib.MiniZip.zip.sourceTU_fn_set_free := by
  change (Sem.progOfTUs (Zlib.allFiles ++ Zlib.Clients.MiniZipCommand.minizip.units)).fns
    Zlib.MiniZip.zip.sourceTU_fn_set_free.name = some Zlib.MiniZip.zip.sourceTU_fn_set_free
  apply Zlib.Proof.Clients.Contrib.commandClientLookup (cmd := .minizip) (tu := Zlib.MiniZip.zip.sourceTU)
  · simp [Zlib.Clients.MiniZipCommand.units]
  · have hm := List.getElem_mem (l := Zlib.MiniZip.zip.sourceTU.items) (n := 121) (by decide)
    exact hm

theorem linked_free_none : miniZipFreeProg.fns "free" = none := by rfl
theorem linked_free_proto : miniZipFreeProg.fnProtos "free" = some (.void, [.ptr .void], false) := by rfl
theorem linked_enum_none : enumConst? miniZipFreeProg.tags "free" = none := by
  rw [show miniZipFreeProg.tags = collectTagEnv ((Zlib.allFiles ++ Zlib.Clients.MiniZipCommand.minizip.units).flatMap TU.items) from rfl]
  cbv
theorem linked_static_none : (miniZipFreeProg.fnStatics "set_free").lookup "free" = none := by rfl
theorem linked_global_none : miniZipFreeProg.globalEnv.lookup "free" = none := by rfl

/-- Actual linked MiniZip `set_free`: both null and live heap-base inputs terminate
with the concrete libc free frame, without any assumption on an external outcome. -/
theorem linked_set_free_exec {m : Mem} {os : OSState} {set ptr : Val}
    (userExt : ExtHandler)
    (hset : set = .null ∨ ∃ b off, set = .ptr b off)
    (hptr : FreePre m ptr) :
    WPTerm miniZipFreeProg zlibPointerConfig (zlibExt userExt)
      (fun rv m' os' => os' = os ∧ ZcfreePost m ptr rv m')
      (VCGen.callEntryState Zlib.MiniZip.zip.sourceTU_fn_set_free m os [set, ptr]) :=
  set_free_entry userExt linked_free_none linked_free_proto linked_enum_none
    linked_static_none linked_global_none linked_set_free hset hptr

theorem linked_set_free_null {m : Mem} {os : OSState} {set : Val}
    (userExt : ExtHandler) (hset : set = .null ∨ ∃ b off, set = .ptr b off) :
    WPTerm miniZipFreeProg zlibPointerConfig (zlibExt userExt)
      (fun rv m' os' => rv = .void ∧ os' = os ∧ ∀ b, m'.blocks b = m.blocks b)
      (VCGen.callEntryState Zlib.MiniZip.zip.sourceTU_fn_set_free m os [set, .null]) := by
  apply WPTerm.mono (hw := linked_set_free_exec userExt hset (Or.inl rfl))
  intro rv m' os' ⟨hos, hret, hp⟩
  refine ⟨hret, hos, ?_⟩
  rcases hp with ⟨_, _, hblocks⟩ | ⟨b, blk, heq, _⟩
  · exact hblocks
  · cases heq

theorem linked_set_free_heap {m : Mem} {os : OSState} {set : Val} {b : BlockId} {blk : Block}
    (userExt : ExtHandler) (hset : set = .null ∨ ∃ bid off, set = .ptr bid off)
    (live : m.blocks b = some blk) (heap : blk.kind = .heap) :
    WPTerm miniZipFreeProg zlibPointerConfig (zlibExt userExt)
      (fun rv m' os' => rv = .void ∧ os' = os ∧ m'.blocks b = none ∧
        ∀ other, other ≠ b → m'.blocks other = m.blocks other)
      (VCGen.callEntryState Zlib.MiniZip.zip.sourceTU_fn_set_free m os [set, .ptr b 0]) := by
  apply WPTerm.mono (hw := linked_set_free_exec userExt hset (Or.inr ⟨b, blk, rfl, live, heap⟩))
  intro rv m' os' ⟨hos, hret, hp⟩
  rcases hp with ⟨heq, _⟩ | ⟨bid, freed, heq, _, _, _, hnone, hframe⟩
  · cases heq
  · injection heq with heq _
    subst bid
    exact ⟨hret, hos, hnone, hframe⟩


end Zlib.Proof.Clients.MiniZipFree
