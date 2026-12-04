import Libpsl.Proof.LookupBody
import Libpsl.Proof.Init
import Libpsl.Proof.LinkedLookup
import VCGen.ParamSpill

/-! Safety, termination and frame preservation of the lookup driver. -/

namespace Libpsl.Proof

open C99 Machine C99.Sem C99.Spec C99.Proof VCGen VCGen.Call Libpsl.Spec Libpsl.Lookup

/-! ## 5. The Function -/

/-- Precondition of the VC: the contract's, and the table is in place. -/
def lkPre (tags : TypeEnv) (bt : BlockId) (m : Mem) (os : OSState) (args : List Val) : Prop :=
  vcPre tags LookupStringInFixedSet_contract m os args ∧ TableReady m bt

/-- Call postcondition with the model's allocation frontier preserved monotonically. -/
def lkCallPost (tags : TypeEnv) (m : Mem) (os : OSState) (args : List Val)
    (rv : Val) (m' : Mem) (os' : OSState) : Prop :=
  os' = os ∧ vcPost tags LookupStringInFixedSet_contract m os args rv m' os' ∧
    m.nextBlock ≤ m'.nextBlock

set_option pp.maxSteps 1900 in
theorem lookup_vcFnSpill {prog : Prog} {bt : BlockId} {ext : ExtHandler} (hP : ProgFacts prog bt)
    {specs : SpecEnv prog strictPointerConfig ext} (hS : LkSpecs specs bt) :
    vcFnSpill prog strictPointerConfig specs lookupTU_fn_LookupStringInFixedSet "key" (lookupAnn bt)
      (lkPre prog.tags bt) (lkCallPost prog.tags) := by
  intro m os args hvt hlen hpre v ty hlk kB kblk mS hnone hle hagree hkS hkind hperm hin hal hrd
  simp only [lookupTU_fn_LookupStringInFixedSet] at hlen hvt
  match args, hlen with
  | [g, nl, k, nk], _ =>
  have hnl := hvt (⟨"length", sizeT⟩, nl) (by simp)
  have hnk := hvt (⟨"key_length", sizeT⟩, nk) (by simp)
  simp only [ValScalarTyped] at hnl hnk
  obtain ⟨NL, rfl⟩ := hnl
  obtain ⟨NK, rfl⟩ := hnk
  obtain ⟨valid, htab⟩ := hpre
  have hgtyped : ValScalarTyped u8p g := hvt (⟨"graph", u8p⟩,g) (by simp)
  have hktyped : ValScalarTyped i8p k := hvt (⟨"key", i8p⟩,k) (by simp)
  have castPtr (el : CTy) (v : Val) (hv : ValScalarTyped (.ptr el) v) (mem : Mem) (Q : Val → CTy → Prop) :
      vcCast mem (.ptr el) v Q = Q v (.ptr el) := by
    rcases hv with rfl | ⟨_, _, rfl⟩ <;> rfl
  have graphDefined : g ≠ .undef := by rcases hgtyped with rfl | ⟨_, _, rfl⟩ <;> intro h <;> cases h
  have keyDefined : k ≠ .undef := by rcases hktyped with rfl | ⟨_, _, rfl⟩ <;> intro h <;> cases h
  obtain ⟨eb, hErrno⟩ := hP.errno
  have hStats := hP.statics "LookupStringInFixedSet"
  dsimp only [lookupTU_fn_LookupStringInFixedSet, fnEntryState, fnEntryPost, List.length_cons,
    List.length_nil, List.take_succ_cons, List.take_zero, List.zip, List.zipWith, List.reverse,
    List.reverseAux, List.map] at hlk ⊢
  simp only [RegEnv.lookup_cons, string_beq_eq_decide, String.reduceEq, decide_false, decide_true,
    Bool.false_eq_true, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hlk
  obtain ⟨rfl, rfl⟩ := hlk
  rw [hStats]
  have hfilt : List.filter (fun r : String × Val × CTy => r.fst != "key")
      [("key_length", Val.int IntKind.u64 NK, sizeT), ("key", k, i8p),
        ("length", Val.int IntKind.u64 NL, sizeT), ("graph", g, u8p)] =
      [("key_length", Val.int IntKind.u64 NK, sizeT), ("length", Val.int IntKind.u64 NL, sizeT),
        ("graph", g, u8p)] := by simp [List.filter]
  have hL : ({ toBitVec := NL } : UInt64).toNat = NL.toNat := rfl
  have hKL : ({ toBitVec := NK } : UInt64).toNat = NK.toNat := rfl
  simp only [lookupAnn, hfilt, endDecl, keyEndDecl]
  vc_unfold
  vc_unfold
  vc_unfold
  vc_unfold
  have hsz8 : ∀ el, sizeofTy prog.tags (CTy.ptr el) = 8 := fun el => sizeofTy_ptr _ el
  have hal8 : ∀ el, alignofTy prog.tags (CTy.ptr el) = 8 := fun el => alignofTy_ptr _ el
  refine ⟨graphDefined, ?_⟩
  rw [castPtr _ _ hgtyped]
  refine ⟨by rw [hsz8, ptrDiffLimit_val]; decide, by rw [hal8]; decide,
    hgtyped, fun pB hleP baseP hbaP => ?_⟩
  obtain ⟨m1, hw1, hcP, hnb1, hne1, hfrP, blkP, hbP, hkP⟩ :=
    alloc_store (tags := prog.tags) hleP (ty := u8p) rfl rfl (hsz8 _) (hal8 _) hbaP hgtyped
  rw [hw1]
  dsimp only
  refine ⟨by rw [hsz8, ptrDiffLimit_val]; decide, by rw [hal8]; decide, ⟨blkP, hbP⟩, ?_⟩
  rw [hcP.read prog.tags]
  vc_unfold
  rw [castPtr _ _ hgtyped]
  refine ⟨by rw [hsz8, ptrDiffLimit_val]; decide, by rw [hal8]; decide,
    hgtyped, fun oB hleO baseO hbaO => ?_⟩
  obtain ⟨m2, hw2, hcO, hnb2, hne2, hfrO, blkO, hbO, hkO⟩ :=
    alloc_store (tags := prog.tags) hleO (ty := u8p) rfl rfl (hsz8 _) (hal8 _) hbaO hgtyped
  rw [hw2]
  dsimp only
  refine ⟨by rw [hsz8, ptrDiffLimit_val]; decide, by rw [hal8]; decide,
    by rw [hsz8, ptrDiffLimit_val]; decide, by rw [hal8]; decide,
    by simp [ValScalarTyped, CTy.unqual], fun mB hleM baseM hbaM => ?_⟩
  obtain ⟨m3, hw3, hcM, hnb3, hne3, hfrM, blkM, hbM, hkM⟩ :=
    alloc_store (tags := prog.tags) hleM (ty := i8p) rfl rfl (hsz8 _) (hal8 _) hbaM (Or.inl rfl)
  rw [hw3]
  dsimp only
  vc_unfold
  have hKP : kB ≠ pB := fun h => by rw [h, hfrP] at hkS; cases hkS
  have hKO : kB ≠ oB := fun h => by rw [← h, hne1 kB hKP] at hfrO; rw [hfrO] at hkS; cases hkS
  have hcKS : Cell mS kB i8p k := by
    refine ⟨kblk, hkS, hperm, by simpa [hsz8] using hin, by simpa [hal8] using hal (by rw [hal8]; decide),
      fun tags => ?_⟩
    rw [readVal_ptr_tags tags prog.tags]
    exact hrd keyDefined
  have hcK2 : Cell m2 kB i8p k :=
    Cell.of_blocks_eq ((hne2 kB hKO).trans (hne1 kB hKP)) hcKS
  have hKM : kB ≠ mB := fun h => by
    rw [← h, hne2 kB hKO, hne1 kB hKP] at hfrM; rw [hfrM] at hkS; cases hkS
  have hPO : pB ≠ oB := fun h => by rw [← h, hbP] at hfrO; cases hfrO
  have hPM : pB ≠ mB := fun h => by rw [← h, hne2 pB hPO, hbP] at hfrM; cases hfrM
  have hOM : oB ≠ mB := fun h => by rw [← h, hbO] at hfrM; cases hfrM
  have h3 : ∀ b, b ≠ pB → b ≠ oB → b ≠ mB → b ≠ kB → m3.blocks b = m.blocks b := fun b h1 h2 h3 h4 =>
    (hne3 b h3).trans ((hne2 b h2).trans ((hne1 b h1).trans (hagree b h4)))
  have hfresh : ∀ c ∈ [pB, oB, kB, mB], m.blocks c = none := by
    intro c hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl
    · rw [← hagree c (Ne.symm hKP)]; exact hfrP
    · rw [← hagree c (Ne.symm hKO), ← hne1 c (Ne.symm hPO)]; exact hfrO
    · exact hnone
    · rw [← hagree c (Ne.symm hKM), ← hne1 c (Ne.symm hPM), ← hne2 c (Ne.symm hOM)]; exact hfrM
  have key3 : m3.blocks kB = some kblk :=
    (hne3 _ hKM).trans ((hne2 kB hKO).trans ((hne1 kB hKP).trans hkS))
  have hcK3 : Cell m3 kB i8p k := Cell.of_blocks_eq (hne3 _ hKM) hcK2
  have stackKinds : ∀ b ∈ [mB,oB,pB,kB], ∃ blk, m3.blocks b = some blk ∧ blk.kind = .stack := by
    intro b hb
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl
    · exact ⟨blkM, hbM, hkM⟩
    · exact ⟨blkO, (hne3 _ hOM).trans hbO, hkO⟩
    · exact ⟨blkP, (hne3 _ hPM).trans ((hne2 _ hPO).trans hbP), hkP⟩
    · exact ⟨kblk, key3, hkind⟩
  have released : ∀ b, (m3.freeStack [mB,oB,pB,kB]).blocks b = m.blocks b := by
    intro b
    by_cases hit : b ∈ [mB,oB,pB,kB]
    · obtain ⟨blk, hb, ks⟩ := stackKinds b hit
      have fresh := hfresh b (by simpa [or_comm, or_left_comm, or_assoc] using hit)
      have member : [mB,oB,pB,kB].contains b = true := List.contains_iff_mem.mpr hit
      simp only [Mem.freeStack,member,ite_true,hb,ks,beq_self_eq_true,fresh]
    · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hit
      simpa [Mem.freeStack,hit.1,hit.2.1,hit.2.2.1,hit.2.2.2] using h3 b hit.2.2.1 hit.2.1 hit.1 hit.2.2.2
  have hnextM3 : m.nextBlock ≤ m3.nextBlock := by
    calc
      m.nextBlock ≤ mS.nextBlock := hle
      _ ≤ pB := hleP
      _ ≤ pB + 1 := Nat.le_succ _
      _ = m1.nextBlock := hnb1.symm
      _ ≤ oB := hleO
      _ ≤ oB + 1 := Nat.le_succ _
      _ = m2.nextBlock := hnb2.symm
      _ ≤ mB := hleM
      _ ≤ mB + 1 := Nat.le_succ _
      _ = m3.nextBlock := hnb3.symm
  have early (r : BitVec 32) : lkCallPost prog.tags m os
      [g,.int .u64 NL,k,.int .u64 NK] (.int .i32 r) (m3.freeStack [mB,oB,pB,kB]) os :=
    ⟨rfl, ⟨⟨rfl, (FramePreserved.refl m _).of_blocks_eq released⟩,
      by simpa [Mem.freeStack] using hnextM3⟩⟩
  refine ⟨graphDefined, ?_⟩
  rcases hgtyped with rfl | ⟨gb,g0,rfl⟩
  · vc_unfold
    simp [negOne, IntKind.bits]
    vc_unfold
    simp [IntKind.bits]
    exact ⟨by decide, early _⟩
  · rcases hktyped with rfl | ⟨kb,k0,rfl⟩
    · vc_unfold
      simp
      vc_unfold
      refine ⟨⟨kblk, key3⟩, ?_⟩
      rw [hcK3.read prog.tags]
      vc_unfold
      simp [negOne, IntKind.bits]
      vc_unfold
      simp [IntKind.bits]
      exact ⟨by decide, early _⟩
    · vc_unfold
      simp
      vc_unfold
      refine ⟨⟨kblk, key3⟩, ?_⟩
      rw [hcK3.read prog.tags]
      vc_unfold
      simp [IntKind.bits]
      vc_unfold
      have readable : Readable m (.ptr gb g0) NL.toNat ∧ Readable m (.ptr kb k0) NK.toNat := by
        have hL : ({ toBitVec := NL } : UInt64).toNat = NL.toNat := rfl
        have hK : ({ toBitVec := NK } : UInt64).toNat = NK.toNat := rfl
        simpa [vcPre, LookupStringInFixedSet_contract, hL, hK] using valid
      obtain ⟨_, _, _, ep, _, hg⟩ := Region.of_readable readable.1
      cases ep
      obtain ⟨_, _, _, ep, _, hk⟩ := Region.of_readable readable.2
      cases ep
      have transport {b off len} (reg : Region m b off len) : Region m3 b off len :=
        (((reg.of_fresh hnone hagree).of_fresh hfrP hne1).of_fresh hfrO hne2).of_fresh hfrM hne3
      have hend : evalPtrAdd strictPointerConfig prog.tags m3 (.ptr gb g0) (CTy.int IntKind.u8).const_
          (NL.toNat : Int) = some (bp gb g0 NL.toNat) := by
        obtain ⟨blk, hb, h0, hle, _⟩ := transport hg
        exact evalPtrAdd_byte (sizeofTy_const_byte _ _ rfl) hb (by omega) hle
      rw [applyBinary_add_u64 rfl, hend]
      dsimp only [Option.map]
      rw [castPtr (CTy.int .u8).const_ (bp gb g0 NL.toNat) (Or.inr ⟨_,_,rfl⟩) m3]
      refine ⟨Or.inr ⟨_,_,rfl⟩, ?_⟩
      vc_unfold
      intro go hgo
      subst go
      vc_unfold
      vc_unfold
      refine ⟨⟨kblk, key3⟩, ?_⟩
      rw [hcK3.read prog.tags]
      vc_unfold
      have hkend : evalPtrAdd strictPointerConfig prog.tags m3 (.ptr kb k0) (CTy.int IntKind.i8).const_
          (NK.toNat : Int) = some (bp kb k0 NK.toNat) := by
        obtain ⟨blk, hb, h0, hle, _⟩ := transport hk
        exact evalPtrAdd_byte (sizeofTy_const_byte _ _ rfl) hb (by omega) hle
      vc_unfold
      rw [applyBinary_add_u64 rfl, hkend]
      dsimp only [Option.map]
      vc_unfold
      rw [castPtr (CTy.int .i8).const_ (bp kb k0 NK.toNat) (Or.inr ⟨_,_,rfl⟩) m3]
      refine ⟨Or.inr ⟨_,_,rfl⟩, ?_⟩
      vc_unfold
      intro ko hko
      subst ko
      have hne_of : ∀ {b c : BlockId}, (m.blocks b).isSome = true → m.blocks c = none → c ≠ b :=
        fun hb hc h => by subst h; rw [hc] at hb; cases hb
      have hgS0 := hg.isSome
      have hkS0 := hk.isSome
      have htS0 : (m.blocks bt).isSome = true := htab.isSome
      let V : LkVars := ⟨gb, g0, NL, kb, k0, NK, pB, oB, kB, mB⟩
      have hD : V.Distinct bt := by
        refine ⟨hPO, Ne.symm hKP, hPM, Ne.symm hKO, hOM, hKM, fun c hc => ?_⟩
        have := hfresh c hc
        exact ⟨hne_of hgS0 this, hne_of hkS0 this, hne_of htS0 this⟩
      have hm3 : ∀ b, b ∉ V.cells → m3.blocks b = m.blocks b := fun b hb => by
        simp only [LkVars.cells, V, List.mem_cons, List.not_mem_nil, or_false, not_or] at hb
        exact h3 b hb.1 hb.2.1 hb.2.2.2 hb.2.2.1
      have hreg3 : ∀ {b o0 len}, Region m b o0 len → Region m3 b o0 len := fun {b o0 len} h =>
        h.of_blocks_eq (hm3 b (fun hc => by have h1 := h.isSome; rw [hfresh b hc] at h1; cases h1))
      have hcP3 : Cell m3 pB u8p (bp gb g0 0) := by
        rw [bp_zero]
        exact Cell.of_blocks_eq ((hne3 pB hPM).trans (hne2 pB hPO)) hcP
      have hcO3 : Cell m3 oB u8p (bp gb g0 0) := by
        rw [bp_zero]
        exact Cell.of_blocks_eq (hne3 oB hOM) hcO
      have hcKeyStart : Cell m3 kB i8p (bp kb k0 0) := by
        rw [bp_zero]
        exact Cell.of_blocks_eq (hne3 kB hKM) hcK2
      have hst : V.State bt m3 0 0 0 .null :=
        ⟨hreg3 hg, hreg3 hk, hreg3 htab, hcP3, hcO3, hcKeyStart, hcM, Or.inl rfl, Nat.zero_le _,
          Nat.zero_le _, Nat.zero_le _⟩
      have hstk3 : V.Stacked m3 := by
        intro c hc
        simp only [LkVars.cells, V, List.mem_cons, List.not_mem_nil, or_false] at hc
        rcases hc with rfl | rfl | rfl | rfl
        · exact ⟨blkP, by rw [hne3 c hPM, hne2 c hPO]; exact hbP, hkP⟩
        · exact ⟨blkO, by rw [hne3 c hOM]; exact hbO, hkO⟩
        · exact ⟨kblk, by rw [hne3 c hKM, hne2 c hKO, hne1 c hKP]; exact hkS, hkind⟩
        · exact ⟨blkM, hbM, hkM⟩
      have hpost : ∀ r m', V.RetOK m3 m' →
          lkCallPost prog.tags m os
            [Val.ptr gb g0, Val.int IntKind.u64 NL, Val.ptr kb k0, Val.int IntKind.u64 NK] (.int .i32 r) m' os := by
        intro r m' hret
        change m3.nextBlock ≤ m'.nextBlock ∧
          (∀ b, b ∉ V.cells → (m3.blocks b).isSome → m'.blocks b = m3.blocks b) ∧
          (∀ b, b ∈ V.cells ∨ m3.blocks b = none → m'.blocks b = none) at hret
        rcases hret with ⟨hnext, ⟨hframe, hgone⟩⟩
        refine ⟨rfl, ⟨⟨rfl, fun b hb _ => ?_, fun b blk hb hb' _ => ?_⟩, ?_⟩⟩
        · have hbc : b ∉ V.cells := fun hc => by rw [hfresh b hc] at hb; cases hb
          rw [hframe b hbc (by rw [hm3 b hbc]; exact hb), hm3 b hbc]
        · have : m'.blocks b = none := hgone b (by
            by_cases hc : b ∈ V.cells
            · exact Or.inl hc
            · exact Or.inr (by rw [hm3 b hc]; exact hb))
          rw [this] at hb'; cases hb'
        · exact Nat.le_trans hnextM3 hnext
      refine outer_loop (baseEnv := prog.globalEnv) hP
        (fun name hname => hP.noFunctionShadow name hname) hS
        (body_valid (baseEnv := prog.globalEnv) hP
          (fun name hname => hP.noFunctionShadow name hname) hS) V hD hstk3 hst _
        (fun s' hr hs ho hstk' hfr => ?_)
        (fun r m' hret => by simpa [fnEntryPost] using hpost r m' hret)
      rcases s' with ⟨r', st', mem', os'⟩
      dsimp only at hr hs ho hstk' hfr
      subst hr hs ho
      simp only [negOne, LkVars.stk, LkVars.regs, V]
      vc_unfold
      refine ⟨by decide, hpost _ _ (retOK_of_free (extra := []) (fun c => ?_) hfr ?_ (by simp))⟩
      · simp [LkVars.cells, V, or_comm, or_left_comm]
      · intro c hc
        simp only [List.map, List.mem_cons, List.not_mem_nil, or_false] at hc
        apply hstk'
        simp only [LkVars.cells, V, List.mem_cons, List.not_mem_nil, or_false]
        rcases hc with h | h | h | h <;> simp [h]

/-- The lookup body VC and its callees are available in the actual fully linked program.
The initialized table readiness comes from `linkedProgFacts_of_init`; helper contracts are
constructed from the same generalized facts, so callers can use this result at the real linked
`lookup_suffix` call. -/
theorem lookup_vcFnSpill_allFiles {globBase staticBase strBase : Nat → UInt64} {errnoBase : UInt64}
    {ext : ExtHandler}
    {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (hi : initProg Libpsl.allFiles globBase staticBase strBase errnoBase =
      some (prog, gEnv, m0, os0)) :
    ∃ bt, ∃ specs : SpecEnv prog strictPointerConfig ext,
      LkSpecs specs bt ∧
        vcFnSpill prog strictPointerConfig specs lookupTU_fn_LookupStringInFixedSet "key"
          (lookupAnn bt) (lkPre prog.tags bt) (lkCallPost prog.tags) := by
  obtain ⟨bt, hP, _hready⟩ := linkedProgFacts_of_init hi
  obtain ⟨specs, hS⟩ := lookup_callees (ext := ext) hP
  exact ⟨bt, specs, hS, lookup_vcFnSpill (ext := ext) hP hS⟩

/-- The lookup satisfies its public contract in the initialized library. -/
theorem lookup_safe {globBase staticBase strBase : Nat → UInt64} {errnoBase : UInt64}
    {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (hi : initProg Libpsl.lookupFiles globBase staticBase strBase errnoBase = some (prog, gEnv, m0, os0)) :
    ContractSafe prog gEnv m0 LookupStringInFixedSet_contract := by
  obtain ⟨bt, blk, hP, hb, hk, hp, htable⟩ := libpsl_init hi
  obtain ⟨specs, hS⟩ := lookup_callees (ext := libcExt) hP
  intro m hkept os args s0 hpre htypes hcall
  have ready := tableReady_of_kept hb hk hp htable hkept
  let fn := lookupTU_fn_LookupStringInFixedSet
  have hs : ∀ p ∈ fn.params, isScalarPlaceTy p.ty = true := by
    intro p h
    simp only [fn, lookupTU_fn_LookupStringInFixedSet, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl <;> rfl
  have hvt := paramsScalarTyped_of_valHasCTy hs htypes.2
  have hfnname : fn.name ∈ lookupFunctionNames := by
    change "LookupStringInFixedSet" ∈ lookupFunctionNames
    decide
  have hfn : prog.fns fn.name = some fn := by
    rw [hP.fn_of_mem hfnname]
    rfl
  have hprotoname : fn.name ∈ lookupFunctionNames := hfnname
  have hproto : prog.fnProtos fn.name = some (fn.retTy, fn.params.map (·.ty), false) := by
    rw [hP.proto_of_mem hprotoname]
    rfl
  have hw := WPTerm.callState_of_vcFnSpill (ext := libcExt) (specs := specs) hfn hproto rfl (lookupAnn_erase bt)
    hs (by decide) (x := "key") (by decide)
    (Or.inr ⟨rfl, fun _ _ args' rv m' _ h => ?_⟩)
    (fun _ _ _ _ _ _ _ hle he hp =>
      ⟨hp.1, ⟨⟨hp.2.1.1, hp.2.1.2.of_blocks_eq he⟩, Nat.le_trans hp.2.2 hle⟩⟩)
    (lookup_vcFnSpill (ext := libcExt) hP hS) htypes.1 hvt ⟨hpre, ready⟩ hcall
  · exact ⟨hw.safe, hw.terminatesSafely, fun _ _ _ hstar => (hw.post hstar).2.1⟩
  · have ht := h.2.1.1
    simp only [LookupStringInFixedSet_contract] at ht
    split at ht
    · split at ht
      · exact ⟨_, rfl⟩
      · exact ht.elim
    · exact ht.elim

end Libpsl.Proof
