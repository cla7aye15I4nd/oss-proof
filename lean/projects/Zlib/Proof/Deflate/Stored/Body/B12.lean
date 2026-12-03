import Zlib.Proof.Deflate.Stored.Body.B11

/-!
# `deflate_stored` segment 2b-xii: `ReadBufPre` at the post-17 state (`Zlib.Proof.DeflateStoredBodyB12`)
-/

namespace Zlib.Proof

open C99 Machine C99.Sem C99.Proof VCGen Zlib.Spec Zlib.Deflate

set_option maxRecDepth 200000
set_option maxHeartbeats 3200000

/-- `LibGlobalsOk` survives a byte write into a writable block. -/
theorem ds_lib_memMut {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} {m m' : Mem} {os : OSState}
    {b : BlockId} {lo hi : Nat} (hlib : LibGlobalsOk prog gEnv m0 os0 m os) (hmut : MemMutRange m m' b lo hi)
    (hrw : ∃ blk, m.blocks b = some blk ∧ blk.perm = .rw) :
    LibGlobalsOk prog gEnv m0 os0 m' os := by
  rcases hlib with ⟨hall, hnon, hbase⟩
  obtain ⟨eblk, heblk, hesz, heal, hep, hek⟩ := hbase.errnoValid
  obtain ⟨bblk, hbb, hbp⟩ := hrw
  refine ⟨hall, hnon, ?_, hbase.errnoBlkEq, ?_, fun _ hf => False.elim hf, fun _ _ hf => False.elim hf, fun _ _ hf => nomatch hf⟩
  · intro x hm0x hne
    have hnx : x ≠ b := by
      intro heq; subst heq
      have e := hbase.roGlobals x hm0x hne
      obtain ⟨blk0, hb0⟩ := Option.isSome_iff_exists.mp hm0x
      have hro := (hnon.1 x blk0 hb0 hne).1
      rw [hb0, hbb] at e; cases e; rw [hbp] at hro; cases hro
    rw [hmut.2.1 x hnx]; exact hbase.roGlobals x hm0x hne
  · by_cases he : os.errnoBlk = b
    · subst he
      obtain ⟨blk', hb', hmeta, _⟩ := hmut.2.2 eblk heblk
      exact ⟨blk', hb', hmeta.1.trans hesz, hmeta.2.1.trans heal, hmeta.2.2.1.trans hep, hmeta.2.2.2.1.trans hek⟩
    · exact ⟨eblk, by rw [hmut.2.1 _ he]; exact heblk, hesz, heal, hep, hek⟩

theorem ds_rbpre_of {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} {m : Mem} {os : OSState}
    {dw : DeflateWitness} {sb ob : BlockId} {soff ooff : Int64} {nIn : Val} {aIn k : Nat}
    {len : BitVec IntKind.u32.bits}
    (hlib : LibGlobalsOk prog gEnv m0 os0 m os)
    (htc : TypedCell prog.tags m (.ptr sb soff) (.structTy "z_stream_s"))
    (hinv : DeflateStateInv prog.tags gEnv m (.ptr sb soff) dw)
    (hti : ∃ ti, readNatField? prog.tags m (.ptr sb soff) "z_stream_s" "total_in" = some ti)
    (hsbo : sb ∉ dw.ownedList)
    (hni : readField? prog.tags m (.ptr sb soff) "z_stream_s" "next_in" = some nIn)
    (hai : readNatField? prog.tags m (.ptr sb soff) "z_stream_s" "avail_in" = some aIn)
    (hrd : aIn = 0 ∨ Readable m nIn aIn)
    (hdisI : aIn = 0 ∨ (DisjointFrom nIn (fun b => b ∈ dw.ownedList ∨ b = sb) ∧
      SeparatedSlices nIn aIn (.ptr ob ooff) k))
    (hw : Writable m (.ptr ob ooff) k) (hk : min aIn len.toNat ≤ k)
    (hob : ¬ (ob ∈ dw.ownedList ∨ ob = sb)) :
    ReadBufPre prog gEnv m0 os0 m os [.ptr sb soff, .ptr ob ooff, .int .u32 len] := by
  refine ⟨hlib, _, _, len, sb, soff, dw, nIn, aIn, rfl, rfl, htc, hinv.toWindowInv, hti, hsbo, hni, hai, ?_, ?_⟩
  · rcases hrd with h0 | hr
    · exact Or.inl h0
    rcases hdisI with h0 | ⟨hd, _⟩
    · exact Or.inl h0
    exact Or.inr ⟨hr, fun b hb hS => hd b hb hS.symm⟩
  · rcases hdisI with h0 | ⟨_, hsep⟩
    · exact Or.inr (Or.inl h0)
    right; right
    obtain ⟨b, off, blk, hp, hb, hperm, hin⟩ := hw
    refine ⟨⟨b, off, blk, hp, hb, hperm, inBounds_mono hin hk⟩, ?_, separatedSlices_mono_right hsep hk⟩
    intro b' hb' hS
    simp only [PtrBlock, Option.some.injEq] at hb'
    subst hb'
    apply hob
    rcases hS with h | h | h | h | h <;> subst h <;> simp [DeflateWitness.ownedList]

theorem dsReadPreVC_holds {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) : DsReadPreVC h := by
  intro s0 s5 n stBid flush mb used len5 hr0 _ _ hmid hlen5 hnz
  obtain ⟨s4, hmid3, _, _, hcw⟩ := hmid
  obtain ⟨hpf, hin, _⟩ := ds_postflush_full hr0 hmid3
  have hpf' := hpf
  obtain ⟨dw, sb, soff, lft, len, hv, ss, bks, nO, aO, hsr, hleft, hlen, _, _, hlenle, haO, hstrm, hinv, hlib,
    hsbo, _, _, hno, hao, hwr, hdis, _, htc, hacc, _, _, _, _⟩ := hpf'
  obtain ⟨nIn, aIn, hni, hai, hlenIn, hrdIn, hdisIn, hti, _⟩ := hin dw sb soff lft len hsr hstrm hinv hleft hlen
  obtain ⟨dw', sb', soff', _, _, hs4', hstrm4', hinv4', hstrm5, hinv5, _⟩ := ds_post17_inv h hpf hcw
  have est : dw'.stBid = dw.stBid := by
    have := hs4'.symm.trans hsr
    simp only [Option.some.injEq, Prod.mk.injEq, Val.ptr.injEq, and_true] at this
    exact this
  have edw := ds_dw_unique hinv4'.1 hinv.1 est
  subst edw
  have esb := Option.some.inj (hstrm4'.symm.trans hstrm)
  simp only [Val.ptr.injEq] at esb
  obtain ⟨e1, e2⟩ := esb
  subst sb' soff'
  obtain ⟨ob, ooff, blkO, hnO, hbO, hpO, hinO⟩ := hwr
  subst hnO
  have hob := hdis ob rfl
  obtain ⟨to_, hto⟩ := hacc.2.1
  have hpbIn : aIn = 0 ∨ (DisjointFrom nIn (fun b => b ∈ dw'.ownedList ∨ b = sb) ∧
      SeparatedSlices nIn aIn (.ptr ob ooff) aO) := by
    rcases hdisIn with h0 | ⟨hd, hp⟩
    · exact Or.inl h0
    · exact Or.inr ⟨hd, hp _ _ hno hao⟩
  obtain ⟨lft0, hleft0, hcase⟩ := hcw
  have el := hleft0.symm.trans hleft
  simp only [Option.some.injEq, Prod.mk.injEq, Val.int.injEq, heq_eq_eq, true_and, and_true] at el
  subst el
  have hokz := zStreamLayoutOK_of_init h
  rcases hcase with ⟨hz, rfl⟩ | ⟨hnz0, lft, lenC, m_mc, ob', winBid, sb', stBid', ooff', soff', bks', aO', to', cvA, cvT,
      cvB, hlenC, hsr', hstrm', _, hno', _, hao', hmin, hregs5, _, hos5, _, hmm, _, ⟨wT, hT⟩, sh, ⟨m3, h3, hmut⟩, hA, _⟩
  · -- `left = 0`: `s5 = s4`
    subst hz
    have el2 := hlen5.symm.trans hlen
    simp only [Option.some.injEq, Prod.mk.injEq, Val.int.injEq, heq_eq_eq, true_and, and_true] at el2
    subst el2
    have h0 : (0 : BitVec IntKind.u32.bits).toNat = 0 := rfl
    refine ⟨dw'.stBid, hsr, dw', sb, ob, soff, ooff, aO, to_, aIn, rfl, hsbo, hob, hstrm, hinv, htc, hno, hao,
      by omega, hto, hai, by omega, ?_⟩
    exact ds_rbpre_of hlib htc hinv hti hsbo hni hai hrdIn hpbIn ⟨ob, ooff, blkO, rfl, hbO, hpO, hinO⟩
      (by omega) hob
  · -- `left ≠ 0`: after the window copy
    have e1 : stBid' = dw'.stBid := by
      have := hsr'.symm.trans hsr
      simp only [Option.some.injEq, Prod.mk.injEq, Val.ptr.injEq, and_true] at this
      exact this
    subst e1
    have e2 := Option.some.inj (hstrm'.symm.trans hstrm)
    simp only [Val.ptr.injEq] at e2
    obtain ⟨e2a, e2b⟩ := e2
    subst sb' soff'
    have e3 := Option.some.inj (hno'.symm.trans hno)
    simp only [Val.ptr.injEq] at e3
    obtain ⟨e3a, e3b⟩ := e3
    subst ob' ooff'
    have e4 := Option.some.inj (hao'.symm.trans hao)
    subst aO'
    have e5 := hlenC.symm.trans hlen
    simp only [Option.some.injEq, Prod.mk.injEq, Val.int.injEq, heq_eq_eq, true_and, and_true] at e5
    subst e5
    have hlen5' : s5.regs.lookup "len" = some (.int .u32 (lenC - lft), .int .u32) := by
      rw [hregs5]; exact RegEnv.lookup_set_eq _ (by rw [RegEnv.lookup_set_ne _ _ _ (by decide)]; exact hlen)
    have e6 := hlen5.symm.trans hlen5'
    simp only [Option.some.injEq, Prod.mk.injEq, Val.int.injEq, heq_eq_eq, true_and, and_true] at e6
    subst e6
    have hle : lft.toNat ≤ lenC.toNat := by omega
    have hsub : (lenC - lft).toNat = lenC.toNat - lft.toNat :=
      BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; exact hle)
    have hnz5 : (lenC - lft).toNat ≠ 0 := fun h0 => hnz (BitVec.eq_of_toNat_eq (by rw [h0]; rfl))
    obtain ⟨hao32, _⟩ := ds_rf_u32 hokz rfl (by deflate_schema_field_tac) rfl hao
    have hsr5 : s5.regs.lookup "s" = some (.ptr dw'.stBid 0, dsSPtrTy) := by
      rw [hregs5, RegEnv.lookup_set_ne _ _ _ (by decide), RegEnv.lookup_set_ne _ _ _ (by decide)]; exact hsr
    have hsb' := hsbo
    simp only [DeflateWitness.ownedList, List.mem_cons, List.not_mem_nil, or_false, not_or] at hsb' hob
    have hsbE : m_mc.blocks sb = s4.mem.blocks sb := hmm.2.1 sb (fun e => hob.2 e.symm)
    have hfr : ∀ x, x ≠ dw'.stBid → x ≠ sb → x ≠ ob → s5.mem.blocks x = s4.mem.blocks x :=
      fun x a b c => (hmut.2.1 x a).trans ((h3 x b).trans (hmm.2.1 x c))
    have hz : ∀ fld, fld ∈ (["next_in", "avail_in", "total_in"] : List String) →
        readField? prog.tags s5.mem (.ptr sb soff) "z_stream_s" fld =
          readField? prog.tags s4.mem (.ptr sb soff) "z_stream_s" fld := by
      intro fld hf
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl | rfl <;>
        exact (sh.readField?_unchanged1_of_field rfl (by deflate_schema_field_tac) (by decide)).trans
          (readField?_congr_block _ hsbE)
    have hni5 := (hz "next_in" (by simp)).trans hni
    have hai5 : readNatField? prog.tags s5.mem (.ptr sb soff) "z_stream_s" "avail_in" = some aIn := by
      unfold readNatField?; rw [hz "avail_in" (by simp)]; exact hai
    have hti5 : ∃ ti, readNatField? prog.tags s5.mem (.ptr sb soff) "z_stream_s" "total_in" = some ti := by
      obtain ⟨ti, hti'⟩ := hti
      exact ⟨ti, by unfold readNatField?; rw [hz "total_in" (by simp)]; exact hti'⟩
    have hno5 : readField? prog.tags s5.mem (.ptr sb soff) "z_stream_s" "next_out" =
        some (.ptr ob (Int64.ofInt (ooff.toInt + lft.toNat))) :=
      sh.s1.readField?_eq rfl (by deflate_schema_field_tac)
        (by rw [fieldVals_set_ne_dw _ _ (by str_ne_tac), fieldVals_set_ne_dw _ _ (by str_ne_tac)];
            exact FieldVals.set_self _ _ _)
    have hbv : (BitVec.ofNat IntKind.u32.bits aO - lft).toNat = aO - lft.toNat := by
      have h32 : aO < 2 ^ IntKind.u32.bits := hao32
      rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h32]; omega),
        BitVec.toNat_ofNat, Nat.mod_eq_of_lt h32]
    have hao5 : readNatField? prog.tags s5.mem (.ptr sb soff) "z_stream_s" "avail_out" = some (aO - lft.toNat) := by
      have hrf := sh.s1.readField?_eq (fld := "avail_out") rfl (by deflate_schema_field_tac)
        (by rw [fieldVals_set_ne_dw _ _ (by str_ne_tac)]; exact FieldVals.set_self _ _ _)
      unfold readNatField?; rw [hrf, hA]; exact congrArg some hbv
    have hto5 : readNatField? prog.tags s5.mem (.ptr sb soff) "z_stream_s" "total_out" = some wT.toNat := by
      have hrf := sh.s1.readField?_eq (fld := "total_out") rfl (by deflate_schema_field_tac) (FieldVals.set_self _ _ _)
      unfold readNatField?; rw [hrf, hT]; rfl
    -- readable input
    have hrd5 : aIn = 0 ∨ Readable s5.mem nIn aIn := by
      rcases hrdIn with h0 | hrd
      · exact Or.inl h0
      rcases hpbIn with h0 | ⟨hd, hsep⟩
      · exact Or.inl h0
      right
      obtain ⟨b, off, blk, rfl, hb, hinI, hbyI⟩ := hrd
      have hinI0 := (inBounds_iff.mp hinI).1
      have hinO0 := (inBounds_iff.mp hinO).1
      have hnS := hd b rfl
      simp only [DeflateWitness.ownedList, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnS
      have hrd_mc : Readable m_mc (.ptr b off) aIn := by
        refine readable_of_memMutRange_separated ⟨b, off, blk, rfl, hb, hinI, hbyI⟩ hmm ?_
        rcases hsep with h1 | h2 | hne | h12 | h21
        · exact Or.inr (Or.inl h1)
        · omega
        · exact Or.inl hne
        · exact Or.inr (Or.inr (Or.inl (by omega)))
        · exact Or.inr (Or.inr (Or.inr (by omega)))
      exact readable_congr_block ((hmut.2.1 b hnS.1.1).trans (h3 b hnS.2)) hrd_mc
    -- writable output
    obtain ⟨blk', hb', hmeta, _⟩ := hmm.2.2 blkO hbO
    have hob5 : s5.mem.blocks ob = some blk' :=
      (hmut.2.1 ob (fun e => hob.1.1 e)).trans ((h3 ob (fun e => hob.2 e)).trans hb')
    have hsz := blkO.sizeLt
    rw [ptrDiffLimit_val] at hsz
    obtain ⟨hi0, hisz⟩ := inBounds_iff.mp hinO
    have hto' : (Int64.ofInt (ooff.toInt + (lft.toNat : Int))).toInt = ooff.toInt + lft.toNat :=
      int64_ofInt_toInt (by omega) (by omega)
    have hw5 : Writable s5.mem (.ptr ob (Int64.ofInt (ooff.toInt + lft.toNat))) (aO - lft.toNat) :=
      ⟨ob, _, blk', rfl, hob5, hmeta.2.2.1.trans hpO, inBounds_iff.mpr ⟨by rw [hto']; omega, by
        rw [hto', hmeta.1]; omega⟩⟩
    have hlib5 : LibGlobalsOk prog gEnv m0 os0 s5.mem s5.os := by
      rw [hos5]; exact sh.libGlobalsOk (ds_lib_memMut hlib hmm ⟨blkO, hbO, hpO⟩)
    have htc5 : TypedCell prog.tags s5.mem (.ptr sb soff) (.structTy "z_stream_s") := sh.s1.toTypedCell
    have hob' : ¬ (ob ∈ dw'.ownedList ∨ ob = sb) := by
      simp only [DeflateWitness.ownedList, List.mem_cons, List.not_mem_nil, or_false, not_or]; exact hob
    have hpbIn5 : aIn = 0 ∨ (DisjointFrom nIn (fun b => b ∈ dw'.ownedList ∨ b = sb) ∧
        SeparatedSlices nIn aIn (.ptr ob (Int64.ofInt (ooff.toInt + lft.toNat))) (aO - lft.toNat)) := by
      rcases hpbIn with h0 | ⟨hd, hsep⟩
      · exact Or.inl h0
      · refine Or.inr ⟨hd, ?_⟩
        cases hnInv : nIn with
        | ptr ib io =>
          rw [hnInv] at hsep
          exact separatedSlices_subranges' hsep (Int.le_refl _) (Int.le_refl _)
            (by rw [hto']; omega) (by rw [hto']; omega)
        | _ => simp [SeparatedSlices]
    refine ⟨dw'.stBid, hsr5, dw', sb, ob, soff, _, aO - lft.toNat, wT.toNat, aIn, rfl, hsbo, hob', hstrm5, hinv5,
      htc5, hno5, hao5, by omega, hto5, hai5, by omega, ?_⟩
    exact ds_rbpre_of hlib5 htc5 hinv5 hti5 hsbo hni5 hai5 hrd5 hpbIn5 hw5 (by omega) hob'

end Zlib.Proof
