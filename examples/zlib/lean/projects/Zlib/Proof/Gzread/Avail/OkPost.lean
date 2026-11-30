import Zlib.Proof.Gzread.Avail.Fail
import Zlib.Proof.Gzread.Avail.Trans2
import Zlib.Proof.Gzread.Avail.OOk
import Zlib.Proof.Gzread.StrmLayout

/-! # `gz_avail`: the `gz_load` success exit, `GzAvailOOkPost` (`Zlib.Proof.GzreadAvailOkPost`)

Proved here: both `strm` stores succeed (`gzStrm_write`), and the frozen half of
`FrozenGzAvailPost(0)` — the `FrozenGzReadStepPost` with exact memory accounting at
`m5.freeStack [got]` — via `gzAv_post_gzMut` and `gzAvail_transport`.
Left as `GzAvailOkRest`: the `gz_state` invariant at the final memory (the new
`avail_in = have + got`, `next_in = in` respect the read-mode buffer bounds) and the
value-level `GzAvailPost` clauses. -/

namespace Zlib.Proof
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Gzread Zlib.Proof.GzlibCore
set_option maxRecDepth 200000

def GzAvailOkRest (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) (m : Mem) (os : OSState) (gz : BlockId) : Prop :=
  ∀ bid inBid A sz mm r m' os' (hv : BitVec 32) m4 m5 (gw2 gw2' : GzWitness) (extra : BlockSet),
    GzAvailCopied prog m bid inBid A mm →
    readField? prog.tags m (.ptr gz 0) "gz_state" "in" = some (.ptr inBid 0) →
    readNatField? prog.tags m (.ptr gz 136) "z_stream_s" "avail_in" = some A →
    readNatField? prog.tags m (.ptr gz 0) "gz_state" "size" = some sz →
    readIntField? prog.tags m (.ptr gz 0) "gz_state" "eof" = some 0 →
    FrozenGzLoadPostCoh prog gEnv m0 os0 mm os (gzAvailLoadArgs gz inBid A sz bid) (.int .i32 r) m' os' → r.toInt ≠ -1 →
    Sem.readVal prog.tags m' bid 0 (.int .u32) = some (.int .u32 hv) →
    gw2.gzBid = gz → FrozenGzReadStepPost prog gEnv m0 os0 mm os gw2 extra m' os' gw2' →
    gw2'.in? = gw2.in? → gw2'.out? = gw2.out? → gw2'.stream? = gw2.stream? →
    (∀ ob, gw2.out? = some ob → ob ≠ inBid → m'.blocks ob = mm.blocks ob) →
    Sem.writeVal m' gz gzAvailOffA (CTy.typedef "uInt" (CTy.int IntKind.u32))
      (.int .u32 (BitVec.ofNat 32 A + hv)) = some m4 →
    Sem.writeVal m4 gz gzAvailOffN gzAvailNextInTy (.ptr inBid 0) = some m5 →
    MemMutRange m' m5 gz 136 148 →
    StructAt prog.tags m5 gz 136 zStreamSchema true
      ((FieldVals.empty.set "avail_in" (.int .u32 (BitVec.ofNat 32 A + hv))).set "next_in" (.ptr inBid 0)) →
    GzStateInvCore true true prog.tags gEnv m5 gw2' ∧
    (GzReadStepPost prog gEnv m0 os0 m os gw2 (fun _ => False) (m5.freeStack [bid]) os' gw2' →
      GzrAvailPostW prog gEnv m0 os0 m os gw2 (BitVec.ofInt 32 0) gw2' (m5.freeStack [bid]) os' ∧
      GzAvailPostEof prog m os [.ptr gz 0] (.int .i32 (BitVec.ofInt 32 0)) (m5.freeStack [bid]) os')

theorem gzAvail_ookPost {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} (h : InitLibzAllProps prog gEnv m0 os0)
    {m : Mem} {os : OSState} {gz : BlockId} (hp : GzAvailPre prog gEnv m0 os0 m os [.ptr gz 0])
    (HC : ∀ mm os1 args r m' os', FrozenGzLoadPostCoh prog gEnv m0 os0 mm os1 args r m' os' →
      GzLoadPostCoh prog gEnv m0 os0 mm os1 args m' os')
    (HR : GzAvailOkRest prog gEnv m0 os0 m os gz) :
    GzAvailOOkPost prog gEnv m0 os0 m os gz := by
  intro bid inBid A sz mm r m' os' hv hcop hin0 hav0 hszA heofA hpo hr hgot
  have hpo0 := hpo
  obtain ⟨gw2, gw2', bufP, len2, hb2, hoff2, hargs2, hst2, P, hin2, hout2, hstr2, hob2⟩ := HC _ _ _ _ _ _ hpo
  obtain ⟨⟨gw1, bufPtr, len, havePtr, hb, hoff, r1, have', gw1', hargs, hhp, _, _, hrd, _, _, _, _, _, _, _,
    _, _, _, _, hflds, _, _, hstepP⟩, _, _⟩ := hpo.1
  subst hhp
  simp only [gzAvailLoadArgs, List.cons.injEq, Val.ptr.injEq, and_true] at hargs hargs2
  obtain ⟨hgz1, -, -, ⟨rfl, rfl⟩⟩ := hargs
  obtain ⟨hgz2, rfl, -, ⟨rfl, rfl⟩⟩ := hargs2
  obtain ⟨gw, sz0, hargs0, hstep, hszf, hszpos, _⟩ := hp
  simp only [List.cons.injEq, Val.ptr.injEq, and_true] at hargs0
  subst hargs0
  have hin : gw.in? = some inBid := gzAv_in_of_inv hstep.2.1 hszf hszpos hstep.2.2.1 hin0
  have hcop0 := hcop
  obtain ⟨hle, base, hba, hmut, _⟩ := hcop0
  obtain ⟨_, hing, _⟩ := gw_owned_other_ne hstep.2.1.1 (b := inBid) (by simp [hin])
  have hgzb : (m.blocks gw.gzBid).isSome = true := by
    obtain ⟨b0, hb0, _⟩ := hstep.2.1.2.1; simp [hb0]
  have hgzne : gw.gzBid ≠ bid := fun he => by rw [he, m.fresh bid hle] at hgzb; cases hgzb
  have hgzmm : mm.blocks gw.gzBid = m.blocks gw.gzBid :=
    (hmut.2.1 _ (Ne.symm hing)).trans (allocAt_blocks_ne _ _ _ _ _ _ _ _ _ _ _ _ hgzne)
  have hbid1' : gw1'.gzBid = gw.gzBid := hstepP.2.2.1.trans hgz1.symm
  have hb2' : gw2'.gzBid = gw.gzBid := P.1.2.2.1.trans hgz2.symm
  have hF : ∀ fld, fld ∈ (["mode", "size", "want", "fd", "direct", "junk", "how", "start",
        "past", "level", "strategy", "reset", "skip", "in", "out", "path"] : List String) →
      readField? prog.tags m' (.ptr gw.gzBid 0) "gz_state" fld = readField? prog.tags m (.ptr gw.gzBid 0) "gz_state" fld := by
    intro fld hf
    have := hflds fld hf; rw [hbid1', ← hgz1] at this; rw [this, readField?_congr_block prog.tags hgzmm]
  have hszm' := readNatField?_of_field_eq (hF "size" (by simp)) hszf
  have hinm' := (hF "in" (by simp)).trans hin0
  have hinv2' := P.1.2.2.2.2.1
  have hin2' : gw2'.in? = some inBid :=
    gzAv_in_of_inv hinv2' (by rw [hb2']; exact hszm') hszpos P.1.2.2.2.2.2.1 (by rw [hb2']; exact hinm')
  have hinS : inBid ∈ gw2.ownedList ∨ inBid ∈ gw2'.ownedList := Or.inr (by simp [GzWitness.ownedList, hin2'])
  -- the two stores
  obtain ⟨_, hgzblk2, ⟨_, _, _, hpath2⟩, _⟩ := id hinv2'
  have hsat' : StructAt prog.tags m' gw.gzBid 0 gzStateSchema true FieldVals.empty := by
    rw [← hb2']; exact gzState_to_structAt_empty h hgzblk2 hpath2
  obtain ⟨m4, hw4, hz4, hs4, hmut4, _⟩ := gzStrm_write hsat' (gzStrm_structAt h hsat')
    (by gz_schema_field_tac : zStreamSchema.field? "avail_in" = some _) (by decide)
    (v := .int .u32 (BitVec.ofNat 32 A + hv)) (by simp [ValScalarTyped, CTy.unqual]; exact ⟨_, rfl⟩)
  have hA : gzAvailOffA = Int64.ofInt ((136 : Int64).toInt + ((8 : Nat) : Int)) := by
    simp only [gzAvailOffA, gzAvail_off136]
  have hN : gzAvailOffN = Int64.ofInt ((136 : Int64).toInt + ((0 : Nat) : Int)) := by
    simp only [gzAvailOffN, gzAvail_off136]
  have hw4A : Sem.writeVal m' gw.gzBid gzAvailOffA (CTy.typedef "uInt" (CTy.int IntKind.u32))
      (.int .u32 (BitVec.ofNat 32 A + hv)) = some m4 := by rw [hA]; exact hw4
  refine ⟨⟨m4, hw4A⟩, fun m4' hw4' => ?_⟩
  have e4 : m4' = m4 := Option.some.inj (hw4'.symm.trans hw4A)
  subst e4
  obtain ⟨m5, hw5, hz5, _, hmut5, _⟩ := gzStrm_write hs4 hz4
    (by gz_schema_field_tac : zStreamSchema.field? "next_in" = some _) (by decide)
    (v := .ptr inBid 0) (by simp [ValScalarTyped, CTy.unqual])
  have hw5N : Sem.writeVal m4' gw.gzBid gzAvailOffN gzAvailNextInTy (.ptr inBid 0) = some m5 := by
    rw [hN]; exact hw5
  refine ⟨⟨m5, hw5N⟩, fun m5' hw5' => ?_⟩
  have e5 : m5' = m5 := Option.some.inj (hw5'.symm.trans hw5N)
  subst e5
  have hmutT : MemMutRange m' m5' gw2'.gzBid 136 148 := by
    rw [hb2']; exact gzAv_memMut_trans hmut4 hmut5 (by decide) (by decide) (by decide) (by decide)
  have hmutG : MemMutRange m' m5' gw.gzBid 136 148 :=
    gzAv_memMut_trans hmut4 hmut5 (by decide) (by decide) (by decide) (by decide)
  obtain ⟨hinv5, Hpost⟩ := HR bid inBid A sz mm r m' os' hv m4' m5' gw2 gw2' _ hcop hin0 hav0 hszA heofA hpo0 hr hgot
    hgz2.symm P hin2 hout2 hstr2
    (fun ob ho hne => hob2 ob ho (Or.inr (fun hpb => hne (by simp [PtrBlock] at hpb; exact hpb.symm))))
    hw4A hw5N hmutG hz5
  have P' := gzAv_post_gzMut h P hmutT (by decide) hinv5
  have T := gzAvail_transport hstep hin hcop hinS (fun b hb => by
    rcases hb with h1 | h1
    · exact Or.inl h1.2
    · have := h1.2; simp [PtrBlock] at this; exact Or.inr this.symm) P'
  have hmm := (gzAvail_ostep gw bid inBid A mm hstep ⟨sz0, hszf, hszpos⟩ hin0 hcop).1
  have hgw2 : gw2 = gw := GzStateInvBase.gzr_witness_unique hst2.2.1 hmm.2.1 hgz2.symm hst2.2.2.1
  exact ⟨⟨⟨gw2, _, gw2', by rw [← hgz2], rfl, (Hpost T.1).1⟩, gw2, _, gw2', by rw [← hgz2], rfl, T⟩, (Hpost T.1).2,
    gw2, _, gw2', by rw [← hgz2], rfl, by rw [hgw2]; exact hstep, (Hpost T.1).1, T⟩

end Zlib.Proof
