import Zlib.Proof.Deflate.Main.LastFlushInv
import Zlib.Proof.Deflate.Main.Frame

/-!
# `deflate()` — lifting a post over the `s->last_flush = flush` write (`Zlib.Proof.DeflateMainLift`)

Every return after segment 2a is proved against the post-`last_flush` memory `m3`;
`frozenDeflatePost_lift_lf` turns `FrozenDeflatePostC m3 … m'` into `FrozenDeflatePostC m … m'`.
The emitted-progress tuple only improves: its last component is `0` at `m3`.
-/

namespace Zlib.Proof

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Deflate

theorem dm_le_norm {m m' : Mem} {os os' : OSState} {mr : List (BlockId × Nat × Nat)}
    {mb mb' al al' fr fr' : BlockId → Prop}
    (h : LocalEffect m m' os os' mr mb al fr) (hmb : ∀ b, mb b ↔ mb' b)
    (hal : ∀ b, al b → al' b) (hfr : ∀ b, fr b ↔ fr' b) :
    LocalEffect m m' os os' mr mb' al' fr' := by
  rcases h with ⟨hn, hos, hp, hm, hf, ha⟩
  refine ⟨hn, hos, fun b hs hnt hnm hnf => hp b hs hnt (fun x => hnm ((hmb b).1 x)) (fun x => hnf ((hfr b).1 x)),
    fun b blk hb ht hnf => ?_, fun b x => hf b ((hfr b).2 x), fun b blk h1 h2 => ?_⟩
  · obtain ⟨blk', h1, h2, h3⟩ := hm b blk hb (ht.imp id (hmb b).2) (fun x => hnf ((hfr b).1 x))
    exact ⟨blk', h1, h2, fun hn' => h3 (fun x => hn' ((hmb b).1 x))⟩
  · obtain ⟨x1, x2, x3⟩ := ha b blk h1 h2
    exact ⟨x1, x2, x3.imp id fun ⟨a, b'⟩ => ⟨hal b a, b'⟩⟩

theorem dm_t5 (a b c : Nat × Nat × Nat × Nat × Nat) (e1 : b.1 = c.1) (e2 : b.2.1 = c.2.1)
    (e3 : b.2.2.1 = c.2.2.1) (e4 : b.2.2.2.1 = c.2.2.2.1) (e5 : b.2.2.2.2 ≤ c.2.2.2.2) :
    (Tuple5Le a b → Tuple5Le a c) ∧ (Tuple5Lt a b → Tuple5Lt a c) := by
  obtain ⟨a1, a2, a3, a4, a5⟩ := a
  obtain ⟨b1, b2, b3, b4, b5⟩ := b
  obtain ⟨c1, c2, c3, c4, c5⟩ := c
  simp only at e1 e2 e3 e4 e5
  simp only [Tuple5Le, Tuple5Lt, Prod.mk.injEq]
  constructor <;> intro hh <;> omega

theorem frozenDeflatePost_lift_lf {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0)
    {m mc m3 m' : Mem} {os os' : OSState} {sb : BlockId} {soff : Int64}
    {flush : BitVec IntKind.i32.bits} {ret : Val} {dw : DeflateWitness}
    (hpre : DeflatePre prog gEnv m0 os0 m os [.ptr sb soff, .int .i32 flush])
    (hmu : MemBlocksUnchanged m mc) (hmut : MemMutRange mc m3 dw.stBid 76 80)
    (hinv : DeflateStateInv prog.tags gEnv m (.ptr sb soff) dw)
    (hinv3 : DeflateStateInv prog.tags gEnv m3 (.ptr sb soff) dw)
    (hrd : readField? prog.tags m3 (.ptr dw.stBid 0) "internal_state" "last_flush" = some (.int .i32 flush))
    (hpo : FrozenDeflatePostC prog gEnv m0 os0 m3 os [.ptr sb soff, .int .i32 flush] ret m' os') :
    FrozenDeflatePostC prog gEnv m0 os0 m os [.ptr sb soff, .int .i32 flush] ret m' os' := by
  have hok := internalStateLayoutOK_of_init h
  have hcomp := internalStateSchemaComplete_of_init h
  have hpre0 := hpre
  obtain ⟨hlib, sp, fl, hargs, hstx⟩ := hpre
  injection hargs with e1 _
  rcases hstx with hbad | ⟨sb', soff', dw0, nI, nO, aI, aO, owned, hd, hpt, htc, hinv0, _, _, _, _,
    _, _, _, hsbo, hfr, _, _, _, _, hno0, hao0, _, hwro, _⟩
  · subst hbad; cases e1
  subst hpt; injection e1 with e1 e2; subst e1 e2
  have hdw0 := deflateStateInv_unique_de hinv0 hinv; subst hdw0
  have hstO : dw0.stBid ∈ dw0.ownedList := by simp [DeflateWitness.ownedList]
  obtain ⟨stblk, hstb, hstk, _⟩ := hinv.owned_heap dw0.stBid hstO
  have hstc : mc.blocks dw0.stBid = some stblk := (hmu.2 _).trans hstb
  have hne : dw0.stBid ≠ os.errnoBlk := by
    rw [hlib.2.2.errnoBlkEq]; exact (hfr dw0.stBid hstO).2
  have hob : ∀ x, x ≠ dw0.stBid → m3.blocks x = m.blocks x := fun x hxn => (hmut.2.1 x hxn).trans (hmu.2 x)
  have hsbne : sb ≠ dw0.stBid := fun e => hsbo (by rw [e]; exact hstO)
  have hS := hob sb hsbne
  have hSF : ∀ fld, readField? prog.tags m3 (.ptr sb soff) "z_stream_s" fld =
      readField? prog.tags m (.ptr sb soff) "z_stream_s" fld := fun _ => readField?_congr_block _ hS
  have hSN : ∀ fld, readNatField? prog.tags m3 (.ptr sb soff) "z_stream_s" fld =
      readNatField? prog.tags m (.ptr sb soff) "z_stream_s" fld := fun _ => readNatField?_congr_block _ hS
  have hSI : ∀ fld, readIntField? prog.tags m3 (.ptr sb soff) "z_stream_s" fld =
      readIntField? prog.tags m (.ptr sb soff) "z_stream_s" fld := fun _ => readIntField?_congr_block _ hS
  have hT : ∀ fld, fld ≠ "last_flush" → readField? prog.tags m3 (.ptr dw0.stBid 0) "internal_state" fld =
      readField? prog.tags m (.ptr dw0.stBid 0) "internal_state" fld := by
    intro fld hfld
    rw [← readField?_congr_block _ (hmu.2 dw0.stBid)]
    unfold readField?
    cases hfl : fieldLayout? prog.tags (.structTy "internal_state") fld with
    | none => rfl
    | some p =>
      obtain ⟨foff, fty⟩ := p
      simp only [bind, Option.bind]
      obtain ⟨fd, hmem, hname, hoff, hty⟩ := hcomp fld foff fty hfl
      have hlf_mem := (StructSchema.field?_mem (fld := "last_flush") (s := internalStateSchema)
        (fd := ⟨"last_flush", 76, .int .i32, 4, 4⟩) (by deflate_schema_field_tac)).1
      have hdisj := hok.pairwise_disjoint hmem hlf_mem (by rw [hname]; exact hfld)
      have hsz := (hok.fieldSizesAligns fd hmem).1
      have hlt := (hok.fieldMeta hmem).2.1
      have hsize : internalStateSchema.size = 5968 := rfl
      subst hoff hty
      refine GzlibCore.readVal_eq_of_memMutRange hmut hstc hne (d7_off_nonneg _ (by omega)) ?_
      rw [d7_off _ (by omega), hsz]
      dsimp only at hdisj
      omega
  have hTN : ∀ fld, fld ≠ "last_flush" → readNatField? prog.tags m3 (.ptr dw0.stBid 0) "internal_state" fld =
      readNatField? prog.tags m (.ptr dw0.stBid 0) "internal_state" fld :=
    fun fld hf => by unfold readNatField?; rw [hT fld hf]
  have hTI : ∀ fld, fld ≠ "last_flush" → readIntField? prog.tags m3 (.ptr dw0.stBid 0) "internal_state" fld =
      readIntField? prog.tags m (.ptr dw0.stBid 0) "internal_state" fld :=
    fun fld hf => by unfold readIntField?; rw [hT fld hf]
  have hlf3 : readIntField? prog.tags m3 (.ptr dw0.stBid 0) "internal_state" "last_flush" = some flush.toInt := by
    unfold readIntField?; rw [hrd]; simp
  have hleA : LocalEffect m mc os os [] (fun _ => False) (fun _ => False) (fun _ => False) :=
    LocalEffect.of_memUnchanged hmu.1 hmu.2
  have hle3 := LocalEffect.of_memMutRange (os := os) hmut (by simp [hstc])
  have hle03 := hleA.trans hle3
  have hnb : m.nextBlock ≤ m3.nextBlock := hle03.1
  obtain ⟨⟨hos, hlib', strmPtr, fl', r, hargs', hret, hcase⟩, strmPtr2, mr, mb, hhead, hle, hnull, hfoot⟩ := hpo
  injection hargs' with e3 e4; subst e3
  injection e4 with e4 _; injection e4 with _ e4; subst e4
  rcases hcase with ⟨hbad, _⟩ | ⟨sb', soff', dw', nI1, nI', nO1, nO', aI1, aI', aO1, aO', wrap0, hd0, hpt, hinvA,
    hinvB, hacc, hwrap, hgz, hgz', hwr, hni, hai, hno, hao, hni', hai', hno', hao', c1, c2, c3, c4, c5, c6, c7, c8,
    c9, c10, cmsg, hpor, hfp, hspp, hnhl⟩
  · cases hbad
  injection hpt with e5 e6; subst e5 e6
  have hdw' := deflateStateInv_unique_de hinvA hinv3; subst hdw'
  simp only [List.head?_cons, Option.some.injEq] at hhead; subst hhead
  have htup : ∀ a, (Tuple5Le a (deflateEmitTuple prog.tags m3 dw' aI1 flush.toInt) →
      Tuple5Le a (deflateEmitTuple prog.tags m dw' aI1 flush.toInt)) ∧
      (Tuple5Lt a (deflateEmitTuple prog.tags m3 dw' aI1 flush.toInt) →
      Tuple5Lt a (deflateEmitTuple prog.tags m dw' aI1 flush.toInt)) := by
    intro a
    apply dm_t5 <;> unfold deflateEmitTuple <;>
      simp only [hTN "lookahead" (by decide), hTN "match_available" (by decide), hTI "level" (by decide),
        hTN "strstart" (by decide), hTI "block_start" (by decide), hTN "sym_next" (by decide),
        hTI "status" (by decide), hTI "wrap" (by decide), hTN "pending" (by decide), hlf3] <;>
      simp
  refine ⟨⟨hos, hlib', .ptr sb soff, flush, r, rfl, hret, Or.inr ⟨sb, soff, dw', nI1, nI', nO1, nO', aI1, aI',
    aO1, aO', wrap0, hd0, rfl, hinv, hinvB, fun h0 => hacc ?_, (hTI _ (by decide)).symm.trans hwrap,
    (hT _ (by decide)).symm.trans hgz, hgz', hwr, (hSF _).symm.trans hni, (hSN _).symm.trans hai,
    (hSF _).symm.trans hno, (hSN _).symm.trans hao, hni', hai', hno', hao', c1, c2, c3, c4, c5, ?_, c7,
    fun a b c d e g => c8 a b c d (by rw [hTI _ (by decide)]; exact e) g,
    fun a1 a2 a3 a4 => ⟨fun a5 => (htup _).1 ((c9 a1 a2 a3 a4).1 a5), fun a5 a6 => (htup _).2 ((c9 a1 a2 a3 a4).2 a5 a6)⟩,
    fun a1 a2 a3 a4 a5 a6 a7 => c10 a1 a2 a3 a4 a5 a6 (by rw [hTI _ (by decide)]; exact a7),
    fun msg0 hm0 hm0ok => cmsg msg0 ((hSF _).trans hm0) ?_,
    (PreservesOutsideRange.of_blocks_eq hS).trans hpor, ?_, ?_, ?_⟩⟩,
    .ptr sb soff, _, mb, rfl, dm_le_norm (hle03.trans hle) (fun b => by simp) (fun b => by simp) (fun b => by simp),
    ⟨fun h0 => Val.noConfusion h0, fun sb2 soff2 dw2 nextOut availOut availOut' hp2 hi2 hno2 hao2 hao2' b hb => ?_⟩⟩
  · rcases h0 with ⟨⟨a, ha⟩, ⟨b', hb'⟩, ⟨c, hc⟩, ⟨d, hd'⟩⟩
    exact ⟨⟨a, (hSN _).trans ha⟩, ⟨b', (hSN _).trans hb'⟩, ⟨c, (hSN _).trans hc⟩, ⟨d, (hSI _).trans hd'⟩⟩
  · intro hlt
    obtain ⟨ob, ooff, x1, x2, x3, x4, x5⟩ := c6 hlt
    refine ⟨ob, ooff, x1, x2, x3, ?_, x5⟩
    have eO : aO = aO1 := by
      have := (hSN _).symm.trans hao; rw [hao0] at this; exact Option.some.inj this
    have eN : nO = nO1 := by
      have := (hSF _).symm.trans hno; rw [hno0] at this; exact Option.some.inj this
    have hob' : ob ≠ dw'.stBid := by
      rcases hwro with h0 | ⟨_, hdj⟩
      · omega
      · exact fun e => hdj ob (by rw [eN, x1]; rfl) (Or.inl (by rw [e]; exact hstO))
    exact (PreservesOutsideRange.of_blocks_eq (hob ob hob')).trans x4
  · rcases hm0ok with h0 | ⟨mb0, mblk0, rfl, hmb0, hk, hp, hcs⟩
    · exact Or.inl h0
    have hne0 : mb0 ≠ dw'.stBid := fun e => by subst e; rw [hstb] at hmb0; cases hmb0; rw [hstk] at hk; cases hk
    refine Or.inr ⟨mb0, mblk0, rfl, (hob _ hne0).trans hmb0, hk, hp, ?_⟩
    obtain ⟨b2, off2, len2, e7, hs⟩ := hcs
    injection e7 with e7 e8; subst e7 e8
    exact ⟨_, _, len2, rfl, by unfold Mem.strlenAt at hs ⊢; rw [hob _ hne0]; exact hs⟩
  · refine ⟨fun b hs hnS => ?_, fun b blk hb1 hb2 hnS => ?_⟩
    · have hbne : b ≠ dw'.stBid := fun e => hnS (Or.inr (Or.inl (e ▸ hstO)))
      rw [← hob b hbne] at hs ⊢; exact hfp.1 b hs hnS
    · have hbne : b ≠ dw'.stBid := fun e => hnS (Or.inr (Or.inl (e ▸ hstO)))
      exact hfp.2 b blk ((hob b hbne).trans hb1) hb2 hnS
  · refine ⟨Nat.le_trans hnb hspp.1, fun b blk hb hk => ?_⟩
    have hbne : b ≠ dw'.stBid := fun e => by subst e; rw [hstb] at hb; cases hb; rw [hstk] at hk; cases hk
    exact hspp.2 b blk ((hob b hbne).trans hb) hk
  · refine ⟨fun b blk hb hk => ?_, hnhl.2⟩
    rcases hnhl.1 b blk hb hk with hs | ho
    · by_cases hbe : b = dw'.stBid
      · exact Or.inr (hbe ▸ hstO)
      · exact Or.inl (by rw [← hob b hbe]; exact hs)
    · exact Or.inr ho
  · cases hp2
    have hdw2 := deflateStateInv_unique_de hi2 hinv; subst hdw2
    rcases hb with ⟨rr, hr, h1⟩ | hmb
    · rcases List.mem_append.mp hr with hr | hr
      · simp only [List.nil_append, List.mem_singleton] at hr; subst hr
        exact Or.inr (Or.inl (h1 ▸ hstO))
      · exact hfoot sb soff dw2 nextOut availOut availOut' rfl hinv3 ((hSF _).trans hno2) ((hSN _).trans hao2)
          hao2' b (Or.inl ⟨rr, hr, h1⟩)
    · exact hfoot sb soff dw2 nextOut availOut availOut' rfl hinv3 ((hSF _).trans hno2) ((hSN _).trans hao2)
        hao2' b (Or.inr hmb)

end Zlib.Proof
