import Zlib.Proof.Deflate.Api.Params.Params7
import Zlib.Proof.Deflate.Api.Prime.Prime1

/-!
# `deflateParams` segment 3c, preliminaries (`Zlib.Proof.DeflateApiParams8`)

* `dap_post_pre_mu`: `FrozenDeflateParamsPost` transfers from a memory with the same blocks as the entry memory.
* `dap_ctr_deflate`: the `deflate` contract in `dapSpecs`.
* `dap_dmextra`: `DMExtra` (the extra entry facts of `DeflatePreW`) from `DeflatePre`, `ZErrmsgReady` and the two
  facts not in the invariant (P1: `last_flush` range, M11) as explicit premises.
-/

namespace Zlib.Proof.DeflateApiParams

open C99 Machine C99.Sem C99.Proof VCGen Zlib.Spec Zlib.Deflate Zlib.Proof

set_option maxRecDepth 200000
set_option maxHeartbeats 1600000

/-- Copy of `dm_pre_congr` / `dm_pre_slack` (DeflateMainPreCongr, committed version), decoupled from that
in-flight file. -/
theorem dap_pre_congr {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {m m' : Mem} {os : OSState} {sb : BlockId} {soff : Int64} {flush : BitVec IntKind.i32.bits}
    {dw : DeflateWitness}
    (hpre : DeflatePre prog gEnv m0 os0 m os [.ptr sb soff, .int .i32 flush])
    (hinv : DeflateStateInv prog.tags gEnv m (.ptr sb soff) dw)
    (hinv' : DeflateStateInv prog.tags gEnv m' (.ptr sb soff) dw)
    (hob : ∀ x, x ∉ dw.ownedList → m'.blocks x = m.blocks x)
    (hlib' : LibGlobalsOk prog gEnv m0 os0 m' os)
    (hgz' : readField? prog.tags m' (.ptr dw.stBid 0) "internal_state" "gzhead" =
      readField? prog.tags m (.ptr dw.stBid 0) "internal_state" "gzhead")
    (hst' : readIntField? prog.tags m' (.ptr dw.stBid 0) "internal_state" "status" =
      readIntField? prog.tags m (.ptr dw.stBid 0) "internal_state" "status")
    (hgi' : readNatField? prog.tags m' (.ptr dw.stBid 0) "internal_state" "gzindex" =
      readNatField? prog.tags m (.ptr dw.stBid 0) "internal_state" "gzindex")
    (hsl' : DeflateRestSlack prog.tags m' dw) :
    DeflatePre prog gEnv m0 os0 m' os [.ptr sb soff, .int .i32 flush] := by
  obtain ⟨_, sp, fl, hargs, hstx⟩ := hpre
  injection hargs with e1 e2
  rcases hstx with hbad | ⟨sb', soff', dw0, nI, nO, aI, aO, owned, hd, hpt, htc, hinv0, hti, hto, hdt, hown, hgz,
    hphase, hsbo, hfr, hm0, herr, hni, hai, hno, hao, hrd, hwr, hdis⟩
  · subst hbad; cases e1
  subst hpt; injection e1 with e1 e3; subst e1 e3
  have hdw0 := deflateStateInv_unique_de hinv0 hinv; subst hdw0
  have hsbB : m'.blocks sb = m.blocks sb := hob sb hsbo
  have hO : ∀ p, DisjointFrom p owned → ∀ b, PtrBlock p = some b → m'.blocks b = m.blocks b :=
    fun p hd b hp => hob b (fun hm => hd b hp (hown b hm))
  have hO2 : ∀ p, DisjointFrom p (fun b => b ∈ dw0.ownedList ∨ b = sb) → ∀ b, PtrBlock p = some b →
      m'.blocks b = m.blocks b := fun p hd b hp => hob b (fun hm => hd b hp (Or.inl hm))
  have hcs : ∀ p, DisjointFrom p owned → OptCString m p → OptCString m' p := by
    intro p hd hc
    rcases hc with h0 | ⟨b, o, len, rfl, hs⟩
    · exact Or.inl h0
    · exact Or.inr ⟨b, o, len, rfl, by unfold Mem.strlenAt at hs ⊢; rw [hO _ hd b rfl]; exact hs⟩
  have hSF : ∀ fld, readField? prog.tags m' (.ptr sb soff) "z_stream_s" fld =
      readField? prog.tags m (.ptr sb soff) "z_stream_s" fld := fun _ => readField?_congr_block _ hsbB
  have hSN : ∀ fld, readNatField? prog.tags m' (.ptr sb soff) "z_stream_s" fld =
      readNatField? prog.tags m (.ptr sb soff) "z_stream_s" fld := fun _ => readNatField?_congr_block _ hsbB
  have hSI : ∀ fld, readIntField? prog.tags m' (.ptr sb soff) "z_stream_s" fld =
      readIntField? prog.tags m (.ptr sb soff) "z_stream_s" fld := fun _ => readIntField?_congr_block _ hsbB
  -- header block facts
  have hHB : ∀ hb ho, hd = .ptr hb ho → DisjointFrom hd owned → m'.blocks hb = m.blocks hb :=
    fun hb ho e hdj => hO _ hdj hb (by rw [e]; rfl)
  refine ⟨hlib', .ptr sb soff, flush, rfl, Or.inr ⟨sb, soff, dw0, nI, nO, aI, aO, owned, hd, rfl, ?_, hinv',
    ?_, ?_, ?_, hown, hgz'.trans hgz, ?_, hsbo, hfr, hm0, herr, (hSF _).trans hni, (hSN _).trans hai,
    (hSF _).trans hno, (hSN _).trans hao, ?_, ?_, hdis.1, hsl'⟩⟩
  · rcases htc with ⟨b, o, blk, hp, hb, rest⟩; injection hp with e1 e2; subst e1 e2
    exact ⟨_, _, blk, rfl, hsbB.trans hb, rest⟩
  · obtain ⟨t, ht⟩ := hti; exact ⟨t, (hSN _).trans ht⟩
  · obtain ⟨t, ht⟩ := hto; exact ⟨t, (hSN _).trans ht⟩
  · obtain ⟨t, ht⟩ := hdt; exact ⟨t, (hSI _).trans ht⟩
  · rcases hphase with ⟨status, hs, hsphase⟩ | ⟨hhr, hhd⟩
    · exact Or.inl ⟨status, hst'.trans hs, hsphase⟩
    · apply Or.inr
      constructor
      · rcases hhr with h0 | ⟨⟨hb, ho, blk, rfl, hbk, rest⟩, hdH, ⟨v1, r1⟩, ⟨v2, r2⟩, ⟨v3, r3⟩, ⟨v4, r4⟩,
          ⟨ep, elen, re, rel, hep⟩, ⟨np, rn, hon, hdn⟩, ⟨cp, rc, hoc, hdc⟩⟩
        · exact Or.inl h0
        have hB := hHB hb ho rfl hdH
        have rF : ∀ fld, readField? prog.tags m' (.ptr hb ho) "gz_header_s" fld =
            readField? prog.tags m (.ptr hb ho) "gz_header_s" fld := fun _ => readField?_congr_block _ hB
        have rN : ∀ fld, readNatField? prog.tags m' (.ptr hb ho) "gz_header_s" fld =
            readNatField? prog.tags m (.ptr hb ho) "gz_header_s" fld := fun _ => readNatField?_congr_block _ hB
        refine Or.inr ⟨⟨hb, ho, blk, rfl, hB.trans hbk, rest⟩, hdH, ⟨v1, (rF _).trans r1⟩, ⟨v2, (rF _).trans r2⟩,
          ⟨v3, (rF _).trans r3⟩, ⟨v4, (rF _).trans r4⟩, ⟨ep, elen, (rF _).trans re, fun hne => (rN _).trans (rel hne), ?_⟩,
          ⟨np, (rF _).trans rn, hcs np hdn hon, hdn⟩, ⟨cp, (rF _).trans rc, hcs cp hdc hoc, hdc⟩⟩
        rcases hep with h0 | ⟨⟨b, o, blk', hp, hbk', rest'⟩, hdE⟩
        · exact Or.inl h0
        · subst hp; exact Or.inr ⟨⟨b, o, blk', rfl, (hO _ hdE b rfl).trans hbk', rest'⟩, hdE⟩
      · rcases hhd with h0 | ⟨⟨hpd, he, hn, hc⟩, hdo, hst⟩
        · exact Or.inl h0
        -- `hd` is non-null here; recover its block facts from `DeflateHeaderReady`
        rcases hhr with h0 | ⟨⟨hb, ho, blk, rfl, hbk, rest⟩, hdH, _, _, _, _, ⟨ep, elen, re, rel, hep⟩,
          ⟨np, rn, hon, hdn⟩, ⟨cp, rc, hoc, hdc⟩⟩
        · exact Or.inl h0
        have hB := hHB hb ho rfl hdH
        have rF : ∀ fld, readField? prog.tags m' (.ptr hb ho) "gz_header_s" fld =
            readField? prog.tags m (.ptr hb ho) "gz_header_s" fld := fun _ => readField?_congr_block _ hB
        have rN : ∀ fld, readNatField? prog.tags m' (.ptr hb ho) "gz_header_s" fld =
            readNatField? prog.tags m (.ptr hb ho) "gz_header_s" fld := fun _ => readNatField?_congr_block _ hB
        refine Or.inr ⟨⟨hpd, fun e h => he e ((rF _).symm.trans h), fun e h => hn e ((rF _).symm.trans h),
          fun e h => hc e ((rF _).symm.trans h)⟩, ?_, fun status gzidx hs hg => ?_⟩
        · rcases hdo with h0 | ⟨hpd', he', hn', hc'⟩
          · exact Or.inl h0
          · exact Or.inr ⟨hpd', fun e h => he' e ((rF _).symm.trans h), fun e h => hn' e ((rF _).symm.trans h),
              fun e h => hc' e ((rF _).symm.trans h)⟩
        · obtain ⟨k1, k2, k3, k4, k5⟩ := hst status gzidx (hst'.symm.trans hs) (hgi'.symm.trans hg)
          refine ⟨fun h69 el hel => k1 h69 el ((rN _).symm.trans hel), fun h73 np' nb noff nlen hnp hpe hl => ?_,
            fun h91 cp' cb coff clen hcp hpe hl => ?_, fun h69 he => k4 h69 ((rF _).symm.trans he),
            fun h73 he => k5 h73 ((rF _).symm.trans he)⟩
          · have e : np' = np := by rw [(rF _).symm.trans hnp] at rn; exact Option.some.inj rn
            subst e; subst hpe
            exact k2 h73 _ nb noff nlen ((rF _).symm.trans hnp) rfl (by
              unfold Mem.strlenAt at hl ⊢; rw [← hO _ hdn nb rfl]; exact hl)
          · have e : cp' = cp := by rw [(rF _).symm.trans hcp] at rc; exact Option.some.inj rc
            subst e; subst hpe
            exact k3 h91 _ cb coff clen ((rF _).symm.trans hcp) rfl (by
              unfold Mem.strlenAt at hl ⊢; rw [← hO _ hdc cb rfl]; exact hl)
  · rcases hrd with h0 | ⟨⟨b, o, blk, hp, hb, rest⟩, hdj⟩
    · exact Or.inl h0
    · subst hp; exact Or.inr ⟨⟨b, o, blk, rfl, (hO2 _ hdj b rfl).trans hb, rest⟩, hdj⟩
  · rcases hwr with h0 | ⟨⟨b, o, blk, hp, hb, rest⟩, hdj⟩
    · exact Or.inl h0
    · subst hp; exact Or.inr ⟨⟨b, o, blk, rfl, (hO2 _ hdj b rfl).trans hb, rest⟩, hdj⟩

/-- The at-rest slack carried by `DeflatePre`. -/
theorem dap_pre_slack {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} {m : Mem} {os : OSState}
    {sb : BlockId} {soff : Int64} {flush : BitVec IntKind.i32.bits} {dw : DeflateWitness}
    (hpre : DeflatePre prog gEnv m0 os0 m os [.ptr sb soff, .int .i32 flush])
    (hinv : DeflateStateInv prog.tags gEnv m (.ptr sb soff) dw) : DeflateRestSlack prog.tags m dw := by
  obtain ⟨_, sp, fl, hargs, hstx⟩ := hpre
  injection hargs with e1 _
  rcases hstx with hbad | ⟨sb', soff', dw0, nI, nO, aI, aO, owned, hd, hpt, htc, hinv0, hti, hto, hdt, hown, hgz,
    hphase, hsbo, hfr, hm0, hne, hni, hai, hno, hao, hrdi, hwro, hpb⟩
  · subst hbad; cases e1
  subst hpt; injection e1 with e1 e2; subst e1 e2
  have e := deflateStateInv_unique_de hinv0 hinv; subst e
  exact hpb.2

theorem dap_por_pre {m mc m' : Mem} {b : BlockId} {off : Int64} {len : Nat}
    (hb : ∀ x, mc.blocks x = m.blocks x) (h : PreservesOutsideRange mc m' b off len) :
    PreservesOutsideRange m m' b off len :=
  ⟨fun blk hblk => h.1 blk ((hb b).trans hblk), fun blk hblk => h.2 blk ((hb b).trans hblk)⟩

theorem dap_fp_pre {m mc m' : Mem} {S : BlockSet}
    (hb : ∀ x, mc.blocks x = m.blocks x) (h : FramePreserved mc m' S) : FramePreserved m m' S :=
  ⟨fun x hs hn => (h.1 x (by rw [hb x]; exact hs) hn).trans (hb x),
   fun x blk hn h' hS => h.2 x blk ((hb x).trans hn) h' hS⟩

theorem dap_spp_pre {m mc m' : Mem} {S : BlockSet} (hmu : MemBlocksUnchanged m mc)
    (h : StackPostPreserved mc m' S) : StackPostPreserved m m' S :=
  ⟨Nat.le_trans hmu.1 h.1, fun x blk hx hk =>
    let ⟨h1, h2⟩ := h.2 x blk ((hmu.2 x).trans hx) hk; ⟨h1, h2⟩⟩

theorem dap_nhl_pre {m mc m' : Mem} {S : BlockSet}
    (hb : ∀ x, mc.blocks x = m.blocks x) (h : NoHeapLeak mc m' S) : NoHeapLeak m m' S :=
  fun x blk hx hk => by rw [← hb x]; exact h x blk hx hk

/-- `FrozenDeflateParamsPost` from a pre-memory with the same blocks. -/
theorem dap_post_pre_mu0 {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {m mc m' : Mem} {os os' : OSState} {args : List Val} {ret : Val}
    (hmu : MemBlocksUnchanged m mc)
    (hpo : FrozenDeflateParamsPost prog gEnv m0 os0 mc os args ret m' os') :
    FrozenDeflateParamsPost prog gEnv m0 os0 m os args ret m' os' := by
  have hb := hmu.2
  rcases hpo with ⟨⟨hos, hlib, strm, lv, st, r', hargs, hret, hor⟩, strm1, mr, mb, hhd, heff, hnull, hfoot⟩
  refine ⟨⟨hos, hlib, strm, lv, st, r', hargs, hret, ?_⟩, strm1, mr, mb, hhd, DeflateApi.LocalEffect.pre_mu hmu heff,
    hnull, ?_⟩
  · rcases hor with ⟨h1, h2, hmu'⟩ | ⟨sb, soff, dw, nI, nI', nO, nO', aI, aI', aO, aO', e, hinv, hinv', hacc,
      hgz, hwr, hni, hai, hno, hao, hni', hai', hno', hao', hle1, hle2, h19, h20, h21, h22, hpor, hfp, hspp,
      hnhl, hslk⟩
    · exact Or.inl ⟨h1, h2, hmu.trans hmu'⟩
    · subst e
      refine Or.inr ⟨sb, soff, dw, nI, nI', nO, nO', aI, aI', aO, aO', rfl,
        DeflateApi.DeflateStateInv.congr_all (fun x => (hb x).symm) hinv, hinv',
        fun ha => hacc (ha.congr_block (hb sb)), hgz.trans (readField?_congr_block _ (hb _)),
        fun w0 hw0 hne => hwr w0 ((readIntField?_congr_block _ (hb _)).trans hw0) hne,
        (readField?_congr_block _ (hb sb)).symm.trans hni, (readNatField?_congr_block _ (hb sb)).symm.trans hai,
        (readField?_congr_block _ (hb sb)).symm.trans hno, (readNatField?_congr_block _ (hb sb)).symm.trans hao,
        hni', hai', hno', hao', hle1, hle2, h19, h20, h21, fun hlt => ?_,
        dap_por_pre hb hpor, dap_fp_pre hb hfp, dap_spp_pre hmu hspp, dap_nhl_pre hb hnhl, hslk⟩
      obtain ⟨ob, ooff, e1, e2, e3, e4, e5⟩ := h22 hlt
      exact ⟨ob, ooff, e1, e2, e3, dap_por_pre hb e4, e5⟩
  · intro sb soff dw nO aO aO' hp hinv hno hao hao' x hx
    subst hp
    exact hfoot sb soff dw nO aO aO' rfl (DeflateApi.DeflateStateInv.congr_all hb hinv)
      ((readField?_congr_block _ (hb sb)).trans hno) ((readNatField?_congr_block _ (hb sb)).trans hao) hao' x hx

/-- `DapPostE` from a pre-memory with the same blocks. -/
theorem dap_post_pre_mu {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {m mc m' : Mem} {os os' : OSState} {args : List Val} {ret : Val}
    (hmu : MemBlocksUnchanged m mc)
    (hpo : DapPostE prog gEnv m0 os0 mc os args ret m' os') :
    DapPostE prog gEnv m0 os0 m os args ret m' os' :=
  ⟨dap_post_pre_mu0 hmu hpo.1, fun he => hpo.2 (he.congr (hmu.2 _))⟩

theorem dap_ctr_deflate {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (fd : DapDeflateSpec prog gEnv m0 os0 userExt) :
    (dapSpecs h userExt fd).toContracts "deflate" = some fd.spec.toCallContract := by
  have hs : (slideHashSpec h userExt).spec.sym = "slide_hash" := (slideHashSpec h userExt).sym_eq
  have hd : fd.spec.sym = "deflate" := fd.sym_eq
  dsimp only [dapSpecs]
  rw [SpecEnv.toContracts_apply, Zlib.Proof.SpecEnv.insert_ne _ _ (by show "deflate" ≠ "memset"; decide),
    Zlib.Proof.SpecEnv.insert_ne _ _ (by rw [hs]; decide)]
  rw [← hd, Zlib.Proof.SpecEnv.insert_self]
  rfl

/-- The eleven reads of the rest predicate from the core invariant (copy of `dapiW_core_reads`). -/
theorem dap_core_reads {tags : TypeEnv} {gEnv : Env} {m : Mem} {strmPtr : Val} {dw : DeflateWitness}
    (h : DeflateStateInvCore tags gEnv m strmPtr dw) :
    ∃ (sn se ss : Nat) (bs lv bv ma : Int) (pl ml : Nat) (st lf : Int),
      readNatField? tags m (.ptr dw.stBid 0) "internal_state" "sym_next" = some sn ∧
      readNatField? tags m (.ptr dw.stBid 0) "internal_state" "sym_end" = some se ∧
      readNatField? tags m (.ptr dw.stBid 0) "internal_state" "strstart" = some ss ∧
      readIntField? tags m (.ptr dw.stBid 0) "internal_state" "block_start" = some bs ∧
      readIntField? tags m (.ptr dw.stBid 0) "internal_state" "level" = some lv ∧
      readIntField? tags m (.ptr dw.stBid 0) "internal_state" "bi_valid" = some bv ∧
      readIntField? tags m (.ptr dw.stBid 0) "internal_state" "match_available" = some ma ∧
      readNatField? tags m (.ptr dw.stBid 0) "internal_state" "prev_length" = some pl ∧
      readNatField? tags m (.ptr dw.stBid 0) "internal_state" "match_length" = some ml ∧
      readIntField? tags m (.ptr dw.stBid 0) "internal_state" "status" = some st ∧
      readIntField? tags m (.ptr dw.stBid 0) "internal_state" "last_flush" = some lf := by
  rcases h with ⟨_, _, _, _, _, _, _, _, ⟨st, hst, _⟩, _, _, ⟨_, _, lf, lv, _, _, _, _, hlf, hlv, _, _, _, _, _⟩,
    hwinf, hpend, _⟩
  rcases hwinf with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hpos⟩
  rcases hpos with ⟨bs, ml, _, ma, ss, _, _, pl, _, _, _, _, _, _, _, _, hbs, hml, _, hma, hss, _, _, hpl, _⟩
  rcases hpend with ⟨_, _, _, _, sn, se, _, _, _, _, bv, _, _, _, _, _, _, _, _, hsn, hse, _, _, _, _, hbv, _⟩
  exact ⟨sn, se, ss, bs, lv, bv, ma, pl, ml, st, lf, hsn, hse, hss, hbs, hlv, hbv, hma, hpl, hml, hst, hlf⟩

/-- The `w_size` read from the core invariant. -/
theorem dap_wsize_read {tags : TypeEnv} {gEnv : Env} {m : Mem} {strmPtr : Val} {dw : DeflateWitness}
    (h : DeflateStateInvCore tags gEnv m strmPtr dw) :
    ∃ ws, readNatField? tags m (.ptr dw.stBid 0) "internal_state" "w_size" = some ws := by
  rcases h with ⟨_, _, _, _, _, _, _, _, _, _, _, _, hw, _⟩
  rcases hw with ⟨_, ws, _, _, _, r2, _⟩
  exact ⟨ws, r2⟩

/-- `match_available ∈ {0, 1}` from the core invariant. -/
theorem dap_ma01 {tags : TypeEnv} {gEnv : Env} {m : Mem} {strmPtr : Val} {dw : DeflateWitness}
    (h : DeflateStateInvCore tags gEnv m strmPtr dw) {ma : Int}
    (hr : readIntField? tags m (.ptr dw.stBid 0) "internal_state" "match_available" = some ma) :
    ma = 0 ∨ ma = 1 := by
  rcases h with ⟨_, _, _, _, _, _, _, _, _, _, _, _, hwinf, _⟩
  rcases hwinf with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hpos⟩
  rcases hpos with ⟨_, _, _, ma', _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hma, _, _, _, _, _, _, _, _, _,
    _, _, _, _, _, _, _, _, h01, _⟩
  rw [Option.some.inj (hr.symm.trans hma)]; exact h01

/-- The M11 clause of `DMExtra` is the first branch of the invariant's head horizon. -/
theorem dap_m11_of_inv {tags : TypeEnv} {gEnv : Env} {m : Mem} {strmPtr : Val} {dw : DeflateWitness}
    (hinv : DeflateStateInv tags gEnv m strmPtr dw) {lvl : Int} {mt : Nat}
    (hl : readIntField? tags m (.ptr dw.stBid 0) "internal_state" "level" = some lvl)
    (hm : readNatField? tags m (.ptr dw.stBid 0) "internal_state" "matches" = some mt)
    (hc : lvl ≠ 0 ∨ mt = 0) : dmM11HeadClause tags m dw := by
  intro ss look hsize h1 h2 h3
  obtain ⟨ws, rws⟩ := dap_wsize_read hinv.1
  exact (DeflateHeadHorizon.of_reads rfl rfl rfl rfl rfl rfl rfl hinv.2.2.1.2 lvl mt hsize ws ss look
    hl hm h3 rws h1 h2).1 hc

/-- `DMExtra` for a `deflate` call on the stream of a `DeflatePre` state (all from the frozen rest predicate,
the invariant's head horizon and `ZErrmsgReady`). -/
theorem dap_dmextra {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} {m : Mem} {os : OSState}
    {sb : BlockId} {soff : Int64} {fl : BitVec IntKind.i32.bits}
    (hz : ZErrmsgReady prog.tags gEnv m0)
    (hpre : DeflatePre prog gEnv m0 os0 m os [.ptr sb soff, .int .i32 fl]) :
    DMExtra prog gEnv m0 m [.ptr sb soff, .int .i32 fl] := by
  refine ⟨hz, fun sb' soff' flush dw ha hinv sn se ss bs lvl bv r1 r2 r3 r4 r5 r6 => ?_,
    fun sb' soff' flush dw ha hinv lf hlf => ?_, fun sb' soff' flush dw ha hinv hp => ?_,
    fun sb' soff' flush dw ha hinv lvl mt hl hm hc => ?_⟩
  · injection ha with e1 _; injection e1 with e3 e4; subst e3 e4
    obtain ⟨_, _, _, _, _, _, ma, pl, ml, st, lf, _, _, _, _, _, _, q7, q8, q9, q10, q11⟩ := dap_core_reads hinv.1
    obtain ⟨i1, i2, i3, i4, _, _, _, _, _, _, _⟩ :=
      dap_pre_slack hpre hinv sn se ss bs lvl bv ma pl ml st lf r1 r2 r3 r4 r5 r6 q7 q8 q9 q10 q11
    exact ⟨i1, DeflateRestSlack.i2_le (dap_ma01 hinv.1 q7) i2, i3, i4⟩
  · injection ha with e1 _; injection e1 with e3 e4; subst e3 e4
    obtain ⟨sn, se, ss, bs, lv, bv, ma, pl, ml, st, _, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, _⟩ :=
      dap_core_reads hinv.1
    exact (dap_pre_slack hpre hinv sn se ss bs lv bv ma pl ml st lf q1 q2 q3 q4 q5 q6 q7 q8 q9 q10 hlf).2.2.2.2.2.2.2.2.2.1
  · obtain ⟨lb, pbs, pOut, pd, _, _, _, _, _, _, _, _, _, r1, r2, _, r4, r5, _, _, _, _, _, _, _, _, _, k1, _, k3, _,
      _, _, _, _, k9, _⟩ := hinv.1.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have epd : pd = 0 := by rw [hp] at r5; exact (Option.some.inj r5).symm
    have epo : pOut = 0 := k9 epd
    subst epo; simpa using r4
  · exact dap_m11_of_inv hinv hl hm hc

end Zlib.Proof.DeflateApiParams
