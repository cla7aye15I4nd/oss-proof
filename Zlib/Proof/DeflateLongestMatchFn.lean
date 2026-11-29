import Zlib.Proof.DeflateLongestMatchLoop

/-!
# `longest_match`: post-condition assembly (`Zlib.Proof.DeflateLongestMatchFn`)

`LongestMatchPre2` strengthens `LongestMatchPre` by the non-aliasing clause
"the `z_stream` block `s->strm` points to is not the `deflate_state` block itself"
(the same clause `sb ∉ dw.ownedList` that `LmInitPre` / `FillWindowPre` carry). Without it the
`match_start` write could, for a `z_stream` laid out inside the state block, change
`strm->opaque` and break `DeflateMatchInv` after the call (ruling this out needs an alignment
argument on the byte layout that is not done here).
-/

namespace Zlib.Proof

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Deflate

set_option maxRecDepth 200000
set_option maxHeartbeats 800000

def LongestMatchPre2 (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState)
    (m : Mem) (os : OSState) (args : List Val) : Prop :=
  LongestMatchPre prog gEnv m0 os0 m os args ∧
  ∀ stBid sb soff, args.head? = some (.ptr stBid 0) →
    readField? prog.tags m (.ptr stBid 0) "internal_state" "strm" = some (.ptr sb soff) → sb ≠ stBid

theorem lm_post {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) {m : Mem} {os : OSState} {args : List Val}
    (hpre : LongestMatchPre2 prog gEnv m0 os0 m os args)
    {c : LmCtx} (hc : LmCtxOk prog c) (hm0 : c.m0 = m) (hos0 : c.os0 = os)
    (hst : args.head? = some (.ptr c.stBid 0))
    {bl cm' : Nat} {r : RegEnv} {m' : Mem}
    (hit : LmIter prog c bl cm' { regs := r, stack := [], mem := m', os := c.os0 })
    {v : Nat} (hv : (v = bl ∧ bl ≤ c.look) ∨ (v = c.look ∧ c.look < bl)) :
    FrozenLongestMatchPost prog gEnv m0 os0 m os args (.int .u32 (BitVec.ofNat 32 v)) m' os := by
  obtain ⟨⟨hlib, sPtr, curMatch, strmPtr, dw, lvl, wsize, hsize, strstart, lookahead, prevLen,
    highWater, hargs, hsptr, hinv, r_lv, hlv0, r_ws, r_hs, r_ss, r_la, r_pl, r_hw, hreach, hma,
    hrest⟩, hsbne⟩ := hpre
  subst hsptr
  have hstc : c.stBid = dw.stBid := by
    rw [hargs] at hst; simp only [List.head?_cons, Option.some.injEq, Val.ptr.injEq, and_true] at hst
    exact hst.symm
  obtain ⟨_, _, _, _, _, _, _, _, _, _, hss31, hpl258, _, _, _, r_ssc, r_plc, r_wsc, r_lac, _, _⟩ := hc
  rw [hm0, hstc] at r_ssc r_plc r_wsc r_lac
  have e_ss : c.ss = strstart := Option.some.inj (r_ssc.symm.trans r_ss)
  have e_pl : c.prevLen = prevLen := Option.some.inj (r_plc.symm.trans r_pl)
  have e_ws : 2 ^ c.wb = wsize := Option.some.inj (r_wsc.symm.trans r_ws)
  have e_la : c.look = lookahead := Option.some.inj (r_lac.symm.trans r_la)
  obtain ⟨se, se1, ln, mt, ch, fv, written, -, -, -, shb, hfv, hbl0, hbl1, hms, ⟨msx, hexv⟩, hwr⟩ := hit
  rw [hm0, hos0, hstc] at shb
  have hok := internalStateLayoutOK_of_init h
  have hcomp := internalStateSchemaComplete_of_init h
  have hnd' : [dw.stBid, dw.winBid, dw.prevBid, dw.headBid, dw.pbufBid].Nodup := hinv.1.1
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd'
  have heff : LocalEffect m m' os os [] (fun b => b = dw.stBid) (fun _ => False) (fun _ => False) :=
    LocalEffect.range_to_block1 shb.sh.eff
  have hkeep : ∀ x, x ≠ dw.stBid → (m.blocks x).isSome = true → m'.blocks x = m.blocks x :=
    fun x hne hs => heff.2.2.1 x hs (touchesBlock_nil x) hne id
  have hown := hinv.1.owned_heap
  have hsome : ∀ x ∈ dw.ownedList, (m.blocks x).isSome = true := fun x hx => by
    obtain ⟨blk, hb, _⟩ := hown x hx; simp [hb]
  have hwin_eq := hkeep dw.winBid (Ne.symm hnd'.1.1) (hsome _ (by simp [DeflateWitness.ownedList]))
  have hprev_eq := hkeep dw.prevBid (Ne.symm hnd'.1.2.1) (hsome _ (by simp [DeflateWitness.ownedList]))
  have hhead_eq := hkeep dw.headBid (Ne.symm hnd'.1.2.2.1) (hsome _ (by simp [DeflateWitness.ownedList]))
  have hpbuf_eq := hkeep dw.pbufBid (Ne.symm hnd'.1.2.2.2) (hsome _ (by simp [DeflateWitness.ownedList]))
  have hstrmf := hinv.1.2.2.2.2.2.2.2.1
  obtain ⟨sb, soff, rfl⟩ := strmPtr_ptr_of_state_field hinv.1.2.2.1
  obtain ⟨sblk, hsblk⟩ := strm_blk_some_of_state_field h hinv.1.2.2.1
  have hsb_ne : sb ≠ dw.stBid := hsbne dw.stBid sb soff (by rw [hargs]; rfl) hstrmf
  have hsb_eq := hkeep sb hsb_ne (by simp [hsblk])
  obtain ⟨stblk0, hb0, hk0, hp0, _⟩ := hinv.1.2.1
  have hst_meta : ∀ s0, m.blocks dw.stBid = some s0 →
      ∃ s1, m'.blocks dw.stBid = some s1 ∧
        s1.size = s0.size ∧ s1.align = s0.align ∧ s1.perm = s0.perm ∧ s1.kind = s0.kind := by
    intro s0 hs0
    obtain ⟨s1, hs1, hmeta, _⟩ := heff.2.2.2.1 dw.stBid s0 hs0 (Or.inr rfl) id
    exact ⟨s1, hs1, hmeta.1, hmeta.2.1, hmeta.2.2.1, hmeta.2.2.2.1⟩
  have hrf_un : ∀ fld, fld ≠ "match_start" →
      readField? prog.tags m' (.ptr dw.stBid 0) "internal_state" fld =
        readField? prog.tags m (.ptr dw.stBid 0) "internal_state" fld :=
    fun fld hne => shb.sh.readField?_unchanged hcomp rfl (fun hm => hne (hwr fld hm))
  have hrv : ∀ off ty, 180 ≤ off → off < 2 ^ 62 →
      Sem.readVal prog.tags m' dw.stBid (Int64.ofNat off) ty =
        Sem.readVal prog.tags m dw.stBid (Int64.ofNat off) ty := by
    intro off ty hlo hhi
    obtain ⟨stblk1, hb1⟩ := shb.sh.sAt.blk_some
    obtain ⟨hmeta, hby⟩ := shb.bytesOut stblk0 stblk1 hb0 hb1
    have hoff : (Int64.ofNat off).toInt.toNat = off := by
      rw [int64_ofNat_toInt_dw (by omega), Int.toNat_natCast]
    refine readVal_eq_of_bytes_agree_dw hb0 hb1 hmeta.1 hmeta.2.2.2.2 (fun i _ => ?_)
    refine hby _ (fun f hf hmem => ?_)
    have hfeq := hok.field?_of_mem hf
    rw [hwr _ hmem] at hfeq
    have hsl_fd : internalStateSchema.field? "match_start" =
        some ⟨"match_start", 176, .typedef "uInt" (.int .u32), 4, 4⟩ := by deflate_schema_field_tac
    rw [hsl_fd] at hfeq; cases hfeq
    rw [hoff, show (0 : Int64).toInt.toNat = 0 from rfl]
    dsimp only
    omega
  have hmsr : readNatField? prog.tags m' (.ptr dw.stBid 0) "internal_state" "match_start" =
      some (BitVec.ofNat 32 msx).toNat :=
    shb.sh.sAt.readNatField?_u32 rfl (by deflate_schema_field_tac) hexv rfl
  have hcore' := lm_core_frame hinv.1 hsb_eq hwin_eq hprev_eq hhead_eq hpbuf_eq hst_meta hrf_un hrv
    ⟨_, hmsr⟩ hma
  have hext := lm_extras_frame (tags := prog.tags) hprev_eq hhead_eq hrf_un
  have hlook32 : lookahead < 2 ^ 32 :=
    (readVal_u32_of_readNatField?_schema hok rfl (by deflate_schema_field_tac) rfl r_la).1
  have hv32 : v < 2 ^ 32 := by rcases hv with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> omega
  have hvn : (BitVec.ofNat 32 v).toNat = v := by rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt hv32
  have hvn' : (BitVec.ofNat IntKind.u32.bits v).toNat = v := hvn
  have hlib' : LibGlobalsOk prog gEnv m0 os0 m' os := by
    refine LocalEffect.to_libGlobalsOk hlib heff (fun x hm0x hne => ⟨touchesBlock_nil x, ?_, id⟩)
    rintro rfl
    obtain ⟨blk0, hblk0_g⟩ := Option.isSome_iff_exists.mp hm0x
    have hro := hlib.2.1 _ blk0 hblk0_g hne
    have hm_g := (hlib.2.2.roGlobals _ hm0x hne).trans hblk0_g
    rw [hm_g] at hb0; cases hb0; rw [hp0] at hro; cases hro.1
  refine ⟨⟨rfl, hlib', .ptr dw.stBid 0, curMatch, .ptr sb soff, dw, wsize, strstart, lookahead, prevLen,
    (BitVec.ofNat 32 msx).toNat, BitVec.ofNat 32 v, hargs, rfl, rfl, hinv,
    ⟨hcore', hext.1 hinv.2.1, hext.2.1 hinv.2.2⟩,
    fun hs => ⟨lm_core_frame hs.1 hsb_eq hwin_eq hprev_eq hhead_eq hpbuf_eq hst_meta hrf_un hrv
      ⟨_, hmsr⟩ hma, hext.1 hs.2.1, hext.2.2 hs.2.2.1, hext.2.1 hs.2.2.2⟩,
    r_ws, r_ss, r_la, r_pl, hmsr, ?_, ?_, ?_, hrf_un,
    LocalEffect.to_framePreserved heff (fun _ _ hna => ⟨touchesBlock_nil _, hna, id⟩) (fun _ _ _ => id),
    ⟨heff.1, fun b blk hb hk => by
      have hnm : ¬ b = dw.stBid := by
        rintro rfl; rw [hb] at hb0; cases hb0; rw [hk] at hk0; cases hk0
      have heq := heff.2.2.1 b (by simp [hb]) (touchesBlock_nil b) hnm id
      exact ⟨fun _ => heq.trans hb, ⟨blk, heq.trans hb, hk⟩⟩⟩,
    LocalEffect.to_noHeapLeak heff (fun _ hf => False.elim hf)⟩,
    dw, by rw [hargs]; rfl, heff⟩
  · first | rw [hvn] | rw [hvn'] | erw [hvn]
    rcases hv with ⟨rfl, h1⟩ | ⟨rfl, _⟩ <;> omega
  · first | rw [hvn] | rw [hvn'] | erw [hvn]
    rcases hv with ⟨rfl, _⟩ | ⟨rfl, h2⟩ <;> omega
  · first | rw [hvn] | rw [hvn'] | erw [hvn]
    intro hlt
    have hbl : c.prevLen < bl := by rcases hv with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> omega
    obtain ⟨ms, hmsv, h1, h2, h3⟩ := hms hbl
    rw [hexv] at hmsv
    have hbv : BitVec.ofNat 32 msx = BitVec.ofNat 32 ms := by
      have := Option.some.inj hmsv; exact eq_of_heq (Val.int.inj this).2
    rw [hbv, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    omega

end Zlib.Proof
