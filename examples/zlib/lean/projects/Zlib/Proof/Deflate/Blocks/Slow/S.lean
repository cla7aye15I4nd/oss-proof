import Zlib.Proof.Deflate.Blocks.Slow.Inv

/-!
# `deflate_slow`: packaging, entry, loop introduction and the body / tail split
(`Zlib.Proof.DeflateBlocksSlowS`)

The outer loop carries `slowLoopInvS` (lazy-match state allowed), the `max_insert` insert loop of the
"previous match was better" arm carries a caller-given invariant.
-/

namespace Zlib.Proof

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Deflate
open Zlib.Proof.TreesCore (stackSlotExt_deflateStateInv stackSlotExt_deflateStateInv_back
  stackSlotExt_drop_deflateStateInv deflateStateInv_congr_all FramePreserved.dropBlks_step)

theorem deflateSlowPre2_mono {prog : Prog} {gEnv : Env} {m0 m_clean m : Mem}
    {os0 os : OSState} {args : List Val} {bs : List BlockId}
    (h : InitLibzAllProps prog gEnv m0 os0)
    (hslot : StackSlotExt bs m_clean m)
    (hp : DeflateSlowPre2 prog gEnv m0 os0 m_clean os args) :
    DeflateSlowPre2 prog gEnv m0 os0 m os args := by
  rcases hp with ⟨⟨⟨hlib, sPtr, flush, strmPtr, sb, soff, dw, nI, nO, aI, aO, hargs, hsp, hstrm, hf0, hf5,
      htc, hinv, ⟨st, hst, hst113⟩, ⟨ti, hti⟩, ⟨to_, hto⟩, hlvl_or, hpo, hpend, hsb, hfresh, hm0sb, hsberr,
      r_ni, r_ai, r_no, r_ao, haO, hwr, hdisj, hin_or⟩, sP2, fl2, lvl, hargs2, hlvl, hlvl0⟩,
      stB3, fl3, hargs3, hx, hM22⟩
  subst hsp hstrm hargs
  obtain ⟨rfl, -⟩ := List.cons.inj hargs2
  have e3 := (List.cons.inj hargs3).1
  injection e3 with e3a _
  subst e3a
  rcases htc with ⟨_, _, sblk, hpeq, hsblk, hsperm, hsin, hsal⟩; cases hpeq
  obtain ⟨s0, hs0, _⟩ := hinv.1.2.1
  have hst_eq := hslot.agree dw.stBid (hslot.not_mem_of_some hs0)
  have hsb_eq := hslot.agree sb (hslot.not_mem_of_some hsblk)
  refine ⟨⟨⟨hslot.libGlobalsOk hlib, .ptr dw.stBid 0, flush, .ptr sb soff, sb, soff, dw, nI, nO, aI, aO,
      rfl, rfl, rfl, hf0, hf5, ⟨sb, soff, sblk, rfl, hsb_eq.trans hsblk, hsperm, hsin, hsal⟩,
      stackSlotExt_deflateStateInv h hslot hinv,
      ⟨st, by rw [readIntField?_congr_block _ hst_eq]; exact hst, hst113⟩,
      ⟨ti, by rw [readNatField?_congr_block _ hsb_eq]; exact hti⟩,
      ⟨to_, by rw [readNatField?_congr_block _ hsb_eq]; exact hto⟩, ?_,
      by rw [readField?_congr_block _ hst_eq]; exact hpo,
      by rw [readNatField?_congr_block _ hst_eq]; exact hpend, hsb, hfresh, hm0sb, hsberr,
      by rw [readField?_congr_block _ hsb_eq]; exact r_ni,
      by rw [readNatField?_congr_block _ hsb_eq]; exact r_ai,
      by rw [readField?_congr_block _ hsb_eq]; exact r_no,
      by rw [readNatField?_congr_block _ hsb_eq]; exact r_ao,
      haO, hwr.imp id hslot.writable, hdisj, hin_or.imp id (fun ⟨a, b, c⟩ => ⟨hslot.readable a, b, c⟩)⟩,
    .ptr dw.stBid 0, fl2, lvl, hargs2, by rw [readIntField?_congr_block _ hst_eq]; exact hlvl, hlvl0⟩,
    dw.stBid, fl3, hargs3, hx.congr_block hst_eq, hM22.congr_block hst_eq⟩
  rcases hlvl_or with ⟨l, hl, hl0⟩ | ⟨dt, hdt⟩
  · exact Or.inl ⟨l, by rw [readIntField?_congr_block _ hst_eq]; exact hl, hl0⟩
  · exact Or.inr ⟨dt, by rw [readIntField?_congr_block _ hsb_eq]; exact hdt⟩


theorem slowBlock_link {prog : Prog} {gEnv : Env} {m0 m_clean m : Mem}
    {os0 os : OSState} {args : List Val} {bs : List BlockId}
    (hslot : StackSlotExt bs m_clean m)
    (hp : DeflateSlowPre2 prog gEnv m0 os0 m_clean os args) :
    ∃ sb soff stBid nO aO nI aI, args.head? = some (.ptr stBid 0) ∧
      readField? prog.tags m (.ptr stBid 0) "internal_state" "strm" = some (.ptr sb soff) ∧
      readField? prog.tags m (.ptr sb soff) "z_stream_s" "next_out" = some nO ∧
      readNatField? prog.tags m (.ptr sb soff) "z_stream_s" "avail_out" = some aO ∧
      readField? prog.tags m (.ptr sb soff) "z_stream_s" "next_in" = some nI ∧
      readNatField? prog.tags m (.ptr sb soff) "z_stream_s" "avail_in" = some aI ∧
      sb ∉ bs ∧ stBid ∉ bs ∧ m.blocks sb = m_clean.blocks sb ∧ m.blocks stBid = m_clean.blocks stBid ∧
      (0 < aO → ∀ b, PtrBlock nO = some b → b ∉ bs) ∧ (0 < aI → ∀ b, PtrBlock nI = some b → b ∉ bs) := by
  rcases hp with ⟨⟨⟨_, sPtr, flush, strmPtr, sb, soff, dw, nI, nO, aI, aO, hargs, hsp, hstrm, _, _,
      htc, hinv, _, _, _, _, _, _, _, _, _, _, r_ni, r_ai, r_no, r_ao, haO, hwr, _, hin_or⟩, _⟩, _⟩
  subst hsp hstrm hargs
  rcases htc with ⟨_, _, sblk, hpeq, hsblk, _⟩; cases hpeq
  obtain ⟨s0, hs0, _⟩ := hinv.1.2.1
  have hst_not := hslot.not_mem_of_some hs0
  have hsb_not := hslot.not_mem_of_some hsblk
  have hst_eq := hslot.agree dw.stBid hst_not
  have hsb_eq := hslot.agree sb hsb_not
  refine ⟨sb, soff, dw.stBid, nO, aO, nI, aI, rfl,
    by rw [readField?_congr_block _ hst_eq]; exact hinv.1.2.2.2.2.2.2.2.1,
    by rw [readField?_congr_block _ hsb_eq]; exact r_no,
    by rw [readNatField?_congr_block _ hsb_eq]; exact r_ao,
    by rw [readField?_congr_block _ hsb_eq]; exact r_ni,
    by rw [readNatField?_congr_block _ hsb_eq]; exact r_ai,
    hsb_not, hst_not, hsb_eq, hst_eq, ?_, ?_⟩
  · intro hpos
    obtain ⟨ob, ooff, oblk, rfl, hob, _⟩ := hwr.resolve_left (by omega)
    intro b hb; cases hb; exact hslot.not_mem_of_some hob
  · intro hpos
    rcases hin_or with h0 | ⟨⟨ib, ioff, iblk, rfl, hib, _⟩, _⟩
    · omega
    · intro b hb; cases hb; exact hslot.not_mem_of_some hib

theorem slowBlockPost_stack {prog : Prog} {gEnv : Env} {m0 m_clean m m' : Mem}
    {os0 os os' : OSState} {args : List Val} {rv : Val} {bs : List BlockId}
    (hslot : StackSlotExt bs m_clean m)
    (hp : DeflateSlowPre2 prog gEnv m0 os0 m_clean os args)
    (hpo : dbA1_FrozenBlockPostO prog gEnv m0 os0 m os args rv m' os') :
    m.nextBlock ≤ m'.nextBlock ∧
    (∀ b ∈ bs, ∀ blk, m.blocks b = some blk → blk.kind = .stack → m'.blocks b = some blk) ∧
    (∀ b blk, m.blocks b = some blk → blk.kind = .stack →
      ∃ blk', m'.blocks b = some blk' ∧ blk'.kind = .stack) := by
  obtain ⟨hpo, -⟩ := hpo
  obtain ⟨sbL, soffL, stL, nOL, aOL, nIL, aIL, hhd, hstrmL, hnoL, haoL, _, _, hsbL, _, _, _, hnoL_not, _⟩ :=
    slowBlock_link hslot hp
  rcases hpo with ⟨⟨hos, hlib, sPtr, flush, strmPtr, sb, soff, dw, nI, nI', nO, nO', aI, aI', aO, aO',
      look', mav', pend', r, hargs, hsp, hstrm, hret, hr, hinv, hinv', hacc, hmsg, r_ni, r_ai, r_no, r_ao,
      r_ni', r_ai', r_no', r_ao', r_lk', r_mav', r_pd', haI, haO, hni_eq, hni_lt, hno_eq, hno_lt,
      hr13, hr1, hr2, hr23, hr0, htup, hflds, hpres, hfp, hspp, hnhl, hslk⟩, _⟩
  subst hsp hstrm hargs
  injection hhd with e1; injection e1 with e2; subst e2
  have e3 := hstrmL.symm.trans hinv.1.2.2.2.2.2.2.2.1
  injection e3 with e3; injection e3 with e4 e5; subst e4 e5
  have e6 := Option.some.inj (hnoL.symm.trans r_no); subst e6
  have e7 : aOL = aO := Option.some.inj (haoL.symm.trans r_ao)
  refine ⟨hspp.1, fun b hb blk hblk hk => (hspp.2 b blk hblk hk).1 ?_,
    fun b blk hblk hk => (hspp.2 b blk hblk hk).2⟩
  rintro (rfl | ⟨hlt, hpb⟩)
  · exact hsbL hb
  · exact hnoL_not (by omega) b hpb hb

theorem slowBlockPost_drop {prog : Prog} {gEnv : Env} {m0 m_clean m m_after : Mem}
    {os0 os os' : OSState} {args : List Val} {rv : Val} {bs : List BlockId}
    (hslot : StackSlotExt bs m_clean m)
    (hp : DeflateSlowPre2 prog gEnv m0 os0 m_clean os args)
    (hpo : dbA1_FrozenBlockPostO prog gEnv m0 os0 m os args rv m_after os') :
    dbA1_FrozenBlockPostO prog gEnv m0 os0 m_clean os args rv (dropBlks m_after bs) os' := by
  obtain ⟨hpo, dbM3_hx⟩ := hpo
  have hstk := (slowBlockPost_stack hslot hp ⟨hpo, dbM3_hx⟩).2.1
  have hlib_c := hp.1.1.1
  obtain ⟨sbL, soffL, stL, nOL, aOL, nIL, aIL, hhd, hstrmL, hnoL, haoL, hniL, haiL, hsbL, hstL, hsb_c, hst_c,
    hnoL_not, hniL_not⟩ := slowBlock_link hslot hp
  refine ⟨?_, dbM3_hx.1, dbP1x_Y_drop hpo dbM3_hx.2 hhd hstrmL hsbL hstL hsb_c hst_c⟩
  rcases hpo with ⟨⟨hos, hlib, sPtr, flush, strmPtr, sb, soff, dw, nI, nI', nO, nO', aI, aI', aO, aO',
      look', mav', pend', r, hargs, hsp, hstrm, hret, hr, hinv, hinv', hacc, hmsg, r_ni, r_ai, r_no, r_ao,
      r_ni', r_ai', r_no', r_ao', r_lk', r_mav', r_pd', haI, haO, hni_eq, hni_lt, hno_eq, hno_lt,
      hr13, hr1, hr2, hr23, hr0, htup, hflds, hpres, hfp, hspp, hnhl, hslk⟩, fz⟩
  subst hsp hstrm hargs
  have e1 : stL = dw.stBid := by injection hhd with e1; injection e1 with e2; exact e2.symm
  subst stL
  have e3 := hstrmL.symm.trans hinv.1.2.2.2.2.2.2.2.1
  have e4 : sbL = sb ∧ soffL = soff := by
    injection e3 with e3; injection e3 with e4 e5; exact ⟨e4, e5⟩
  obtain ⟨rfl, rfl⟩ := e4
  have e6 : nOL = nO := Option.some.inj (hnoL.symm.trans r_no)
  have e7 : aOL = aO := Option.some.inj (haoL.symm.trans r_ao)
  have e8 : nIL = nI := Option.some.inj (hniL.symm.trans r_ni)
  have e9 : aIL = aI := Option.some.inj (haiL.symm.trans r_ai)
  subst e6 e7 e8 e9
  have hst_d : (dropBlks m_after bs).blocks dw.stBid = m_after.blocks dw.stBid :=
    dropBlks_blocks_not_mem m_after bs hstL
  have hsb_d : (dropBlks m_after bs).blocks sbL = m_after.blocks sbL :=
    dropBlks_blocks_not_mem m_after bs hsbL
  have rnc : ∀ (off : Int64) (st fld : String),
      readNatField? prog.tags m_clean (.ptr dw.stBid off) st fld =
        readNatField? prog.tags m (.ptr dw.stBid off) st fld :=
    fun _ _ _ => readNatField?_congr_block prog.tags hst_c.symm
  have ric : ∀ (off : Int64) (st fld : String),
      readIntField? prog.tags m_clean (.ptr dw.stBid off) st fld =
        readIntField? prog.tags m (.ptr dw.stBid off) st fld :=
    fun _ _ _ => readIntField?_congr_block prog.tags hst_c.symm
  have rnd : ∀ (off : Int64) (st fld : String),
      readNatField? prog.tags (dropBlks m_after bs) (.ptr dw.stBid off) st fld =
        readNatField? prog.tags m_after (.ptr dw.stBid off) st fld :=
    fun _ _ _ => readNatField?_congr_block prog.tags hst_d
  have rid : ∀ (off : Int64) (st fld : String),
      readIntField? prog.tags (dropBlks m_after bs) (.ptr dw.stBid off) st fld =
        readIntField? prog.tags m_after (.ptr dw.stBid off) st fld :=
    fun _ _ _ => readIntField?_congr_block prog.tags hst_d
  rcases fz with ⟨dw2, sb2, soff2, nO2, aO2, aO2', mr, mb, f1, f2, f3, f4, f5, heff, htouch⟩
  have g1 : dw2.stBid = dw.stBid := by injection f1 with g; injection g with g1; exact g1.symm
  rw [g1] at f2
  have g2 : sb2 = sbL ∧ soff2 = soffL := by
    have g := f2.symm.trans hinv.1.2.2.2.2.2.2.2.1
    injection g with g; injection g with g3 g4; exact ⟨g3, g4⟩
  obtain ⟨rfl, rfl⟩ := g2
  refine ⟨⟨hos, hslot.drop_libGlobalsOk hlib_c hlib, .ptr dw.stBid 0, flush, .ptr sb2 soff2, sb2, soff2, dw,
    nIL, nI', nOL, nO', aIL, aI', aOL, aO', look', mav', pend', r, rfl, rfl, rfl, hret, hr,
    stackSlotExt_deflateStateInv_back hslot hsbL hinv, stackSlotExt_drop_deflateStateInv hslot hstk hsbL hinv',
    fun hc => (hacc (hc.congr_block hsb_c)).congr_block hsb_d,
    (readField?_congr_block _ hsb_d).trans (hmsg.trans (readField?_congr_block _ hsb_c)),
    (readField?_congr_block _ hsb_c.symm).trans r_ni, (readNatField?_congr_block _ hsb_c.symm).trans r_ai,
    (readField?_congr_block _ hsb_c.symm).trans r_no, (readNatField?_congr_block _ hsb_c.symm).trans r_ao,
    (readField?_congr_block _ hsb_d).trans r_ni', (readNatField?_congr_block _ hsb_d).trans r_ai',
    (readField?_congr_block _ hsb_d).trans r_no', (readNatField?_congr_block _ hsb_d).trans r_ao',
    (readNatField?_congr_block _ hst_d).trans r_lk', (readNatField?_congr_block _ hst_d).trans r_mav',
    (readNatField?_congr_block _ hst_d).trans r_pd', haI, haO, hni_eq, fun h => ?_, hno_eq, fun h => ?_,
    fun h => ?_, hr1, hr2, hr23, hr0, fun h1 h2 => ?_, fun fld hm => ?_,
    hslot.drop_preservesOutsideRange hsbL hpres, FramePreserved.dropBlks_step hslot hfp, sppDrop_dr hslot hspp,
    hslot.drop_noHeapLeak hnhl, hslk.congr_block (dropBlks_blocks_not_mem _ _ hstL)⟩,
    dw2, sb2, soff2, nO2, aO2, aO2', mr, mb, f1, by rw [g1]; exact (readField?_congr_block _ hst_c.symm).trans f2,
    (readField?_congr_block _ hsb_c.symm).trans f3, (readNatField?_congr_block _ hsb_c.symm).trans f4,
    (readNatField?_congr_block _ hsb_d).trans f5, LocalEffect.post_drop hslot heff (fun _ _ hf => hf), htouch⟩
  · obtain ⟨ib, ioff, e1, e2, e3⟩ := hni_lt h
    have hib := hniL_not (by omega) ib (by simp [e1, PtrBlock])
    subst e1 e2
    exact ⟨ib, ioff, rfl, rfl, e3.imp id (readable_drop_blk hib)⟩
  · obtain ⟨ob, ooff, e1, e2, e3, e4, e5⟩ := hno_lt h
    have hob := hnoL_not (by omega) ob (by simp [e1, PtrBlock])
    subst e1 e2
    exact ⟨ob, ooff, rfl, rfl, readable_drop_blk hob e3, hslot.drop_preservesOutsideRange hob e4,
      e5.1.imp id (writable_drop_blk hob), dbE_errno_drop hslot hos e5.2⟩
  · obtain ⟨e1, e2, e3, e4, e5, e6, e7⟩ := hr13 h
    refine ⟨e1, (readField?_congr_block _ hst_d).trans e2, (readNatField?_congr_block _ hst_d).trans e3,
      fun hl => ?_, e5, e6, e7⟩
    rw [rid, rnd]; exact e4 (by rw [rid] at hl; exact hl)
  · have := htup h1 h2
    simp only [deflateEmitTuple, rnc, ric, rnd, rid] at this ⊢
    exact this
  · exact (readField?_congr_block _ hst_d).trans ((hflds fld hm).trans (readField?_congr_block _ hst_c))

/-! ## 4. Callee environment shared by `deflate_huff` / `deflate_rle` -/


def slowAnnCfgS (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState)
    (insInv : SymState → Nat → SymState → Prop) (insMeas : SymState → Nat) : AnnConfig where
  loops := fun
    | 0 => some { inv := slowLoopInvS prog gEnv m0 os0, meas := blockLoopMeas prog.tags }
    | 1 => some { inv := insInv, meas := insMeas }
    | _ => none

def deflateSlowAnnS (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState)
    (insInv : SymState → Nat → SymState → Prop) (insMeas : SymState → Nat) : AnnStmt :=
  annotateCStmt (slowAnnCfgS prog gEnv m0 os0 insInv insMeas) deflateTU_fn_deflate_slow.body

theorem deflateSlowAnnS_erase (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState)
    (insInv : SymState → Nat → SymState → Prop) (insMeas : SymState → Nat) :
    (deflateSlowAnnS prog gEnv m0 os0 insInv insMeas).erase = deflateTU_fn_deflate_slow.body :=
  erase_annotateCStmt _ _

def DeflateSlowVCS (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) (userExt : ExtHandler)
    (ffw : FillWindowSpec2 prog gEnv m0 os0 userExt) (ftfb : TrFlushBlockSpecF prog gEnv m0 os0 userExt)
    (ffp : FlushPendingSpec2 prog gEnv m0 os0 userExt) (flm : LongestMatchSpecB prog gEnv m0 os0 userExt)
    (insInv : SymState → Nat → SymState → Prop) (insMeas : SymState → Nat) : Prop :=
  vcFn prog zlibPointerConfig (deflateBlocksSpecEnv ffw ftfb ffp flm) deflateTU_fn_deflate_slow
    (deflateSlowAnnS prog gEnv m0 os0 insInv insMeas) (DeflateSlowPre2 prog gEnv m0 os0)
    (dbA1_FrozenBlockPostO prog gEnv m0 os0)

noncomputable def deflateSlowSpecS {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (ffw : FillWindowSpec2 prog gEnv m0 os0 userExt) (ftfb : TrFlushBlockSpecF prog gEnv m0 os0 userExt)
    (ffp : FlushPendingSpec2 prog gEnv m0 os0 userExt) (flm : LongestMatchSpecB prog gEnv m0 os0 userExt)
    (insInv : SymState → Nat → SymState → Prop) (insMeas : SymState → Nat)
    (hvc : DeflateSlowVCS prog gEnv m0 os0 userExt ffw ftfb ffp flm insInv insMeas) :
    FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) deflateTU_fn_deflate_slow
      (DeflateSlowPre2 prog gEnv m0 os0) (dbA1_FrozenBlockPostO prog gEnv m0 os0) :=
  FrozenCallSpec.of_vcFn_local (deflateBlocksSpecEnv ffw ftfb ffp flm) deflateTU_fn_deflate_slow
    (deflateSlowAnnS prog gEnv m0 os0 insInv insMeas) (DeflateSlowPre2 prog gEnv m0 os0)
    (dbA1_FrozenBlockPostO prog gEnv m0 os0)
    h.prog_fns_deflate_slow (deflateSlowAnnS_erase prog gEnv m0 os0 insInv insMeas)
    (by intro p hp; simp [deflateTU_fn_deflate_slow] at hp; rcases hp with rfl | rfl <;> rfl)
    (Or.inl rfl) deflateBlockPost_ext (deflateSlowPre2_mono h) slowBlockPost_stack
    slowBlockPost_drop hvc

def slowForBodyS (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState)
    (insInv : SymState → Nat → SymState → Prop) (insMeas : SymState → Nat) : AnnStmt :=
  match deflateSlowAnnS prog gEnv m0 os0 insInv insMeas with
  | .block (_ :: _ :: .forLoop _ _ _ b _ _ :: _) => b
  | _ => .nop

def slowTail0S (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState)
    (insInv : SymState → Nat → SymState → Prop) (insMeas : SymState → Nat) : AnnStmt :=
  match deflateSlowAnnS prog gEnv m0 os0 insInv insMeas with
  | .block (_ :: _ :: _ :: t :: _) => t
  | _ => .nop

def slowTailRestS (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState)
    (insInv : SymState → Nat → SymState → Prop) (insMeas : SymState → Nat) : List AnnStmt :=
  match deflateSlowAnnS prog gEnv m0 os0 insInv insMeas with
  | .block (_ :: _ :: _ :: _ :: t) => t
  | _ => []

def slowTailS (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState)
    (insInv : SymState → Nat → SymState → Prop) (insMeas : SymState → Nat) : List AnnStmt :=
  slowTail0S prog gEnv m0 os0 insInv insMeas :: slowTailRestS prog gEnv m0 os0 insInv insMeas

theorem deflateSlowAnn_shapeS (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState)
    (insInv : SymState → Nat → SymState → Prop) (insMeas : SymState → Nat) :
    deflateSlowAnnS prog gEnv m0 os0 insInv insMeas =
      .block (.decl { name := "hash_head", ty := .typedef "IPos" (.int .u32) } ::
        .decl { name := "bflush", ty := .int .i32 } ::
        .forLoop none none none (slowForBodyS prog gEnv m0 os0 insInv insMeas) (slowLoopInvS prog gEnv m0 os0)
          (blockLoopMeas prog.tags) :: slowTail0S prog gEnv m0 os0 insInv insMeas ::
          slowTailRestS prog gEnv m0 os0 insInv insMeas) := rfl

def slowRegs0S (stBid : BlockId) (flush : BitVec IntKind.i32.bits) : RegEnv :=
  [("bflush", .undef, .int .i32), ("hash_head", .undef, .typedef "IPos" (.int .u32)),
   ("flush", .int .i32 flush, .int .i32), ("s", .ptr stBid 0, huffSPtrTy)]

/-- The `break` state of the slow loop (`lookahead == 0`, flushing); lazy state still allowed. -/
def SlowBreakStateS (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) (s0 s2 : SymState) : Prop :=
  s2.os = s0.os ∧ s2.stack = s0.stack ∧
  (∀ x, x ∉ fastScratch → s2.regs.lookup x = s0.regs.lookup x) ∧
  ∃ stBid flush sb soff,
    s0.regs.lookup "s" = some (.ptr stBid 0, huffSPtrTy) ∧
    s0.regs.lookup "flush" = some (.int .i32 flush, .int .i32) ∧
    DeflateSlowPre2 prog gEnv m0 os0 s2.mem s2.os [.ptr stBid 0, .int .i32 flush] ∧
    BlockPostComposes prog gEnv m0 os0 s0.mem s0.os [.ptr stBid 0, .int .i32 flush] s2.mem ∧
    readNatField? prog.tags s2.mem (.ptr stBid 0) "internal_state" "lookahead" = some 0 ∧
    readField? prog.tags s2.mem (.ptr stBid 0) "internal_state" "strm" = some (.ptr sb soff) ∧
    readNatField? prog.tags s2.mem (.ptr sb soff) "z_stream_s" "avail_in" = some 0 ∧
    flush.toInt ≠ 0 ∧
    (∀ sb' soff' dw, dw.stBid = stBid → DeflateStateInv prog.tags gEnv s2.mem (.ptr sb' soff') dw →
      SlowLazyExtra prog.tags s2.mem dw ∧ FastHeadBound prog.tags s2.mem dw) ∧
    (∃ v, s2.regs.lookup "bflush" = some (v, .int .i32))

/-- Narrowed: one iteration of the `deflate_slow` loop body from an invariant state. -/
def SlowBodyVCS (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) (userExt : ExtHandler)
    (ffw : FillWindowSpec2 prog gEnv m0 os0 userExt) (ftfb : TrFlushBlockSpecF prog gEnv m0 os0 userExt)
    (ffp : FlushPendingSpec2 prog gEnv m0 os0 userExt) (flm : LongestMatchSpecB prog gEnv m0 os0 userExt)
    (insInv : SymState → Nat → SymState → Prop) (insMeas : SymState → Nat) : Prop :=
  ∀ (K : ContPost) (s0 s1 : SymState) (n : Nat) (stBid : BlockId) (flush : BitVec IntKind.i32.bits),
    s0.regs.lookup "s" = some (.ptr stBid 0, huffSPtrTy) →
    s0.regs.lookup "flush" = some (.int .i32 flush, .int .i32) →
    s0.regs = slowRegs0S stBid flush → s0.stack = [] →
    slowLoopInvS prog gEnv m0 os0 s0 n s1 →
    (∀ s2, blockLoopMeas prog.tags s2 < n →
      slowLoopInvS prog gEnv m0 os0 s0 (blockLoopMeas prog.tags s2) s2 → K.normal s2) →
    (∀ s2, blockLoopMeas prog.tags s2 < n →
      slowLoopInvS prog gEnv m0 os0 s0 (blockLoopMeas prog.tags s2) s2 → K.onContinue s2) →
    (∀ s2, SlowBreakStateS prog gEnv m0 os0 s0 s2 → K.onBreak s2) →
    (∀ rv m' os', dbA1_FrozenBlockPostO prog gEnv m0 os0 s0.mem s0.os
      [.ptr stBid 0, .int .i32 flush] rv m' os' → K.onReturn rv m' os') →
    vcStmtGen true prog zlibPointerConfig (deflateBlocksSpecEnv ffw ftfb ffp flm).toContracts gEnv huffRetTy
      K s1 (slowForBodyS prog gEnv m0 os0 insInv insMeas)

/-- Narrowed: the tail (pending lazy literal, `insert = min(strstart, 2)`, the `FLUSH_BLOCK`s, returns). -/
def SlowTailVCS (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) (userExt : ExtHandler)
    (ffw : FillWindowSpec2 prog gEnv m0 os0 userExt) (ftfb : TrFlushBlockSpecF prog gEnv m0 os0 userExt)
    (ffp : FlushPendingSpec2 prog gEnv m0 os0 userExt) (flm : LongestMatchSpecB prog gEnv m0 os0 userExt)
    (insInv : SymState → Nat → SymState → Prop) (insMeas : SymState → Nat) : Prop :=
  ∀ (K : ContPost) (s0 s2 : SymState) (stBid : BlockId) (flush : BitVec IntKind.i32.bits),
    s0.regs.lookup "s" = some (.ptr stBid 0, huffSPtrTy) →
    s0.regs.lookup "flush" = some (.int .i32 flush, .int .i32) →
    s0.regs = slowRegs0S stBid flush → s0.stack = [] →
    SlowBreakStateS prog gEnv m0 os0 s0 s2 →
    (∀ rv m' os', dbA1_FrozenBlockPostO prog gEnv m0 os0 s0.mem s0.os
      [.ptr stBid 0, .int .i32 flush] rv m' os' → K.onReturn rv m' os') →
    vcStmtListGen true prog zlibPointerConfig (deflateBlocksSpecEnv ffw ftfb ffp flm).toContracts gEnv huffRetTy
      K s2 (slowTailS prog gEnv m0 os0 insInv insMeas)

/-- Narrowed entry obligation: the lazy-state facts and the head bound at entry (the head bound is M11;
`SlowLazyExtra` follows from `DeflateStateInv`'s window clause plus `3 ≤ match_length → match_available = 1`). -/
def SlowEntryObl (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) : Prop :=
  ∀ m os stBid flush, DeflateSlowPre2 prog gEnv m0 os0 m os [.ptr stBid 0, .int .i32 flush] →
    ∀ sb soff dw, dw.stBid = stBid → DeflateStateInv prog.tags gEnv m (.ptr sb soff) dw →
      SlowLazyExtra prog.tags m dw ∧ FastHeadBound prog.tags m dw

theorem deflateSlowVC_ofS {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (ffw : FillWindowSpec2 prog gEnv m0 os0 userExt) (ftfb : TrFlushBlockSpecF prog gEnv m0 os0 userExt)
    (ffp : FlushPendingSpec2 prog gEnv m0 os0 userExt) (flm : LongestMatchSpecB prog gEnv m0 os0 userExt)
    (insInv : SymState → Nat → SymState → Prop) (insMeas : SymState → Nat)
    (hentry : SlowEntryObl prog gEnv m0 os0)
    (hbody : SlowBodyVCS prog gEnv m0 os0 userExt ffw ftfb ffp flm insInv insMeas)
    (htail : SlowTailVCS prog gEnv m0 os0 userExt ffw ftfb ffp flm insInv insMeas) :
    DeflateSlowVCS prog gEnv m0 os0 userExt ffw ftfb ffp flm insInv insMeas := by
  unfold DeflateSlowVCS
  rw [vcFn_nonVoid rfl rfl rfl, deflateSlowAnn_shapeS]
  rintro m os args _ _ hp
  obtain ⟨stBid, flush, hargs, _⟩ := hp.2
  subst hargs
  dsimp only [deflateTU_fn_deflate_slow, fnEntryState, fnEntryPost,
    List.zip, List.zipWith, List.reverse, List.reverseAux, List.map, List.take]
  vc_zlib_env h
  rw [vcStmt_eq_vcStmtGen, vcStmtGen_block_cons_mk, vcStmtListGen_cons_mk]
  rw [vcStmtGen_decl_mk, vcDeclList_reg_none_mk, vcDeclList_nil_mk]
  refine ⟨by simp [sizeofTy, IntKind.bytes, IntKind.bits, ptrDiffLimit_val],
    by simp [alignofTy, IntKind.align, IntKind.bytes, IntKind.bits], rfl, ?_⟩
  try dsimp only
  rw [vcStmtListGen_cons_mk, vcStmtGen_decl_mk, vcDeclList_reg_none_mk, vcDeclList_nil_mk]
  simp only [sizeofTy_int, alignofTy_int, ptrDiffLimit_val]
  refine ⟨by decide, by decide, rfl, ?_⟩
  try dsimp only
  rw [vcStmtListGen_cons_mk]
  apply vcStmtGen_forLoop_intro
  · exact ⟨rfl, rfl, fun _ _ => rfl, ⟨_, rfl⟩, stBid, flush, rfl, rfl, hp, blockPostComposes_refl, rfl,
      (fun x hx => by simp only [fastScratch, List.mem_cons, List.not_mem_nil, or_false] at hx; rcases hx with rfl | rfl <;> exact ⟨_, _, _, rfl, rfl⟩),
      fun sb soff dw hst hinv => hentry _ _ stBid flush hp sb soff dw hst hinv⟩
  · intro n s1 hinv
    exact hbody _ _ s1 n stBid flush rfl rfl rfl rfl hinv (fun s2 h1 h2 => ⟨h1, h2⟩) (fun s2 h1 h2 => ⟨h1, h2⟩)
      (fun s2 hb => htail _ _ s2 stBid flush rfl rfl rfl rfl hb (fun rv m' os' h => h)) (fun rv m' os' h => h)

/-- `deflate_slow` against the frozen post, with its own lazy-match loop invariant; remaining: the entry
obligation, one loop iteration, and the tail. -/
noncomputable def deflateSlowSpec_closedS {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (ffw : FillWindowSpec2 prog gEnv m0 os0 userExt) (ftfb : TrFlushBlockSpecF prog gEnv m0 os0 userExt)
    (ffp : FlushPendingSpec2 prog gEnv m0 os0 userExt) (flm : LongestMatchSpecB prog gEnv m0 os0 userExt)
    (insInv : SymState → Nat → SymState → Prop) (insMeas : SymState → Nat)
    (hentry : SlowEntryObl prog gEnv m0 os0)
    (hbody : SlowBodyVCS prog gEnv m0 os0 userExt ffw ftfb ffp flm insInv insMeas)
    (htail : SlowTailVCS prog gEnv m0 os0 userExt ffw ftfb ffp flm insInv insMeas) :
    FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) deflateTU_fn_deflate_slow
      (DeflateSlowPre2 prog gEnv m0 os0) (dbA1_FrozenBlockPostO prog gEnv m0 os0) :=
  deflateSlowSpecS h userExt ffw ftfb ffp flm insInv insMeas
    (deflateSlowVC_ofS h userExt ffw ftfb ffp flm insInv insMeas hentry hbody htail)

end Zlib.Proof
