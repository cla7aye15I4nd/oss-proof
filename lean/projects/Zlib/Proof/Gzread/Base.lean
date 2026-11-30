import Zlib.Proof.Gzlib.SeekTail

/-! # Shared `gzread.c` Proof Infrastructure (`Zlib.Proof.GzreadBase`)
`StackSlotExt` framing for `GzReadStepPre`, `dropBlks` / block-extension stability of
`GzReadStepPostCore` / `FrozenGzReadStepPostCore`, and `gzStateInvBase_of_gz_mut`
(the `tightPos`-generic version of `gzStateInv_of_gz_mut`). -/

namespace Zlib.Proof

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Gzread Zlib.Proof.GzlibCore

set_option maxRecDepth 200000

/-! ## 1. `StackSlotExt` framing -/

theorem _root_.C99.Proof.VCGen.StackSlotExt.osStrerrorValid {m0 m_clean m : Mem} {os : OSState}
    {disj : BlockId → Prop} {bs : List BlockId} (hslot : StackSlotExt bs m_clean m)
    (h : OsStrerrorValid m0 m_clean os disj) : OsStrerrorValid m0 m os disj := by
  intro b hb
  obtain ⟨h1, h2, h3, blk, hblk, hk, hp⟩ := h b hb
  exact ⟨h1, h2, h3, blk, hslot.blocks_eq_of_some hblk, hk, hp⟩

theorem _root_.C99.Proof.VCGen.StackSlotExt.gzReadStepPreCore {tP : Bool} {prog : Prog} {gEnv : Env}
    {m0 m_clean m : Mem} {os0 os : OSState} {gw : GzWitness} {bs : List BlockId}
    (hslot : StackSlotExt bs m_clean m) (hp : GzReadStepPreCore tP prog gEnv m0 os0 m_clean os gw) :
    GzReadStepPreCore tP prog gEnv m0 os0 m os gw := by
  obtain ⟨hlib, hinv, hmode, hfresh, hstr, hsafe⟩ := hp
  obtain ⟨gblk, hgb, _⟩ := hinv.2.1
  refine ⟨hslot.libGlobalsOk hlib, hslot.gzStateInvBase hinv, ?_, hfresh, hslot.osStrerrorValid hstr,
    hsafe.congr_block (hslot.agree gw.gzBid (hslot.not_mem_of_some hgb)) rfl⟩
  rw [readIntField?_congr_block prog.tags (hslot.agree gw.gzBid (hslot.not_mem_of_some hgb))]; exact hmode

theorem _root_.C99.Proof.VCGen.StackSlotExt.isNone_clean {bs : List BlockId} {m_clean m : Mem} {b : BlockId}
    (hslot : StackSlotExt bs m_clean m) (h : (m.blocks b).isNone = true) : (m_clean.blocks b).isNone = true := by
  cases hc : m_clean.blocks b with
  | none => rfl
  | some blk => rw [hslot.blocks_eq_of_some hc] at h; cases h

theorem _root_.C99.Proof.VCGen.StackSlotExt.drop_stackPostPreserved' {m_clean m m_after : Mem} {bs : List BlockId}
    {ms : BlockSet} (hslot : StackSlotExt bs m_clean m) (hstk' : StackPostPreserved m m_after ms) :
    StackPostPreserved m_clean (dropBlks m_after bs) ms :=
  ⟨Nat.le_trans hslot.next_le hstk'.1, fun b blk hb hk =>
    let hb_not := hslot.not_mem_of_some hb
    let hh := hstk'.2 b blk ((hslot.agree b hb_not).trans hb) hk
    ⟨fun hn => (dropBlks_blocks_not_mem _ _ hb_not).trans (hh.1 hn),
     let ⟨blk', h1, h2⟩ := hh.2; ⟨blk', (dropBlks_blocks_not_mem _ _ hb_not).trans h1, h2⟩⟩⟩

theorem _root_.C99.Proof.VCGen.StackSlotExt.drop_gzStateInvBase {tP cX cI : Bool} {tags : TypeEnv} {gEnv : Env}
    {m_clean m m_after : Mem} {bs : List BlockId} {gw : GzWitness}
    (hslot : StackSlotExt bs m_clean m) (hstk : ∀ x ∈ bs, ∀ b0, m.blocks x = some b0 → b0.kind = .stack → m_after.blocks x = some b0)
    (hi : GzStateInvBase tP cX cI tags gEnv m_after gw) : GzStateInvBase tP cX cI tags gEnv (dropBlks m_after bs) gw :=
  GzStateInvBase.congr_blocks
    (fun b hb => dropBlks_blocks_not_mem _ _ (hslot.drop_blocks_eq_of_nonStack hstk (hi.owned_heap b hb).choose_spec.1 (by rw [(hi.owned_heap b hb).choose_spec.2.1]; decide)).1)
    (fun b _ hba hgk _ => dropBlks_blocks_not_mem _ _ (hslot.drop_blocks_eq_of_nonStack hstk hba (by rw [hgk]; decide)).1) hi

theorem _root_.C99.Proof.VCGen.StackSlotExt.drop_osStrerrorValid {m0 m_clean m m_after : Mem} {os : OSState}
    {disj : BlockId → Prop} {bs : List BlockId} (hslot : StackSlotExt bs m_clean m)
    (hstk : ∀ x ∈ bs, ∀ b0, m.blocks x = some b0 → b0.kind = .stack → m_after.blocks x = some b0)
    (h : OsStrerrorValid m0 m_after os disj) : OsStrerrorValid m0 (dropBlks m_after bs) os disj := by
  intro b hb
  obtain ⟨h1, h2, h3, blk, hblk, hk, hp⟩ := h b hb
  exact ⟨h1, h2, h3, blk, (hslot.drop_blocks_eq_of_nonStack hstk hblk (by rw [hk]; decide)).2, hk, hp⟩

/-! ## 2. `GzReadStepPostCore` / `FrozenGzReadStepPostCore` drop & extension stability -/

theorem GzReadStepPostCore.drop {cX : Bool} {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {m_clean m m_after : Mem} {os os' : OSState} {gw gw' : GzWitness} {extra : BlockSet} {bs : List BlockId}
    (hslot : StackSlotExt bs m_clean m)
    (hstk : ∀ x ∈ bs, ∀ b0, m.blocks x = some b0 → b0.kind = .stack → m_after.blocks x = some b0)
    (hlib0 : LibGlobalsOk prog gEnv m0 os0 m_clean os)
    (hp : GzReadStepPostCore cX prog gEnv m0 os0 m os gw extra m_after os' gw') :
    GzReadStepPostCore cX prog gEnv m0 os0 m_clean os gw extra (dropBlks m_after bs) os' gw' := by
  obtain ⟨hlib, herr, hbid, hpid, hinv, hmode, hfresh, hnew, hstr, hstr2, hfp, hspp, hnhl, hsafe⟩ := hp
  obtain ⟨gblk, hgb, hgk, _⟩ := hinv.owned_heap gw'.gzBid (by simp [GzWitness.ownedList])
  have hgz_not : gw'.gzBid ∉ bs := (hslot.drop_blocks_eq_of_nonStack hstk hgb (by rw [hgk]; decide)).1
  refine ⟨hslot.drop_libGlobalsOk hlib0 hlib, herr, hbid, hpid, hslot.drop_gzStateInvBase hstk hinv, ?_, hfresh,
    fun b hb hnb => hslot.isNone_clean (hnew b hb hnb), hslot.drop_osStrerrorValid hstk hstr,
    fun b hb => (hstr2 b hb).imp id hslot.isNone_clean, hslot.drop_framePreserved hfp,
    hslot.drop_stackPostPreserved' hspp, hslot.drop_noHeapLeak hnhl,
    hsafe.congr_block (dropBlks_blocks_not_mem _ _ hgz_not) rfl⟩
  rw [readIntField?_congr_block prog.tags (dropBlks_blocks_not_mem _ _ hgz_not)]; exact hmode

theorem GzReadStepPostCore.post_ext {cX : Bool} {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {m m1 m2 : Mem} {os os' : OSState} {gw gw' : GzWitness} {extra : BlockSet}
    (hle : m1.nextBlock ≤ m2.nextBlock) (hblks : ∀ b, m2.blocks b = m1.blocks b)
    (hp : GzReadStepPostCore cX prog gEnv m0 os0 m os gw extra m1 os' gw') :
    GzReadStepPostCore cX prog gEnv m0 os0 m os gw extra m2 os' gw' := by
  obtain ⟨hlib, herr, hbid, hpid, hinv, hmode, hfresh, hnew, hstr, hstr2, hfp, hspp, hnhl, hsafe⟩ := hp
  refine ⟨LibGlobalsOk.congr_blocks hblks hlib, herr, hbid, hpid,
    GzStateInvBase.congr_blocks (fun b _ => hblks b) (fun b _ _ _ _ => hblks b) hinv, ?_, hfresh, hnew,
    fun b hb => let ⟨a1, a2, a3, blk, hblk, hk, hpm⟩ := hstr b hb; ⟨a1, a2, a3, blk, (hblks b).trans hblk, hk, hpm⟩,
    hstr2, FramePreserved.congr_blocks_right hblks hfp,
    ⟨Nat.le_trans hspp.1 hle, fun b blk hb hk => let hh := hspp.2 b blk hb hk
      ⟨fun hn => (hblks b).trans (hh.1 hn), let ⟨blk', h1, h2⟩ := hh.2; ⟨blk', (hblks b).trans h1, h2⟩⟩⟩,
    NoHeapLeak.congr_blocks_right hblks hnhl, hsafe.congr_block (hblks _) rfl⟩
  rw [readIntField?_congr_block prog.tags (hblks _)]; exact hmode

theorem FrozenGzReadStepPostCore.drop {cX : Bool} {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {m_clean m m_after : Mem} {os os' : OSState} {gw gw' : GzWitness} {extra : BlockSet} {bs : List BlockId}
    (hslot : StackSlotExt bs m_clean m)
    (hstk : ∀ x ∈ bs, ∀ b0, m.blocks x = some b0 → b0.kind = .stack → m_after.blocks x = some b0)
    (hlib0 : LibGlobalsOk prog gEnv m0 os0 m_clean os)
    (hp : FrozenGzReadStepPostCore cX prog gEnv m0 os0 m os gw extra m_after os' gw') :
    FrozenGzReadStepPostCore cX prog gEnv m0 os0 m_clean os gw extra (dropBlks m_after bs) os' gw' :=
  let ⟨hc, mr, mb, heff, hmod⟩ := hp
  ⟨hc.drop hslot hstk hlib0, mr, mb, heff.post_drop_no_stack_freed hslot, hmod⟩

theorem FrozenGzReadStepPostCore.post_ext {cX : Bool} {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {m m1 m2 : Mem} {os os' : OSState} {gw gw' : GzWitness} {extra : BlockSet}
    (hle : m1.nextBlock ≤ m2.nextBlock) (hblks : ∀ b, m2.blocks b = m1.blocks b)
    (hp : FrozenGzReadStepPostCore cX prog gEnv m0 os0 m os gw extra m1 os' gw') :
    FrozenGzReadStepPostCore cX prog gEnv m0 os0 m os gw extra m2 os' gw' :=
  let ⟨hc, mr, mb, heff, hmod⟩ := hp
  ⟨hc.post_ext hle hblks, mr, mb, heff.post_ext hle hblks, hmod⟩

/-! ## 3. `tightPos`-generic `gz_state` mutation lemma -/

theorem gzStateInvBase_of_gz_mut {tP : Bool} {prog : Prog} {gEnv : Env} {m0 m m' : Mem} {os0 os os' : OSState} {gw : GzWitness}
    {mr : List (BlockId × Nat × Nat)} {clearMsg : Bool} {past' skip' err' xPos' : Int} {wantN xHaveN : Nat}
    (h : InitLibzAllProps prog gEnv m0 os0) (hlib : LibGlobalsOk prog gEnv m0 os0 m os)
    (hinv : GzStateInvBase tP true true prog.tags gEnv m gw) (hfresh : HeapBlocksFreshFromLib m0 os0 gw.ownedList)
    (heff : OSLocalEffect m m' os os' mr (fun _ => False) (fun _ => False) (fun b => clearMsg = true ∧ gw.msg? = some b))
    (hstr_eq : os'.strerrorBlk = os.strerrorBlk) (honly : ∀ r ∈ mr, r.1 = gw.gzBid)
    (hdisj_fixed : ∀ r ∈ mr, (r.2.2 ≤ 24 ∨ 44 ≤ r.2.1) ∧ (r.2.2 ≤ 48 ∨ 88 ≤ r.2.1) ∧ (r.2.2 ≤ 96 ∨ 112 ≤ r.2.1) ∧ (r.2.2 ≤ 136 ∨ 144 ≤ r.2.1) ∧ (r.2.2 ≤ 148 ∨ 248 ≤ r.2.1))
    (hwant_f' : readNatField? prog.tags m' (.ptr gw.gzBid 0) "gz_state" "want" = some wantN)
    (hpast_f' : readIntField? prog.tags m' (.ptr gw.gzBid 0) "gz_state" "past" = some past')
    (hskip_f' : readIntField? prog.tags m' (.ptr gw.gzBid 0) "gz_state" "skip" = some skip')
    (herr_f' : readIntField? prog.tags m' (.ptr gw.gzBid 0) "gz_state" "err" = some err')
    (hxhave_f' : readNatField? prog.tags m' (.ptr gw.gzBid 0) "gzFile_s" "have" = some xHaveN)
    (hxpos_f' : readIntField? prog.tags m' (.ptr gw.gzBid 0) "gzFile_s" "pos" = some xPos')
    (heof_f' : readIntField? prog.tags m (.ptr gw.gzBid 0) "gz_state" "mode" = some 7247 →
      ∃ eof', readIntField? prog.tags m' (.ptr gw.gzBid 0) "gz_state" "eof" = some eof' ∧
        (eof' = 0 ∨ readIntField? prog.tags m (.ptr gw.gzBid 0) "gz_state" "eof" = some eof'))
    (hmsg_ok : if clearMsg = true then readField? prog.tags m' (.ptr gw.gzBid 0) "gz_state" "msg" = some .null
      else (∀ r ∈ mr, r.2.2 ≤ 128 ∨ 136 ≤ r.2.1) ∧ (gw.msg?.isSome = true → err' ≠ -4))
    (hwant_lo' : 8 ≤ wantN) (hwant_hi' : wantN < 2 ^ 31)
    (hsize_or' : ∀ sz, readNatField? prog.tags m (.ptr gw.gzBid 0) "gz_state" "size" = some sz → sz = 0 ∨ sz = wantN)
    (hbnds' : 0 ≤ skip' ∧ xPos' + skip' ≤ 2 ^ 63 - 1 ∧ 0 ≤ xPos' + (xHaveN : Int) ∧ (if tP then xPos' + (xHaveN : Int) ≤ 2 ^ 63 - 1 else xPos' + (xHaveN : Int) ≤ 2 ^ 63) ∧
      (readIntField? prog.tags m (.ptr gw.gzBid 0) "gz_state" "mode" = some 31153 → 0 ≤ xPos'))
    (hsz0_ok : readNatField? prog.tags m (.ptr gw.gzBid 0) "gz_state" "size" = some 0 → xHaveN = 0 ∧ readNatField? prog.tags m' (.ptr gw.gzBid 136) "z_stream_s" "avail_in" = some 0)
    (hread_ok : ∀ sz, readNatField? prog.tags m (.ptr gw.gzBid 0) "gz_state" "size" = some sz → 0 < sz → readIntField? prog.tags m (.ptr gw.gzBid 0) "gz_state" "mode" = some 7247 →
      ((∀ r ∈ mr, r.2.2 ≤ 144 ∨ 148 ≤ r.2.1) ∨ readNatField? prog.tags m' (.ptr gw.gzBid 136) "z_stream_s" "avail_in" = some 0) ∧
      xHaveN ≤ 2 * sz ∧ (xHaveN = 0 ∨ ∀ outBid outBlk, gw.out? = some outBid → m.blocks outBid = some outBlk →
        ∃ xOff, readField? prog.tags m' (.ptr gw.gzBid 0) "gzFile_s" "next" = some (.ptr outBid (Int64.ofNat xOff)) ∧
          xOff + xHaveN ≤ 2 * sz ∧ ∀ j < xHaveN, ∃ u : UInt8, outBlk.bytes (xOff + j) = .byte u))
    (hwrite_ok : ∀ sz, readNatField? prog.tags m (.ptr gw.gzBid 0) "gz_state" "size" = some sz → 0 < sz → readIntField? prog.tags m (.ptr gw.gzBid 0) "gz_state" "mode" = some 31153 →
      xHaveN = 0 ∧ (∀ r ∈ mr, r.2.2 ≤ 144 ∨ 148 ≤ r.2.1) ∧ (∀ r ∈ mr, r.2.2 ≤ 8 ∨ 16 ≤ r.2.1))
    (herr_rng' : -5 ≤ err' ∧ err' ≤ 0 := by decide) :
    GzStateInvBase tP true true prog.tags gEnv m' (if clearMsg then { gw with msg? := none } else gw) := by
  rcases hinv with ⟨hnd, ⟨gzBlk, hgz_m, hgz_k, hgz_p, hgz_sz, hgz_al⟩, ⟨plen, ⟨pblk, hpb_m, hpk_m, hpp_m, hpsz_m, hpal_m⟩, hplen_m, hpath_f⟩, hmsg_m,
    mode, fd, size, want, direct, again, past, level, strat, skip, err, xHave, xPos,
    f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13,
    b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, hmr, hmw, hsz0, hread, hwrite⟩
  have hgz_ne_err : gw.gzBid ≠ os.errnoBlk := by rw [hlib.2.2.errnoBlkEq]; exact (hfresh gw.gzBid (by simp [GzWitness.ownedList])).2
  have hgz_not_msg : ¬ (clearMsg = true ∧ gw.msg? = some gw.gzBid) := fun ⟨_, hm⟩ => by
    dsimp only [GzWitness.ownedList] at hnd; rw [hm] at hnd; simp only [Option.toList_some, List.cons_append] at hnd; exact (List.nodup_cons.mp hnd).1 (by simp)
  have hnt : ∀ x, x ≠ gw.gzBid → ¬ TouchesBlock mr x := fun x hne ⟨r, hr, hrx⟩ => hne (hrx.symm.trans (honly r hr))
  have hroG : ∀ b blk, m.blocks b = some blk → blk.kind = .global → blk.perm = .ro → m'.blocks b = m.blocks b := by
    intro b blk hmb hbk hbp
    have hng : b ≠ gw.gzBid := fun heq => by subst heq; rw [hgz_m] at hmb; cases hmb; rw [hgz_k] at hbk; cases hbk
    have hnf : ¬ (clearMsg = true ∧ gw.msg? = some b) := fun hf => by obtain ⟨_, hfb, hfk, _⟩ := heff.2.2.2.2.2.2.2.1 b hf; rw [hmb] at hfb; cases hfb; rw [hbk] at hfk; cases hfk
    have hne : b ≠ os.errnoBlk := fun heq => by subst heq; obtain ⟨_, heb, _, _, hep, _⟩ := hlib.2.2.errnoValid; rw [heb] at hmb; cases hmb; rw [hep] at hbp; cases hbp
    exact heff.2.2.2.2.1 b (by simp [hmb]) (hnt b hng) id hnf hne (fun _ => hstr_eq)
  have hgz_blk' : HeapRwBlock m' gw.gzBid 248 8 := by
    by_cases htb : TouchesBlock mr gw.gzBid
    · obtain ⟨blk', hb', hm', _⟩ := heff.2.2.2.2.2.1 gw.gzBid gzBlk hgz_m hgz_ne_err (Or.inl htb) hgz_not_msg (fun _ => hstr_eq)
      exact ⟨blk', hb', hm'.2.2.2.1.trans hgz_k, hm'.2.2.1.trans hgz_p, hm'.1.symm ▸ hgz_sz, hm'.2.1.symm ▸ hgz_al⟩
    · exact ⟨gzBlk, (heff.2.2.2.2.1 gw.gzBid (by simp [hgz_m]) htb id hgz_not_msg hgz_ne_err (fun _ => hstr_eq)).trans hgz_m, hgz_k, hgz_p, hgz_sz, hgz_al⟩
  have hpres_gz : ∀ (fld : String) (fd : FieldDesc), gzStateSchema.field? fld = some fd →
      (∀ r ∈ mr, r.2.2 ≤ fd.off ∨ fd.off + fd.sz ≤ r.2.1) → readField? prog.tags m' (.ptr gw.gzBid 0) "gz_state" fld = readField? prog.tags m (.ptr gw.gzBid 0) "gz_state" fld :=
    fun _ _ hf hd => readField?_gz_of_osLocalEffect h heff hgz_m hgz_ne_err hgz_not_msg (fun _ => hstr_eq) hf (fun r hr _ => hd r hr)
  have hst_pres : ∀ (fld : String) (fd : FieldDesc), zStreamSchema.field? fld = some fd →
      (∀ r ∈ mr, r.2.2 ≤ 136 + fd.off ∨ 136 + fd.off + fd.sz ≤ r.2.1) → readField? prog.tags m' (.ptr gw.gzBid 136) "z_stream_s" fld = readField? prog.tags m (.ptr gw.gzBid 136) "z_stream_s" fld :=
    fun _ _ hf hd => readField?_strm_of_osLocalEffect h heff hgz_m hgz_ne_err hgz_not_msg (fun _ => hstr_eq) hf (fun r hr _ => hd r hr)
  have hother_pres : ∀ b, b ∈ gw.in?.toList ++ gw.out?.toList ++ GzWitness.streamOwnedList gw.stream? → (m.blocks b).isSome = true → m'.blocks b = m.blocks b := fun b hb hbm => by
    obtain ⟨hmg, hng, hnm⟩ := gw_owned_other_ne hnd hb
    exact heff.2.2.2.2.1 b hbm (hnt b hng) id (fun ⟨_, h⟩ => hnm h) (by rw [hlib.2.2.errnoBlkEq]; exact (hfresh b hmg).2) (fun _ => hstr_eq)
  have hpath_ne_gz : gw.pathBid ≠ gw.gzBid := fun heq => by dsimp only [GzWitness.ownedList] at hnd; exact (List.nodup_cons.mp hnd).1 (by simp [heq])
  have hpath_not_msg : ¬ (clearMsg = true ∧ gw.msg? = some gw.pathBid) := fun ⟨_, hm⟩ => by
    dsimp only [GzWitness.ownedList] at hnd; rw [hm] at hnd; simp only [Option.toList_some, List.cons_append] at hnd; exact (List.nodup_cons.mp (List.nodup_cons.mp hnd).2).1 (by simp)
  have hpb_eq : m'.blocks gw.pathBid = m.blocks gw.pathBid :=
    heff.2.2.2.2.1 gw.pathBid (by simp [hpb_m]) (hnt _ hpath_ne_gz) id hpath_not_msg (by rw [hlib.2.2.errnoBlkEq]; exact (hfresh gw.pathBid (by simp [GzWitness.ownedList])).2) (fun _ => hstr_eq)
  have hpath_f' : readField? prog.tags m' (.ptr gw.gzBid 0) "gz_state" "path" = some (.ptr gw.pathBid 0) := by
    rw [hpres_gz "path" _ (by gz_schema_field_tac) (fun r hr => by have := (hdisj_fixed r hr).1; dsimp only; omega)]; exact hpath_f
  let gw' : GzWitness := { gw with msg? := if clearMsg then none else gw.msg? }
  have hgw'_eq : (if clearMsg then { gw with msg? := none } else gw) = gw' := by cases clearMsg <;> cases gw <;> rfl
  rw [hgw'_eq]
  have hnd' : gw'.ownedList.Nodup := by rw [← hgw'_eq]; cases clearMsg; exact hnd; exact gw_nodup_clear_msg hnd
  have hmsg' : match gw'.msg? with
      | none => readField? prog.tags m' (.ptr gw.gzBid 0) "gz_state" "msg" = some .null
      | some mb => ∃ mlen, HeapRwBlock m' mb (mlen + 1) 1 ∧ m'.strlenAt mb 0 = some mlen ∧ readField? prog.tags m' (.ptr gw.gzBid 0) "gz_state" "msg" = some (.ptr mb 0) := by
    dsimp only [gw']; cases clearMsg
    · simp only [Bool.false_eq_true, ↓reduceIte] at hmsg_ok ⊢
      cases hmg : gw.msg? with
      | none => rw [hmg] at hmsg_m; rw [hpres_gz "msg" _ (by gz_schema_field_tac) (fun r hr => by have := hmsg_ok.1 r hr; dsimp only; omega)]; exact hmsg_m
      | some mb =>
        rw [hmg] at hmsg_m; obtain ⟨mlen, ⟨mblk, hmb, hmk, hmp, hmsz, hmal⟩, hmlen, hmf⟩ := hmsg_m
        have hmb_ng : mb ≠ gw.gzBid := fun heq => by dsimp only [GzWitness.ownedList] at hnd; rw [hmg, heq] at hnd; simp only [Option.toList_some, List.cons_append] at hnd; exact (List.nodup_cons.mp hnd).1 (by simp)
        have hmb_eq : m'.blocks mb = m.blocks mb := heff.2.2.2.2.1 mb (by simp [hmb]) (hnt mb hmb_ng) id (fun ⟨hc, _⟩ => by cases hc) (by rw [hlib.2.2.errnoBlkEq]; exact (hfresh mb (by simp [GzWitness.ownedList, hmg])).2) (fun _ => hstr_eq)
        exact ⟨mlen, ⟨mblk, hmb_eq.trans hmb, hmk, hmp, hmsz, hmal⟩, by rwa [strlenAt_of_blocks_eq hmb_eq], by rw [hpres_gz "msg" _ (by gz_schema_field_tac) (fun r hr => by have := hmsg_ok.1 r hr; dsimp only; omega)]; exact hmf⟩
    · simp only [↓reduceIte] at hmsg_ok ⊢; exact hmsg_ok
  refine ⟨hnd', hgz_blk', ⟨plen, ⟨pblk, hpb_eq.trans hpb_m, hpk_m, hpp_m, hpsz_m, hpal_m⟩, by rwa [strlenAt_of_blocks_eq hpb_eq], hpath_f'⟩, hmsg',
    mode, fd, size, wantN, direct, again, past', level, strat, skip', err', xHaveN, xPos',
    ?_, ?_, ?_, hwant_f', ?_, ?_, hpast_f', ?_, ?_, hskip_f', herr_f', hxhave_f', hxpos_f',
    b1, ?_, hwant_lo', hwant_hi', hsize_or' size f3, hbnds'.1, hbnds'.2.1, hbnds'.2.2.1, hbnds'.2.2.2.1, fun hm_w => hbnds'.2.2.2.2 (hm_w ▸ f1), ?_, ?_, ?_, ?_, ?_⟩
  · unfold readIntField?; rw [hpres_gz "mode" _ (by gz_schema_field_tac) (fun r hr => by have := (hdisj_fixed r hr).1; dsimp only; omega)]; exact f1
  · unfold readIntField?; rw [hpres_gz "fd" _ (by gz_schema_field_tac) (fun r hr => by have := (hdisj_fixed r hr).1; dsimp only; omega)]; exact f2
  · unfold readNatField?; rw [hpres_gz "size" _ (by gz_schema_field_tac) (fun r hr => by have := (hdisj_fixed r hr).1; dsimp only; omega)]; exact f3
  · unfold readIntField?; rw [hpres_gz "direct" _ (by gz_schema_field_tac) (fun r hr => by have := (hdisj_fixed r hr).2.1; dsimp only; omega)]; exact f5
  · unfold readIntField?; rw [hpres_gz "again" _ (by gz_schema_field_tac) (fun r hr => by have := (hdisj_fixed r hr).2.1; dsimp only; omega)]; exact f6
  · unfold readIntField?; rw [hpres_gz "level" _ (by gz_schema_field_tac) (fun r hr => by have := (hdisj_fixed r hr).2.2.1; dsimp only; omega)]; exact f8
  · unfold readIntField?; rw [hpres_gz "strategy" _ (by gz_schema_field_tac) (fun r hr => by have := (hdisj_fixed r hr).2.2.1; dsimp only; omega)]; exact f9
  · dsimp only [gw']; refine ⟨?_, herr_rng'⟩; cases clearMsg; simpa using hmsg_ok.2; simp
  · intro hm_r
    obtain ⟨junk, how, start, eof0, hj, hh, hst, heof0, hst0, hjb, hs0h, hsph, hhow1_0, heof_ag0⟩ := hmr hm_r
    obtain ⟨eof', heof', heof_or⟩ := heof_f' (hm_r ▸ f1)
    have hreach : (how = 1 → readNatField? prog.tags m' (.ptr gw.gzBid 136) "z_stream_s" "avail_in" = some 0) ∧
        (eof' ≠ 0 → again = 0 ∨ readNatField? prog.tags m' (.ptr gw.gzBid 136) "z_stream_s" "avail_in" = some 0) := by
      rcases Nat.eq_zero_or_pos size with rfl | hsz_pos
      · have hav0 := (hsz0_ok f3).2
        exact ⟨fun _ => hav0, fun _ => Or.inr hav0⟩
      · rcases (hread_ok size f3 hsz_pos (hm_r ▸ f1)).1 with hav_disj | hav0
        · have hav_eq : readNatField? prog.tags m' (.ptr gw.gzBid 136) "z_stream_s" "avail_in" =
              readNatField? prog.tags m (.ptr gw.gzBid 136) "z_stream_s" "avail_in" := by
            unfold readNatField?; rw [hst_pres "avail_in" _ (by gz_schema_field_tac) (fun r hr => by have := hav_disj r hr; dsimp only; omega)]
          refine ⟨fun hh1 => by rw [hav_eq]; exact hhow1_0 hh1, fun hne => ?_⟩
          rcases heof_or with rfl | he_eq
          · exact False.elim (hne rfl)
          · rw [heof0] at he_eq; cases he_eq
            exact (heof_ag0 hne).imp id fun ha0 => by rwa [hav_eq]
        · exact ⟨fun _ => hav0, fun _ => Or.inr hav0⟩
    refine ⟨junk, how, start, eof', ?_, ?_, ?_, heof', hst0, hjb, hs0h, hsph, hreach.1, hreach.2⟩
    · unfold readIntField?; rw [hpres_gz "junk" _ (by gz_schema_field_tac) (fun r hr => by have := (hdisj_fixed r hr).2.1; dsimp only; omega)]; exact hj
    · unfold readIntField?; rw [hpres_gz "how" _ (by gz_schema_field_tac) (fun r hr => by have := (hdisj_fixed r hr).2.1; dsimp only; omega)]; exact hh
    · unfold readIntField?; rw [hpres_gz "start" _ (by gz_schema_field_tac) (fun r hr => by have := (hdisj_fixed r hr).2.1; dsimp only; omega)]; exact hst
  · intro hm_w; obtain ⟨rst, hrst⟩ := hmw hm_w; refine ⟨rst, ?_⟩
    unfold readIntField?; rw [hpres_gz "reset" _ (by gz_schema_field_tac) (fun r hr => by have := (hdisj_fixed r hr).2.2.1; dsimp only; omega)]; exact hrst
  · intro hsz; subst hsz; obtain ⟨h1, h2, h3, _, h5, _, h7, h8⟩ := hsz0 rfl; obtain ⟨hxh0, hav0⟩ := hsz0_ok f3
    exact ⟨h1, h2, h3, hxh0, h5, hav0, h7, h8⟩
  · rintro ⟨hsz_pos, hm_r⟩
    obtain ⟨hd_b, inBid, outBid, iw, inBlk, outBlk, hinw, houtw, hstrw, hin_m, hin_k, hin_p, hin_sz, hin_al, hin_f,
      hout_m, hout_k, hout_p, hout_sz, hout_al, hout_f, hiw, hacc, hhead, ⟨smsg, hsmsg_f, hsmsg_ok⟩, ⟨nextIn, availIn, hni_f, havi_f, hni_ok⟩, _⟩ := hread ⟨hsz_pos, hm_r⟩
    obtain ⟨hav_ok, hxh_le, hxh_next⟩ := hread_ok size f3 hsz_pos (hm_r ▸ f1)
    have hin_eq' := hother_pres inBid (by rw [hinw]; simp) (by simp [hin_m])
    have hout_eq' := hother_pres outBid (by rw [houtw]; simp) (by simp [hout_m])
    have hiw_eq' : ∀ b ∈ iw.ownedList, m'.blocks b = m.blocks b := fun b hb => hother_pres b (by rw [hstrw]; simp [GzWitness.streamOwnedList, hb]) (by obtain ⟨_, hbi, _, _⟩ := hiw.owned_heap b hb; simp [hbi])
    have hst_hi : ∀ fld fd, zStreamSchema.field? fld = some fd → 12 ≤ fd.off → readField? prog.tags m' (.ptr gw.gzBid 136) "z_stream_s" fld = readField? prog.tags m (.ptr gw.gzBid 136) "z_stream_s" fld :=
      fun _ _ hf h12 => hst_pres _ _ hf (fun r hr => by have := (hdisj_fixed r hr).2.2.2.2; have hlt := ((zStreamLayoutOK_of_init h).fieldMeta (StructSchema.field?_mem hf).1).2.1; dsimp only [zStreamSchema] at hlt; omega)
    refine ⟨hd_b, inBid, outBid, iw, inBlk, outBlk, hinw, houtw, hstrw, hin_eq'.trans hin_m, hin_k, hin_p, hin_sz, hin_al,
      by rw [hpres_gz "in" _ (by gz_schema_field_tac) (fun r hr => by have := (hdisj_fixed r hr).2.1; dsimp only; omega)]; exact hin_f,
      hout_eq'.trans hout_m, hout_k, hout_p, hout_sz, hout_al,
      by rw [hpres_gz "out" _ (by gz_schema_field_tac) (fun r hr => by have := (hdisj_fixed r hr).2.1; dsimp only; omega)]; exact hout_f,
      InflateStateInv.congr_blocks rfl hiw_eq'
        ⟨hst_hi "state" _ (by gz_schema_field_tac) (by decide), hst_hi "zalloc" _ (by gz_schema_field_tac) (by decide),
         hst_hi "zfree" _ (by gz_schema_field_tac) (by decide), hst_hi "opaque" _ (by gz_schema_field_tac) (by decide)⟩ hroG hiw,
      ⟨let ⟨a, ha⟩ := hacc.1; ⟨a, by unfold readNatField?; rw [hst_hi "total_in" _ (by gz_schema_field_tac) (by decide)]; exact ha⟩,
       let ⟨a, ha⟩ := hacc.2.1; ⟨a, by unfold readNatField?; rw [hst_hi "total_out" _ (by gz_schema_field_tac) (by decide)]; exact ha⟩,
       let ⟨a, ha⟩ := hacc.2.2.1; ⟨a, by unfold readNatField?; rw [hst_hi "adler" _ (by gz_schema_field_tac) (by decide)]; exact ha⟩,
       let ⟨a, ha⟩ := hacc.2.2.2; ⟨a, by unfold readIntField?; rw [hst_hi "data_type" _ (by gz_schema_field_tac) (by decide)]; exact ha⟩⟩,
      by rw [readField?_congr_block prog.tags (hiw_eq' iw.stBid (List.Mem.head _))]; exact hhead,
      ⟨smsg, by rw [hst_hi "msg" _ (by gz_schema_field_tac) (by decide)]; exact hsmsg_f,
        hsmsg_ok.imp id fun ⟨mb, mblk, heq, hbm, hbk, hbp, ml, hml⟩ => ⟨mb, mblk, heq, (hroG mb mblk hbm hbk hbp).trans hbm, hbk, hbp, ml, by rwa [strlenAt_of_blocks_eq (hroG mb mblk hbm hbk hbp)]⟩⟩,
      ?_, fun _ => ⟨hxh_le, hxh_next.imp id fun hx => hx outBid outBlk houtw hout_m⟩⟩
    · have hni' : readField? prog.tags m' (.ptr gw.gzBid 136) "z_stream_s" "next_in" = some nextIn := by
        rw [hst_pres "next_in" _ (by gz_schema_field_tac) (fun r hr => by have := (hdisj_fixed r hr).2.2.2.1; dsimp only; omega)]; exact hni_f
      rcases hav_ok with hav_disj | hav0
      · exact ⟨nextIn, availIn, hni', by unfold readNatField?; rw [hst_pres "avail_in" _ (by gz_schema_field_tac) (fun r hr => by have := hav_disj r hr; dsimp only; omega)]; exact havi_f, hni_ok⟩
      · exact ⟨nextIn, 0, hni', hav0, Or.inl ⟨rfl, hni_ok.elim And.right fun ⟨o, heq, hle, _⟩ => Or.inr ⟨o, by omega, heq⟩⟩⟩
  · rintro ⟨hsz_pos, hm_w⟩
    obtain ⟨hd_b, _, inBid, inBlk, hinw, hin_m, hin_k, hin_p, hin_sz, hin_al, hin_f, hwi, hdir1, hdir0⟩ := hwrite ⟨hsz_pos, hm_w⟩
    obtain ⟨hxh0, hav_disj, hxn_disj⟩ := hwrite_ok size f3 hsz_pos (hm_w ▸ f1)
    have hin_eq' := hother_pres inBid (by rw [hinw]; simp) (by simp [hin_m])
    have hst_hi : ∀ fld fd, zStreamSchema.field? fld = some fd → 12 ≤ fd.off → readField? prog.tags m' (.ptr gw.gzBid 136) "z_stream_s" fld = readField? prog.tags m (.ptr gw.gzBid 136) "z_stream_s" fld :=
      fun _ _ hf h12 => hst_pres _ _ hf (fun r hr => by have := (hdisj_fixed r hr).2.2.2.2; have hlt := ((zStreamLayoutOK_of_init h).fieldMeta (StructSchema.field?_mem hf).1).2.1; dsimp only [zStreamSchema] at hlt; omega)
    refine ⟨hd_b, hxh0, inBid, inBlk, hinw, hin_eq'.trans hin_m, hin_k, hin_p, hin_sz, hin_al,
      by rw [hpres_gz "in" _ (by gz_schema_field_tac) (fun r hr => by have := (hdisj_fixed r hr).2.1; dsimp only; omega)]; exact hin_f,
      fun _ => let ⟨ni, avi, hni, havi, hok⟩ := hwi rfl; ⟨ni, avi,
        by rw [hst_pres "next_in" _ (by gz_schema_field_tac) (fun r hr => by have := (hdisj_fixed r hr).2.2.2.1; dsimp only; omega)]; exact hni,
        by unfold readNatField?; rw [hst_pres "avail_in" _ (by gz_schema_field_tac) (fun r hr => by have := hav_disj r hr; dsimp only; omega)]; exact havi, hok⟩,
      fun hd1 => hdir1 hd1, fun hd0 => ?_⟩
    obtain ⟨outBid, dw, outBlk, xOff, outOff, avOut, houtw, hstrw, hout_m, hout_k, hout_p, hout_sz, hout_al, hout_f, hdw, hgzhd, ⟨wrap_v, hwrap_f, hwrap_nz⟩, hacc, hxnext, hno, havo, hle1, hle2, hbytes, hslk_d⟩ := hdir0 hd0
    have hout_eq' := hother_pres outBid (by rw [houtw]; simp) (by simp [hout_m])
    have hdw_eq' : ∀ b ∈ dw.ownedList, m'.blocks b = m.blocks b := fun b hb => hother_pres b (by rw [hstrw]; simp [GzWitness.streamOwnedList, hb]) (by obtain ⟨_, hbd, _, _⟩ := hdw.owned_heap b hb; simp [hbd])
    have hxnext' : readField? prog.tags m' (.ptr gw.gzBid 0) "gzFile_s" "next" = some (.ptr outBid (Int64.ofNat xOff)) := by
      rw [readField?_eq_of_osLocalEffect_ranges heff hgz_m hgz_ne_err hgz_not_msg (fun _ => hstr_eq) (h.base.prog_tags_eq ▸ fieldLayout_gzFile_s_next) (by decide)
        (fun r hr _ => by have := hxn_disj r hr; have hv8 : (Int64.ofInt ((0 : Int64).toInt + (8 : Nat))).toInt.toNat = 8 := rfl; rw [hv8, sizeofTy_ptr]; omega)]; exact hxnext
    exact ⟨outBid, dw, outBlk, xOff, outOff, avOut, houtw, hstrw, hout_eq'.trans hout_m, hout_k, hout_p, hout_sz, hout_al,
      by rw [hpres_gz "out" _ (by gz_schema_field_tac) (fun r hr => by have := (hdisj_fixed r hr).2.1; dsimp only; omega)]; exact hout_f,
      DeflateStateInv.congr_blocks hdw_eq'
        ⟨hst_hi "state" _ (by gz_schema_field_tac) (by decide), hst_hi "zalloc" _ (by gz_schema_field_tac) (by decide),
         hst_hi "zfree" _ (by gz_schema_field_tac) (by decide), hst_hi "opaque" _ (by gz_schema_field_tac) (by decide),
         hst_hi "adler" _ (by gz_schema_field_tac) (by decide)⟩ hdw,
      by rw [readField?_congr_block prog.tags (hdw_eq' dw.stBid (.head _))]; exact hgzhd,
      ⟨wrap_v, by rw [readIntField?_congr_block prog.tags (hdw_eq' dw.stBid (.head _))]; exact hwrap_f, hwrap_nz⟩,
      ⟨let ⟨a, ha⟩ := hacc.1; ⟨a, by unfold readNatField?; rw [hst_hi "total_in" _ (by gz_schema_field_tac) (by decide)]; exact ha⟩,
       let ⟨a, ha⟩ := hacc.2.1; ⟨a, by unfold readNatField?; rw [hst_hi "total_out" _ (by gz_schema_field_tac) (by decide)]; exact ha⟩,
       let ⟨a, ha⟩ := hacc.2.2.1; ⟨a, by unfold readNatField?; rw [hst_hi "adler" _ (by gz_schema_field_tac) (by decide)]; exact ha⟩,
       let ⟨a, ha⟩ := hacc.2.2.2; ⟨a, by unfold readIntField?; rw [hst_hi "data_type" _ (by gz_schema_field_tac) (by decide)]; exact ha⟩⟩,
      hxnext', by rw [hst_hi "next_out" _ (by gz_schema_field_tac) (by decide)]; exact hno,
      by unfold readNatField?; rw [hst_hi "avail_out" _ (by gz_schema_field_tac) (by decide)]; exact havo, hle1, hle2, hbytes, hslk_d.congr_block (hdw_eq' dw.stBid (.head _))⟩

/-- Any in-place `gz_state` update confined to `gw.gzBid` (no allocation, no frees, no `errno` /
`strerror` change) that re-establishes `GzStateInvCore true true` and `mode == GZ_READ` yields the
frozen `GZ_READ` step postcondition with the same witness. -/
theorem frozenGzReadStepPost_of_gzOnly {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {m m' : Mem} {os : OSState} {gw : GzWitness} {mr : List (BlockId × Nat × Nat)}
    (hpre : GzReadStepPre prog gEnv m0 os0 m os gw)
    (heff : OSLocalEffect m m' os os mr (fun _ => False) (fun _ => False) (fun _ => False))
    (honly : ∀ r ∈ mr, r.1 = gw.gzBid)
    (hinv' : GzStateInvCore true true prog.tags gEnv m' gw)
    (hmode' : readIntField? prog.tags m' (.ptr gw.gzBid 0) "gz_state" "mode" = some 7247)
    (hsafe' : GzStrmMsgSafe prog.tags m' os gw.gzBid) :
    FrozenGzReadStepPost prog gEnv m0 os0 m os gw (fun _ => False) m' os gw := by
  obtain ⟨hlib, hinv, _, hfresh, hstr, _⟩ := hpre
  obtain ⟨gblk, hgb, hgk, _⟩ := hinv.owned_heap gw.gzBid (by simp [GzWitness.ownedList])
  have hgz_mem : gw.gzBid ∈ gw.ownedList := by simp [GzWitness.ownedList]
  have hnt : ∀ b, b ≠ gw.gzBid → ¬ TouchesBlock mr b := fun b hne ⟨r, hr, hrb⟩ => hne (hrb.symm.trans (honly r hr))
  have hfp_gen : ∀ A : BlockSet, (∀ b, ¬ A b → b ≠ gw.gzBid ∧ b ≠ os.errnoBlk) → FramePreserved m m' A := fun A hA =>
    OSLocalEffect.to_framePreserved heff (fun b _ hna => let ⟨h1, h2⟩ := hA b hna; ⟨hnt b h1, id, id, h2, fun _ => rfl⟩) (fun _ _ _ hf => hf)
  obtain ⟨eblk, heblk, hesz, heal, heperm, hekind⟩ := hlib.2.2.errnoValid
  obtain ⟨eblk', heblk', hmeta, _⟩ := heff.2.2.2.2.2.2.1 eblk heblk id (fun _ => rfl)
  have hlib' : LibGlobalsOk prog gEnv m0 os0 m' os :=
    LibGlobalsOk.of_framePreserved hlib (hfp_gen (fun b => b = gw.gzBid ∨ b = os.errnoBlk) (fun b hb => not_or.mp hb))
      (fun b hm0 hne hc => hc.elim
        (fun heq => by
          subst heq
          have h1 := (hfresh gw.gzBid hgz_mem).1
          rw [Option.isNone_iff_eq_none] at h1; rw [h1] at hm0; cases hm0)
        (fun heq => hne (heq.trans hlib.2.2.errnoBlkEq)))
      rfl ⟨eblk', heblk', by have := hmeta.1; omega, by have := hmeta.2.1; omega,
        hmeta.2.2.1.trans heperm, hmeta.2.2.2.1.trans hekind⟩
  have hstr' : OsStrerrorValid m0 m' os (fun b => b ∈ gw.ownedList) := fun b hb => by
    obtain ⟨h1, h2, h3, blk, hblk, hk, hp⟩ := hstr b hb
    have hne : b ≠ gw.gzBid := fun heq => h1 (by rw [heq]; exact hgz_mem)
    exact ⟨h1, h2, h3, blk, (heff.2.2.2.2.1 b (by simp [hblk]) (hnt b hne) id id h3 (fun _ => rfl)).trans hblk, hk, hp⟩
  have hspp : StackPostPreserved m m' (fun _ => False) := heff.to_stackPostPreserved_lib hlib rfl
    (fun b blk hb hk => ⟨hnt b (fun heq => by subst heq; rw [hgb] at hb; cases hb; rw [hgk] at hk; cases hk), id⟩)
  refine ⟨⟨hlib', rfl, rfl, rfl, hinv', hmode', hfresh, fun b hb hnb => absurd hb hnb, hstr', fun b hb => Or.inl hb,
    hfp_gen _ (fun b hb => ⟨fun heq => hb (Or.inl (by rw [heq]; exact hgz_mem)),
      fun heq => hb (Or.inr (Or.inr (Or.inr (Or.inl heq))))⟩), hspp, OSLocalEffect.to_noHeapLeak heff (fun _ hf => hf.elim), hsafe'⟩,
    mr, fun _ => False,
    (heff.mono (fun _ _ h => h) (fun _ h => h) (fun _ h => h) (fun _ hf => hf.elim)).congr_freed
      (fun _ => ⟨False.elim, fun ⟨h1, h2⟩ => h2 h1⟩), ?_⟩
  intro b hb
  rcases hb with ⟨r, hr, hrb⟩ | hf
  · exact Or.inl (by rw [← hrb, honly r hr]; exact hgz_mem)
  · exact hf.elim

end Zlib.Proof
