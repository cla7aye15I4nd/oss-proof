import Zlib.Proof.Gzwrite.Preds
import Zlib.Proof.Deflate.Main.Spec
import Zlib.Proof.Gzwrite.DeflXDef

/-! # `gz_comp` frame obligations and packaging (`Zlib.Proof.GzwriteCompSpec`)

`gzCompSpecs`: callee environment of `gz_comp` (`gz_init` with its frozen field type, `deflate` against the
corrected `GzwDeflatePostW`, `deflateReset` with its frozen field type, `gz_error` (core), libc `write` and
`strerror`).  `gzCompSpecOfVC` turns a `vcFn` proof of the body against `GzCompPre` / `GzCompPostW` into a
`FrozenCallSpec`; `FrozenCallSpec.weakenPost`-style projection to the frozen post is by `GzCompPostW.toFrozen`. -/

namespace Zlib.Proof
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Gzwrite Zlib.Proof.GzlibCore
set_option maxRecDepth 200000

noncomputable def gzCompSpecs {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    {PI : Mem → OSState → List Val → Val → Mem → OSState → Prop}
    (I : FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) gzwriteTU_fn_gz_init
      (GzInitPre prog gEnv m0 os0) PI)
    (D : FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) Zlib.Deflate.deflateTU_fn_deflate
      (DeflatePre prog gEnv m0 os0) (GzwDeflPostX prog gEnv m0 os0))
    (R : FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) Zlib.Deflate.deflateTU_fn_deflateReset
      (DeflateResetPre prog gEnv m0 os0) (FrozenDeflateResetPost prog gEnv m0 os0)) :
    SpecEnv prog zlibPointerConfig (zlibExt userExt)
  | "gz_init" => some I.spec
  | "deflate" => some D.spec
  | "deflateReset" => some R.spec
  | "gz_error" => some (gz_errorCoreSpec h userExt).spec
  | "write" => some (writeSpec h.prog_fns_write fun _ _ _ _ => by simp [zlibExt, isStdLibcSym, stdLibcProtos])
  | "strerror" => some (strerrorSpec h.prog_fns_strerror fun _ _ _ _ => by simp [zlibExt, isStdLibcSym, stdLibcProtos])
  | _ => none

theorem readable_congr_w {m m' : Mem} {p : Val} {n : Nat}
    (h : ∀ b o, p = .ptr b o → m'.blocks b = m.blocks b) (hr : Readable m p n) : Readable m' p n := by
  obtain ⟨b, off, blk, rfl, hb, hin, hby⟩ := hr
  exact ⟨b, off, blk, rfl, (h b off rfl).trans hb, hin, hby⟩

theorem gzCompPre_mono {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {m_clean m : Mem} {os : OSState} {args : List Val} {bs : List BlockId}
    (hslot : StackSlotExt bs m_clean m) (hp : GzCompPre prog gEnv m0 os0 m_clean os args) :
    GzCompPre prog gEnv m0 os0 m os args := by
  obtain ⟨gw, flush, hargs, hstep, hf0, hf5, hcase⟩ := hp
  obtain ⟨gblk, hgb, _⟩ := hstep.2.1.2.1
  have hag := hslot.agree gw.gzBid (hslot.not_mem_of_some hgb)
  refine ⟨gw, flush, hargs, hslot.gzWriteStepPreCore hstep, hf0, hf5, ?_⟩
  rcases hcase with h0 | ⟨sz, nI, aI, hsz, hpos, hni, hav, hrd, hdisj⟩
  · exact Or.inl (by rw [readNatField?_congr_block prog.tags hag]; exact h0)
  · refine Or.inr ⟨sz, nI, aI, by rw [readNatField?_congr_block prog.tags hag]; exact hsz, hpos,
      by rw [readField?_congr_block prog.tags hag]; exact hni, by rw [readNatField?_congr_block prog.tags hag]; exact hav,
      hrd.imp id (fun hr => ?_), hdisj⟩
    have hr0 := hr
    obtain ⟨b, off, blk, rfl, hb, _⟩ := hr
    exact readable_congr_w (fun _ _ he => by
      cases he; exact hslot.agree b (hslot.not_mem_of_some hb)) hr0

/-- The `size > 0` clause of `GzCompPost`, transported along a change of the pre- and post-memories. -/
theorem gzCompCase_congr {prog : Prog} {m m' n n' : Mem} {gw gw' : GzWitness} {flush r : BitVec 32}
    (hpre_eq : ∀ st fld off, readField? prog.tags n (.ptr gw.gzBid off) st fld = readField? prog.tags m (.ptr gw.gzBid off) st fld)
    (hpost_eq : ∀ st fld off, readField? prog.tags n' (.ptr gw'.gzBid off) st fld = readField? prog.tags m' (.ptr gw'.gzBid off) st fld)
    (hin_blk : ∀ ib, gw.in? = some ib → m'.blocks ib = m.blocks ib → n'.blocks ib = n.blocks ib)
    (hrd : ∀ sz nI aI, readNatField? prog.tags n (.ptr gw.gzBid 0) "gz_state" "size" = some sz → sz > 0 →
      readField? prog.tags n (.ptr gw.gzBid 136) "z_stream_s" "next_in" = some nI →
      readNatField? prog.tags n (.ptr gw.gzBid 136) "z_stream_s" "avail_in" = some aI → 0 < aI →
      ∀ ib ioff, nI = .ptr ib ioff → n'.blocks ib = m'.blocks ib)
    (hcase : ∀ sz nextIn availIn,
      readNatField? prog.tags m (.ptr gw.gzBid 0) "gz_state" "size" = some sz → sz > 0 →
      readField? prog.tags m (.ptr gw.gzBid 136) "z_stream_s" "next_in" = some nextIn →
      readNatField? prog.tags m (.ptr gw.gzBid 136) "z_stream_s" "avail_in" = some availIn →
      gw'.in? = gw.in? ∧
      readNatField? prog.tags m' (.ptr gw'.gzBid 0) "gz_state" "size" = some sz ∧
      (∀ ib, gw.in? = some ib → m'.blocks ib = m.blocks ib) ∧
      ∃ nextIn' availIn',
        readField? prog.tags m' (.ptr gw'.gzBid 136) "z_stream_s" "next_in" = some nextIn' ∧
        readNatField? prog.tags m' (.ptr gw'.gzBid 136) "z_stream_s" "avail_in" = some availIn' ∧
        availIn' ≤ availIn ∧
        (availIn' = availIn → nextIn' = nextIn) ∧
        (availIn' < availIn → ∃ ib ioff, nextIn = .ptr ib ioff ∧
          nextIn' = .ptr ib (Int64.ofInt (ioff.toInt + (availIn - availIn'))) ∧
          (availIn' = 0 ∨ Readable m' nextIn' availIn')) ∧
        (flush.toInt ≠ 4 → r.toInt = 0 → availIn' = 0)) :
    ∀ sz nextIn availIn,
      readNatField? prog.tags n (.ptr gw.gzBid 0) "gz_state" "size" = some sz → sz > 0 →
      readField? prog.tags n (.ptr gw.gzBid 136) "z_stream_s" "next_in" = some nextIn →
      readNatField? prog.tags n (.ptr gw.gzBid 136) "z_stream_s" "avail_in" = some availIn →
      gw'.in? = gw.in? ∧
      readNatField? prog.tags n' (.ptr gw'.gzBid 0) "gz_state" "size" = some sz ∧
      (∀ ib, gw.in? = some ib → n'.blocks ib = n.blocks ib) ∧
      ∃ nextIn' availIn',
        readField? prog.tags n' (.ptr gw'.gzBid 136) "z_stream_s" "next_in" = some nextIn' ∧
        readNatField? prog.tags n' (.ptr gw'.gzBid 136) "z_stream_s" "avail_in" = some availIn' ∧
        availIn' ≤ availIn ∧
        (availIn' = availIn → nextIn' = nextIn) ∧
        (availIn' < availIn → ∃ ib ioff, nextIn = .ptr ib ioff ∧
          nextIn' = .ptr ib (Int64.ofInt (ioff.toInt + (availIn - availIn'))) ∧
          (availIn' = 0 ∨ Readable n' nextIn' availIn')) ∧
        (flush.toInt ≠ 4 → r.toInt = 0 → availIn' = 0) := by
  intro sz nI aI hsz hpos hni hav
  have hsz' : readNatField? prog.tags m (.ptr gw.gzBid 0) "gz_state" "size" = some sz := by
    unfold readNatField? at hsz ⊢; rw [← hpre_eq]; exact hsz
  have hni' : readField? prog.tags m (.ptr gw.gzBid 136) "z_stream_s" "next_in" = some nI := by rw [← hpre_eq]; exact hni
  have hav' : readNatField? prog.tags m (.ptr gw.gzBid 136) "z_stream_s" "avail_in" = some aI := by
    unfold readNatField? at hav ⊢; rw [← hpre_eq]; exact hav
  obtain ⟨hin, hsz1, hblk, nI', aI', hni1, hav1, hle, heq, hlt, hz⟩ := hcase sz nI aI hsz' hpos hni' hav'
  refine ⟨hin, by unfold readNatField? at hsz1 ⊢; rw [hpost_eq]; exact hsz1, fun ib hi => hin_blk ib hi (hblk ib hi),
    nI', aI', by rw [hpost_eq]; exact hni1, by unfold readNatField? at hav1 ⊢; rw [hpost_eq]; exact hav1, hle, heq,
    fun hl => ?_, hz⟩
  obtain ⟨ib, ioff, h1, h2, h3⟩ := hlt hl
  refine ⟨ib, ioff, h1, h2, h3.imp id (fun hr => readable_congr_w (fun b o he => ?_) hr)⟩
  rw [h2] at he; cases he
  exact hrd sz nI aI hsz hpos hni hav (by omega) ib ioff h1

theorem gzCompPostW_ext {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {m m1 m2 : Mem} {os os' : OSState} {args : List Val} {rv : Val}
    (hle : m1.nextBlock ≤ m2.nextBlock) (hblks : ∀ b, m2.blocks b = m1.blocks b)
    (hpo : GzCompPostW prog gEnv m0 os0 m os args rv m1 os') :
    GzCompPostW prog gEnv m0 os0 m os args rv m2 os' := by
  obtain ⟨⟨⟨gw, flush, r, gw', hargs, hrv, hr, hpos, hflds, herr, hsz0, hcase, hstep⟩, gwa, fla, gwa', hargsa, hfz⟩, hW⟩ := hpo
  have hg := hblks gw'.gzBid
  refine ⟨⟨⟨gw, flush, r, gw', hargs, hrv, hr, by rw [readIntField?_congr_block prog.tags hg]; exact hpos,
    fun fld hf => by rw [readField?_congr_block prog.tags hg]; exact hflds fld hf,
    fun h1 => by obtain ⟨e, he, hne⟩ := herr h1; exact ⟨e, by rw [readIntField?_congr_block prog.tags hg]; exact he, hne⟩,
    fun h0 => GzStateInvBase.congr_blocks (fun b _ => hblks b) (fun b _ _ _ _ => hblks b) (hsz0 h0),
    gzCompCase_congr (fun _ _ _ => rfl) (fun _ _ _ => readField?_congr_block prog.tags hg)
      (fun ib _ he => (hblks ib).trans he) (fun _ _ _ _ _ _ _ _ ib _ _ => hblks ib) hcase,
    hstep.post_ext hle hblks⟩, gwa, fla, gwa', hargsa, hfz.post_ext hle hblks⟩,
    fun gz sz hh hs hp => by rw [readField?_congr_block prog.tags (hblks gz)]; exact hW gz sz hh hs hp⟩

theorem gzCompPostW_stack {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {m_clean m m' : Mem} {os os' : OSState} {args : List Val} {rv : Val} {bs : List BlockId}
    (_hslot : StackSlotExt bs m_clean m) (_hp : GzCompPre prog gEnv m0 os0 m_clean os args)
    (hpo : GzCompPostW prog gEnv m0 os0 m os args rv m' os') :
    m.nextBlock ≤ m'.nextBlock ∧
    (∀ b ∈ bs, ∀ blk, m.blocks b = some blk → blk.kind = .stack → m'.blocks b = some blk) ∧
    (∀ b blk, m.blocks b = some blk → blk.kind = .stack →
      ∃ blk', m'.blocks b = some blk' ∧ blk'.kind = .stack) := by
  obtain ⟨⟨⟨_, _, _, _, _, _, _, _, _, _, _, _, hstep⟩, _⟩, _⟩ := hpo
  have hspp := hstep.2.2.2.2.2.2.2.2.2.2.2.2.1
  exact ⟨hspp.1, fun x _ blk hbm hk => (hspp.2 x blk hbm hk).1 (fun h => h), fun x blk hbm hk => (hspp.2 x blk hbm hk).2⟩

theorem gzCompPostW_drop {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {m_clean m m_after : Mem} {os os' : OSState} {args : List Val} {rv : Val} {bs : List BlockId}
    (hslot : StackSlotExt bs m_clean m)
    (hstk : ∀ x ∈ bs, ∀ b0, m.blocks x = some b0 → b0.kind = .stack → m_after.blocks x = some b0)
    (hp : GzCompPre prog gEnv m0 os0 m_clean os args)
    (hpo : GzCompPostW prog gEnv m0 os0 m os args rv m_after os') :
    GzCompPostW prog gEnv m0 os0 m_clean os args rv (dropBlks m_after bs) os' := by
  obtain ⟨gw0, fl0, hargs0, hstep0, _, _, hcase0⟩ := hp
  have hlib0 := hstep0.1
  obtain ⟨gblk, hgb, _⟩ := hstep0.2.1.2.1
  have hgz_n : gw0.gzBid ∉ bs := hslot.not_mem_of_some hgb
  obtain ⟨⟨⟨gw, flush, r, gw', hargs, hrv, hr, hpos, hflds, herr, hsz0, hcase, hstep⟩, gwa, fla, gwa', hargsa, hfz⟩, hW⟩ := hpo
  have hgeq : gw.gzBid = gw0.gzBid := by
    rw [hargs0] at hargs; simp only [List.cons.injEq, Val.ptr.injEq, and_true] at hargs; exact hargs.1.symm
  have hbid' : gw'.gzBid = gw.gzBid := hstep.2.2.2.1
  have hgz' : gw'.gzBid ∉ bs := by rw [hbid', hgeq]; exact hgz_n
  have hgzw : gw.gzBid ∉ bs := by rw [hgeq]; exact hgz_n
  have hDg : (dropBlks m_after bs).blocks gw'.gzBid = m_after.blocks gw'.gzBid := dropBlks_blocks_not_mem _ _ hgz'
  have hAg : m.blocks gw.gzBid = m_clean.blocks gw.gzBid := hslot.agree _ hgzw
  refine ⟨⟨⟨gw, flush, r, gw', hargs, hrv, hr,
    by rw [readIntField?_congr_block prog.tags hDg, hpos, readIntField?_congr_block prog.tags hAg],
    fun fld hf => by rw [readField?_congr_block prog.tags hDg, hflds fld hf, readField?_congr_block prog.tags hAg],
    fun h1 => by obtain ⟨e, he, hne⟩ := herr h1; exact ⟨e, by rw [readIntField?_congr_block prog.tags hDg]; exact he, hne⟩,
    fun h0 => hslot.drop_gzStateInvBase hstk (hsz0 (by rw [readNatField?_congr_block prog.tags hAg]; exact h0)),
    gzCompCase_congr (fun _ _ _ => (readField?_congr_block prog.tags hAg).symm)
      (fun _ _ _ => readField?_congr_block prog.tags hDg)
      (fun ib _ he => by
        by_cases hb : ib ∈ bs
        · rw [dropBlks_blocks_mem _ _ hb, hslot.abs_clean ib hb]
        · rw [dropBlks_blocks_not_mem _ _ hb, he]; exact hslot.agree ib hb)
      (fun sz nI aI hsz hpos hni hav haI ib ioff hnI => ?_) hcase,
    hstep.drop hslot hstk hlib0⟩, gwa, fla, gwa', hargsa, hfz.drop hslot hstk hlib0⟩,
    fun gz sz hh hs hp => ?_⟩
  · rcases hcase0 with h0 | ⟨sz0, nI0, aI0, hsz0', _, hni0, hav0, hrd0, _⟩
    · rw [← hgeq, hsz] at h0; cases h0; omega
    · rw [← hgeq, hni] at hni0; cases hni0
      rw [← hgeq, hav] at hav0; cases hav0
      rcases hrd0 with h | hr
      · omega
      · obtain ⟨b, off, blk, he, hb, _⟩ := hr
        rw [hnI] at he; cases he
        exact dropBlks_blocks_not_mem _ _ (hslot.not_mem_of_some hb)
  · have hgz : gz = gw.gzBid := by
      rw [hargs] at hh; simp only [List.head?_cons, Option.some.injEq, Val.ptr.injEq, and_true] at hh; exact hh.symm
    subst hgz
    rw [readField?_congr_block prog.tags (dropBlks_blocks_not_mem _ _ hgzw),
      hW _ sz hh (by rw [readNatField?_congr_block prog.tags hAg]; exact hs) hp, readField?_congr_block prog.tags hAg]

private theorem gz_comp_params_scalar : ∀ q ∈ gzwriteTU_fn_gz_comp.params, isScalarPlaceTy q.ty = true :=
  fun q hq => by
    simp only [gzwriteTU_fn_gz_comp, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl <;> rfl

/-- `gz_comp` against the corrected post `GzCompPostW`, from a `vcFn` proof of its body. -/
noncomputable def gzCompSpecOfVC {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (specs : SpecEnv prog zlibPointerConfig (zlibExt userExt)) (cfg : AnnConfig)
    (hvc : vcFn prog zlibPointerConfig specs gzwriteTU_fn_gz_comp
      (annotateCStmt cfg gzwriteTU_fn_gz_comp.body)
      (GzCompPre prog gEnv m0 os0) (GzCompPostW prog gEnv m0 os0)) :
    FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) gzwriteTU_fn_gz_comp
      (GzCompPre prog gEnv m0 os0) (GzCompPostW prog gEnv m0 os0) :=
  FrozenCallSpec.of_vcFn_local specs gzwriteTU_fn_gz_comp
    (annotateCStmt cfg gzwriteTU_fn_gz_comp.body) _ _
    h.prog_fns_gz_comp (erase_annotateCStmt _ _) gz_comp_params_scalar (Or.inl rfl)
    gzCompPostW_ext gzCompPre_mono gzCompPostW_stack
    (fun hslot hp hpo => gzCompPostW_drop hslot (gzCompPostW_stack hslot hp hpo).2.1 hp hpo) hvc

end Zlib.Proof
