import Zlib.Proof.DeflateMainGzElseP
import Zlib.Proof.DeflateMainGzNullF

/-!
# `deflate()` GZIP_STATE with a header — `DMGzElseFin` proved (`Zlib.Proof.DeflateMainGzElseF`)

The header is not `NULL`, so the progress clauses are vacuous.
-/

namespace Zlib.Proof.DeflateMainGz

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Deflate Zlib.Proof Zlib.Proof.DeflateMainTrl

set_option maxRecDepth 200000
set_option maxHeartbeats 3200000
set_option linter.unusedSimpArgs false

theorem dmg_gzi_rf {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) {mc m3 : Mem} {os : OSState} {st : BlockId} {stblk : Block}
    (hmut : MemMutRange mc m3 st 64 72) (hstc : mc.blocks st = some stblk) (hne : st ≠ os.errnoBlk) :
    ∀ fld, fld ≠ "gzindex" → readField? prog.tags m3 (.ptr st 0) "internal_state" fld =
      readField? prog.tags mc (.ptr st 0) "internal_state" fld := by
  have hok := internalStateLayoutOK_of_init h
  have hcomp := internalStateSchemaComplete_of_init h
  intro fld hfld
  unfold readField?
  cases hfl : fieldLayout? prog.tags (.structTy "internal_state") fld with
  | none => rfl
  | some p =>
    obtain ⟨foff, fty⟩ := p
    simp only [bind, Option.bind]
    obtain ⟨fd, hmem, hname, hoff, hty⟩ := hcomp fld foff fty hfl
    have hlf_mem := (StructSchema.field?_mem (fld := "gzindex") (s := internalStateSchema)
      (fd := ⟨"gzindex", 64, .typedef "ulg" (.int .u64), 8, 8⟩) (by deflate_schema_field_tac)).1
    have hdisj := hok.pairwise_disjoint hmem hlf_mem (by rw [hname]; exact hfld)
    have hsz := (hok.fieldSizesAligns fd hmem).1
    have hlt := (hok.fieldMeta hmem).2.1
    have hsize : internalStateSchema.size = 5968 := rfl
    subst hoff hty
    refine GzlibCore.readVal_eq_of_memMutRange hmut hstc hne (d7_off_nonneg _ (by omega)) ?_
    rw [d7_off _ (by omega), hsz]
    dsimp only at hdisj
    omega

theorem dmGzElseFin_of {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) : DMGzElseFin prog gEnv m0 os0 := by
  intro m mc m3 os sb soff flush st lf dw hc mm hi hs m1 ha m2 hbo hb ho hgz2 m4 hb4 m5 h5 m6 h6 m8 hm8 hr8 m9 hm9 hr9
  obtain ⟨hpre, hx, f1, f2, hmu, hlibc, hst, hno, hao, hlf, hmut, hrd, hdw, hinv, hinv3⟩ := hc
  subst hdw
  have hmid := hi.1
  obtain ⟨Fwr3, Fin3, Ftc, ⟨sblk, hsblk, hsbp⟩, ⟨to_, hto⟩, _, Fout, Fsbo, Ffresh, Fne⟩ :=
    dmt_ctx hpre hao hmu hlibc hmut hinv hinv3 hmid
  have hinvm := hmid.2.2.1
  have hxm := hmid.2.2.2.1
  have hlibm : LibGlobalsOk prog gEnv m0 os0 mm os := hmid.1.1.2.1
  obtain ⟨nOm, aOm, aIm, aO3, s_nom, s_aom, s_aim, s_ao3, haOm, hslm, hgzeq⟩ := dmt_mid_reads hmid
  have hA3 : ∀ aO, readNatField? prog.tags m3 (.ptr sb soff) "z_stream_s" "avail_out" = some aO → aO ≠ 0 :=
    fun aO h1 h0 => dmt_ao3 hpre hmu hmut hinv hao (by rw [h1, h0])
  have hstO : dw.stBid ∈ dw.ownedList := by simp [DeflateWitness.ownedList]
  have hpbO : dw.pbufBid ∈ dw.ownedList := by simp [DeflateWitness.ownedList]
  have hhdO : dw.headBid ∈ dw.ownedList := by simp [DeflateWitness.ownedList]
  have hsbst : sb ≠ dw.stBid := fun e => Fsbo (e ▸ hstO)
  have hsbpb : sb ≠ dw.pbufBid := fun e => Fsbo (e ▸ hpbO)
  have hnd := hinvm.1.1
  simp only [DeflateWitness.ownedList, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd
  obtain ⟨⟨_, _, hsthd, _⟩, _⟩ := hnd
  have hpbst : dw.headBid ≠ dw.pbufBid := by
    intro e; have hn := hinvm.1.1; simp [DeflateWitness.ownedList, e] at hn
  have hs0 : 0 ≤ soff.toInt := by
    rcases Ftc with ⟨_, _, blk, hp, _, _, hin, _⟩; cases hp; exact (inBounds_iff.mp hin).1
  have hs1 : soff.toInt + 112 < 2 ^ 63 := by
    obtain ⟨blk, _, _, hin, _⟩ := (Zlib.Proof.typedCell_to_structAt_zStream h Ftc).cell
    have := (inBounds_iff.mp hin).2
    have hlim := blk.sizeLt; rw [ptrDiffLimit_val] at hlim
    rw [show zStreamSchema.size = 112 from rfl] at this; omega
  obtain ⟨hsbne, hm0sb⟩ : sb ≠ os.errnoBlk ∧ (m0.blocks sb).isNone = true := by
    obtain ⟨hlib0, sp, fl, hargs, hstx⟩ := hpre
    injection hargs with e1 _
    rcases hstx with hbad | ⟨sb', soff', dw0, _, _, _, _, _, _, hpt, _, _, _, _, _, _, _, _, _, _, _, hm0, hne0, _⟩
    · subst hbad; cases e1
    subst hpt; injection e1 with e1 e2; subst e1 e2
    exact ⟨by rw [hlib0.2.2.errnoBlkEq]; exact hne0, hm0⟩
  have hwrA : ∀ nO aO, readField? prog.tags mm (.ptr sb soff) "z_stream_s" "next_out" = some nO →
      readNatField? prog.tags mm (.ptr sb soff) "z_stream_s" "avail_out" = some aO → aO ≠ 0 →
      Writable mm nO aO ∧ DisjointFrom nO (fun b => b ∈ dw.ownedList ∨ b = sb) := by
    intro nO aO h1 h2 h3
    obtain ⟨hd', hw⟩ := Fout nO aO h1 h2
    exact ⟨hw.resolve_left h3, hd'⟩
  -- the adler step mm → m1
  obtain ⟨⟨m7, hro, hmut1⟩, hadl1, hinv1, hlib1⟩ := ha
  have hltm : ∀ b, (mm.blocks b).isSome = true → b < mm.nextBlock := fun b hb' => by
    cases hm : mm.blocks b with
    | none => simp [hm] at hb'
    | some _ => exact lt_nextBlock_of_some hm
  have h71 : ∀ b, (mm.blocks b).isSome = true → m7.blocks b = mm.blocks b := fun b hb' => hro.2.1 b (hltm b hb')
  have h1m : ∀ b, b ≠ sb → (mm.blocks b).isSome = true → m1.blocks b = mm.blocks b :=
    fun b hb' hs' => (hmut1.2.1 b hb').trans (h71 b hs')
  have hsb7 : m7.blocks sb = some sblk := (h71 sb (by simp [hsblk])).trans hsblk
  have hZ1 : ∀ fld, fld ≠ "adler" → readField? prog.tags m1 (.ptr sb soff) "z_stream_s" fld =
      readField? prog.tags mm (.ptr sb soff) "z_stream_s" fld :=
    fun fld hf => (dmg_zs_rf h hmut1 hsb7 hsbne hs0 hs1 fld hf).trans (readField?_congr_block _ (h71 sb (by simp [hsblk])))
  have hZ1N : ∀ fld, fld ≠ "adler" → readNatField? prog.tags m1 (.ptr sb soff) "z_stream_s" fld =
      readNatField? prog.tags mm (.ptr sb soff) "z_stream_s" fld :=
    fun fld hf => by unfold readNatField?; rw [hZ1 fld hf]
  have hst01 := dmg_step_adl h hinvm Fsbo hsblk hsbp hsbne hs0 hs1 hro hmut1 hlib1 hinv1 hadl1 hslm s_nom s_aom
  obtain ⟨stb, hstb, _⟩ := hinvm.owned_heap _ hstO
  have hS1 : m1.blocks dw.stBid = mm.blocks dw.stBid := h1m _ (Ne.symm hsbst) (by simp [hstb])
  have hsl1 : DeflateRestSlack prog.tags m1 dw := DeflateRestSlack.congr_block hS1 hslm
  obtain ⟨sblk1, hsb1, hmeta1, _⟩ := hmut1.2.2 _ hsb7
  have s_no1 := (hZ1 "next_out" (by decide)).trans s_nom
  have s_ao1 := (hZ1N "avail_out" (by decide)).trans s_aom
  have htc1 : TypedCell prog.tags m1 (.ptr sb soff) (.structTy "z_stream_s") :=
    typedCell_of_meta_dr (fun blk hb' => by
      rw [hsblk] at hb'; cases hb'
      exact ⟨sblk1, hsb1, hmeta1.1, hmeta1.2.1, hmeta1.2.2.1, hmeta1.2.2.2.1, hmeta1.2.2.2.2⟩) Ftc
  have hout1 : ∀ nO aO, readField? prog.tags m1 (.ptr sb soff) "z_stream_s" "next_out" = some nO →
      readNatField? prog.tags m1 (.ptr sb soff) "z_stream_s" "avail_out" = some aO →
      DisjointFrom nO (fun b => b ∈ dw.ownedList ∨ b = sb) ∧ (aO = 0 ∨ Writable m1 nO aO) := by
    intro nO aO h1' h2'
    rw [hZ1 _ (by decide)] at h1'; rw [hZ1N _ (by decide)] at h2'
    obtain ⟨hd', hw⟩ := Fout nO aO h1' h2'
    refine ⟨hd', hw.imp id (fun hw' => writable_congr_dr (fun b hb' => ?_) hw')⟩
    rcases hw' with ⟨b', o, blk, hp, hb'', _, _⟩; subst hp
    simp only [PtrBlock, Option.some.injEq] at hb'; subst hb'
    exact h1m _ (fun e => hd' _ rfl (Or.inr e)) (by simp [hb''])
  have hobrw1 : ∀ nO aO ob, readField? prog.tags m1 (.ptr sb soff) "z_stream_s" "next_out" = some nO →
      readNatField? prog.tags m1 (.ptr sb soff) "z_stream_s" "avail_out" = some aO → aO ≠ 0 →
      PtrBlock nO = some ob → ∃ blk, m1.blocks ob = some blk ∧ blk.perm = .rw := by
    intro nO aO ob h1' h2' h3 h4
    rcases (hout1 nO aO h1' h2').2 with h0 | ⟨b, o, blk, hp, hb', hp', _⟩
    · exact absurd h0 h3
    · subst hp; simp only [PtrBlock, Option.some.injEq] at h4; subst h4; exact ⟨blk, hb', hp'⟩
  -- the gzip header pointer
  obtain ⟨owned, hd, _, _, hown, hgzm, hready, _, _, hcase⟩ :=
    hi.2.2.2.1 (fun sv hsv => by rw [hs] at hsv; injection hsv with e; subst e; simp)
  have hS1 : m1.blocks dw.stBid = mm.blocks dw.stBid := h1m _ (Ne.symm hsbst) (by simp [hstb])
  have hT2 : ∀ fld, fld ≠ "pending" → readField? prog.tags m2 (.ptr dw.stBid 0) "internal_state" fld =
      readField? prog.tags mm (.ptr dw.stBid 0) "internal_state" fld :=
    fun fld hf => (hbo.2.2.2.1 fld hf).trans (readField?_congr_block _ hS1)
  have hgzm2 := (hT2 "gzhead" (by decide)).trans hgzm
  rw [hgzm2] at hgz2; injection hgz2 with e; subst e
  have hgz3 : readField? prog.tags m3 (.ptr dw.stBid 0) "internal_state" "gzhead" = some (.ptr hb ho) := by
    rw [hgzeq]; exact hgzm
  done

end Zlib.Proof.DeflateMainGz
