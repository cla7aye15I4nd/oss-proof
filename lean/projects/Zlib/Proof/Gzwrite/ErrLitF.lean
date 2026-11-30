import Zlib.Proof.Gzwrite.ErrInvF
import Zlib.Proof.Gzread.ErrPost
import Zlib.Proof.Gzread.ErrInv2

/-! # `gz_error(state, code, literal)` at a relaxed write-mode state (`Zlib.Proof.GzwriteErrLitF`)

Copies of `gzwa_err_after` / `gzwa_errLit_step` (upper layer, `GzwriteApiErrLit`) at `checkWriteIn = false`:
the frozen relaxed step of a `gz_error` call with a string-literal message. -/

namespace Zlib.Proof.Gzwrite
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Gzwrite Zlib.Proof Zlib.Proof.GzlibCore
set_option maxRecDepth 200000

theorem gzwF_err_after {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} (h : InitLibzAllProps prog gEnv m0 os0)
    {m'' m3 : Mem} {os'' os3 : OSState} {gw : GzWitness} {ev : BitVec 32} {sb : BlockId} {rv : Val}
    (hlib : LibGlobalsOk prog gEnv m0 os0 m'' os'') (hinv : GzStateInvBase true true false prog.tags gEnv m'' gw)
    (hfresh : HeapBlocksFreshFromLib m0 os0 gw.ownedList)
    (hmode : readIntField? prog.tags m'' (.ptr gw.gzBid 0) "gz_state" "mode" = some 31153)
    (hev : ev.toInt ≠ 0) (hevr : -5 ≤ ev.toInt ∧ ev.toInt ≤ 0)
    (hG : GzErrorCorePost prog gEnv m0 os0 m'' os'' [.ptr gw.gzBid 0, .int .i32 ev, .ptr sb 0] rv m3 os3) :
    ∃ nm : Option BlockId, os3 = os'' ∧
      OSLocalEffect m'' m3 os'' os'' [(gw.gzBid, 120, 136)] (fun _ => False) (fun b => nm = some b)
        (fun b => gw.msg? = some b) ∧
      GzStateInvBase true true false prog.tags gEnv m3 { gw with msg? := nm } ∧
      (match nm with
       | none => True
       | some mb' => (m''.blocks mb').isNone = true ∧ (m0.blocks mb').isNone = true ∧ mb' ≠ os0.errnoBlk) ∧
      (∃ e', readIntField? prog.tags m3 (.ptr gw.gzBid 0) "gz_state" "err" = some e' ∧ e' ≠ 0) ∧
      (∀ fld fd, gzStateSchema.field? fld = some fd → (136 ≤ fd.off ∨ fd.off + fd.sz ≤ 120) →
        readField? prog.tags m3 (.ptr gw.gzBid 0) "gz_state" fld = readField? prog.tags m'' (.ptr gw.gzBid 0) "gz_state" fld) ∧
      (∀ fld fd, zStreamSchema.field? fld = some fd →
        readField? prog.tags m3 (.ptr gw.gzBid 136) "z_stream_s" fld = readField? prog.tags m'' (.ptr gw.gzBid 136) "z_stream_s" fld) ∧
      (∀ fld, fld ∈ (["have", "next", "pos"] : List String) →
        readField? prog.tags m3 (.ptr gw.gzBid 0) "gzFile_s" fld = readField? prog.tags m'' (.ptr gw.gzBid 0) "gzFile_s" fld) := by
  have hinv0 := hinv
  rcases hG with ⟨_, hos3, statePtr, errVal, msgArg, gzB, pB, msgBid?, msgBid'?, hargs, hst, _, heff, _, hmn, hfr, hmb', herr3⟩
  simp only [List.cons.injEq, and_true] at hargs
  obtain ⟨rfl, hev', rfl⟩ := hargs
  cases hev'
  cases hst
  rcases hinv with ⟨hnd, ⟨gzBlk, hgz_m, hgz_k, hgz_p, hgz_sz, hgz_al⟩, _, hmsg_m,
    mode, fd, size, want, direct, again, past, level, strat, skip, err, xHave, xPos,
    f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13,
    b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, hmr, hmw, hsz0, hread, hwrite⟩
  -- the freed message is the witness's message
  have hmsgeq : msgBid? = gw.msg? := by
    cases hgm : gw.msg? with
    | none =>
      cases hmb : msgBid? with
      | none => rfl
      | some mb =>
        obtain ⟨hmf, _⟩ := hfr mb hmb
        rw [hgm] at hmsg_m; rw [hmsg_m] at hmf; cases hmf
    | some mb =>
      rw [hgm] at hmsg_m
      obtain ⟨mlen, _, _, hmf⟩ := hmsg_m
      cases hmb : msgBid? with
      | none =>
        rcases hmn hmb with h1 | h1
        · rw [hmf] at h1; cases h1
        · rw [f11] at h1; cases h1; exact absurd rfl (b2.1 (by simp [hgm]))
      | some mb2 =>
        obtain ⟨hmf2, _⟩ := hfr mb2 hmb
        rw [hmf] at hmf2; cases hmf2; rfl
  rw [hmsgeq] at heff hfr hmb'
  have hgz_ne_err : gw.gzBid ≠ os''.errnoBlk := by
    rw [hlib.2.2.errnoBlkEq]; exact (hfresh gw.gzBid (by simp [GzWitness.ownedList])).2
  have hgz_nf : ¬ gw.msg? = some gw.gzBid := fun hm => by
    dsimp only [GzWitness.ownedList] at hnd; rw [hm] at hnd
    simp only [Option.toList_some, List.cons_append] at hnd; exact (List.nodup_cons.mp hnd).1 (by simp)
  have hpG : ∀ fld fd, gzStateSchema.field? fld = some fd → (136 ≤ fd.off ∨ fd.off + fd.sz ≤ 120) →
      readField? prog.tags m3 (.ptr gw.gzBid 0) "gz_state" fld = readField? prog.tags m'' (.ptr gw.gzBid 0) "gz_state" fld :=
    fun _ _ hf hd => readField?_gz_of_osLocalEffect h heff hgz_m hgz_ne_err hgz_nf (fun _ => rfl) hf
      (fun r hr _ => by simp only [List.mem_singleton] at hr; subst hr; dsimp only; omega)
  have hpS : ∀ fld fd, zStreamSchema.field? fld = some fd →
      readField? prog.tags m3 (.ptr gw.gzBid 136) "z_stream_s" fld = readField? prog.tags m'' (.ptr gw.gzBid 136) "z_stream_s" fld :=
    fun _ _ hf => readField?_strm_of_osLocalEffect h heff hgz_m hgz_ne_err hgz_nf (fun _ => rfl) hf
      (fun r hr _ => by simp only [List.mem_singleton] at hr; subst hr; dsimp only; omega)
  have hpX : ∀ fld, fld ∈ (["have", "next", "pos"] : List String) →
      readField? prog.tags m3 (.ptr gw.gzBid 0) "gzFile_s" fld = readField? prog.tags m'' (.ptr gw.gzBid 0) "gzFile_s" fld := by
    intro fld hmem; unfold readField?; simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl
    · rw [h.base.prog_tags_eq, fieldLayout_gzFile_s_have, ← h.base.prog_tags_eq]; simp only [bind, Option.bind, Int64.toInt_zero, Int.zero_add]
      exact readVal_eq_of_osLocalEffect_ranges heff hgz_m hgz_ne_err hgz_nf (fun _ => rfl) (by decide) (fun r hr _ => by simp only [List.mem_singleton] at hr; subst hr; exact Or.inr (by dsimp only; rw [sizeofTy_int]; decide))
    · rw [h.base.prog_tags_eq, fieldLayout_gzFile_s_next, ← h.base.prog_tags_eq]; simp only [bind, Option.bind, Int64.toInt_zero, Int.zero_add]
      exact readVal_eq_of_osLocalEffect_ranges heff hgz_m hgz_ne_err hgz_nf (fun _ => rfl) (by decide) (fun r hr _ => by simp only [List.mem_singleton] at hr; subst hr; exact Or.inr (by dsimp only; rw [sizeofTy_ptr]; decide))
    · rw [h.base.prog_tags_eq, fieldLayout_gzFile_s_pos, ← h.base.prog_tags_eq]; simp only [bind, Option.bind, Int64.toInt_zero, Int.zero_add]
      exact readVal_eq_of_osLocalEffect_ranges heff hgz_m hgz_ne_err hgz_nf (fun _ => rfl) (by decide) (fun r hr _ => by simp only [List.mem_singleton] at hr; subst hr; exact Or.inr (by dsimp only; rw [← sizeofTy_unqual]; change _ + sizeofTy _ (.int .i64) ≤ _; rw [sizeofTy_int]; decide))
  obtain ⟨e', he', hs1, hs2, _, hms⟩ := herr3
  have he'ne : e' ≠ 0 := by
    cases hn : msgBid'? with
    | none =>
      rcases hs2 hn with h1 | h1
      · rw [h1]; exact hev
      · rw [h1]; decide
    | some _ => rw [(hs1 (by simp [hn])).1]; exact hev
  have hrng : -5 ≤ e' ∧ e' ≤ 0 := by
    cases hn : msgBid'? with
    | none =>
      rcases hs2 hn with h1 | h1
      · rw [h1]; exact hevr
      · rw [h1]; decide
    | some _ => rw [(hs1 (by simp [hn])).1]; exact hevr
  have hxh : readNatField? prog.tags m3 (.ptr gw.gzBid 0) "gzFile_s" "have" = some xHave :=
    readNatField?_of_field_eq (hpX "have" (by simp)) f12
  have hxp : readIntField? prog.tags m3 (.ptr gw.gzBid 0) "gzFile_s" "pos" = some xPos :=
    readIntField?_of_field_eq (hpX "pos" (by simp)) f13
  have hav : ∀ n, readNatField? prog.tags m'' (.ptr gw.gzBid 136) "z_stream_s" "avail_in" = some n →
      readNatField? prog.tags m3 (.ptr gw.gzBid 136) "z_stream_s" "avail_in" = some n :=
    fun n hn => readNatField?_of_field_eq (hpS "avail_in" _ (by gz_schema_field_tac)) hn
  have hnd' : ({ gw with msg? := msgBid'? } : GzWitness).ownedList.Nodup := by
    cases hn : msgBid'? with
    | none => exact gw_nodup_clear_msg hnd
    | some mb' =>
      rw [hn] at hmb'
      obtain ⟨hn_m, _⟩ := hmb'
      refine gw_nodup_set_msg (gw_nodup_clear_msg hnd) (fun hmem => ?_)
      have hsub : (({ gw with msg? := none } : GzWitness).ownedList).Sublist gw.ownedList := by
        dsimp only [GzWitness.ownedList]
        exact ((((List.nil_sublist _).append (List.Sublist.refl _)).append (List.Sublist.refl _)).append
          (List.Sublist.refl _)).cons_cons _ |>.cons_cons _
      have hmem' : mb' ∈ gw.ownedList := hsub.subset hmem
      obtain ⟨blk, hblk, _⟩ := hinv0.owned_heap mb' hmem'
      rw [hblk] at hn_m; cases hn_m
  have hmsg' : GzMsgOk prog.tags m3 gw.gzBid msgBid'? := by
    cases hn : msgBid'? with
    | none => rw [hn] at hms; exact hms
    | some mb' =>
      rw [hn] at hms hmb'
      obtain ⟨_, _, _, _, _, _, mblk', hb', hk', hp', ml', hsl'⟩ := hmb'
      obtain ⟨blk2, hb2, _, hlt, _⟩ := strlenAt_spec hsl'
      rw [hb'] at hb2; cases hb2
      exact ⟨ml', ⟨mblk', hb', hk', hp', by simp at hlt; omega, mblk'.alignPos⟩, hsl', hms⟩
  have hinv3 := gzw_inv_mut_msgF (tP := true) (nm := msgBid'?) (fr := fun b => gw.msg? = some b)
    (past' := past) (skip' := skip) (err' := e') (xPos' := xPos) (wantN := want) (xHaveN := xHave)
    h hlib hinv0 hfresh heff (fun _ h => h) rfl (fun r hr => by simp only [List.mem_singleton] at hr; subst hr; rfl)
    (fun r hr => by simp only [List.mem_singleton] at hr; subst hr; dsimp only; omega)
    (readNatField?_of_field_eq (hpG "want" _ (by gz_schema_field_tac) (by decide)) f4)
    (readIntField?_of_field_eq (hpG "past" _ (by gz_schema_field_tac) (by decide)) f7)
    (readIntField?_of_field_eq (hpG "skip" _ (by gz_schema_field_tac) (by decide)) f10)
    he' hxh hxp
    (fun hm7 => by rw [hmode] at hm7; cases hm7)
    hmsg' (fun hs => (hs1 hs).2) hnd' b3 b4 (fun sz hsz => by rw [f3] at hsz; cases hsz; exact b5)
    ⟨b6, b7, b8, b9, fun hm => b10 (by rw [hm] at f1; cases f1; rfl)⟩
    (fun hsz => by
      rw [f3] at hsz; cases hsz
      obtain ⟨_, _, _, hx0, _, hav0, _⟩ := hsz0 rfl
      exact ⟨hx0, hav _ hav0⟩)
    (fun sz hsz hpos hm7 => by rw [hmode] at hm7; cases hm7)
    (fun sz hsz hpos hm3 => by
      rw [f3] at hsz; cases hsz
      have hm3' : mode = 31153 := by rw [hm3] at f1; cases f1; rfl
      exact ⟨(hwrite ⟨hpos, hm3'⟩).2.1, fun r hr => by simp only [List.mem_singleton] at hr; subst hr; dsimp only; omega,
        fun r hr => by simp only [List.mem_singleton] at hr; subst hr; dsimp only; omega⟩) hrng
  exact ⟨msgBid'?, hos3, heff, hinv3, by cases hn : msgBid'? with
      | none => trivial
      | some mb' => rw [hn] at hmb'; exact ⟨hmb'.1, hmb'.2.1, hmb'.2.2.1⟩,
    ⟨e', he', he'ne⟩, hpG, hpS, hpX⟩

theorem gzwF_strlenAt_allocAt_strLit {m : Mem} {bid : BlockId} (hle : m.nextBlock ≤ bid)
    (base : UInt64) (str : String)
    (hsz : str.utf8ByteSize + 1 < ptrDiffLimit)
    (hnz : ∀ i < str.utf8ByteSize, (str.toUTF8[i]?).getD 0 ≠ 0) :
    let m' := allocAt m bid hle (str.utf8ByteSize + 1) 1 .ro .global base
      (fun i => .byte ((str.toUTF8[i]?).getD 0)) hsz (by decide) (Nat.mod_one _)
    m'.strlenAt bid 0 = some str.utf8ByteSize := by
  intro m'
  let blk0 : Block := {
    size := str.utf8ByteSize + 1
    align := 1
    perm := .ro
    kind := .global
    baseAddr := base
    bytes := fun i => .byte ((str.toUTF8[i]?).getD 0)
    sizeLt := hsz
    alignPos := by decide
    baseAligned := Nat.mod_one _
  }
  have hblk : m'.blocks bid = some blk0 :=
    allocAt_blocks_eq m bid hle (str.utf8ByteSize + 1) 1 .ro .global base
      (fun i => .byte ((str.toUTF8[i]?).getD 0)) hsz (by decide) (Nat.mod_one _)
  unfold Mem.strlenAt
  rw [hblk]
  have h0 : (0 : Int64).toInt = 0 := rfl
  have hg : (0 ≤ (0 : Int64).toInt && (0 : Int64).toInt.toNat ≤ blk0.size) = true := by
    simp [h0]
  dsimp only [bind, Option.bind, pure, Pure.pure, guard]
  have hrec : ∀ rem pos, pos + rem = blk0.size → pos ≤ str.utf8ByteSize →
      Mem.strlenAt.go blk0 0 pos = some str.utf8ByteSize := by
    intro rem
    induction rem with
    | zero =>
      intro pos hsum hpos
      have : blk0.size = str.utf8ByteSize + 1 := rfl
      omega
    | succ r ih =>
      intro pos hsum hpos
      unfold Mem.strlenAt.go
      have hlt : pos < blk0.size := by
        have : blk0.size = str.utf8ByteSize + 1 := rfl
        omega
      simp only [hlt, ↓reduceDIte]
      by_cases heq : pos = str.utf8ByteSize
      · subst heq
        have hnone : str.toUTF8[str.utf8ByteSize]? = none :=
          getElem?_neg str.toUTF8 str.utf8ByteSize (Nat.lt_irrefl _)
        dsimp only [blk0]
        rw [hnone]
        simp
      · have hlt_str : pos < str.utf8ByteSize := by omega
        have hne0 : (str.toUTF8[pos]?).getD 0 ≠ 0 := hnz pos hlt_str
        dsimp only [blk0]
        split
        · next heq0 => exact False.elim (hne0 (MemByte.byte.inj heq0))
        · next _ _ => exact ih (pos + 1) (by omega) (by omega)
        · next heq_u => exact False.elim (heq_u _ rfl)
  simp only [h0, Int.le_refl, decide_true, Int.toNat_zero, Bool.true_and, Nat.zero_le, ↓reduceIte]
  exact hrec blk0.size 0 (Nat.zero_add _) (Nat.zero_le _)


/-- The literal block of a `gz_error` message argument. -/
abbrev gzwFLitMem (m : Mem) (sb : BlockId) (hle : m.nextBlock ≤ sb) (base : UInt64) (str : String)
    (hsz : str.utf8ByteSize + 1 < ptrDiffLimit) : Mem :=
  allocAt m sb hle (str.utf8ByteSize + 1) 1 .ro .global base
    (fun i => .byte ((str.toUTF8[i]?).getD 0)) hsz (by decide) (Nat.mod_one _)

/-- `gz_error(state, ev, literal)` on a write handle: its core pre, and its core post as a coherent write step
to `{gw with msg? := nm}` with `err ≠ 0`. -/
theorem gzwF_errLit_step {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) {m : Mem} {os : OSState} {gw : GzWitness}
    (hstep : GzWriteStepPreCore false prog gEnv m0 os0 m os gw) {ev : BitVec 32} (hev : ev.toInt ≠ 0)
    (hevr : -5 ≤ ev.toInt ∧ ev.toInt ≤ 0)
    (str : String) (hsz : str.utf8ByteSize + 1 < ptrDiffLimit)
    (hnz : ∀ i < str.utf8ByteSize, (str.toUTF8[i]?).getD 0 ≠ 0)
    (sb : BlockId) (hle : m.nextBlock ≤ sb) (base : UInt64) :
    GzErrorCorePre prog gEnv m0 os0 (gzwFLitMem m sb hle base str hsz) os
        [.ptr gw.gzBid 0, .int .i32 ev, .ptr sb 0] ∧
      ∀ rv m3 os3, GzErrorCorePost prog gEnv m0 os0 (gzwFLitMem m sb hle base str hsz) os
        [.ptr gw.gzBid 0, .int .i32 ev, .ptr sb 0] rv m3 os3 →
        os3 = os ∧ ∃ nm : Option BlockId,
          FrozenGzWriteStepPostCore false prog gEnv m0 os0 m os gw m3 os { gw with msg? := nm } ∧
          (∃ e', readIntField? prog.tags m3 (.ptr gw.gzBid 0) "gz_state" "err" = some e' ∧ e' ≠ 0) ∧
          (∀ fld fd, gzStateSchema.field? fld = some fd → (136 ≤ fd.off ∨ fd.off + fd.sz ≤ 120) →
            readField? prog.tags m3 (.ptr gw.gzBid 0) "gz_state" fld = readField? prog.tags m (.ptr gw.gzBid 0) "gz_state" fld) ∧
          (∀ fld fd, zStreamSchema.field? fld = some fd →
            readField? prog.tags m3 (.ptr gw.gzBid 136) "z_stream_s" fld = readField? prog.tags m (.ptr gw.gzBid 136) "z_stream_s" fld) ∧
          (∀ fld, fld ∈ (["have", "next", "pos"] : List String) →
            readField? prog.tags m3 (.ptr gw.gzBid 0) "gzFile_s" fld = readField? prog.tags m (.ptr gw.gzBid 0) "gzFile_s" fld) ∧
          (∀ b, (m.blocks b).isSome = true → b ≠ gw.gzBid → b ≠ os.errnoBlk → gw.msg? ≠ some b →
            m3.blocks b = m.blocks b) := by
  obtain ⟨hlib, hinv, hmode, hfresh, hstr, _⟩ := hstep
  have hro := allocAt_strLit_roExt hle base str hsz
  have heffA : OSLocalEffect m (gzwFLitMem m sb hle base str hsz) os os [] (fun _ => False) (fun _ => False)
      (fun _ => False) := (OSLocalEffect.refl m os).step_roExt_same hro
  have hold : ∀ b blk, m.blocks b = some blk → (gzwFLitMem m sb hle base str hsz).blocks b = m.blocks b :=
    fun b blk hb => hro.2.1 b (mem_lt_nextBlock hb)
  have hlibL : LibGlobalsOk prog gEnv m0 os0 (gzwFLitMem m sb hle base str hsz) os :=
    OSLocalEffect.to_libGlobalsOk hlib heffA (fun b _ _ => ⟨touchesBlock_nil b, id, id, fun _ => rfl⟩) (fun _ => rfl)
  have hinvL : GzStateInvBase true true false prog.tags gEnv (gzwFLitMem m sb hle base str hsz) gw :=
    GzStateInvBase.congr_blocks (fun b hb => by obtain ⟨blk, hbm, _⟩ := hinv.owned_heap b hb; exact hold b blk hbm)
      (fun b blk hb _ _ => hold b blk hb) hinv
  have hgzL : (gzwFLitMem m sb hle base str hsz).blocks gw.gzBid = m.blocks gw.gzBid :=
    hold _ _ hinv.2.1.choose_spec.1
  have hmodeL : readIntField? prog.tags (gzwFLitMem m sb hle base str hsz) (.ptr gw.gzBid 0) "gz_state" "mode" =
      some 31153 := by rw [readIntField?_congr_block prog.tags hgzL]; exact hmode
  have hsbN : m.blocks sb = none := by
    cases hb : m.blocks sb with
    | none => rfl
    | some blk => exact absurd hle (Nat.not_le.mpr (mem_lt_nextBlock hb))
  have hlive_ne : ∀ b blk, m.blocks b = some blk → b ≠ sb := fun b blk hb he => by rw [he, hsbN] at hb; cases hb
  refine ⟨?_, fun rv m3 os3 hG => ?_⟩
  · have hinv0 := hinvL
    rcases hinvL with ⟨hnd, hgz_blk, ⟨plen, ⟨pblk, hpb_m, hpk_m, hpp_m, _, _⟩, hplen_m, hpath_f⟩, hmsg_m,
      _, _, _, _, _, _, _, _, _, _, err, _, _, _, _, _, _, _, _, _, _, _, _, f11, _, _, _, b2, _⟩
    have hpath_ne_gz : gw.pathBid ≠ gw.gzBid := fun heq => by
      dsimp only [GzWitness.ownedList] at hnd; exact (List.nodup_cons.mp hnd).1 (by simp [heq])
    have hmb_ne : ∀ mb, gw.msg? = some mb → mb ≠ gw.gzBid ∧ mb ≠ gw.pathBid := fun mb hmb => by
      dsimp only [GzWitness.ownedList] at hnd; rw [hmb] at hnd; simp only [Option.toList_some, List.cons_append] at hnd
      have ⟨h1, h2⟩ := List.nodup_cons.mp hnd; have ⟨h3, _⟩ := List.nodup_cons.mp h2
      exact ⟨fun he => h1 (by simp [he]), fun he => h3 (by simp [he])⟩
    have hliveL : ∀ b blk, (gzwFLitMem m sb hle base str hsz).blocks b = some blk → b ≠ sb → True := fun _ _ _ _ => trivial
    refine ⟨hlibL, .ptr gw.gzBid 0, ev, .ptr sb 0, gw.gzBid, gw.pathBid, gw.msg?, rfl, rfl, hgz_blk,
      fun b hb => hfresh b (by
        simp only [List.mem_cons, List.mem_append, GzWitness.ownedList] at hb ⊢
        rcases hb with rfl | rfl | hm
        · exact Or.inl (Or.inl (Or.inl (Or.inl rfl)))
        · exact Or.inl (Or.inl (Or.inl (Or.inr (Or.inl rfl))))
        · exact Or.inl (Or.inl (Or.inl (Or.inr (Or.inr hm))))),
      hpath_f, ⟨pblk, hpb_m, hpk_m, hpp_m, plen, hplen_m⟩, ⟨err, f11, ?_⟩, hpath_ne_gz, hmb_ne,
      Or.inr ⟨sb, 0, _, rfl, gzwF_strlenAt_allocAt_strLit hle base str hsz hnz⟩, ?_⟩
    · cases hmg : gw.msg? with
      | none => rw [hmg] at hmsg_m; exact Or.inl hmsg_m
      | some mb =>
        rw [hmg] at hmsg_m; obtain ⟨ml, ⟨mblk, hmb, hmk, hmp, _, _⟩, hml, hmf⟩ := hmsg_m
        exact ⟨b2.1 (by simp [hmg]), hmf, mblk, hmb, hmk, hmp, ml, hml⟩
    · have hown_live : ∀ b ∈ gw.ownedList, ∃ blk, m.blocks b = some blk := fun b hb => by
        obtain ⟨blk, hbm, _⟩ := hinv.owned_heap b hb; exact ⟨blk, hbm⟩
      intro b hb hbad
      simp only [PtrBlock, Option.some.injEq] at hb; subst hb
      rcases hbad with e | e | e | e
      · obtain ⟨blk, hbm⟩ := hown_live gw.gzBid (by simp [GzWitness.ownedList]); exact hlive_ne _ _ hbm e.symm
      · obtain ⟨blk, hbm⟩ := hown_live gw.pathBid (by simp [GzWitness.ownedList]); exact hlive_ne _ _ hbm e.symm
      · obtain ⟨blk, hbm⟩ := hown_live sb (by simp [GzWitness.ownedList, e]); exact hlive_ne _ _ hbm rfl
      · obtain ⟨eb, heb, _⟩ := hlib.2.2.errnoValid; exact hlive_ne _ _ heb e.symm
  · obtain ⟨nm, hos3, heffE, hinv3, hnmF, herr3, hpG, hpS, hpX⟩ := gzwF_err_after h hlibL hinvL hfresh hmodeL hev hevr hG
    subst os3
    refine ⟨rfl, nm, ?_, herr3, fun fld fd hf hd => (hpG fld fd hf hd).trans (readField?_congr_block prog.tags hgzL),
      fun fld fd hf => (hpS fld fd hf).trans (readField?_congr_block prog.tags hgzL),
      fun fld hf => (hpX fld hf).trans (readField?_congr_block prog.tags hgzL), fun b hs hng hne hnm => ?_⟩
    have hnd := hinv.1
    have hmsg_own : ∀ b, gw.msg? = some b → b ∈ gw.ownedList := fun b hb => by simp [GzWitness.ownedList, hb]
    have hgz_own : gw.gzBid ∈ gw.ownedList := by simp [GzWitness.ownedList]
    have heff : OSLocalEffect m m3 os os [(gw.gzBid, 120, 136)] (fun _ => False) (fun b => nm = some b)
        (fun b => gw.msg? = some b) :=
      ((heffA.trans heffE).mono (fun b i hi => by simpa using hi) (fun b ht => by simpa using ht)
        (fun _ h => by rcases h with h | h | ⟨_, h⟩ <;> exact h.elim)
        (fun _ h => by rcases h with ⟨h, _⟩ | h; exact h.elim; exact h)).congr_freed
        (fun b => ⟨fun hf => by rcases hf with h | ⟨h, _⟩; exact h.elim; exact h,
          fun hb => Or.inr ⟨hb, by obtain ⟨blk, hbm, _⟩ := hinv.owned_heap b (hmsg_own b hb); simp [hbm]⟩⟩)
    have hnew : ∀ b, nm = some b → (m.blocks b).isNone = true ∧ (m0.blocks b).isNone = true ∧ b ≠ os0.errnoBlk := by
      intro b hb; rw [hb] at hnmF
      obtain ⟨h1, h2, h3⟩ := hnmF
      refine ⟨?_, h2, h3⟩
      cases hmb : m.blocks b with
      | none => rfl
      | some blk => rw [hold b blk hmb, hmb] at h1; cases h1
    have hclr : ∀ b, b ∈ ({ gw with msg? := none } : GzWitness).ownedList → b ∈ gw.ownedList := fun b hb => by
      rcases gw_mem_cases (gw := gw) (x := b) (by exact gw_mem_of_none (nm := gw.msg?) hb) with h1 | h1
      · exact gw_mem_of_none (nm := gw.msg?) h1
      · exact hmsg_own b h1
    have hmem' : ∀ b, b ∈ ({ gw with msg? := nm } : GzWitness).ownedList → b ∈ gw.ownedList ∨ nm = some b :=
      fun b hb => (gw_mem_set_msg hb).imp (hclr b) id
    have hnotold : ∀ b, nm = some b → b ∉ gw.ownedList := fun b hb hm => by
      obtain ⟨blk, hbm, _⟩ := hinv.owned_heap b hm; have := (hnew b hb).1; rw [hbm] at this; cases this
    have hnm_mem : ∀ b, nm = some b → b ∈ ({ gw with msg? := nm } : GzWitness).ownedList := fun b hb => by
      subst hb; exact (gw_perm_set_msg gw b).mem_iff.mpr List.mem_cons_self
    have hT : ∀ b, TouchesBlock [(gw.gzBid, 120, 136)] b → b = gw.gzBid := fun b ⟨r, hr, hrx⟩ => by
      simp only [List.mem_singleton] at hr; subst hr; exact hrx.symm
    have hm0 : ∀ b, (m0.blocks b).isSome = true → b ≠ os0.errnoBlk →
        ¬ TouchesBlock [(gw.gzBid, 120, 136)] b ∧ ¬ False ∧ ¬ (gw.msg? = some b) ∧
          (os.strerrorBlk = some b → os.strerrorBlk = os.strerrorBlk) := fun b hm0 _ =>
      ⟨fun ht => (by
          have hb := hT b ht; subst hb
          have h1 := (hfresh _ hgz_own).1; rw [Option.isNone_iff_eq_none] at h1; rw [h1] at hm0; cases hm0),
        id,
        fun hf => (by
          have := (hfresh _ (hmsg_own b hf)).1; rw [Option.isNone_iff_eq_none] at this; rw [this] at hm0; cases hm0),
        fun _ => rfl⟩
    have hlib3 : LibGlobalsOk prog gEnv m0 os0 m3 os := OSLocalEffect.to_libGlobalsOk hlib heff hm0 (fun _ => rfl)
    have hpres : ∀ b, (m.blocks b).isSome = true → b ≠ gw.gzBid → b ≠ os.errnoBlk → gw.msg? ≠ some b →
        m3.blocks b = m.blocks b := fun b hs hng hne hnm =>
      heff.2.2.2.2.1 b hs (fun ht => hng (hT b ht)) id hnm hne (fun _ => rfl)
    have hmode3 : readIntField? prog.tags m3 (.ptr gw.gzBid 0) "gz_state" "mode" = some 31153 := by
      unfold readIntField? at hmodeL ⊢; rw [hpG "mode" _ (by gz_schema_field_tac) (by decide)]; exact hmodeL
    refine ⟨⟨hlib3, rfl, rfl, rfl, rfl, hinv3, hmode3, fun b hb => (hmem' b hb).elim (hfresh b)
        (fun h1 => ⟨(hnew b h1).2.1, (hnew b h1).2.2⟩),
      fun b hb hnb => (hnew b ((hmem' b hb).resolve_left hnb)).1,
      fun b hb => by
        obtain ⟨h1, h2, h3, blk, hblk, hk, hp⟩ := hstr b hb
        refine ⟨fun hm => (hmem' b hm).elim h1 (fun h4 => by have := (hnew b h4).1; rw [hblk] at this; cases this),
          h2, h3, blk, (hpres b (by simp [hblk]) (fun e => h1 (e ▸ hgz_own)) h3 (fun e => h1 (hmsg_own b e))).trans hblk,
          hk, hp⟩,
      fun b hb => Or.inl hb,
      OSLocalEffect.to_framePreserved heff
        (fun b _ hna => ⟨fun ht => hna (Or.inl ((hT b ht) ▸ hgz_own)), id,
          fun hf => hna (Or.inl (hmsg_own b hf)),
          fun e => hna (Or.inr (Or.inr (Or.inl e))), fun _ => rfl⟩)
        (fun b _ hna ha => hna (Or.inr (Or.inl (hnm_mem b ha)))),
      heff.to_stackPostPreserved_lib hlib rfl (fun b blk hb hk => ⟨fun ht => (by
          have := hT b ht; subst this
          obtain ⟨blk', hb', hk', _⟩ := hinv.owned_heap _ hgz_own
          rw [hb] at hb'; cases hb'; rw [hk] at hk'; cases hk'), id⟩),
      OSLocalEffect.to_noHeapLeak heff (fun b ha => hnm_mem b ha),
      gzStrmMsgSafe_of_write hmode3⟩, [(gw.gzBid, 120, 136)], fun _ => False, ?_, ?_⟩
    · refine gzw_osEff_congr (fun b => ⟨fun ha => ⟨hnm_mem b ha, hnotold b ha⟩,
        fun ⟨h1, h2⟩ => (hmem' b h1).resolve_left h2⟩) (fun b => ⟨fun hf => ⟨hmsg_own b hf, fun hm => ?_⟩,
        fun ⟨h1, h2⟩ => ?_⟩) heff
      · rcases gw_mem_set_msg hm with h3 | h3
        · exact gw_msg_not_mem_none hnd hf h3
        · exact hnotold b h3 (hmsg_own b hf)
      · rcases gw_mem_cases h1 with h3 | h3
        · exact absurd (gw_mem_of_none h3) h2
        · exact h3
    · intro b hb
      rcases hb with ht | hmb
      · exact Or.inl ((hT b ht) ▸ hgz_own)
      · exact hmb.elim
    · obtain ⟨blk, hb⟩ := Option.isSome_iff_exists.mp hs
      rw [heffE.2.2.2.2.1 b (by rw [hold b blk hb, hb]; rfl)
        (fun ht => hng (by obtain ⟨r, hr, hrx⟩ := ht; simp only [List.mem_singleton] at hr; subst hr; exact hrx.symm))
        id hnm hne (fun _ => rfl), hold b blk hb]

end Zlib.Proof.Gzwrite
