import Zlib.Proof.Deflate.Main.DispH
import Zlib.Proof.Deflate.Main.SafeW3

/-!
# `deflate()` — `postImp` (`Zlib.Proof.DeflateMainPostImp2`)

Copies of the `deflateParams` agent's generic lemmas (`DeflateApiParams30` `dap_zlibInv`, `DeflateApiParams33`
`dap_to_contractSafe_inv`, renamed `dmp_…`; the call bridge that passes `ContractSafe`'s modSet premise to
`postImp`) and `dmp_postImp`, its `dap_postImp_mod` for `deflate` (the contracts have the same `requires`,
`modifies` and `ensures`).
-/

namespace Zlib.Proof.DeflateMain

open C99 Machine C99.Sem C99.Proof VCGen Zlib.Spec Zlib.Deflate Zlib.Proof

private theorem dmp_nodup_append_disj {α : Type _} {l₁ l₂ : List α}
    (h : (l₁ ++ l₂).Nodup) : l₁.Nodup ∧ l₂.Nodup ∧ ∀ x, x ∈ l₁ → x ∉ l₂ := by
  induction l₁ with
  | nil => simp_all
  | cons a t ih =>
    simp only [List.cons_append, List.nodup_cons, List.mem_append, not_or] at h
    rcases h with ⟨⟨hna1, hna2⟩, htail⟩
    obtain ⟨ht1, ht2, hdisj⟩ := ih htail
    refine ⟨List.nodup_cons.mpr ⟨hna1, ht1⟩, ht2, fun x hx => ?_⟩
    rcases List.mem_cons.mp hx with rfl | hxt
    · exact hna2
    · exact hdisj x hxt

private theorem dmp_eq_of_nodup_map_fst {α β : Type _} {l : List (α × β)}
    (hnd : (l.map Prod.fst).Nodup) {p1 p2 : α × β}
    (h1 : p1 ∈ l) (h2 : p2 ∈ l) (heq : p1.1 = p2.1) : p1 = p2 := by
  induction l with
  | nil => cases h1
  | cons hd tl ih =>
    simp only [List.map_cons, List.nodup_cons, List.mem_map] at hnd
    rcases List.mem_cons.mp h1 with rfl | h1t <;> rcases List.mem_cons.mp h2 with rfl | h2t
    · rfl
    · exact False.elim (hnd.1 ⟨p2, h2t, heq.symm⟩)
    · exact False.elim (hnd.1 ⟨p1, h1t, heq⟩)
    · exact ih hnd.2 h1t h2t

private theorem dmp_flat_disj {streamWits : List ((BlockId × Int64) × StreamWit)} {q p : (BlockId × Int64) × StreamWit}
    (hnd_sflat : (streamWits.flatMap (fun p => p.2.ownedList)).Nodup)
    (hq : q ∈ streamWits) (hp : p ∈ streamWits) (hne : p ≠ q) :
    ∀ y ∈ p.2.ownedList, y ∉ q.2.ownedList := by
  induction streamWits with
  | nil => cases hp
  | cons hd tl ih =>
    rw [List.flatMap_cons] at hnd_sflat
    obtain ⟨_, hnd_tl, hd_disj⟩ := dmp_nodup_append_disj hnd_sflat
    rcases List.mem_cons.mp hp with rfl | hpt <;> rcases List.mem_cons.mp hq with h0hd | h0tl
    · exact False.elim (hne h0hd.symm)
    · intro y hy hyq; exact hd_disj y hy (List.mem_flatMap.mpr ⟨q, h0tl, hyq⟩)
    · subst h0hd; intro y hy hyq; exact hd_disj y hyq (List.mem_flatMap.mpr ⟨p, hpt, hy⟩)
    · exact ih hnd_tl h0tl hpt

theorem dmp_zlibInv {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {v : ClientView} {owned : BlockSet} {m m' : Mem} {os : OSState}
    {sb : BlockId} {so : Int64} {dw : DeflateWitness} {mr : List (BlockId × Nat × Nat)} {mb NB : BlockId → Prop}
    (hInv : ZlibInv prog gEnv m0 os0 v owned m os)
    (hhas : ((sb, so), .deflate) ∈ v.streams)
    (hdw : DeflateStateInv prog.tags gEnv m (.ptr sb so) dw)
    (hdw' : DeflateStateInv prog.tags gEnv m' (.ptr sb so) dw)
    (hdt' : (∃ dt, readIntField? prog.tags m' (.ptr sb so) "z_stream_s" "data_type" = some dt) ∧
      DeflateRestSlack prog.tags m' dw)
    (hsb_tc : TypedCell prog.tags m (.ptr sb so) (.structTy "z_stream_s"))
    (heff : LocalEffect m m' os os mr mb (fun _ => False) (fun _ => False))
    (hpor : PreservesOutsideRange m m' sb so 112)
    (hfoot : ∀ b, (TouchesBlock mr b ∨ mb b) → b = sb ∨ b ∈ dw.ownedList ∨ NB b)
    (hNB : ∀ b, NB b → ¬ owned b ∧ (∀ p ∈ v.streams, p.1.1 ≠ b) ∧ ∃ blk, m.blocks b = some blk ∧ blk.perm = .rw)
    (hErrK : ErrnoReadable m os → ErrnoReadable m' os) :
    ZlibInv prog gEnv m0 os0 v owned m' os := by
  obtain ⟨streamWits, gzWits, sw0, hms, hmg, hnd_v, hnd_all, hown, hst, hgz,
    hsw0_mem, hsw0_kind, hsw0_inv, hsb_not_own, hsw0_own, hsw0_fresh⟩ := hInv.lookup_stream hhas
  have hnd_sw_fst : (streamWits.map Prod.fst).Nodup := by
    have heq : streamWits.map Prod.fst = v.streams.map Prod.fst := by rw [← hms, List.map_map]; rfl
    rw [heq]; exact hnd_v.1
  obtain ⟨hnd_sflat, _, hdisj_sg⟩ := dmp_nodup_append_disj hnd_all
  have hsw0_eq : sw0 = .deflate dw := by
    cases sw0 with
    | inflate _ | inflateBack _ => cases hsw0_kind
    | deflate dw0 =>
      have hdw0 : DeflateStateInv prog.tags gEnv m (.ptr sb so) dw0 := hsw0_inv.1
      rw [deflateStateInv_unique_de hdw0 hdw]
  subst hsw0_eq
  rcases hsb_tc with ⟨_, _, sblk0, hpeq0, hsblk0, hsperm0, _, _⟩
  cases hpeq0
  have hown_dw : ∀ b ∈ dw.ownedList, owned b := fun b hb => hsw0_own b (by simpa [StreamWit.ownedList] using hb)
  -- untouched: a block that is not `sb`, not owned by this stream and not in `NB`
  have hun : ∀ b, b ≠ sb → b ∉ dw.ownedList → ¬ NB b → ¬ TouchesBlock mr b ∧ ¬ mb b := by
    intro b h1 h2 h3
    exact ⟨fun ht => by rcases hfoot b (Or.inl ht) with e | e | e <;> contradiction,
      fun hm => by rcases hfoot b (Or.inr hm) with e | e | e <;> contradiction⟩
  have hm0_ok : ∀ b, (m0.blocks b).isSome = true → b ≠ os0.errnoBlk →
      ¬ TouchesBlock mr b ∧ ¬ mb b ∧ ¬ False := by
    intro b hm0b hne
    have hb1 : b ≠ sb := hInv.m0_blocks_disjoint_of_writable hsblk0 hsperm0 b hm0b hne
    have hb2 : b ∉ dw.ownedList := fun hb => by
      have hf := (hsw0_fresh b (by simpa [StreamWit.ownedList] using hb)).1
      cases h0 : m0.blocks b <;> simp [h0] at hm0b hf
    have hb3 : ¬ NB b := fun hb => by
      obtain ⟨_, _, blk, hbm, hrw⟩ := hNB b hb
      exact hInv.m0_blocks_disjoint_of_writable hbm hrw b hm0b hne rfl
    exact ⟨(hun b hb1 hb2 hb3).1, (hun b hb1 hb2 hb3).2, id⟩
  have hroG : ∀ b blk, m.blocks b = some blk → blk.kind = .global → blk.perm = .ro →
      m'.blocks b = m.blocks b := by
    intro b blk hbm hgl hro
    have hnm : ¬ b ∈ dw.ownedList := by
      intro hb
      obtain ⟨_, hhb, hhk, _⟩ := DeflateStateInv.owned_heap hdw b hb
      rw [hbm] at hhb; cases hhb; rw [hgl] at hhk; cases hhk
    have hne_sb : b ≠ sb := fun heq => by subst heq; rw [hsblk0] at hbm; cases hbm; rw [hsperm0] at hro; cases hro
    have hnb : ¬ NB b := fun hb => by
      obtain ⟨_, _, blk', hbm', hrw⟩ := hNB b hb
      rw [hbm] at hbm'; cases hbm'; rw [hrw] at hro; cases hro
    obtain ⟨h1, h2⟩ := hun b hne_sb hnm hnb
    exact heff.2.2.1 b (by simp [hbm]) h1 h2 id
  have hsw_inv' : ∀ p ∈ streamWits,
      StreamStateInv prog.tags gEnv m' p.1 p.2.kind p.2 ∧ ¬ owned p.1.1 ∧
      (∀ ibw, p.2 = .inflateBack ibw → ¬ owned ibw.winBid) := by
    intro p hp
    obtain ⟨hp_inv, hp_not_own, hp_not_win⟩ := hst p hp
    by_cases hpsb : p.1 = (sb, so)
    · have hpeq := dmp_eq_of_nodup_map_fst hnd_sw_fst hp hsw0_mem hpsb
      subst hpeq
      exact ⟨⟨hdw', hdt'⟩, hp_not_own, fun _ h => by cases h⟩
    · have hp_v : (p.1, p.2.kind) ∈ v.streams := by rw [← hms]; exact List.mem_map_of_mem hp
      have hp_ne_err : p.1.1 ≠ os.errnoBlk := hInv.stream_ne_errno hp_v
      have hne_pq : p ≠ ((sb, so), .deflate dw) := fun heq => hpsb (by rw [heq])
      have hdisj_p := dmp_flat_disj hnd_sflat hsw0_mem hp hne_pq
      have hp1nb : ¬ NB p.1.1 := fun hb => (hNB p.1.1 hb).2.1 _ hp_v rfl
      have hown_p : ∀ y ∈ p.2.ownedList, ¬ TouchesBlock mr y ∧ ¬ mb y ∧ ¬ False ∧ y ≠ os.errnoBlk ∧
          (os.strerrorBlk = some y → os.strerrorBlk = os.strerrorBlk) := by
        intro y hy
        have hyo : owned y := (hown y).mpr (mem_allOwnedList_of_stream hp hy)
        have hy1 := hun y (fun heq => hsb_not_own (heq ▸ hyo))
          (fun hm => hdisj_p y hy (by simpa [StreamWit.ownedList] using hm)) (fun hb => (hNB y hb).1 hyo)
        exact ⟨hy1.1, hy1.2, id,
          fun heq => (hInv.owned_heap_not_m0 hyo).2.2 (heq.trans hInv.toBaseInv.errnoBlkEq), fun _ => rfl⟩
      by_cases hblk_eq : p.1.1 = sb
      · have hsep_p := hnd_v.2.2 ((sb, so), .deflate) hhas (p.1, p.2.kind) hp_v (Ne.symm hpsb)
        simp only [SeparatedSlices, Nat.reduceEqDiff, false_or] at hsep_p
        refine ⟨StreamStateInv.of_por (zStreamLayoutOK_of_init hInv.toAllProps)
          (LocalEffect.to_osLocalEffect heff) hpor hp_inv
          (fun hm => hp_not_own ((hown p.1.1).mpr (mem_allOwnedList_of_stream hp hm)))
          (hnd_v.2.1 _ hp_v) hblk_eq hsep_p hown_p hroG (fun _ _ => ⟨id, fun _ => rfl⟩),
          hp_not_own, hp_not_win⟩
      · have hp1 := hun p.1.1 hblk_eq (fun hm => hp_not_own (hown_dw _ hm)) hp1nb
        refine ⟨LocalEffect_to_ZlibInv_untouched_stream (LocalEffect.to_osLocalEffect heff)
          hp_inv (fun hm => hp_not_own ((hown p.1.1).mpr (mem_allOwnedList_of_stream hp hm)))
          ⟨hp1.1, hp1.2, id, hp_ne_err, fun _ => rfl⟩ hown_p
          hroG (fun _ _ => ⟨id, fun _ => rfl⟩), hp_not_own, hp_not_win⟩
  have hgz_un : ∀ gw ∈ gzWits, ∀ y ∈ gw.ownedList, ¬ TouchesBlock mr y ∧ ¬ mb y := by
    intro gw hgw y hy
    have hyo : owned y := (hown y).mpr (mem_allOwnedList_of_gz hgw hy)
    exact hun y (fun heq => hsb_not_own (heq ▸ hyo))
      (fun hm => hdisj_sg y
        (List.mem_flatMap.mpr ⟨((sb, so), .deflate dw), hsw0_mem, by simpa [StreamWit.ownedList] using hm⟩)
        (List.mem_flatMap.mpr ⟨gw, hgw, hy⟩)) (fun hb => (hNB y hb).1 hyo)
  have hgz_inv' : ∀ gw ∈ gzWits, GzStateInv prog.tags gEnv m' gw := fun gw hgw =>
    LocalEffect_to_ZlibInv_untouched_gz (LocalEffect.to_osLocalEffect heff) (hgz gw hgw)
      (fun y hy => ⟨(hgz_un gw hgw y hy).1, (hgz_un gw hgw y hy).2, id,
        fun heq => (hInv.owned_heap_not_m0 ((hown y).mpr (mem_allOwnedList_of_gz hgw hy))).2.2
          (heq.trans hInv.toBaseInv.errnoBlkEq),
        fun _ => rfl⟩) hroG
  exact LocalEffect_to_ZlibInv hInv heff hm0_ok streamWits gzWits hms hmg hnd_v hnd_all hown hsw_inv' hgz_inv'
    (fun gw hgw => hInv.gzSafe_of_blocks hmg hgw
      (by
        obtain ⟨b, hb, _⟩ := (hgz gw hgw).owned_heap gw.gzBid (by simp [GzWitness.ownedList])
        have h1 := hgz_un gw hgw gw.gzBid (by simp [GzWitness.ownedList])
        exact heff.2.2.1 gw.gzBid (by simp [hb]) h1.1 h1.2 id) rfl)
    (fun gw hgw => hInv.gzRest_of_blocks hmg hgw
      (by
        obtain ⟨b, hb, _⟩ := (hgz gw hgw).owned_heap gw.gzBid (by simp [GzWitness.ownedList])
        have h1 := hgz_un gw hgw gw.gzBid (by simp [GzWitness.ownedList])
        exact heff.2.2.1 gw.gzBid (by simp [hb]) h1.1 h1.2 id))
    (fun _ _ h1 h2 => absurd h1 h2) (Or.inr (hErrK hInv.errnoReadable))

private theorem dmp_args_map_void_rev (args : List Val) :
    match args.reverse with
    | [] => args = []
    | last :: revInit => revInit.reverse.map (fun v => (v, CTy.void)) ++ [(last, CTy.void)] =
        args.map (fun v => (v, CTy.void)) := by
  split
  · rename_i hr; have := congrArg List.reverse hr; simpa using this
  · rename_i last revInit hr
    have hrev : args = revInit.reverse ++ [last] := by have := congrArg List.reverse hr; simpa using this
    rw [hrev, List.map_append, List.map_singleton]

private theorem dmp_callState_bridge
    {prog : Prog} {gEnv : Env} {m : Mem} {os : OSState} {fnName : String}
    {args : List Val} {s0 : Sem.RunState}
    {protoRetTy : CTy} {protoParamTys : List CTy} {variadic : Bool}
    (hproto : prog.fnProtos fnName = some (protoRetTy, protoParamTys, variadic))
    (hcs : Zlib.Spec.callState prog gEnv m os fnName args = some s0) :
    Sem.stepDet prog Zlib.Spec.zlibPointerConfig s0 =
      some (.callFn fnName (CTy.fnPtr protoRetTy protoParamTys variadic)
        (args.map (fun v => (v, CTy.void))) [] .returnVal gEnv [] m os (.stop protoRetTy)) := by
  unfold Zlib.Spec.callState at hcs
  simp only [hproto, bind, Option.bind, pure, Pure.pure] at hcs
  have hm := dmp_args_map_void_rev args
  cases hr : args.reverse with
  | nil => simp only [hr] at hcs hm; cases hcs; rw [hm]; rfl
  | cons last revInit => simp only [hr] at hcs hm; cases hcs; rw [← hm]; unfold Sem.stepDet; simp only []

private theorem dmp_simple_cast_ok {ty : CTy} (h : IsSimpleParamTy ty) :
    match ty.unqual with
    | .void | .int _ | .enumTy _ _ | .ptr _ | .fnPtr _ _ | .vaList => True
    | _ => False := by
  unfold IsSimpleParamTy at h
  cases hu : ty.unqual <;> simp [hu] at h <;> trivial

/-- Lift any terminating `FrozenCallSpec` directly to `Zlib.Spec.ContractSafe` over an arbitrary
invariant `Inv` (including `ZlibInv` or `ZlibInvSafe`) using `CallSpec.sound` + `LocalEffect`! -/
theorem dmp_to_contractSafe_inv
    {prog : Prog} {gEnv : Env} {ext : ExtHandler} {userWrite : BlockSet}
    {Inv : ClientView → BlockSet → Mem → OSState → Prop}
    {fn : FnDef} {Pre : Mem → OSState → List Val → Prop}
    {Post : Mem → OSState → List Val → Val → Mem → OSState → Prop}
    (fspec : FrozenCallSpec prog Zlib.Spec.zlibPointerConfig ext fn Pre Post)
    {c : FnContract Zlib.Spec.ClientView}
    (hname : fn.name = c.fnName)
    (hnonvar : c.variadic = false ∧ fn.variadic = false)
    (hproto : prog.fnProtos c.fnName = some (fn.retTy, fn.params.map (·.ty), false))
    (hptys : List.map (fun p => p.ty.unqual) fn.params = List.map CTy.unqual c.paramTys)
    (hsimple : ∀ p ∈ fn.params, IsSimpleParamTy p.ty)
    (hempty_inv : ∀ v' owned' m' os', Inv v' owned' m' os' → v'.isEmpty → ∀ b, ¬ owned' b)
    (hpreImp : ∀ v owned m os args,
      Inv v owned m os →
      c.pre prog.tags owned v m args →
      Zlib.Spec.ArgsWellTyped prog c.paramTys false args →
      Pre m os args)
    (hpostImp : ∀ v owned m os args ret m' os',
      Inv v owned m os →
      c.pre prog.tags owned v m args →
      Zlib.Spec.ArgsWellTyped prog c.paramTys false args →
      StreamCallGuard prog.tags owned v m c args →
      Post m os args ret m' os' →
      ∃ cv,
        (if fn.retTy.isVoid = true then cv = .void else Sem.castVal m' fn.retTy ret = some cv) ∧
        ∃ mr mb alloced freed owned' v',
          OSLocalEffect m m' os os' mr mb alloced freed ∧
          (∀ b, (m.blocks b).isSome = true →
            (TouchesBlock mr b ∨ mb b ∨ freed b) →
            owned b ∨ owned' b ∨ c.modSet prog.tags owned v m args b ∨
            userWrite b ∨ b = os.errnoBlk ∨ os.strerrorBlk = some b ∨ os'.strerrorBlk = some b) ∧
          (∀ b, alloced b → owned' b) ∧
          OwnershipStep m m' owned owned' ∧
          c.post prog.tags owned v m args cv m' v' ∧
          (∀ key k, (key, k) ∈ v.streams →
            (args[0]? ≠ some (.ptr key.1 key.2) ∨
              (match c.paramTys[0]?.map CTy.unqual with
               | some (.ptr inner) => inner.unqual ≠ .structTy "z_stream_s" | _ => True)) →
            m'.readBytes key.1 key.2 (sizeofTy prog.tags (.structTy "z_stream_s")) =
            m.readBytes key.1 key.2 (sizeofTy prog.tags (.structTy "z_stream_s"))) ∧
          Inv v' owned' m' os') :
    Zlib.Spec.ContractSafe prog gEnv ext Inv userWrite c := by
  intro v owned m os args s0 hInv hcp hawt _ hmodS hcs
  have hawt' : Zlib.Spec.ArgsWellTyped prog c.paramTys false args := by simpa [hnonvar.1] using hawt
  have hd := dmp_callState_bridge hproto hcs
  rw [← hname, ← fspec.sym_eq] at hd
  have hmapTy : (fn.params.map (·.ty)).map CTy.unqual = c.paramTys.map CTy.unqual := by
    simpa [List.map_map, Function.comp_def] using hptys
  have hco : Sem.coerceCallArgs m fspec.spec.paramTys fspec.spec.variadic (args.map (·, .void)) = some args := by
    rw [fspec.paramTys_eq, fspec.variadic_eq, hnonvar.2]
    exact coerceCallArgs_of_argsWellTyped hmapTy (argsWellTyped_to_haveCTy hawt') (fun p hp => by
      rcases List.mem_map.mp hp with ⟨q, hq, rfl⟩
      exact dmp_simple_cast_ok (hsimple q hq))
  let Q : Val → Mem → OSState → Prop := fun cv m' os' =>
    ∃ owned' v',
      c.post prog.tags owned v m args cv m' v' ∧
      (∀ key k, (key, k) ∈ v.streams →
        (args[0]? ≠ some (.ptr key.1 key.2) ∨
          (match c.paramTys[0]?.map CTy.unqual with
           | some (.ptr inner) => inner.unqual ≠ .structTy "z_stream_s" | _ => True)) →
        m'.readBytes key.1 key.2 (sizeofTy prog.tags (.structTy "z_stream_s")) =
        m.readBytes key.1 key.2 (sizeofTy prog.tags (.structTy "z_stream_s"))) ∧
      Inv v' owned' m' os' ∧
      OwnershipStep m m' owned owned' ∧
      OSStepPreserved m os os' ∧
      FramePreserved m m' (fun b =>
        owned b ∨ owned' b ∨ c.modSet prog.tags owned v m args b ∨
        userWrite b ∨ b = os.errnoBlk ∨ os.strerrorBlk = some b ∨ os'.strerrorBlk = some b) ∧
      NoHeapLeak m m' owned' ∧
      (v'.isEmpty → ∀ b, ¬ owned' b)
  have hwp : C99.Proof.WPTerm prog Zlib.Spec.zlibPointerConfig ext Q s0 := by
    refine fspec.spec.sound hd
      (by rw [fspec.retTy_eq, fspec.variadic_eq, hnonvar.2]; rfl)
      (by rw [fspec.paramTys_eq])
      hco
      (by rw [fspec.pre_eq]; exact hpreImp v owned m os args hInv hcp hawt')
      (fun ret m' os' hpo => ?_)
    rw [fspec.post_eq] at hpo
    obtain ⟨cv, hcv, mr, mb, alloced, freed, owned', v', heff, hmut_ok, hown_alloc, hownf, hpost, hnt, hInv'⟩ :=
      hpostImp v owned m os args ret m' os' hInv hcp hawt' hmodS hpo
    have hq : Q cv m' os' := by
      refine ⟨owned', v', hpost, hnt, hInv', hownf, OSLocalEffect.to_osStepPreserved heff,
        ?_, OSLocalEffect.to_noHeapLeak heff hown_alloc, hempty_inv v' owned' m' os' hInv'⟩
      refine OSLocalEffect.to_framePreserved heff (fun b hsome hna => ⟨?_, ?_, ?_, ?_, ?_⟩)
        (fun b _ hna ha => hna (Or.inr (Or.inl (hown_alloc b ha))))
      · exact fun htr => hna (hmut_ok b hsome (Or.inl htr))
      · exact fun hmb => hna (hmut_ok b hsome (Or.inr (Or.inl hmb)))
      · exact fun hfr => hna (hmut_ok b hsome (Or.inr (Or.inr hfr)))
      · exact fun herr => hna (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl herr)))))
      · exact fun hstr => False.elim (hna (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hstr)))))))
    have hdet_ret : Sem.stepDet prog Zlib.Spec.zlibPointerConfig
        (.running (.expr (.ret (.rval ret fspec.spec.retTy) []) .returnVal []) gEnv [] m' os' (.stop fn.retTy)) =
        some (.next (.returned cv m' os')) := by
      unfold Sem.stepDet; dsimp only [bind, Option.bind]
      by_cases hv : fn.retTy.isVoid = true
      · simp only [hv, ↓reduceIte] at hcv; subst hcv
        simp only [Sem.Cont.topRetTy, hv, ↓reduceIte, Sem.unwindReturn, freeStack_nil]
      · have hnv : fn.retTy.isVoid = false := Bool.eq_false_iff.mpr hv
        simp only [hnv, Bool.false_eq_true, ↓reduceIte] at hcv
        simp only [Sem.Cont.topRetTy, hnv, Bool.false_eq_true, ↓reduceIte, Sem.unwindReturn,
          hcv, Option.map_some, freeStack_nil]
    exact C99.Proof.WPTerm.of_det hdet_ret (.returned hq)
  exact ⟨hwp.safe, fun _ => hwp.terminatesSafely, fun _ _ _ hstar => hwp.post hstar⟩

theorem dmp_postImp {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} {userWrite : BlockSet}
    (v : ClientView) (owned : BlockSet) (m : Mem) (os : OSState) (args : List Val) (ret : Val) (m' : Mem)
    (os' : OSState) (hInv : ZlibInv prog gEnv m0 os0 v owned m os)
    (hcp : deflate_contract.pre prog.tags owned v m args)
    (hawt : Zlib.Spec.ArgsWellTyped prog deflate_contract.paramTys false args)
    (hmodS : StreamCallGuard prog.tags owned v m deflate_contract args)
    (hpo : FrozenDeflatePostC prog gEnv m0 os0 m os args ret m' os')
    (hErrK : ErrnoReadable m os → ErrnoReadable m' os') :
    ∃ cv,
      (if deflateTU_fn_deflate.retTy.isVoid = true then cv = .void
        else Sem.castVal m' deflateTU_fn_deflate.retTy ret = some cv) ∧
      ∃ mr mb alloced freed owned' v',
        OSLocalEffect m m' os os' mr mb alloced freed ∧
        (∀ b, (m.blocks b).isSome = true →
          (TouchesBlock mr b ∨ mb b ∨ freed b) →
          owned b ∨ owned' b ∨ deflate_contract.modSet prog.tags owned v m args b ∨
          userWrite b ∨ b = os.errnoBlk ∨ os.strerrorBlk = some b ∨ os'.strerrorBlk = some b) ∧
        (∀ b, alloced b → owned' b) ∧
        OwnershipStep m m' owned owned' ∧
        deflate_contract.post prog.tags owned v m args cv m' v' ∧
        (∀ key k, (key, k) ∈ v.streams →
          (args[0]? ≠ some (.ptr key.1 key.2) ∨
            (match deflate_contract.paramTys[0]?.map CTy.unqual with
             | some (.ptr inner) => inner.unqual ≠ .structTy "z_stream_s" | _ => True)) →
          m'.readBytes key.1 key.2 (sizeofTy prog.tags (.structTy "z_stream_s")) =
          m.readBytes key.1 key.2 (sizeofTy prog.tags (.structTy "z_stream_s"))) ∧
        ZlibInv prog gEnv m0 os0 v' owned' m' os' := by
  obtain ⟨strm, a1, rfl, _, ⟨b1, rfl⟩⟩ := argsWellTyped_2 hawt
  have hcp0 := hcp
  dsimp only [deflate_contract] at hcp
  rcases hpo with ⟨⟨hos, _, strm1, fl1, r, hargs, hret, hor⟩, strm2, mr, mb, hhd, heff, hnull, hfoot⟩
  subst hos
  injection hargs with e1 _; subst e1
  simp only [List.head?_cons, Option.some.injEq] at hhd; subst hhd
  subst hret
  rcases hor with ⟨rfl, _, hmu⟩ | ⟨sb, soff, dw, nI, nI', nO, nO', aI, aI', aO, aO', wrap0, hd0, e, hinv0, hinv', hacc,
    _, hgz0, hgz1, _, hni, hai, hno, hao, hni', hai', hno', hao', hle1, hle2, h19, h20, h21, h22, _, _, _, _, _, hpor,
    hfp, hspp, hnhl, hslk'⟩
  · refine ⟨.int .i32 r, C99.Proof.castVal_int_self m' .i32 r,
      [], (fun _ => False), (fun _ => False), (fun _ => False), owned, v,
      LocalEffect.to_osLocalEffect (LocalEffect.of_roExt (MemUnchanged.roExt hmu)),
      (fun b _ htm => by rcases htm with h | h | h <;> first | exact False.elim (touchesBlock_nil b h) | exact h.elim),
      (fun _ h => False.elim h), ownershipStep_same, ?_,
      (fun key _ _ _ => by simp [Mem.readBytes, hmu.2 key.1]),
      hInv.roExt (MemUnchanged.roExt hmu)⟩
    dsimp only [deflate_contract]
    exact ⟨rfl, Or.inl rfl⟩
  · subst e
    rcases hcp with ⟨hsr, _⟩
    rcases hsr with hbad | ⟨⟨sb', so', hzp, hhas⟩, htc, hdisj, ⟨ti, hti⟩, ⟨to_, hto⟩, nI0, aI0, nO0, aO0, hni0,
      hai0, hno0, hao0, hrd, hwr, hsep⟩
    · cases hbad
    injection hzp with e1 e2; subst e1 e2
    rw [hni0] at hni; injection hni with e; subst nI0
    rw [hai0] at hai; injection hai with e; subst aI0
    rw [hno0] at hno; injection hno with e; subst nO0
    rw [hao0] at hao; injection hao with e; subst aO0
    obtain ⟨_, _, sw, _, _, _, _, _, _, _, _, hk, hsw_inv, hnot_sb, hsw_own, _⟩ := hInv.lookup_stream hhas
    cases sw with
    | inflate _ | inflateBack _ => cases hk
    | deflate dw0 =>
    obtain ⟨hdw0, ⟨dt, hdt⟩, _⟩ := hsw_inv
    have e := deflateStateInv_unique_de hdw0 hinv0; subst e
    have hown : ∀ b ∈ dw0.ownedList, owned b := fun b hb => hsw_own b (by simpa [StreamWit.ownedList] using hb)
    have hfoot' := fun b hb => hfoot sb soff dw0 nO aO aO' rfl hinv0 hno0 hao0 hao' b hb
    obtain ⟨ad, had⟩ := hinv0.1.2.2.2.2.2.2.1
    have hacc' := hacc ⟨⟨ti, hti⟩, ⟨to_, hto⟩, ⟨ad, had⟩, ⟨dt, hdt⟩⟩
    have hNBo : ∀ b, (aO' < aO ∧ PtrBlock nO = some b) → ¬ owned b := by
      rintro b ⟨hlt, hpb⟩ hob
      rcases hwr with h0 | ⟨_, hdj⟩
      · omega
      · exact hdj b hpb (Or.inl hob)
    have hNB : ∀ b, (aO' < aO ∧ PtrBlock nO = some b) →
        ¬ owned b ∧ (∀ p ∈ v.streams, p.1.1 ≠ b) ∧ ∃ blk, m.blocks b = some blk ∧ blk.perm = .rw := by
      rintro b ⟨hlt, hpb⟩
      refine ⟨hNBo b ⟨hlt, hpb⟩, (fun p hp heq => by
        obtain ⟨_, h2⟩ := hmodS p.1 p.2 hp (by
          dsimp only [deflate_contract, writesStream, writes]
          rw [hno0]; exact ⟨nO, List.mem_cons_of_mem _ (List.mem_cons_self ..), heq ▸ hpb⟩)
        rcases h2 with harg | ⟨target, htar, _, _, hdp, _⟩
        · simp only [List.getElem?_cons_zero, Option.some.injEq, Val.ptr.injEq] at harg
          rcases hwr with h0 | ⟨_, hdj⟩
          · omega
          · exact hdj b hpb (Or.inr (by rw [← heq, ← harg.1]; rfl))
        · simp only [List.getElem?_cons_zero, Option.some.injEq] at htar; subst htar
          rcases hdp (by simp [deflate_contract]) with hav0 | hno_ne
          · rw [hao0] at hav0; injection hav0 with hav0; omega
          · rw [hno0] at hno_ne; exact hno_ne (by simpa [heq] using hpb)), ?_⟩
      rcases hwr with h0 | ⟨⟨b5, o5, blk5, hp5, hb5, hrw5, _⟩, _⟩
      · omega
      · subst hp5; simp only [PtrBlock, Option.some.injEq] at hpb; subst hpb; exact ⟨blk5, hb5, hrw5⟩
    have hInv' := dmp_zlibInv hInv hhas hinv0 hinv' ⟨hacc'.2.2.2, hslk'⟩ htc heff hpor hfoot' hNB hErrK
    have hnt : ∀ key k, (key, k) ∈ v.streams →
        ([Val.ptr sb soff, .int .i32 b1][0]? ≠ some (.ptr key.1 key.2) ∨
          (match deflate_contract.paramTys[0]?.map CTy.unqual with
           | some (.ptr inner) => inner.unqual ≠ .structTy "z_stream_s" | _ => True)) →
        m'.readBytes key.1 key.2 (sizeofTy prog.tags (.structTy "z_stream_s")) =
        m.readBytes key.1 key.2 (sizeofTy prog.tags (.structTy "z_stream_s")) := by
      intro key k hmem hne_or
      have hne : key ≠ (sb, soff) := by
        rcases hne_or with hne | hbad
        · intro heq; subst heq; exact hne rfl
        · dsimp only [deflate_contract, Option.map, CTy.unqual] at hbad; exact absurd rfl hbad
      by_cases hkb : key.1 = sb
      · have hsz : sizeofTy prog.tags (.structTy "z_stream_s") = 112 := (zStreamLayoutOK_of_init hInv.toAllProps).sizeEq
        rw [hsz]
        obtain ⟨blk, hblk⟩ := Option.isSome_iff_exists.mp (hInv.stream_blk_some hmem)
        have hk0 : 0 ≤ key.2.toInt := hInv.streamsDisjoint.2.1 _ hmem
        have hblk_sb : m.blocks sb = some blk := hkb ▸ hblk
        obtain ⟨blk', hblk', hbytes⟩ := hpor.2 blk hblk_sb
        have hmeta : BlockMetaEq blk blk' := by
          obtain ⟨blk'', hblk'', h1, h2, h3, h4, h5⟩ := hpor.1 blk hblk_sb
          rw [hblk'] at hblk''; cases hblk''; exact ⟨h1, h2, h3, h4, h5⟩
        have hsep_k := hInv.streamsDisjoint.2.2 ((sb, soff), .deflate) hhas (key, k) hmem (Ne.symm hne)
        simp only [SeparatedSlices, DisjointByteRanges, Nat.reduceEqDiff, false_or] at hsep_k
        have hbytes' : ∀ i, key.2.toInt.toNat ≤ i → i < key.2.toInt.toNat + 112 → blk'.bytes i = blk.bytes i := by
          intro i h1 h2
          apply hbytes i
          rcases hsep_k with h | h | h
          · exact absurd hkb.symm h
          · right; omega
          · left; omega
        exact readBytes_eq_of_block_bytes_eq hblk (hkb ▸ hblk') hmeta hk0 hbytes'
      · have hnot_own : ¬ owned key.1 := by
          rcases hInv with ⟨_, _, _, _, sW, _, hms, _, _, _, _, hst, _⟩
          rw [← hms] at hmem; obtain ⟨p, hp, hpe⟩ := List.mem_map.mp hmem
          have hkey : p.1 = key := congrArg Prod.fst hpe; subst hkey; exact (hst p hp).2.1
        have hnt_k : ¬ TouchesBlock mr key.1 ∧ ¬ mb key.1 := by
          refine ⟨fun ht => ?_, fun hm => ?_⟩
          · rcases hfoot' key.1 (Or.inl ht) with heq | hm | hnb
            · exact hkb heq
            · exact hnot_own (hown _ hm)
            · exact (hNB key.1 hnb).2.1 (key, k) hmem rfl
          · rcases hfoot' key.1 (Or.inr hm) with heq | hmo | hnb
            · exact hkb heq
            · exact hnot_own (hown _ hmo)
            · exact (hNB key.1 hnb).2.1 (key, k) hmem rfl
        have hbeq : m'.blocks key.1 = m.blocks key.1 :=
          heff.2.2.1 key.1 (hInv.stream_blk_some hmem) hnt_k.1 hnt_k.2 id
        simp [Mem.readBytes, hbeq]
    refine ⟨.int .i32 r, C99.Proof.castVal_int_self m' .i32 r, mr, mb, (fun _ => False), (fun _ => False), owned, v,
      LocalEffect.to_osLocalEffect heff, fun b _ htm => ?_, (fun _ h => False.elim h), ownershipStep_same, ?_,
      hnt, hInv'⟩
    · have htm' : TouchesBlock mr b ∨ mb b := by rcases htm with h | h | h; exact Or.inl h; exact Or.inr h; exact h.elim
      rcases hfoot' b htm' with rfl | hm | ⟨_, hpb⟩
      · right; right; left
        dsimp only [deflate_contract, writesStream, writes]
        exact ⟨.ptr b soff, List.mem_cons_self .., rfl⟩
      · exact Or.inl (hown b hm)
      · right; right; left
        dsimp only [deflate_contract, writesStream, writes]
        rw [hno0]
        exact ⟨nO, List.mem_cons_of_mem _ (List.mem_cons_self ..), hpb⟩
    · dsimp only [deflate_contract]
      have hrdT : ∀ (p : Val) n b, PtrBlock p = some b → m'.blocks b = m.blocks b → Readable m p n → Readable m' p n := by
        rintro p n b hpb heq ⟨b1, o1, blk1, rfl, hb1, hin, hby⟩
        simp only [PtrBlock, Option.some.injEq] at hpb; subst hpb
        exact ⟨b1, o1, blk1, rfl, heq.trans hb1, hin, hby⟩
      have hwrT : ∀ (p : Val) n b, PtrBlock p = some b → m'.blocks b = m.blocks b → Writable m p n → Writable m' p n := by
        rintro p n b hpb heq ⟨b1, o1, blk1, rfl, hb1, hp, hin⟩
        simp only [PtrBlock, Option.some.injEq] at hpb; subst hpb
        exact ⟨b1, o1, blk1, rfl, heq.trans hb1, hp, hin⟩
      have hstO : owned dw0.stBid := hown _ (by simp [DeflateWitness.ownedList])
      obtain ⟨_, _, sblk, hpt, hsb, hrw, hin, hal⟩ := htc; cases hpt
      obtain ⟨blk', hb', ms, ma, mp, _, mbs⟩ := hpor.1 sblk hsb
      refine ⟨rfl, Or.inr ⟨⟨sb, soff, blk', rfl, hb', mp.trans hrw, ?_, ?_⟩, hacc'.1, hacc'.2.1,
        hinv'.1.2.2.1.trans hinv0.1.2.2.1.symm, nI, nI', aI, aI', nO, nO', aO, aO', hni0, hai0, hni', hai', hno0, hao0,
        hno', hao', hle1, hle2, ?_, ?_, ?_, ?_, dw0.stBid, fun h => hnot_sb (by
          simp only [PtrBlock, Option.some.injEq] at h; rw [h]; exact hstO), hinv'.1.2.2.1, hgz1.trans hgz0.symm⟩⟩
      · unfold Mem.inBounds at hin ⊢; rw [ms]; exact hin
      · unfold Mem.isAligned at hal ⊢; rw [mbs]; exact hal
      · by_cases he : aI' = aI
        · rw [h19 he]
        · obtain ⟨ib, ioff, a, b, _⟩ := h20 (by omega)
          rw [a, b]; rfl
      · by_cases he : aO' = aO
        · rw [h21 he]
        · obtain ⟨ob, ooff, a, b, _⟩ := h22 (by omega)
          rw [a, b]; rfl
      · by_cases he : aI' = aI
        · subst he; rw [h19 rfl]
          rcases hrd with h0 | ⟨hr1, hdj⟩
          · exact Or.inl h0
          · by_cases hz : aI' = 0
            · exact Or.inl hz
            right
            by_cases hltO : aO' < aO
            · obtain ⟨ob, ooff, hnOb, _, _, hporO, _⟩ := h22 hltO
              obtain ⟨b1, o1, blk1, hp1, hb1, _⟩ := id hr1
              subst hp1
              rw [hnOb] at hsep
              exact readable_of_preservesOutsideRange hr1 hporO
                (fun hne => hfp.1 b1 (by simp [hb1]) (by
                  rintro (h1 | h1 | ⟨_, hpb⟩)
                  · exact hdj b1 rfl (Or.inr (by rw [h1]; rfl))
                  · exact hdj b1 rfl (Or.inl (hown _ h1))
                  · rw [hnOb] at hpb; simp only [PtrBlock, Option.some.injEq] at hpb; exact hne hpb.symm))
                hsep
            · obtain ⟨b1, o1, blk1, hp1, hb1, _⟩ := id hr1
              refine hrdT nI _ b1 (by rw [hp1]; rfl) (hfp.1 b1 (by simp [hb1]) ?_) hr1
              rintro (h1 | h1 | ⟨hlt, _⟩)
              · exact hdj b1 (by rw [hp1]; rfl) (Or.inr (by rw [h1]; rfl))
              · exact hdj b1 (by rw [hp1]; rfl) (Or.inl (hown _ h1))
              · exact hltO hlt
        · obtain ⟨_, _, _, _, c⟩ := h20 (by omega)
          exact c
      · by_cases he : aO' = aO
        · subst he; rw [h21 rfl]
          rcases hwr with h0 | ⟨hw1, hdj⟩
          · exact Or.inl h0
          · right
            obtain ⟨b1, o1, blk1, hp1, hb1, _⟩ := id hw1
            refine hwrT nO _ b1 (by rw [hp1]; rfl) (hfp.1 b1 (by simp [hb1]) ?_) hw1
            rintro (h1 | h1 | ⟨hlt, _⟩)
            · exact hdj b1 (by rw [hp1]; rfl) (Or.inr (by rw [h1]; rfl))
            · exact hdj b1 (by rw [hp1]; rfl) (Or.inl (hown _ h1))
            · omega
        · obtain ⟨_, _, _, _, _, _, c⟩ := h22 (by omega)
          exact c

/-- The remaining `ZlibInv`-bridge obligations: the `last_flush` range (correction 4) and M11 (correction 5). -/
structure DeflateSafeOblW4 (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) : Prop where
  lfRange : ∀ v owned m os args,
    ZlibInv prog gEnv m0 os0 v owned m os →
    deflate_contract.pre prog.tags owned v m args →
    Zlib.Spec.ArgsWellTyped prog deflate_contract.paramTys false args →
    ∀ sb soff (flush : BitVec IntKind.i32.bits) dw, args = [.ptr sb soff, .int .i32 flush] →
    DeflateStateInv prog.tags gEnv m (.ptr sb soff) dw →
    ∀ lf, readIntField? prog.tags m (.ptr dw.stBid 0) "internal_state" "last_flush" = some lf → -2 ≤ lf ∧ lf ≤ 5
  m11 : ∀ v owned m os args,
    ZlibInv prog gEnv m0 os0 v owned m os →
    deflate_contract.pre prog.tags owned v m args →
    Zlib.Spec.ArgsWellTyped prog deflate_contract.paramTys false args →
    ∀ sb soff (flush : BitVec IntKind.i32.bits) dw, args = [.ptr sb soff, .int .i32 flush] →
    DeflateStateInv prog.tags gEnv m (.ptr sb soff) dw →
    ∀ lvl mt, readIntField? prog.tags m (.ptr dw.stBid 0) "internal_state" "level" = some lvl →
      readNatField? prog.tags m (.ptr dw.stBid 0) "internal_state" "matches" = some mt →
      (lvl ≠ 0 ∨ mt = 0) → dmM11HeadClause prog.tags m dw

theorem DeflateSafeOblW4.extra {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (o : DeflateSafeOblW4 prog gEnv m0 os0) :
    ∀ v owned m os args, ZlibInv prog gEnv m0 os0 v owned m os →
    deflate_contract.pre prog.tags owned v m args →
    Zlib.Spec.ArgsWellTyped prog deflate_contract.paramTys false args → DMExtraRest prog gEnv m args := by
  intro v owned m os args hi hc hw
  have hpre := dm_preImp h hi hc
  refine ⟨fun sb soff flush dw ha hinv sn se ss bs lvl bv r1 r2 r3 r4 r5 r6 => ?_,
    o.lfRange v owned m os args hi hc hw, fun sb soff flush dw ha hinv hp => ?_,
    o.m11 v owned m os args hi hc hw⟩
  · subst ha
    exact dm_slack_st6 hinv (dm_pre_slack hpre hinv) sn se ss bs lvl bv r1 r2 r3 r4 r5 r6
  · obtain ⟨lb, pbs, pOut, pd, _, _, _, _, _, _, _, _, _, r1, r2, _, r4, r5, _, _, _, _, _, _, _, _, _, k1, _, k3, _,
      _, _, _, _, k9, _⟩ := hinv.1.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have epd : pd = 0 := by rw [hp] at r5; exact (Option.some.inj r5).symm
    have epo : pOut = 0 := k9 epd
    subst epo; simpa using r4

end Zlib.Proof.DeflateMain

namespace Zlib.Proof

open C99 Machine C99.Sem C99.Proof VCGen Zlib.Spec Zlib.Deflate Zlib.Proof.DeflateMain

/-- `tail38`: the `deflate_safe` field with `postImp` proved (`dmp_postImp`); remaining: the gzip states
(`DMGzStatesE`), the dispatch (`DMDispatchE`), and `DeflateSafeOblW4` (`lfRange`, `m11`). -/
theorem deflate_safe_of_tail38 {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {userWrite : BlockSet} {userExt : ExtHandler}
    (h : InitLibzAllProps prog gEnv m0 os0) (B : DeflateBlockFns prog gEnv m0 os0 userExt)
    (hgz : DeflateMainGz.DMGzStatesE h userExt B) (hdisp : DMDispatchE h userExt B)
    (hobl : DeflateSafeOblW4 prog gEnv m0 os0) :
    Zlib.Spec.ContractSafe prog gEnv (Zlib.Spec.zlibExt userExt)
      (ZlibInv prog gEnv m0 os0) userWrite Zlib.Deflate.deflate_contract :=
  dmp_to_contractSafe_inv (deflateSpecWE h userExt B hgz hdisp) rfl ⟨rfl, rfl⟩ h.prog_fnProtos_deflate rfl
    (fun p hp => by
      simp [deflateTU_fn_deflate] at hp
      rcases hp with rfl | rfl <;> simp [IsSimpleParamTy, CTy.unqual])
    (fun _ _ _ _ hInv hv => hInv.empty_owned hv)
    (fun v owned m os args hi hc hw => ⟨dm_preImp h hi hc,
      DMExtra.ofRest hi.2.2.2.1 (hobl.extra h v owned m os args hi hc hw)⟩)
    (fun v owned m os args ret m' os' hi hc hw hmod hpo =>
      dmp_postImp v owned m os args ret m' os' hi hc hw hmod hpo.1.1 hpo.2.2)

end Zlib.Proof
