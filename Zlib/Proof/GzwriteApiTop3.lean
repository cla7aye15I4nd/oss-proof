import Zlib.Proof.GzwriteApiTop2
import Zlib.Proof.GzwriteWrSmallP
import Zlib.Proof.GzwriteInitSpec
import Zlib.Proof.GzwriteApiPuts2
import Zlib.Proof.GzwriteWrLargeG
import Zlib.Proof.GzwriteWrSmallG

/-! # Round-3 bundle (`Zlib.Proof.GzwriteApiTop3`)

* `gzwwWriteSpecF h userExt hW3 Wc`: the frozen `gz_write` field (`GzWritePre` / `FrozenGzWritePost`) from the
  corrected spec `Wc` and `hW3` (pre strengthening, post weakening).
* `gzwwInitF`, `gzwwZeroF`, `gzwwCompC`: frozen `gz_init` / `gz_zero` posts and `GzCompPostC` from the coherent
  lower-layer specs (`I := gzInitSpecCWr h userExt hInit2`, `Zc := gzZeroSpecCWr h userExt I (gzwwCompC … Cc)`).
* `gzwwL`: loop annotation of `gz_write` (loop 0: `GzwwSmallP`, loop 1: `GzwwLargeP`).
* `gzwwWriteSpecR3`: `gz_write` against `GzWritePreT` / `GzWritePostC` from `hW3`, `GzwwSmallBodyHyp` and
  `GzwwLargeB6Hyp` (one small-loop iteration; the large-loop iteration from `x.pos += n`).
* `frozenGzwriteSpecsR3`: the bundle. -/

namespace Zlib.Proof.GzwriteApi
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Gzwrite Zlib.Proof Zlib.Proof.GzlibCore
  Zlib.Proof.GzwriteWr

theorem gzww_pre_mono {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {m_clean m : Mem} {os : OSState} {args : List Val} {bs : List BlockId}
    (hslot : StackSlotExt bs m_clean m) (hp : GzWritePre prog gEnv m0 os0 m_clean os args) :
    GzWritePre prog gEnv m0 os0 m os args := by
  obtain ⟨gw, bufPtr, len, hargs, hstep, hrd, hdis⟩ := hp
  exact ⟨gw, bufPtr, len, hargs, hslot.gzWriteStepPreCore hstep, hrd.imp id hslot.readable, hdis⟩

theorem gzww_frozenWritePost_stack {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {m_clean m m' : Mem} {os os' : OSState} {args : List Val} {rv : Val} {bs : List BlockId}
    (_hslot : StackSlotExt bs m_clean m)
    (hpo : FrozenGzWritePost prog gEnv m0 os0 m os args rv m' os') :
    m.nextBlock ≤ m'.nextBlock ∧
    (∀ b ∈ bs, ∀ blk, m.blocks b = some blk → blk.kind = .stack → m'.blocks b = some blk) ∧
    (∀ b blk, m.blocks b = some blk → blk.kind = .stack →
      ∃ blk', m'.blocks b = some blk' ∧ blk'.kind = .stack) := by
  obtain ⟨⟨_, _, _, _, _, _, _, _, hstep⟩, _⟩ := hpo
  have hspp := hstep.2.2.2.2.2.2.2.2.2.2.2.2.1
  exact ⟨hspp.1, fun x _ blk hbm hk => (hspp.2 x blk hbm hk).1 (fun h => h), fun x blk hbm hk => (hspp.2 x blk hbm hk).2⟩

theorem gzww_frozenWritePost_drop {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {m_clean m m_after : Mem} {os os' : OSState} {args : List Val} {rv : Val} {bs : List BlockId}
    (hslot : StackSlotExt bs m_clean m)
    (hstk : ∀ x ∈ bs, ∀ b0, m.blocks x = some b0 → b0.kind = .stack → m_after.blocks x = some b0)
    (hlib0 : LibGlobalsOk prog gEnv m0 os0 m_clean os)
    (hpo : FrozenGzWritePost prog gEnv m0 os0 m os args rv m_after os') :
    FrozenGzWritePost prog gEnv m0 os0 m_clean os args rv (dropBlks m_after bs) os' := by
  obtain ⟨⟨gw, b, l, r, gw', ha, hr, hle', S⟩, gwa, ba, la, gwa', haa, Fa⟩ := hpo
  exact ⟨⟨gw, b, l, r, gw', ha, hr, hle', S.drop hslot hstk hlib0⟩, gwa, ba, la, gwa', haa,
    Fa.drop hslot hstk hlib0⟩

/-- Named interface gap (W21): the frozen `gz_write` field takes `GzWritePre`, which lacks the rest point
(`GzWriteRest`) that `gz_write` needs; `GzwwW3` (its global form) is false.  The field is derivable exactly when
`GzWritePre` call states are tight; the fix is a frozen `gz_write` pre with `GzWriteRest` (internal function). -/
def GzwaFrozenWriteTightHyp (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) : Prop :=
  ∀ m os args, GzWritePre prog gEnv m0 os0 m os args → GzWritePreT prog gEnv m0 os0 m os args

/-- The frozen `gz_write` field from the corrected spec and `GzwaFrozenWriteTightHyp`. -/
noncomputable def gzwwWriteSpecF {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (userExt : ExtHandler) (HPT : GzwaFrozenWriteTightHyp prog gEnv m0 os0)
    (Wc : FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) gzwriteTU_fn_gz_write
      (GzWritePreT prog gEnv m0 os0) (GzWritePostC prog gEnv m0 os0)) :
    FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) gzwriteTU_fn_gz_write
      (GzWritePre prog gEnv m0 os0) (FrozenGzWritePost prog gEnv m0 os0) :=
  { spec := {
      sym := Wc.spec.sym, paramTys := Wc.spec.paramTys, retTy := Wc.spec.retTy, variadic := Wc.spec.variadic,
      pre := GzWritePre prog gEnv m0 os0, post := FrozenGzWritePost prog gEnv m0 os0,
      pre_mono := fun _ h1 h2 h3 h4 h5 hpre => gzww_pre_mono ⟨h1, h2, h3, h4, h5⟩ hpre,
      post_stack := fun _ h1 h2 h3 h4 h5 _ hpo => gzww_frozenWritePost_stack ⟨h1, h2, h3, h4, h5⟩ hpo,
      post_drop := fun _ h1 h2 h3 h4 h5 hpre hpo =>
        gzww_frozenWritePost_drop ⟨h1, h2, h3, h4, h5⟩
          (gzww_frozenWritePost_stack ⟨h1, h2, h3, h4, h5⟩ hpo).2.1
          hpre.choose_spec.choose_spec.choose_spec.2.1.1 hpo,
      sound := fun hd hs hp hco hpre hcont => Wc.spec.sound hd hs hp hco
        (by rw [Wc.pre_eq]; exact HPT _ _ _ hpre)
        fun rv m' os' hpo => hcont rv m' os' (by rw [Wc.post_eq] at hpo; exact hpo.1),
      sound_safe := fun hd hs hp hco hpre hcont => Wc.spec.sound_safe hd hs hp hco
        (by rw [Wc.pre_eq]; exact HPT _ _ _ hpre)
        fun rv m' os' hpo => hcont rv m' os' (by rw [Wc.post_eq] at hpo; exact hpo.1) },
    sym_eq := Wc.sym_eq, paramTys_eq := Wc.paramTys_eq, retTy_eq := Wc.retTy_eq, variadic_eq := Wc.variadic_eq,
    pre_eq := rfl, post_eq := rfl }

/-- `GzCompPostC` from `GzCompPostC2` (input of `gzZeroSpecCWr` / `gzVacateSpecC`). -/
noncomputable def gzwwCompC {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} {userExt : ExtHandler}
    (Cc : FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) gzwriteTU_fn_gz_comp
      (GzCompPre prog gEnv m0 os0) (GzCompPostC2 prog gEnv m0 os0)) :
    FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) gzwriteTU_fn_gz_comp
      (GzCompPre prog gEnv m0 os0) (GzCompPostC prog gEnv m0 os0) :=
  Cc.weakenPost (fun _ _ _ _ _ _ _ hpo => hpo.1)
    (fun _ h1 h2 h3 h4 h5 hp hpo => gzCompPostC_stack ⟨h1, h2, h3, h4, h5⟩ hp hpo)
    (fun _ h1 h2 h3 h4 h5 hp hpo => gzCompPostC_drop ⟨h1, h2, h3, h4, h5⟩
      (gzCompPostC_stack ⟨h1, h2, h3, h4, h5⟩ hp hpo).2.1 hp hpo)

/-- The frozen `gz_init` field from the coherent spec. -/
noncomputable def gzwwInitF {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} {userExt : ExtHandler}
    (I : FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) gzwriteTU_fn_gz_init
      (GzInitPre prog gEnv m0 os0) (GzInitPostC prog gEnv m0 os0)) :
    FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) gzwriteTU_fn_gz_init
      (GzInitPre prog gEnv m0 os0) (FrozenGzInitPost prog gEnv m0 os0) :=
  I.weakenPost (fun _ _ _ _ _ _ _ hpo => hpo.1)
    (fun _ h1 h2 h3 h4 h5 hp hpo => frozenGzInitPost_stack ⟨h1, h2, h3, h4, h5⟩ hp hpo)
    (fun _ h1 h2 h3 h4 h5 hp hpo => frozenGzInitPost_drop ⟨h1, h2, h3, h4, h5⟩
      (frozenGzInitPost_stack ⟨h1, h2, h3, h4, h5⟩ hp hpo).2.1 hp hpo)

private theorem gzww_frozenZeroPost_stack {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {m_clean m m' : Mem} {os os' : OSState} {args : List Val} {rv : Val} {bs : List BlockId}
    (_hslot : StackSlotExt bs m_clean m)
    (hpo : FrozenGzZeroPost prog gEnv m0 os0 m os args rv m' os') :
    m.nextBlock ≤ m'.nextBlock ∧
    (∀ b ∈ bs, ∀ blk, m.blocks b = some blk → blk.kind = .stack → m'.blocks b = some blk) ∧
    (∀ b blk, m.blocks b = some blk → blk.kind = .stack →
      ∃ blk', m'.blocks b = some blk' ∧ blk'.kind = .stack) := by
  obtain ⟨⟨_, _, _, _, _, _, hstep, _⟩, _⟩ := hpo
  have hspp := hstep.2.2.2.2.2.2.2.2.2.2.2.2.1
  exact ⟨hspp.1, fun x _ blk hbm hk => (hspp.2 x blk hbm hk).1 (fun h => h), fun x blk hbm hk => (hspp.2 x blk hbm hk).2⟩

private theorem gzww_frozenZeroPost_drop {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {m_clean m m_after : Mem} {os os' : OSState} {args : List Val} {rv : Val} {bs : List BlockId}
    (hslot : StackSlotExt bs m_clean m)
    (hstk : ∀ x ∈ bs, ∀ b0, m.blocks x = some b0 → b0.kind = .stack → m_after.blocks x = some b0)
    (hp : GzZeroPre prog gEnv m0 os0 m_clean os args)
    (hpo : FrozenGzZeroPost prog gEnv m0 os0 m os args rv m_after os') :
    FrozenGzZeroPost prog gEnv m0 os0 m_clean os args rv (dropBlks m_after bs) os' := by
  obtain ⟨gw0, hargs0, hstep0⟩ := hp
  have hlib0 := hstep0.1
  obtain ⟨gblk, hgb, _⟩ := hstep0.2.1.2.1
  have hgz_n : gw0.gzBid ∉ bs := hslot.not_mem_of_some hgb
  obtain ⟨⟨gw, r, gw', hargs, hrv, hr, hstep, hflds, hsz, herr, hsk⟩, gwa, gwa', hargsa, hfz⟩ := hpo
  have hgeq : gw.gzBid = gw0.gzBid := by
    rw [hargs0] at hargs; simp only [List.cons.injEq, Val.ptr.injEq, and_true] at hargs; exact hargs.symm
  have hbid' : gw'.gzBid = gw.gzBid := hstep.2.2.2.1
  have hgz' : gw'.gzBid ∉ bs := by rw [hbid', hgeq]; exact hgz_n
  have hgzw : gw.gzBid ∉ bs := by rw [hgeq]; exact hgz_n
  have hDg : (dropBlks m_after bs).blocks gw'.gzBid = m_after.blocks gw'.gzBid := dropBlks_blocks_not_mem _ _ hgz'
  have hAg : m.blocks gw.gzBid = m_clean.blocks gw.gzBid := hslot.agree _ hgzw
  exact ⟨⟨gw, r, gw', hargs, hrv, hr, hstep.drop hslot hstk hlib0,
    fun fld hf => by rw [readField?_congr_block prog.tags hDg, hflds fld hf, readField?_congr_block prog.tags hAg],
    fun s hs hp => by
      rw [readNatField?_congr_block prog.tags hDg]; rw [← readNatField?_congr_block prog.tags hAg] at hs; exact hsz s hs hp,
    fun h1 => by simp only [readIntField?_congr_block prog.tags hDg]; exact herr h1,
    fun h0 => by rw [readIntField?_congr_block prog.tags hDg]; exact hsk h0⟩,
    gwa, gwa', hargsa, hfz.drop hslot hstk hlib0⟩

/-- The frozen `gz_zero` field from the coherent spec. -/
noncomputable def gzwwZeroF {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} {userExt : ExtHandler}
    (Zc : FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) gzwriteTU_fn_gz_zero
      (GzZeroPre prog gEnv m0 os0) (Zlib.Proof.Gzwrite.GzZeroPostCR prog gEnv m0 os0)) :
    FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) gzwriteTU_fn_gz_zero
      (GzZeroPre prog gEnv m0 os0) (FrozenGzZeroPost prog gEnv m0 os0) :=
  Zc.weakenPost (fun _ _ _ _ _ _ _ hpo => hpo.1.1)
    (fun _ h1 h2 h3 h4 h5 _ hpo => gzww_frozenZeroPost_stack ⟨h1, h2, h3, h4, h5⟩ hpo)
    (fun _ h1 h2 h3 h4 h5 hp hpo => gzww_frozenZeroPost_drop ⟨h1, h2, h3, h4, h5⟩
      (gzww_frozenZeroPost_stack ⟨h1, h2, h3, h4, h5⟩ hpo).2.1 hp hpo)

/-- Loop annotation of `gz_write`. -/
def gzwwL (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) : Nat → Option LoopAnn :=
  fun i => if i = 0 then some (gzwwSmallAnn prog.tags (GzwwSmallP prog gEnv m0 os0))
    else if i = 1 then some (gzwwLargeAnn (GzwwLargeP prog gEnv m0 os0)) else none

theorem gzwwSpecs_memcpy {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (I : FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) gzwriteTU_fn_gz_init
      (GzInitPre prog gEnv m0 os0) (Zlib.Proof.Gzwrite.GzInitPostCWrR prog gEnv m0 os0))
    (Zc : FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) gzwriteTU_fn_gz_zero
      (GzZeroPre prog gEnv m0 os0) (Zlib.Proof.Gzwrite.GzZeroPostCR prog gEnv m0 os0))
    (Cc : FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) gzwriteTU_fn_gz_comp
      (GzCompPre prog gEnv m0 os0) (GzCompPostC2 prog gEnv m0 os0)) :
    (gzwwSpecs h userExt I Zc Cc).toContracts "memcpy" =
      some (memcpySpec (cfg := zlibPointerConfig) (ext := zlibExt userExt) h.prog_fns_memcpy
        (gzww_zlibExt_memcpy_iff userExt)).toCallContract := rfl

/-- **`gz_write`, closed**: against `GzWritePreT` / `GzWritePostC`, from the coherent lower-layer specs. -/
noncomputable def gzwwWriteSpec {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (HZr : GzwaZeroRestHyp prog gEnv m0 os0)
    (I : FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) gzwriteTU_fn_gz_init
      (GzInitPre prog gEnv m0 os0) (Zlib.Proof.Gzwrite.GzInitPostCWrR prog gEnv m0 os0))
    (Zc : FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) gzwriteTU_fn_gz_zero
      (GzZeroPre prog gEnv m0 os0) (Zlib.Proof.Gzwrite.GzZeroPostCR prog gEnv m0 os0))
    (Cc : FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) gzwriteTU_fn_gz_comp
      (GzCompPre prog gEnv m0 os0) (GzCompPostC2 prog gEnv m0 os0)) :
    FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) gzwriteTU_fn_gz_write
      (GzWritePreT prog gEnv m0 os0) (GzWritePostC prog gEnv m0 os0) :=
  gzwwWriteSpecB h userExt I Zc Cc HZr (gzwwL prog gEnv m0 os0)
    (gzww_small_of_body rfl
      (gzww_small_body h Cc (gzwwSpecs_comp h userExt I Zc Cc) (gzwwSpecs_memcpy h userExt I Zc Cc) rfl))
    (gzww_large_s1 h Cc (gzwwSpecs_comp h userExt I Zc Cc) _ (gzww_large_s2 h _ rfl
      (gzww_large_body_of5 h Cc (gzwwSpecs_comp h userExt I Zc Cc) rfl (gzww_large_b5_of6 h rfl (gzww_large_b6 h rfl)))))

theorem gzwaWriteSpecs_write {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (Wc : FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) gzwriteTU_fn_gz_write
      (GzWritePreT prog gEnv m0 os0) (GzWritePostC prog gEnv m0 os0)) :
    (gzwaWriteSpecs h userExt Wc).toContracts "gz_write" = some Wc.spec.toCallContract := by
  have h1 : gzwaWriteSpecs h userExt Wc "gz_write" = some Wc.spec := Wc.insert_lookup _
  simp [SpecEnv.toContracts, h1]

/-- **Round-3 bundle.**  Lower layer: `I`, `Zc`, `Cc` (coherent), `CF` (frozen `gz_comp`), `hV` (`gz_vacate`),
`hVP` / `hCW` (internal `gzvprintf` / `gzclose_w` fields).  Invariant gaps: `hW3`, `hW10`.  Open upper-layer
obligations: `Bsetp` (`gzsetparams`),
`Bputc` (`gzputc`), `hgzprintf`. -/
noncomputable def frozenGzwriteSpecsR3 {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} {userWrite : BlockSet}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (I : FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) gzwriteTU_fn_gz_init
      (GzInitPre prog gEnv m0 os0) (GzInitPostC prog gEnv m0 os0))
    (Zc : FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) gzwriteTU_fn_gz_zero
      (GzZeroPre prog gEnv m0 os0) (Zlib.Proof.Gzwrite.GzZeroPostCR prog gEnv m0 os0))
    (Cc : FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) gzwriteTU_fn_gz_comp
      (GzCompPre prog gEnv m0 os0) (GzCompPostC2 prog gEnv m0 os0))
    (CF : FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) gzwriteTU_fn_gz_comp
      (GzCompPre prog gEnv m0 os0) (FrozenGzCompPost prog gEnv m0 os0))
    (IR : FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) gzwriteTU_fn_gz_init
      (GzInitPre prog gEnv m0 os0) (Zlib.Proof.Gzwrite.GzInitPostCWrR prog gEnv m0 os0))
    (CcR : FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) gzwriteTU_fn_gz_comp
      (GzCompPre prog gEnv m0 os0) (Zlib.Proof.Gzwrite.GzCompPostC2R prog gEnv m0 os0))
    (hV : FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) gzwriteTU_fn_gz_vacate
      (GzVacatePre prog gEnv m0 os0) (FrozenGzVacatePost prog gEnv m0 os0))
    (hVP : FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) gzwriteTU_fn_gzvprintf
      (GzVprintfPre prog gEnv m0 os0) (FrozenGzVprintfPost prog gEnv m0 os0))
    (hCW : FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) gzwriteTU_fn_gzclose_w
      (GzCloseWPre prog gEnv m0 os0) (FrozenGzCloseWPost prog gEnv m0 os0))
    (HPT : GzwaFrozenWriteTightHyp prog gEnv m0 os0) (HWr : GzwaWriteRestHyp prog gEnv m0 os0)
    (HZr : GzwaZeroRestHyp prog gEnv m0 os0)
    (hW10 : GzwaZlibInvGap prog gEnv m0 os0)
    (Bsetp : FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) gzwriteTU_fn_gzsetparams
      (GzwaPre prog gEnv m0 os0 0 GzwaExtraI32I32) (GzwaPost prog gEnv m0 os0 0 GzwaRetI32))
    (Bputc : FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) gzwriteTU_fn_gzputc
      (GzwaPre prog gEnv m0 os0 0 GzwaExtraI32) (GzwaPost prog gEnv m0 os0 0 GzwaRetI32))
    (hgzprintf : ContractSafe prog gEnv (zlibExt userExt) (ZlibInv prog gEnv m0 os0) userWrite gzprintf_contract) :
    FrozenGzwriteSpecs prog gEnv m0 os0 userWrite userExt :=
  let Wc := gzwwWriteSpec h userExt HZr IR Zc Cc
  frozenGzwriteSpecsR2 h userExt (gzwwInitF I) (gzwwZeroF Zc) CF (gzwwWriteSpecF userExt HPT Wc) hV hVP hCW
    HWr HZr hW10 Zc CcR Wc
    (gzwa_fwrite_if h userExt HWr Wc (gzwaWriteSpecs_write h userExt Wc) (gzwaWriteSpecs_err h userExt Wc))
    (gzwaPutsSpecC h userExt HWr Wc) Bsetp Bputc hgzprintf

end Zlib.Proof.GzwriteApi
