import Zlib.Proof.Infback.Main.Main19

/-!
# `Zlib.Proof.InfbackMain20` — building `IbCtx` at function entry and the entry `IbFrame`
-/

namespace Zlib.Proof.Infback

open C99 Machine C99.Sem C99.Proof VCGen Zlib.Spec Zlib.Infback Zlib.Proof Zlib.Proof.InfbackInit

set_option maxRecDepth 200000

/-- The `IbCtx` of one `inflateBack` call. -/
noncomputable def ibMkCtx {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (v : ClientView) (owned userWrite userIn : BlockSet)
    (userExt : ExtHandler) (m : Mem) (os : OSState)
    (hInv : ZlibInv prog gEnv m0 os0 v owned m os)
    (hsafe : SafeUserCallbacksIn prog.tags m0 v owned userWrite userIn userExt)
    (hdisj_ow : DisjointSets owned userWrite) (hdisj_iw : DisjointSets userIn userWrite)
    (hcell : InCellMeta userExt) (hheap : HeapStable userExt)
    (sb : BlockId) (soff : Int64) (ibw : InflateBackWitness)
    (hhas : ((sb, soff), .inflateBack) ∈ v.streams)
    (hsb_unique : ∀ key k, (key, k) ∈ v.streams → key.1 = sb → key = (sb, soff))
    (hown_st : owned ibw.stBid) (hsb_not_own : ¬ owned sb)
    (hsb_tc : TypedCell prog.tags m (.ptr sb soff) (.structTy "z_stream_s"))
    (hibw : InflateBackInv prog.tags m (.ptr sb soff) ibw)
    (hnowin : ∀ key k, (key, k) ∈ v.streams → key.1 ≠ ibw.winBid)
    (hnext0 : ∀ b, PtrBlock ((readField? prog.tags m (.ptr sb soff) "z_stream_s" "next_in").getD .null) = some b →
      ¬ userWrite b)
    (inSym outSym : String) (inDesc outDesc : Val)
    (hin_nfn : prog.fns inSym = none) (hin_nl : inSym ≠ "LSEEK") (hin_nstd : isStdLibcSym inSym = false)
    (hout_nfn : prog.fns outSym = none) (hout_nl : outSym ≠ "LSEEK")
    (hout_nstd : isStdLibcSym outSym = false)
    (hinDesc_ty : ValScalarTyped (.ptr .void) inDesc) (houtDesc_ty : ValScalarTyped (.ptr .void) outDesc)
    (nb hb lb : BlockId)
    (hstk_abs : m.blocks nb = none ∧ m.blocks hb = none ∧ m.blocks lb = none)
    (hstk_nd : nb ≠ hb ∧ nb ≠ lb ∧ hb ≠ lb) : IbCtx where
  prog := prog
  gEnv := gEnv
  m0 := m0
  os0 := os0
  h := h
  v := v
  owned := owned
  userWrite := userWrite
  userIn := userIn
  userExt := userExt
  mInit := m
  osInit := os
  hInv0 := hInv
  hsafe := hsafe
  hdisj_ow := hdisj_ow
  hdisj_iw := hdisj_iw
  hin_cell := hcell
  hheap := hheap
  sb := sb
  soff := soff
  ibw := ibw
  hhas := hhas
  hsb_unique := hsb_unique
  hown_st := hown_st
  hsb_not_own := hsb_not_own
  hsb_tc := hsb_tc
  hibw0 := hibw
  hno_win_stream := hnowin
  hnext0 := hnext0
  hother := ib_hother h hInv hhas hibw
  inSym := inSym
  outSym := outSym
  inDesc := inDesc
  outDesc := outDesc
  hin_nfn := hin_nfn
  hin_nl := hin_nl
  hin_nstd := hin_nstd
  hout_nfn := hout_nfn
  hout_nl := hout_nl
  hout_nstd := hout_nstd
  hinDesc_ty := hinDesc_ty
  houtDesc_ty := houtDesc_ty
  b_ord := h.inflateBack_statics_prop.choose
  hord_lu := h.inflateBack_statics_prop.choose_spec.choose_spec.1
  inflateFixed := (frozenInftreesSpecs h userExt).inflate_fixed
  inflateTable := infbackInflateTableSpec h userExt
  inflateFast := infbackInflateFastSpec h userExt
  nextBid := nb
  hereBid := hb
  lastBid := lb
  hstk_abs := hstk_abs
  hstk_nd := hstk_nd

/-- The frame at the state after the declarations (only the three stack cells are new). -/
theorem ib_frame_entry {ctx : IbCtx} {R : RegEnv} {s : SymState}
    (hp : IbDeclPost ctx.prog.tags R ctx.mInit ctx.osInit s ctx.nextBid ctx.hereBid ctx.lastBid) :
    IbFrame ctx s.mem ctx.osInit := by
  obtain ⟨_, _, _, hnb, hhb, hlb, hnext, hoth, ⟨bn, hbn, hkn, _⟩, ⟨bh, hbh, hkh, _⟩, ⟨bl, hbl, hkl, _⟩⟩ := hp
  have hlib := ctx.hInv0.toLibGlobalsOk
  have hstk_mem : ∀ b, b ∉ ctx.stkBlks → b ≠ ctx.nextBid ∧ b ≠ ctx.hereBid ∧ b ≠ ctx.lastBid := by
    intro b hb
    simp only [IbCtx.stkBlks, List.mem_cons, List.not_mem_nil, or_false, not_or] at hb
    exact ⟨hb.2.2, hb.2.1, hb.1⟩
  have hsome_ne : ∀ b, (ctx.mInit.blocks b).isSome = true → b ∉ ctx.stkBlks :=
    fun b hb => IbFrame.not_stk_of_init_some hb
  have heq : ∀ b, (ctx.mInit.blocks b).isSome = true → s.mem.blocks b = ctx.mInit.blocks b := by
    intro b hb
    obtain ⟨h1, h2, h3⟩ := hstk_mem b (hsome_ne b hb)
    exact hoth b h1 h2 h3
  have hfp : FramePreserved ctx.mInit s.mem (fun b => b ∈ ctx.stkBlks) :=
    ⟨fun b hb hna => heq b hb, fun b blk hn hs hna => by
      obtain ⟨h1, h2, h3⟩ := hstk_mem b hna
      rw [hoth b h1 h2 h3, hn] at hs; cases hs⟩
  obtain ⟨eblk, heb, hesz, heal, hep, hek⟩ := hlib.2.2.errnoValid
  have he_some : (ctx.mInit.blocks ctx.osInit.errnoBlk).isSome = true := by simp [heb]
  have hlib' : LibGlobalsOk ctx.prog ctx.gEnv ctx.m0 ctx.os0 s.mem ctx.osInit :=
    hlib.of_framePreserved hfp (fun b hm0 hne hmem => by
        have hb := hlib.2.2.roGlobals b hm0 hne
        have : (ctx.mInit.blocks b).isSome = true := by rw [hb]; exact hm0
        exact hsome_ne b this hmem) rfl
      ⟨eblk, (heq _ he_some).trans heb, hesz, heal, hep, hek⟩
  have hmeta : ∀ x, (ctx.mInit.blocks x).isSome = true → PreservesBlockMeta ctx.mInit s.mem x :=
    fun x hx blk hb => ⟨blk, (heq x hx).trans hb, rfl, rfl, rfl, rfl, rfl⟩
  rcases ctx.hsb_tc with ⟨_, _, sblk, hinj, hsb0, _⟩; cases hinj
  obtain ⟨stblk, hstb0, _⟩ := ctx.hibw0.1
  rcases ctx.hibw0.2.2.2.2.2.1 with ⟨_, _, wblk, hinj_w, hwb0, _⟩; cases hinj_w
  refine ⟨hlib', Nat.le_trans hnb (by rw [hnext]; exact Nat.le_succ_of_le (Nat.le_of_lt (Nat.lt_trans hhb hlb))), rfl, rfl, id, fun b hb _ _ _ _ => heq b hb,
    hmeta _ (by simp [hsb0]), hmeta _ (by simp [hwb0]), hmeta _ (by simp [hstb0]), ?_, ?_⟩
  · intro b blk hn hs hnstk
    obtain ⟨h1, h2, h3⟩ := hstk_mem b hnstk
    rw [hoth b h1 h2 h3, hn] at hs; cases hs
  · intro b hb
    simp only [IbCtx.stkBlks, List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl | rfl
    · exact ⟨bl, hbl, hkl⟩
    · exact ⟨bh, hbh, hkh⟩
    · exact ⟨bn, hbn, hkn⟩

end Zlib.Proof.Infback
