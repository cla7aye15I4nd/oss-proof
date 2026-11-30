import Zlib.Proof.Deflate.Api.Bound1

/-!
# `deflateBound_z`, switch segment (`Zlib.Proof.DeflateApiBound2`)

Proves `BzSwitchSeg` from the tail segment `BzTailSeg` and the `gzhead` block segment `BzGzSeg`.
-/

namespace Zlib.Proof.DeflateApi

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Deflate Zlib.Proof

set_option maxRecDepth 200000
set_option maxHeartbeats 800000

/-- Register file of `deflateBound_z` once `s` is set, with `wraplen = W`. -/
def bzRegsW (W fl stl sl : BitVec IntKind.u64.bits) (stBid sb : BlockId) (soff : Int64) : RegEnv :=
  [("bound", .undef, .typedef "z_size_t" (.int .u64)),
   ("wraplen", .int .u64 W, .typedef "z_size_t" (.int .u64)),
   ("storelen", .int .u64 stl, .typedef "z_size_t" (.int .u64)),
   ("fixedlen", .int .u64 fl, .typedef "z_size_t" (.int .u64)),
   ("s", .ptr stBid 0, .ptr (.typedef "deflate_state" (.structTy "internal_state"))),
   ("sourceLen", .int .u64 sl, .typedef "z_size_t" (.int .u64)),
   ("strm", .ptr sb soff, .typedef "z_streamp" (.ptr (.typedef "z_stream" (.structTy "z_stream_s"))))]

/-- Tail segment: the final `if` and bound arithmetic after the `switch`. -/
def BzTailSeg {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler) : Prop :=
  ∀ (K : ContPost) (mc : Mem) (os : OSState) (sb : BlockId) (soff : Int64) (dw : DeflateWitness)
    (fl stl sl W : BitVec IntKind.u64.bits),
    DeflateStateInv prog.tags gEnv mc (.ptr sb soff) dw →
    (∀ r : BitVec IntKind.u64.bits, K.onReturn (.int .u64 r) mc os) →
    vcStmtListGen true prog zlibPointerConfig (chkSpecs h userExt).toContracts gEnv
      (.typedef "z_size_t" (.int .u64)) K
      { regs := bzRegsW W fl stl sl dw.stBid sb soff, stack := [], mem := mc, os := os }
      (bzTailHd :: bzTailRest)

/-- `gzhead` block segment (extra / name scan / comment scan / hcrc). -/
def BzGzSeg {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler) : Prop :=
  ∀ (k : ContPost) (mc : Mem) (os : OSState) (sb : BlockId) (soff : Int64) (dw : DeflateWitness) (hd : Val)
    (fl stl sl W0 : BitVec IntKind.u64.bits),
    DeflateStateInv prog.tags gEnv mc (.ptr sb soff) dw →
    readField? prog.tags mc (.ptr dw.stBid 0) "internal_state" "gzhead" = some hd →
    hd ≠ .null → BoundHeadOk prog.tags mc hd →
    (∀ W : BitVec IntKind.u64.bits,
      k.normal { regs := bzRegsW W fl stl sl dw.stBid sb soff, stack := [], mem := mc, os := os }) →
    vcStmtGen true prog zlibPointerConfig (chkSpecs h userExt).toContracts gEnv
      (.typedef "z_size_t" (.int .u64)) k
      { regs := bzRegsW W0 fl stl sl dw.stBid sb soff, stack := [], mem := mc, os := os } bzGzBlock

set_option hygiene false in
macro "bz_sw_fin" : tactic => `(tactic| (
  iterate 5 (all_goals (try bz_rd); all_goals (try vc_conj); all_goals (try dapi_steps); all_goals (try vc_br))
  all_goals (try exact htail _ mc os sb soff dw fl stl sl _ hdw hret)))

set_option hygiene false in
macro "bz_gz_case" : tactic => `(tactic| (
  rcases hhd with rfl | hhp
  · bz_sw_fin
  · obtain ⟨hb, hoff, hblk, hpt, _⟩ := hhp.1
    subst hpt
    vc_conj
    bz_rd
    dapi_steps
    try vc_br
    all_goals (exact hgzs _ mc os sb soff dw _ fl stl sl _ hdw hgz_rf (by intro hc; cases hc) (Or.inr hhp) (fun W => by dsimp only [bzRegsW]; dapi_steps; exact htail _ mc os sb soff dw fl stl sl _ hdw hret))))

set_option maxHeartbeats 4000000 in
theorem bzSwitchSeg_of {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (htail : BzTailSeg h userExt) (hgzs : BzGzSeg h userExt) : BzSwitchSeg h userExt := by
  intro K mc os sb soff dw hd fl stl sl hdw hgz_rf hhd hret
  have hok_d := internalStateLayoutOK_of_init h
  rw [show bzTailAnn = bzTailHd :: bzTailRest from rfl, vcStmtListGen_cons_mk]
  dsimp only [bzSwitchAnn, bzSwScrut, bzSwItems, bzSwitchC, bzSwPreC, bzSwPostC, bzGzCondC, bzBodyList,
    deflateTU_fn_deflateBound_z, bzCfg, annotateCStmtAux, annotateCStmtListAux, List.cons_append,
    List.nil_append]
  rcases hdw.1 with ⟨_, _, _, _, _, _, _, _, _, ⟨wrap, r_wrap, hwlo, hwhi⟩, _, _,
    ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
      ⟨_, _, _, _, ss, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, r_ss, _⟩⟩, _⟩
  have hss_rf := (InflateAux.readField?_u32_of_readNatField?_schema hok_d rfl (by deflate_schema_field_tac) rfl r_ss).2
  have hwrap_rf := readField?_i32_of_readIntField?_is hok_d (by deflate_schema_field_tac) rfl r_wrap
  have hw5 : wrap = -2 ∨ wrap = -1 ∨ wrap = 0 ∨ wrap = 1 ∨ wrap = 2 := by omega
  have hwt : (BitVec.ofInt IntKind.i32.bits wrap).toInt = wrap := by
    rw [BitVec.toInt_ofInt]; dsimp only [IntKind.bits]; exact Int.bmod_eq_of_le (by omega) (by omega)
  dapi_steps
  refine vcExprR_arrow_readField?_schema hok_d rfl (by decide) (by decide) rfl rfl rfl
    (by deflate_schema_field_tac) (by decide) hwrap_rf ?_
  dapi_steps
  simp only [hwt]
  rcases hw5 with rfl | rfl | rfl | rfl | rfl
  all_goals (dapi_steps; try vc_br)
  all_goals (try vc_conj)
  all_goals (try dapi_steps)
  all_goals (refine vcExprR_arrow_readField?_schema hok_d rfl (by decide) (by decide) rfl rfl rfl (by deflate_schema_field_tac) (by decide) hwrap_rf ?_)
  all_goals (dapi_steps; try vc_conj; try dapi_steps)
  all_goals (refine ⟨_, _, rfl, ?_⟩)
  all_goals (refine vcSwitchCont_of_eq rfl rfl ?_)
  all_goals dapi_steps
  · bz_gz_case
  · bz_sw_fin
  · bz_sw_fin
  · bz_sw_fin
  · bz_gz_case

end Zlib.Proof.DeflateApi
