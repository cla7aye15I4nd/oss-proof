import Zlib.Proof.Inflate.Main.CtxMk
import Zlib.Proof.Deflate.Api.Bound5

/-!
# `Zlib.Proof.InflateMainCtxState` — `IfCtx` field group: the state block (`IfStateAt`)

`ifcSfOf ctx m`: the flat field values read from `state` at `m`; `ifc_stateAt`: `IfStateAt ctx m
(ifcSfOf ctx m)` whenever `InflateStateInv` holds at `m` (every scalar field of the table is
readable: `ifc_rf_ex`).
-/

namespace Zlib.Proof.InflateMain

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Inflate Zlib.Proof Zlib.Proof.InfbackInit

private theorem ifc_rf_of_rn {tags : TypeEnv} {m : Mem} {p : Val} {t f : String} {n : Nat}
    (h : readNatField? tags m p t f = some n) : ∃ v, readField? tags m p t f = some v := by
  unfold readNatField? at h
  cases hv : readField? tags m p t f with
  | none => rw [hv] at h; simp at h
  | some v => exact ⟨v, rfl⟩

private theorem ifc_rf_of_ri {tags : TypeEnv} {m : Mem} {p : Val} {t f : String} {n : Int}
    (h : readIntField? tags m p t f = some n) : ∃ v, readField? tags m p t f = some v := by
  unfold readIntField? at h
  cases hv : readField? tags m p t f with
  | none => rw [hv] at h; simp at h
  | some v => exact ⟨v, rfl⟩

/-- Names of the scalar fields of `ifFieldTable`. -/
def ifcFldNames : List String :=
  ["strm", "mode", "last", "wrap", "reqwrap", "havedict", "flags", "dmax", "check", "total", "head", "reqbits", "wbits", "wsize", "whave", "wnext", "window", "hold", "bits", "length", "offset", "extra", "lencode", "distcode", "lenbits", "distbits", "ncode", "nlen", "ndist", "have", "next", "sane", "back", "was"]

theorem ifc_rf_ex {tags : TypeEnv} {gEnv : Env} {m : Mem} {p : Val} {iw : InflateWitness}
    (h : InflateStateInv tags gEnv m p iw) :
    ∀ f ∈ ifcFldNames, ∃ v, readField? tags m (.ptr iw.stBid 0) "inflate_state" f = some v := by
  rcases h with ⟨_, _, _, _, _, _, hstrm, ⟨_, hmode, _⟩, ⟨_, hlast⟩, ⟨_, hwrap, _⟩, ⟨_, hreqw, _⟩,
    ⟨_, hhd⟩, ⟨_, hfl⟩, ⟨_, hdm⟩, ⟨_, hck⟩, ⟨_, htot⟩, ⟨_, hhead, _⟩,
    ⟨_, _, _, _, _, _, _, _, hrb, hwb, hws, hwh, hwn, _, _, _, _, _, _, _, _, hmatch⟩,
    ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, hho, hbi, _, hlen, hoff, hex, hlb, hdb, hnc, hnl, hnd,
      hhv, hsn, _, hbk, _, _, hwas⟩,
    ⟨_, _, hnext⟩, ⟨_, _, hlc, hdc, _⟩, _⟩
  have hwin : ∃ v, readField? tags m (.ptr iw.stBid 0) "inflate_state" "window" = some v := by
    cases hw : iw.win? with
    | none => rw [hw] at hmatch; exact ⟨_, hmatch.1⟩
    | some wb => rw [hw] at hmatch; exact ⟨_, hmatch.2.2.1⟩
  intro f hf
  simp only [ifcFldNames, List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨_, hstrm⟩
  · exact ifc_rf_of_rn hmode
  · exact ifc_rf_of_ri hlast
  · exact ifc_rf_of_ri hwrap
  · exact ifc_rf_of_ri hreqw
  · exact ifc_rf_of_ri hhd
  · exact ifc_rf_of_ri hfl
  · exact ifc_rf_of_rn hdm
  · exact ifc_rf_of_rn hck
  · exact ifc_rf_of_rn htot
  · exact ⟨_, hhead⟩
  · exact ifc_rf_of_rn hrb
  · exact ifc_rf_of_rn hwb
  · exact ifc_rf_of_rn hws
  · exact ifc_rf_of_rn hwh
  · exact ifc_rf_of_rn hwn
  · exact hwin
  · exact ifc_rf_of_rn hho
  · exact ifc_rf_of_rn hbi
  · exact ifc_rf_of_rn hlen
  · exact ifc_rf_of_rn hoff
  · exact ifc_rf_of_rn hex
  · exact ⟨_, hlc⟩
  · exact ⟨_, hdc⟩
  · exact ifc_rf_of_rn hlb
  · exact ifc_rf_of_rn hdb
  · exact ifc_rf_of_rn hnc
  · exact ifc_rf_of_rn hnl
  · exact ifc_rf_of_rn hnd
  · exact ifc_rf_of_rn hhv
  · exact ⟨_, hnext⟩
  · exact ifc_rf_of_ri hsn
  · exact ifc_rf_of_ri hbk
  · exact ifc_rf_of_rn hwas

theorem ifc_rv_conv {tags : TypeEnv} {m : Mem} {b : BlockId} {off : Int64} {ty ty' : CTy}
    (hu : ty.unqual = ty'.unqual) (h : ∃ v, Sem.readVal tags m b off ty = some v) :
    ∃ v, Sem.readVal tags m b off ty' = some v := by
  obtain ⟨v, hv⟩ := h
  refine ⟨v, ?_⟩
  rw [← hv]
  unfold Sem.readVal
  rw [hu]

noncomputable def ifcI (tags : TypeEnv) (m : Mem) (b : BlockId) (off : Nat) (k : IntKind) : BitVec k.bits :=
  if h : ∃ bv, Sem.readVal tags m b (Int64.ofNat off) (.int k) = some (.int k bv) then Classical.choose h
  else 0

noncomputable def ifcP (tags : TypeEnv) (m : Mem) (b : BlockId) (off : Nat) (ty : CTy) : Val :=
  (Sem.readVal tags m b (Int64.ofNat off) ty).getD .undef

theorem ifcI_spec {tags : TypeEnv} {m : Mem} {b : BlockId} {off : Nat} {k : IntKind}
    (h : ∃ v, Sem.readVal tags m b (Int64.ofNat off) (.int k) = some v) :
    Sem.readVal tags m b (Int64.ofNat off) (.int k) = some (.int k (ifcI tags m b off k)) := by
  obtain ⟨v, hv⟩ := h
  obtain ⟨bv, rfl⟩ := Zlib.Proof.DeflateApi.readVal_int_shape hv
  have h' : ∃ bv, Sem.readVal tags m b (Int64.ofNat off) (.int k) = some (.int k bv) := ⟨bv, hv⟩
  unfold ifcI
  split
  · rename_i hc; exact Classical.choose_spec hc
  · rename_i hc; exact absurd h' hc

theorem ifcP_spec {tags : TypeEnv} {m : Mem} {b : BlockId} {off : Nat} {ty : CTy}
    (h : ∃ v, Sem.readVal tags m b (Int64.ofNat off) ty = some v) :
    Sem.readVal tags m b (Int64.ofNat off) ty = some (ifcP tags m b off ty) := by
  obtain ⟨v, hv⟩ := h
  unfold ifcP
  rw [hv]
  rfl

/-- Flat field values of `state` at `m`. -/
noncomputable def ifcSfOf (ctx : IfCtx) (m : Mem) : IfFields where
  strm := ifcP ctx.prog.tags m ctx.iw.stBid 0 (strmParamTy)
  mode := ifcI ctx.prog.tags m ctx.iw.stBid 8 .u32
  last := ifcI ctx.prog.tags m ctx.iw.stBid 12 .i32
  wrap := ifcI ctx.prog.tags m ctx.iw.stBid 16 .i32
  reqwrap := ifcI ctx.prog.tags m ctx.iw.stBid 20 .i32
  havedict := ifcI ctx.prog.tags m ctx.iw.stBid 24 .i32
  flags := ifcI ctx.prog.tags m ctx.iw.stBid 28 .i32
  dmax := ifcI ctx.prog.tags m ctx.iw.stBid 32 .u32
  check := ifcI ctx.prog.tags m ctx.iw.stBid 40 .u64
  total := ifcI ctx.prog.tags m ctx.iw.stBid 48 .u64
  head := ifcP ctx.prog.tags m ctx.iw.stBid 56 (.ptr (.typedef "gz_header" (.structTy "gz_header_s")))
  reqbits := ifcI ctx.prog.tags m ctx.iw.stBid 64 .u32
  wbits := ifcI ctx.prog.tags m ctx.iw.stBid 68 .u32
  wsize := ifcI ctx.prog.tags m ctx.iw.stBid 72 .u32
  whave := ifcI ctx.prog.tags m ctx.iw.stBid 76 .u32
  wnext := ifcI ctx.prog.tags m ctx.iw.stBid 80 .u32
  window := ifcP ctx.prog.tags m ctx.iw.stBid 88 (.ptr (.int .u8))
  shold := ifcI ctx.prog.tags m ctx.iw.stBid 96 .u64
  sbits := ifcI ctx.prog.tags m ctx.iw.stBid 104 .u32
  length := ifcI ctx.prog.tags m ctx.iw.stBid 108 .u32
  offset := ifcI ctx.prog.tags m ctx.iw.stBid 112 .u32
  extra := ifcI ctx.prog.tags m ctx.iw.stBid 116 .u32
  lencode := ifcP ctx.prog.tags m ctx.iw.stBid 120 (.ptr codeConstTy)
  distcode := ifcP ctx.prog.tags m ctx.iw.stBid 128 (.ptr codeConstTy)
  lenbits := ifcI ctx.prog.tags m ctx.iw.stBid 136 .u32
  distbits := ifcI ctx.prog.tags m ctx.iw.stBid 140 .u32
  ncode := ifcI ctx.prog.tags m ctx.iw.stBid 144 .u32
  nlen := ifcI ctx.prog.tags m ctx.iw.stBid 148 .u32
  ndist := ifcI ctx.prog.tags m ctx.iw.stBid 152 .u32
  shave := ifcI ctx.prog.tags m ctx.iw.stBid 156 .u32
  snext := ifcP ctx.prog.tags m ctx.iw.stBid 160 (.ptr codeCTy)
  sane := ifcI ctx.prog.tags m ctx.iw.stBid 8312 .i32
  back := ifcI ctx.prog.tags m ctx.iw.stBid 8316 .i32
  was := ifcI ctx.prog.tags m ctx.iw.stBid 8320 .u32

theorem ifc_stateAt {ctx : IfCtx} {m : Mem}
    (hinv : InflateStateInv ctx.prog.tags ctx.gEnv m ctx.strm ctx.iw) :
    IfStateAt ctx m (ifcSfOf ctx m) := by
  have hrf := ifc_rf_ex hinv
  have G : ∀ f ∈ ifcFldNames, ∃ v, readField? ctx.prog.tags m ctx.st "inflate_state" f = some v := hrf
  intro e he
  simp only [ifFieldTable, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ifcP_spec (by have h := G "strm" (by decide); rw [readField?_state_eq (ctx := ctx) (fld := "strm")] at h; exact ifc_rv_conv rfl h)
  · exact ifcI_spec (by have h := G "mode" (by decide); rw [readField?_state_eq (ctx := ctx) (fld := "mode")] at h; exact ifc_rv_conv rfl h)
  · exact ifcI_spec (by have h := G "last" (by decide); rw [readField?_state_eq (ctx := ctx) (fld := "last")] at h; exact ifc_rv_conv rfl h)
  · exact ifcI_spec (by have h := G "wrap" (by decide); rw [readField?_state_eq (ctx := ctx) (fld := "wrap")] at h; exact ifc_rv_conv rfl h)
  · exact ifcI_spec (by have h := G "reqwrap" (by decide); rw [readField?_state_eq (ctx := ctx) (fld := "reqwrap")] at h; exact ifc_rv_conv rfl h)
  · exact ifcI_spec (by have h := G "havedict" (by decide); rw [readField?_state_eq (ctx := ctx) (fld := "havedict")] at h; exact ifc_rv_conv rfl h)
  · exact ifcI_spec (by have h := G "flags" (by decide); rw [readField?_state_eq (ctx := ctx) (fld := "flags")] at h; exact ifc_rv_conv rfl h)
  · exact ifcI_spec (by have h := G "dmax" (by decide); rw [readField?_state_eq (ctx := ctx) (fld := "dmax")] at h; exact ifc_rv_conv rfl h)
  · exact ifcI_spec (by have h := G "check" (by decide); rw [readField?_state_eq (ctx := ctx) (fld := "check")] at h; exact ifc_rv_conv rfl h)
  · exact ifcI_spec (by have h := G "total" (by decide); rw [readField?_state_eq (ctx := ctx) (fld := "total")] at h; exact ifc_rv_conv rfl h)
  · exact ifcP_spec (by have h := G "head" (by decide); rw [readField?_state_eq (ctx := ctx) (fld := "head")] at h; exact ifc_rv_conv rfl h)
  · exact ifcI_spec (by have h := G "reqbits" (by decide); rw [readField?_state_eq (ctx := ctx) (fld := "reqbits")] at h; exact ifc_rv_conv rfl h)
  · exact ifcI_spec (by have h := G "wbits" (by decide); rw [readField?_state_eq (ctx := ctx) (fld := "wbits")] at h; exact ifc_rv_conv rfl h)
  · exact ifcI_spec (by have h := G "wsize" (by decide); rw [readField?_state_eq (ctx := ctx) (fld := "wsize")] at h; exact ifc_rv_conv rfl h)
  · exact ifcI_spec (by have h := G "whave" (by decide); rw [readField?_state_eq (ctx := ctx) (fld := "whave")] at h; exact ifc_rv_conv rfl h)
  · exact ifcI_spec (by have h := G "wnext" (by decide); rw [readField?_state_eq (ctx := ctx) (fld := "wnext")] at h; exact ifc_rv_conv rfl h)
  · exact ifcP_spec (by have h := G "window" (by decide); rw [readField?_state_eq (ctx := ctx) (fld := "window")] at h; exact ifc_rv_conv rfl h)
  · exact ifcI_spec (by have h := G "hold" (by decide); rw [readField?_state_eq (ctx := ctx) (fld := "hold")] at h; exact ifc_rv_conv rfl h)
  · exact ifcI_spec (by have h := G "bits" (by decide); rw [readField?_state_eq (ctx := ctx) (fld := "bits")] at h; exact ifc_rv_conv rfl h)
  · exact ifcI_spec (by have h := G "length" (by decide); rw [readField?_state_eq (ctx := ctx) (fld := "length")] at h; exact ifc_rv_conv rfl h)
  · exact ifcI_spec (by have h := G "offset" (by decide); rw [readField?_state_eq (ctx := ctx) (fld := "offset")] at h; exact ifc_rv_conv rfl h)
  · exact ifcI_spec (by have h := G "extra" (by decide); rw [readField?_state_eq (ctx := ctx) (fld := "extra")] at h; exact ifc_rv_conv rfl h)
  · exact ifcP_spec (by have h := G "lencode" (by decide); rw [readField?_state_eq (ctx := ctx) (fld := "lencode")] at h; exact ifc_rv_conv rfl h)
  · exact ifcP_spec (by have h := G "distcode" (by decide); rw [readField?_state_eq (ctx := ctx) (fld := "distcode")] at h; exact ifc_rv_conv rfl h)
  · exact ifcI_spec (by have h := G "lenbits" (by decide); rw [readField?_state_eq (ctx := ctx) (fld := "lenbits")] at h; exact ifc_rv_conv rfl h)
  · exact ifcI_spec (by have h := G "distbits" (by decide); rw [readField?_state_eq (ctx := ctx) (fld := "distbits")] at h; exact ifc_rv_conv rfl h)
  · exact ifcI_spec (by have h := G "ncode" (by decide); rw [readField?_state_eq (ctx := ctx) (fld := "ncode")] at h; exact ifc_rv_conv rfl h)
  · exact ifcI_spec (by have h := G "nlen" (by decide); rw [readField?_state_eq (ctx := ctx) (fld := "nlen")] at h; exact ifc_rv_conv rfl h)
  · exact ifcI_spec (by have h := G "ndist" (by decide); rw [readField?_state_eq (ctx := ctx) (fld := "ndist")] at h; exact ifc_rv_conv rfl h)
  · exact ifcI_spec (by have h := G "have" (by decide); rw [readField?_state_eq (ctx := ctx) (fld := "have")] at h; exact ifc_rv_conv rfl h)
  · exact ifcP_spec (by have h := G "next" (by decide); rw [readField?_state_eq (ctx := ctx) (fld := "next")] at h; exact ifc_rv_conv rfl h)
  · exact ifcI_spec (by have h := G "sane" (by decide); rw [readField?_state_eq (ctx := ctx) (fld := "sane")] at h; exact ifc_rv_conv rfl h)
  · exact ifcI_spec (by have h := G "back" (by decide); rw [readField?_state_eq (ctx := ctx) (fld := "back")] at h; exact ifc_rv_conv rfl h)
  · exact ifcI_spec (by have h := G "was" (by decide); rw [readField?_state_eq (ctx := ctx) (fld := "was")] at h; exact ifc_rv_conv rfl h)

end Zlib.Proof.InflateMain
