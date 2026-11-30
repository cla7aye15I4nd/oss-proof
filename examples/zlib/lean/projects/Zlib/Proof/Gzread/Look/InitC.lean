import Zlib.Proof.Gzread.Look.AllocC
import Zlib.Proof.Gzread.Look.VC.VC29
import Zlib.Proof.Gzread.Look.StoresM

/-! # `gz_look`, `size = 0`: the initialisation block assembled (`Zlib.Proof.GzreadLookInitC`)

Allocation segment (closed up to its failure branch), `state->size = state->want`, the five `strm`
stores and the `inflateInit2` call; left: the failure branch, the `inflateInit2` contract obligation
`GzLookInit2Obl`, and the code after the block (`HM`). -/

namespace Zlib.Proof
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Gzread Zlib.Proof.GzlibCore
set_option maxRecDepth 200000

/-- The `inflateInit2` call obligation at the memory after the `strm` stores. -/
def GzLookInit2Obl (prog : Prog) (gEnv : Env) (strict : Bool) (contracts : ContractEnv) (c : CallContract)
    (K : ContPost) (m : Mem) (os : OSState) (gz : BlockId) : Prop :=
  ∀ (hsz : gzLookVerStr.utf8ByteSize + 1 < ptrDiffLimit) (vb : BlockId) (hle : m.nextBlock ≤ vb) (base : UInt64),
    c.pre (allocAt m vb hle (gzLookVerStr.utf8ByteSize + 1) 1 .ro .global base
        (fun i => .byte ((gzLookVerStr.toUTF8[i]?).getD 0)) hsz (by decide) (Nat.mod_one _)) os
      [.ptr gz (Int64.ofInt (Int64.toInt 0 + ((136 : Nat) : Int))),
        .int .i32 (BitVec.ofInt IntKind.i32.bits 15 + BitVec.ofInt IntKind.i32.bits 16), .ptr vb 0,
        .int .i32 (BitVec.ofInt IntKind.i32.bits ((BitVec.ofNat IntKind.u64.bits
          (sizeofTy prog.tags (CTy.typedef "z_stream" (CTy.structTy "z_stream_s")))).toNat : Int))] ∧
    ∀ rv m' os', c.post (allocAt m vb hle (gzLookVerStr.utf8ByteSize + 1) 1 .ro .global base
        (fun i => .byte ((gzLookVerStr.toUTF8[i]?).getD 0)) hsz (by decide) (Nat.mod_one _)) os
      [.ptr gz (Int64.ofInt (Int64.toInt 0 + ((136 : Nat) : Int))),
        .int .i32 (BitVec.ofInt IntKind.i32.bits 15 + BitVec.ofInt IntKind.i32.bits 16), .ptr vb 0,
        .int .i32 (BitVec.ofInt IntKind.i32.bits ((BitVec.ofNat IntKind.u64.bits
          (sizeofTy prog.tags (CTy.typedef "z_stream" (CTy.structTy "z_stream_s")))).toNat : Int))] rv m' os' →
      ∃ r : BitVec 32, rv = .int .i32 r ∧
        (r.toInt ≠ 0 → vcStmtGen strict prog zlibPointerConfig contracts gEnv (.int .i32) K
          { regs := [("strm", .ptr gz (Int64.ofInt ((0 : Int64).toInt + ((136 : Nat) : Int))), gzLookStrmTy),
              ("state", .ptr gz 0, gzLookStateTy)], stack := [], mem := m', os := os' } gzLookInitFail) ∧
        (r.toInt = 0 → K.normal
          { regs := [("strm", .ptr gz (Int64.ofInt ((0 : Int64).toInt + ((136 : Nat) : Int))), gzLookStrmTy),
              ("state", .ptr gz 0, gzLookStateTy)], stack := [], mem := m', os := os' })

/-- Join after the allocation segment. -/
def gzLookJ1 (tags : TypeEnv) (m : Mem) (os : OSState) (gz : BlockId) (vals : FieldVals) (w : BitVec 32)
    (s : SymState) : Prop :=
  ∃ rv1 rv2 m4 os4, s = { regs := [("strm", .ptr gz (Int64.ofInt ((0 : Int64).toInt + ((136 : Nat) : Int))),
      gzLookStrmTy), ("state", .ptr gz 0, gzLookStateTy)], stack := [], mem := m4, os := os4 } ∧
    GzLookAfterAlloc tags m os gz vals w rv1 rv2 m4 os4 ∧ rv1 ≠ .null ∧ rv2 ≠ .null

theorem gzLook_initBlock_C {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} (h : InitLibzAllProps prog gEnv m0 os0)
    {strict : Bool} {contracts : ContractEnv} {cm ci : CallContract} {K : ContPost}
    {m : Mem} {os : OSState} {gz : BlockId} {vals : FieldVals} {w : BitVec 32}
    (hcm : contracts "malloc" = some cm) (hsymm : cm.sym = "malloc") (hretm : cm.retTy = .ptr .void)
    (hptm : cm.paramTys = [.int .u64]) (hvam : cm.variadic = false)
    (hprem : ∀ m os' n, os' = os → cm.pre m os' [.int .u64 n]) (hpostm : cm.post = MallocPost)
    (hci : contracts "inflateInit2_" = some ci) (hsymi : ci.sym = "inflateInit2_") (hreti : ci.retTy = .int .i32)
    (hpti : ci.paramTys = Zlib.Inflate.inflateTU_fn_inflateInit2_.params.map (·.ty)) (hvai : ci.variadic = false)
    (hsat : StructAt prog.tags m gz 0 gzStateSchema true vals) (hvw : vals "want" = some (.int .u32 w))
    (HT : ∀ rv1 rv2 m4 os4, GzLookAfterAlloc prog.tags m os gz vals w rv1 rv2 m4 os4 → (rv1 = .null ∨ rv2 = .null) →
      vcStmtGen strict prog zlibPointerConfig contracts gEnv (.int .i32)
        { gzLookBlkK K with normal := gzLookJ1 prog.tags m os gz vals w }
        { regs := [("strm", .ptr gz (Int64.ofInt ((0 : Int64).toInt + ((136 : Nat) : Int))), gzLookStrmTy),
            ("state", .ptr gz 0, gzLookStateTy)], stack := [], mem := m4, os := os4 } gzLookAllocFail)
    (HI : ∀ rv1 rv2 m4 os4, GzLookAfterAlloc prog.tags m os gz vals w rv1 rv2 m4 os4 → rv1 ≠ .null → rv2 ≠ .null →
      ∀ m5, StructAt prog.tags m5 gz 136 zStreamSchema true (gzLookStrmVals FieldVals.empty) →
      GzLookAfterStores prog.tags m4 gz ((vals.set "in" rv1).set "out" rv2) w m5 →
      GzLookInit2Obl prog gEnv strict contracts ci (gzLookBlkK K) m5 os4 gz) :
    vcStmtGen strict prog zlibPointerConfig contracts gEnv (.int .i32) K
      { regs := [("strm", .ptr gz (Int64.ofInt ((0 : Int64).toInt + ((136 : Nat) : Int))), gzLookStrmTy),
          ("state", .ptr gz 0, gzLookStateTy)], stack := [], mem := m, os := os } gzLookInitBlock := by
  refine gzLook_initBlock rfl rfl (gzLookJ1 prog.tags m os gz vals w)
    (gzLook_allocSeg_closed h hcm hsymm hretm hptm hvam hprem hpostm hsat hvw HT
      (fun rv1 rv2 m4 os4 hA h1 h2 => ⟨rv1, rv2, m4, os4, rfl, hA, h1, h2⟩)) ?_
  rintro s' ⟨rv1, rv2, m4, os4, rfl, hA, h1, h2⟩
  have hs4 := hA.2.2.1
  refine gzLook_setSize h hs4 ((FieldVals.set_ne _ _ (by decide)).trans ((FieldVals.set_ne _ _ (by decide)).trans hvw))
    (fun m' hs' hr' => ?_)
  refine gzLook_strmStoresM h (zvals := FieldVals.empty) (gzStrm_structAt h hs') (fun m5 hz5 hr5 => ?_)
  exact gzLook_inflateInit2 h hci hsymi hreti hpti hvai (HI rv1 rv2 m4 os4 hA h1 h2 m5 hz5 ⟨m', hs', hr', hr5, hz5⟩)

end Zlib.Proof
