import Zlib.Proof.Gzread.Look.VC.VC9
import Zlib.Proof.Gzread.Look.VC.VC10

/-! # `gz_look`, allocation segment assembled (`Zlib.Proof.GzreadLookVC11`)

`state->in = malloc(state->want); state->out = malloc(state->want << 1); if (in == NULL || out == NULL) {...}`
reduced to field facts at the intermediate memories, the failure branch and the join `J1`. -/

namespace Zlib.Proof
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Gzread Zlib.Proof.GzlibCore
set_option maxRecDepth 200000

theorem mallocPost_rv {m : Mem} {os : OSState} {args : List Val} {rv : Val} {m' : Mem} {os' : OSState}
    (hpo : MallocPost m os args rv m' os') : rv = .null ∨ ∃ b, rv = .ptr b 0 := by
  rcases hpo.2.2 with ⟨hr, _⟩ | ⟨_, bid, _, _, hr, _⟩
  · exact Or.inl hr
  · exact Or.inr ⟨bid, hr⟩

theorem gzLook_allocSeg {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} (h : InitLibzAllProps prog gEnv m0 os0)
    {strict : Bool} {contracts : ContractEnv} {c : CallContract} {K : ContPost} {J1 : SymState → Prop}
    {m : Mem} {os : OSState} {gz : BlockId} {vals : FieldVals} {w : BitVec 32}
    (hc : contracts "malloc" = some c) (hsym : c.sym = "malloc") (hret : c.retTy = .ptr .void)
    (hpt : c.paramTys = [.int .u64]) (hva : c.variadic = false)
    (hpre_c : ∀ m os' n, os' = os → c.pre m os' [.int .u64 n]) (hpost_c : c.post = MallocPost)
    (hsat : StructAt prog.tags m gz 0 gzStateSchema true vals) (hvw : vals "want" = some (.int .u32 w))
    (Hw1 : ∀ rv m' os', MallocPost m os [.int .u64 (BitVec.ofInt 64 (w.toNat : Int))] rv m' os' →
      ∃ gblk', m'.blocks gz = some gblk' ∧ ∃ m'', Sem.writeVal m' gz gzLookOffIn (CTy.int IntKind.u8).ptr rv = some m'')
    (Hrest : ∀ rv1 m1 os1 m2, MallocPost m os [.int .u64 (BitVec.ofInt 64 (w.toNat : Int))] rv1 m1 os1 →
      Sem.writeVal m1 gz gzLookOffIn (CTy.int IntKind.u8).ptr rv1 = some m2 →
      ∃ vals2, StructAt prog.tags m2 gz 0 gzStateSchema true vals2 ∧ vals2 "want" = some (.int .u32 w) ∧
        (∀ rv m' os', MallocPost m2 os1 [.int .u64 (BitVec.ofInt 64 ((w <<< (1 : Nat)).toNat : Int))] rv m' os' →
          ∃ gblk', m'.blocks gz = some gblk' ∧
            ∃ m'', Sem.writeVal m' gz gzLookOffOut (CTy.int IntKind.u8).ptr rv = some m'') ∧
        ∀ rv2 m3 os3 m4, MallocPost m2 os1 [.int .u64 (BitVec.ofInt 64 ((w <<< (1 : Nat)).toNat : Int))] rv2 m3 os3 →
          Sem.writeVal m3 gz gzLookOffOut (CTy.int IntKind.u8).ptr rv2 = some m4 →
          ∃ vals4, StructAt prog.tags m4 gz 0 gzStateSchema true vals4 ∧ vals4 "in" = some rv1 ∧
            vals4 "out" = some rv2 ∧
            ((rv1 = .null ∨ rv2 = .null) →
              vcStmtGen strict prog zlibPointerConfig contracts gEnv (.int .i32) { gzLookBlkK K with normal := J1 }
                { regs := [("strm", .ptr gz (Int64.ofInt ((0 : Int64).toInt + ((136 : Nat) : Int))), gzLookStrmTy),
                    ("state", .ptr gz 0, gzLookStateTy)], stack := [], mem := m4, os := os3 } gzLookAllocFail) ∧
            (rv1 ≠ .null → rv2 ≠ .null →
              J1 { regs := [("strm", .ptr gz (Int64.ofInt ((0 : Int64).toInt + ((136 : Nat) : Int))), gzLookStrmTy),
                    ("state", .ptr gz 0, gzLookStateTy)], stack := [], mem := m4, os := os3 })) :
    vcStmtListGen strict prog zlibPointerConfig contracts gEnv (.int .i32) { gzLookBlkK K with normal := J1 }
      { regs := [("strm", .ptr gz (Int64.ofInt ((0 : Int64).toInt + ((136 : Nat) : Int))), gzLookStrmTy),
          ("state", .ptr gz 0, gzLookStateTy)], stack := [], mem := m, os := os } gzLookAllocList := by
  refine gzLook_malloc_in h hc hsym hret hpt hva (hpre_c _ _ _ rfl) hpost_c hsat hvw Hw1 ?_
  intro rv1 m1 os1 m2 hpo1 hw1
  obtain ⟨vals2, hsat2, hvw2, Hw2, H4⟩ := Hrest rv1 m1 os1 m2 hpo1 hw1
  refine gzLook_malloc_out h hc hsym hret hpt hva (hpre_c _ _ _ hpo1.1) hpost_c hsat2 hvw2 Hw2 ?_
  intro rv2 m3 os3 m4 hpo2 hw2
  obtain ⟨vals4, hsat4, hvin, hvout, HT, HJ⟩ := H4 rv2 m3 os3 m4 hpo2 hw2
  exact gzLook_alloc_test h hsat4 hvin hvout (mallocPost_rv hpo1) (mallocPost_rv hpo2) HT HJ

end Zlib.Proof
