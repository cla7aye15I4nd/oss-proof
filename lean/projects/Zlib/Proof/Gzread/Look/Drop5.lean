import Zlib.Proof.Gzread.Look.VC.VC24
import Zlib.Proof.Gzread.Look.VC.VC19

/-! # `gz_look`, after the main `gz_avail`: the magic-header test with its `inflateReset` branch,
and the raw-copy continuation (`Zlib.Proof.GzreadLookDrop5`) -/

namespace Zlib.Proof
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Gzread Zlib.Proof.GzlibCore
set_option maxRecDepth 200000

/-- The magic-header condition on the four looked-at bytes. -/
abbrev gzLookMagicCond (a : Nat) (bs : Fin 4 → BitVec 8) : Prop :=
  (decide (3 < a) && Sem.cmpOrd .eq ((bs 0).toNat : Int) 31 && Sem.cmpOrd .eq ((bs 1).toNat : Int) 139 &&
    Sem.cmpOrd .eq ((bs 2).toNat : Int) 8) = true ∧ Sem.cmpOrd .lt ((bs 3).toNat : Int) 32 = true

theorem gzLook_drop5 {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} (h : InitLibzAllProps prog gEnv m0 os0)
    {strict : Bool} {contracts : ContractEnv} {c : CallContract} {K : ContPost} {gz : BlockId} {mm : Mem} {osm : OSState}
    {a : Nat} {ib : BlockId} {io : Int64} {blk : Block} {bs : Fin 4 → BitVec 8}
    (hc : contracts "inflateReset" = some c) (hsym : c.sym = "inflateReset") (hret : c.retTy = .int .i32)
    (hpt : c.paramTys = Zlib.Inflate.inflateTU_fn_inflateReset.params.map (·.ty)) (hva : c.variadic = false)
    (hav : readField? prog.tags mm (.ptr gz (Int64.ofInt ((0 : Int64).toInt + ((136 : Nat) : Int)))) "z_stream_s"
      "avail_in" = some (.int .u32 (BitVec.ofNat 32 a))) (ha : a < 2 ^ 32)
    (hni : readField? prog.tags mm (.ptr gz (Int64.ofInt ((0 : Int64).toInt + ((136 : Nat) : Int)))) "z_stream_s"
      "next_in" = some (.ptr ib io))
    (hib : mm.blocks ib = some blk)
    (hbytes : 3 < a → 0 ≤ io.toInt ∧ io.toInt + 4 ≤ blk.size ∧
      ∀ j : Fin 4, Sem.readVal prog.tags mm ib (Int64.ofInt (io.toInt + (j : Nat))) gzLookNextInEl =
        some (.int .u8 (bs j)))
    (HT : gzLookMagicCond a bs →
      c.pre mm osm [.ptr gz (Int64.ofInt ((0 : Int64).toInt + ((136 : Nat) : Int)))] ∧
      ∀ rv m1 os1, c.post mm osm [.ptr gz (Int64.ofInt ((0 : Int64).toInt + ((136 : Nat) : Int)))] rv m1 os1 →
        ∃ vals1, StructAt prog.tags m1 gz 0 gzStateSchema true vals1 ∧
          ∀ m4 vals4, StructAt prog.tags m4 gz 0 gzStateSchema true vals4 →
            vals4 = ((vals1.set "how" (.int .i32 (BitVec.ofInt 32 2))).set "junk" (.int .i32 (BitVec.ofInt 32 0))).set
              "direct" (.int .i32 (BitVec.ofInt 32 0)) →
            MemMutRange m1 m4 gz 64 76 →
            K.onReturn (.int .i32 (BitVec.ofInt 32 0)) m4 os1)
    (HE : ¬ gzLookMagicCond a bs →
      vcStmtListGen strict prog zlibPointerConfig contracts gEnv (.int .i32) K
        { regs := [("strm", .ptr gz (Int64.ofInt ((0 : Int64).toInt + ((136 : Nat) : Int))), gzLookStrmTy),
            ("state", .ptr gz 0, gzLookStateTy)], stack := [], mem := mm, os := osm } (gzLookBodyList.drop 6)) :
    vcStmtListGen strict prog zlibPointerConfig contracts gEnv (.int .i32) K
      { regs := [("strm", .ptr gz (Int64.ofInt ((0 : Int64).toInt + ((136 : Nat) : Int))), gzLookStrmTy),
          ("state", .ptr gz 0, gzLookStateTy)], stack := [], mem := mm, os := osm } (gzLookBodyList.drop 5) := by
  obtain ⟨x, xs, e6⟩ : ∃ x xs, gzLookBodyList.drop 6 = x :: xs := ⟨_, _, rfl⟩
  have e5 : gzLookBodyList.drop 5 = gzLookMagicStmt :: x :: xs := by rw [← e6]; rfl
  rw [e5, vcStmtListGen_cons_mk]
  rw [e6] at HE
  refine gzLook_magicF h hav ha hni hib hbytes (fun c1 c2 => ?_) (fun hc' => HE ?_)
  · obtain ⟨hpre, HP⟩ := HT ⟨c1, c2⟩
    exact gzLook_magic_block rfl rfl (gzLook_magicThen h hc hsym hret hpt hva hpre HP)
  · rintro ⟨c1, c2⟩
    rcases hc' with h1 | h1
    · rw [h1] at c1; cases c1
    · rw [h1] at c2; cases c2

end Zlib.Proof
