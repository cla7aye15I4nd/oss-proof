import Zlib.Proof.Gzread.Look.VC.VC20
import Zlib.Proof.Gzread.Look.VC.VC21
import Zlib.Proof.Gzread.Look.VC.VC22
import Zlib.Proof.Gzread.Look.VC.VC23

/-! # `gz_look`, raw-copy branch assembled: `x.next = out; memcpy; x.have = gz_room(...);
[gz_error]; avail_in = 0; how = COPY; return 0;` (`Zlib.Proof.GzreadLookDrop6`) -/

namespace Zlib.Proof
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Gzread Zlib.Proof.GzlibCore
set_option maxRecDepth 200000

/-- Program point before `strm->avail_in = 0; state->how = COPY; return 0;`. -/
def GzLookCopyTailObl (prog : Prog) (K : ContPost) (m : Mem) (os : OSState) (gz : BlockId) : Prop :=
  ∃ zvals, StructAt prog.tags m gz (Int64.ofInt ((0 : Int64).toInt + ((136 : Nat) : Int))) zStreamSchema true zvals ∧
    ∀ m1, StructAt prog.tags m1 gz (Int64.ofInt ((0 : Int64).toInt + ((136 : Nat) : Int))) zStreamSchema true
        (zvals.set "avail_in" (.int .u32 (BitVec.ofInt 32 0))) →
      MemMutRange m m1 gz 144 148 →
      ∃ vals1, StructAt prog.tags m1 gz 0 gzStateSchema true vals1 ∧
        ∀ m2, StructAt prog.tags m2 gz 0 gzStateSchema true (vals1.set "how" (.int .i32 (BitVec.ofInt 32 1))) →
          MemMutRange m1 m2 gz 72 76 →
          K.onReturn (.int .i32 (BitVec.ofInt 32 0)) m2 os

theorem gzLook_drop6 {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} (h : InitLibzAllProps prog gEnv m0 os0)
    {strict : Bool} {contracts : ContractEnv} {cm cr c2 : CallContract} {K : ContPost} {m : Mem} {os : OSState}
    {gz ob : BlockId} {vals fvals : FieldVals}
    (hcm : contracts "memcpy" = some cm) (hsymm : cm.sym = "memcpy") (hretm : cm.retTy = .ptr .void)
    (hptm : cm.paramTys = [.ptr .void, .ptr (.const_ .void), .int .u64]) (hvam : cm.variadic = false)
    (hcr : contracts "gz_room" = some cr) (hsymr : cr.sym = "gz_room") (hretr : cr.retTy = .int .u32)
    (hptr : cr.paramTys = gzreadTU_fn_gz_room.params.map (·.ty)) (hvar : cr.variadic = false)
    (hc2 : contracts "gz_error" = some c2) (hsym2 : c2.sym = "gz_error") (hret2 : c2.retTy = .void)
    (hpt2 : c2.paramTys = Zlib.Gzlib.gzlibTU_fn_gz_error.params.map (·.ty)) (hva2 : c2.variadic = false)
    (hsat : StructAt prog.tags m gz 0 gzStateSchema true vals) (hvo : vals "out" = some (.ptr ob 0))
    (hfs : StructAt prog.tags m gz 0 gzFileSchema true fvals)
    (H : ∀ m1, StructAt prog.tags m1 gz 0 gzFileSchema true (fvals.set "next" (.ptr ob 0)) →
      MemMutRange m m1 gz 8 16 →
      ∃ (ib : BlockId) (io : Int64) (a : Nat),
        readField? prog.tags m1 (.ptr gz (Int64.ofInt ((0 : Int64).toInt + ((136 : Nat) : Int)))) "z_stream_s"
          "next_in" = some (.ptr ib io) ∧
        readField? prog.tags m1 (.ptr gz (Int64.ofInt ((0 : Int64).toInt + ((136 : Nat) : Int)))) "z_stream_s"
          "avail_in" = some (.int .u32 (BitVec.ofNat 32 a)) ∧
        cm.pre m1 os [.ptr ob 0, .ptr ib io, .int .u64 (BitVec.setWidth IntKind.u64.bits (BitVec.ofNat 32 a))] ∧
        ∀ rv m2 os2, cm.post m1 os [.ptr ob 0, .ptr ib io,
            .int .u64 (BitVec.setWidth IntKind.u64.bits (BitVec.ofNat 32 a))] rv m2 os2 →
          readField? prog.tags m2 (.ptr gz (Int64.ofInt ((0 : Int64).toInt + ((136 : Nat) : Int)))) "z_stream_s"
            "avail_in" = some (.int .u32 (BitVec.ofNat 32 a)) ∧
          cr.pre m2 os2 [.ptr gz 0, .int .u32 (BitVec.ofNat 32 a)] ∧
          ∀ rv' m3 os3, cr.post m2 os2 [.ptr gz 0, .int .u32 (BitVec.ofNat 32 a)] rv' m3 os3 →
            ∃ (r : BitVec 32) (fv : FieldVals), rv' = .int .u32 r ∧ StructAt prog.tags m3 gz 0 gzFileSchema true fv ∧
              ∀ m4, StructAt prog.tags m4 gz 0 gzFileSchema true (fv.set "have" (.int .u32 r)) →
                MemMutRange m3 m4 gz 0 4 →
                readField? prog.tags m4 (.ptr gz (Int64.ofInt ((0 : Int64).toInt + ((136 : Nat) : Int)))) "z_stream_s"
                  "avail_in" = some (.int .u32 (BitVec.ofNat 32 a)) ∧
                (r.toNat < (BitVec.ofNat 32 a).toNat →
                  ∀ (hsz : gzLookOvfStr.utf8ByteSize + 1 < ptrDiffLimit) (sb : BlockId) (hle : m4.nextBlock ≤ sb)
                    (base : UInt64),
                    c2.pre (allocAt m4 sb hle (gzLookOvfStr.utf8ByteSize + 1) 1 .ro .global base
                        (fun i => .byte ((gzLookOvfStr.toUTF8[i]?).getD 0)) hsz (by decide) (Nat.mod_one _)) os3
                      [.ptr gz 0, .int .i32 (BitVec.ofInt 32 (-3)), .ptr sb 0] ∧
                    ∀ rv'' m'' os'', c2.post (allocAt m4 sb hle (gzLookOvfStr.utf8ByteSize + 1) 1 .ro .global base
                        (fun i => .byte ((gzLookOvfStr.toUTF8[i]?).getD 0)) hsz (by decide) (Nat.mod_one _)) os3
                        [.ptr gz 0, .int .i32 (BitVec.ofInt 32 (-3)), .ptr sb 0] rv'' m'' os'' →
                      GzLookCopyTailObl prog K m'' os'' gz) ∧
                (¬ r.toNat < (BitVec.ofNat 32 a).toNat → GzLookCopyTailObl prog K m4 os3 gz)) :
    vcStmtListGen strict prog zlibPointerConfig contracts gEnv (.int .i32) K
      { regs := [("strm", .ptr gz (Int64.ofInt ((0 : Int64).toInt + ((136 : Nat) : Int))), gzLookStrmTy),
          ("state", .ptr gz 0, gzLookStateTy)], stack := [], mem := m, os := os } (gzLookBodyList.drop 6) := by
  refine gzLook_copyHead h hcm hsymm hretm hptm hvam hsat hvo hfs (fun m1 hf1 hmm1 => ?_)
  obtain ⟨ib, io, a, hni, hav, hpre, HP⟩ := H m1 hf1 hmm1
  refine ⟨ib, io, a, hni, hav, hpre, fun rv m2 os2 hpo => ?_⟩
  obtain ⟨hav2, hpr, HR⟩ := HP rv m2 os2 hpo
  refine gzLook_setHave h hcr hsymr hretr hptr hvar hav2 hpr (fun rv' m3 os3 hpo' => ?_)
  obtain ⟨r, fv, hrv, hfs3, HK⟩ := HR rv' m3 os3 hpo'
  refine ⟨r, fv, hrv, hfs3, fun m4 hfs4 hmm4 => ?_⟩
  obtain ⟨hav4, HT, HE⟩ := HK m4 hfs4 hmm4
  refine gzLook_overflow (r := r) (a := BitVec.ofNat 32 a) h hc2 hsym2 hret2 hpt2 hva2 hfs4 (by simp [FieldVals.set]) hav4
    (fun hlt hsz sb hle base => ?_) (fun hnl => ?_)
  · obtain ⟨p, q⟩ := HT hlt hsz sb hle base
    refine ⟨p, fun rv'' m'' os'' hpo'' => ?_⟩
    obtain ⟨zv, hz, HZ⟩ := q rv'' m'' os'' hpo''
    exact gzLook_copyTail h hz HZ
  · obtain ⟨zv, hz, HZ⟩ := HE hnl
    exact gzLook_copyTail h hz HZ

end Zlib.Proof
