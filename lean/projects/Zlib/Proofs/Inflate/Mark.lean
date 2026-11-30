import Zlib.Code.Inflate

/-!
# `inflate.c`: `inflateMark` (`Zlib.Proofs.Inflate.Mark`)
-/

namespace Zlib.InflateSafety

open C99 C99.Sem C99.Logic C99.Proof Zlib.Code.Inflate

section
variable {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {G : PMem}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
/-- `inflateMark`: after the stream check, returns `((long)back << 16)` (written with a
detour through `unsigned long`, so the shift is defined for a negative `back`) plus
`length`, `was - length` or zero, depending on `mode`. The addition is in `long`, and
is defined because the first operand is `back * 65536` with `back` an `int`. -/
#[proved]
theorem inflateMark_body (hL : Linked prog) (n : Nat)
    (hΓ : TableValid prog cfg ext G (Γ prog.tags) n) :
    BodyValid prog cfg ext G n "inflateMark" inflateTU_fn_inflateMark
      (inflateMarkSpec prog.tags) := by
  have hzs := hL.z_stream
  have his := hL.inflate_state
  have hproto := hL.check_proto
  have henum := hL.fn_enum "inflateStateCheck" (by simp)
  have hunbound := hL.fn_unbound "inflateMark" "inflateStateCheck" (by simp)
  have hCOPY := hL.copy
  have hu1 := hL.fn_unbound "inflateMark" "COPY" (by simp)
  have hMATCH := hL.matchc
  have hu2 := hL.fn_unbound "inflateMark" "MATCH" (by simp)
  c_intro
  obtain ⟨b, sb, kd, vals, svals⟩ := g
  obtain ⟨rfl, ⟨hst, ⟨za, hza⟩, ⟨zf, hzf⟩, ⟨sp, hsp⟩, ⟨md, hmd⟩⟩, ⟨bk, hback⟩, ⟨len, hlen⟩,
    ⟨was, hwas⟩, hheap⟩ := hpre
  dsimp only at hst hza hzf hsp hmd hback hlen hwas hheap
  refine body_enter
    (atoms0 := [sobj prog.tags kd b zstreamL vals, sobj prog.tags .heap sb inflateStateL svals])
    rfl rfl ⟨⟨_, rfl⟩, trivial⟩ hco hH hheap ?_
  intro m1 hS
  inflate_check
  rcases hres with rfl | ⟨rfl, _, harg, hvalid⟩
  · c_run
    all_goals exact body_exit hk hS (fun _ hl => ⟨⟨_, rfl⟩, hl⟩)
  · obtain ⟨_, _, _, _, _, mv, hmv, _, _⟩ := hvalid
    dsimp only at hmv
    subst hmv
    c_run
    all_goals first
      | exact body_exit hk hS (fun _ hl => ⟨⟨_, rfl⟩, hl⟩)
      | -- the sum is representable: `back * 65536` plus an `unsigned`
        (have hbk := toInt_range32 bk
         have h16 : (BitVec.ofInt 32 16).toInt.toNat = 16 := by decide
         have h0 : (BitVec.ofInt 32 0).toInt = 0 := by decide
         dsimp only [IntKind.bits]
         rw [h16, sext32_shl16_toInt]
         (try rw [h0])
         omega)

end

end Zlib.InflateSafety
