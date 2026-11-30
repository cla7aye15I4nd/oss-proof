import Zlib.Code.Inflate

/-!
# `inflate.c`: `inflateStateCheck` (`Zlib.Proofs.Inflate.StateCheck`)
-/

namespace Zlib.InflateSafety

open C99 C99.Sem C99.Logic C99.Proof Zlib.Code.Inflate

section
variable {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {G : PMem}

/-- `inflateStateCheck` meets its spec. The proof splits on what the members it reads can
contain (null or not) at the point where the code tests them; every path is then run by
the symbolic executor, which finds each member through the layouts in `Linked`. -/
#[proved]
theorem inflateStateCheck_body (hL : Linked prog) (n : Nat) :
    BodyValid prog cfg ext G n "inflateStateCheck" inflateTU_fn_inflateStateCheck
      (inflateStateCheckSpec prog.tags) := by
  have hzs := hL.z_stream
  have his := hL.inflate_state
  have hHEAD := hL.head
  have hSYNC := hL.sync
  have hu1 := hL.unbound "HEAD" (by simp)
  have hu2 := hL.unbound "SYNC" (by simp)
  c_intro
  obtain ⟨b, sb, za, zf, st, sp, md⟩ := g
  obtain ⟨⟨strm, rfl⟩, rfl⟩ := hpre
  obtain ⟨_, harg, hstrm⟩ := hro
  cases harg
  dsimp only [StreamRO] at hstrm
  refine body_enter (atoms0 := []) rfl rfl ⟨⟨_, rfl⟩, trivial⟩ hco hH rfl ?_
  intro m1 hS
  rcases hstrm with rfl | ⟨rfl, hobj, hst⟩
  · -- `strm == 0`
    c_run
    c_exit (fun _ hl => ⟨hl, .inl rfl⟩)
  · -- the members of `*strm` hold values of their types
    have hin := hobj.objIn hS
    have hza : Canon .fn za := hin.canon (o := 64) rfl rfl rfl
    have hzf : Canon .fn zf := hin.canon (o := 72) rfl rfl rfl
    clear hin
    rcases hza.fn_cases with rfl | ⟨s1, rfl⟩
    · c_run
      c_exit (fun _ hl => ⟨hl, .inl rfl⟩)
    · rcases hzf.fn_cases with rfl | ⟨s2, rfl⟩
      · c_run
        c_exit (fun _ hl => ⟨hl, .inl rfl⟩)
      · rcases hst with rfl | ⟨rfl, hobj2⟩
        · c_run
          c_exit (fun _ hl => ⟨hl, .inl rfl⟩)
        · -- and so do the members of `*state`
          have hin2 := hobj2.objIn hS
          have hsp : Canon .ptr sp := hin2.canon (o := 0) rfl rfl rfl
          obtain ⟨mv, rfl⟩ : ∃ mv : BitVec 32, md = .int .u32 mv :=
            (hin2.canon (o := 8) rfl rfl rfl : Canon (.int .u32) md).int_cases
          clear hin2
          have hlt : mv.toNat < 4294967296 := mv.isLt
          rcases hsp.ptr_cases with rfl | ⟨pb, po, rfl⟩
          · c_run
            c_exit (fun _ hl => ⟨hl, .inl rfl⟩)
          · -- four ways out: three checks that fail, and the stream that passes them all
            c_run
            · c_exit (fun _ hl => ⟨hl, .inl rfl⟩)
            · c_exit (fun _ hl => ⟨hl, .inl rfl⟩)
            · c_exit (fun _ hl => ⟨hl, .inl rfl⟩)
            · have hback : Val.ptr pb po = Val.ptr b 0 := by
                rcases ‹pb = b ∧ po = 0› with ⟨rfl, rfl⟩; rfl
              -- the two comparisons that passed bound the mode
              have h1 : 16180 ≤ mv.toNat := Int.ofNat_le.mp ‹(16180 : Int) ≤ (mv.toNat : Int)›
              have h2 : mv.toNat ≤ 16211 := Int.ofNat_le.mp ‹(mv.toNat : Int) ≤ 16211›
              c_exit (fun _ hl => ⟨hl, .inr ⟨rfl, _, rfl, rfl, ⟨_, rfl⟩, ⟨_, rfl⟩, rfl, hback,
                mv, rfl, h1, h2⟩⟩)

end

end Zlib.InflateSafety
