import Zlib.Proof.Gzread.Load.Post7

/-! # `gz_load` exit posts: footprint composition (`Zlib.Proof.GzreadLoadPost8`) -/

namespace Zlib.Proof
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Gzread Zlib.Proof.GzlibCore
set_option maxRecDepth 200000

theorem OSLocalEffect.of_writeVal_errno {m m' : Mem} {os : OSState} {v : BitVec 32}
    (hw : Sem.writeVal m os.errnoBlk 0 (.int .i32) (.int .i32 v) = some m') :
    OSLocalEffect m m' os os [] (fun _ => False) (fun _ => False) (fun _ => False) := by
  refine ⟨Nat.le_of_eq (writeVal_nextBlock hw).symm, rfl, id, Or.inl rfl,
    fun x _ _ _ _ hne _ => writeVal_blocks_ne hw hne, fun x _ _ _ htm _ _ => ?_, fun eblk he _ _ => ?_,
    fun _ hf => hf.elim, fun x blk hx hx' => ?_, fun x blk hx hx' => ?_⟩
  · exfalso; rcases htm with ⟨_, h, _⟩ | h
    · cases h
    · exact h
  · obtain ⟨_, _, hb'⟩ := writeVal_blocks_eq he hw
    refine ⟨_, hb', ⟨rfl, rfl, rfl, rfl, rfl⟩, fun _ _ _ => ?_⟩
    obtain ⟨_, _, _, b0, b1, hb0, _, _, hb1, hwa⟩ := writeBytes_spec (writeVal_int_writeBytes he hw)
    rw [hb'] at hb1; cases hb1
    exact hwa.concrete_i32
  · exfalso
    by_cases hxe : x = os.errnoBlk
    · subst hxe; obtain ⟨_, _, hb'⟩ := writeVal_blocks_eq hx hw; rw [hb'] at hx'; cases hx'
    · rw [writeVal_blocks_ne hw hxe, hx] at hx'; cases hx'
  · exfalso
    by_cases hxe : x = os.errnoBlk
    · subst hxe
      cases hm : m.blocks os.errnoBlk with
      | none =>
        unfold Sem.writeVal at hw; simp [hm] at hw
      | some b => rw [hm] at hx; cases hx
    · rw [writeVal_blocks_ne hw hxe, hx] at hx'; cases hx'

theorem readIntField?_gz_of_readVal {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) {m : Mem} {gz : BlockId} {fld : String} {off : Nat} {v : BitVec 32}
    (hfl : fieldLayout? (progOfTUs Zlib.allFiles).tags (.structTy "gz_state") fld = some (off, .int .i32))
    (hrd : Sem.readVal prog.tags m gz (Int64.ofInt ((0 : Int64).toInt + (off : Int))) (.int .i32) = some (.int .i32 v)) :
    readIntField? prog.tags m (.ptr gz 0) "gz_state" fld = some v.toInt := by
  unfold readIntField? readField?
  rw [h.base.prog_tags_eq, hfl, ← h.base.prog_tags_eq]
  simp only [bind, Option.bind]
  rw [hrd]; rfl

end Zlib.Proof
