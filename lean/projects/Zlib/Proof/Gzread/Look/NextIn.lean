import Zlib.Proof.Gzread.Look.Top.Top12

/-! # `gz_look`: the looked-at `next_in` bytes from the `gz_state` invariant after `gz_avail`
(`Zlib.Proof.GzreadLookNextIn`) -/

namespace Zlib.Proof
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Gzread Zlib.Proof.GzlibCore
set_option maxRecDepth 200000

theorem gzL_readVal_nextInEl {tags : TypeEnv} {m : Mem} {b : BlockId} {blk : Block} {off : Int64} {k : Nat}
    {u : UInt8} (hb : m.blocks b = some blk) (hoff : off.toInt = (k : Int)) (hk : k < blk.size)
    (hu : blk.bytes k = .byte u) :
    Sem.readVal tags m b off gzLookNextInEl = some (.int .u8 (BitVec.ofNat 8 u.toNat)) := by
  have hnat : off.toInt.toNat = k := by rw [hoff, Int.toNat_natCast]
  have hin : Mem.inBounds blk off 1 = true := inBounds_iff.mpr ⟨by omega, by rw [hnat]; omega⟩
  have hrb : m.readBytes b off 1 = some [.byte u] := by
    rw [readBytes_of_bounds hb hin, hnat]
    simp only [List.range_succ, List.range_zero, List.nil_append, List.map_cons, List.map_nil, Nat.add_zero, hu]
  have hal : Mem.isAligned blk off 1 = true := by simp [Mem.isAligned, hoff, Nat.mod_one]
  unfold Sem.readVal
  simp only [CTy.unqual, CTy.intKind?, IntKind.align, IntKind.bytes, hb, hal, guard_true, hrb,
    Mem.decodeInt, IntKind.bits, List.length_cons, List.length_nil, beq_self_eq_true,
    Mem.decodeInt.go, Nat.shiftLeft_zero, Nat.zero_or, Bind.bind, Option.bind, Pure.pure]

theorem gzL_int64_ofNat_toInt {a : Nat} (ha : a < 2 ^ 63) : (Int64.ofNat a).toInt = (a : Int) := by
  change (BitVec.ofNat 64 a).toInt = (a : Int)
  rw [← BitVec.ofInt_natCast, BitVec.toInt_ofInt]
  exact Int.bmod_eq_of_le (by omega) (by omega)

/-- `next_in` facts of a live `GZ_READ` handle with allocated buffers and `avail_in = a ≠ 0`. -/
theorem gzLook_nextIn_facts {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} (h : InitLibzAllProps prog gEnv m0 os0)
    {tP cX cI : Bool} {m : Mem} {gw : GzWitness} {sz a : Nat}
    (hinv : GzStateInvBase tP cX cI prog.tags gEnv m gw)
    (hsz : readNatField? prog.tags m (.ptr gw.gzBid 0) "gz_state" "size" = some sz) (hpos : 0 < sz)
    (hmode : readIntField? prog.tags m (.ptr gw.gzBid 0) "gz_state" "mode" = some 7247)
    (hai : readNatField? prog.tags m (.ptr gw.gzBid 136) "z_stream_s" "avail_in" = some a) (ha0 : a ≠ 0) :
    ∃ (ib : BlockId) (io : Int64) (blk : Block) (bs : Fin 4 → BitVec 8),
      readField? prog.tags m (.ptr gw.gzBid (Int64.ofInt ((0 : Int64).toInt + ((136 : Nat) : Int)))) "z_stream_s"
        "avail_in" = some (.int .u32 (BitVec.ofNat 32 a)) ∧ a < 2 ^ 32 ∧
      readField? prog.tags m (.ptr gw.gzBid (Int64.ofInt ((0 : Int64).toInt + ((136 : Nat) : Int)))) "z_stream_s"
        "next_in" = some (.ptr ib io) ∧
      m.blocks ib = some blk ∧
      (3 < a → 0 ≤ io.toInt ∧ io.toInt + 4 ≤ blk.size ∧
        ∀ j : Fin 4, Sem.readVal prog.tags m ib (Int64.ofInt (io.toInt + (j : Nat))) gzLookNextInEl =
          some (.int .u8 (bs j))) := by
  have h136 : Int64.ofInt ((0 : Int64).toInt + ((136 : Nat) : Int)) = 136 := by decide
  rw [h136]
  rcases hinv with ⟨_, _, _, _, mode, _, size, _, _, _, _, _, _, _, _, _, _,
    f1, _, f3, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hread, _⟩
  rw [hsz] at f3; cases f3
  have hm7 : mode = 7247 := by rw [hmode] at f1; cases f1; rfl
  obtain ⟨_, inBid, _, _, inBlk, _, _, _, _, hinb, _, _, hinsz, _, _, _, _, _, _, _, _, _, _, _, _,
    ⟨nextIn, availIn, hni, hai', hcase⟩, _⟩ := hread ⟨hpos, hm7⟩
  rw [hai] at hai'; cases hai'
  have ha32 : a < 2 ^ 32 := readNatField?_u32_lt (zStreamLayoutOK_of_init h) rfl (by gz_schema_field_tac) rfl hai
  have hav := gzL_readField?_u32_of_readNat (zStreamLayoutOK_of_init h) rfl (by gz_schema_field_tac) rfl hai
  rcases hcase with ⟨h0, _⟩ | ⟨o, hno, hob, hby⟩
  · exact absurd h0 ha0
  subst hno
  have hlim := inBlk.sizeLt; rw [ptrDiffLimit_val] at hlim
  have hoT : (Int64.ofNat o).toInt = (o : Int) := gzL_int64_ofNat_toInt (by omega)
  have hU : ∀ j : Fin 4, 3 < a → ∃ u : UInt8, inBlk.bytes (o + j) = .byte u := fun j h3 => hby j (by omega)
  refine ⟨inBid, Int64.ofNat o, inBlk,
    fun j => if h3 : 3 < a then BitVec.ofNat 8 (Classical.choose (hU j h3)).toNat else 0,
    hav, ha32, hni, hinb, fun h3 => ⟨by rw [hoT]; omega, by rw [hoT]; omega, fun j => ?_⟩⟩
  simp only [h3, ↓reduceDIte]
  have hjt : (Int64.ofInt ((Int64.ofNat o).toInt + ((j : Nat) : Int))).toInt = ((o + j : Nat) : Int) := by
    rw [hoT]; rw [int64_ofInt_toInt (by omega) (by omega)]; push_cast; rfl
  exact gzL_readVal_nextInEl hinb hjt (by omega) (Classical.choose_spec (hU j h3))

end Zlib.Proof
