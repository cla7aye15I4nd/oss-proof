import Zlib.Proof.Gzread.Load.Post1

/-! # `gz_load` exit posts: the final-state bundle and its invariant (`Zlib.Proof.GzreadLoadPost2`) -/

namespace Zlib.Proof
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Gzread Zlib.Proof.GzlibCore
set_option maxRecDepth 200000

/-- All `gz_load` stores, from function entry to a return. -/
abbrev gzLoadMrF (gz bb : BlockId) (bo : Nat) (len : BitVec 32) (hb : BlockId) (hoff : Int64) :
    List (BlockId × Nat × Nat) :=
  [(gz, 76, 80), (gz, 88, 92), (hb, hoff.toInt.toNat, hoff.toInt.toNat + 4), (bb, bo, bo + len.toNat)]

/-- Facts at a non-error `return 0` of `gz_load`. -/
structure GzLoadFin (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) (m : Mem) (os : OSState) (gw : GzWitness)
    (bb : BlockId) (bo : Nat) (len : BitVec 32) (hb : BlockId) (hoff : Int64) (mf : Mem) (osf : OSState)
    (hv : BitVec 32) (again' eof' : Int) : Prop where
  step : GzReadStepPre prog gEnv m0 os0 m os gw
  cell : TypedCell prog.tags m (.ptr hb hoff) (.int .u32)
  hpath : hb ≠ gw.pathBid
  hmsg : ∀ mb, gw.msg? = some mb → hb ≠ mb
  he : hb ≠ os.errnoBlk
  hs : ∀ b, os.strerrorBlk = some b → hb ≠ b
  hstrm : ∀ b ∈ GzWitness.streamOwnedList gw.stream?, hb ≠ b
  hin : ∀ b, gw.in? = some b → hb ≠ b
  hout : ∀ b, gw.out? = some b → hb ≠ b
  hgzhb : hb = gw.gzBid → hoff = 0
  wr : Writable m (.ptr bb (Int64.ofNat bo)) len.toNat
  bo_lt : bo + len.toNat < 2 ^ 63
  disj : DisjointFrom (.ptr bb (Int64.ofNat bo)) (fun b =>
      b = gw.gzBid ∨ b = gw.pathBid ∨ gw.msg? = some b ∨
      b ∈ GzWitness.streamOwnedList gw.stream? ∨ b = os.errnoBlk ∨ os.strerrorBlk = some b)
  gzc : hb = gw.gzBid →
      ∃ sz ob, readNatField? prog.tags m (.ptr gw.gzBid 0) "gz_state" "size" = some sz ∧
        gw.out? = some ob ∧ Val.ptr bb (Int64.ofNat bo) = .ptr ob 0 ∧ len.toNat ≤ 2 * sz ∧
        readField? prog.tags m (.ptr gw.gzBid 0) "gzFile_s" "next" = some (.ptr ob 0)
  disj2 : DisjointFrom (.ptr bb (Int64.ofNat bo)) (fun b => b = hb)
  pos1 : hb = gw.gzBid → ∀ xPos, readIntField? prog.tags m (.ptr gw.gzBid 0) "gzFile_s" "pos" = some xPos →
      0 ≤ xPos ∧ xPos + (len.toNat : Int) ≤ 2 ^ 63
  sz : ∃ sz, readNatField? prog.tags m (.ptr gw.gzBid 0) "gz_state" "size" = some sz ∧ 0 < sz
  eff : OSLocalEffect m mf os osf (gzLoadMrF gw.gzBid bb bo len hb hoff) (fun _ => False) (fun _ => False) (fun _ => False)
  str : osf.strerrorBlk = os.strerrorBlk
  rd : Sem.readVal prog.tags mf hb hoff (.int .u32) = some (.int .u32 hv)
  le : hv.toNat ≤ len.toNat
  conc : ∀ bc, mf.blocks bb = some bc → ∀ i < hv.toNat, ∃ u : UInt8, bc.bytes (bo + i) = .byte u
  presc : ∀ b0 bc, m.blocks bb = some b0 → mf.blocks bb = some bc →
      ∀ i, (∃ u : UInt8, b0.bytes i = .byte u) → ∃ u : UInt8, bc.bytes i = .byte u
  budpos : 0 < hv.toNat → ∀ rb, os.readBudget = some rb → ∃ rb', osf.readBudget = some rb' ∧ rb' < rb
  budle : ∀ rb, os.readBudget = some rb → ∃ rb', osf.readBudget = some rb' ∧ rb' ≤ rb
  again : readIntField? prog.tags mf (.ptr gw.gzBid 0) "gz_state" "again" = some again'
  eof : readIntField? prog.tags mf (.ptr gw.gzBid 0) "gz_state" "eof" = some eof'
  ageof : eof' ≠ 0 → again' = 0 ∨ readNatField? prog.tags m (.ptr gw.gzBid 136) "z_stream_s" "avail_in" = some 0
  extraeof : readIntField? prog.tags m (.ptr gw.gzBid 0) "gz_state" "eof" = some 0 → eof' ≠ 0 → again' = 0

namespace GzLoadFin
variable {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} {m : Mem} {os : OSState} {gw : GzWitness}
  {bb : BlockId} {bo : Nat} {len : BitVec 32} {hb : BlockId} {hoff : Int64} {mf : Mem} {osf : OSState}
  {hv : BitVec 32} {again' eof' : Int}

theorem gz_mem (_F : GzLoadFin prog gEnv m0 os0 m os gw bb bo len hb hoff mf osf hv again' eof') :
    gw.gzBid ∈ gw.ownedList := by simp [GzWitness.ownedList]

theorem gz_ne_err (F : GzLoadFin prog gEnv m0 os0 m os gw bb bo len hb hoff mf osf hv again' eof') :
    gw.gzBid ≠ os.errnoBlk := by
  rw [F.step.1.2.2.errnoBlkEq]; exact (F.step.2.2.2.1 _ F.gz_mem).2

theorem gz_ne_str (F : GzLoadFin prog gEnv m0 os0 m os gw bb bo len hb hoff mf osf hv again' eof') :
    os.strerrorBlk ≠ some gw.gzBid := fun hs => (F.step.2.2.2.2.1 _ hs).1 F.gz_mem

theorem bb_ne_gz (F : GzLoadFin prog gEnv m0 os0 m os gw bb bo len hb hoff mf osf hv again' eof') :
    bb ≠ gw.gzBid := fun he => F.disj bb rfl (Or.inl he)

theorem hb_ne_bb (F : GzLoadFin prog gEnv m0 os0 m os gw bb bo len hb hoff mf osf hv again' eof') : hb ≠ bb :=
  fun he => F.disj2 bb rfl he.symm

theorem ranges (F : GzLoadFin prog gEnv m0 os0 m os gw bb bo len hb hoff mf osf hv again' eof') :
    ∀ r ∈ gzLoadMrF gw.gzBid bb bo len hb hoff, r.1 = gw.gzBid → r.2 = (76, 80) ∨ r.2 = (88, 92) ∨ r.2 = (0, 4) := by
  intro r hr hr1
  simp only [gzLoadMrF, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · have := F.hgzhb hr1; subst this; exact Or.inr (Or.inr rfl)
  · exact absurd hr1 F.bb_ne_gz

theorem ranges_ne (F : GzLoadFin prog gEnv m0 os0 m os gw bb bo len hb hoff mf osf hv again' eof')
    (hne : hb ≠ gw.gzBid) :
    ∀ r ∈ gzLoadMrF gw.gzBid bb bo len hb hoff, r.1 = gw.gzBid → r.2 = (76, 80) ∨ r.2 = (88, 92) := by
  intro r hr hr1
  simp only [gzLoadMrF, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr rfl
  · exact absurd hr1 hne
  · exact absurd hr1 F.bb_ne_gz

theorem gzf (F : GzLoadFin prog gEnv m0 os0 m os gw bb bo len hb hoff mf osf hv again' eof') {fld : String}
    {fd : FieldDesc} (hf : gzStateSchema.field? fld = some fd)
    (hd : (80 ≤ fd.off ∨ fd.off + fd.sz ≤ 76) ∧ (92 ≤ fd.off ∨ fd.off + fd.sz ≤ 88) ∧ 4 ≤ fd.off) :
    readField? prog.tags mf (.ptr gw.gzBid 0) "gz_state" fld = readField? prog.tags m (.ptr gw.gzBid 0) "gz_state" fld := by
  obtain ⟨gblk, hgb, _⟩ := F.step.2.1.2.1
  exact gz_field_pres F.step.1.1 F.eff hgb F.gz_ne_err id F.gz_ne_str F.ranges hf hd

theorem strmf (F : GzLoadFin prog gEnv m0 os0 m os gw bb bo len hb hoff mf osf hv again' eof') {fld : String}
    {fd : FieldDesc} (hf : zStreamSchema.field? fld = some fd) :
    readField? prog.tags mf (.ptr gw.gzBid 136) "z_stream_s" fld = readField? prog.tags m (.ptr gw.gzBid 136) "z_stream_s" fld := by
  obtain ⟨gblk, hgb, _⟩ := F.step.2.1.2.1
  exact strm_field_pres F.step.1.1 F.eff hgb F.gz_ne_err id F.gz_ne_str F.ranges hf

/-- `gzFile_s` fields at offsets ≥ 8 (`next`, `pos`) survive. -/
theorem xf (F : GzLoadFin prog gEnv m0 os0 m os gw bb bo len hb hoff mf osf hv again' eof') {fld : String}
    {foff : Nat} {fty : CTy} (hfl : fieldLayout? prog.tags (.structTy "gzFile_s") fld = some (foff, fty))
    (h8 : 8 ≤ foff) (h24 : foff + sizeofTy prog.tags fty ≤ 24) :
    readField? prog.tags mf (.ptr gw.gzBid 0) "gzFile_s" fld = readField? prog.tags m (.ptr gw.gzBid 0) "gzFile_s" fld := by
  obtain ⟨gblk, hgb, _⟩ := F.step.2.1.2.1
  have hz : (Int64.ofInt ((0 : Int64).toInt + (foff : Int))).toInt = foff := by
    rw [Int64.toInt_zero, Int.zero_add]; exact int64_ofInt_toInt (by omega) (by omega)
  have hoffe : (Int64.ofInt ((0 : Int64).toInt + (foff : Int))).toInt.toNat = foff := by rw [hz]; simp
  refine readField?_eq_of_osLocalEffect_ranges F.eff hgb F.gz_ne_err id (fun hs => absurd hs F.gz_ne_str) hfl
    (by rw [hz]; omega) (fun r hr hr1 => ?_)
  rw [hoffe]
  rcases F.ranges r hr hr1 with h1 | h1 | h1 <;> rw [h1] <;> dsimp only <;> omega

end GzLoadFin

end Zlib.Proof
