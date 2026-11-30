import Zlib.Proof.Gzread.Dc.Inv
import Zlib.Proof.Gzread.Fetch.Coh

/-! # `gz_decomp`: loop invariant, entry, and reduction of the body VC to one iteration
(`Zlib.Proof.GzreadDcLoop`)

The invariant is stated relative to the loop-entry state `s0` (registers
`gzrDecompRegs gz (had) (ret = 0)`, entry memory `m`, entry OS state `os`); the entry witness, `had` and the
output pointer `next_out = (ob, ooff)` are recovered from `s0`. At the loop head `ret` is always `Z_OK`
(a continuing iteration had `inflate` return `Z_OK`: every other value breaks or leaves the loop). -/

namespace Zlib.Proof.GzreadDc
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Gzread Zlib.Proof Zlib.Proof.GzlibCore
  Zlib.Proof.Gzread
set_option maxRecDepth 200000

theorem gzd_readField_u32 {tags : TypeEnv} {m : Mem} {b : BlockId} {off : Int64}
    {schema : StructSchema} {stTag fld : String} {fd : FieldDesc} {n : Nat}
    (hok : StructLayoutOK tags schema) (hty : schema.ty = .structTy stTag) (hf : schema.field? fld = some fd)
    (hfty : fd.ty.unqual = .int .u32) (hrn : readNatField? tags m (.ptr b off) stTag fld = some n) :
    n < 2 ^ 32 ∧ readField? tags m (.ptr b off) stTag fld = some (.int .u32 (BitVec.ofNat 32 n)) := by
  obtain ⟨hmem, hname⟩ := StructSchema.field?_mem hf
  have hfl : fieldLayout? tags (.structTy stTag) fld = some (fd.off, fd.ty) := by
    rw [← hty, ← hname]; exact hok.fieldLayoutSome fd hmem
  have hrv := readVal_u32_of_readNatField?_schema hok hty hf hfty hrn
  refine ⟨hrv.1, ?_⟩
  unfold readField?
  have h2 := hrv.2
  simp only [hfl]
  exact h2

/-- Widening the extra modified set of a step post. -/
theorem gzd_stepPost_mono {cX : Bool} {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {m m' : Mem} {os os' : OSState} {gw gw' : GzWitness} {e1 e2 : BlockSet} (he : ∀ b, e1 b → e2 b)
    (hp : FrozenGzReadStepPostCore cX prog gEnv m0 os0 m os gw e1 m' os' gw') :
    FrozenGzReadStepPostCore cX prog gEnv m0 os0 m os gw e2 m' os' gw' := by
  obtain ⟨⟨hlib, herr, hbid', hpid, hinv, hmode, hfresh, hnew, hstr, hstr2, hfp, hspp, hnhl, hsafe⟩, mr, mb, heff,
    hmod⟩ := hp
  have W : ∀ b, (b ∈ gw.ownedList ∨ b ∈ gw'.ownedList ∨ e1 b ∨
      b = os.errnoBlk ∨ os.strerrorBlk = some b ∨ os'.strerrorBlk = some b) →
      (b ∈ gw.ownedList ∨ b ∈ gw'.ownedList ∨ e2 b ∨
      b = os.errnoBlk ∨ os.strerrorBlk = some b ∨ os'.strerrorBlk = some b) := by
    intro b h
    rcases h with h | h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl (he b h)))
    · exact Or.inr (Or.inr (Or.inr h))
  refine ⟨⟨hlib, herr, hbid', hpid, hinv, hmode, hfresh, hnew, hstr, hstr2,
    ⟨fun b hs hna => hfp.1 b hs (fun h => hna (W b h)), fun b blk hn hs hna => hfp.2 b blk hn hs (fun h => hna (W b h))⟩,
    ⟨hspp.1, fun b blk hb hk => ⟨fun hn => (hspp.2 b blk hb hk).1 (fun h1 => hn (he b h1)), (hspp.2 b blk hb hk).2⟩⟩,
    hnhl, hsafe⟩, mr, mb, heff, fun b hb => ?_⟩
  rcases hmod b hb with h | h | h
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (he b h))

/-- Output pointer after `k` bytes of progress. -/
abbrev gzdOutPtr (ob : BlockId) (ooff : Int64) (k : Nat) : Val := .ptr ob (Int64.ofInt (ooff.toInt + (k : Int)))

/-- Entry facts (from `GzDecompPre`) for the witness `gw`, `had = avail_out`, `next_out = (ob, ooff)`. -/
def GzdEntry (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) (m : Mem) (os : OSState) (gw : GzWitness)
    (had : Nat) (ob : BlockId) (ooff : Int64) : Prop :=
  GzReadStepPre prog gEnv m0 os0 m os gw ∧
  (∃ sz, readNatField? prog.tags m (.ptr gw.gzBid 0) "gz_state" "size" = some sz ∧ sz ≥ 8) ∧
  readIntField? prog.tags m (.ptr gw.gzBid 0) "gz_state" "how" = some 2 ∧
  readField? prog.tags m (.ptr gw.gzBid 136) "z_stream_s" "next_out" = some (.ptr ob ooff) ∧
  readNatField? prog.tags m (.ptr gw.gzBid 136) "z_stream_s" "avail_out" = some had ∧
  0 < had ∧ had < 2 ^ 32 ∧ Writable m (.ptr ob ooff) had ∧
  readNatField? prog.tags m (.ptr gw.gzBid 0) "gzFile_s" "have" = some 0 ∧
  (∀ xPos, readIntField? prog.tags m (.ptr gw.gzBid 0) "gzFile_s" "pos" = some xPos → xPos + (had : Int) ≤ 2 ^ 63)

/-- Loop-head facts at `(m1, os1)` with current witness `gw1` and `avail_out = aout`. -/
def GzdState (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) (m : Mem) (os : OSState) (gw : GzWitness)
    (had : Nat) (ob : BlockId) (ooff : Int64) (m1 : Mem) (os1 : OSState) (gw1 : GzWitness) (aout : Nat) : Prop :=
  GzReadStepPre prog gEnv m0 os0 m1 os1 gw1 ∧
  FrozenGzReadStepPost prog gEnv m0 os0 m os gw (fun b => PtrBlock (.ptr ob ooff) = some b) m1 os1 gw1 ∧
  readNatField? prog.tags m1 (.ptr gw.gzBid 136) "z_stream_s" "avail_out" = some aout ∧ 0 < aout ∧ aout ≤ had ∧
  readField? prog.tags m1 (.ptr gw.gzBid 136) "z_stream_s" "next_out" = some (gzdOutPtr ob ooff (had - aout)) ∧
  (had - aout = 0 ∨ Readable m1 (.ptr ob ooff) (had - aout)) ∧
  Writable m1 (gzdOutPtr ob ooff (had - aout)) aout ∧
  PreservesOutsideRange m m1 ob ooff had ∧
  ¬ (ob = gw1.gzBid ∨ ob = gw1.pathBid ∨ gw1.msg? = some ob ∨ ob = os1.errnoBlk ∨
      os1.strerrorBlk = some ob ∨ gw1.in? = some ob ∨ ob ∈ GzWitness.streamOwnedList gw1.stream?) ∧
  readNatField? prog.tags m1 (.ptr gw.gzBid 0) "gz_state" "size" =
    readNatField? prog.tags m (.ptr gw.gzBid 0) "gz_state" "size" ∧
  readIntField? prog.tags m1 (.ptr gw.gzBid 0) "gz_state" "how" = some 2 ∧
  readNatField? prog.tags m1 (.ptr gw.gzBid 0) "gzFile_s" "have" = some 0 ∧
  readIntField? prog.tags m1 (.ptr gw.gzBid 0) "gzFile_s" "pos" =
    readIntField? prog.tags m (.ptr gw.gzBid 0) "gzFile_s" "pos" ∧
  readIntField? prog.tags m1 (.ptr gw.gzBid 0) "gz_state" "skip" =
    readIntField? prog.tags m (.ptr gw.gzBid 0) "gz_state" "skip" ∧
  gw1.out? = gw.out? ∧ gw1.in? = gw.in? ∧
  (∀ rb, os.readBudget = some rb → ∃ rb', os1.readBudget = some rb' ∧ rb' ≤ rb) ∧
  (os.readBudget.isSome = true → os1.readBudget.isSome = true) ∧
  (∀ rb a0 a, os.readBudget = some rb → os1.readBudget = some rb →
    readNatField? prog.tags m (.ptr gw.gzBid 136) "z_stream_s" "avail_in" = some a0 →
    readNatField? prog.tags m1 (.ptr gw.gzBid 136) "z_stream_s" "avail_in" = some a →
    a ≤ a0 ∧ (aout = had → a < a0 ∨ m1 = m))

/-- Invariant core: entry facts recovered from `s0`, loop-head facts at `s`. -/
def GzdInvCore (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) (s0 s : SymState) : Prop :=
  ∃ gw had ob ooff gw1 aout,
    s0.regs = gzrDecompRegs gw.gzBid (.int .u32 (BitVec.ofNat 32 had)) (.int .i32 0) ∧ s0.stack = [] ∧
    GzdEntry prog gEnv m0 os0 s0.mem s0.os gw had ob ooff ∧
    s.regs = s0.regs ∧ s.stack = [] ∧
    GzdState prog gEnv m0 os0 s0.mem s0.os gw had ob ooff s.mem s.os gw1 aout

def gzdInvS (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) : SymState → Nat → SymState → Prop :=
  fun s0 _ s => GzdInvCore prog gEnv m0 os0 s0 s

def gzdInvT (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) : SymState → Nat → SymState → Prop :=
  fun s0 n s => GzdInvCore prog gEnv m0 os0 s0 s ∧ n = gzdMeas prog.tags s

theorem gzd_entry_of_pre {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} (h : InitLibzAllProps prog gEnv m0 os0)
    {m : Mem} {os : OSState} {gw : GzWitness}
    (hp : GzDecompPre prog gEnv m0 os0 m os [.ptr gw.gzBid 0]) :
    ∃ gw' had ob ooff, gw'.gzBid = gw.gzBid ∧ GzdEntry prog gEnv m0 os0 m os gw' had ob ooff ∧
      GzdState prog gEnv m0 os0 m os gw' had ob ooff m os gw' had := by
  obtain ⟨gw', sz, ao, no, hargs, hstep, hs, hs8, hhow, hno, hao, hpos, hwr, hdj, hhv, hpb⟩ := hp
  simp only [List.cons.injEq, Val.ptr.injEq, and_true] at hargs
  obtain ⟨ob, ooff, blk, rfl, _, _, _⟩ := id hwr
  have hlt := (gzd_readField_u32 (zStreamLayoutOK_of_init h) rfl
    (by gz_schema_field_tac : zStreamSchema.field? "avail_out" = some _) rfl hao).1
  have e0 : gzdOutPtr ob ooff (ao - ao) = .ptr ob ooff := by
    simp only [gzdOutPtr, Nat.sub_self, Int.natCast_zero, Int.add_zero, Int64.ofInt_toInt]
  refine ⟨gw', ao, ob, ooff, hargs.symm, ⟨hstep, ⟨sz, hs, hs8⟩, hhow, hno, hao, hpos, hlt, hwr, hhv, hpb⟩, ?_⟩
  refine ⟨hstep, gzd_stepPost_mono (fun _ h => h.elim) (gzr_frozenStepPost_refl hstep), hao, hpos, Nat.le_refl _,
    by rw [e0]; exact hno, Or.inl (Nat.sub_self _), by rw [e0]; exact hwr, PreservesOutsideRange.refl _ _ _ _,
    hdj ob rfl, rfl, hhow, hhv, rfl, rfl, rfl, rfl, fun rb hb => ⟨rb, hb, Nat.le_refl _⟩, id,
    fun rb a0 a _ _ h0 h1 => ?_⟩
  rw [h0] at h1; cases h1
  exact ⟨Nat.le_refl _, fun _ => Or.inr rfl⟩

theorem gzd_h136 : (Int64.ofInt ((0 : Int64).toInt + ((136 : Nat) : Int))) = (136 : Int64) := by decide

/-- The loop-entry state after `had = strm->avail_out`. -/
abbrev gzdS0 (gz : BlockId) (had : Nat) (m : Mem) (os : OSState) : SymState :=
  { regs := gzrDecompRegs gz (.int .u32 (BitVec.ofNat 32 had)) (.int .i32 0), stack := [], mem := m, os := os }

theorem gzd_invCore_init {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {m : Mem} {os : OSState} {gw : GzWitness} {had : Nat} {ob : BlockId} {ooff : Int64}
    (hE : GzdEntry prog gEnv m0 os0 m os gw had ob ooff)
    (hS : GzdState prog gEnv m0 os0 m os gw had ob ooff m os gw had) :
    GzdInvCore prog gEnv m0 os0 (gzdS0 gw.gzBid had m os) (gzdS0 gw.gzBid had m os) :=
  ⟨gw, had, ob, ooff, gw, had, rfl, rfl, hE, rfl, rfl, hS⟩

/-- One iteration in the given mode, at loop-entry state `s0`, against continuation `K`. -/
def GzdIterVC (prog : Prog) (strict : Bool) (contracts : ContractEnv) (gEnv : Env)
    (inv : SymState → Nat → SymState → Prop) (meas : SymState → Nat) (K : ContPost) (s0 : SymState) : Prop :=
  ∀ n s1, (if strict then inv s0 n s1 else n = 0 ∧ inv s0 0 s1) →
    vcStmtGen strict prog zlibPointerConfig contracts gEnv (.int .i32)
      (gzrDecompLoopK strict prog contracts gEnv inv meas K s0 n) s1 (gzrDecompLoopBody inv meas)

/-- Reduction of the corrected body VC to one loop iteration per mode (entry + `had` store + loop rule). -/
theorem gzd_bodyVC_of_iter {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} (h : InitLibzAllProps prog gEnv m0 os0)
    {userExt : ExtHandler} (specs : SafeSpecEnv prog zlibPointerConfig (zlibExt userExt))
    (IS : ∀ m os (gw gw' : GzWitness) had ob ooff, GzDecompPre prog gEnv m0 os0 m os [.ptr gw.gzBid 0] →
      os.readBudget.isSome = false → gw'.gzBid = gw.gzBid → GzdEntry prog gEnv m0 os0 m os gw' had ob ooff →
      GzdIterVC prog false specs.toContracts gEnv (gzdInvS prog gEnv m0 os0) (fun _ => 0)
        (gzLoadKBlk (fnEntryPost gzreadTU_fn_gz_decomp (FrozenGzDecompPostCoh prog gEnv m0 os0) m os
          [.ptr gw.gzBid 0]) 1) (gzdS0 gw.gzBid had m os))
    (IT : ∀ m os (gw gw' : GzWitness) had ob ooff, GzDecompPre prog gEnv m0 os0 m os [.ptr gw.gzBid 0] →
      os.readBudget.isSome = true → gw'.gzBid = gw.gzBid → GzdEntry prog gEnv m0 os0 m os gw' had ob ooff →
      GzdIterVC prog true specs.toTermSpecs.toContracts gEnv (gzdInvT prog gEnv m0 os0) (gzdMeas prog.tags)
        (gzLoadKBlk (fnEntryPost gzreadTU_fn_gz_decomp (FrozenGzDecompPostCoh prog gEnv m0 os0) m os
          [.ptr gw.gzBid 0]) 1) (gzdS0 gw.gzBid had m os)) :
    GzdDecompBodyVC (prog := prog) (gEnv := gEnv) (m0 := m0) (os0 := os0) specs
      (gzdInvS prog gEnv m0 os0) (fun _ => 0) (gzdInvT prog gEnv m0 os0) (gzdMeas prog.tags) := by
  constructor
  · intro m os gw hp hb
    obtain ⟨gw', had, ob, ooff, hg, hE, hS⟩ := gzd_entry_of_pre h hp
    have hav := (gzd_readField_u32 (zStreamLayoutOK_of_init h) rfl
      (by gz_schema_field_tac : zStreamSchema.field? "avail_out" = some _) rfl hE.2.2.2.2.1).2
    rw [hg, ← gzd_h136] at hav
    refine gzr_decomp_had h (a := had) hav ?_
    refine gzr_decomp_loop ?_ (IS m os gw gw' had ob ooff hp hb hg hE)
    have := gzd_invCore_init hE hS
    rw [hg] at this
    exact this
  · intro m os gw hp hb
    obtain ⟨gw', had, ob, ooff, hg, hE, hS⟩ := gzd_entry_of_pre h hp
    have hav := (gzd_readField_u32 (zStreamLayoutOK_of_init h) rfl
      (by gz_schema_field_tac : zStreamSchema.field? "avail_out" = some _) rfl hE.2.2.2.2.1).2
    rw [hg, ← gzd_h136] at hav
    refine gzr_decomp_had h (a := had) hav ?_
    refine gzr_decomp_loop ?_ (IT m os gw gw' had ob ooff hp hb hg hE)
    have := gzd_invCore_init hE hS
    rw [hg] at this
    exact ⟨this, rfl⟩

end Zlib.Proof.GzreadDc
