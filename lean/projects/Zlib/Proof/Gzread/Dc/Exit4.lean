import Zlib.Proof.Gzread.Dc.Exit3

/-! # `gz_decomp` (4): the non-back-edge outcomes of `inflate` (`Zlib.Proof.GzreadDcExit4`) -/

namespace Zlib.Proof.GzreadDc
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Gzread Zlib.Proof Zlib.Proof.GzlibCore
  Zlib.Proof.Gzread
set_option maxRecDepth 200000

section
variable {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} (h : InitLibzAllProps prog gEnv m0 os0)
  (userExt : ExtHandler)
  (A : FrozenCallSafeSpec prog zlibPointerConfig (zlibExt userExt) gzreadTU_fn_gz_avail
    (GzAvailPre prog gEnv m0 os0) (FrozenGzAvailPostE prog gEnv m0 os0))
  (Inf : FrozenCallSafeSpec prog zlibPointerConfig (zlibExt userExt) Zlib.Inflate.inflateTU_fn_inflate
    (InflatePre prog gEnv m0 os0) (GzrInflatePostL prog gEnv m0 os0))

/-- The remaining exit obligations after an `inflate` call, at the exit state `(mD, osD, gwD)`: the three
`gz_error` breaks, the `junk == 1` trailer, and the `Z_STREAM_END` read-budget clause. -/
structure GzdInflExits (strict : Bool) (m : Mem) (os : OSState) (gwE : GzWitness) (had : Nat) (ob : BlockId)
    (ooff : Int64) (n : Nat) (mD : Mem) (osD : OSState) (gwD : GzWitness) (aoutD : Nat) (r : BitVec 32) : Prop where
  err : ∀ (k : Int) (str : String), (k = 2 ∧ str = gzdCorruptStr) ∨ (k = 4 ∧ str = gzdOomStr) ∨
      (k = 3 ∧ str = gzdDataStr) → r.toInt ≠ 0 → r.toInt ≠ 1 →
    ∀ (hsz : str.utf8ByteSize + 1 < ptrDiffLimit) (sb : BlockId) (hle : mD.nextBlock ≤ sb) (base : UInt64)
      rv m'' os'', GzErrorCorePost prog gEnv m0 os0 (allocAt mD sb hle (str.utf8ByteSize + 1) 1 .ro .global base
        (fun i => .byte ((str.toUTF8[i]?).getD 0)) hsz (by decide) (Nat.mod_one _)) osD
        [.ptr gwD.gzBid 0, .int .i32 (BitVec.ofInt 32 (-k)), .ptr sb 0] rv m'' os'' →
      GzdTail (gzdCtxOf h userExt A Inf strict m os gwE.gzBid had n)
        ((gzdCtxOf h userExt A Inf strict m os gwE.gzBid had n).st (.int .i32 r) m'' os'')
  msg : r.toInt = -3 → ∀ mb, readField? prog.tags mD (.ptr gwE.gzBid gzdZ) "z_stream_s" "msg" = some (.ptr mb 0) →
    (gzdCtxOf h userExt A Inf strict m os gwE.gzBid had n).cE.pre mD osD
      [.ptr gwE.gzBid 0, .int .i32 (BitVec.ofInt 32 (-3)), .ptr mb 0] ∧
    ∀ rv m'' os'', (gzdCtxOf h userExt A Inf strict m os gwE.gzBid had n).cE.post mD osD
      [.ptr gwE.gzBid 0, .int .i32 (BitVec.ofInt 32 (-3)), .ptr mb 0] rv m'' os'' →
      GzdTail (gzdCtxOf h userExt A Inf strict m os gwE.gzBid had n)
        ((gzdCtxOf h userExt A Inf strict m os gwE.gzBid had n).st (.int .i32 r) m'' os'')
  junk : r.toInt = -3 → ∀ zvals, StructAt prog.tags mD gwE.gzBid gzdZ zStreamSchema true zvals →
    GzdJunkK prog mD gwE.gzBid zvals fun m3 =>
      GzdTail (gzdCtxOf h userExt A Inf strict m os gwE.gzBid had n)
        ((gzdCtxOf h userExt A Inf strict m os gwE.gzBid had n).st (.int .i32 (BitVec.ofInt 32 0)) m3 osD)
  fin : r.toInt = 1 → had - aoutD = 0 → GzdBudCl prog.tags m os gwE mD osD

theorem gzd_oblD_exit {strict : Bool} {m : Mem} {os : OSState} {gwE : GzWitness} {had : Nat} {ob : BlockId}
    {ooff : Int64} {n : Nat} (hE : GzdEntry prog gEnv m0 os0 m os gwE had ob ooff)
    {mD : Mem} {osD : OSState} {gwD : GzWitness} {aoutD : Nat}
    (hX : GzdExitSt prog gEnv m0 os0 m os gwE had ob ooff mD osD gwD aoutD)
    (hhow : readIntField? prog.tags mD (.ptr gwE.gzBid 0) "gz_state" "how" = some 2)
    (hb : strict = true → osD.readBudget.isSome = true)
    {r : BitVec 32} (hrn : r.toInt ≠ 0)
    (hcls : r.toInt = 0 ∨ r.toInt = 1 ∨ r.toInt = 2 ∨ r.toInt = -2 ∨ r.toInt = -3 ∨ r.toInt = -4)
    (IX : GzdInflExits h userExt A Inf strict m os gwE had ob ooff n mD osD gwD aoutD r) :
    GzdOblD (gzdCtxOf h userExt A Inf strict m os gwE.gzBid had n) r mD osD := by
  have hg : gwD.gzBid = gwE.gzBid := hX.2.1.1.2.2.1
  obtain ⟨sz, hsz0, _⟩ := hE.2.1
  have hszD : readNatField? prog.tags mD (.ptr gwD.gzBid 0) "gz_state" "size" = some sz := by
    rw [hg, hX.2.2.2.2.2.2.2.2.1]; exact hsz0
  have hEr := gzd_readsE h hX.1 hszD (by omega)
  rw [hg] at hEr
  obtain ⟨vals, zvals, j, msgv, h1, h2, h3, h4, h5, h6, h7⟩ := hEr
  have hcall : ∀ (k : Int) (str : String), (k = 2 ∧ str = gzdCorruptStr) ∨ (k = 4 ∧ str = gzdOomStr) ∨
      (k = 3 ∧ str = gzdDataStr) → r.toInt ≠ 1 →
      GzdErrCall (gzdCtxOf h userExt A Inf strict m os gwE.gzBid had n).cE mD osD gwE.gzBid k str fun m'' os'' =>
        GzdTail (gzdCtxOf h userExt A Inf strict m os gwE.gzBid had n)
          ((gzdCtxOf h userExt A Inf strict m os gwE.gzBid had n).st (.int .i32 r) m'' os'') := by
    intro k str hks hr1n
    have hlit : (∀ i < str.utf8ByteSize, (str.toUTF8[i]?).getD 0 ≠ 0) ∧
        (str.toUTF8[str.utf8ByteSize]?).getD 0 = 0 := by
      rcases hks with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩
      · exact gzd_lits_ok.2.1
      · exact gzd_lits_ok.2.2.1
      · exact gzd_lits_ok.2.2.2
    have C := gzd_errCall_of h userExt A Inf (m := m) (os := os) (had := had) (n := n) (gz := gwE.gzBid) (k := k) hb hX.1
      hlit.1 hlit.2
      (IX.err k str hks hrn hr1n)
    rw [hg] at C
    exact C
  refine ⟨fun hh => hcall 2 gzdCorruptStr (Or.inl ⟨rfl, rfl⟩) (by omega),
    fun hh => hcall 4 gzdOomStr (Or.inr (Or.inl ⟨rfl, rfl⟩)) (by omega),
    fun n2 n2' n4 => ⟨vals, zvals, j, msgv, h1, h2, h3, h4, h5, h6, h7, fun n3 => ?_, fun h3' _ => IX.junk h3' zvals h5,
      fun h3' _ _ => hcall 3 gzdDataStr (Or.inr (Or.inr ⟨rfl, rfl⟩)) (by omega), fun h3' _ mb hmb => ?_⟩⟩
  · have hr1 : r.toInt = 1 := by omega
    obtain ⟨hr32, h32⟩ := gzd_readU32_strm h (Or.inr rfl) hX.2.2.1
    refine ⟨aoutD, hr32, h32, fun _ h => absurd hr1 h, fun _ => ?_⟩
    exact gzd_tail_of _ h (gzd_tailObl_exit h userExt A Inf hE hX ⟨2, hhow, Or.inr rfl⟩
      (fun h0 => absurd h0 hrn) IX.fin)
  · subst hmb
    exact IX.msg h3' mb h6

/-- The `infl` exits from the exit obligations `GzdInflExits` at the post-`inflate` exit states. -/
theorem gzd_exit_infl {strict : Bool} {m : Mem} {os : OSState} {gwE : GzWitness} {had : Nat} {ob : BlockId}
    {ooff : Int64} {n : Nat} (hE : GzdEntry prog gEnv m0 os0 m os gwE had ob ooff)
    {mC : Mem} {osC : OSState} {gwC : GzWitness} {aoutC ainC : Nat}
    (hSC : GzdState prog gEnv m0 os0 m os gwE had ob ooff mC osC gwC aoutC)
    (hainC : readNatField? prog.tags mC (.ptr gwE.gzBid 136) "z_stream_s" "avail_in" = some ainC) (hpos : 0 < ainC)
    (hb : strict = true → osC.readBudget.isSome = true)
    {r : BitVec 32} {m' : Mem} {os' : OSState}
    (hL : GzrInflatePostL prog gEnv m0 os0 mC osC [.ptr gwE.gzBid 136, .int .i32 (BitVec.ofInt 32 0)] (.int .i32 r) m' os')
    (IX : ∀ mD gwD aoutD, (mD = m' ∨ (MemMutRange m' mD gwE.gzBid 68 72 ∧
        readIntField? prog.tags mD (.ptr gwE.gzBid 0) "gz_state" "junk" = some 0)) →
      GzdExitSt prog gEnv m0 os0 m os gwE had ob ooff mD osC gwD aoutD →
      readIntField? prog.tags mD (.ptr gwE.gzBid 0) "gz_state" "how" = some 2 →
      GzdInflExits h userExt A Inf strict m os gwE had ob ooff n mD osC gwD aoutD r) :
    (r.toInt ≠ 0 → GzdOblJ (gzdCtxOf h userExt A Inf strict m os gwE.gzBid had n) r m' os') ∧
    (r.toInt = 0 → readNatField? prog.tags m' (.ptr gwE.gzBid 136) "z_stream_s" "avail_out" = some 0 →
      ∀ m'', MemMutRange m' m'' gwE.gzBid 68 72 →
        readIntField? prog.tags m'' (.ptr gwE.gzBid 0) "gz_state" "junk" = some 0 →
        GzdTail (gzdCtxOf h userExt A Inf strict m os gwE.gzBid had n)
          ((gzdCtxOf h userExt A Inf strict m os gwE.gzBid had n).st (.int .i32 r) m'' os')) := by
  obtain ⟨ao', hao', hle', hcls⟩ := gzd_inflate_aout hSC.2.2.1 hainC hL
  have hcls' := hcls hpos hSC.2.2.2.1
  obtain ⟨hos, gwJ, hXJ, hhowJ⟩ := gzd_exitSt_inflate h hE hSC hainC hL hao'
  subst hos
  have hhad : 0 < had := hE.2.2.2.2.2.1
  refine ⟨fun hrn => ?_, fun hr0 hz m'' hmut hj => ?_⟩
  · obtain ⟨sz, hsz0, _⟩ := hE.2.1
    have hgJ : gwJ.gzBid = gwE.gzBid := hXJ.2.1.1.2.2.1
    have hszJ : readNatField? prog.tags m' (.ptr gwJ.gzBid 0) "gz_state" "size" = some sz := by
      rw [hgJ, hXJ.2.2.2.2.2.2.2.2.1]; exact hsz0
    obtain ⟨vals, _, _, _, hsat, _⟩ := gzd_readsE h hXJ.1 hszJ (by omega)
    rw [hgJ] at hsat
    obtain ⟨hr32, h32⟩ := gzd_readU32_strm h (Or.inr rfl) hao'
    refine ⟨ao', vals, hr32, h32, hsat, fun hlt m3 hs3 hmut3 => ?_, fun _ =>
      gzd_oblD_exit h userExt A Inf hE hXJ hhowJ hb hrn hcls' (IX m' gwJ ao' (Or.inl rfl) hXJ hhowJ)⟩
    have hmut3' : MemMutRange m' m3 gwE.gzBid 68 72 := hmut3
    have hj3 : readIntField? prog.tags m3 (.ptr gwE.gzBid 0) "gz_state" "junk" = some 0 := by
      have := gzd_readInt_of_structAt hs3 (by gz_schema_field_tac : gzStateSchema.field? "junk" = some _)
        (FieldVals.set_self _ _ _)
      rw [show (BitVec.ofInt 32 0).toInt = 0 by decide] at this
      exact this
    obtain ⟨hX3, _, hGS3⟩ := gzd_exitSt_junk h hE hXJ hj3 hmut3'
    have hhow3 : readIntField? prog.tags m3 (.ptr gwE.gzBid 0) "gz_state" "how" = some 2 := by
      rw [gzd_readInt_congr (hGS3 (by decide))]; exact hhowJ
    exact gzd_oblD_exit h userExt A Inf hE hX3 hhow3 hb hrn hcls' (IX m3 gwJ ao' (Or.inr ⟨hmut3', hj3⟩) hX3 hhow3)
  · obtain ⟨hX3, _, hGS3⟩ := gzd_exitSt_junk h hE hXJ hj hmut
    have hhow3 : readIntField? prog.tags m'' (.ptr gwE.gzBid 0) "gz_state" "how" = some 2 := by
      rw [gzd_readInt_congr (hGS3 (by decide))]; exact hhowJ
    rw [hao'] at hz; cases hz
    exact gzd_tail_of _ h (gzd_tailObl_exit h userExt A Inf hE hX3 ⟨2, hhow3, Or.inr rfl⟩
      (fun _ hk => absurd hk (by omega)) (fun h1 => by rw [hr0] at h1; cases h1))

end

end Zlib.Proof.GzreadDc
