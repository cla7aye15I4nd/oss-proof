import Libpsl.Proof.Spec
import SepLogic
import SepLogic.Run
import VCGen.LocalBuf

/-! Source-level verification for libpsl's ASCII helper functions. -/

namespace Libpsl.Proof

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic VCGen VCGen.Call Libpsl.Spec Libpsl.Psl
open scoped SepLogic.Stepper

set_option maxRecDepth 2000000

private theorem readFramePtr {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler}
    {n : Nat} {b : BlockId} {off : Int64} {pty el : CTy} {sk : ScalarKind}
    {v : Val} {fs : List ExprFrame} {ctx : ExprCtx}
    {mods : ModSet} {env : Env} {blks : List BlockId} {m : Mem} {os : OSState} {k : Cont}
    (hpty : pty.unqual = .ptr el) (hsk : scalarKind? el = some sk)
    (hmods : mods.conflicts b off (sizeofTy prog.tags el) = false)
    (hrd : readVal prog.tags m b off el = some v)
    (hk : SafeN prog cfg ext n
      (.running (.expr (.ret (.rval v el.decay) fs) ctx mods) env blks m os k)) :
    SafeN prog cfg ext n
      (.running (.expr (.ret (.rval (.ptr b off) pty) (.derefF .rval :: fs)) ctx mods)
        env blks m os k) := by
  refine SafeN.of_exprPure ?_ hk
  unfold stepExprPure
  simp [hpty, readPlace_scalar hsk hmods hrd]

private theorem readI8Byte {tags : TypeEnv} {m : Mem} {b : BlockId} {off : Int64}
    {blk : Block} {q : Nat} {u : UInt8} (hb : m.blocks b = some blk)
    (hoff : off.toInt = (q : Int)) (hbyte : blk.bytes q = .byte u)
    (hsize : q + 1 ≤ blk.size) :
    Sem.readVal tags m b off (.int .i8) = some (.int .i8 u.toBitVec) := by
  have hzero : 0 ≤ off.toInt := by rw [hoff]; omega
  have hal : Mem.isAligned blk off 1 = true := by
    rw [isAligned_iff]
    refine ⟨hzero, by decide, ?_⟩
    have hnat : off.toInt.toNat = q := by rw [hoff]; simp
    rw [hnat]
    exact Nat.mod_one _
  have hin : Mem.inBounds blk off 1 = true := by
    rw [inBounds_iff]
    refine ⟨hzero, ?_⟩
    have hnat : off.toInt.toNat = q := by rw [hoff]; simp
    rw [hnat]
    exact hsize
  have hrd : m.readBytes b off 1 = some [.byte u] := by
    rw [readBytes_of_bounds hb hin]
    have hnat : off.toInt.toNat = q := by rw [hoff]; simp
    rw [hnat]
    simp [hbyte]
  have hdecode' : Mem.decodeInt .i8 [.byte u] =
      some (BitVec.ofNat IntKind.i8.bits u.toNat) := by
    unfold Mem.decodeInt
    simp only [List.length_singleton, IntKind.bytes, IntKind.bits, beq_self_eq_true,
      guard_true, Mem.decodeInt.go, Nat.shiftLeft_zero, Nat.zero_or, bind, Option.bind]
    rfl
  have hv : BitVec.ofNat IntKind.i8.bits u.toNat = u.toBitVec := by
    apply BitVec.eq_of_toNat_eq
    have hu : u.toNat < 2 ^ IntKind.i8.bits := by
      simpa [IntKind.bits] using u.toBitVec.isLt
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hu]
    rfl
  have hbytes : IntKind.i8.bytes = 1 := by decide
  unfold Sem.readVal
  simp only [CTy.unqual, CTy.intKind?, hb, hbytes, IntKind.align, hal, guard_true, hrd,
    hdecode', bind, Option.bind]
  exact congrArg some (congrArg (Val.int .i8) hv)

private theorem u8_bitvec_zero (u : UInt8) : u.toBitVec = 0 ↔ u = 0 := by
  constructor
  · intro h
    apply UInt8.eq_of_toBitVec_eq
    apply BitVec.eq_of_toNat_eq
    simpa [UInt8.toNat_toBitVec] using congrArg BitVec.toNat h
  · rintro rfl
    rfl

structure StrG where
  b : BlockId
  o : Int
  n : Nat

structure BufG where
  b : BlockId
  o : Int
  len : Nat

/-- The bytes in `[o,o+n)` are nonzero and a NUL byte follows at `o+n`. -/
def FStr (F : PMem) (b : BlockId) (o : Int) (n : Nat) : Prop :=
  0 ≤ o ∧ ∃ blk, F b = some blk ∧ o.toNat + n < blk.size ∧
    blk.bytes (o.toNat + n) = .byte 0 ∧
    ∀ i, i < n → ∃ x : UInt8, blk.bytes (o.toNat + i) = .byte x ∧ x ≠ 0

theorem FStr.block {F : PMem} {b : BlockId} {o : Int} {n : Nat}
    (h : FStr F b o n) : ∃ blk, F b = some blk ∧ o.toNat + n < blk.size := by
  obtain ⟨_, blk, hb, hsz, _, _⟩ := h
  exact ⟨blk, hb, hsz⟩

theorem FStr.byteAt {F : PMem} {b : BlockId} {o : Int} {n q : Nat}
    (h : FStr F b o n) (hlo : o.toNat ≤ q) (hhi : q ≤ o.toNat + n) :
    ∃ x : UInt8, (∃ blk, F b = some blk ∧ blk.bytes q = .byte x) ∧
      (x = 0 ↔ q = o.toNat + n) := by
  obtain ⟨_, blk, hb, _, hz, hnz⟩ := h
  by_cases hq : q = o.toNat + n
  · subst q
    exact ⟨0, ⟨blk, hb, hz⟩, by simp⟩
  · have hq' : q < o.toNat + n := by omega
    obtain ⟨x, hx, hx0⟩ := hnz (q - o.toNat) (by omega)
    have hxq : blk.bytes q = .byte x := by
      simpa only [show o.toNat + (q - o.toNat) = q by omega] using hx
    exact ⟨x, ⟨blk, hb, hxq⟩, by simp [hx0, hq]⟩

theorem FStr.roByteBuf {m : Mem} {atoms : List HProp} {F : PMem}
    {b : BlockId} {o : Int} {n : Nat} (hstr : FStr F b o n) (hS : St m atoms F) :
    VCGen.ROByteBuf m b o.toNat (o.toNat + n + 1) := by
  obtain ⟨hpos, blk, hF, hlen, hzero, hnonzero⟩ := hstr
  have hmem := hS.frame_block hF
  refine ⟨blk, hmem, by omega, by omega, ?_⟩
  intro i hlo hhi
  by_cases hi : i = o.toNat + n
  · subst hi
    exact ⟨0, hzero⟩
  · have hi' : i < o.toNat + n := by omega
    obtain ⟨x, hx, hxne⟩ := hnonzero (i - o.toNat) (by omega)
    have hix : o.toNat + (i - o.toNat) = i := by omega
    exact ⟨x, hix ▸ hx⟩

private theorem FStr.readI8 {tags : TypeEnv} {m : Mem} {atoms : List HProp} {F : PMem}
    {b : BlockId} {o q : Int} {n : Nat} (hstr : FStr F b o n) (hS : St m atoms F)
    (hlo : o ≤ q) (hhi : q ≤ o + n) :
    ∃ u : UInt8,
      Sem.readVal tags m b (Int64.ofInt q) (.int .i8) = some (.int .i8 u.toBitVec) ∧
      (u.toBitVec = 0 ↔ q = o + n) := by
  have hpos := hstr.1
  have hlo' : o.toNat ≤ q.toNat := by omega
  have hhi' : q.toNat ≤ o.toNat + n := by omega
  obtain ⟨u, ⟨blk, hF, hbyte⟩, hzero⟩ := hstr.byteAt hlo' hhi'
  have hmem := hS.frame_block hF
  have hqbound : q.toNat < blk.size := by
    obtain ⟨blk0, hF0, hsize⟩ := hstr.block
    have heq : blk0 = blk := Option.some.inj (hF0.symm.trans hF)
    subst blk0
    omega
  have hq64 : q < 2 ^ 63 := by
    have hlt := blk.sizeLt
    rw [ptrDiffLimit_val] at hlt
    have hnat : q.toNat < 2 ^ 63 := Nat.lt_trans hqbound hlt
    have hqnonneg : 0 ≤ q := by omega
    have hqeq : (q.toNat : Int) = q := Int.toNat_of_nonneg hqnonneg
    rw [← hqeq]
    exact_mod_cast hnat
  have hoff : (Int64.ofInt q).toInt = q := int64_ofInt_toInt (by omega) hq64
  have hsize : q.toNat + 1 ≤ blk.size := by omega
  have hoffNat : (Int64.ofInt q).toInt = (q.toNat : Int) := by
    rw [hoff]
    exact (Int.toNat_of_nonneg (show 0 ≤ q by omega)).symm
  have hread := readI8Byte (tags := tags) hmem hoffNat hbyte hsize
  have hzero' : u.toBitVec = 0 ↔ q = o + n := by
    rw [u8_bitvec_zero, hzero]
    have hqeq : (q.toNat : Int) = q := Int.toNat_of_nonneg (by omega)
    have hoeq : (o.toNat : Int) = o := Int.toNat_of_nonneg hpos
    constructor
    · intro h
      have h' : (q.toNat : Int) = (o.toNat : Int) + n := by exact_mod_cast h
      rw [hqeq, hoeq] at h'
      exact h'
    · intro h
      have h' : (q.toNat : Int) = (o.toNat : Int) + n := by rw [hqeq, hoeq, h]
      exact_mod_cast h'
  exact ⟨u, hread, hzero'⟩

/-- A caller-owned readable byte span; only the requested interval is required initialized. -/
def FSpan (F : PMem) (b : BlockId) (first stop : Nat) : Prop :=
  first ≤ stop ∧ ∃ blk, F b = some blk ∧ stop ≤ blk.size ∧
    ∀ i, first ≤ i → i < stop → ∃ x : UInt8, blk.bytes i = .byte x

theorem FStr.span {F : PMem} {b : BlockId} {o : Int} {n : Nat}
    (h : FStr F b o n) : FSpan F b o.toNat (o.toNat + n + 1) := by
  obtain ⟨_, blk, hb, hsize, hzero, hnonzero⟩ := h
  refine ⟨by omega, blk, hb, by omega, ?_⟩
  intro i hlo hhi
  by_cases hi : i = o.toNat + n
  · subst hi
    exact ⟨0, hzero⟩
  · have hi' : i < o.toNat + n := by omega
    obtain ⟨x, hx, _⟩ := hnonzero (i - o.toNat) (by omega)
    have hix : o.toNat + (i - o.toNat) = i := by omega
    exact ⟨x, hix ▸ hx⟩

theorem FSpan.byteAt {F : PMem} {b : BlockId} {lo hi i : Nat}
    (h : FSpan F b lo hi) (hlo : lo ≤ i) (hhi : i < hi) :
    ∃ blk x, F b = some blk ∧ blk.bytes i = .byte x := by
  obtain ⟨_, blk, hb, _, hread⟩ := h
  obtain ⟨x, hx⟩ := hread i hlo hhi
  exact ⟨blk, x, hb, hx⟩

theorem FSpan.roByteBuf {m : Mem} {atoms : List HProp} {F : PMem}
    {b : BlockId} {lo hi : Nat} (hspan : FSpan F b lo hi) (hS : St m atoms F) :
    VCGen.ROByteBuf m b lo hi := by
  obtain ⟨_, blk, hF, hsize, hread⟩ := hspan
  have hmem := hS.frame_block hF
  refine ⟨blk, hmem, by omega, by omega, ?_⟩
  intro i hlo hhi
  exact hread i hlo hhi

theorem FSpan.readU8 {tags : TypeEnv} {m : Mem} {atoms : List HProp} {F : PMem}
    {b : BlockId} {lo hi q : Nat} (hspan : FSpan F b lo hi)
    (hS : St m atoms F) (hlo : lo ≤ q) (hhi : q < hi) :
    ∃ u : UInt8,
      Sem.readVal tags m b (Int64.ofInt (q : Int)) (.int .u8) = some (.int .u8 u.toBitVec) := by
  have hbuf := hspan.roByteBuf hS
  have hqNat : (q : Int) < 2 ^ 63 := by
    obtain ⟨_, blk, _, hsz, _⟩ := hspan
    have hlt := blk.sizeLt
    rw [ptrDiffLimit_val] at hlt
    have hlt' : q < blk.size := by omega
    exact_mod_cast Nat.lt_trans hlt' hlt
  have hoff : (Int64.ofInt (q : Int)).toInt = (q : Int) :=
    int64_ofInt_toInt (by omega) (by exact_mod_cast hqNat)
  have hbyte := hbuf.readByte (tags := tags) (el := .int .u8)
    (off := Int64.ofInt (q : Int)) (pos := q)
    (by rw [hoff]) (by omega) (by omega) rfl
  exact hbyte

def strIsAsciiSpec : FnSpec where
  paramTys := [.ptr (.const_ (.int .i8))]
  retTy := .int .i32
  ghost := StrG
  pre := fun g args h => args = [.ptr g.b (Int64.ofInt g.o)] ∧ sepList [] h
  ro := fun g _ F => FStr F g.b g.o g.n
  post := fun _ _ rv h => (∃ r : BitVec 32, rv = .int .i32 r) ∧ sepList [] h

def memIsAsciiSpec : FnSpec where
  paramTys := [.ptr (.const_ (.int .i8)), .typedef "size_t" (.int .u64)]
  retTy := .int .i32
  ghost := BufG
  pre := fun g args h =>
    (∃ n : BitVec 64, args = [.ptr g.b (Int64.ofInt g.o), .int .u64 n] ∧
      0 ≤ g.o ∧ g.o.toNat + n.toNat ≤ g.len) ∧ sepList [] h
  ro := fun g _ F => FSpan F g.b g.o.toNat g.len
  post := fun _ _ rv h => (∃ r : BitVec 32, rv = .int .i32 r) ∧ sepList [] h

private structure WalkV (o : Int) (n : Nat) where
  q : Int
  bounds : o ≤ q ∧ q ≤ o + n

open Lean Elab Tactic Meta in
elab "c_fail_at_while" : tactic => withMainContext do
  let target := (← instantiateMVars (← getMainTarget)).consumeMData.headBeta
  let args := target.getAppArgs
  if target.isAppOf ``C99.Logic.SafeN && args.size == 5 then
    let state ← whnf args[4]!
    if state.isAppOf ``C99.Sem.RunState.running then
      let control ← whnf state.getAppArgs[0]!
      if control.isAppOf ``C99.Sem.Control.stmt then
        let stmt ← whnf control.getAppArgs[0]!
        if stmt.isAppOf ``C99.CStmt.whileStmt then
          throwError "at a while statement"

macro "c_to_loop" : tactic => `(tactic| repeat (c_fail_at_while; c_logic_step))

def isspaceAsciiSpec : FnSpec where
  paramTys := [CTy.const_ (CTy.int .i8)]
  retTy := CTy.int .i32
  ghost := BitVec 8
  pre := fun c args => hpure (args = [.int .i8 c])
  post := fun c _ rv h => (∃ r : BitVec 32,
    rv = .int .i32 r ∧ (c = 0 → r = 0)) ∧ sepList [] h

/-- The helper returns an `int` and, in particular, returns zero for the NUL byte. -/
theorem isspace_ascii_body {prog : Prog} {ext : ExtHandler} {G : PMem} {n : Nat} :
    BodyValid prog strictPointerConfig ext G n "isspace_ascii" pslTU_fn_isspace_ascii
      isspaceAsciiSpec := by
  c_intro
  change args = [.int .i8 g] ∧ h = PMem.empty at hpre
  obtain ⟨rfl, rfl⟩ := hpre
  have hparams : pslTU_fn_isspace_ascii.params.map (·.ty) = isspaceAsciiSpec.paramTys := rfl
  have hscalar : AllScalar pslTU_fn_isspace_ascii.params := by
    simp only [pslTU_fn_isspace_ascii, AllScalar]
    exact ⟨⟨.int .i8, rfl⟩, True.intro⟩
  have hheap : sepList [] PMem.empty := rfl
  refine body_enter (prog := prog) (cfg := strictPointerConfig) (ext := ext) (n := n)
    (f := "isspace_ascii") (fn := pslTU_fn_isspace_ascii) (S := isspaceAsciiSpec)
    (atoms0 := []) hparams rfl hscalar hco hH hheap ?_
  intro m1 hS
  simp only [pslTU_fn_isspace_ascii] at hS ⊢
  simp [paramSlotsC] at hS
  simp [paramEnv] at ⊢
  c_safe_run
  all_goals c_exit (fun h' howned => by
    refine ⟨⟨_, rfl, ?_⟩, by simpa [sepList, emp, removeAt] using howned⟩
    intro hz
    subst g
    simp [cmpOrd, IntKind.usualArith, IntKind.promote, IntKind.rank, IntKind.bits,
      IntKind.signed] at *
    try first
      | exact absurd ‹(BitVec.toInt (0 : BitVec 8)).bmod 4294967296 = 32› (by decide)
      | exact absurd ‹(BitVec.toInt (0 : BitVec 8)).bmod 4294967296 = 9› (by decide)
      | exact absurd ‹(BitVec.toInt (0 : BitVec 8)).bmod 4294967296 = 13› (by decide)
      | rfl)

/-- The verified body supplies an importable source contract. -/
theorem isspace_ascii_fnValid {prog : Prog} {ext : ExtHandler} {G : PMem} {n : Nat}
    (found : prog.fns "isspace_ascii" = some pslTU_fn_isspace_ascii) :
    FnValid prog strictPointerConfig ext G n "isspace_ascii" isspaceAsciiSpec :=
  FnValid.ofBody found ⟨rfl, rfl, rfl⟩ (fun i => isspace_ascii_body (n := i)) n

/-- `isspace_ascii` only compares its argument and returns an `int`. -/
theorem isspace_ascii_vcFn (prog : Prog) :
    vcFn prog strictPointerConfig (noSpecs prog) pslTU_fn_isspace_ascii
      (annotateCStmt {} pslTU_fn_isspace_ascii.body)
      (fun _ _ _ => True)
      (fun m os _ rv m' os' => m' = m ∧ os' = os ∧ ∃ r, rv = .int .i32 r) := by
  intro m os args hvt hlen hpre
  simp only [pslTU_fn_isspace_ascii] at hlen hvt
  match args, hlen with
  | [], hlen => simp at hlen
  | [arg], _ =>
    have harg := hvt ⟨{ name := "c", ty := (CTy.int IntKind.i8).const_ }, arg⟩ (by simp)
    simp [ValScalarTyped, CTy.unqual] at harg
    obtain ⟨c, rfl⟩ := harg
    dsimp only [pslTU_fn_isspace_ascii, annotateCStmt, annotateCStmtAux,
      annotateCStmtListAux, fnEntryState, fnEntryPost, List.length_cons,
      List.length_nil, List.take_succ_cons, List.take_zero, List.zip,
      List.zipWith, List.reverse, List.reverseAux, List.map]
    vc_unfold
    vc_unfold
    vc_unfold
    vc_unfold
    vc_unfold
    all_goals simp <;> try omega

set_option maxHeartbeats 1500000 in
/-- The source loop reads through the terminating NUL and increments only while a byte remains. -/
theorem str_is_ascii_body {p : Prog} {ext : ExtHandler} {G : PMem} {n : Nat} :
    BodyValid p strictPointerConfig ext G n "str_is_ascii" pslTU_fn_str_is_ascii strIsAsciiSpec := by
  c_intro
  obtain ⟨b, o, length⟩ := g
  obtain ⟨rfl, hl⟩ := hpre
  have buf : FStr F b o length := hro
  refine body_enter (prog := p) (cfg := strictPointerConfig) (ext := ext) (n := n)
    (f := "str_is_ascii") (fn := pslTU_fn_str_is_ascii) (S := strIsAsciiSpec)
    (atoms0 := []) rfl rfl ⟨⟨_, rfl⟩, trivial⟩ hco hH hl ?_
  intro m1 hS
  simp only [pslTU_fn_str_is_ascii] at hS ⊢
  simp [paramSlotsC] at hS
  simp [paramEnv]
  c_logic_step
  c_logic_step
  c_safe_loop (fun a : WalkV o length => [slot _ _ _ _ (some (.ptr b (Int64.ofInt a.q)))]) ⟨o, by omega, by omega⟩
  obtain ⟨q, low, high⟩ := a
  dsimp only at hS
  rename_i loopMem loopOS
  c_safe_run
  obtain ⟨u, hread, hzero⟩ := buf.readI8 (tags := p.tags) hS low high
  apply readFramePtr (el := .const_ (.int .i8)) rfl rfl rfl ((readVal_unqual _ _ _ _ (.const_ (.int .i8))).symm.trans hread)
  apply SafeN.log_and_int
  · intro hnz
    have hqpos : 0 ≤ q := Int.le_trans buf.1 low
    obtain ⟨y, hy⟩ := buf.span.readU8 (tags := p.tags) (q := q.toNat) hS (by omega) (by omega)
    rw [Int.toNat_of_nonneg hqpos] at hy
    c_safe_run
    apply readFramePtr rfl rfl rfl hy
    c_safe_run
    · have hne : u.toBitVec ≠ 0 := fun heq => hnz (by rw [heq]; rfl)
      have hnext : q + 1 ≤ o + length := by
        have hh := mt hzero.mpr hne
        omega
      obtain ⟨blk, hblk, hsize⟩ := buf.block
      have hlim := blk.sizeLt
      rw [ptrDiffLimit_val] at hlim
      have horig := buf.1
      have hqbound : q + 1 ≤ (blk.size : Int) := by omega
      have hq63 : q < 2 ^ 63 := by omega
      have hoff := int64_ofInt_toInt (x := q) (by omega) hq63
      have hadd : evalPtrAdd strictPointerConfig p.tags loopMem (.ptr b (Int64.ofInt q))
          (.const_ (.int .i8)) 1 = some (.ptr b (Int64.ofInt (q + 1))) := by
        have hwidth : sizeofTy p.tags (.const_ (.int .i8)) = 1 := by
          rw [← sizeofTy_unqual]
          exact sizeofTy_int p.tags .i8
        simp [evalPtrAdd, hS.frame_block hblk, hoff, hwidth,
          show 0 ≤ q + 1 by omega, hqbound, Option.bind]
      apply SafeN.inc_dec (hS := hS) (i := 0) (nv := .ptr b (Int64.ofInt (q + 1)))
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · change (evalPtrAdd strictPointerConfig p.tags _ _ _ 1).map _ = _
        rw [hadd]
        rfl
      · trivial
      · exact .inr ⟨rfl, rfl⟩
      · clear hS
        intro m2 hS
        apply SafeN.discard
        apply SafeN.of_det rfl
        c_safe_continue ⟨q + 1, by omega, hnext⟩
    · c_safe_run
      apply readFramePtr (el := .const_ (.int .i8)) rfl rfl rfl
        ((readVal_unqual _ _ _ _ (.const_ (.int .i8))).symm.trans hread)
      c_safe_run
      c_exit (fun _ hl => ⟨⟨_, rfl⟩, hl⟩)
  · intro hz
    c_safe_run
    apply readFramePtr (el := .const_ (.int .i8)) rfl rfl rfl
      ((readVal_unqual _ _ _ _ (.const_ (.int .i8))).symm.trans hread)
    c_safe_run
    c_exit (fun _ hl => ⟨⟨_, rfl⟩, hl⟩)


theorem str_is_ascii_fnValid {prog : Prog} {ext : ExtHandler} {G : PMem} {n : Nat}
    (found : prog.fns "str_is_ascii" = some pslTU_fn_str_is_ascii) :
    FnValid prog strictPointerConfig ext G n "str_is_ascii" strIsAsciiSpec :=
  FnValid.ofBody found ⟨rfl, rfl, rfl⟩ (fun i => str_is_ascii_body (n := i)) n

/-- Hexadecimal decoding yields a digit or -1. A NUL ends the caller’s scan. -/
def hexvalSpec : FnSpec where
  paramTys := [.int .u32]
  retTy := .int .i32
  ghost := BitVec 32
  pre := fun c args h => args = [.int .u32 c] ∧ sepList [] h
  post := fun c _ rv h => (∃ r : BitVec 32, rv = .int .i32 r ∧ -1 ≤ r.toInt ∧ r.toInt ≤ 15 ∧
    (c = 0 → r.toInt = -1)) ∧ sepList [] h

set_option maxHeartbeats 1500000 in
theorem hexval_body {p : Prog} {ext : ExtHandler} {G : PMem} {n : Nat} :
    BodyValid p strictPointerConfig ext G n "hexval" pslTU_fn_hexval hexvalSpec := by
  intro args argVals (g : BitVec 32) h F m os env blks fs ctx k hco hpre hro hH hG hk
  obtain ⟨rfl, hl⟩ := hpre
  refine body_enter (prog := p) (cfg := strictPointerConfig) (ext := ext) (n := n)
    (f := "hexval") (fn := pslTU_fn_hexval) (S := hexvalSpec)
    (atoms0 := []) rfl rfl ⟨⟨_, rfl⟩, trivial⟩ hco hH hl ?_
  intro m1 hS
  simp only [pslTU_fn_hexval] at hS ⊢
  simp [paramSlotsC] at hS
  simp [paramEnv]
  c_safe_run
  all_goals try (c_safe_assign_op; c_safe_run)
  all_goals c_exit (fun _ own => by
    refine ⟨⟨_, rfl, ?_⟩, by simpa [sepList, emp, removeAt, replaceAt] using own⟩
    clear hk hS hco hro
    c_norm at *
    all_goals
      have hor : (g ||| 32#32).toNat = g.toNat ||| 32 := by rfl
      try erw [hor] at hc
      simp only [bmod_4294967296] at *
      refine ⟨by omega, by omega, ?_⟩
      rintro rfl
      first | exact absurd hc (by decide) | decide)
theorem hexval_fnValid {p : Prog} {ext : ExtHandler} {G : PMem} {n : Nat}
    (found : p.fns "hexval" = some pslTU_fn_hexval) :
    FnValid p strictPointerConfig ext G n "hexval" hexvalSpec :=
  FnValid.ofBody found ⟨rfl, rfl, rfl⟩ (fun _ => hexval_body) n

end Libpsl.Proof
