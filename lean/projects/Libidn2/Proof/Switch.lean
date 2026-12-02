import Libidn2.Proof.Common

set_option maxRecDepth 200000
set_option maxHeartbeats 1600000

/-!
# Verified Proofs for Switch & Pure Scalar APIs in `Libidn2` (17 Exports)

Covers:
- `gl/c-ctype.c` (14): `c_isalnum`, `c_isalpha`, `c_isascii`, `c_isblank`, `c_iscntrl`,
  `c_isdigit`, `c_isgraph`, `c_islower`, `c_isprint`, `c_isspace`, `c_isupper`,
  `c_isxdigit`, `c_tolower`, `c_toupper`
- `lib/error.c` (2): `idn2_strerror`, `idn2_strerror_name`
- `lib/context.c` (1): `_idn2_contexto_with_rule`
-/

namespace Libidn2.Proof.Switch

open Machine C99 C99.Sem C99.Spec C99.Proof C99.Logic VCGen.Call SepLogic.PCM
open Libidn2.Spec Libidn2.Proof.PCM Libidn2.Proof.LoopFreeTerm Libidn2.Proof.Common

/-! ## 1. Generic Switch & String-Literal Lemmas -/

def mkCases (vs : List Int) : List CStmt :=
  vs.map fun v => .caseStmt v .nop

def mkStrCases (es : List (Int × String)) (defStr : String) : List CStmt :=
  es.flatMap (fun p => [.caseStmt p.1 .nop, .returnStmt (some (.strLit p.2))]) ++
    [.defaultStmt .nop, .returnStmt (some (.strLit defStr))]

private theorem findSwitchList_cons (n : Int) (d : Bool) (hd : CStmt) (tl : List CStmt) :
    findSwitchList n d (hd :: tl) =
      match findSwitchStmt n d hd with
      | some found => some (found :: tl)
      | none => findSwitchList n d tl := rfl

private theorem findSwitchStmt_case_true (n v : Int) :
    findSwitchStmt n true (.caseStmt v .nop) = none := rfl

private theorem findSwitchStmt_case_false (n v : Int) :
    findSwitchStmt n false (.caseStmt v .nop) = if v == n then some .nop else none := by
  change (if !false && v == n then some .nop else findSwitchStmt n false .nop) = _
  cases h : (v == n) <;> rfl

private theorem findSwitchStmt_ret (n : Int) (d : Bool) (e : Option CExpr) :
    findSwitchStmt n d (.returnStmt e) = none := rfl

private theorem findSwitchTarget_block (n : Int) (ss : List CStmt) :
    findSwitchTarget n (.block ss) =
      ((findSwitchList n false ss).map CStmt.block).orElse
        (fun _ => (findSwitchList n true ss).map CStmt.block) := rfl

private theorem findSwitchList_mkCases_true (n : Int) (vs : List Int) (tail : List CStmt) :
    findSwitchList n true (mkCases vs ++ tail) = findSwitchList n true tail := by
  induction vs with
  | nil => rfl
  | cons v vs ih =>
    change findSwitchList n true (.caseStmt v .nop :: (mkCases vs ++ tail)) = _
    rw [findSwitchList_cons, findSwitchStmt_case_true]
    exact ih

private theorem findSwitchList_mkCases_false (n : Int) (vs : List Int) (tail : List CStmt)
    (htail : findSwitchList n false tail = none) :
    (n ∈ vs → ∃ rest, findSwitchList n false (mkCases vs ++ tail) = some (.nop :: mkCases rest ++ tail)) ∧
    (n ∉ vs → findSwitchList n false (mkCases vs ++ tail) = none) := by
  induction vs with
  | nil =>
    exact ⟨(fun h => by cases h), fun _ => htail⟩
  | cons v vs ih =>
    by_cases heq : v = n
    · subst heq
      constructor
      · intro _
        refine ⟨vs, ?_⟩
        change findSwitchList v false (.caseStmt v .nop :: (mkCases vs ++ tail)) = _
        rw [findSwitchList_cons, findSwitchStmt_case_false]
        simp
      · intro hnot; exact False.elim (hnot (List.Mem.head _))
    · have hne : (v == n) = false := beq_false_of_ne heq
      have hstep : findSwitchList n false (mkCases (v :: vs) ++ tail) =
          findSwitchList n false (mkCases vs ++ tail) := by
        change findSwitchList n false (.caseStmt v .nop :: (mkCases vs ++ tail)) = _
        rw [findSwitchList_cons, findSwitchStmt_case_false, hne]; rfl
      rw [hstep]
      exact ⟨fun hmem => ih.1 (by rcases List.mem_cons.mp hmem with rfl | h'; exact False.elim (heq rfl); exact h'),
             fun hnot => ih.2 (fun h => hnot (List.mem_cons_of_mem v h))⟩

private theorem wp_case_nops {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    {env : Env} {blks : List BlockId} {m : Mem} {os : OSState} {k : Cont}
    {Φ : Val → Mem → OSState → Prop}
    (rest : List Int) (s0 : CStmt) (tl : List CStmt)
    (hk : WP prog cfg ext n (.running (.stmt s0) env blks m os (.stmts tl k)) Φ) :
    WP prog cfg ext n (.running (.stmt .nop) env blks m os (.stmts (mkCases rest ++ (s0 :: tl)) k)) Φ := by
  induction rest with
  | nil =>
    exact WP.of_det rfl hk
  | cons v vs ih =>
    refine WP.of_det rfl ?_
    refine WP.of_det rfl ih

private theorem isEmpty_append_cons {α : Type _} (l : List α) (x : α) (xs : List α) :
    (l ++ x :: xs).isEmpty = false := by
  cases l <;> rfl

private theorem findSwitchList_mkStrCases_true (n : Int) (es : List (Int × String)) (defStr : String) :
    findSwitchList n true (mkStrCases es defStr) =
      some [.nop, .returnStmt (some (.strLit defStr))] := by
  induction es with
  | nil => rfl
  | cons p es ih =>
    change findSwitchList n true (.caseStmt p.1 .nop :: .returnStmt (some (.strLit p.2)) :: mkStrCases es defStr) = _
    rw [findSwitchList_cons, findSwitchStmt_case_true, findSwitchList_cons, findSwitchStmt_ret]
    exact ih

private theorem findSwitchTarget_mkStrCases (n : Int) (es : List (Int × String)) (defStr : String) :
    ∃ msg tl,
      (msg = defStr ∨ ∃ v, (v, msg) ∈ es) ∧
      findSwitchTarget n (.block (mkStrCases es defStr)) =
        some (.block (.nop :: .returnStmt (some (.strLit msg)) :: tl)) := by
  have haux : ∀ es', (∃ msg tl, (∃ v, (v, msg) ∈ es') ∧
      findSwitchList n false (mkStrCases es' defStr) =
        some (.nop :: .returnStmt (some (.strLit msg)) :: tl)) ∨
      findSwitchList n false (mkStrCases es' defStr) = none := by
    intro es'
    induction es' with
    | nil => exact Or.inr rfl
    | cons p tl ih =>
      by_cases heq : p.1 = n
      · left
        refine ⟨p.2, mkStrCases tl defStr, ⟨p.1, List.Mem.head _⟩, ?_⟩
        change findSwitchList n false (.caseStmt p.1 .nop :: .returnStmt (some (.strLit p.2)) :: mkStrCases tl defStr) = _
        rw [findSwitchList_cons, findSwitchStmt_case_false]
        simp [heq]
      · have hne : (p.1 == n) = false := beq_false_of_ne heq
        have hstep : findSwitchList n false (mkStrCases (p :: tl) defStr) =
            findSwitchList n false (mkStrCases tl defStr) := by
          change findSwitchList n false (.caseStmt p.1 .nop :: .returnStmt (some (.strLit p.2)) :: mkStrCases tl defStr) = _
          rw [findSwitchList_cons, findSwitchStmt_case_false, hne, findSwitchList_cons, findSwitchStmt_ret]; rfl
        rw [hstep]
        rcases ih with ⟨msg, rst, ⟨v, hv⟩, hfind⟩ | hnone
        · exact Or.inl ⟨msg, rst, ⟨v, List.mem_cons_of_mem p hv⟩, hfind⟩
        · exact Or.inr hnone
  rcases haux es with ⟨msg, tl, hmem, hfind⟩ | hnone
  · refine ⟨msg, tl, Or.inr hmem, ?_⟩
    rw [findSwitchTarget_block, hfind]; rfl
  · refine ⟨defStr, [], Or.inl rfl, ?_⟩
    rw [findSwitchTarget_block, hnone, findSwitchList_mkStrCases_true]; rfl

/-- Raw byte slice matching `Mem.alloc` for a C string literal `msg`. -/
private def strLitBytes (msg : String) : List MemByte :=
  (List.range (msg.utf8ByteSize + 1)).map fun i => .byte ((msg.toUTF8[i]?).getD 0)

/-- `PProp` describing a freshly allocated read-only global NUL-terminated C string at `(bid, 0)`. -/
private def StrLitProp (bid : BlockId) (msg : String) : PProp :=
  pexists fun bm =>
    ⌜bm.perm = .ro ∧ bm.kind = .global ∧ bm.size = msg.utf8ByteSize + 1 ∧ 0 < msg.utf8ByteSize⌝ ∗
    Dealloc bid (msg.utf8ByteSize + 1) .global ∗
    BlockInfo bid bm ∗
    PointsToRaw bid 0 Frac.full (strLitBytes msg)

/-- Adding a freshly allocated string-literal block via `PCMSt.alloc`. -/
private theorem pcmSt_add_strLit {m m' : Mem} {P : PProp} {F : Heaplet}
    {msg : String} {base : UInt64} {bid : BlockId}
    (hpos : 0 < msg.utf8ByteSize) (hsz : msg.utf8ByteSize + 1 < ptrDiffLimit)
    (halloc : m.alloc (msg.utf8ByteSize + 1) 1 .ro .global base
      (fun i => .byte ((msg.toUTF8[i]?).getD 0)) hsz (by decide) (Nat.mod_one _) = (bid, m'))
    (hs : PCMSt m P F) :
    PCMSt m' (P ∗ StrLitProp bid msg) F := by
  have h1 := hs.alloc (msg.utf8ByteSize + 1) 1 .ro .global base
    (fun i => .byte ((msg.toUTF8[i]?).getD 0)) hsz (by decide) (Nat.mod_one _)
  dsimp only at h1
  rw [halloc] at h1
  refine h1.conseq ?_
  have hrearr :
      Dealloc bid (msg.utf8ByteSize + 1) .global ∗
        BlockInfo bid ⟨msg.utf8ByteSize + 1, 1, .ro, .global, base⟩ ∗
        PointsToRaw bid 0 Frac.full (strLitBytes msg) ∗ P ⊢
      P ∗ (Dealloc bid (msg.utf8ByteSize + 1) .global ∗
        BlockInfo bid ⟨msg.utf8ByteSize + 1, 1, .ro, .global, base⟩ ∗
        PointsToRaw bid 0 Frac.full (strLitBytes msg)) := by pcm_cancel
  refine hrearr.trans (psep_mono_right ?_)
  exact pexists_intro ⟨msg.utf8ByteSize + 1, 1, .ro, .global, base⟩
    (psep_pure_intro_left ⟨rfl, rfl, rfl, hpos⟩ (Entails.refl _))

private theorem constCString_of_strLitProp {m : Mem} {bid : BlockId} {msg : String} {F : Heaplet}
    (hs : PCMSt m (StrLitProp bid msg) F) :
    ConstCString m (.ptr bid 0) := by
  obtain ⟨h, hP, hcF, hv⟩ := hs
  have hvH : Heaplet.ValidIn m h := ((Heaplet.ValidIn.op_iff hcF).mp hv).1
  obtain ⟨bm, h0, h1, _, rfl, ⟨⟨hperm, hkind, hsz, hpos⟩, rfl⟩,
    hDe, h2, hcD, rfl, rfl, hMeta, hBytes, hcMB, rfl, rfl, rfl⟩ := hP
  rw [Heaplet.op_empty_left] at hvH
  have hvD := (Heaplet.ValidIn.op_iff hcD).mp hvH
  have hvMB := (Heaplet.ValidIn.op_iff hcMB).mp hvD.2
  have hlen_raw : (strLitBytes msg).length = msg.utf8ByteSize + 1 := by simp [strLitBytes]
  obtain ⟨blk, hb, hblk_sz, hblk_kd⟩ := hvD.1.2.2 bid (msg.utf8ByteSize + 1) .global (by
    simp [Heaplet.deallocOnly])
  have hbm : BlockMeta.ofBlock blk = bm :=
    (hvMB.1.2.1 bid bm (by simp [Heaplet.metaOnly])).2 blk hb
  have hblk_perm : blk.perm = .ro := by rw [← hbm] at hperm; exact hperm
  have hbyte : ∀ i, i < msg.utf8ByteSize + 1 → blk.bytes i = .byte ((msg.toUTF8[i]?).getD 0) := by
    intro i hi
    have hhi : i < (strLitBytes msg).length := by omega
    have hmem := hvMB.2.1 bid i Frac.full ((strLitBytes msg)[i]'hhi) (by
      simp only [Heaplet.bytesSlice, Nat.zero_add, Nat.sub_zero, hhi, Nat.zero_le, and_self, ↓reduceDIte])
    obtain ⟨blk', hb', _, heq⟩ := hmem
    rw [hb] at hb'; injection hb' with hb'; subst hb'
    rw [heq]; simp [strLitBytes]
  have hnul : blk.bytes msg.utf8ByteSize = .byte 0 := by
    rw [hbyte msg.utf8ByteSize (by omega)]
    simp
  exact ⟨bid, blk, msg, rfl, hb, hblk_perm, hblk_kd, hpos, hblk_sz, hbyte, hnul⟩

/-! ## 2. Generic `PCMBodyValid` Theorems for Switch & Error-String Functions -/

private def i32ToBoolSpec (p : Int → Bool) : PCMFnSpec where
  paramTys := [.int .i32]
  retTy := .bool
  ghost := BitVec 32
  pre := fun bv args => ⌜args = [.int .i32 bv]⌝
  post := fun bv _ rv => ⌜rv = .int .u8 (if p bv.toInt then 1 else 0)⌝

private def i32ToI32Spec (f : Int → Int) : PCMFnSpec where
  paramTys := [.int .i32]
  retTy := .int .i32
  ghost := BitVec 32
  pre := fun bv args => ⌜args = [.int .i32 bv]⌝
  post := fun bv _ rv => ⌜∃ rv_bv : BitVec 32, rv = .int .i32 rv_bv ∧ rv_bv.toInt = f bv.toInt⌝

private def u32ToBoolSpec (p : Nat → Bool) : PCMFnSpec where
  paramTys := [.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))]
  retTy := .bool
  ghost := BitVec 32
  pre := fun bv args => ⌜args = [.int .u32 bv]⌝
  post := fun bv _ rv => ⌜rv = .int .u8 (if p bv.toNat then 1 else 0)⌝

private def strSwitchSpec : PCMFnSpec where
  paramTys := [.int .i32]
  retTy := .ptr (.const_ (.int .i8))
  ghost := BitVec 32
  pre := fun bv args => ⌜args = [.int .i32 bv]⌝
  post := fun _ _ rv => pexists fun bid => pexists fun msg => ⌜rv = .ptr bid 0⌝ ∗ StrLitProp bid msg

private theorem cctype_switch_body {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    {link : Linkage} {nm : String} (vs : List Int) (p : Int → Bool)
    (hmem : ∀ x : BitVec 32, x.toInt ∈ vs ↔ p x.toInt = true) :
    PCMBodyValid prog cfg ext n nm
      { linkage := link, retTy := .bool, name := nm, params := [⟨"c", .int .i32⟩], variadic := false,
        body := .block [.switchStmt (.var "c")
          (.block (mkCases vs ++ [.returnStmt (some (.lit 1 .i32 .none .dec none)),
                                  .defaultStmt .nop,
                                  .returnStmt (some (.lit 0 .i32 .none .dec none))]))] }
      (i32ToBoolSpec p) := by
  pcm_enter
  have ⟨heq, _hSt'⟩ := (_hSt.conseq (psep_comm _ _).mp).elim_pure_left
  clear _hSt
  injection heq with h1; cases h1
  refine WP.of_det rfl ?_
  refine WP.of_det rfl ?_
  refine WP.read_var_stackSlot (by simp) rfl rfl (by rfl) _hSt' ?_
  intro _
  have htail_none : findSwitchList _g.toInt false
      [.returnStmt (some (.lit 1 .i32 .none .dec none)),
       .defaultStmt .nop,
       .returnStmt (some (.lit 0 .i32 .none .dec none))] = none := rfl
  have hcases := findSwitchList_mkCases_false _g.toInt vs _ htail_none
  by_cases hp : p _g.toInt = true
  · obtain ⟨rest, hfind⟩ := hcases.1 ((hmem _g).mpr hp)
    have hsw : findSwitchTarget _g.toInt
        (.block (mkCases vs ++ [.returnStmt (some (.lit 1 .i32 .none .dec none)),
                                .defaultStmt .nop,
                                .returnStmt (some (.lit 0 .i32 .none .dec none))])) =
        some (.block (.nop :: mkCases rest ++
          [.returnStmt (some (.lit 1 .i32 .none .dec none)),
           .defaultStmt .nop,
           .returnStmt (some (.lit 0 .i32 .none .dec none))])) := by
      rw [findSwitchTarget_block, hfind]; rfl
    refine WP.of_det (by unfold stepDet; simp [valAsInt?, IntKind.signed, IntKind.bits, hsw]; rfl) ?_
    refine WP.of_det rfl ?_
    simp only [isEmpty_append_cons, Bool.false_eq_true, ↓reduceIte]
    refine wp_case_nops rest _ _ ?_
    refine WP.of_det rfl ?_
    refine WP.of_exprPure rfl ?_
    refine WP.return_val_pcm rfl rfl rfl rfl (PCMSt.free_stackSlot _hSt') fun hfr =>
      hk _ _ _ (PCMSt.intro_pure_only (by simp [IntKind.bits, hp]) hfr) trivial
  · have hnot : _g.toInt ∉ vs := fun h => hp ((hmem _g).mp h)
    have hnone := hcases.2 hnot
    have hsw : findSwitchTarget _g.toInt
        (.block (mkCases vs ++ [.returnStmt (some (.lit 1 .i32 .none .dec none)),
                                .defaultStmt .nop,
                                .returnStmt (some (.lit 0 .i32 .none .dec none))])) =
        some (.block [.nop, .returnStmt (some (.lit 0 .i32 .none .dec none))]) := by
      rw [findSwitchTarget_block, hnone, findSwitchList_mkCases_true]; rfl
    refine WP.of_det (by unfold stepDet; simp [valAsInt?, IntKind.signed, IntKind.bits, hsw]; rfl) ?_
    refine WP.of_det rfl ?_
    refine WP.of_det rfl ?_
    refine WP.of_det rfl ?_
    refine WP.of_exprPure rfl ?_
    refine WP.return_val_pcm rfl rfl rfl rfl (PCMSt.free_stackSlot _hSt') fun hfr =>
      hk _ _ _ (PCMSt.intro_pure_only (by simp [IntKind.bits, hp]) hfr) trivial

private theorem applyBinary_i32_sub_add {cfg : PointerConfig} {tags : TypeEnv} {m : Mem}
    (g : BitVec 32) (k : Int) (isAdd : Bool)
    (hk : (BitVec.ofInt 32 k).toInt = k)
    (hrange : -2147483648 ≤ (if isAdd then g.toInt + k else g.toInt - k) ∧
              (if isAdd then g.toInt + k else g.toInt - k) ≤ 2147483647) :
    applyBinary cfg tags m (if isAdd then .add else .sub) (.int .i32 g) (.int .i32)
        (ofIntCast .i32 k) (.int .i32) =
      some (.int .i32 (BitVec.ofInt 32 (if isAdd then g.toInt + k else g.toInt - k)), .int .i32) := by
  have hbm : g.toInt.bmod 4294967296 = g.toInt := by
    have h := congrArg BitVec.toInt (BitVec.ofInt_toInt (x := g))
    rw [BitVec.toInt_ofInt] at h; exact h
  have hkm : k.bmod 4294967296 = k := by
    rw [BitVec.toInt_ofInt] at hk; exact hk
  cases isAdd with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at hrange ⊢
    have hin : IntKind.i32.inRange (g.toInt - k) = true := by
      unfold IntKind.inRange IntKind.minVal IntKind.maxVal
      simp [IntKind.signed, IntKind.bits]; omega
    unfold applyBinary evalIntBinary ofIntCast ofIntExact
    simp [CTy.isPtr, CTy.unqual, valAsInt?, IntKind.signed, IntKind.bits, IntKind.usualArith,
      hk, hbm, hkm, hin]
  | true =>
    simp only [↓reduceIte] at hrange ⊢
    have hin : IntKind.i32.inRange (g.toInt + k) = true := by
      unfold IntKind.inRange IntKind.minVal IntKind.maxVal
      simp [IntKind.signed, IntKind.bits]; omega
    unfold applyBinary evalIntBinary ofIntCast ofIntExact
    simp [CTy.isPtr, CTy.unqual, valAsInt?, IntKind.signed, IntKind.bits, IntKind.usualArith,
      hk, hbm, hkm, hin]

private theorem cctype_shift_body {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    {link : Linkage} {nm : String} {sA sB : LitSuffix} {rA rB : LitRadix} {uA uB : Option String}
    (vs : List Int) (lo hi a b : Int)
    (hbounds : lo = a ∧ a ≥ 0 ∧ hi ≤ 127 ∧ b ≥ 0 ∧ b ≤ 127)
    (hmem : ∀ x : BitVec 32, x.toInt ∈ vs ↔ lo ≤ x.toInt ∧ x.toInt ≤ hi) :
    PCMBodyValid prog cfg ext n nm
      { linkage := link, retTy := .int .i32, name := nm, params := [⟨"c", .int .i32⟩], variadic := false,
        body := .block [.switchStmt (.var "c")
          (.block (mkCases vs ++
            [.returnStmt (some (.binary .add (.binary .sub (.var "c") (.lit a .i32 sA rA uA)) (.lit b .i32 sB rB uB))),
             .defaultStmt .nop,
             .returnStmt (some (.var "c"))]))] }
      (i32ToI32Spec (fun i => if lo ≤ i ∧ i ≤ hi then i + (b - a) else i)) := by
  pcm_enter
  have ⟨heq, _hSt'⟩ := (_hSt.conseq (psep_comm _ _).mp).elim_pure_left
  clear _hSt
  injection heq with h1; cases h1
  refine WP.of_det rfl ?_
  refine WP.of_det rfl ?_
  refine WP.read_var_stackSlot (by simp) rfl rfl (by rfl) _hSt' ?_
  intro _
  have htail_none : findSwitchList _g.toInt false
      [.returnStmt (some (.binary .add (.binary .sub (.var "c") (.lit a .i32 sA rA uA)) (.lit b .i32 sB rB uB))),
       .defaultStmt .nop,
       .returnStmt (some (.var "c"))] = none := rfl
  have hcases := findSwitchList_mkCases_false _g.toInt vs _ htail_none
  by_cases hrange : lo ≤ _g.toInt ∧ _g.toInt ≤ hi
  · obtain ⟨rest, hfind⟩ := hcases.1 ((hmem _g).mpr hrange)
    have hsw : findSwitchTarget _g.toInt
        (.block (mkCases vs ++
          [.returnStmt (some (.binary .add (.binary .sub (.var "c") (.lit a .i32 sA rA uA)) (.lit b .i32 sB rB uB))),
           .defaultStmt .nop,
           .returnStmt (some (.var "c"))])) =
        some (.block (.nop :: mkCases rest ++
          [.returnStmt (some (.binary .add (.binary .sub (.var "c") (.lit a .i32 sA rA uA)) (.lit b .i32 sB rB uB))),
           .defaultStmt .nop,
           .returnStmt (some (.var "c"))])) := by
      rw [findSwitchTarget_block, hfind]; rfl
    refine WP.of_det (by unfold stepDet; simp [valAsInt?, IntKind.signed, IntKind.bits, hsw]; rfl) ?_
    refine WP.of_det rfl ?_
    simp only [isEmpty_append_cons, Bool.false_eq_true, ↓reduceIte]
    refine wp_case_nops rest _ _ ?_
    refine WP.of_det rfl ?_
    refine WP.of_exprPure rfl ?_
    refine WP.of_exprPure rfl ?_
    refine WP.read_var_stackSlot (by simp) rfl rfl (by rfl) _hSt' ?_
    intro _
    refine WP.of_exprPure rfl ?_
    refine WP.of_exprPure rfl ?_
    have hsub_bv : (BitVec.ofInt 32 a).toInt = a := by
      rw [BitVec.toInt_ofInt, Int.bmod_def]
      have : a % (2 ^ 32 : Nat) = a := Int.emod_eq_of_lt (by omega) (by omega)
      rw [this]; split <;> omega
    have hsub_eval := applyBinary_i32_sub_add (cfg := cfg) (tags := prog.tags) (m := _m) _g a false hsub_bv (by simp; omega)
    simp only [Bool.false_eq_true, ↓reduceIte] at hsub_eval
    refine WP.of_exprPure (by unfold stepExprPure; dsimp only [CTy.decay]; rw [hsub_eval]; rfl) ?_
    refine WP.of_exprPure rfl ?_
    refine WP.of_exprPure rfl ?_
    have hsub_toInt : (BitVec.ofInt 32 (_g.toInt - a)).toInt = _g.toInt - a := by
      rw [BitVec.toInt_ofInt, Int.bmod_def]
      have : (_g.toInt - a) % (2 ^ 32 : Nat) = _g.toInt - a := Int.emod_eq_of_lt (by omega) (by omega)
      rw [this]; split <;> omega
    have hb_bv : (BitVec.ofInt 32 b).toInt = b := by
      rw [BitVec.toInt_ofInt, Int.bmod_def]
      have : b % (2 ^ 32 : Nat) = b := Int.emod_eq_of_lt (by omega) (by omega)
      rw [this]; split <;> omega
    have hadd_eval := applyBinary_i32_sub_add (cfg := cfg) (tags := prog.tags) (m := _m)
      (BitVec.ofInt 32 (_g.toInt - a)) b true hb_bv (by simp [hsub_toInt]; omega)
    simp only [↓reduceIte, hsub_toInt] at hadd_eval
    refine WP.of_exprPure (by unfold stepExprPure; dsimp only [CTy.decay]; rw [hadd_eval]; rfl) ?_
    refine WP.return_val_pcm rfl rfl (castVal_int_self (k := .i32) (ty := .int .i32) rfl rfl) rfl
      (PCMSt.free_stackSlot _hSt') fun hfr => ?_
    have hres_toInt : (BitVec.ofInt 32 (_g.toInt - a + b)).toInt = _g.toInt + (b - a) := by
      rw [BitVec.toInt_ofInt, Int.bmod_def]
      have : (_g.toInt - a + b) % (2 ^ 32 : Nat) = _g.toInt - a + b := Int.emod_eq_of_lt (by omega) (by omega)
      rw [this]; split <;> omega
    exact hk _ _ _ (PCMSt.intro_pure_only ⟨_, rfl, by simp [hrange]; exact hres_toInt⟩ hfr) trivial
  · have hnot : _g.toInt ∉ vs := fun h => hrange ((hmem _g).mp h)
    have hnone := hcases.2 hnot
    have hsw : findSwitchTarget _g.toInt
        (.block (mkCases vs ++
          [.returnStmt (some (.binary .add (.binary .sub (.var "c") (.lit a .i32 sA rA uA)) (.lit b .i32 sB rB uB))),
           .defaultStmt .nop,
           .returnStmt (some (.var "c"))])) =
        some (.block [.nop, .returnStmt (some (.var "c"))]) := by
      rw [findSwitchTarget_block, hnone, findSwitchList_mkCases_true]; rfl
    refine WP.of_det (by unfold stepDet; simp [valAsInt?, IntKind.signed, IntKind.bits, hsw]; rfl) ?_
    refine WP.of_det rfl ?_
    refine WP.of_det rfl ?_
    refine WP.of_det rfl ?_
    refine WP.read_var_stackSlot (by simp) rfl rfl (by rfl) _hSt' ?_
    intro _
    refine WP.return_val_pcm rfl rfl (castVal_int_self (k := .i32) (ty := .int .i32) rfl rfl) rfl
      (PCMSt.free_stackSlot _hSt') fun hfr =>
      hk _ _ _ (PCMSt.intro_pure_only ⟨_g, rfl, by simp [hrange]; rfl⟩ hfr) trivial

private theorem contexto_switch_body {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    {link : Linkage} (vs : List Int) (p : Nat → Bool)
    (hmem : ∀ x : BitVec 32, (x.toNat : Int) ∈ vs ↔ p x.toNat = true) :
    PCMBodyValid prog cfg ext n "_idn2_contexto_with_rule"
      { linkage := link, retTy := .bool, name := "_idn2_contexto_with_rule",
        params := [⟨"cp", .typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))⟩], variadic := false,
        body := .block [.switchStmt (.var "cp")
          (.block (mkCases vs ++ [.returnStmt (some (.lit 1 .i32 .none .dec none)), .breakStmt])),
          .returnStmt (some (.lit 0 .i32 .none .dec none))] }
      (u32ToBoolSpec p) := by
  pcm_enter
  have ⟨heq, _hSt'⟩ := (_hSt.conseq (psep_comm _ _).mp).elim_pure_left
  clear _hSt
  injection heq with h1; cases h1
  refine WP.of_det rfl ?_
  refine WP.of_det rfl ?_
  refine WP.read_var_stackSlot (by simp) rfl rfl (by rfl) _hSt' ?_
  intro _
  have htail_none : findSwitchList (_g.toNat : Int) false
      [.returnStmt (some (.lit 1 .i32 .none .dec none)), .breakStmt] = none := rfl
  have hcases := findSwitchList_mkCases_false (_g.toNat : Int) vs _ htail_none
  by_cases hp : p _g.toNat = true
  · obtain ⟨rest, hfind⟩ := hcases.1 ((hmem _g).mpr hp)
    have hsw : findSwitchTarget (_g.toNat : Int)
        (.block (mkCases vs ++ [.returnStmt (some (.lit 1 .i32 .none .dec none)), .breakStmt])) =
        some (.block (.nop :: mkCases rest ++ [.returnStmt (some (.lit 1 .i32 .none .dec none)), .breakStmt])) := by
      rw [findSwitchTarget_block, hfind]; rfl
    refine WP.of_det (by unfold stepDet; simp [valAsInt?, IntKind.signed, IntKind.bits, hsw]; rfl) ?_
    refine WP.of_det rfl ?_
    simp only [isEmpty_append_cons, Bool.false_eq_true, ↓reduceIte]
    refine wp_case_nops rest _ _ ?_
    refine WP.of_det rfl ?_
    refine WP.of_exprPure rfl ?_
    refine WP.return_val_pcm rfl rfl rfl rfl (PCMSt.free_stackSlot _hSt') fun hfr =>
      hk _ _ _ (PCMSt.intro_pure_only (by simp [IntKind.bits, hp]) hfr) trivial
  · have hnot : (_g.toNat : Int) ∉ vs := fun h => hp ((hmem _g).mp h)
    have hnone := hcases.2 hnot
    have hsw : findSwitchTarget (_g.toNat : Int)
        (.block (mkCases vs ++ [.returnStmt (some (.lit 1 .i32 .none .dec none)), .breakStmt])) = none := by
      rw [findSwitchTarget_block, hnone, findSwitchList_mkCases_true]; rfl
    refine WP.of_det (by unfold stepDet; simp [valAsInt?, IntKind.signed, IntKind.bits, hsw]; rfl) ?_
    refine WP.of_det rfl ?_
    refine WP.of_det rfl ?_
    refine WP.of_exprPure rfl ?_
    refine WP.return_val_pcm rfl rfl rfl rfl (PCMSt.free_stackSlot _hSt') fun hfr =>
      hk _ _ _ (PCMSt.intro_pure_only (by simp [IntKind.bits, hp]) hfr) trivial

private theorem applyBinary_eq_i32 {cfg : PointerConfig} {tags : TypeEnv} {m : Mem}
    (g : BitVec 32) (k : Int) (hk : (BitVec.ofInt 32 k).toInt = k) :
    applyBinary cfg tags m .eq (.int .i32 g) (.int .i32) (ofIntCast .i32 k) (.int .i32) =
      some (.int .i32 (if g.toInt = k then 1 else 0), .int .i32) := by
  have hbm : g.toInt.bmod 4294967296 = g.toInt := by
    have h := congrArg BitVec.toInt (BitVec.ofInt_toInt (x := g))
    rw [BitVec.toInt_ofInt] at h; exact h
  have hkm : k.bmod 4294967296 = k := by
    rw [BitVec.toInt_ofInt] at hk; exact hk
  unfold applyBinary evalIntBinary ofIntCast
  simp [CTy.isPtr, CTy.unqual, valAsInt?, IntKind.signed, IntKind.bits, IntKind.usualArith,
    cmpOrd, hk, hbm, hkm]

private theorem c_isblank_body {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "c_isblank"
      Gl.CCtype.sourceTU_fn_c_isblank
      (i32ToBoolSpec (fun i => decide (i = 32 ∨ i = 9))) := by
  pcm_enter
  have ⟨heq, _hSt'⟩ := (_hSt.conseq (psep_comm _ _).mp).elim_pure_left
  clear _hSt
  injection heq with h1; cases h1
  refine WP.of_det rfl ?_
  refine WP.of_det rfl ?_
  refine WP.of_exprPure rfl ?_
  refine WP.of_exprPure rfl ?_
  refine WP.read_var_stackSlot (by simp) rfl rfl (by rfl) _hSt' ?_
  intro _
  refine WP.of_exprPure rfl ?_
  refine WP.of_exprPure rfl ?_
  have h32eq := applyBinary_eq_i32 (cfg := cfg) (tags := prog.tags) (m := _m) _g 32 rfl
  by_cases h32 : _g.toInt = 32
  · simp only [h32, ↓reduceIte] at h32eq
    refine WP.of_exprPure (by unfold stepExprPure; dsimp only [CTy.decay]; rw [h32eq]; rfl) ?_
    refine WP.of_exprPure rfl ?_
    refine WP.return_val_pcm rfl rfl rfl rfl (PCMSt.free_stackSlot _hSt') fun hfr =>
      hk _ _ _ (PCMSt.intro_pure_only (by simp [IntKind.bits, h32]) hfr) trivial
  · simp only [h32, ↓reduceIte] at h32eq
    refine WP.of_exprPure (by unfold stepExprPure; dsimp only [CTy.decay]; rw [h32eq]; rfl) ?_
    refine WP.of_exprPure rfl ?_
    refine WP.of_exprPure rfl ?_
    refine WP.read_var_stackSlot (by simp) rfl rfl (by rfl) _hSt' ?_
    intro _
    refine WP.of_exprPure rfl ?_
    refine WP.of_exprPure rfl ?_
    have h9eq := applyBinary_eq_i32 (cfg := cfg) (tags := prog.tags) (m := _m) _g 9 rfl
    by_cases h9 : _g.toInt = 9
    · simp only [h9, ↓reduceIte] at h9eq
      refine WP.of_exprPure (by unfold stepExprPure; dsimp only [CTy.decay]; rw [h9eq]; rfl) ?_
      refine WP.of_exprPure rfl ?_
      refine WP.return_val_pcm rfl rfl rfl rfl (PCMSt.free_stackSlot _hSt') fun hfr =>
        hk _ _ _ (PCMSt.intro_pure_only (by simp [IntKind.bits, h9]) hfr) trivial
    · simp only [h9, ↓reduceIte] at h9eq
      refine WP.of_exprPure (by unfold stepExprPure; dsimp only [CTy.decay]; rw [h9eq]; rfl) ?_
      refine WP.of_exprPure rfl ?_
      refine WP.return_val_pcm rfl rfl rfl rfl (PCMSt.free_stackSlot _hSt') fun hfr =>
        hk _ _ _ (PCMSt.intro_pure_only (by simp [IntKind.bits, h32, h9]) hfr) trivial

/-- Generic `PCMBodyValid` for string-literal switch functions (`idn2_strerror`, `idn2_strerror_name`). -/
private theorem str_switch_body {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    {link : Linkage} {nm : String} (es : List (Int × String)) (defStr : String) (leadNop : Bool)
    (hmsgs : ∀ msg, (msg = defStr ∨ ∃ v, (v, msg) ∈ es) →
      0 < msg.utf8ByteSize ∧ msg.utf8ByteSize + 1 < ptrDiffLimit) :
    PCMBodyValid prog cfg ext n nm
      { linkage := link, retTy := .ptr (.const_ (.int .i8)), name := nm,
        params := [⟨"rc", .int .i32⟩], variadic := false,
        body := .block ((if leadNop then [.nop] else []) ++
          [.switchStmt (.var "rc") (.block (mkStrCases es defStr))]) }
      strSwitchSpec := by
  pcm_enter
  have ⟨heq, _hSt'⟩ := (_hSt.conseq (psep_comm _ _).mp).elim_pure_left
  clear _hSt
  injection heq with h1; cases h1
  have hstep_sw : ∀ (kOuter : Cont),
      kOuter.topRetTy = .ptr (.const_ (.int .i8)) →
      unwindReturnInfo [] kOuter =
        some (_env, _blks, .ptr (.const_ (.int .i8)), [_b], _fs, _ctx, _k) →
      WP prog cfg ext n
        (.running (.stmt (.switchStmt (.var "rc") (.block (mkStrCases es defStr))))
          (("rc", _b, .int .i32) :: (prog.fnStatics nm ++ prog.globalEnv)) [] _m _os
          kOuter) _Φ := by
    intro kOuter htop hunw
    refine WP.of_det rfl ?_
    refine WP.read_var_stackSlot (by simp) rfl rfl (by rfl) _hSt' ?_
    intro _
    obtain ⟨msg, tl, hmem, hfind⟩ := findSwitchTarget_mkStrCases _g.toInt es defStr
    obtain ⟨hpos, hsz⟩ := hmsgs msg hmem
    refine WP.of_det (by unfold stepDet; simp [valAsInt?, IntKind.signed, IntKind.bits, hfind]; rfl) ?_
    refine WP.of_det rfl ?_
    refine WP.of_det rfl ?_
    refine WP.of_det rfl ?_
    refine WP.of_strLit rfl hsz ?_
    intro base bid m2 halloc
    have hs2 := pcmSt_add_strLit hpos hsz halloc _hSt'
    have hrearr : (StackSlot prog.tags _b (.int .i32) (.int .i32 _g) ∗ pemp) ∗ StrLitProp bid msg ⊢
        StackSlot prog.tags _b (.int .i32) (.int .i32 _g) ∗ StrLitProp bid msg := by pcm_cancel
    refine WP.return_val_pcm
      (retTy := .ptr (.const_ (.int .i8))) (retEnv := _env) (retBlks := _blks)
      (fs := _fs) (ctx := _ctx) (rk := _k)
      (by simp [Cont.topRetTy, htop]) rfl rfl
      (by simp [unwindReturnInfo, hunw])
      (PCMSt.free_stackSlot (hs2.conseq hrearr)) fun hfr => ?_
    exact hk _ _ _ (hfr.conseq (pexists_intro bid (pexists_intro msg
      (psep_pure_intro_left rfl (Entails.refl _))))) trivial
  cases leadNop
  · exact WP.of_det rfl (hstep_sw _ rfl rfl)
  · refine WP.of_det rfl ?_; refine WP.of_det rfl ?_; exact hstep_sw _ rfl rfl

/-! ## 3. Exact Case Lists & String Tables -/

private def digitsVs : List Int := [48, 49, 50, 51, 52, 53, 54, 55, 56, 57]
private def lowerVs : List Int :=
  [97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109,
   110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122]
private def upperVs : List Int :=
  [65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77,
   78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90]
private def punctVs : List Int :=
  [33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47,
   58, 59, 60, 61, 62, 63, 64, 91, 92, 93, 94, 95, 96, 123, 124, 125, 126]
private def cntrlVs : List Int :=
  [7, 8, 12, 10, 13, 9, 11, 0, 1, 2, 3, 4, 5, 6,
   14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 127]
private def spaceVs : List Int := [32, 9, 10, 11, 12, 13]
private def xdigitVs : List Int := digitsVs ++ [97, 98, 99, 100, 101, 102, 65, 66, 67, 68, 69, 70]
private def alnumVs : List Int := digitsVs ++ lowerVs ++ upperVs
private def alphaVs : List Int := lowerVs ++ upperVs
private def graphVs : List Int := digitsVs ++ lowerVs ++ punctVs ++ upperVs
private def printVs : List Int := [32] ++ graphVs
private def asciiVs : List Int := [32] ++ cntrlVs ++ graphVs
private def contextoVs : List Int :=
  [183, 885, 1523, 1524,
   1632, 1633, 1634, 1635, 1636, 1637, 1638, 1639, 1640, 1641,
   1776, 1777, 1778, 1779, 1780, 1781, 1782, 1783, 1784, 1785,
   12539]

private theorem mem_digits (x : Int) : x ∈ digitsVs ↔ 48 ≤ x ∧ x ≤ 57 := by
  simp only [digitsVs, List.mem_cons, List.not_mem_nil, or_false]; omega
private theorem mem_lower (x : Int) : x ∈ lowerVs ↔ 97 ≤ x ∧ x ≤ 122 := by
  simp only [lowerVs, List.mem_cons, List.not_mem_nil, or_false]; omega
private theorem mem_upper (x : Int) : x ∈ upperVs ↔ 65 ≤ x ∧ x ≤ 90 := by
  simp only [upperVs, List.mem_cons, List.not_mem_nil, or_false]; omega
private theorem mem_punct (x : Int) : x ∈ punctVs ↔
    (33 ≤ x ∧ x ≤ 47) ∨ (58 ≤ x ∧ x ≤ 64) ∨ (91 ≤ x ∧ x ≤ 96) ∨ (123 ≤ x ∧ x ≤ 126) := by
  simp only [punctVs, List.mem_cons, List.not_mem_nil, or_false]; omega
private theorem mem_cntrl (x : Int) : x ∈ cntrlVs ↔ (0 ≤ x ∧ x ≤ 31) ∨ x = 127 := by
  simp only [cntrlVs, List.mem_cons, List.not_mem_nil, or_false]; omega
private theorem mem_space (x : Int) : x ∈ spaceVs ↔ x = 32 ∨ (9 ≤ x ∧ x ≤ 13) := by
  simp only [spaceVs, List.mem_cons, List.not_mem_nil, or_false]; omega
private theorem mem_xdigit (x : Int) : x ∈ xdigitVs ↔
    (48 ≤ x ∧ x ≤ 57) ∨ (65 ≤ x ∧ x ≤ 70) ∨ (97 ≤ x ∧ x ≤ 102) := by
  simp only [xdigitVs, List.mem_append, mem_digits, List.mem_cons, List.not_mem_nil, or_false]; omega
private theorem mem_alnum (x : Int) : x ∈ alnumVs ↔
    (48 ≤ x ∧ x ≤ 57) ∨ (65 ≤ x ∧ x ≤ 90) ∨ (97 ≤ x ∧ x ≤ 122) := by
  simp only [alnumVs, List.mem_append, mem_digits, mem_lower, mem_upper]; omega
private theorem mem_alpha (x : Int) : x ∈ alphaVs ↔
    (65 ≤ x ∧ x ≤ 90) ∨ (97 ≤ x ∧ x ≤ 122) := by
  simp only [alphaVs, List.mem_append, mem_lower, mem_upper]; omega
private theorem mem_graph (x : Int) : x ∈ graphVs ↔ 33 ≤ x ∧ x ≤ 126 := by
  simp only [graphVs, List.mem_append, mem_digits, mem_lower, mem_punct, mem_upper]; omega
private theorem mem_print (x : Int) : x ∈ printVs ↔ 32 ≤ x ∧ x ≤ 126 := by
  simp only [printVs, List.mem_append, List.mem_singleton, mem_graph]; omega
private theorem mem_ascii (x : Int) : x ∈ asciiVs ↔ 0 ≤ x ∧ x ≤ 127 := by
  simp only [asciiVs, List.mem_append, List.mem_singleton, mem_cntrl, mem_graph]; omega
private theorem mem_contexto (n : Nat) : (n : Int) ∈ contextoVs ↔
    n = 183 ∨ n = 885 ∨ n = 1523 ∨ n = 1524 ∨ (1632 ≤ n ∧ n ≤ 1641) ∨ (1776 ≤ n ∧ n ≤ 1785) ∨ n = 12539 := by
  simp only [contextoVs, List.mem_cons, List.not_mem_nil, or_false]; omega

private def strerrorEntries : List (Int × String) :=
  [(0, "success"),
   (-100, "out of memory"),
   (-101, "could not determine locale encoding format"),
   (-102, "could not convert string to UTF-8"),
   (-200, "string encoding error"),
   (-201, "string could not be NFC normalized"),
   (-202, "string contains invalid punycode data"),
   (-203, "punycode encoded data will be too large"),
   (-204, "punycode conversion resulted in overflow"),
   (-205, "domain name longer than 255 characters"),
   (-206, "domain label longer than 63 characters"),
   (-207, "input A-label is not valid"),
   (-208, "input A-label and U-label does not match"),
   (-300, "string is not in Unicode NFC format"),
   (-301, "string contains forbidden two hyphens pattern"),
   (-302, "string start/ends with forbidden hyphen"),
   (-303, "string contains a forbidden leading combining character"),
   (-304, "string contains a disallowed character"),
   (-305, "string contains a forbidden context-j character"),
   (-306, "string contains a context-j character with null rule"),
   (-307, "string contains a forbidden context-o character"),
   (-308, "string contains a context-o character with null rule"),
   (-309, "string contains unassigned code point"),
   (-310, "string has forbidden bi-directional properties"),
   (-311, "domain label has forbidden dot (TR46)"),
   (-312, "domain label has character forbidden in transitional mode (TR46)"),
   (-313, "domain label has character forbidden in non-transitional mode (TR46)"),
   (-314, "A-label roundtrip failed")]

private def strerrorNameEntries : List (Int × String) :=
  [(0, "IDN2_OK"),
   (-100, "IDN2_MALLOC"),
   (-101, "IDN2_NO_NODESET"),
   (-102, "IDN2_ICONV_FAIL"),
   (-200, "IDN2_ENCODING_ERROR"),
   (-201, "IDN2_NFC"),
   (-202, "IDN2_PUNYCODE_BAD_INPUT"),
   (-203, "IDN2_PUNYCODE_BIG_OUTPUT"),
   (-204, "IDN2_PUNYCODE_OVERFLOW"),
   (-205, "IDN2_TOO_BIG_DOMAIN"),
   (-206, "IDN2_TOO_BIG_LABEL"),
   (-207, "IDN2_INVALID_ALABEL"),
   (-208, "IDN2_UALABEL_MISMATCH"),
   (-209, "IDN2_INVALID_FLAGS"),
   (-300, "IDN2_NOT_NFC"),
   (-301, "IDN2_2HYPHEN"),
   (-302, "IDN2_HYPHEN_STARTEND"),
   (-303, "IDN2_LEADING_COMBINING"),
   (-304, "IDN2_DISALLOWED"),
   (-305, "IDN2_CONTEXTJ"),
   (-306, "IDN2_CONTEXTJ_NO_RULE"),
   (-307, "IDN2_CONTEXTO"),
   (-308, "IDN2_CONTEXTO_NO_RULE"),
   (-309, "IDN2_UNASSIGNED"),
   (-310, "IDN2_BIDI"),
   (-311, "IDN2_DOT_IN_LABEL"),
   (-312, "IDN2_INVALID_TRANSITIONAL"),
   (-313, "IDN2_INVALID_NONTRANSITIONAL"),
   (-314, "IDN2_ALABEL_ROUNDTRIP_FAILED")]

private def validStrLen (s : String) : Bool :=
  0 < s.utf8ByteSize && s.utf8ByteSize < 1000

private theorem validStrLen_spec {s : String} (h : validStrLen s = true) :
    0 < s.utf8ByteSize ∧ s.utf8ByteSize + 1 < ptrDiffLimit := by
  unfold validStrLen at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  have : ptrDiffLimit = 2 ^ 63 := rfl
  omega

private theorem strerror_msgs_ok :
    ∀ msg, (msg = "Unknown error" ∨ ∃ v, (v, msg) ∈ strerrorEntries) →
      0 < msg.utf8ByteSize ∧ msg.utf8ByteSize + 1 < ptrDiffLimit := by
  have hall : (validStrLen "Unknown error" && strerrorEntries.all (fun p => validStrLen p.2)) = true := by
    decide
  simp only [Bool.and_eq_true, List.all_eq_true] at hall
  intro msg h
  rcases h with rfl | ⟨v, hv⟩
  · exact validStrLen_spec hall.1
  · exact validStrLen_spec (hall.2 _ hv)

private theorem strerrorName_msgs_ok :
    ∀ msg, (msg = "IDN2_UNKNOWN" ∨ ∃ v, (v, msg) ∈ strerrorNameEntries) →
      0 < msg.utf8ByteSize ∧ msg.utf8ByteSize + 1 < ptrDiffLimit := by
  have hall : (validStrLen "IDN2_UNKNOWN" && strerrorNameEntries.all (fun p => validStrLen p.2)) = true := by
    decide
  simp only [Bool.and_eq_true, List.all_eq_true] at hall
  intro msg h
  rcases h with rfl | ⟨v, hv⟩
  · exact validStrLen_spec hall.1
  · exact validStrLen_spec (hall.2 _ hv)

/-! ## 4. Unified Runners -/

private theorem run_i32_bool {prog : Prog} {env : Env} {m : Mem} {os : OSState}
    {fn : FnDef} (p : Int → Bool) {bv : BitVec 32}
    (hfn : prog.fns fn.name = some fn)
    (hp : prog.fnProtos fn.name = some (.bool, [.int .i32], false))
    (hparams : fn.params = [⟨"c", .int .i32⟩])
    (hret : fn.retTy = .bool)
    (hvar : fn.variadic = false)
    (hbody_ok : stmtOk (fun _ => false) fn.body = true)
    (hbody : ∀ n, PCMBodyValid prog strict emptyExt n fn.name fn (i32ToBoolSpec p)) :
    ∃ s, callState prog env m os fn.name [.int .i32 bv] = some s ∧
      Safe prog strict Libc.ExtStep s ∧
      TerminatesSafely prog strict Libc.ExtStep s ∧
      ∀ rv m' os', Star (Step prog strict Libc.ExtStep) s (.returned rv m' os') →
        ValHasCTy .bool rv ∧ BoolVal rv (p bv.toInt) ∧ FramePreserved m m' (fun _ => False) := by
  have hparams_ty : fn.params.map (·.ty) = [.int .i32] := by rw [hparams]; rfl
  refine stateless_of_pcm_frameHalf (Q := fun _ => pemp) hfn (by rw [hparams_ty]; exact hp) hbody_ok ?_
  intro n s hs
  have hvalid : PCMFnValid prog strict emptyExt n fn.name (i32ToBoolSpec p) :=
    PCMBodyValid.to_fnValid hfn ⟨hparams_ty, hvar, hret⟩ hbody n
  have hd := callState_stepDet (cfg := strict) hp hs
  have hco := coerceCallArgs_one (castVal_int_self (m := m) (k := .i32) (ty := .int .i32) (bv := bv) rfl rfl)
  have hs0 : PCMSt m (⌜([Val.int .i32 bv] : List Val) = [.int .i32 bv]⌝) (frameHalfPCM m (fun _ => False)) :=
    ⟨Heaplet.empty, ⟨rfl, rfl⟩, Heaplet.compat_empty_left _, by
      rw [Heaplet.op_empty_left]; exact validIn_frameHalfPCM m _⟩
  refine wp_of_callState hd hvalid rfl hco hs0 trivial rfl ?_
  intro rv m' os' hpost _
  obtain ⟨_, ⟨hrv, rfl⟩, hholds⟩ := hpost
  subst hrv
  exact ⟨.int .u8 (if p bv.toInt then 1 else 0), castVal_bool_u8,
    ⟨Heaplet.empty, rfl, hholds⟩, trivial, rfl⟩

private theorem run_i32_i32 {prog : Prog} {env : Env} {m : Mem} {os : OSState}
    {fn : FnDef} (f : Int → Int) {bv : BitVec 32}
    (hfn : prog.fns fn.name = some fn)
    (hp : prog.fnProtos fn.name = some (.int .i32, [.int .i32], false))
    (hparams : fn.params = [⟨"c", .int .i32⟩])
    (hret : fn.retTy = .int .i32)
    (hvar : fn.variadic = false)
    (hbody_ok : stmtOk (fun _ => false) fn.body = true)
    (hbody : ∀ n, PCMBodyValid prog strict emptyExt n fn.name fn (i32ToI32Spec f)) :
    ∃ s, callState prog env m os fn.name [.int .i32 bv] = some s ∧
      Safe prog strict Libc.ExtStep s ∧
      TerminatesSafely prog strict Libc.ExtStep s ∧
      ∀ rv m' os', Star (Step prog strict Libc.ExtStep) s (.returned rv m' os') →
        ValHasCTy (.int .i32) rv ∧
        (∃ rv_bv : BitVec 32, rv = .int .i32 rv_bv ∧ rv_bv.toInt = f bv.toInt) ∧
        FramePreserved m m' (fun _ => False) := by
  have hparams_ty : fn.params.map (·.ty) = [.int .i32] := by rw [hparams]; rfl
  refine stateless_of_pcm_frameHalf (Q := fun _ => pemp) hfn (by rw [hparams_ty]; exact hp) hbody_ok ?_
  intro n s hs
  have hvalid : PCMFnValid prog strict emptyExt n fn.name (i32ToI32Spec f) :=
    PCMBodyValid.to_fnValid hfn ⟨hparams_ty, hvar, hret⟩ hbody n
  have hd := callState_stepDet (cfg := strict) hp hs
  have hco := coerceCallArgs_one (castVal_int_self (m := m) (k := .i32) (ty := .int .i32) (bv := bv) rfl rfl)
  have hs0 : PCMSt m (⌜([Val.int .i32 bv] : List Val) = [.int .i32 bv]⌝) (frameHalfPCM m (fun _ => False)) :=
    ⟨Heaplet.empty, ⟨rfl, rfl⟩, Heaplet.compat_empty_left _, by
      rw [Heaplet.op_empty_left]; exact validIn_frameHalfPCM m _⟩
  refine wp_of_callState hd hvalid rfl hco hs0 trivial rfl ?_
  intro rv m' os' hpost _
  obtain ⟨_, ⟨⟨rv_bv, rfl, hval⟩, rfl⟩, hholds⟩ := hpost
  exact ⟨.int .i32 rv_bv, castVal_int_self (k := .i32) (ty := .int .i32) rfl rfl,
    ⟨Heaplet.empty, rfl, hholds⟩, ⟨rv_bv, rfl⟩, ⟨rv_bv, rfl, hval⟩⟩

private theorem run_u32_bool {prog : Prog} {env : Env} {m : Mem} {os : OSState}
    {fn : FnDef} (p : Nat → Bool) {bv : BitVec 32}
    (hfn : prog.fns fn.name = some fn)
    (hp : prog.fnProtos fn.name = some (.bool, [.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))], false))
    (hparams : fn.params = [⟨"cp", .typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))⟩])
    (hret : fn.retTy = .bool)
    (hvar : fn.variadic = false)
    (hbody_ok : stmtOk (fun _ => false) fn.body = true)
    (hbody : ∀ n, PCMBodyValid prog strict emptyExt n fn.name fn (u32ToBoolSpec p)) :
    ∃ s, callState prog env m os fn.name [.int .u32 bv] = some s ∧
      Safe prog strict Libc.ExtStep s ∧
      TerminatesSafely prog strict Libc.ExtStep s ∧
      ∀ rv m' os', Star (Step prog strict Libc.ExtStep) s (.returned rv m' os') →
        ValHasCTy .bool rv ∧ BoolVal rv (p bv.toNat) ∧ FramePreserved m m' (fun _ => False) := by
  have hparams_ty : fn.params.map (·.ty) = [.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))] := by
    rw [hparams]; rfl
  refine stateless_of_pcm_frameHalf (Q := fun _ => pemp) hfn (by rw [hparams_ty]; exact hp) hbody_ok ?_
  intro n s hs
  have hvalid : PCMFnValid prog strict emptyExt n fn.name (u32ToBoolSpec p) :=
    PCMBodyValid.to_fnValid hfn ⟨hparams_ty, hvar, hret⟩ hbody n
  have hd := callState_stepDet (cfg := strict) hp hs
  have hco := coerceCallArgs_one
    (castVal_int_self (m := m) (k := .u32) (ty := .typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))) (bv := bv) rfl rfl)
  have hs0 : PCMSt m (⌜([Val.int .u32 bv] : List Val) = [.int .u32 bv]⌝) (frameHalfPCM m (fun _ => False)) :=
    ⟨Heaplet.empty, ⟨rfl, rfl⟩, Heaplet.compat_empty_left _, by
      rw [Heaplet.op_empty_left]; exact validIn_frameHalfPCM m _⟩
  refine wp_of_callState hd hvalid rfl hco hs0 trivial rfl ?_
  intro rv m' os' hpost _
  obtain ⟨_, ⟨hrv, rfl⟩, hholds⟩ := hpost
  subst hrv
  exact ⟨.int .u8 (if p bv.toNat then 1 else 0), castVal_bool_u8,
    ⟨Heaplet.empty, rfl, hholds⟩, trivial, rfl⟩

private theorem run_str_switch {prog : Prog} {env : Env} {m : Mem} {os : OSState}
    {fn : FnDef} {bv : BitVec 32}
    (hfn : prog.fns fn.name = some fn)
    (hp : prog.fnProtos fn.name = some (.ptr (.const_ (.int .i8)), [.int .i32], false))
    (hparams : fn.params = [⟨"rc", .int .i32⟩])
    (hret : fn.retTy = .ptr (.const_ (.int .i8)))
    (hvar : fn.variadic = false)
    (hbody_ok : stmtOk (fun _ => false) fn.body = true)
    (hbody : ∀ n, PCMBodyValid prog strict emptyExt n fn.name fn strSwitchSpec) :
    ∃ s, callState prog env m os fn.name [.int .i32 bv] = some s ∧
      Safe prog strict Libc.ExtStep s ∧
      TerminatesSafely prog strict Libc.ExtStep s ∧
      ∀ rv m' os', Star (Step prog strict Libc.ExtStep) s (.returned rv m' os') →
        ValHasCTy (.ptr (.const_ (.int .i8))) rv ∧ ConstCString m' rv ∧
        FramePreserved m m' (fun _ => False) := by
  have hparams_ty : fn.params.map (·.ty) = [.int .i32] := by rw [hparams]; rfl
  refine stateless_of_pcm_frameHalf
    (Q := fun rv => pexists fun bid => pexists fun msg => ⌜rv = .ptr bid 0⌝ ∗ StrLitProp bid msg)
    hfn (by rw [hparams_ty]; exact hp) hbody_ok ?_
  intro n s hs
  have hvalid : PCMFnValid prog strict emptyExt n fn.name strSwitchSpec :=
    PCMBodyValid.to_fnValid hfn ⟨hparams_ty, hvar, hret⟩ hbody n
  have hd := callState_stepDet (cfg := strict) hp hs
  have hco := coerceCallArgs_one (castVal_int_self (m := m) (k := .i32) (ty := .int .i32) (bv := bv) rfl rfl)
  have hs0 : PCMSt m (⌜([Val.int .i32 bv] : List Val) = [.int .i32 bv]⌝) (frameHalfPCM m (fun _ => False)) :=
    ⟨Heaplet.empty, ⟨rfl, rfl⟩, Heaplet.compat_empty_left _, by
      rw [Heaplet.op_empty_left]; exact validIn_frameHalfPCM m _⟩
  refine wp_of_callState hd hvalid rfl hco hs0 trivial rfl ?_
  intro rv m' os' hpost _
  obtain ⟨bid, hpost1⟩ := hpost.elim_exists
  obtain ⟨msg, hpost2⟩ := hpost1.elim_exists
  obtain ⟨hrv, hlit⟩ := hpost2.elim_pure_left
  subst hrv
  exact ⟨.ptr bid 0, rfl,
    hlit.conseq (pexists_intro bid (pexists_intro msg (psep_pure_intro_left rfl (Entails.refl _)))),
    Or.inr ⟨bid, 0, rfl⟩, constCString_of_strLitProp hlit⟩

/-! ## 5. Main Dispatchers for `gl/c-ctype.c`, `lib/error.c`, `lib/context.c` -/

theorem cctype_contracts {gb sb str eb prog env m0 os0}
    (init : initProg Libidn2.contractedFiles gb sb str eb = some (prog, env, m0, os0))
    {c : FnContract Unit} (hc : c ∈ Gl.CCtype.sourceTUContracts)
    (m : Mem) (os : OSState) (args : List Val)
    (len : args.length = c.paramTys.length)
    (typed : ∀ p ∈ c.paramTys.zip args, ValHasCTy p.1 p.2) :
    ∃ s, callState prog env m os c.fnName args = some s ∧
      Safe prog strict Libc.ExtStep s ∧
      TerminatesSafely prog strict Libc.ExtStep s ∧
      ∀ rv m' os', Star (Step prog strict Libc.ExtStep) s (.returned rv m' os') →
        ValHasCTy c.retTy rv ∧
        c.post prog.tags (fun _ => False) () m args rv m' () ∧
        FramePreserved m m' (fun b => c.modSet prog.tags (fun _ => False) () m args b) := by
  have link := initProg_progOfTUs init
  change c ∈ [Gl.CCtype.c_isalnum_contract, Gl.CCtype.c_isalpha_contract, Gl.CCtype.c_isascii_contract,
    Gl.CCtype.c_isblank_contract, Gl.CCtype.c_iscntrl_contract, Gl.CCtype.c_isdigit_contract,
    Gl.CCtype.c_isgraph_contract, Gl.CCtype.c_islower_contract, Gl.CCtype.c_isprint_contract,
    Gl.CCtype.c_isspace_contract, Gl.CCtype.c_isupper_contract, Gl.CCtype.c_isxdigit_contract,
    Gl.CCtype.c_tolower_contract, Gl.CCtype.c_toupper_contract] at hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  have unpack1 : c.paramTys = [.int .i32] → ∃ bv : BitVec 32, args = [.int .i32 bv] := by
    intro hpt
    rw [hpt] at len typed
    cases args with
    | nil => simp at len
    | cons a tl =>
      cases tl with
      | nil => obtain ⟨bv, rfl⟩ := typed (.int .i32, a) (List.Mem.head _); exact ⟨bv, rfl⟩
      | cons _ _ => simp at len
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · obtain ⟨bv, rfl⟩ := unpack1 rfl
    have hfn : prog.fns "c_isalnum" = some Gl.CCtype.sourceTU_fn_c_isalnum := by rw [link.2.1]; cbv
    have hp : prog.fnProtos "c_isalnum" = some (.bool, [.int .i32], false) := by rw [link.2.2.1]; cbv
    exact run_i32_bool (fun i => decide ((48 ≤ i ∧ i ≤ 57) ∨ (65 ≤ i ∧ i ≤ 90) ∨ (97 ≤ i ∧ i ≤ 122)))
      hfn hp rfl rfl rfl (by decide) fun _ => cctype_switch_body alnumVs _ (fun x => by simp [mem_alnum])
  · obtain ⟨bv, rfl⟩ := unpack1 rfl
    have hfn : prog.fns "c_isalpha" = some Gl.CCtype.sourceTU_fn_c_isalpha := by rw [link.2.1]; cbv
    have hp : prog.fnProtos "c_isalpha" = some (.bool, [.int .i32], false) := by rw [link.2.2.1]; cbv
    exact run_i32_bool (fun i => decide ((65 ≤ i ∧ i ≤ 90) ∨ (97 ≤ i ∧ i ≤ 122)))
      hfn hp rfl rfl rfl (by decide) fun _ => cctype_switch_body alphaVs _ (fun x => by simp [mem_alpha])
  · obtain ⟨bv, rfl⟩ := unpack1 rfl
    have hfn : prog.fns "c_isascii" = some Gl.CCtype.sourceTU_fn_c_isascii := by rw [link.2.1]; cbv
    have hp : prog.fnProtos "c_isascii" = some (.bool, [.int .i32], false) := by rw [link.2.2.1]; cbv
    exact run_i32_bool (fun i => decide (0 ≤ i ∧ i ≤ 127))
      hfn hp rfl rfl rfl (by decide) fun _ => cctype_switch_body asciiVs _ (fun x => by simp [mem_ascii])
  · obtain ⟨bv, rfl⟩ := unpack1 rfl
    have hfn : prog.fns "c_isblank" = some Gl.CCtype.sourceTU_fn_c_isblank := by rw [link.2.1]; cbv
    have hp : prog.fnProtos "c_isblank" = some (.bool, [.int .i32], false) := by rw [link.2.2.1]; cbv
    exact run_i32_bool (fun i => decide (i = 32 ∨ i = 9))
      hfn hp rfl rfl rfl (by decide) fun _ => c_isblank_body
  · obtain ⟨bv, rfl⟩ := unpack1 rfl
    have hfn : prog.fns "c_iscntrl" = some Gl.CCtype.sourceTU_fn_c_iscntrl := by rw [link.2.1]; cbv
    have hp : prog.fnProtos "c_iscntrl" = some (.bool, [.int .i32], false) := by rw [link.2.2.1]; cbv
    exact run_i32_bool (fun i => decide ((0 ≤ i ∧ i ≤ 31) ∨ i = 127))
      hfn hp rfl rfl rfl (by decide) fun _ => cctype_switch_body cntrlVs _ (fun x => by simp [mem_cntrl])
  · obtain ⟨bv, rfl⟩ := unpack1 rfl
    have hfn : prog.fns "c_isdigit" = some Gl.CCtype.sourceTU_fn_c_isdigit := by rw [link.2.1]; cbv
    have hp : prog.fnProtos "c_isdigit" = some (.bool, [.int .i32], false) := by rw [link.2.2.1]; cbv
    exact run_i32_bool (fun i => decide (48 ≤ i ∧ i ≤ 57))
      hfn hp rfl rfl rfl (by decide) fun _ => cctype_switch_body digitsVs _ (fun x => by simp [mem_digits])
  · obtain ⟨bv, rfl⟩ := unpack1 rfl
    have hfn : prog.fns "c_isgraph" = some Gl.CCtype.sourceTU_fn_c_isgraph := by rw [link.2.1]; cbv
    have hp : prog.fnProtos "c_isgraph" = some (.bool, [.int .i32], false) := by rw [link.2.2.1]; cbv
    exact run_i32_bool (fun i => decide (33 ≤ i ∧ i ≤ 126))
      hfn hp rfl rfl rfl (by decide) fun _ => cctype_switch_body graphVs _ (fun x => by simp [mem_graph])
  · obtain ⟨bv, rfl⟩ := unpack1 rfl
    have hfn : prog.fns "c_islower" = some Gl.CCtype.sourceTU_fn_c_islower := by rw [link.2.1]; cbv
    have hp : prog.fnProtos "c_islower" = some (.bool, [.int .i32], false) := by rw [link.2.2.1]; cbv
    exact run_i32_bool (fun i => decide (97 ≤ i ∧ i ≤ 122))
      hfn hp rfl rfl rfl (by decide) fun _ => cctype_switch_body lowerVs _ (fun x => by simp [mem_lower])
  · obtain ⟨bv, rfl⟩ := unpack1 rfl
    have hfn : prog.fns "c_isprint" = some Gl.CCtype.sourceTU_fn_c_isprint := by rw [link.2.1]; cbv
    have hp : prog.fnProtos "c_isprint" = some (.bool, [.int .i32], false) := by rw [link.2.2.1]; cbv
    exact run_i32_bool (fun i => decide (32 ≤ i ∧ i ≤ 126))
      hfn hp rfl rfl rfl (by decide) fun _ => cctype_switch_body printVs _ (fun x => by simp [mem_print])
  · obtain ⟨bv, rfl⟩ := unpack1 rfl
    have hfn : prog.fns "c_isspace" = some Gl.CCtype.sourceTU_fn_c_isspace := by rw [link.2.1]; cbv
    have hp : prog.fnProtos "c_isspace" = some (.bool, [.int .i32], false) := by rw [link.2.2.1]; cbv
    exact run_i32_bool (fun i => decide (i = 32 ∨ (9 ≤ i ∧ i ≤ 13)))
      hfn hp rfl rfl rfl (by decide) fun _ => cctype_switch_body spaceVs _ (fun x => by simp [mem_space])
  · obtain ⟨bv, rfl⟩ := unpack1 rfl
    have hfn : prog.fns "c_isupper" = some Gl.CCtype.sourceTU_fn_c_isupper := by rw [link.2.1]; cbv
    have hp : prog.fnProtos "c_isupper" = some (.bool, [.int .i32], false) := by rw [link.2.2.1]; cbv
    exact run_i32_bool (fun i => decide (65 ≤ i ∧ i ≤ 90))
      hfn hp rfl rfl rfl (by decide) fun _ => cctype_switch_body upperVs _ (fun x => by simp [mem_upper])
  · obtain ⟨bv, rfl⟩ := unpack1 rfl
    have hfn : prog.fns "c_isxdigit" = some Gl.CCtype.sourceTU_fn_c_isxdigit := by rw [link.2.1]; cbv
    have hp : prog.fnProtos "c_isxdigit" = some (.bool, [.int .i32], false) := by rw [link.2.2.1]; cbv
    exact run_i32_bool (fun i => decide ((48 ≤ i ∧ i ≤ 57) ∨ (65 ≤ i ∧ i ≤ 70) ∨ (97 ≤ i ∧ i ≤ 102)))
      hfn hp rfl rfl rfl (by decide) fun _ => cctype_switch_body xdigitVs _ (fun x => by simp [mem_xdigit])
  · obtain ⟨bv, rfl⟩ := unpack1 rfl
    have hfn : prog.fns "c_tolower" = some Gl.CCtype.sourceTU_fn_c_tolower := by rw [link.2.1]; cbv
    have hp : prog.fnProtos "c_tolower" = some (.int .i32, [.int .i32], false) := by rw [link.2.2.1]; cbv
    obtain ⟨s, hs, hsafe, hterm, hpost⟩ :=
      run_i32_i32 (fun i => if 65 ≤ i ∧ i ≤ 90 then i + (97 - 65) else i) hfn hp rfl rfl rfl (by decide) fun _ =>
        cctype_shift_body upperVs 65 90 65 97 (by omega) (fun x => mem_upper x.toInt)
    refine ⟨s, hs, hsafe, hterm, fun rv m' os' hstar => ?_⟩
    obtain ⟨ht, ⟨rv_bv, rfl, hval⟩, hfr⟩ := hpost rv m' os' hstar
    refine ⟨ht, ?_, hfr⟩
    exact hval
  · obtain ⟨bv, rfl⟩ := unpack1 rfl
    have hfn : prog.fns "c_toupper" = some Gl.CCtype.sourceTU_fn_c_toupper := by rw [link.2.1]; cbv
    have hp : prog.fnProtos "c_toupper" = some (.int .i32, [.int .i32], false) := by rw [link.2.2.1]; cbv
    obtain ⟨s, hs, hsafe, hterm, hpost⟩ :=
      run_i32_i32 (fun i => if 97 ≤ i ∧ i ≤ 122 then i + (65 - 97) else i) hfn hp rfl rfl rfl (by decide) fun _ =>
        cctype_shift_body lowerVs 97 122 97 65 (by omega) (fun x => mem_lower x.toInt)
    refine ⟨s, hs, hsafe, hterm, fun rv m' os' hstar => ?_⟩
    obtain ⟨ht, ⟨rv_bv, rfl, hval⟩, hfr⟩ := hpost rv m' os' hstar
    refine ⟨ht, ?_, hfr⟩
    have hval' : rv_bv.toInt = if 97 ≤ bv.toInt ∧ bv.toInt ≤ 122 then bv.toInt - 32 else bv.toInt := by
      rw [hval]; split <;> omega
    exact hval'

theorem error_contracts {gb sb str eb prog env m0 os0}
    (init : initProg Libidn2.contractedFiles gb sb str eb = some (prog, env, m0, os0))
    {c : FnContract Unit} (hc : c ∈ Lib.Error.sourceTUContracts)
    (m : Mem) (os : OSState) (args : List Val)
    (len : args.length = c.paramTys.length)
    (typed : ∀ p ∈ c.paramTys.zip args, ValHasCTy p.1 p.2) :
    ∃ s, callState prog env m os c.fnName args = some s ∧
      Safe prog strict Libc.ExtStep s ∧
      TerminatesSafely prog strict Libc.ExtStep s ∧
      ∀ rv m' os', Star (Step prog strict Libc.ExtStep) s (.returned rv m' os') →
        ValHasCTy c.retTy rv ∧
        c.post prog.tags (fun _ => False) () m args rv m' () ∧
        FramePreserved m m' (fun b => c.modSet prog.tags (fun _ => False) () m args b) := by
  have link := initProg_progOfTUs init
  change c ∈ [Lib.Error.idn2_strerror_contract, Lib.Error.idn2_strerror_name_contract] at hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  have unpack1 : c.paramTys = [.int .i32] → ∃ bv : BitVec 32, args = [.int .i32 bv] := by
    intro hpt
    rw [hpt] at len typed
    cases args with
    | nil => simp at len
    | cons a tl =>
      cases tl with
      | nil => obtain ⟨bv, rfl⟩ := typed (.int .i32, a) (List.Mem.head _); exact ⟨bv, rfl⟩
      | cons _ _ => simp at len
  rcases hc with rfl | rfl
  · obtain ⟨bv, rfl⟩ := unpack1 rfl
    have hfn : prog.fns "idn2_strerror" = some Lib.Error.sourceTU_fn_idn2_strerror := by rw [link.2.1]; cbv
    have hp : prog.fnProtos "idn2_strerror" = some (.ptr (.const_ (.int .i8)), [.int .i32], false) := by
      rw [link.2.2.1]; cbv
    exact run_str_switch hfn hp rfl rfl rfl (by decide) fun _ =>
      str_switch_body strerrorEntries "Unknown error" true strerror_msgs_ok
  · obtain ⟨bv, rfl⟩ := unpack1 rfl
    have hfn : prog.fns "idn2_strerror_name" = some Lib.Error.sourceTU_fn_idn2_strerror_name := by
      rw [link.2.1]; cbv
    have hp : prog.fnProtos "idn2_strerror_name" = some (.ptr (.const_ (.int .i8)), [.int .i32], false) := by
      rw [link.2.2.1]; cbv
    exact run_str_switch hfn hp rfl rfl rfl (by decide) fun _ =>
      str_switch_body strerrorNameEntries "IDN2_UNKNOWN" false strerrorName_msgs_ok

theorem context_contracts {gb sb str eb prog env m0 os0}
    (init : initProg Libidn2.contractedFiles gb sb str eb = some (prog, env, m0, os0))
    {c : FnContract Unit} (hc : c ∈ Lib.Context.sourceTUContracts)
    (m : Mem) (os : OSState) (args : List Val)
    (len : args.length = c.paramTys.length)
    (typed : ∀ p ∈ c.paramTys.zip args, ValHasCTy p.1 p.2) :
    ∃ s, callState prog env m os c.fnName args = some s ∧
      Safe prog strict Libc.ExtStep s ∧
      TerminatesSafely prog strict Libc.ExtStep s ∧
      ∀ rv m' os', Star (Step prog strict Libc.ExtStep) s (.returned rv m' os') →
        ValHasCTy c.retTy rv ∧
        c.post prog.tags (fun _ => False) () m args rv m' () ∧
        FramePreserved m m' (fun b => c.modSet prog.tags (fun _ => False) () m args b) := by
  have link := initProg_progOfTUs init
  change c ∈ [Lib.Context._idn2_contexto_with_rule_contract] at hc
  rw [List.mem_singleton] at hc
  subst hc
  have hlen : args.length = 1 := len
  cases args with
  | nil => simp at hlen
  | cons a tl =>
    cases tl with
    | cons _ _ => simp at hlen
    | nil =>
      obtain ⟨bv, rfl⟩ := typed _ (List.Mem.head _)
      have hfn : prog.fns "_idn2_contexto_with_rule" = some Lib.Context.sourceTU_fn__idn2_contexto_with_rule := by
        rw [link.2.1]; cbv
      have hp : prog.fnProtos "_idn2_contexto_with_rule" =
          some (.bool, [.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))], false) := by
        rw [link.2.2.1]; cbv
      exact run_u32_bool
        (fun n => decide (n = 183 ∨ n = 885 ∨ n = 1523 ∨ n = 1524 ∨ (1632 ≤ n ∧ n ≤ 1641) ∨ (1776 ≤ n ∧ n ≤ 1785) ∨ n = 12539))
        hfn hp rfl rfl rfl (by decide) fun _ =>
        contexto_switch_body contextoVs _ (fun x => by simp [mem_contexto])

end Libidn2.Proof.Switch
