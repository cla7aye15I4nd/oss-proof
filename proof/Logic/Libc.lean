import Logic.WP.Ext
import Logic.Contract
import Logic.Soundness.LibcSound

/-!
# The external model `Libc.call` in the logic (`Logic.Libc`)

`wpA_call_ext` takes the description of an external function as a `c99ExtValid` fact. This file
lists the facts `Logic.Soundness.LibcSound` proves about the executable model `Libc.call`, in the
form the rule takes them. Nothing is proved here per function: a function added to `LibcSound`
is one more line.

This is the only module of the logic that imports `Libc`.
-/

namespace Logic

open Core Semantics Logic.Soundness Logic.Interface Logic.Interface.Libc

/-- The assertions the libc summaries are stated in. -/
abbrev libcL : CProgramLogic := c99Logic (extRel Libc.call)

theorem ext_malloc : c99ExtValid (extRel Libc.call) "malloc" (mallocSummary libcL) :=
  c99AllocAxioms.hMalloc

theorem ext_calloc : c99ExtValid (extRel Libc.call) "calloc" (callocSummary libcL) :=
  c99AllocAxioms.hCalloc

theorem ext_free (sz : Nat) (bs : List (Option UInt8)) :
    c99ExtValid (extRel Libc.call) "free" (freeSummary libcL sz bs) :=
  c99AllocAxioms.hFree sz bs

theorem ext_realloc (oldSz : Nat) (oldBs : List (Option UInt8)) :
    c99ExtValid (extRel Libc.call) "realloc" (reallocSummary libcL oldSz oldBs) :=
  c99AllocAxioms.hRealloc oldSz oldBs

theorem ext_memcpy (bd bs dsz ssz : Nat) (doff soff : Int) (dstOld srcBs : List (Option UInt8))
    (M : IProp Heaplet)
    (hM : ∀ h, M h → libcL.WritableBlock bd dsz h ∧ libcL.ReadableBlock bs ssz h) :
    c99ExtValid (extRel Libc.call) "memcpy"
      (memcpySummary libcL bd bs dsz ssz doff soff dstOld srcBs M) :=
  c99MemStrAxioms.hMemcpy bd bs dsz ssz doff soff dstOld srcBs M hM

theorem ext_memmove (b sz : Nat) (baseOff : Int) (fullBs : List (Option UInt8))
    (M : IProp Heaplet) (dstOff srcOff : Int) (n : Nat)
    (hM : ∀ h, M h → libcL.WritableBlock b sz h) :
    c99ExtValid (extRel Libc.call) "memmove"
      (memmoveSummary libcL b sz baseOff fullBs M dstOff srcOff n) :=
  c99MemStrAxioms.hMemmove b sz baseOff fullBs M dstOff srcOff n hM

theorem ext_memset (bd dsz : Nat) (doff : Int) (dstOld : List (Option UInt8)) (M : IProp Heaplet)
    (hM : ∀ h, M h → libcL.WritableBlock bd dsz h) :
    c99ExtValid (extRel Libc.call) "memset" (memsetSummary libcL bd dsz doff dstOld M) :=
  c99MemStrAxioms.hMemset bd dsz doff dstOld M hM

theorem ext_strlen (b sz : Nat) (off : Int) (str : List UInt8) (P : IProp Heaplet)
    (hP : ∀ h, P h → libcL.ReadableBlock b sz h ∧
      (@IProp.sep Heaplet _ (libcL.ByteSlice b off (str.map some ++ [some 0])) (fun _ => True)) h) :
    c99ExtValid (extRel Libc.call) "strlen" (strlenSummary libcL b sz off str P) :=
  c99MemStrAxioms.hStrlen b sz off str P hP

theorem ext_strcmp (b1 b2 sz1 sz2 : Nat) (off1 off2 : Int) (s1 s2 : List UInt8) (P : IProp Heaplet)
    (hP : ∀ h, P h → libcL.ReadableBlock b1 sz1 h ∧ libcL.ReadableBlock b2 sz2 h ∧
      (@IProp.sep Heaplet _ (libcL.ByteSlice b1 off1 (s1.map some ++ [some 0])) (fun _ => True)) h ∧
      (@IProp.sep Heaplet _ (libcL.ByteSlice b2 off2 (s2.map some ++ [some 0])) (fun _ => True)) h) :
    c99ExtValid (extRel Libc.call) "strcmp" (strcmpSummary libcL b1 b2 sz1 sz2 off1 off2 s1 s2 P) :=
  c99MemStrAxioms.hStrcmp b1 b2 sz1 sz2 off1 off2 s1 s2 P hP

theorem ext_fcntl_getfd :
    c99ExtValid (extRel Libc.call) "fcntl" (fcntlGetfdSummary libcL) :=
  libcValid_fcntl_getfd

theorem ext_open_cstr :
    c99ExtValid (extRel Libc.call) "open" (openRoCStrSummary libcL) :=
  libcValid_open_cstr

theorem ext_signal_ign :
    c99ExtValid (extRel Libc.call) "signal" (signalIgnSummary libcL) :=
  libcValid_signal_ign

/-! ## Direct Iris external-call soundness proofs (`__errno_location`, `fcntl`, `select`, `strncmp`, `strcspn`) -/

private theorem bv32_inRange (bv : BitVec 32) : Core.IntKind.i32.inRange bv.toInt := by
  simp only [Core.IntKind.inRange, Core.IntKind.minVal, Core.IntKind.maxVal,
    Core.IntKind.signed, Core.IntKind.bits, ↓reduceIte, decide_eq_true_eq]
  have h1 := bv.le_toInt
  have h2 := bv.toInt_lt
  omega

private theorem mapM_toAbsVal_cons {coerced : List Val} {a : AbsVal} {avs : List AbsVal}
    (h : coerced.mapM toAbsVal = some (a :: avs)) :
    ∃ v vs, coerced = v :: vs ∧ toAbsVal v = some a ∧ vs.mapM toAbsVal = some avs := by
  cases coerced with
  | nil => simp at h
  | cons v vs =>
    cases hv : toAbsVal v with
    | none => simp [List.mapM_cons, hv] at h
    | some av =>
      cases hvs : vs.mapM toAbsVal with
      | none => simp [List.mapM_cons, hv, hvs] at h
      | some avs' =>
        simp [List.mapM_cons, hv, hvs] at h
        obtain ⟨rfl, rfl⟩ := h
        exact ⟨v, vs, rfl, hv, hvs⟩

private theorem mapM_toAbsVal_nil {coerced : List Val}
    (h : coerced.mapM toAbsVal = some []) : coerced = [] := by
  cases coerced with
  | nil => rfl
  | cons v vs =>
    cases hv : toAbsVal v <;> cases hvs : vs.mapM toAbsVal <;>
      simp [List.mapM_cons, hv, hvs] at h

private theorem leI32_eq_encodeVal (err : Int) :
    encodeVal (.int .i32) (.int .i32 (BitVec.ofInt 32 err)) = some (Libc.leI32 err) := by
  unfold encodeVal Mem.encodeInt Libc.leI32 Libc.leBytesNat
  simp only [Core.CTy.unqual, Core.IntKind.bytes, Core.IntKind.bits, ↓reduceDIte, Option.some.injEq]
  apply List.ext_getElem (by simp)
  intro i hi1 hi2
  simp only [List.getElem_map, List.getElem_range]
  congr 2
  have h256 : (256 : Nat) = 2 ^ 8 := by decide
  rw [show (0xFF : Nat) = 2 ^ 8 - 1 by decide, Nat.and_two_pow_sub_one_eq_mod, ← h256]

/-- Shared soundness lemma for `Libc.setErrno`: writing any `err : Int` into `os.errnoBlk`
succeeds whenever the caller owns `c99PointsTo tags os.errnoBlk 0 (.int .i32)`, preserving the
frame `F`, `stackDepth`, and `.rodata` strings. -/
private theorem setErrno_ok {tags : TypeEnv} {g : GlobalAddrEnv}
    {m : Mem} {os : OSState} {h F : Heaplet} {oldErr : Int}
    (hpt : c99PointsTo tags os.errnoBlk 0 (.int .i32) (some (.int .i32 oldErr)) h)
    (hcF : Heaplet.compat h F)
    (hh : Heaplet.Holds g m (Heaplet.op h F)) (err : Int) :
    ∃ h',
      c99PointsTo tags os.errnoBlk 0 (.int .i32) (some (.int .i32 (BitVec.ofInt 32 err).toInt)) h' ∧
      Heaplet.compat h' F ∧
      Heaplet.Holds g (Libc.setErrno m os err) (Heaplet.op h' F) ∧
      (Libc.setErrno m os err).stackDepth = m.stackDepth ∧
      (∀ b bs, m.hasRoCStr b bs → (Libc.setErrno m os err).hasRoCStr b bs) := by
  rcases hpt with ⟨hoff, hszPos, bm, oldBs, hlenOld, hhiBm, halMod, hpermRw, _, rfl⟩
  have hposOld : 0 < oldBs.length := by omega
  obtain ⟨blk, hblk, hbSz, _, _, _, _⟩ := Heaplet.ofBytes_blk hh hposOld
  have hnc : !(CTy.int .i32).isConst = true := rfl
  have henc := leI32_eq_encodeVal err
  have hlenNew : (Libc.leI32 err).length = oldBs.length := by
    have h4 : (Libc.leI32 err).length = 4 := rfl
    have hsz4 : sizeofTy tags (CTy.int .i32).unqual = 4 := rfl
    omega
  have hdecNew : decodeVal (.int .i32) (Libc.leI32 err) =
      some (.int .i32 (BitVec.ofInt 32 err)) :=
    decodeVal_encodeVal henc (by intro bits h; cases h)
  obtain ⟨m', hwr, hc', hh', hsd', hro'⟩ :=
    Heaplet.writeBytes_ofBytes hcF hh hposOld (hpermRw hnc).1 (hpermRw hnc).2 hlenNew
      (sub := Mem.fullSubObj blk) (by simp [Mem.fullSubObj])
      (by simp [Mem.fullSubObj]; omega)
      (by simp [Mem.fullSubObj]; omega)
  have hset : Libc.setErrno m os err = m' := by
    simp only [Libc.setErrno, hblk]
    have h0 : Int64.ofInt ↑(Int.toNat 0) = 0 := rfl
    rw [h0] at hwr
    simp [hwr]
  rw [hset]
  refine ⟨Heaplet.ofBytes os.errnoBlk 0 (Libc.leI32 err) bm, ?_, hc', hh', hsd', hro'⟩
  refine ⟨hoff, hszPos, bm, Libc.leI32 err, by rw [hlenNew, hlenOld], hhiBm, halMod, hpermRw,
    ⟨.int .i32 (BitVec.ofInt 32 err), hdecNew, rfl⟩, rfl⟩

theorem ext_errno_location : ErrnoLocValid Libc.call := by
  refine ⟨rfl, fun o g m os coerced h F hmap _ hP hcF hh hns => ?_⟩
  have hnil := mapM_toAbsVal_nil hmap
  subst hnil
  exact ⟨.ptr os.errnoBlk 0 ⟨0, 4, by decide⟩, .ptr os.errnoBlk 0 0 4, h, m, os,
    rfl, rfl, ⟨rfl, hP⟩, hcF, hh, rfl, rfl, noSig_sealSig hns (by intro hs; cases hs), fun _ _ hr => hr⟩

private theorem mapM_toAbsVal_i32_3 {coerced : List Val} {a b c : Int}
    (h : coerced.mapM toAbsVal = some [.int .i32 a, .int .i32 b, .int .i32 c]) :
    ∃ (ba bb bc : BitVec 32), coerced = [.int .i32 ba, .int .i32 bb, .int .i32 bc] ∧
      ba.toInt = a ∧ bb.toInt = b ∧ bc.toInt = c := by
  obtain ⟨v1, t1, rfl, ha1, h1⟩ := mapM_toAbsVal_cons h
  obtain ⟨v2, t2, rfl, ha2, h2⟩ := mapM_toAbsVal_cons h1
  obtain ⟨v3, t3, rfl, ha3, h3⟩ := mapM_toAbsVal_cons h2
  have hnil := mapM_toAbsVal_nil h3
  subst hnil
  cases v1 <;> simp [toAbsVal] at ha1
  rename_i k1 b1; obtain ⟨rfl, rfl⟩ := ha1
  cases v2 <;> simp [toAbsVal] at ha2
  rename_i k2 b2; obtain ⟨rfl, rfl⟩ := ha2
  cases v3 <;> simp [toAbsVal] at ha3
  rename_i k3 b3; obtain ⟨rfl, rfl⟩ := ha3
  exact ⟨b1, b2, b3, rfl, rfl, rfl, rfl⟩

theorem ext_fcntl_fl (tags : TypeEnv) : FcntlFlValid Libc.call tags := by
  intro fd cmd arg oldErr hcmd
  refine ⟨rfl, fun o g m os coerced h F hmap _ hP hcF hh hns => ?_⟩
  obtain ⟨bfd, bcmd, barg, rfl, rfl, rfl, rfl⟩ := mapM_toAbsVal_i32_3 hmap
  have hok : Libc.fcntlExtOk [.int .i32 bfd, .int .i32 bcmd, .int .i32 barg] m os = true := by
    unfold Libc.fcntlExtOk
    cases hopen : Libc.isOpenFd os bfd
    · simp [hopen]
    · simp [hopen, Libc.argAsInt?]
      rcases hcmd with hc | hc
      · right; left
        exact ⟨⟨fun h => (by cases h.symm.trans hc), fun h => (by cases h.symm.trans hc)⟩,
          fun h => (by cases h.symm.trans hc)⟩
      · left; right; exact hc
  have hcall : Libc.call o "fcntl" [.int .i32 bfd, .int .i32 bcmd, .int .i32 barg] m os =
      let r := Libc.fcntlExtRun o [.int .i32 bfd, .int .i32 bcmd, .int .i32 barg] m os
      .ok r.1 r.2.1 r.2.2 := by
    change Libc.fcntlFull o [.int .i32 bfd, .int .i32 bcmd, .int .i32 barg] m os = _
    simp [Libc.fcntlFull, Libc.fcntlExt, hok]
  rw [hcall]
  have holdRange : Core.IntKind.i32.inRange oldErr := by
    rcases hP with ⟨_, _, _, _, _, _, _, _, ⟨sv, hdec, hto⟩, _⟩
    cases sv <;> simp [toAbsVal] at hto
    rename_i k bv; obtain ⟨rfl, rfl⟩ := hto; exact bv32_inRange bv
  have hns' : NoSig (os.sealSig (isSigExt "fcntl") os) :=
    noSig_sealSig hns (by intro hs; cases hs)
  by_cases hopen : Libc.isOpenFd os bfd = true
  · rcases hcmd with hc | hc
    · have hcmd3 : bcmd = 3 := by
        apply BitVec.eq_of_toNat_eq
        have hlt := bcmd.isLt; have h3 : (3 : BitVec 32).toNat = 3 := rfl
        simp only [BitVec.toInt] at hc; split at hc <;> omega
      subst hcmd3
      by_cases hfail : o.fail = true
      · obtain ⟨h', hpt', hc', hh', hsd', hro'⟩ :=
          setErrno_ok hP hcF hh (Libc.oracleErrno o Libc.errnoEBADF)
        refine ⟨.int .i32 (BitVec.ofInt 32 (-1)), .int .i32 (BitVec.ofInt 32 (-1)).toInt,
          h', Libc.setErrno m os (Libc.oracleErrno o Libc.errnoEBADF), os, ?_, ?_,
          ⟨_, _, rfl, bv32_inRange _, bv32_inRange _, hpt'⟩, hc', hh', hsd', rfl, hns', hro'⟩
        · simp [Libc.fcntlExtRun, hopen, hfail]
        · rfl
      · refine ⟨.int .i32 (BitVec.ofInt 32 (max 0 o.num)),
          .int .i32 (BitVec.ofInt 32 (max 0 o.num)).toInt, h, m, os, ?_, ?_,
          ⟨_, oldErr, rfl, bv32_inRange _, holdRange, hP⟩, hcF, hh, rfl, rfl, hns', fun _ _ hr => hr⟩
        · simp [Libc.fcntlExtRun, hopen, hfail]
        · rfl
    · have hcmd4 : bcmd = 4 := by
        apply BitVec.eq_of_toNat_eq
        have hlt := bcmd.isLt; have h4 : (4 : BitVec 32).toNat = 4 := rfl
        simp only [BitVec.toInt] at hc; split at hc <;> omega
      subst hcmd4
      by_cases hfail : o.fail = true
      · obtain ⟨h', hpt', hc', hh', hsd', hro'⟩ :=
          setErrno_ok hP hcF hh (Libc.oracleErrno o Libc.errnoEINVAL)
        refine ⟨.int .i32 (BitVec.ofInt 32 (-1)), .int .i32 (BitVec.ofInt 32 (-1)).toInt,
          h', Libc.setErrno m os (Libc.oracleErrno o Libc.errnoEINVAL), os, ?_, ?_,
          ⟨_, _, rfl, bv32_inRange _, bv32_inRange _, hpt'⟩, hc', hh', hsd', rfl, hns', hro'⟩
        · simp [Libc.fcntlExtRun, hopen, hfail]
        · rfl
      · refine ⟨.int .i32 0, .int .i32 0, h, m, os, ?_, ?_,
          ⟨0, oldErr, rfl, by decide, holdRange, hP⟩, hcF, hh, rfl, rfl, hns', fun _ _ hr => hr⟩
        · simp [Libc.fcntlExtRun, hopen, hfail]
        · rfl
  · obtain ⟨h', hpt', hc', hh', hsd', hro'⟩ := setErrno_ok hP hcF hh Libc.errnoEBADF
    refine ⟨.int .i32 (BitVec.ofInt 32 (-1)), .int .i32 (BitVec.ofInt 32 (-1)).toInt,
      h', Libc.setErrno m os Libc.errnoEBADF, os, ?_, ?_,
      ⟨_, _, rfl, bv32_inRange _, bv32_inRange _, hpt'⟩, hc', hh', hsd', rfl, hns', hro'⟩
    · simp [Libc.fcntlExtRun, hopen]
    · simp [toAbsVal, IntKind.signed]

theorem ext_select_sleep (tags : TypeEnv) : SelectSleepValid Libc.call tags := by
  intro bt ot lt ht oldErr hot hlt hht
  refine ⟨rfl, fun o g m os coerced h F hmap ⟨blk, hblk, hbsz⟩ hP hcF hh hns => ?_⟩
  obtain ⟨v0, t0, rfl, h0, hm0⟩ := mapM_toAbsVal_cons hmap
  obtain ⟨v1, t1, rfl, h1, hm1⟩ := mapM_toAbsVal_cons hm0
  obtain ⟨v2, t2, rfl, h2, hm2⟩ := mapM_toAbsVal_cons hm1
  obtain ⟨v3, t3, rfl, h3, hm3⟩ := mapM_toAbsVal_cons hm2
  obtain ⟨v4, t4, rfl, h4, hm4⟩ := mapM_toAbsVal_cons hm3
  have hnil := mapM_toAbsVal_nil hm4
  subst hnil
  cases v0 <;> simp [toAbsVal] at h0
  rename_i k0 b0; obtain ⟨rfl, hb0⟩ := h0
  have hb0Zero : b0.toInt = 0 := by simpa [IntKind.signed] using hb0
  cases v1 <;> simp [toAbsVal] at h1
  cases v2 <;> simp [toAbsVal] at h2
  cases v3 <;> simp [toAbsVal] at h3
  cases v4 <;> simp [toAbsVal] at h4
  rename_i b4 o4 s4; obtain ⟨rfl, rfl, rfl, rfl⟩ := h4
  have hreadOk : Libc.readableAt m (.ptr b4 o4 s4) 16 = true := by
    simp only [Libc.readableAt, hblk, Mem.inSubBounds, Bool.and_eq_true,
      decide_eq_true_eq]
    exact ⟨hot, hlt, hht, hbsz⟩
  have hns' : NoSig (os.sealSig (isSigExt "select") os) :=
    noSig_sealSig hns (by intro hs; cases hs)
  by_cases hfail : o.fail = true
  · obtain ⟨h', hpt', hc', hh', hsd', hro'⟩ :=
      setErrno_ok hP hcF hh (Libc.oracleErrno o Libc.errnoEINTR)
    refine ⟨.int .i32 (BitVec.ofInt 32 (-1)), .int .i32 (-1), h', _, os, ?_, rfl,
      ⟨-1, _, rfl, .inr rfl, bv32_inRange _, hpt'⟩, hc', hh', hsd', rfl, hns', hro'⟩
    change Libc.select o [.int .i32 b0, .null, .null, .null, .ptr b4 o4 s4] m os = _
    simp [Libc.select, Libc.selectCore, Libc.optReadable, Libc.timespecBytes,
      hreadOk, hb0Zero, hfail, Libc.errI32]
  · have holdRange : Core.IntKind.i32.inRange oldErr := by
      rcases hP with ⟨_, _, _, _, _, _, _, _, ⟨sv, hdec, hto⟩, _⟩
      cases sv <;> simp [toAbsVal] at hto
      rename_i k bv; obtain ⟨rfl, rfl⟩ := hto; exact bv32_inRange bv
    refine ⟨.int .i32 (BitVec.ofInt 32 0), .int .i32 0, h, m, os, ?_, rfl,
      ⟨0, oldErr, rfl, .inl rfl, holdRange, hP⟩, hcF, hh, rfl, rfl, hns', fun _ _ hr => hr⟩
    change Libc.select o [.int .i32 b0, .null, .null, .null, .ptr b4 o4 s4] m os = _
    simp [Libc.select, Libc.selectCore, Libc.optReadable, Libc.timespecBytes,
      hreadOk, hb0Zero, hfail, Libc.okI32]

private theorem strnBytes_some_of_strnReadable {m : Mem} {b : BlockId}
    {so : Int64} {sub : SubObj} {n : Nat}
    (hr : StrnReadable m b so.toInt sub.lo sub.hi n) :
    ∃ bs, Libc.strnBytes m b so sub n 0 = some bs := by
  obtain ⟨blk, hblk, h0, hlo, hsz, hcase⟩ := hr
  have hstep : ∀ (acc : List UInt8) (rem k : Nat),
      k + rem = n →
      ((so.toInt.toNat + n ≤ sub.hi ∧ ∀ i < n, ∃ u : UInt8, blk.bytes (so.toInt.toNat + i) = .byte u) ∨
       (∃ j < n, k ≤ j ∧ so.toInt.toNat + j + 1 ≤ sub.hi ∧ blk.bytes (so.toInt.toNat + j) = .byte 0 ∧
         ∀ i < j, ∃ u : UInt8, blk.bytes (so.toInt.toNat + i) = .byte u)) →
      ∃ bs, Libc.strnBytes.go m b so sub acc rem k = some bs := by
    intro acc rem
    induction rem generalizing acc with
    | zero => intro _ _ _; exact ⟨acc.reverse, rfl⟩
    | succ rem' ih =>
      intro k hk hc
      have hkLt : k < n := by omega
      have ⟨hhiK, u, hu⟩ : so.toInt.toNat + k + 1 ≤ sub.hi ∧ ∃ u : UInt8, blk.bytes (so.toInt.toNat + k) = .byte u := by
        rcases hc with ⟨hhiN, hall⟩ | ⟨j, hjN, hkj, hhiJ, hnulJ, hallJ⟩
        · exact ⟨by omega, hall k hkLt⟩
        · by_cases hkjEq : k = j
          · subst hkjEq; exact ⟨hhiJ, 0, hnulJ⟩
          · exact ⟨by omega, hallJ k (by omega)⟩
      have hlt63 : so.toInt.toNat + k < 2 ^ 63 := by
        have := blk.sizeLt; simp only [ptrDiffLimit] at this; omega
      have hsum : so.toInt + (k : Int) = ((so.toInt.toNat + k : Nat) : Int) := by
        rw [Int.natCast_add, Int.toNat_of_nonneg h0]
      have hkLt63 : k < 2 ^ 63 := Nat.lt_of_le_of_lt (Nat.le_add_left k so.toInt.toNat) hlt63
      have hoffEq : (so + Int64.ofInt ↑k).toInt = ((so.toInt.toNat + k : Nat) : Int) := by
        rw [Int64.toInt_add, Heaplet.int64_ofInt_nat hkLt63, hsum]
        have hloB : -((Int64.size : Int) / 2) ≤ ((so.toInt.toNat + k : Nat) : Int) := by
          have : (Int64.size : Int) = 2 ^ 64 := rfl; omega
        have hhiB : ((so.toInt.toNat + k : Nat) : Int) < ((Int64.size : Int) / 2) := by
          have : (Int64.size : Int) = 2 ^ 64 := rfl; omega
        exact Int.bmod_eq_of_le hloB hhiB
      have hread1 : m.readBytes b (so + Int64.ofInt ↑k) sub 1 = some [.byte u] := by
        unfold Mem.readBytes
        have hsubOk : Mem.inSubBounds blk sub (so + Int64.ofInt ↑k) 1 = true := by
          simp only [Mem.inSubBounds, hoffEq, Int.toNat_natCast, Bool.and_eq_true,
            decide_eq_true_eq]
          exact ⟨Int.natCast_nonneg _, Nat.le_trans hlo (Nat.le_add_right _ _), hhiK, hsz⟩
        simp only [hblk, bind, Option.bind, guard, hsubOk, ↓reduceIte, pure, Pure.pure,
          List.range_one, List.map_cons, List.map_nil, Nat.add_zero, hoffEq, Int.toNat_natCast, hu]
      unfold Libc.strnBytes.go
      have hInt64 : Int64.ofInt (so.toInt + ↑k) = so + Int64.ofInt ↑k := by
        apply Int64.toInt_inj.mp
        rw [hoffEq, hsum, Heaplet.int64_ofInt_nat hlt63]
      rw [hInt64, hread1]
      by_cases hu0 : u = 0
      · subst hu0; exact ⟨(0 :: acc).reverse, rfl⟩
      · split
        · rename_i he; exact absurd (MemByte.byte.inj (List.cons.inj (Option.some.inj he)).1) hu0
        · rename_i c _ he
          have hcu : c = u := (MemByte.byte.inj (List.cons.inj (Option.some.inj he)).1).symm
          subst hcu
          refine ih (c :: acc) (k + 1) (by rw [Nat.add_right_comm, Nat.add_assoc]; exact hk) ?_
          rcases hc with hL | ⟨j, hjN, hkj, hhiJ, hnulJ, hallJ⟩
          · exact .inl hL
          · have hkjNe : k ≠ j := by
              intro heq; subst heq; rw [hnulJ] at hu; exact hu0 (MemByte.byte.inj hu).symm
            exact .inr ⟨j, hjN, Nat.succ_le_of_lt (Nat.lt_of_le_of_ne hkj hkjNe), hhiJ, hnulJ, hallJ⟩
        · rename_i _ h2; exact absurd rfl (h2 u)
  refine hstep [] n 0 (by omega) ?_
  rcases hcase with hL | ⟨j, hjN, hhiJ, hnulJ, hallJ⟩
  · exact .inl hL
  · exact .inr ⟨j, hjN, Nat.zero_le _, hhiJ, hnulJ, hallJ⟩

theorem ext_strncmp : StrncmpValid Libc.call := by
  intro b1 b2 o1 o2 l1 h1 l2 h2 n hnMax
  refine ⟨rfl, fun o g m os coerced h F hmap ⟨hr1, hr2⟩ hP hcF hh hns => ?_⟩
  obtain ⟨v1, t1, rfl, hm1, h1'⟩ := mapM_toAbsVal_cons hmap
  obtain ⟨v2, t2, rfl, hm2, h2'⟩ := mapM_toAbsVal_cons h1'
  obtain ⟨v3, t3, rfl, hm3, h3'⟩ := mapM_toAbsVal_cons h2'
  have hnil := mapM_toAbsVal_nil h3'
  subst hnil
  cases v1 <;> simp [toAbsVal] at hm1
  rename_i b1' so1 sub1; obtain ⟨rfl, rfl, rfl, rfl⟩ := hm1
  cases v2 <;> simp [toAbsVal] at hm2
  rename_i b2' so2 sub2; obtain ⟨rfl, rfl, rfl, rfl⟩ := hm2
  cases v3 <;> simp [toAbsVal] at hm3
  rename_i k3 bn; obtain ⟨rfl, hbn⟩ := hm3
  have hbnNat : bn.toNat = n := by
    simp only [IntKind.signed, Bool.false_eq_true, ↓reduceIte, Int.ofNat_inj] at hbn
    exact hbn
  obtain ⟨bs1, hbs1⟩ := strnBytes_some_of_strnReadable hr1
  obtain ⟨bs2, hbs2⟩ := strnBytes_some_of_strnReadable hr2
  let res := Libc.cmpResult o (Libc.cmpBytes bs1 bs2)
  refine ⟨.int .i32 res, .int .i32 res.toInt, h, m, os, ?_, rfl,
    ⟨res.toInt, rfl, bv32_inRange res, hP⟩, hcF, hh, rfl, rfl,
    noSig_sealSig hns (by intro hs; cases hs), fun _ _ hr => hr⟩
  change Libc.strncmp o [.ptr b1' so1 sub1, .ptr b2' so2 sub2, .int .u64 bn] m os = _
  simp [Libc.strncmp, hbnNat, hbs1, hbs2, res]

private theorem strlenAt_cstrBytes_of_cstrReadable {m : Mem} {b : BlockId}
    {so : Int64} {sub : SubObj} {str : List UInt8}
    (hr : CstrReadable m b so.toInt sub.lo sub.hi str) :
    m.strlenAt b so sub = some str.length ∧ Libc.cstrBytes m b so sub false = some str := by
  obtain ⟨blk, hblk, h0, hlo, hhi, hsz, hby, hnul⟩ := hr
  have hgo : ∀ (rem idx : Nat), idx + rem = str.length →
      Mem.strlenAt.go sub blk so.toInt.toNat (so.toInt.toNat + idx) = some str.length := by
    intro rem
    induction rem with
    | zero =>
      intro idx hidx
      have heq : idx = str.length := by omega
      subst heq
      unfold Mem.strlenAt.go
      have hlt : so.toInt.toNat + str.length < sub.hi := by omega
      simp only [hlt, ↓reduceDIte, hnul, Nat.add_sub_cancel_left]
    | succ rem' ih =>
      intro idx hidx
      have hltIdx : idx < str.length := by omega
      have hbd : so.toInt.toNat + idx < sub.hi := by omega
      obtain ⟨hnz, hbi⟩ := hby idx hltIdx
      unfold Mem.strlenAt.go
      simp only [hbd, ↓reduceDIte, hbi]
      have _ := hnz
      rw [Nat.add_assoc]; exact ih (idx + 1) (by omega)
  have hstrlen : m.strlenAt b so sub = some str.length := by
    unfold Mem.strlenAt
    have hcond : (0 ≤ so.toInt && decide (sub.lo ≤ so.toInt.toNat ∧ so.toInt.toNat ≤ sub.hi ∧ sub.hi ≤ blk.size)) = true := by
      simp only [Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨h0, hlo, by omega, hsz⟩
    simp only [hblk, bind, Option.bind, guard, hcond, ↓reduceIte, pure, Pure.pure]
    simpa using hgo str.length 0 (by omega)
  have hread : m.readBytes b so sub str.length = some (str.map MemByte.byte) := by
    unfold Mem.readBytes
    have hsubOk : Mem.inSubBounds blk sub so str.length = true := by
      simp only [Mem.inSubBounds, Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨h0, hlo, by omega, hsz⟩
    simp only [hblk, bind, Option.bind, guard, hsubOk, ↓reduceIte, pure, Pure.pure, Option.some.injEq]
    apply List.ext_getElem (by simp)
    intro i hi1 hi2
    simp only [List.getElem_map, List.getElem_range]
    exact (hby i (by simpa using hi2)).2
  have hall : ∀ (acc : List UInt8) (xs : List UInt8),
      Libc.allConcreteBytes.go acc (xs.map MemByte.byte) = some (acc.reverse ++ xs) := by
    intro acc xs
    induction xs generalizing acc with
    | nil => simp [Libc.allConcreteBytes.go]
    | cons x rest ih =>
      simp only [List.map_cons, Libc.allConcreteBytes.go, ih, List.reverse_cons, List.append_assoc,
        List.singleton_append]
  have hcstr : Libc.cstrBytes m b so sub false = some str := by
    simp only [Libc.cstrBytes, hstrlen, Option.bind_some, Bool.false_eq_true, ↓reduceIte, hread,
      Libc.allConcreteBytes, hall [] str, List.reverse_nil, List.nil_append]
  exact ⟨hstrlen, hcstr⟩

theorem ext_strcspn : StrcspnValid Libc.call := by
  intro b1 b2 o1 o2 l1 h1 l2 h2 s1 s2 hs1Max
  refine ⟨rfl, fun o g m os coerced h F hmap ⟨hr1, hr2⟩ hP hcF hh hns => ?_⟩
  obtain ⟨v1, t1, rfl, hm1, h1'⟩ := mapM_toAbsVal_cons hmap
  obtain ⟨v2, t2, rfl, hm2, h2'⟩ := mapM_toAbsVal_cons h1'
  have hnil := mapM_toAbsVal_nil h2'
  subst hnil
  cases v1 <;> simp [toAbsVal] at hm1
  rename_i b1' so1 sub1; obtain ⟨rfl, rfl, rfl, rfl⟩ := hm1
  cases v2 <;> simp [toAbsVal] at hm2
  rename_i b2' so2 sub2; obtain ⟨rfl, rfl, rfl, rfl⟩ := hm2
  obtain ⟨hlen1, hcstr1⟩ := strlenAt_cstrBytes_of_cstrReadable hr1
  obtain ⟨_, hcstr2⟩ := strlenAt_cstrBytes_of_cstrReadable hr2
  let idx := (s1.findIdx? (fun c => s2.contains c)).getD s1.length
  have hidxLe : idx ≤ s1.length := by
    dsimp only [idx]
    have hfind : ∀ (xs : List UInt8) (k : Nat),
        xs.findIdx? (fun c => s2.contains c) = some k → k < xs.length := by
      intro xs
      induction xs with
      | nil => intro k h; simp at h
      | cons x rest ih =>
        intro k h
        simp only [List.findIdx?_cons] at h
        cases hc : s2.contains x
        · simp only [hc, Bool.false_eq_true, ↓reduceIte, Option.map_eq_some_iff] at h
          obtain ⟨k', hk', rfl⟩ := h
          exact Nat.succ_lt_succ (ih k' hk')
        · simp only [hc, ↓reduceIte, Option.some.injEq] at h
          subst h; exact Nat.zero_lt_succ _
    cases hf : s1.findIdx? (fun c => s2.contains c) with
    | none => exact Nat.le_refl _
    | some k => exact Nat.le_of_lt (hfind s1 k hf)
  have hbv : (BitVec.ofNat 64 idx).toNat = idx := by
    rw [BitVec.toNat_ofNat]
    have hmax : Core.IntKind.u64.maxVal = 2 ^ 64 - 1 := rfl
    exact Nat.mod_eq_of_lt (by omega)
  refine ⟨.int .u64 (BitVec.ofNat 64 idx), .int .u64 idx, h, m, os, ?_, ?_,
    ⟨idx, rfl, hidxLe, rfl, hP⟩, hcF, hh, rfl, rfl,
    noSig_sealSig hns (by intro hs; cases hs), fun _ _ hr => hr⟩
  · change Libc.strcspn [.ptr b1' so1 sub1, .ptr b2' so2 sub2] m os = _
    simp [Libc.strcspn, Libc.firstOf, hlen1, hcstr1, hcstr2, idx]
  · simp only [toAbsVal, IntKind.signed, Bool.false_eq_true, ↓reduceIte, Option.some.injEq,
      AbsVal.int.injEq, true_and]
    exact congrArg Nat.cast hbv

end Logic
