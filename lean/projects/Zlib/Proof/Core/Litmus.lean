import Zlib.Safety

/-!
# Black-Box Client Compositional Litmus Tests (`Zlib.Proof.Core.Litmus`)

Imports **only** `Zlib.Safety` (zero `Zlib.Proof.*` imports) and proves end-to-end
that consecutive calls preserve caller memory, avoid undefined behavior, admit returns under a
finite read budget, and free stream allocations. Both proofs use `Goal.libz_safety`.

1. `litmus_deflate_pipeline`: `deflateInit_` → client buffer setup (`ClientFrame`) →
   `deflate(Z_NO_FLUSH)` → chained `deflate(Z_FINISH)` (without touching `strm`) → `deflateEnd`.
2. `litmus_inflate_pipeline`: `inflateInit_` → client buffer setup (`ClientFrame`) →
   `inflate(Z_NO_FLUSH)` → chained `inflate(Z_FINISH)` (including full-output / window-allocated
   continuation) → `inflateEnd`.
-/

namespace Zlib.Spec.Litmus

open C99 Machine C99.Sem Zlib.Spec

/-- A default compression header with no optional payload requires no length fields. -/
theorem deflateHeaderWithoutPayload {tags : TypeEnv} {owned : BlockSet} {m : Mem} {h : Val}
    (cell : TypedCell tags m h (.structTy "gz_header_s"))
    (outside : DisjointFrom h owned)
    (scalar : ∀ f ∈ ["text", "time", "os", "hcrc"], ∃ v, readField? tags m h "gz_header_s" f = some v)
    (absent : ∀ f ∈ ["extra", "name", "comment"], readField? tags m h "gz_header_s" f = some .null) :
    DeflateHeaderReady tags owned m h := by
  have separate : DisjointFrom .null owned := fun _ he => by cases he
  exact Or.inr ⟨cell, outside, scalar _ (by decide), scalar _ (by decide), scalar _ (by decide), scalar _ (by decide),
    ⟨.null, 0, absent _ (by decide), fun hne => (hne rfl).elim, Or.inl rfl⟩,
    ⟨.null, absent _ (by decide), Or.inl rfl, separate⟩,
    ⟨.null, absent _ (by decide), Or.inl rfl, separate⟩⟩

private theorem streamAllocationUnowned {tags : TypeEnv} {owned : BlockSet} {v : ClientView}
    {m : Mem} {b : BlockId} {k : StreamKind} (alive : StreamAlive tags owned v m (.ptr b 0) k)
    (off : Int64) : DisjointFrom (.ptr b off) owned := by
  rcases alive with impossible | h
  · cases impossible
  · exact h.2.2

/-- Two result pointers may designate the same integer immediately after an active stream. -/
theorem deflatePendingSharedResult {tags : TypeEnv} {owned : BlockSet} {v : ClientView}
    {m : Mem} {b : BlockId}
    (layout : sizeofTy tags (.structTy "z_stream_s") = 112)
    (alive : StreamAlive tags owned v m (.ptr b 0) .deflate)
    (cell : TypedCell tags m (.ptr b 112) (.int .u32)) :
    Zlib.Deflate.deflatePending_contract.pre tags owned v m [.ptr b 0, .ptr b 112, .ptr b 112] := by
  have outside := streamAllocationUnowned alive 112
  have sep : SeparatedSlices (Val.ptr b 112) 4 (.ptr b 0) 112 :=
    Or.inr (Or.inr (Or.inr (by decide)))
  have usz : sizeofTy tags (.int .u32) = 4 := by simp [sizeofTy, sizeofAux, IntKind.bytes, IntKind.bits]
  have isz : sizeofTy tags (.int .i32) = 4 := by simp [sizeofTy, sizeofAux, IntKind.bytes, IntKind.bits]
  have signedCell : TypedCell tags m (.ptr b 112) (.int .i32) := by
    simpa [C99.Spec.TypedCell, usz, isz, alignofTy, alignofAux, IntKind.align, IntKind.bytes, IntKind.bits] using cell
  refine ⟨alive, ⟨Or.inr cell, outside, ?_⟩, Or.inr signedCell, outside, ?_⟩
  · simpa only [usz, layout] using sep
  · simpa only [isz, layout] using sep

/-- A caller querying only the dictionary length can store it immediately after its stream. -/
theorem deflateGetDictionaryAdjacentLength {tags : TypeEnv} {owned : BlockSet} {v : ClientView}
    {m : Mem} {b : BlockId} (layout : sizeofTy tags (.structTy "z_stream_s") = 112)
    (alive : StreamAlive tags owned v m (.ptr b 0) .deflate)
    (cell : TypedCell tags m (.ptr b 112) (.int .u32)) :
    let c := Zlib.Deflate.deflateGetDictionary_contract
    let args : List Val := [.ptr b 0, .null, .ptr b 112]
    c.pre tags owned v m args ∧
      ∀ written, c.modSet tags owned v m args written → args[0]?.bind PtrBlock = some written := by
  have outside := streamAllocationUnowned alive 112
  have size : sizeofTy tags (.int .u32) = 4 := by simp [sizeofTy, sizeofAux, IntKind.bytes, IntKind.bits]
  constructor
  · refine ⟨alive, Or.inl rfl, Or.inr cell, outside, ?_⟩
    simpa only [size, layout] using
      (show SeparatedSlices (Val.ptr b 112) 4 (.ptr b 0) 112 from Or.inr (Or.inr (Or.inr (by decide))))
  · intro written touched
    simpa [Zlib.Deflate.deflateGetDictionary_contract, writes, PtrBlock] using touched

private theorem adjacentDictionaryWritable {tags : TypeEnv} {owned : BlockSet} {v : ClientView}
    {m : Mem} {b : BlockId} {k : StreamKind} (isDeflate : Bool)
    (layout : sizeofTy tags (.structTy "z_stream_s") = 112) (alive : StreamAlive tags owned v m (.ptr b 0) k)
    (buffer : Writable m (.ptr b 116) 32768) : DictWritable tags owned m (.ptr b 0) (.ptr b 116) isDeflate := by
  have capacity (n : Nat) : Writable m (.ptr b 116) (min n 32768) := by
    obtain ⟨bid, off, blk, eq, live, perm, bounds⟩ := buffer
    cases eq
    refine ⟨b, 116, blk, rfl, live, perm, ?_⟩
    simp [Mem.inBounds] at bounds ⊢
    omega
  refine Or.inr ⟨streamAllocationUnowned alive 116, ?_, capacity _⟩
  rw [layout]
  exact Or.inr (Or.inr (Or.inr (Or.inr (by decide))))

/-- The dictionary bytes and their length can occupy separate fields in the deflate stream allocation. -/
theorem deflateGetDictionaryAdjacentBuffers {tags : TypeEnv} {owned : BlockSet} {v : ClientView}
    {m : Mem} {b : BlockId} (layout : sizeofTy tags (.structTy "z_stream_s") = 112)
    (alive : StreamAlive tags owned v m (.ptr b 0) .deflate)
    (cell : TypedCell tags m (.ptr b 112) (.int .u32)) (buffer : Writable m (.ptr b 116) 32768) :
    Zlib.Deflate.deflateGetDictionary_contract.pre tags owned v m [.ptr b 0, .ptr b 116, .ptr b 112] := by
  obtain ⟨_, _, lengthCell⟩ := (deflateGetDictionaryAdjacentLength layout alive cell).1
  exact ⟨alive, adjacentDictionaryWritable true layout alive buffer, lengthCell⟩

/-- An inflater can return its dictionary into the same caller layout as a deflater. -/
theorem inflateGetDictionaryAdjacentBuffers {tags : TypeEnv} {owned : BlockSet} {v : ClientView}
    {m : Mem} {b : BlockId} (layout : sizeofTy tags (.structTy "z_stream_s") = 112)
    (alive : StreamAlive tags owned v m (.ptr b 0) .inflate)
    (cell : TypedCell tags m (.ptr b 112) (.int .u32)) (buffer : Writable m (.ptr b 116) 32768) :
    Zlib.Inflate.inflateGetDictionary_contract.pre tags owned v m [.ptr b 0, .ptr b 116, .ptr b 112] := by
  refine ⟨alive, adjacentDictionaryWritable false layout alive buffer, Or.inr cell, streamAllocationUnowned alive 112, ?_⟩
  have size : sizeofTy tags (.int .u32) = 4 := by simp [sizeofTy, sizeofAux, IntKind.bytes, IntKind.bits]
  rw [size, layout]
  exact Or.inr (Or.inr (Or.inr (by decide)))

/-- The caller can register a complete writable gzip header immediately after its stream. -/
theorem inflateGetHeaderAdjacent {tags : TypeEnv} {owned : BlockSet} {v : ClientView} {m : Mem} {b : BlockId}
    (streamSize : sizeofTy tags (.structTy "z_stream_s") = 112)
    (headerSize : sizeofTy tags (.structTy "gz_header_s") = 80)
    (alive : StreamAlive tags owned v m (.ptr b 0) .inflate)
    (cell : TypedCell tags m (.ptr b 112) (.structTy "gz_header_s")) :
    Zlib.Inflate.inflateGetHeader_contract.pre tags owned v m [.ptr b 0, .ptr b 112] := by
  refine ⟨alive, Or.inr ⟨cell, streamAllocationUnowned alive 112, ?_⟩⟩
  rw [streamSize, headerSize]
  exact Or.inr (Or.inr (Or.inr (by decide)))

/-! ## 1. Black-Box `initLibz` & Trivial Callback Helpers -/

private theorem lookup_append_some {α β : Type} [BEq α] {l1 l2 : List (α × β)} {k : α} {v : β}
    (h : l1.lookup k = some v) : (l1 ++ l2).lookup k = some v := by
  induction l1 with
  | nil => simp at h
  | cons hd tl ih =>
    rcases hd with ⟨k', v'⟩
    simp only [List.cons_append, List.lookup] at h ⊢
    cases hbeq : k == k' <;> simp_all

private def tuProtoEntries (tu : TU) : List (String × FnSig) :=
  tu.items.filterMap fun
    | .fnDef f => some (f.name, (f.retTy, f.params.map (·.ty), f.variadic))
    | .fnProto _ r n ps v => some (n, (r, ps.map (·.ty), v))
    | _ => none

private theorem filterMap_flatMap {α β γ : Type} (f : α → List β) (g : β → Option γ) (xs : List α) :
    (xs.flatMap f).filterMap g = xs.flatMap fun a => (f a).filterMap g := by
  induction xs with
  | nil => rfl
  | cons _ _ ih => simp only [List.flatMap_cons, List.filterMap_append, ih]

private theorem progOfTUs_fnProtos_head {h : TU} {rest : List TU} {sym : String} {sig : FnSig}
    (hlu : (tuProtoEntries h).lookup sym = some sig) :
    (progOfTUs (h :: rest)).fnProtos sym = some sig := by
  unfold progOfTUs
  dsimp only
  rw [filterMap_flatMap]
  change ((tuProtoEntries h ++ rest.flatMap tuProtoEntries) ++ stdLibcProtos).lookup sym = some sig
  rw [List.append_assoc]
  exact lookup_append_some hlu

private theorem initProg_props {tus globBase staticBase strBase errnoBase p gEnv m0 os0}
    (h : initProg tus globBase staticBase strBase errnoBase = some (p, gEnv, m0, os0)) :
    p.tags = (progOfTUs tus).tags ∧ p.fnProtos = (progOfTUs tus).fnProtos ∧ os0.strerrorBlk = none := by
  unfold initProg at h
  simp only [bind, Option.bind] at h
  split at h <;> try contradiction
  simp only at h
  split at h <;> try contradiction
  simp only at h
  split at h <;> try contradiction
  simp only [pure, Pure.pure, Option.some.injEq, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _, _, rfl⟩
  exact ⟨rfl, rfl, rfl⟩

private theorem initLibz_fnProto {globBase staticBase strBase errnoBase prog gEnv m0 os0 sym sig}
    (hinit : initLibz globBase staticBase strBase errnoBase = some (prog, gEnv, m0, os0))
    (hne : (sym == "LSEEK") = false)
    (hlu : (tuProtoEntries Zlib.Headers.abiCommonH).lookup sym = some sig) :
    prog.fnProtos sym = some sig := by
  unfold initLibz at hinit
  dsimp only [bind, Option.bind] at hinit
  split at hinit <;> try contradiction
  rename_i initRes heq
  rcases initRes with ⟨p, env, m, os⟩
  obtain ⟨_, hfp, _⟩ := initProg_props heq
  simp only [pure, Pure.pure, Option.some.injEq, Prod.mk.injEq] at hinit
  rcases hinit with ⟨rfl, _, _, _⟩
  dsimp only
  rw [hne]
  simp only [Bool.false_eq_true, ↓reduceIte, hfp]
  exact progOfTUs_fnProtos_head hlu

private theorem callState_exists_of_proto {prog gEnv m os fnName args sig}
    (hp : prog.fnProtos fnName = some sig) :
    ∃ s0, callState prog gEnv m os fnName args = some s0 := by
  rcases sig with ⟨rt, ps, var⟩
  unfold callState
  simp only [hp, bind, Option.bind]
  cases args.reverse <;> exact ⟨_, rfl⟩

/-- Standard non-callback external handler satisfying `SafeUserCallbacks` for any finite budget. -/
def trivUserExt : ExtHandler := fun _ args m os out =>
  out = .ok (if args.length == 2 then .int .u32 0 else .int .i32 0) m os

private theorem trivUserExt_safe (tags : TypeEnv) (m0 : Mem) (v : ClientView) (owned : BlockSet) :
    SafeUserCallbacks tags m0 v owned (fun _ => False) (fun _ => False) trivUserExt := by
  refine ⟨fun _ _ m os _ _ => ⟨_, m, os, rfl⟩, ?_⟩
  intro sym args m os out hout
  subst hout
  refine ⟨(fun h => nomatch h), fun ret m' os' heq => ?_⟩
  injection heq with hret hm hos
  subst hret; subst hm; subst hos
  refine ⟨rfl, rfl,
    ⟨fun _ _ _ => rfl, fun b _ hn hs _ => by rw [hn] at hs; cases hs⟩,
    fun b _ hs _ => Or.inl (by simp [hs]),
    fun b blk blk' h1 h2 hk => by rw [h1] at h2; cases h2; exact hk,
    ?_, ?_, Nat.le_refl _,
    fun b blk hb hk => ⟨fun _ => hb, blk, hb, hk⟩⟩
  · intro op nb noff hargs
    subst hargs
    exact ⟨0, rfl, Or.inl rfl, fun k hk => ⟨k, hk, fun hpos => absurd hpos (Nat.not_lt_zero 0)⟩,
      fun blk hb => ⟨blk, hb, rfl, rfl, rfl, rfl, rfl⟩⟩
  · intro op buf len hargs
    subst hargs
    exact ⟨⟨0, rfl⟩, rfl⟩

/-! ## 2. Reusable Frame, Ownership, and Disjointness Lemmas -/

private theorem non_global_ro_not_strerror
    {Inv : ClientView → BlockSet → Mem → OSState → Prop} {os0 : OSState}
    (hInvObs : ∀ v owned m os, Inv v owned m os →
      os.errnoBlk = os0.errnoBlk ∧
      (∀ b, owned b → (m.blocks b).isSome = true) ∧
      (∀ b, os.strerrorBlk = some b → ∃ blk, m.blocks b = some blk ∧ blk.kind = .global ∧ blk.perm = .ro))
    {v owned m os b blk}
    (hInv : Inv v owned m os) (hb : m.blocks b = some blk)
    (hnot : blk.kind = .stack ∨ blk.perm = .rw) :
    os.strerrorBlk ≠ some b := by
  intro hs
  obtain ⟨_, _, hstr⟩ := hInvObs v owned m os hInv
  obtain ⟨gblk, hgb, hgk, hgp⟩ := hstr b hs
  rw [hb] at hgb; injection hgb with heq; subst heq
  rcases hnot with hk | hp
  · rw [hk] at hgk; cases hgk
  · rw [hp] at hgp; cases hgp

private theorem non_global_ro_not_next_strerror
    {Inv : ClientView → BlockSet → Mem → OSState → Prop} {os0 : OSState}
    (hInvObs : ∀ v owned m os, Inv v owned m os →
      os.errnoBlk = os0.errnoBlk ∧
      (∀ b, owned b → (m.blocks b).isSome = true) ∧
      (∀ b, os.strerrorBlk = some b → ∃ blk, m.blocks b = some blk ∧ blk.kind = .global ∧ blk.perm = .ro))
    {v owned m os os' b blk}
    (hInv : Inv v owned m os) (hoss : OSStepPreserved m os os')
    (hb : m.blocks b = some blk) (hnot : blk.kind = .stack ∨ blk.perm = .rw) :
    os'.strerrorBlk ≠ some b := by
  intro hs'
  rcases hoss.2.2 b hs' with hs | hnone
  · exact non_global_ro_not_strerror hInvObs hInv hb hnot hs
  · simp [hb] at hnone

private theorem unowned_stay_unowned {m : Mem} {owned owned' : BlockSet} {b : BlockId} {blk : Block}
    (hownf : OwnedFresh m owned owned') (hn : ¬ owned b) (hb : m.blocks b = some blk) :
    ¬ owned' b := by
  intro ho'
  rcases hownf b ho' with ho | hnone
  · exact hn ho
  · simp [hb] at hnone

private theorem unowned_stay_unowned_some {m : Mem} {owned owned' : BlockSet} {b : BlockId}
    (hownf : OwnedFresh m owned owned') (hn : ¬ owned b) (hs : (m.blocks b).isSome = true) :
    ¬ owned' b := by
  cases hb : m.blocks b with
  | none => simp [hb] at hs
  | some blk => exact unowned_stay_unowned hownf hn hb

private theorem stack_frame_preserved
    {Inv : ClientView → BlockSet → Mem → OSState → Prop} {os0 : OSState}
    (hInvObs : ∀ v owned m os, Inv v owned m os →
      os.errnoBlk = os0.errnoBlk ∧
      (∀ b, owned b → (m.blocks b).isSome = true) ∧
      (∀ b, os.strerrorBlk = some b → ∃ blk, m.blocks b = some blk ∧ blk.kind = .global ∧ blk.perm = .ro))
    {v owned owned' m m' os os' b blk} {modSet : BlockSet}
    (hInv : Inv v owned m os) (hownf : OwnedFresh m owned owned') (hoss : OSStepPreserved m os os')
    (hfr : FramePreserved m m' (fun x =>
      owned x ∨ owned' x ∨ modSet x ∨ (fun _ => False) x ∨
      x = os.errnoBlk ∨ os.strerrorBlk = some x ∨ os'.strerrorBlk = some x))
    (hb : m.blocks b = some blk) (hnot : blk.kind = .stack ∨ blk.perm = .rw)
    (hno : ¬ owned b) (hnm : ¬ modSet b) (hne : b ≠ os0.errnoBlk) :
    m'.blocks b = some blk := by
  have herr : os.errnoBlk = os0.errnoBlk := (hInvObs v owned m os hInv).1
  have hno' : ¬ owned' b := unowned_stay_unowned hownf hno hb
  have hns : os.strerrorBlk ≠ some b := non_global_ro_not_strerror hInvObs hInv hb hnot
  have hns' : os'.strerrorBlk ≠ some b := non_global_ro_not_next_strerror hInvObs hInv hoss hb hnot
  have hpres := hfr.1 b (by simp [hb]) (by
    rintro (h1 | h2 | h3 | h4 | h5 | h6 | h7)
    · exact hno h1
    · exact hno' h2
    · exact hnm h3
    · exact h4
    · exact hne (herr ▸ h5)
    · exact hns h6
    · exact hns' h7)
  exact hpres.trans hb

private theorem disjoint_errno_str_ptr
    {Inv : ClientView → BlockSet → Mem → OSState → Prop} {os0 : OSState}
    (hInvObs : ∀ v owned m os, Inv v owned m os →
      os.errnoBlk = os0.errnoBlk ∧
      (∀ b, owned b → (m.blocks b).isSome = true) ∧
      (∀ b, os.strerrorBlk = some b → ∃ blk, m.blocks b = some blk ∧ blk.kind = .global ∧ blk.perm = .ro))
    {v owned m os b off blk}
    (hInv : Inv v owned m os) (hb : m.blocks b = some blk)
    (hnot : blk.kind = .stack ∨ blk.perm = .rw) (hne : b ≠ os0.errnoBlk) :
    DisjointFrom (.ptr b off) (fun x => x = os.errnoBlk ∨ os.strerrorBlk = some x) := by
  intro x hx hbad
  simp only [PtrBlock, Option.some.injEq] at hx; subst hx
  have herr := (hInvObs v owned m os hInv).1
  rcases hbad with he | hs
  · exact hne (herr ▸ he)
  · exact non_global_ro_not_strerror hInvObs hInv hb hnot hs

private theorem disjoint_errno_str_of_typedCell
    {Inv : ClientView → BlockSet → Mem → OSState → Prop} {os0 : OSState}
    (hInvObs : ∀ v owned m os, Inv v owned m os →
      os.errnoBlk = os0.errnoBlk ∧
      (∀ b, owned b → (m.blocks b).isSome = true) ∧
      (∀ b, os.strerrorBlk = some b → ∃ blk, m.blocks b = some blk ∧ blk.kind = .global ∧ blk.perm = .ro))
    {tags v owned m os b off ty}
    (hInv : Inv v owned m os) (htc : TypedCell tags m (.ptr b off) ty) (hne : b ≠ os0.errnoBlk) :
    DisjointFrom (.ptr b off) (fun x => x = os.errnoBlk ∨ os.strerrorBlk = some x) ∧
    (m.blocks b).isSome = true := by
  rcases htc with ⟨b', off', blk, heq, hb, hperm, _⟩
  injection heq with hb_eq _; subst hb_eq
  exact ⟨disjoint_errno_str_ptr hInvObs hInv hb (Or.inr hperm) hne, by simp [hb]⟩

private theorem readField_congr_block {tags : TypeEnv} {m1 m2 : Mem} {b : BlockId} {off : Int64}
    {tag fld : String} (h : m1.blocks b = m2.blocks b) :
    readField? tags m1 (.ptr b off) tag fld = readField? tags m2 (.ptr b off) tag fld := by
  unfold readField?
  cases fieldLayout? tags (.structTy tag) fld with
  | none => rfl
  | some p =>
    dsimp only [bind, Option.bind]
    unfold Sem.readVal Mem.readBytes
    simp [h]

private theorem readNatField_of_readField_eq {tags : TypeEnv} {m1 m2 : Mem} {p : Val}
    {tag fld : String} (h : readField? tags m1 p tag fld = readField? tags m2 p tag fld) :
    readNatField? tags m1 p tag fld = readNatField? tags m2 p tag fld := by
  unfold readNatField?
  rw [h]

private theorem readable_congr_block {m1 m2 : Mem} {b : BlockId} {off : Int64} {len : Nat}
    (h : m2.blocks b = m1.blocks b) (hr : Readable m1 (.ptr b off) len) :
    Readable m2 (.ptr b off) len := by
  rcases hr with ⟨b', off', blk, heq, hb, hin, hbytes⟩
  injection heq with h1 h2; subst h1; subst h2
  exact ⟨b, off, blk, rfl, h.trans hb, hin, hbytes⟩

private theorem writable_congr_block {m1 m2 : Mem} {b : BlockId} {off : Int64} {len : Nat}
    (h : m2.blocks b = m1.blocks b) (hw : Writable m1 (.ptr b off) len) :
    Writable m2 (.ptr b off) len := by
  rcases hw with ⟨b', off', blk, heq, hb, hp, hin⟩
  injection heq with h1 h2; subst h1; subst h2
  exact ⟨b, off, blk, rfl, h.trans hb, hp, hin⟩

private theorem disjointFrom_of_ptrBlock {p : Val} {b : BlockId} {s : BlockSet}
    (hp : PtrBlock p = some b) (hnb : ¬ s b) : DisjointFrom p s := by
  intro x hx
  rw [hp] at hx; injection hx with heq; subst heq
  exact hnb

/-! ## 3. Litmus Test 1: Multi-Step `deflateInit_` → `deflate` → `deflate` → `deflateEnd` -/

/-- Black-box client pipeline theorem for `deflate`:
1. `deflateInit_(&strm, 6, ver, 112)` is safe and admits a return under any finite read budget.
2. After setting `next_in`/`avail_in`/`next_out`/`avail_out` on `strm` (`ClientFrame`),
   `deflate(&strm, Z_NO_FLUSH)` is safe and admits a return.
3. Without touching `strm` at all, an immediately chained `deflate(&strm, Z_FINISH)` call
   is safe and admits a return.
4. Each heap block acquired at initialization is freed by one of the two data calls or
   the successful final close. The close also frees live heap blocks newly allocated
   by the preceding call and preserves the caller's `inBuf` and `secret` stack blocks. -/
theorem litmus_deflate_pipeline
    (hsafety : Goal.libz_safety)
    {globBase staticBase strBase : Nat → UInt64} {errnoBase : UInt64}
    {prog : Prog} {gEnv : Env} {m0 m1 : Mem} {os0 os1 : OSState}
    {strmBid verBid inBid outBid secretBid : BlockId}
    {strmBlk verBlk inBlk outBlk secretBlk : Block}
    {inLen outLen : Nat}
    (hinit : initLibz globBase staticBase strBase errnoBase = some (prog, gEnv, m0, os0))
    (hcf0 : ClientFrame prog.tags m0 ClientView.empty (fun _ => False) m0 m1 os0 os1)
    (hbud1 : os1.readBudget.isSome = true)
    (hm0_strm : m0.blocks strmBid = none)
    (hstrm_b : m1.blocks strmBid = some strmBlk) (hstrm_k : strmBlk.kind = .stack)
    (hver_b : m1.blocks verBid = some verBlk) (hver_k : verBlk.kind = .stack)
    (hin_b : m1.blocks inBid = some inBlk) (hin_k : inBlk.kind = .stack)
    (hout_b : m1.blocks outBid = some outBlk) (hout_k : outBlk.kind = .stack)
    (hsec_b : m1.blocks secretBid = some secretBlk) (hsec_k : secretBlk.kind = .stack)
    (hne_err : strmBid ≠ os0.errnoBlk ∧ verBid ≠ os0.errnoBlk ∧ inBid ≠ os0.errnoBlk ∧
      outBid ≠ os0.errnoBlk ∧ secretBid ≠ os0.errnoBlk)
    (hdistinct : strmBid ≠ inBid ∧ strmBid ≠ outBid ∧ strmBid ≠ secretBid ∧
      inBid ≠ outBid ∧ inBid ≠ secretBid ∧ outBid ≠ secretBid)
    (hstrm_tc : TypedCell prog.tags m1 (.ptr strmBid 0) (.structTy "z_stream_s"))
    (hzalloc : readField? prog.tags m1 (.ptr strmBid 0) "z_stream_s" "zalloc" = some .null)
    (hzfree : readField? prog.tags m1 (.ptr strmBid 0) "z_stream_s" "zfree" = some .null)
    (hver_cs : CString m1 (.ptr verBid 0))
    (hin_rd : inLen > 0 ∧ Readable m1 (.ptr inBid 0) inLen)
    (hout_wr : outLen > 0 ∧ Writable m1 (.ptr outBid 0) outLen) :
    let strm := Val.ptr strmBid 0
    let ver := Val.ptr verBid 0
    let inBuf := Val.ptr inBid 0
    let outBuf := Val.ptr outBid 0
    let ext := zlibExt trivUserExt
    let argsInit := [strm, .int .i32 6, ver, .int .i32 112]
    ∃ sInit,
      callState prog gEnv m1 os1 "deflateInit_" argsInit = some sInit ∧
      Safe prog zlibPointerConfig ext sInit ∧
      TerminatesSafely prog zlibPointerConfig ext sInit ∧
      ∀ m2 os2, Star (Step prog zlibPointerConfig ext) sInit (.returned (.int .i32 0) m2 os2) →
        m2.blocks inBid = some inBlk ∧
        m2.blocks outBid = some outBlk ∧
        m2.blocks secretBid = some secretBlk ∧
        ∀ m2',
          (∀ b, b ≠ strmBid → m2'.blocks b = m2.blocks b) →
          TypedCell prog.tags m2' strm (.structTy "z_stream_s") →
          (∀ f ∈ ["state", "zalloc", "zfree", "opaque", "adler", "data_type", "total_in", "total_out"],
            readField? prog.tags m2' strm "z_stream_s" f = readField? prog.tags m2 strm "z_stream_s" f) →
          readField? prog.tags m2' strm "z_stream_s" "next_in" = some inBuf →
          readNatField? prog.tags m2' strm "z_stream_s" "avail_in" = some inLen →
          readField? prog.tags m2' strm "z_stream_s" "next_out" = some outBuf →
          readNatField? prog.tags m2' strm "z_stream_s" "avail_out" = some outLen →
          ∃ sDef1,
            callState prog gEnv m2' os2 "deflate" [strm, .int .i32 0] = some sDef1 ∧
            Safe prog zlibPointerConfig ext sDef1 ∧
            TerminatesSafely prog zlibPointerConfig ext sDef1 ∧
            ∀ ret2 m3 os3, Star (Step prog zlibPointerConfig ext) sDef1 (.returned ret2 m3 os3) →
              m3.blocks inBid = some inBlk ∧
              m3.blocks secretBid = some secretBlk ∧
              ∃ sDef2,
                callState prog gEnv m3 os3 "deflate" [strm, .int .i32 4] = some sDef2 ∧
                Safe prog zlibPointerConfig ext sDef2 ∧
                TerminatesSafely prog zlibPointerConfig ext sDef2 ∧
                ∀ ret3 m4 os4, Star (Step prog zlibPointerConfig ext) sDef2 (.returned ret3 m4 os4) →
                  ∃ sEnd,
                    callState prog gEnv m4 os4 "deflateEnd" [strm] = some sEnd ∧
                    Safe prog zlibPointerConfig ext sEnd ∧
                    TerminatesSafely prog zlibPointerConfig ext sEnd ∧
                    ∀ m5 os5, Star (Step prog zlibPointerConfig ext) sEnd (.returned (.int .i32 0) m5 os5) →
                      m5.blocks inBid = some inBlk ∧
                      m5.blocks secretBid = some secretBlk ∧
                      (∀ b blk, m1.blocks b = none → m2.blocks b = some blk → blk.kind = .heap →
                        m3.blocks b = none ∨ m4.blocks b = none ∨ m5.blocks b = none) ∧
                      (∀ b blk, m3.blocks b = none → m4.blocks b = some blk → blk.kind = .heap →
                        m5.blocks b = none) ∧
                      ∃ owned5, NoHeapLeak m4 m5 owned5 ∧ ∀ b, ¬ owned5 b := by
  intro strm ver inBuf outBuf ext argsInit
  obtain ⟨Inv, hInv0, hInvObs, hInvCF, hAllSafe⟩ := hsafety _ _ _ _ _ _ _ _ hinit
  have hContracts : ∀ c ∈ Zlib.allContracts,
      ContractSafe prog gEnv (zlibExt trivUserExt) Inv (fun _ => False) c := by
    intro c hc v owned m os args s0 hinv
    have hcs := hAllSafe trivUserExt (fun _ => False) (fun _ => False) c hc v owned m os args s0 hinv
      ⟨fun _ h => h.2, fun _ h => h.2, trivUserExt_safe prog.tags m0 v owned, fun _ _ _ _ h => h⟩
    simpa only [or_false] using hcs
  have hInv1 : Inv ClientView.empty (fun _ => False) m1 os1 := hInvCF _ _ _ _ _ _ hInv0 hcf0
  -- Step 1: `deflateInit_`
  have hMemInit : Zlib.Deflate.deflateInit__contract ∈ Zlib.allContracts := by
    simp only [Zlib.allContracts, Zlib.Deflate.deflateTUContracts, List.mem_append, List.mem_cons, true_or, or_true]
  obtain ⟨sInit, hsInit⟩ := callState_exists_of_proto (gEnv := gEnv) (m := m1) (os := os1)
    (fnName := "deflateInit_") (args := argsInit)
    (initLibz_fnProto hinit (by decide) (by rfl))
  have hPreInit : Zlib.Deflate.deflateInit__contract.pre prog.tags (fun _ => False) ClientView.empty m1 argsInit := by
    dsimp [Zlib.Deflate.deflateInit__contract, argsInit]
    refine ⟨Or.inr ⟨hstrm_tc, fun _ _ h => h, ?_, hzalloc, hzfree⟩, Or.inr hver_cs⟩
    intro _ hmem; cases hmem
  have hAwtInit : ArgsWellTyped prog Zlib.Deflate.deflateInit__contract.paramTys
      Zlib.Deflate.deflateInit__contract.variadic argsInit := by
    refine ⟨rfl, ?_, ?_⟩
    · intro i hi; match i with
      | 0 => exact Or.inr ⟨strmBid, 0, rfl⟩ | 1 => exact ⟨6, rfl⟩
      | 2 => exact Or.inr ⟨verBid, 0, rfl⟩  | 3 => exact ⟨112, rfl⟩
    · intro i hi; match i with | 0 | 1 | 2 | 3 => trivial
  have hDisjInit : ∀ a ∈ argsInit, DisjointFrom a (fun b => b = os1.errnoBlk ∨ os1.strerrorBlk = some b) := by
    intro a ha
    simp only [argsInit, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl | rfl
    · exact disjoint_errno_str_ptr hInvObs hInv1 hstrm_b (Or.inl hstrm_k) hne_err.1
    · intro _ h; cases h
    · exact disjoint_errno_str_ptr hInvObs hInv1 hver_b (Or.inl hver_k) hne_err.2.1
    · intro _ h; cases h
  have hCS1 := hContracts _ hMemInit ClientView.empty (fun _ => False) m1 os1 argsInit sInit
    hInv1 hPreInit hAwtInit hDisjInit (fun _ _ hm => nomatch hm) hsInit
  refine ⟨sInit, hsInit, hCS1.1, hCS1.2.1 hbud1, ?_⟩
  intro m2 os2 hstar1
  obtain ⟨owned1, v1, hPost1, _, hInv2, ⟨hOwnF1, _⟩, hOSS1, hFr1, hNHL1, _⟩ := hCS1.2.2 (.int .i32 0) m2 os2 hstar1
  have hbud2 : os2.readBudget.isSome = true := hOSS1.2.1 hbud1
  dsimp [Zlib.Deflate.deflateInit__contract, argsInit] at hPost1
  rcases hPost1 with ⟨hv1_eq, hInitOr⟩
  have hv1_s : v1 = { streams := [((strmBid, 0), .deflate)], gzFiles := [] } := by
    have h0 : (Int32.ofBitVec 0#IntKind.i32.bits == 0) = true := by decide
    rw [h0] at hv1_eq; exact hv1_eq
  have hInitPost : StreamInitPost prog.tags m1 m2 strm true :=
    hInitOr.resolve_left (fun h => absurd h (by decide))
  rcases hInitPost with ⟨htc_m2, hti_m2, hto_m2, _, stBid, stBlk, hm1_st, _, _, hst_m2, hgz_m2⟩
  change readField? prog.tags m2 (.ptr stBid 0) "internal_state" "gzhead" = some .null at hgz_m2
  have hst_ne_strm : stBid ≠ strmBid := by
    intro heq; subst heq; simp [hstrm_b] at hm1_st
  have hin_m2 : m2.blocks inBid = some inBlk :=
    stack_frame_preserved hInvObs hInv1 hOwnF1 hOSS1 hFr1 hin_b (Or.inl hin_k) id
      (by simp [Zlib.Deflate.deflateInit__contract, argsInit, writes, PtrBlock, strm]; exact hdistinct.1)
      hne_err.2.2.1
  have hout_m2 : m2.blocks outBid = some outBlk :=
    stack_frame_preserved hInvObs hInv1 hOwnF1 hOSS1 hFr1 hout_b (Or.inl hout_k) id
      (by simp [Zlib.Deflate.deflateInit__contract, argsInit, writes, PtrBlock, strm]; exact hdistinct.2.1)
      hne_err.2.2.2.1
  have hsec_m2 : m2.blocks secretBid = some secretBlk :=
    stack_frame_preserved hInvObs hInv1 hOwnF1 hOSS1 hFr1 hsec_b (Or.inl hsec_k) id
      (by simp [Zlib.Deflate.deflateInit__contract, argsInit, writes, PtrBlock, strm]; exact hdistinct.2.2.1)
      hne_err.2.2.2.2
  refine ⟨hin_m2, hout_m2, hsec_m2, ?_⟩
  -- Client configures buffers on `strm` (`m2 -> m2'`)
  intro m2' hm2'_other htc2' hpres_flds hnIn2' havIn2' hnOut2' havOut2'
  have hno_strm1 : ¬ owned1 strmBid := unowned_stay_unowned hOwnF1 id hstrm_b
  have hno_in1 : ¬ owned1 inBid := unowned_stay_unowned hOwnF1 id hin_b
  have hno_out1 : ¬ owned1 outBid := unowned_stay_unowned hOwnF1 id hout_b
  have hno_sec1 : ¬ owned1 secretBid := unowned_stay_unowned hOwnF1 id hsec_b
  have hcf1 : ClientFrame prog.tags m0 v1 owned1 m2 m2' os2 os2 := by
    refine ⟨rfl, rfl, ?_, ?_⟩
    · intro b hprot
      by_cases hb_eq : b = strmBid
      · subst hb_eq; exfalso
        rcases htc_m2 with ⟨_, _, sblk2, heq, hs2, hsp2, _⟩
        injection heq with h1 _; subst h1
        have herr2 := (hInvObs _ _ _ _ hInv2).1
        rcases hprot with ho | he | hstr | hm0s | ⟨gblk, hgb, _, hgp⟩
        · exact hno_strm1 ho
        · exact hne_err.1 (herr2 ▸ he)
        · exact non_global_ro_not_strerror hInvObs hInv2 hs2 (Or.inr hsp2) hstr
        · simp [hm0_strm] at hm0s
        · rw [hs2] at hgb; injection hgb with h; subst h; rw [hsp2] at hgp; cases hgp
      · exact hm2'_other b hb_eq
    · intro key k hmem
      rw [hv1_s] at hmem
      simp only [List.mem_singleton, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl⟩
      exact ⟨fun f hf => hpres_flds f (by simp at hf; rcases hf with rfl | rfl | rfl | rfl | rfl | rfl <;> simp),
        fun hk => nomatch hk⟩
  have hInv2' : Inv v1 owned1 m2' os2 := hInvCF _ _ _ _ _ _ hInv2 hcf1
  have hin_m2' : m2'.blocks inBid = some inBlk := (hm2'_other inBid hdistinct.1.symm).trans hin_m2
  have hout_m2' : m2'.blocks outBid = some outBlk := (hm2'_other outBid hdistinct.2.1.symm).trans hout_m2
  have hsec_m2' : m2'.blocks secretBid = some secretBlk := (hm2'_other secretBid hdistinct.2.2.1.symm).trans hsec_m2
  -- Step 2: `deflate(&strm, 0)`
  have hMemDef : Zlib.Deflate.deflate_contract ∈ Zlib.allContracts := by
    simp only [Zlib.allContracts, Zlib.Deflate.deflateTUContracts, List.mem_append, List.mem_cons, true_or, or_true]
  obtain ⟨sDef1, hsDef1⟩ := callState_exists_of_proto (gEnv := gEnv) (m := m2') (os := os2)
    (fnName := "deflate") (args := [strm, .int .i32 0]) (initLibz_fnProto hinit (by decide) (by rfl))
  have hst_m2' : readField? prog.tags m2' strm "z_stream_s" "state" = some (.ptr stBid 0) :=
    (hpres_flds "state" (by simp)).trans hst_m2
  have hgz_m2' : readField? prog.tags m2' (.ptr stBid 0) "internal_state" "gzhead" = some .null :=
    (readField_congr_block (hm2'_other stBid hst_ne_strm)).trans hgz_m2
  have hti_m2' : readNatField? prog.tags m2' strm "z_stream_s" "total_in" = some 0 :=
    (readNatField_of_readField_eq (hpres_flds "total_in" (by simp))).trans hti_m2
  have hto_m2' : readNatField? prog.tags m2' strm "z_stream_s" "total_out" = some 0 :=
    (readNatField_of_readField_eq (hpres_flds "total_out" (by simp))).trans hto_m2
  have hHas1 : v1.hasStream strm .deflate := ⟨strmBid, 0, rfl, by rw [hv1_s]; simp⟩
  have hPreDef1 : Zlib.Deflate.deflate_contract.pre prog.tags owned1 v1 m2' [strm, .int .i32 0] := by
    dsimp [Zlib.Deflate.deflate_contract]
    refine ⟨Or.inr ⟨hHas1, htc2',
      disjointFrom_of_ptrBlock rfl hno_strm1, ⟨0, hti_m2'⟩, ⟨0, hto_m2'⟩,
      inBuf, inLen, outBuf, outLen, hnIn2', havIn2', hnOut2', havOut2',
      Or.inr ⟨readable_congr_block (hin_m2'.trans hin_b.symm) hin_rd.2,
        disjointFrom_of_ptrBlock rfl (by rintro (ho | hs); exact hno_in1 ho; injection hs with h; exact hdistinct.1 h)⟩,
      Or.inr ⟨writable_congr_block (hout_m2'.trans hout_b.symm) hout_wr.2,
        disjointFrom_of_ptrBlock rfl (by rintro (ho | hs); exact hno_out1 ho; injection hs with h; exact hdistinct.2.1 h)⟩,
      Or.inr (Or.inr (Or.inl hdistinct.2.2.2.1))⟩,
      Or.inr ?_⟩
    intro stV hstV hV hhV
    rw [hst_m2', Option.some.injEq] at hstV; subst hstV
    rw [hgz_m2', Option.some.injEq] at hhV; subst hhV
    exact Or.inr ⟨Or.inl rfl, Or.inl rfl⟩
  have hAwtDef : ∀ fl : BitVec 32, ArgsWellTyped prog Zlib.Deflate.deflate_contract.paramTys
      Zlib.Deflate.deflate_contract.variadic [strm, .int .i32 fl] := by
    intro fl; refine ⟨rfl, ?_, ?_⟩
    · intro i hi; match i with | 0 => exact Or.inr ⟨strmBid, 0, rfl⟩ | 1 => exact ⟨fl, rfl⟩
    · intro i hi; match i with | 0 | 1 => trivial
  obtain ⟨hDisjStrm2', hStrmSome2'⟩ := disjoint_errno_str_of_typedCell hInvObs hInv2' htc2' hne_err.1
  have hDisjDef1 : ∀ a ∈ [strm, Val.int .i32 0], DisjointFrom a (fun b => b = os2.errnoBlk ∨ os2.strerrorBlk = some b) := by
    intro a ha; simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl
    · exact hDisjStrm2'
    · intro _ h; cases h
  have hModDef1 : StreamCallGuard prog.tags owned1 v1 m2' Zlib.Deflate.deflate_contract [strm, .int .i32 0] := by
    intro key k hmem _
    rw [hv1_s] at hmem
    simp only [List.mem_singleton, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl⟩
    exact ⟨rfl, Or.inl rfl⟩
  have hCS2 := hContracts _ hMemDef v1 owned1 m2' os2 [strm, .int .i32 0] sDef1
    hInv2' hPreDef1 (hAwtDef 0) hDisjDef1 hModDef1 hsDef1
  refine ⟨sDef1, hsDef1, hCS2.1, hCS2.2.1 hbud2, ?_⟩
  intro ret2 m3 os3 hstar2
  obtain ⟨owned2, v2, hPost2, _, hInv3, ⟨hOwnF2, keep2⟩, hOSS2, hFr2, _, _⟩ := hCS2.2.2 ret2 m3 os3 hstar2
  have hbud3 : os3.readBudget.isSome = true := hOSS2.2.1 hbud2
  have hv2_and_step : v2 = v1 ∧ StreamStepPost prog.tags m2' m3 strm true := by
    dsimp [Zlib.Deflate.deflate_contract] at hPost2
    cases ret2 with
    | «int» k bv => cases k <;> try contradiction
                    exact hPost2
    | _ => contradiction
  rcases hv2_and_step with ⟨hv2_eq, hStep2⟩
  subst v2
  have hin_m3 : m3.blocks inBid = some inBlk :=
    stack_frame_preserved hInvObs hInv2' hOwnF2 hOSS2 hFr2 hin_m2' (Or.inl hin_k) hno_in1
      (by simp [Zlib.Deflate.deflate_contract, writesStream, hnOut2', writes, PtrBlock, strm, outBuf]
          exact ⟨hdistinct.1, hdistinct.2.2.2.1.symm⟩)
      hne_err.2.2.1
  have hsec_m3 : m3.blocks secretBid = some secretBlk :=
    stack_frame_preserved hInvObs hInv2' hOwnF2 hOSS2 hFr2 hsec_m2' (Or.inl hsec_k) hno_sec1
      (by simp [Zlib.Deflate.deflate_contract, writesStream, hnOut2', writes, PtrBlock, strm, outBuf]
          exact ⟨hdistinct.2.2.1, hdistinct.2.2.2.2.2⟩)
      hne_err.2.2.2.2
  refine ⟨hin_m3, hsec_m3, ?_⟩
  -- Step 3: Chained `deflate(&strm, 4)` directly on `(m3, os3)`!
  have hno_strm2 : ¬ owned2 strmBid := unowned_stay_unowned_some hOwnF2 hno_strm1 hStrmSome2'
  have hno_in2 : ¬ owned2 inBid := unowned_stay_unowned hOwnF2 hno_in1 hin_m2'
  have hno_out2 : ¬ owned2 outBid := unowned_stay_unowned hOwnF2 hno_out1 hout_m2'
  have hno_sec2 : ¬ owned2 secretBid := unowned_stay_unowned hOwnF2 hno_sec1 hsec_m2'
  rcases hStep2 with hnull | ⟨htc3, ⟨ti3, hti3⟩, ⟨to3, hto3⟩, hst_eq3,
    nIn0, nIn3, avIn0, avIn3, nOut0, nOut3, avOut0, avOut3,
    hnIn0, havIn0, hnIn3, havIn3, hnOut0, havOut0, hnOut3, havOut3,
    _, _, hpbIn3, hpbOut3, hrdIn3, hwrOut3, sb3, _, hst3, hgz_eq3⟩
  · nomatch hnull
  change readField? prog.tags m3 (.ptr sb3 0) "internal_state" "gzhead" =
    readField? prog.tags m2' (.ptr sb3 0) "internal_state" "gzhead" at hgz_eq3
  rw [hnIn2', Option.some.injEq] at hnIn0; subst hnIn0
  rw [hnOut2', Option.some.injEq] at hnOut0; subst hnOut0
  have hst3_eq : sb3 = stBid := by
    rw [hst_eq3, hst_m2'] at hst3; injection hst3 with h; injection h with hb_eq _; exact hb_eq.symm
  subst sb3
  have hgz3 : readField? prog.tags m3 (.ptr stBid 0) "internal_state" "gzhead" = some .null :=
    hgz_eq3.trans hgz_m2'
  obtain ⟨sDef2, hsDef2⟩ := callState_exists_of_proto (gEnv := gEnv) (m := m3) (os := os3)
    (fnName := "deflate") (args := [strm, .int .i32 4]) (initLibz_fnProto hinit (by decide) (by rfl))
  have hPreDef2 : Zlib.Deflate.deflate_contract.pre prog.tags owned2 v1 m3 [strm, .int .i32 4] := by
    dsimp [Zlib.Deflate.deflate_contract]
    refine ⟨Or.inr ⟨hHas1, htc3,
      disjointFrom_of_ptrBlock rfl hno_strm2, ⟨ti3, hti3⟩, ⟨to3, hto3⟩,
      nIn3, avIn3, nOut3, avOut3, hnIn3, havIn3, hnOut3, havOut3,
      hrdIn3.imp id (fun hr => ⟨hr, disjointFrom_of_ptrBlock hpbIn3
        (by rintro (ho | hs); exact hno_in2 ho; injection hs with h; exact hdistinct.1 h)⟩),
      hwrOut3.imp id (fun hw => ⟨hw, disjointFrom_of_ptrBlock hpbOut3
        (by rintro (ho | hs); exact hno_out2 ho; injection hs with h; exact hdistinct.2.1 h)⟩),
      (by
        cases nIn3 with
        | ptr b1 _ =>
          cases nOut3 with
          | ptr b2 _ =>
            simp only [PtrBlock, inBuf, outBuf, Option.some.injEq] at hpbIn3 hpbOut3
            subst hpbIn3; subst hpbOut3
            exact Or.inr (Or.inr (Or.inl hdistinct.2.2.2.1))
          | _ => trivial
        | _ => trivial)⟩,
      Or.inr ?_⟩
    intro stV hstV hV hhV
    rw [hst_eq3, hst_m2', Option.some.injEq] at hstV; subst hstV
    rw [hgz3, Option.some.injEq] at hhV; subst hhV
    exact Or.inr ⟨Or.inl rfl, Or.inl rfl⟩
  obtain ⟨hDisjStrm3, hStrmSome3⟩ := disjoint_errno_str_of_typedCell hInvObs hInv3 htc3 hne_err.1
  have hDisjDef2 : ∀ a ∈ [strm, Val.int .i32 4], DisjointFrom a (fun b => b = os3.errnoBlk ∨ os3.strerrorBlk = some b) := by
    intro a ha; simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl
    · exact hDisjStrm3
    · intro _ h; cases h
  have hModDef2 : StreamCallGuard prog.tags owned2 v1 m3 Zlib.Deflate.deflate_contract [strm, .int .i32 4] := by
    intro key k hmem _
    rw [hv1_s] at hmem
    simp only [List.mem_singleton, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl⟩
    exact ⟨rfl, Or.inl rfl⟩
  have hCS3 := hContracts _ hMemDef v1 owned2 m3 os3 [strm, .int .i32 4] sDef2
    hInv3 hPreDef2 (hAwtDef 4) hDisjDef2 hModDef2 hsDef2
  refine ⟨sDef2, hsDef2, hCS3.1, hCS3.2.1 hbud3, ?_⟩
  intro ret3 m4 os4 hstar3
  obtain ⟨owned3, v3, hPost3, _, hInv4, ⟨hOwnF3, keep3⟩, hOSS3, hFr3, hNHL3, _⟩ := hCS3.2.2 ret3 m4 os4 hstar3
  have hbud4 : os4.readBudget.isSome = true := hOSS3.2.1 hbud3
  have hv3_and_step : v3 = v1 ∧ StreamStepPost prog.tags m3 m4 strm true := by
    dsimp [Zlib.Deflate.deflate_contract] at hPost3
    cases ret3 with
    | «int» k bv => cases k <;> try contradiction
                    exact hPost3
    | _ => contradiction
  rcases hv3_and_step with ⟨hv3_eq, hStep3⟩
  subst v3
  have hin_m4 : m4.blocks inBid = some inBlk :=
    stack_frame_preserved hInvObs hInv3 hOwnF3 hOSS3 hFr3 hin_m3 (Or.inl hin_k) hno_in2
      (by simp [Zlib.Deflate.deflate_contract, writesStream, hnOut3, writes, hpbOut3]
          simp [PtrBlock, strm, outBuf]
          exact ⟨hdistinct.1, hdistinct.2.2.2.1.symm⟩)
      hne_err.2.2.1
  have hsec_m4 : m4.blocks secretBid = some secretBlk :=
    stack_frame_preserved hInvObs hInv3 hOwnF3 hOSS3 hFr3 hsec_m3 (Or.inl hsec_k) hno_sec2
      (by simp [Zlib.Deflate.deflate_contract, writesStream, hnOut3, writes, hpbOut3]
          simp [PtrBlock, strm, outBuf]
          exact ⟨hdistinct.2.2.1, hdistinct.2.2.2.2.2⟩)
      hne_err.2.2.2.2
  -- Step 4: `deflateEnd(&strm)`
  have hno_strm3 : ¬ owned3 strmBid := unowned_stay_unowned_some hOwnF3 hno_strm2 hStrmSome3
  have hno_in3 : ¬ owned3 inBid := unowned_stay_unowned hOwnF3 hno_in2 hin_m3
  have hno_sec3 : ¬ owned3 secretBid := unowned_stay_unowned hOwnF3 hno_sec2 hsec_m3
  rcases hStep3 with hnull | ⟨htc4, _⟩
  · nomatch hnull
  have hMemEnd : Zlib.Deflate.deflateEnd_contract ∈ Zlib.allContracts := by
    simp only [Zlib.allContracts, Zlib.Deflate.deflateTUContracts, List.mem_append, List.mem_cons, true_or, or_true]
  obtain ⟨sEnd, hsEnd⟩ := callState_exists_of_proto (gEnv := gEnv) (m := m4) (os := os4)
    (fnName := "deflateEnd") (args := [strm]) (initLibz_fnProto hinit (by decide) (by rfl))
  have hPreEnd : Zlib.Deflate.deflateEnd_contract.pre prog.tags owned3 v1 m4 [strm] :=
    Or.inr ⟨hHas1, htc4, disjointFrom_of_ptrBlock rfl hno_strm3⟩
  have hAwtEnd : ArgsWellTyped prog Zlib.Deflate.deflateEnd_contract.paramTys
      Zlib.Deflate.deflateEnd_contract.variadic [strm] := by
    refine ⟨rfl, ?_, ?_⟩
    · intro i hi; match i with | 0 => exact Or.inr ⟨strmBid, 0, rfl⟩
    · intro i hi; match i with | 0 => trivial
  obtain ⟨hDisjStrm4, _⟩ := disjoint_errno_str_of_typedCell hInvObs hInv4 htc4 hne_err.1
  have hDisjEnd : ∀ a ∈ [strm], DisjointFrom a (fun b => b = os4.errnoBlk ∨ os4.strerrorBlk = some b) := by
    intro a ha; simp only [List.mem_singleton] at ha; subst ha; exact hDisjStrm4
  have hModEnd : StreamCallGuard prog.tags owned3 v1 m4 Zlib.Deflate.deflateEnd_contract [strm] := by
    intro key k hmem _
    rw [hv1_s] at hmem
    simp only [List.mem_singleton, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl⟩
    exact ⟨rfl, Or.inl rfl⟩
  have hCS4 := hContracts _ hMemEnd v1 owned3 m4 os4 [strm] sEnd
    hInv4 hPreEnd hAwtEnd hDisjEnd hModEnd hsEnd
  refine ⟨sEnd, hsEnd, hCS4.1, hCS4.2.1 hbud4, ?_⟩
  intro m5 os5 hstar4
  obtain ⟨owned5, v5, hPost4, _, _, ⟨hOwnF4, _⟩, hOSS4, hFr4, hNHL4, hEmpty5⟩ :=
    hCS4.2.2 (.int .i32 0) m5 os5 hstar4
  dsimp [Zlib.Deflate.deflateEnd_contract] at hPost4
  have hv5_s : v5 = v1.removeStream strm := by
    have h0 : (Int32.ofBitVec 0#IntKind.i32.bits == 0 || Int32.ofBitVec 0#IntKind.i32.bits == -3) = true := by decide
    rw [h0] at hPost4; exact hPost4.1
  have hv5_empty : v5.isEmpty := by
    rw [hv5_s, hv1_s]
    simp [ClientView.removeStream, ClientView.isEmpty, strm]
  have hin_m5 : m5.blocks inBid = some inBlk :=
    stack_frame_preserved hInvObs hInv4 hOwnF4 hOSS4 hFr4 hin_m4 (Or.inl hin_k) hno_in3
      (by simp [Zlib.Deflate.deflateEnd_contract, writes, PtrBlock, strm]; exact hdistinct.1)
      hne_err.2.2.1
  have hsec_m5 : m5.blocks secretBid = some secretBlk :=
    stack_frame_preserved hInvObs hInv4 hOwnF4 hOSS4 hFr4 hsec_m4 (Or.inl hsec_k) hno_sec3
      (by simp [Zlib.Deflate.deflateEnd_contract, writes, PtrBlock, strm]; exact hdistinct.2.2.1)
      hne_err.2.2.2.2
  refine ⟨hin_m5, hsec_m5, ?_, ?_, owned5, hNHL4, hEmpty5 hv5_empty⟩
  · intro b blk absent live heap
    have allocated := (hNHL1 b blk live heap).resolve_left (by simp [absent])
    rcases keep2 b allocated with freed | ownedAfterFirst
    · exact Or.inl freed
    · apply Or.inr
      exact (keep3 b ownedAfterFirst).imp_right (hPost4.2 hv5_empty b)
  · intro b blk absent live heap
    exact hPost4.2 hv5_empty b ((hNHL3 b blk live heap).resolve_left (by simp [absent]))

/-! ## 4. Litmus Test 2: Multi-Step `inflateInit_` → `inflate` → `inflate` → `inflateEnd` -/

/-- Black-box client pipeline theorem for `inflate`, including full-output / window-allocated
chained `inflate` continuation and release of the heap blocks acquired at initialization. -/
theorem litmus_inflate_pipeline
    (hsafety : Goal.libz_safety)
    {globBase staticBase strBase : Nat → UInt64} {errnoBase : UInt64}
    {prog : Prog} {gEnv : Env} {m0 m1 : Mem} {os0 os1 : OSState}
    {strmBid verBid inBid outBid secretBid : BlockId}
    {strmBlk verBlk inBlk outBlk secretBlk : Block}
    {inLen outLen : Nat}
    (hinit : initLibz globBase staticBase strBase errnoBase = some (prog, gEnv, m0, os0))
    (hcf0 : ClientFrame prog.tags m0 ClientView.empty (fun _ => False) m0 m1 os0 os1)
    (hbud1 : os1.readBudget.isSome = true)
    (hm0_strm : m0.blocks strmBid = none)
    (hstrm_b : m1.blocks strmBid = some strmBlk) (hstrm_k : strmBlk.kind = .stack)
    (hver_b : m1.blocks verBid = some verBlk) (hver_k : verBlk.kind = .stack)
    (hin_b : m1.blocks inBid = some inBlk) (hin_k : inBlk.kind = .stack)
    (hout_b : m1.blocks outBid = some outBlk) (hout_k : outBlk.kind = .stack)
    (hsec_b : m1.blocks secretBid = some secretBlk) (hsec_k : secretBlk.kind = .stack)
    (hne_err : strmBid ≠ os0.errnoBlk ∧ verBid ≠ os0.errnoBlk ∧ inBid ≠ os0.errnoBlk ∧
      outBid ≠ os0.errnoBlk ∧ secretBid ≠ os0.errnoBlk)
    (hdistinct : strmBid ≠ inBid ∧ strmBid ≠ outBid ∧ strmBid ≠ secretBid ∧
      inBid ≠ outBid ∧ inBid ≠ secretBid ∧ outBid ≠ secretBid)
    (hstrm_tc : TypedCell prog.tags m1 (.ptr strmBid 0) (.structTy "z_stream_s"))
    (hzalloc : readField? prog.tags m1 (.ptr strmBid 0) "z_stream_s" "zalloc" = some .null)
    (hzfree : readField? prog.tags m1 (.ptr strmBid 0) "z_stream_s" "zfree" = some .null)
    (hver_cs : CString m1 (.ptr verBid 0))
    (hin_rd : inLen > 0 ∧ Readable m1 (.ptr inBid 0) inLen)
    (hout_wr : outLen > 0 ∧ Writable m1 (.ptr outBid 0) outLen) :
    let strm := Val.ptr strmBid 0
    let ver := Val.ptr verBid 0
    let inBuf := Val.ptr inBid 0
    let outBuf := Val.ptr outBid 0
    let ext := zlibExt trivUserExt
    let argsInit := [strm, ver, .int .i32 112]
    ∃ sInit,
      callState prog gEnv m1 os1 "inflateInit_" argsInit = some sInit ∧
      Safe prog zlibPointerConfig ext sInit ∧
      TerminatesSafely prog zlibPointerConfig ext sInit ∧
      ∀ m2 os2, Star (Step prog zlibPointerConfig ext) sInit (.returned (.int .i32 0) m2 os2) →
        m2.blocks inBid = some inBlk ∧
        m2.blocks outBid = some outBlk ∧
        m2.blocks secretBid = some secretBlk ∧
        ∀ m2',
          (∀ b, b ≠ strmBid → m2'.blocks b = m2.blocks b) →
          TypedCell prog.tags m2' strm (.structTy "z_stream_s") →
          (∀ f ∈ ["state", "zalloc", "zfree", "opaque", "adler", "data_type", "total_in", "total_out"],
            readField? prog.tags m2' strm "z_stream_s" f = readField? prog.tags m2 strm "z_stream_s" f) →
          readField? prog.tags m2' strm "z_stream_s" "next_in" = some inBuf →
          readNatField? prog.tags m2' strm "z_stream_s" "avail_in" = some inLen →
          readField? prog.tags m2' strm "z_stream_s" "next_out" = some outBuf →
          readNatField? prog.tags m2' strm "z_stream_s" "avail_out" = some outLen →
          ∃ sInf1,
            callState prog gEnv m2' os2 "inflate" [strm, .int .i32 0] = some sInf1 ∧
            Safe prog zlibPointerConfig ext sInf1 ∧
            TerminatesSafely prog zlibPointerConfig ext sInf1 ∧
            ∀ ret2 m3 os3, Star (Step prog zlibPointerConfig ext) sInf1 (.returned ret2 m3 os3) →
              m3.blocks inBid = some inBlk ∧
              m3.blocks secretBid = some secretBlk ∧
              ∃ sInf2,
                callState prog gEnv m3 os3 "inflate" [strm, .int .i32 4] = some sInf2 ∧
                Safe prog zlibPointerConfig ext sInf2 ∧
                TerminatesSafely prog zlibPointerConfig ext sInf2 ∧
                ∀ ret3 m4 os4, Star (Step prog zlibPointerConfig ext) sInf2 (.returned ret3 m4 os4) →
                  ∃ sEnd,
                    callState prog gEnv m4 os4 "inflateEnd" [strm] = some sEnd ∧
                    Safe prog zlibPointerConfig ext sEnd ∧
                    TerminatesSafely prog zlibPointerConfig ext sEnd ∧
                    ∀ m5 os5, Star (Step prog zlibPointerConfig ext) sEnd (.returned (.int .i32 0) m5 os5) →
                      m5.blocks inBid = some inBlk ∧
                      m5.blocks secretBid = some secretBlk ∧
                      (∀ b blk, m1.blocks b = none → m2.blocks b = some blk → blk.kind = .heap →
                        m3.blocks b = none ∨ m4.blocks b = none ∨ m5.blocks b = none) ∧
                      (∀ b blk, m3.blocks b = none → m4.blocks b = some blk → blk.kind = .heap →
                        m5.blocks b = none) ∧
                      ∃ owned5, NoHeapLeak m4 m5 owned5 ∧ ∀ b, ¬ owned5 b := by
  intro strm ver inBuf outBuf ext argsInit
  obtain ⟨Inv, hInv0, hInvObs, hInvCF, hAllSafe⟩ := hsafety _ _ _ _ _ _ _ _ hinit
  have hContracts : ∀ c ∈ Zlib.allContracts,
      ContractSafe prog gEnv (zlibExt trivUserExt) Inv (fun _ => False) c := by
    intro c hc v owned m os args s0 hinv
    have hcs := hAllSafe trivUserExt (fun _ => False) (fun _ => False) c hc v owned m os args s0 hinv
      ⟨fun _ h => h.2, fun _ h => h.2, trivUserExt_safe prog.tags m0 v owned, fun _ _ _ _ h => h⟩
    simpa only [or_false] using hcs
  have hInv1 : Inv ClientView.empty (fun _ => False) m1 os1 := hInvCF _ _ _ _ _ _ hInv0 hcf0
  -- Step 1: `inflateInit_`
  have hMemInit : Zlib.Inflate.inflateInit__contract ∈ Zlib.allContracts := by
    simp only [Zlib.allContracts, Zlib.Inflate.inflateTUContracts, List.mem_append, List.mem_cons, true_or, or_true]
  obtain ⟨sInit, hsInit⟩ := callState_exists_of_proto (gEnv := gEnv) (m := m1) (os := os1)
    (fnName := "inflateInit_") (args := argsInit)
    (initLibz_fnProto hinit (by decide) (by rfl))
  have hPreInit : Zlib.Inflate.inflateInit__contract.pre prog.tags (fun _ => False) ClientView.empty m1 argsInit := by
    dsimp [Zlib.Inflate.inflateInit__contract, argsInit]
    refine ⟨Or.inr ⟨hstrm_tc, fun _ _ h => h, ?_, hzalloc, hzfree⟩, Or.inr hver_cs⟩
    intro _ hmem; cases hmem
  have hAwtInit : ArgsWellTyped prog Zlib.Inflate.inflateInit__contract.paramTys
      Zlib.Inflate.inflateInit__contract.variadic argsInit := by
    refine ⟨rfl, ?_, ?_⟩
    · intro i hi; match i with
      | 0 => exact Or.inr ⟨strmBid, 0, rfl⟩ | 1 => exact Or.inr ⟨verBid, 0, rfl⟩ | 2 => exact ⟨112, rfl⟩
    · intro i hi; match i with | 0 | 1 | 2 => trivial
  have hDisjInit : ∀ a ∈ argsInit, DisjointFrom a (fun b => b = os1.errnoBlk ∨ os1.strerrorBlk = some b) := by
    intro a ha
    simp only [argsInit, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl
    · exact disjoint_errno_str_ptr hInvObs hInv1 hstrm_b (Or.inl hstrm_k) hne_err.1
    · exact disjoint_errno_str_ptr hInvObs hInv1 hver_b (Or.inl hver_k) hne_err.2.1
    · intro _ h; cases h
  have hCS1 := hContracts _ hMemInit ClientView.empty (fun _ => False) m1 os1 argsInit sInit
    hInv1 hPreInit hAwtInit hDisjInit (fun _ _ hm => nomatch hm) hsInit
  refine ⟨sInit, hsInit, hCS1.1, hCS1.2.1 hbud1, ?_⟩
  intro m2 os2 hstar1
  obtain ⟨owned1, v1, hPost1, _, hInv2, ⟨hOwnF1, _⟩, hOSS1, hFr1, hNHL1, _⟩ := hCS1.2.2 (.int .i32 0) m2 os2 hstar1
  have hbud2 : os2.readBudget.isSome = true := hOSS1.2.1 hbud1
  dsimp [Zlib.Inflate.inflateInit__contract, argsInit] at hPost1
  rcases hPost1 with ⟨hv1_eq, hInitOr⟩
  have hv1_s : v1 = { streams := [((strmBid, 0), .inflate)], gzFiles := [] } := by
    have h0 : (Int32.ofBitVec 0#IntKind.i32.bits == 0) = true := by decide
    rw [h0] at hv1_eq; exact hv1_eq
  have hInitPost : StreamInitPost prog.tags m1 m2 strm false :=
    hInitOr.resolve_left (fun h => absurd h (by decide))
  rcases hInitPost with ⟨htc_m2, hti_m2, hto_m2, _, stBid, stBlk, hm1_st, _, _, hst_m2, hhd_m2, _⟩
  have hst_ne_strm : stBid ≠ strmBid := by
    intro heq; subst heq; simp [hstrm_b] at hm1_st
  have hin_m2 : m2.blocks inBid = some inBlk :=
    stack_frame_preserved hInvObs hInv1 hOwnF1 hOSS1 hFr1 hin_b (Or.inl hin_k) id
      (by simp [Zlib.Inflate.inflateInit__contract, argsInit, writes, PtrBlock, strm]; exact hdistinct.1)
      hne_err.2.2.1
  have hout_m2 : m2.blocks outBid = some outBlk :=
    stack_frame_preserved hInvObs hInv1 hOwnF1 hOSS1 hFr1 hout_b (Or.inl hout_k) id
      (by simp [Zlib.Inflate.inflateInit__contract, argsInit, writes, PtrBlock, strm]; exact hdistinct.2.1)
      hne_err.2.2.2.1
  have hsec_m2 : m2.blocks secretBid = some secretBlk :=
    stack_frame_preserved hInvObs hInv1 hOwnF1 hOSS1 hFr1 hsec_b (Or.inl hsec_k) id
      (by simp [Zlib.Inflate.inflateInit__contract, argsInit, writes, PtrBlock, strm]; exact hdistinct.2.2.1)
      hne_err.2.2.2.2
  refine ⟨hin_m2, hout_m2, hsec_m2, ?_⟩
  -- Client configures buffers on `strm` (`m2 -> m2'`)
  intro m2' hm2'_other htc2' hpres_flds hnIn2' havIn2' hnOut2' havOut2'
  have hno_strm1 : ¬ owned1 strmBid := unowned_stay_unowned hOwnF1 id hstrm_b
  have hno_in1 : ¬ owned1 inBid := unowned_stay_unowned hOwnF1 id hin_b
  have hno_out1 : ¬ owned1 outBid := unowned_stay_unowned hOwnF1 id hout_b
  have hno_sec1 : ¬ owned1 secretBid := unowned_stay_unowned hOwnF1 id hsec_b
  have hcf1 : ClientFrame prog.tags m0 v1 owned1 m2 m2' os2 os2 := by
    refine ⟨rfl, rfl, ?_, ?_⟩
    · intro b hprot
      by_cases hb_eq : b = strmBid
      · subst hb_eq; exfalso
        rcases htc_m2 with ⟨_, _, sblk2, heq, hs2, hsp2, _⟩
        injection heq with h1 _; subst h1
        have herr2 := (hInvObs _ _ _ _ hInv2).1
        rcases hprot with ho | he | hstr | hm0s | ⟨gblk, hgb, _, hgp⟩
        · exact hno_strm1 ho
        · exact hne_err.1 (herr2 ▸ he)
        · exact non_global_ro_not_strerror hInvObs hInv2 hs2 (Or.inr hsp2) hstr
        · simp [hm0_strm] at hm0s
        · rw [hs2] at hgb; injection hgb with h; subst h; rw [hsp2] at hgp; cases hgp
      · exact hm2'_other b hb_eq
    · intro key k hmem
      rw [hv1_s] at hmem
      simp only [List.mem_singleton, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl⟩
      exact ⟨fun f hf => hpres_flds f (by simp at hf; rcases hf with rfl | rfl | rfl | rfl | rfl | rfl <;> simp),
        fun hk => nomatch hk⟩
  have hInv2' : Inv v1 owned1 m2' os2 := hInvCF _ _ _ _ _ _ hInv2 hcf1
  have hin_m2' : m2'.blocks inBid = some inBlk := (hm2'_other inBid hdistinct.1.symm).trans hin_m2
  have hout_m2' : m2'.blocks outBid = some outBlk := (hm2'_other outBid hdistinct.2.1.symm).trans hout_m2
  have hsec_m2' : m2'.blocks secretBid = some secretBlk := (hm2'_other secretBid hdistinct.2.2.1.symm).trans hsec_m2
  -- Step 2: `inflate(&strm, 0)`
  have hMemInf : Zlib.Inflate.inflate_contract ∈ Zlib.allContracts := by
    simp only [Zlib.allContracts, Zlib.Inflate.inflateTUContracts, List.mem_append, List.mem_cons, true_or, or_true]
  obtain ⟨sInf1, hsInf1⟩ := callState_exists_of_proto (gEnv := gEnv) (m := m2') (os := os2)
    (fnName := "inflate") (args := [strm, .int .i32 0]) (initLibz_fnProto hinit (by decide) (by rfl))
  have hst_m2' : readField? prog.tags m2' strm "z_stream_s" "state" = some (.ptr stBid 0) :=
    (hpres_flds "state" (by simp)).trans hst_m2
  have hhd_m2' : readField? prog.tags m2' (.ptr stBid 0) "inflate_state" "head" = some .null :=
    (readField_congr_block (hm2'_other stBid hst_ne_strm)).trans hhd_m2
  have hti_m2' : readNatField? prog.tags m2' strm "z_stream_s" "total_in" = some 0 :=
    (readNatField_of_readField_eq (hpres_flds "total_in" (by simp))).trans hti_m2
  have hto_m2' : readNatField? prog.tags m2' strm "z_stream_s" "total_out" = some 0 :=
    (readNatField_of_readField_eq (hpres_flds "total_out" (by simp))).trans hto_m2
  have hHas1 : v1.hasStream strm .inflate := ⟨strmBid, 0, rfl, by rw [hv1_s]; simp⟩
  have hPreInf1 : Zlib.Inflate.inflate_contract.pre prog.tags owned1 v1 m2' [strm, .int .i32 0] := by
    dsimp [Zlib.Inflate.inflate_contract]
    refine ⟨Or.inr ⟨hHas1, htc2',
      disjointFrom_of_ptrBlock rfl hno_strm1, ⟨0, hti_m2'⟩, ⟨0, hto_m2'⟩,
      inBuf, inLen, outBuf, outLen, hnIn2', havIn2', hnOut2', havOut2',
      Or.inr ⟨readable_congr_block (hin_m2'.trans hin_b.symm) hin_rd.2,
        disjointFrom_of_ptrBlock rfl (by rintro (ho | hs); exact hno_in1 ho; injection hs with h; exact hdistinct.1 h)⟩,
      Or.inr ⟨writable_congr_block (hout_m2'.trans hout_b.symm) hout_wr.2,
        disjointFrom_of_ptrBlock rfl (by rintro (ho | hs); exact hno_out1 ho; injection hs with h; exact hdistinct.2.1 h)⟩,
      Or.inr (Or.inr (Or.inl hdistinct.2.2.2.1))⟩,
      Or.inr ?_⟩
    intro stV hstV hV hhV
    rw [hst_m2', Option.some.injEq] at hstV; subst hstV
    rw [hhd_m2', Option.some.injEq] at hhV; subst hhV
    refine ⟨Or.inr (Or.inl ?_), Or.inl rfl⟩
    intro avo havo; rw [havOut2', Option.some.injEq] at havo; subst havo; exact hout_wr.1
  have hAwtInf : ∀ fl : BitVec 32, ArgsWellTyped prog Zlib.Inflate.inflate_contract.paramTys
      Zlib.Inflate.inflate_contract.variadic [strm, .int .i32 fl] := by
    intro fl; refine ⟨rfl, ?_, ?_⟩
    · intro i hi; match i with | 0 => exact Or.inr ⟨strmBid, 0, rfl⟩ | 1 => exact ⟨fl, rfl⟩
    · intro i hi; match i with | 0 | 1 => trivial
  obtain ⟨hDisjStrm2', hStrmSome2'⟩ := disjoint_errno_str_of_typedCell hInvObs hInv2' htc2' hne_err.1
  have hDisjInf1 : ∀ a ∈ [strm, Val.int .i32 0], DisjointFrom a (fun b => b = os2.errnoBlk ∨ os2.strerrorBlk = some b) := by
    intro a ha; simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl
    · exact hDisjStrm2'
    · intro _ h; cases h
  have hModInf1 : StreamCallGuard prog.tags owned1 v1 m2' Zlib.Inflate.inflate_contract [strm, .int .i32 0] := by
    intro key k hmem _
    rw [hv1_s] at hmem
    simp only [List.mem_singleton, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl⟩
    exact ⟨rfl, Or.inl rfl⟩
  have hCS2 := hContracts _ hMemInf v1 owned1 m2' os2 [strm, .int .i32 0] sInf1
    hInv2' hPreInf1 (hAwtInf 0) hDisjInf1 hModInf1 hsInf1
  refine ⟨sInf1, hsInf1, hCS2.1, hCS2.2.1 hbud2, ?_⟩
  intro ret2 m3 os3 hstar2
  obtain ⟨owned2, v2, hPost2, _, hInv3, ⟨hOwnF2, keep2⟩, hOSS2, hFr2, _, _⟩ := hCS2.2.2 ret2 m3 os3 hstar2
  have hbud3 : os3.readBudget.isSome = true := hOSS2.2.1 hbud2
  have hv2_and_step : v2 = v1 ∧ StreamStepPost prog.tags m2' m3 strm false := by
    dsimp [Zlib.Inflate.inflate_contract] at hPost2
    cases ret2 with
    | «int» k bv => cases k <;> try contradiction
                    exact hPost2
    | _ => contradiction
  rcases hv2_and_step with ⟨hv2_eq, hStep2⟩
  subst v2
  have hnull_read : ∀ fld, (readField? prog.tags m2' .null "gz_header_s" fld).getD .null = .null :=
    fun _ => rfl
  have hin_m3 : m3.blocks inBid = some inBlk :=
    stack_frame_preserved hInvObs hInv2' hOwnF2 hOSS2 hFr2 hin_m2' (Or.inl hin_k) hno_in1
      (by simp [Zlib.Inflate.inflate_contract, writesStream, hnOut2', hst_m2', hhd_m2', hnull_read,
            writes, PtrBlock, strm, outBuf]
          exact ⟨hdistinct.1, hdistinct.2.2.2.1.symm⟩)
      hne_err.2.2.1
  have hsec_m3 : m3.blocks secretBid = some secretBlk :=
    stack_frame_preserved hInvObs hInv2' hOwnF2 hOSS2 hFr2 hsec_m2' (Or.inl hsec_k) hno_sec1
      (by simp [Zlib.Inflate.inflate_contract, writesStream, hnOut2', hst_m2', hhd_m2', hnull_read,
            writes, PtrBlock, strm, outBuf]
          exact ⟨hdistinct.2.2.1, hdistinct.2.2.2.2.2⟩)
      hne_err.2.2.2.2
  refine ⟨hin_m3, hsec_m3, ?_⟩
  -- Step 3: Chained `inflate(&strm, 4)` directly on `(m3, os3)`!
  have hno_strm2 : ¬ owned2 strmBid := unowned_stay_unowned_some hOwnF2 hno_strm1 hStrmSome2'
  have hno_in2 : ¬ owned2 inBid := unowned_stay_unowned hOwnF2 hno_in1 hin_m2'
  have hno_out2 : ¬ owned2 outBid := unowned_stay_unowned hOwnF2 hno_out1 hout_m2'
  have hno_sec2 : ¬ owned2 secretBid := unowned_stay_unowned hOwnF2 hno_sec1 hsec_m2'
  rcases hStep2 with hnull | ⟨htc3, ⟨ti3, hti3⟩, ⟨to3, hto3⟩, hst_eq3,
    nIn0, nIn3, avIn0, avIn3, nOut0, nOut3, avOut0, avOut3,
    hnIn0, havIn0, hnIn3, havIn3, hnOut0, havOut0, hnOut3, havOut3,
    _, _, hpbIn3, hpbOut3, hrdIn3, hwrOut3, sb3, _, hst3, hhd_eq3, hws_or3⟩
  · nomatch hnull
  rw [hnIn2', Option.some.injEq] at hnIn0; subst hnIn0
  rw [hnOut2', Option.some.injEq] at hnOut0; subst hnOut0
  have hst3_eq : sb3 = stBid := by
    rw [hst_eq3, hst_m2'] at hst3; injection hst3 with h; injection h with hb_eq _; exact hb_eq.symm
  subst sb3
  have hhd3 : readField? prog.tags m3 (.ptr stBid 0) "inflate_state" "head" = some .null :=
    hhd_eq3.trans hhd_m2'
  obtain ⟨sInf2, hsInf2⟩ := callState_exists_of_proto (gEnv := gEnv) (m := m3) (os := os3)
    (fnName := "inflate") (args := [strm, .int .i32 4]) (initLibz_fnProto hinit (by decide) (by rfl))
  have hPreInf2 : Zlib.Inflate.inflate_contract.pre prog.tags owned2 v1 m3 [strm, .int .i32 4] := by
    dsimp [Zlib.Inflate.inflate_contract]
    refine ⟨Or.inr ⟨hHas1, htc3,
      disjointFrom_of_ptrBlock rfl hno_strm2, ⟨ti3, hti3⟩, ⟨to3, hto3⟩,
      nIn3, avIn3, nOut3, avOut3, hnIn3, havIn3, hnOut3, havOut3,
      hrdIn3.imp id (fun hr => ⟨hr, disjointFrom_of_ptrBlock hpbIn3
        (by rintro (ho | hs); exact hno_in2 ho; injection hs with h; exact hdistinct.1 h)⟩),
      hwrOut3.imp id (fun hw => ⟨hw, disjointFrom_of_ptrBlock hpbOut3
        (by rintro (ho | hs); exact hno_out2 ho; injection hs with h; exact hdistinct.2.1 h)⟩),
      (by
        cases nIn3 with
        | ptr b1 _ =>
          cases nOut3 with
          | ptr b2 _ =>
            simp only [PtrBlock, inBuf, outBuf, Option.some.injEq] at hpbIn3 hpbOut3
            subst hpbIn3; subst hpbOut3
            exact Or.inr (Or.inr (Or.inl hdistinct.2.2.2.1))
          | _ => trivial
        | _ => trivial)⟩,
      Or.inr ?_⟩
    intro stV hstV hV hhV
    rw [hst_eq3, hst_m2', Option.some.injEq] at hstV; subst hstV
    rw [hhd3, Option.some.injEq] at hhV; subst hhV
    refine ⟨Or.inr ?_, Or.inl rfl⟩
    have hlen : avOut0 > 0 := by
      rw [havOut2', Option.some.injEq] at havOut0
      simpa [← havOut0] using hout_wr.1
    rcases hws_or3 (Or.inl hlen) with hav_pos | hws0 | hrd0
    · exact Or.inl (fun avo havo => by rw [havOut3, Option.some.injEq] at havo; subst havo; exact hav_pos)
    · exact Or.inr (Or.inl (fun ws hws => by rw [hws0, Option.some.injEq] at hws; exact hws.symm))
    · exact Or.inr (Or.inr (fun no hno => by rw [hnOut3, Option.some.injEq] at hno; subst hno; exact hrd0))
  obtain ⟨hDisjStrm3, hStrmSome3⟩ := disjoint_errno_str_of_typedCell hInvObs hInv3 htc3 hne_err.1
  have hDisjInf2 : ∀ a ∈ [strm, Val.int .i32 4], DisjointFrom a (fun b => b = os3.errnoBlk ∨ os3.strerrorBlk = some b) := by
    intro a ha; simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl
    · exact hDisjStrm3
    · intro _ h; cases h
  have hModInf2 : StreamCallGuard prog.tags owned2 v1 m3 Zlib.Inflate.inflate_contract [strm, .int .i32 4] := by
    intro key k hmem _
    rw [hv1_s] at hmem
    simp only [List.mem_singleton, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl⟩
    exact ⟨rfl, Or.inl rfl⟩
  have hCS3 := hContracts _ hMemInf v1 owned2 m3 os3 [strm, .int .i32 4] sInf2
    hInv3 hPreInf2 (hAwtInf 4) hDisjInf2 hModInf2 hsInf2
  refine ⟨sInf2, hsInf2, hCS3.1, hCS3.2.1 hbud3, ?_⟩
  intro ret3 m4 os4 hstar3
  obtain ⟨owned3, v3, hPost3, _, hInv4, ⟨hOwnF3, keep3⟩, hOSS3, hFr3, hNHL3, _⟩ := hCS3.2.2 ret3 m4 os4 hstar3
  have hbud4 : os4.readBudget.isSome = true := hOSS3.2.1 hbud3
  have hv3_and_step : v3 = v1 ∧ StreamStepPost prog.tags m3 m4 strm false := by
    dsimp [Zlib.Inflate.inflate_contract] at hPost3
    cases ret3 with
    | «int» k bv => cases k <;> try contradiction
                    exact hPost3
    | _ => contradiction
  rcases hv3_and_step with ⟨hv3_eq, hStep3⟩
  subst v3
  have hnull_read3 : ∀ fld, (readField? prog.tags m3 .null "gz_header_s" fld).getD .null = .null :=
    fun _ => rfl
  have hin_m4 : m4.blocks inBid = some inBlk :=
    stack_frame_preserved hInvObs hInv3 hOwnF3 hOSS3 hFr3 hin_m3 (Or.inl hin_k) hno_in2
      (by simp [Zlib.Inflate.inflate_contract, writesStream, hnOut3, hst3, hhd3, hnull_read3, writes, hpbOut3]
          simp [PtrBlock, strm, outBuf]
          exact ⟨hdistinct.1, hdistinct.2.2.2.1.symm⟩)
      hne_err.2.2.1
  have hsec_m4 : m4.blocks secretBid = some secretBlk :=
    stack_frame_preserved hInvObs hInv3 hOwnF3 hOSS3 hFr3 hsec_m3 (Or.inl hsec_k) hno_sec2
      (by simp [Zlib.Inflate.inflate_contract, writesStream, hnOut3, hst3, hhd3, hnull_read3, writes, hpbOut3]
          simp [PtrBlock, strm, outBuf]
          exact ⟨hdistinct.2.2.1, hdistinct.2.2.2.2.2⟩)
      hne_err.2.2.2.2
  -- Step 4: `inflateEnd(&strm)`
  have hno_strm3 : ¬ owned3 strmBid := unowned_stay_unowned_some hOwnF3 hno_strm2 hStrmSome3
  have hno_in3 : ¬ owned3 inBid := unowned_stay_unowned hOwnF3 hno_in2 hin_m3
  have hno_sec3 : ¬ owned3 secretBid := unowned_stay_unowned hOwnF3 hno_sec2 hsec_m3
  rcases hStep3 with hnull | ⟨htc4, _⟩
  · nomatch hnull
  have hMemEnd : Zlib.Inflate.inflateEnd_contract ∈ Zlib.allContracts := by
    simp only [Zlib.allContracts, Zlib.Inflate.inflateTUContracts, List.mem_append, List.mem_cons, true_or, or_true]
  obtain ⟨sEnd, hsEnd⟩ := callState_exists_of_proto (gEnv := gEnv) (m := m4) (os := os4)
    (fnName := "inflateEnd") (args := [strm]) (initLibz_fnProto hinit (by decide) (by rfl))
  have hPreEnd : Zlib.Inflate.inflateEnd_contract.pre prog.tags owned3 v1 m4 [strm] :=
    Or.inr ⟨hHas1, htc4, disjointFrom_of_ptrBlock rfl hno_strm3⟩
  have hAwtEnd : ArgsWellTyped prog Zlib.Inflate.inflateEnd_contract.paramTys
      Zlib.Inflate.inflateEnd_contract.variadic [strm] := by
    refine ⟨rfl, ?_, ?_⟩
    · intro i hi; match i with | 0 => exact Or.inr ⟨strmBid, 0, rfl⟩
    · intro i hi; match i with | 0 => trivial
  obtain ⟨hDisjStrm4, _⟩ := disjoint_errno_str_of_typedCell hInvObs hInv4 htc4 hne_err.1
  have hDisjEnd : ∀ a ∈ [strm], DisjointFrom a (fun b => b = os4.errnoBlk ∨ os4.strerrorBlk = some b) := by
    intro a ha; simp only [List.mem_singleton] at ha; subst ha; exact hDisjStrm4
  have hModEnd : StreamCallGuard prog.tags owned3 v1 m4 Zlib.Inflate.inflateEnd_contract [strm] := by
    intro key k hmem _
    rw [hv1_s] at hmem
    simp only [List.mem_singleton, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl⟩
    exact ⟨rfl, Or.inl rfl⟩
  have hCS4 := hContracts _ hMemEnd v1 owned3 m4 os4 [strm] sEnd
    hInv4 hPreEnd hAwtEnd hDisjEnd hModEnd hsEnd
  refine ⟨sEnd, hsEnd, hCS4.1, hCS4.2.1 hbud4, ?_⟩
  intro m5 os5 hstar4
  obtain ⟨owned5, v5, hPost4, _, _, ⟨hOwnF4, _⟩, hOSS4, hFr4, hNHL4, hEmpty5⟩ :=
    hCS4.2.2 (.int .i32 0) m5 os5 hstar4
  dsimp [Zlib.Inflate.inflateEnd_contract] at hPost4
  have hv5_s : v5 = v1.removeStream strm := by
    have h0 : (Int32.ofBitVec 0#IntKind.i32.bits == 0) = true := by decide
    rw [h0] at hPost4; exact hPost4.1
  have hv5_empty : v5.isEmpty := by
    rw [hv5_s, hv1_s]
    simp [ClientView.removeStream, ClientView.isEmpty, strm]
  have hin_m5 : m5.blocks inBid = some inBlk :=
    stack_frame_preserved hInvObs hInv4 hOwnF4 hOSS4 hFr4 hin_m4 (Or.inl hin_k) hno_in3
      (by simp [Zlib.Inflate.inflateEnd_contract, writes, PtrBlock, strm]; exact hdistinct.1)
      hne_err.2.2.1
  have hsec_m5 : m5.blocks secretBid = some secretBlk :=
    stack_frame_preserved hInvObs hInv4 hOwnF4 hOSS4 hFr4 hsec_m4 (Or.inl hsec_k) hno_sec3
      (by simp [Zlib.Inflate.inflateEnd_contract, writes, PtrBlock, strm]; exact hdistinct.2.2.1)
      hne_err.2.2.2.2
  refine ⟨hin_m5, hsec_m5, ?_, ?_, owned5, hNHL4, hEmpty5 hv5_empty⟩
  · intro b blk absent live heap
    have allocated := (hNHL1 b blk live heap).resolve_left (by simp [absent])
    rcases keep2 b allocated with freed | ownedAfterFirst
    · exact Or.inl freed
    · apply Or.inr
      exact (keep3 b ownedAfterFirst).imp_right (hPost4.2 hv5_empty b)
  · intro b blk absent live heap
    exact hPost4.2 hv5_empty b ((hNHL3 b blk live heap).resolve_left (by simp [absent]))

/-- Once header emission reaches BUSY or FINISH, `deflate` needs no live header or payload. -/
theorem deflate_pre_after_header {tags : TypeEnv} {owned : BlockSet} {v : ClientView}
    {m : Mem} {strm st : Val} {flush : BitVec 32} {status : Nat}
    (ready : StreamReady tags owned v m strm .deflate)
    (hstate : readField? tags m strm "z_stream_s" "state" = some st)
    (hstatus : readNatField? tags m st "internal_state" "status" = some status)
    (phase : status = 113 ∨ status = 666) :
    Zlib.Deflate.deflate_contract.pre tags owned v m [strm, .int .i32 flush] := by
  dsimp [Zlib.Deflate.deflate_contract]
  refine ⟨ready, Or.inr ?_⟩
  intro st' hst hd hhd
  rw [hstate] at hst
  injection hst with e; subst e
  rcases phase with hb | hf
  · exact Or.inl (Or.inl (fun n hn => by rw [hstatus] at hn; injection hn with e; omega))
  · exact Or.inl (Or.inr (fun n hn => by rw [hstatus] at hn; injection hn with e; omega))

/-- The same post-emission precondition applies to `deflateParams`. -/
theorem deflateParams_pre_after_header {tags : TypeEnv} {owned : BlockSet} {v : ClientView}
    {m : Mem} {strm st : Val} {level strategy : BitVec 32} {status : Nat}
    (ready : StreamReady tags owned v m strm .deflate)
    (hstate : readField? tags m strm "z_stream_s" "state" = some st)
    (hstatus : readNatField? tags m st "internal_state" "status" = some status)
    (phase : status = 113 ∨ status = 666) :
    Zlib.Deflate.deflateParams_contract.pre tags owned v m
      [strm, .int .i32 level, .int .i32 strategy] := by
  dsimp [Zlib.Deflate.deflateParams_contract]
  refine ⟨ready, Or.inr ?_⟩
  intro st' hst hd hhd
  rw [hstate] at hst
  injection hst with e; subst e
  rcases phase with hb | hf
  · exact Or.inl (Or.inl (fun n hn => by rw [hstatus] at hn; injection hn with e; omega))
  · exact Or.inl (Or.inr (fun n hn => by rw [hstatus] at hn; injection hn with e; omega))

/-- Two `z_stream` values embedded at nonzero offsets (`64` and `176`) inside the SAME allocation
satisfy `deflateCopy`'s precondition, `inflateCopy`'s precondition, and `StreamCallGuard`. -/
theorem sameAllocationEmbeddedStreamsCopy {tags : TypeEnv} {owned : BlockSet} {v : ClientView}
    {m : Mem} {b : BlockId} {k : StreamKind}
    (layout : sizeofTy tags (.structTy "z_stream_s") = 112)
    (hv : v = { streams := [((b, 64), k)], gzFiles := [] })
    (srcAlive : StreamAlive tags owned v m (.ptr b 64) k)
    (destCell : TypedCell tags m (.ptr b 176) (.structTy "z_stream_s")) :
    v.separatedStream tags (.ptr b 176) ∧
    (k = .deflate →
      Zlib.Deflate.deflateCopy_contract.pre tags owned v m [.ptr b 176, .ptr b 64] ∧
      StreamCallGuard tags owned v m Zlib.Deflate.deflateCopy_contract [.ptr b 176, .ptr b 64]) ∧
    (k = .inflate →
      Zlib.Inflate.inflateCopy_contract.pre tags owned v m [.ptr b 176, .ptr b 64] ∧
      StreamCallGuard tags owned v m Zlib.Inflate.inflateCopy_contract [.ptr b 176, .ptr b 64]) := by
  have hsep : SeparatedSlices (Val.ptr b 176) (sizeofTy tags (.structTy "z_stream_s"))
      (.ptr b 64) (sizeofTy tags (.structTy "z_stream_s")) := by
    rw [layout]; exact Or.inr (Or.inr (Or.inr (Or.inr (by decide))))
  have hsepStream : v.separatedStream tags (.ptr b 176) := by
    intro e hmem
    rw [hv] at hmem; simp only [List.mem_singleton] at hmem
    subst hmem; exact hsep
  have hdisj : DisjointFrom (.ptr b 176) owned := by
    rcases srcAlive with h | ⟨_, _, hd⟩
    · cases h
    · exact fun x hx => hd x (by simpa [PtrBlock] using hx)
  refine ⟨hsepStream, fun hk => ?_, fun hk => ?_⟩
  · subst hk
    refine ⟨by dsimp [Zlib.Deflate.deflateCopy_contract]; exact ⟨Or.inr ⟨destCell, hdisj, hsepStream⟩, srcAlive⟩,
      fun key k' hmem _ => ?_⟩
    rw [hv] at hmem; simp only [List.mem_singleton, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl⟩
    exact ⟨rfl, Or.inr ⟨.ptr b 176, rfl, hsep, by decide, fun h => absurd h (by decide), fun h => absurd h (by decide)⟩⟩
  · subst hk
    refine ⟨by dsimp [Zlib.Inflate.inflateCopy_contract]; exact ⟨Or.inr ⟨destCell, hdisj, hsepStream⟩, srcAlive⟩,
      fun key k' hmem _ => ?_⟩
    rw [hv] at hmem; simp only [List.mem_singleton, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl⟩
    exact ⟨rfl, Or.inr ⟨.ptr b 176, rfl, hsep, by decide, fun h => absurd h (by decide), fun h => absurd h (by decide)⟩⟩

end Zlib.Spec.Litmus
