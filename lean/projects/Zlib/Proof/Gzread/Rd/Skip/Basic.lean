import Zlib.Proof.Gzread.Rd.Skip.Have
import Zlib.Proof.Gzread.StepTrans

/-! # `gzread.c` above `gz_fetch`: call graph, frozen interfaces, findings, and the `gz_skip` loop
invariant / packaging (`Zlib.Proof.GzreadRdSkip`)

## Call graph of `gzread.c` above `gz_fetch` (patched source `Zlib/Code/gzread.c.lean`)

* `gzread(file, buf, len)` → `gz_error(state, Z_OK, NULL)` (if `again`),
  `gz_error(state, Z_STREAM_ERROR, "request does not fit in an int")` (if `(int)len < 0`),
  `gz_read(state, buf, len)`, `gz_error(state, Z_ERRNO, zstrerror())` (if `len == 0 && again`).
* `gzfread(buf, size, nitems, file)` → `gz_error(state, Z_OK, NULL)`,
  `gz_error(state, Z_STREAM_ERROR, "request does not fit in a size_t")`, `gz_read(state, buf, nitems * size)`.
* `gzgetc(file)` → `gz_error(state, Z_OK, NULL)`, `gz_read(state, buf, 1)` (`buf`: 1-byte stack local).
* `gzgetc_(file)` → `gzgetc(file)`.
* `gzungetc(c, file)` → `gz_look(state)` (if `how == LOOK && x.have == 0`), `gz_error(state, Z_OK, NULL)`,
  `gz_skip(state)` (if `skip`), `gz_error(state, Z_DATA_ERROR, "out of room to push characters")`.
* `gzgets(file, buf, len)` → `gz_error(state, Z_OK, NULL)`, `gz_skip(state)`, `gz_fetch(state)` (if `x.have == 0`),
  `gz_room(state, n)`, `gz_error(state, Z_DATA_ERROR, "position overflow")`, `memchr(x.next, '\n', n)`,
  `memcpy(buf, x.next, n)`.
* `gzdirect(file)` → `gz_look(state)`, `gz_skip_have(state)` (if `mode == GZ_READ && how == LOOK && x.have == 0`).
* `gzclose_r(file)` → `inflateEnd(&strm)`, `free(out)`, `free(in)`, `gz_error(state, Z_OK, NULL)`, `free(path)`,
  `close(fd)`, `free(state)`.
* `gz_read(state, buf, len)` → `gz_skip(state)` (if `skip`), `gz_room(state, n)`,
  `gz_error(state, Z_DATA_ERROR, "position overflow")`, `memcpy(buf, x.next, n)`,
  `gz_error(state, Z_BUF_ERROR, "unexpected end of file")` (`GZIP`, `eof`), `gz_fetch(state)` (`LOOK` or
  `n < 2 * size`), `gz_load(state, buf, n, &n)` (`COPY`), `gz_decomp(state)` (`GZIP`, after
  `strm.avail_out = n; strm.next_out = buf`).
* `gz_skip(state)` → `gz_skip_have(state)` (if `x.have`), `gz_error(state, Z_BUF_ERROR, "unexpected end of file")`
  (if `eof && avail_in == 0 && how == GZIP && err == Z_OK`), `gz_fetch(state)` (otherwise).

## Frozen pre/post of the functions of this layer (`Zlib/Proof/FrozenSpecs.lean`, coherent forms in
`Zlib/Proof/GzreadPostsCoh.lean`)

* `gz_skip`: pre `GzSkipPre` (`GzReadStepPre` at the handle's witness and `skip > 0`); post
  `FrozenGzSkipPostCoh`: `r ∈ {0, -1}`, `GzStateInv` transported, `r = 0 → skip' = 0`, read budget
  non-increasing and kept `some`, `FrozenGzReadStepPost` with no extra modified block.
* `gz_read`: pre `GzReadPre` (`GzReadStepPre`, `len = 0 ∨ Writable buf len`, `buf` disjoint from the handle's
  owned blocks, `errno` and the `strerror` buffer); post `FrozenGzReadPostCoh`: `got ≤ len`, `GzStateInv`
  transported, `got = 0 ∨ Readable m' buf got`, everything outside `[buf, buf + len)` of `buf`'s block preserved,
  budget clauses, `FrozenGzReadStepPost` with the extra block `PtrBlock buf` (when `len > 0`).
* the eight public functions: `ContractSafe … (ZlibInv prog gEnv m0 os0) userWrite <c>_contract`.

## Findings

* R1 (`gz_skip_have`). `FrozenGzSkipHavePost` (and hence the existing `gzSkipHaveSpec`) states its step post for an
  existentially chosen witness `gw` with only `args = [.ptr gw.gzBid 0]`; nothing ties it to the caller's witness
  (the post carries no invariant of `gw` at the pre-state), so `gz_skip` / `gzdirect` cannot compose it.
  Locally corrected: `GzrdSkipHavePostV` (`= ret = .void ∧ FrozenGzSkipHavePostCoh`), proved fully in
  `Zlib.Proof.GzreadRdSkipHave` (`gzrdSkipHaveSpecCoh`, no hypotheses); relation to the frozen post:
  `gzrd_skipHaveFrozen_of_V`.
* R2 (`gz_skip` termination). `FrozenGzFetchPostCoh` is sufficient: at the `gz_fetch` call `x.have = 0` and
  `¬(eof ∧ avail_in = 0)`, and its post gives `x.have' > 0`, or `eof' ∧ avail_in' = 0`, or a strictly smaller
  read budget, or `-1` (then `x.have' = 0` returns and `x.have' > 0` makes the next iteration a `gz_skip_have`).
  Measure `gzrdSkipMeasN rb skip flag = rb * 2^66 + 2 * skip + flag`, `flag = 1` iff `x.have = 0` and not
  `(eof ≠ 0 ∧ avail_in = 0)`. The `GzStateInv` transport through `gz_fetch` needs `x.pos < 2^63 - 1`, which
  follows from `x.pos + skip ≤ 2^63 - 1` (invariant) and `skip > 0` (loop head).
* R3 (`gz_read`, `COPY` arm). `GzLoadPre` clause (2) (`eof ≠ 0 → avail_in = 0`) holds there because `how = COPY`
  forces `avail_in = 0` (invariant); clause (6) `size > 0` because `size = 0 → how = LOOK`. No defect.
* R4 (`gz_read`, `GZIP` arm). `GzDecompPre` needs `x.pos + n ≤ 2^63` (from `GzRoomPost`), `n > 0` (the `n == 0`
  case is caught by the `n < size << 1` arm), `x.have = 0`, `how = 2` (from `how ∈ {0,1,2}`), and `buf`
  disjoint from the gz blocks (from `GzReadPre`). No defect found so far.
* R6 (`gz_read`). The tight bound `x.pos + x.have ≤ 2^63 - 1` (`GzStateInv`) is not a loop invariant of
  `gz_read`: with `x.pos = GZ_OFF_MAX`, `n = gz_room(…) = 0` and `x.have = 0` lead to the `gz_fetch` arm, and
  `gz_fetch` (`room ? room : 1`) may produce one byte, so `x.pos + x.have = 2^63` until the next iteration's
  `n == 0 && x.have` branch resets `x.have = 0`. No UB (`x.pos += n` only after `n` is clamped by `gz_room`), but the
  `GzStateInv` transport in `FrozenGzReadPostCoh` must be proved only at exits. `FrozenGzFetchPostCoh` correctly
  conditions its tight invariant on `x.pos < 2^63 - 1`.
* R5 (public contracts). `gzread` / `gzfread` / `gzgets`: the user buffer's disjointness from `errno` and the
  `strerror` buffer, which `GzReadPre` requires, is supplied by `ContractSafe` itself (argument disjointness
  premise); disjointness from the handle's blocks comes from `disjoint_owned(buf)`. No narrowing found yet; not
  yet checked in a proof.
-/

namespace Zlib.Proof.GzreadRd
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Gzread Zlib.Proof Zlib.Proof.GzlibCore
set_option maxRecDepth 200000

/-! ## 1. Shared small lemmas -/

theorem gzrd_stepPre_of_post {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {m : Mem} {os : OSState} {gw : GzWitness} {X : BlockSet} {m' : Mem} {os' : OSState} {gw' : GzWitness}
    (S : GzReadStepPost prog gEnv m0 os0 m os gw X m' os' gw') : GzReadStepPre prog gEnv m0 os0 m' os' gw' :=
  ⟨S.1, S.2.2.2.2.1, S.2.2.2.2.2.1, S.2.2.2.2.2.2.1, S.2.2.2.2.2.2.2.2.1, S.2.2.2.2.2.2.2.2.2.2.2.2.2⟩

theorem gzrd_frozenStepPost_refl {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {m : Mem} {os : OSState} {gw : GzWitness} (hstep : GzReadStepPre prog gEnv m0 os0 m os gw) :
    FrozenGzReadStepPost prog gEnv m0 os0 m os gw (fun _ => False) m os gw := by
  obtain ⟨hlib, hinv, hmode, hfresh, hsv, hms⟩ := hstep
  refine ⟨⟨hlib, rfl, rfl, rfl, hinv, hmode, hfresh, fun b hb hn => absurd hb hn, hsv, fun b hb => Or.inl hb,
    ⟨fun _ _ _ => rfl, fun b blk h1 h2 _ => by rw [h1] at h2; cases h2⟩, StackPostPreserved.refl m _,
    fun b blk hb _ => Or.inl (by rw [hb]; rfl), hms⟩, [], fun _ => False, ?_, fun b hb => ?_⟩
  · exact gzAv_osEff_congr (fun b => ⟨fun h => h.elim, fun ⟨h1, h2⟩ => (h2 h1).elim⟩)
      (fun b => ⟨fun h => h.elim, fun ⟨h1, h2⟩ => (h2 h1).elim⟩) (OSLocalEffect.refl m os)
  · rcases hb with ⟨r, hr, _⟩ | hb
    · cases hr
    · exact hb.elim

/-- `x.pos < 2^63 - 1` while `skip > 0` (from `x.pos + skip ≤ 2^63 - 1`). -/
theorem gzrd_pos_lt_of_skip {tP cX cI : Bool} {tags : TypeEnv} {gEnv : Env} {m : Mem} {gw : GzWitness} {skip : Int}
    (hinv : GzStateInvBase tP cX cI tags gEnv m gw)
    (hsk : readIntField? tags m (.ptr gw.gzBid 0) "gz_state" "skip" = some skip) (hpos : 0 < skip) :
    ∀ xPos, readIntField? tags m (.ptr gw.gzBid 0) "gzFile_s" "pos" = some xPos → xPos < 2 ^ 63 - 1 := by
  intro xPos hxp
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, skip0, _, _, xPos0, _, _, _, _, _, _, _, _, _, f10, _, _, f13,
    _, _, _, _, _, _, b7, _⟩ := hinv
  rw [hsk] at f10; cases f10
  rw [hxp] at f13; cases f13
  omega

/-- `skip ≥ 0` from the invariant. -/
theorem gzrd_skip_nonneg {tP cX cI : Bool} {tags : TypeEnv} {gEnv : Env} {m : Mem} {gw : GzWitness} {skip : Int}
    (hinv : GzStateInvBase tP cX cI tags gEnv m gw)
    (hsk : readIntField? tags m (.ptr gw.gzBid 0) "gz_state" "skip" = some skip) : 0 ≤ skip := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, skip0, _, _, _, _, _, _, _, _, _, _, _, _, f10, _, _, _,
    _, _, _, _, _, b6, _⟩ := hinv
  rw [hsk] at f10; cases f10; exact b6

/-- `skip < 2^63` (an `i64` field). -/
theorem gzrd_skip_bound {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} (h : InitLibzAllProps prog gEnv m0 os0)
    {m : Mem} {gz : BlockId} {skip : Int}
    (hsk : readIntField? prog.tags m (.ptr gz 0) "gz_state" "skip" = some skip) : skip < 2 ^ 63 :=
  (readVal_i64_of_readIntField?_schema (gzStateLayoutOK_of_init h) rfl (by gz_schema_field_tac) rfl hsk).2.1

/-! ## 2. The `gz_skip` loop invariant (relative to the entry `(m, os, gw)`) -/

/-- `size` unchanged, or it was `0` (only `gz_look`'s first-call allocation writes it). -/
def GzrdSkipSzOK (tags : TypeEnv) (gz : BlockId) (m m1 : Mem) : Prop :=
  readNatField? tags m1 (.ptr gz 0) "gz_state" "size" = readNatField? tags m (.ptr gz 0) "gz_state" "size" ∨
    readNatField? tags m (.ptr gz 0) "gz_state" "size" = some 0

theorem gzrd_skipSzOK_step {tags : TypeEnv} {gz gz1 : BlockId} {m m1 m2 : Mem}
    (h1 : GzrdSkipSzOK tags gz m m1) (hg : gz1 = gz)
    (h2 : readNatField? tags m2 (.ptr gz1 0) "gz_state" "size" = readNatField? tags m1 (.ptr gz1 0) "gz_state" "size" ∨
      readNatField? tags m1 (.ptr gz1 0) "gz_state" "size" = some 0) :
    GzrdSkipSzOK tags gz m m2 := by
  subst hg
  rcases h1 with e1 | z1
  · rcases h2 with e2 | z2
    · exact Or.inl (e2.trans e1)
    · exact Or.inr (e1 ▸ z2)
  · exact Or.inr z1

def GzrdSkipInv (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) (m : Mem) (os : OSState) (gw : GzWitness)
    (m1 : Mem) (os1 : OSState) (gw1 : GzWitness) : Prop :=
  GzReadStepPre prog gEnv m0 os0 m1 os1 gw1 ∧
  FrozenGzReadStepPost prog gEnv m0 os0 m os gw (fun _ => False) m1 os1 gw1 ∧
  (GzStateInv prog.tags gEnv m gw → GzStateInv prog.tags gEnv m1 gw1) ∧
  (∀ rb, os.readBudget = some rb → ∃ rb', os1.readBudget = some rb' ∧ rb' ≤ rb) ∧
  (os.readBudget.isSome = true → os1.readBudget.isSome = true) ∧
  GzrdSkipSzOK prog.tags gw.gzBid m m1

theorem gzrd_skipInv_init {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {m : Mem} {os : OSState} {gw : GzWitness} (hstep : GzReadStepPre prog gEnv m0 os0 m os gw) :
    GzrdSkipInv prog gEnv m0 os0 m os gw m os gw :=
  ⟨hstep, gzrd_frozenStepPost_refl hstep, id, fun rb h => ⟨rb, h, Nat.le_refl _⟩, id, Or.inl rfl⟩

theorem gzrd_own_isSome {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {m : Mem} {os : OSState} {gw : GzWitness} (hstep0 : GzReadStepPre prog gEnv m0 os0 m os gw) :
    ∀ b ∈ gw.ownedList, (m.blocks b).isSome = true := fun b hb => by
  obtain ⟨blk, h1, _⟩ := hstep0.2.1.owned_heap b hb; rw [h1]; rfl

/-- One `gz_skip_have` call (coherent post `GzrdSkipHavePostV`). -/
theorem gzrd_skipInv_have {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {m : Mem} {os : OSState} {gw : GzWitness} {m1 : Mem} {os1 : OSState} {gw1 : GzWitness}
    {rv : Val} {m2 : Mem} {os2 : OSState}
    (hstep0 : GzReadStepPre prog gEnv m0 os0 m os gw)
    (I : GzrdSkipInv prog gEnv m0 os0 m os gw m1 os1 gw1)
    (H : GzrdSkipHavePostV prog gEnv m0 os0 m1 os1 [.ptr gw1.gzBid 0] rv m2 os2) :
    GzrdSkipInv prog gEnv m0 os0 m os gw m2 os2 gw1 ∧ os2 = os1 ∧
    (∀ xHave skip,
      readNatField? prog.tags m1 (.ptr gw1.gzBid 0) "gzFile_s" "have" = some xHave →
      readIntField? prog.tags m1 (.ptr gw1.gzBid 0) "gz_state" "skip" = some skip →
      xHave > 0 → skip > 0 →
      ∃ skip', readIntField? prog.tags m2 (.ptr gw1.gzBid 0) "gz_state" "skip" = some skip' ∧ skip' < skip) := by
  obtain ⟨S1, F1, t1, b1, b2, sz⟩ := I
  obtain ⟨_, hos, hinvT, hsk, F⟩ := H.2 gw1 rfl S1
  subst hos
  exact ⟨⟨gzrd_stepPre_of_post F.1, frozenGzReadStepPost_trans (gzrd_own_isSome hstep0) F1 F,
    fun hi => hinvT (t1 hi), b1, b2, gzrd_skipSzOK_step sz F1.1.2.2.1 (Or.inl (H.1.2 gw1.gzBid rfl).1)⟩, rfl, hsk⟩

/-- One `gz_fetch` call (coherent post), with `skip > 0` at the call. -/
theorem gzrd_skipInv_fetch {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {m : Mem} {os : OSState} {gw : GzWitness} {m1 : Mem} {os1 : OSState} {gw1 : GzWitness}
    {rv : Val} {m2 : Mem} {os2 : OSState} {skip : Int}
    (hstep0 : GzReadStepPre prog gEnv m0 os0 m os gw)
    (I : GzrdSkipInv prog gEnv m0 os0 m os gw m1 os1 gw1)
    (hsk : readIntField? prog.tags m1 (.ptr gw1.gzBid 0) "gz_state" "skip" = some skip) (hskp : 0 < skip)
    (H : Zlib.Proof.Gzread.FrozenGzFetchPostCoh prog gEnv m0 os0 m1 os1 [.ptr gw1.gzBid 0] rv m2 os2) :
    ∃ r gw2, rv = .int .i32 r ∧ Zlib.Proof.Gzread.GzrFetchPostW prog gEnv m0 os0 m1 os1 gw1 r gw2 m2 os2 ∧
      GzrdSkipInv prog gEnv m0 os0 m os gw m2 os2 gw2 := by
  obtain ⟨S1, F1, t1, b1, b2, sz⟩ := I
  obtain ⟨r, gw2, hrv, W, F⟩ := H gw1 rfl S1
  obtain ⟨_, hposE, _, hinvT, _, w6, w7, _⟩ := id W
  have hpl := gzrd_pos_lt_of_skip S1.2.1 hsk hskp
  have hinv2 : GzStateInv prog.tags gEnv m2 gw2 := by
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, xPos0, _, _, _, _, _, _, _, _, _, _, _, _, f13, _⟩ := S1.2.1
    exact hinvT xPos0 f13 (hpl xPos0 f13)
  have hszW := W.2.2.2.2.2.2.2.2
  rw [show gw2.gzBid = gw1.gzBid from F.1.2.2.1] at hszW
  refine ⟨r, gw2, hrv, W, gzrd_stepPre_of_post F.1, frozenGzReadStepPost_trans (gzrd_own_isSome hstep0) F1 F,
    fun _ => hinv2, fun rb hb => ?_, fun hb => w7 (b2 hb), gzrd_skipSzOK_step sz F1.1.2.2.1 hszW⟩
  obtain ⟨rb1, e1, e2⟩ := b1 rb hb
  obtain ⟨rb2, e3, e4⟩ := w6 rb1 e1
  exact ⟨rb2, e3, Nat.le_trans e4 e2⟩

/-- Exit: the coherent `gz_skip` post from the invariant. -/
theorem gzrd_skipPost_of_inv {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {m : Mem} {os : OSState} {gw : GzWitness} {m1 : Mem} {os1 : OSState} {gw1 : GzWitness} {r : BitVec 32}
    (hstep0 : GzReadStepPre prog gEnv m0 os0 m os gw)
    (I : GzrdSkipInv prog gEnv m0 os0 m os gw m1 os1 gw1) (hr : r.toInt = 0 ∨ r.toInt = -1)
    (hsk0 : r.toInt = 0 → readIntField? prog.tags m1 (.ptr gw1.gzBid 0) "gz_state" "skip" = some 0) :
    FrozenGzSkipPostCoh prog gEnv m0 os0 m os [.ptr gw.gzBid 0] (.int .i32 r) m1 os1 := by
  intro gwX hX hsX
  simp only [List.cons.injEq, Val.ptr.injEq, and_true] at hX
  have e := GzStateInvBase.gzr_witness_unique hstep0.2.1 hsX.2.1 hX hstep0.2.2.1
  subst e
  obtain ⟨_, F1, t1, b1, b2, _⟩ := I
  exact ⟨r, gw1, rfl, hr, t1, hsk0, b1, b2, F1⟩

/-! ## 3. Termination measure -/

def gzrdSkipMeasN (rb skip flag : Nat) : Nat := rb * 2 ^ 66 + 2 * skip + flag

theorem gzrdSkipMeasN_lt {rb rb' s s' f f' : Nat} (hf' : f' ≤ 1) (hs' : s' < 2 ^ 64)
    (h : rb' < rb ∨ (rb' = rb ∧ (s' < s ∨ (s' = s ∧ f' < f)))) :
    gzrdSkipMeasN rb' s' f' < gzrdSkipMeasN rb s f := by
  unfold gzrdSkipMeasN
  rcases h with h | ⟨rfl, h | ⟨rfl, h⟩⟩
  · have : rb' * 2 ^ 66 + 2 ^ 66 ≤ rb * 2 ^ 66 := by
      have := Nat.mul_le_mul_right (2 ^ 66) (Nat.succ_le_of_lt h); rw [Nat.succ_mul] at this; exact this
    omega
  · omega
  · omega

/-- The `x.have = 0 ∧ ¬ (eof ≠ 0 ∧ avail_in = 0)` flag. -/
def gzrdSkipFlag (tags : TypeEnv) (m : Mem) (gz : BlockId) : Nat :=
  if readNatField? tags m (.ptr gz 0) "gzFile_s" "have" = some 0 ∧
      ¬ (readIntField? tags m (.ptr gz 0) "gz_state" "eof" ≠ some 0 ∧
        readNatField? tags m (.ptr gz 136) "z_stream_s" "avail_in" = some 0) then 1 else 0

def gzrdSkipMeasAt (tags : TypeEnv) (m : Mem) (os : OSState) (gz : BlockId) : Nat :=
  gzrdSkipMeasN (os.readBudget.getD 0) ((readIntField? tags m (.ptr gz 0) "gz_state" "skip").getD 0).toNat
    (gzrdSkipFlag tags m gz)

theorem gzrdSkipFlag_le (tags : TypeEnv) (m : Mem) (gz : BlockId) : gzrdSkipFlag tags m gz ≤ 1 := by
  unfold gzrdSkipFlag; split <;> omega

/-- Back edge after `gz_skip_have`: `skip` decreased, budget unchanged. -/
theorem gzrd_skipMeas_have {tags : TypeEnv} {m1 m2 : Mem} {os : OSState} {gz : BlockId} {s1 s2 : Int}
    (h1 : readIntField? tags m1 (.ptr gz 0) "gz_state" "skip" = some s1)
    (h2 : readIntField? tags m2 (.ptr gz 0) "gz_state" "skip" = some s2)
    (h0 : 0 ≤ s2) (hlt : s2 < s1) (hb : s1 < 2 ^ 63) :
    gzrdSkipMeasAt tags m2 os gz < gzrdSkipMeasAt tags m1 os gz := by
  unfold gzrdSkipMeasAt
  rw [h1, h2]
  simp only [Option.getD_some]
  exact gzrdSkipMeasN_lt (gzrdSkipFlag_le _ _ _) (by omega) (Or.inr ⟨rfl, Or.inl (by omega)⟩)

/-- Back edge after `gz_fetch`: flag was 1, and either the budget strictly decreased or the flag dropped to 0
with the budget not increased; `skip` unchanged. -/
theorem gzrd_skipMeas_fetch {tags : TypeEnv} {m1 m2 : Mem} {os1 os2 : OSState} {gz : BlockId} {s : Int}
    (h1 : readIntField? tags m1 (.ptr gz 0) "gz_state" "skip" = some s)
    (h2 : readIntField? tags m2 (.ptr gz 0) "gz_state" "skip" = some s) (hb : 0 ≤ s ∧ s < 2 ^ 63)
    (hf1 : gzrdSkipFlag tags m1 gz = 1)
    (hd : (os2.readBudget.getD 0) < (os1.readBudget.getD 0) ∨
      ((os2.readBudget.getD 0) ≤ (os1.readBudget.getD 0) ∧ gzrdSkipFlag tags m2 gz = 0)) :
    gzrdSkipMeasAt tags m2 os2 gz < gzrdSkipMeasAt tags m1 os1 gz := by
  unfold gzrdSkipMeasAt
  rw [h1, h2, hf1]
  simp only [Option.getD_some]
  rcases hd with hd | ⟨hle, hf2⟩
  · exact gzrdSkipMeasN_lt (gzrdSkipFlag_le _ _ _) (by omega) (Or.inl hd)
  · rw [hf2]
    rcases Nat.lt_or_eq_of_le hle with hl | he
    · exact gzrdSkipMeasN_lt (by omega) (by omega) (Or.inl hl)
    · rw [he]; exact gzrdSkipMeasN_lt (by omega) (by omega) (Or.inr ⟨rfl, Or.inr ⟨rfl, by omega⟩⟩)

/-! ## 4. Packaging of `FrozenGzSkipPostCoh` (extension, stack, drop) and the spec from a body VC -/

theorem gzrd_skipPre_mono {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {m_clean m : Mem} {os : OSState} {args : List Val} {bs : List BlockId}
    (hslot : StackSlotExt bs m_clean m) (hp : GzSkipPre prog gEnv m0 os0 m_clean os args) :
    GzSkipPre prog gEnv m0 os0 m os args := by
  obtain ⟨gw, hargs, hstep, skip, hsk, hpos⟩ := hp
  obtain ⟨gblk, hgb, _⟩ := hstep.2.1.2.1
  have hag := hslot.agree gw.gzBid (hslot.not_mem_of_some hgb)
  exact ⟨gw, hargs, hslot.gzReadStepPreCore hstep, skip, by rw [readIntField?_congr_block prog.tags hag]; exact hsk, hpos⟩

theorem gzrd_skipPostCoh_ext {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {m m1 m2 : Mem} {os os' : OSState} {args : List Val} {rv : Val}
    (hle : m1.nextBlock ≤ m2.nextBlock) (hblks : ∀ b, m2.blocks b = m1.blocks b)
    (hpo : FrozenGzSkipPostCoh prog gEnv m0 os0 m os args rv m1 os') :
    FrozenGzSkipPostCoh prog gEnv m0 os0 m os args rv m2 os' := by
  intro gwX hX hsX
  obtain ⟨r, gw', hrv, hr, hinvT, hsk0, hb1, hb2, F⟩ := hpo gwX hX hsX
  have hg := hblks gw'.gzBid
  exact ⟨r, gw', hrv, hr,
    fun hi => GzStateInvBase.congr_blocks (fun b _ => hblks b) (fun b _ _ _ _ => hblks b) (hinvT hi),
    fun h0 => by rw [readIntField?_congr_block prog.tags hg]; exact hsk0 h0, hb1, hb2, F.post_ext hle hblks⟩

theorem gzrd_skipPostCoh_stack {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {m_clean m m' : Mem} {os os' : OSState} {args : List Val} {rv : Val} {bs : List BlockId}
    (hslot : StackSlotExt bs m_clean m) (hp : GzSkipPre prog gEnv m0 os0 m_clean os args)
    (hpo : FrozenGzSkipPostCoh prog gEnv m0 os0 m os args rv m' os') :
    m.nextBlock ≤ m'.nextBlock ∧
    (∀ b ∈ bs, ∀ blk, m.blocks b = some blk → blk.kind = .stack → m'.blocks b = some blk) ∧
    (∀ b blk, m.blocks b = some blk → blk.kind = .stack →
      ∃ blk', m'.blocks b = some blk' ∧ blk'.kind = .stack) := by
  obtain ⟨gw0, hargs0, hstep0, _⟩ := hp
  obtain ⟨_, _, _, _, _, _, _, _, F⟩ := hpo gw0 hargs0 (hslot.gzReadStepPreCore hstep0)
  have hspp := F.1.2.2.2.2.2.2.2.2.2.2.2.1
  exact ⟨hspp.1, fun x _ blk hbm hk => (hspp.2 x blk hbm hk).1 (fun h => h), fun x blk hbm hk => (hspp.2 x blk hbm hk).2⟩

theorem gzrd_skipPostCoh_drop {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {m_clean m m_after : Mem} {os os' : OSState} {args : List Val} {rv : Val} {bs : List BlockId}
    (hslot : StackSlotExt bs m_clean m)
    (hstk : ∀ x ∈ bs, ∀ b0, m.blocks x = some b0 → b0.kind = .stack → m_after.blocks x = some b0)
    (_hp : GzSkipPre prog gEnv m0 os0 m_clean os args)
    (hpo : FrozenGzSkipPostCoh prog gEnv m0 os0 m os args rv m_after os') :
    FrozenGzSkipPostCoh prog gEnv m0 os0 m_clean os args rv (dropBlks m_after bs) os' := by
  intro gw hargs hst
  have hlib0 := hst.1
  obtain ⟨r, gw', hrv, hr, hinvT, hsk0, hb1, hb2, F⟩ := hpo gw hargs (hslot.gzReadStepPreCore hst)
  have hbid' : gw'.gzBid = gw.gzBid := F.1.2.2.1
  obtain ⟨gblk, hgb, _⟩ := hst.2.1.2.1
  have hgz' : gw'.gzBid ∉ bs := by rw [hbid']; exact hslot.not_mem_of_some hgb
  have hDg : (dropBlks m_after bs).blocks gw'.gzBid = m_after.blocks gw'.gzBid := dropBlks_blocks_not_mem _ _ hgz'
  exact ⟨r, gw', hrv, hr, fun hi => hslot.drop_gzStateInvBase hstk (hinvT (hslot.mono_gzStateInv hi)),
    fun h0 => by rw [readIntField?_congr_block prog.tags hDg]; exact hsk0 h0, hb1, hb2, F.drop hslot hstk hlib0⟩

private theorem gzrd_skip_params_scalar : ∀ q ∈ gzreadTU_fn_gz_skip.params, isScalarPlaceTy q.ty = true :=
  fun q hq => by
    simp only [gzreadTU_fn_gz_skip, List.mem_cons, List.not_mem_nil, or_false] at hq
    subst hq; rfl

/-- `gz_skip` against the coherent post, from a `vcFnSafeSplit` proof of its body. -/
noncomputable def gzrdSkipSpecCohOfVC {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (specs : SafeSpecEnv prog zlibPointerConfig (zlibExt userExt)) (cfgS cfgT : AnnConfig)
    (hvc : vcFnSafeSplit prog zlibPointerConfig specs gzreadTU_fn_gz_skip
      (annotateCStmt cfgS gzreadTU_fn_gz_skip.body) (annotateCStmt cfgT gzreadTU_fn_gz_skip.body)
      (GzSkipPre prog gEnv m0 os0) (FrozenGzSkipPostCoh prog gEnv m0 os0)) :
    FrozenCallSafeSpec prog zlibPointerConfig (zlibExt userExt) gzreadTU_fn_gz_skip
      (GzSkipPre prog gEnv m0 os0) (FrozenGzSkipPostCoh prog gEnv m0 os0) :=
  FrozenCallSafeSpec.of_vcFnSafeSplit_local specs gzreadTU_fn_gz_skip
    (annotateCStmt cfgS gzreadTU_fn_gz_skip.body) (annotateCStmt cfgT gzreadTU_fn_gz_skip.body) _ _
    h.prog_fns_gz_skip (erase_annotateCStmt _ _) (erase_annotateCStmt _ _) gzrd_skip_params_scalar (Or.inl rfl)
    gzrd_skipPostCoh_ext gzrd_skipPre_mono gzrd_skipPostCoh_stack
    (fun hslot hp hpo => gzrd_skipPostCoh_drop hslot (gzrd_skipPostCoh_stack hslot hp hpo).2.1 hp hpo) hvc

/-- Weakening the post of a frozen spec under its precondition. -/
noncomputable def gzrdWeakenPostPre {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {fn : FnDef}
    {Pre : Mem → OSState → List Val → Prop} {P Q : Mem → OSState → List Val → Val → Mem → OSState → Prop}
    (S : FrozenCallSafeSpec prog cfg ext fn Pre P)
    (hw : ∀ m os args rv m' os', Pre m os args → P m os args rv m' os' → Q m os args rv m' os')
    (hstack : ∀ {m_clean m m' : Mem} {os os' : OSState} {args : List Val} {rv : Val} {bs : List BlockId},
      StackSlotExt bs m_clean m → Pre m_clean os args → Q m os args rv m' os' →
      m.nextBlock ≤ m'.nextBlock ∧
      (∀ b ∈ bs, ∀ blk, m.blocks b = some blk → blk.kind = .stack → m'.blocks b = some blk) ∧
      (∀ b blk, m.blocks b = some blk → blk.kind = .stack →
        ∃ blk', m'.blocks b = some blk' ∧ blk'.kind = .stack))
    (hdrop : ∀ {m_clean m m_after : Mem} {os os' : OSState} {args : List Val} {rv : Val} {bs : List BlockId},
      StackSlotExt bs m_clean m → Pre m_clean os args → Q m os args rv m_after os' →
      Q m_clean os args rv (dropBlks m_after bs) os') :
    FrozenCallSafeSpec prog cfg ext fn Pre Q where
  spec := { S.spec with
    post := Q
    post_stack := fun _ h1 h2 h3 h4 h5 hpre hpo => hstack ⟨h1, h2, h3, h4, h5⟩ (S.pre_eq ▸ hpre) hpo
    post_drop := fun _ h1 h2 h3 h4 h5 hpre hpo => hdrop ⟨h1, h2, h3, h4, h5⟩ (S.pre_eq ▸ hpre) hpo
    sound_safe := fun hs hty hp hco hpre hk =>
      S.spec.sound_safe hs hty hp hco hpre
        (fun rv m' os' hpo => hk rv m' os' (hw _ _ _ _ _ _ (S.pre_eq ▸ hpre) (S.post_eq ▸ hpo)))
    sound_term := fun hb hs hty hp hco hpre hk =>
      S.spec.sound_term hb hs hty hp hco hpre
        (fun rv m' os' hpo => hk rv m' os' (hw _ _ _ _ _ _ (S.pre_eq ▸ hpre) (S.post_eq ▸ hpo))) }
  sym_eq := S.sym_eq
  paramTys_eq := S.paramTys_eq
  retTy_eq := S.retTy_eq
  variadic_eq := S.variadic_eq
  pre_eq := S.pre_eq
  post_eq := rfl

theorem gzrd_skipPostFrozen_stack {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {m_clean m m' : Mem} {os os' : OSState} {args : List Val} {rv : Val} {bs : List BlockId}
    (_hslot : StackSlotExt bs m_clean m) (_hp : GzSkipPre prog gEnv m0 os0 m_clean os args)
    (hpo : FrozenGzSkipPost prog gEnv m0 os0 m os args rv m' os') :
    m.nextBlock ≤ m'.nextBlock ∧
    (∀ b ∈ bs, ∀ blk, m.blocks b = some blk → blk.kind = .stack → m'.blocks b = some blk) ∧
    (∀ b blk, m.blocks b = some blk → blk.kind = .stack →
      ∃ blk', m'.blocks b = some blk' ∧ blk'.kind = .stack) := by
  obtain ⟨⟨_, _, _, _, _, _, _, _, _, _, hstep⟩, _⟩ := hpo
  have hspp := hstep.2.2.2.2.2.2.2.2.2.2.2.1
  exact ⟨hspp.1, fun x _ blk hbm hk => (hspp.2 x blk hbm hk).1 (fun h => h), fun x blk hbm hk => (hspp.2 x blk hbm hk).2⟩

theorem gzrd_skipPostFrozen_drop {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {m_clean m m_after : Mem} {os os' : OSState} {args : List Val} {rv : Val} {bs : List BlockId}
    (hslot : StackSlotExt bs m_clean m)
    (hstk : ∀ x ∈ bs, ∀ b0, m.blocks x = some b0 → b0.kind = .stack → m_after.blocks x = some b0)
    (hp : GzSkipPre prog gEnv m0 os0 m_clean os args)
    (hpo : FrozenGzSkipPost prog gEnv m0 os0 m os args rv m_after os') :
    FrozenGzSkipPost prog gEnv m0 os0 m_clean os args rv (dropBlks m_after bs) os' := by
  obtain ⟨gw0, hargs0, hst0, _⟩ := hp
  have hlib0 := hst0.1
  obtain ⟨gblk, hgb, _⟩ := hst0.2.1.2.1
  have hgz0 : gw0.gzBid ∉ bs := hslot.not_mem_of_some hgb
  obtain ⟨⟨gw, r, gw', hargs, hrv, hr, hinvT, hsk0, hb1, hb2, hstep⟩, gwB, gwB', hargsB, F⟩ := hpo
  have hbid : gw.gzBid = gw0.gzBid := by
    have h1 := hargs.symm.trans hargs0; simp only [List.cons.injEq, Val.ptr.injEq, and_true] at h1; exact h1
  have hgz' : gw'.gzBid ∉ bs := by rw [hstep.2.2.1, hbid]; exact hgz0
  have hDg : (dropBlks m_after bs).blocks gw'.gzBid = m_after.blocks gw'.gzBid := dropBlks_blocks_not_mem _ _ hgz'
  exact ⟨⟨gw, r, gw', hargs, hrv, hr, fun hi => hslot.drop_gzStateInvBase hstk (hinvT (hslot.mono_gzStateInv hi)),
    fun h0 => by rw [readIntField?_congr_block prog.tags hDg]; exact hsk0 h0, hb1, hb2, hstep.drop hslot hstk hlib0⟩,
    gwB, gwB', hargsB, F.drop hslot hstk hlib0⟩

/-- The frozen-typed `gz_skip` spec (field `gz_skip` of `FrozenGzreadSpecs`) from the coherent one. -/
noncomputable def gzrdSkipSpecFrozen {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} {userExt : ExtHandler}
    (S : FrozenCallSafeSpec prog zlibPointerConfig (zlibExt userExt) gzreadTU_fn_gz_skip
      (GzSkipPre prog gEnv m0 os0) (FrozenGzSkipPostCoh prog gEnv m0 os0)) :
    FrozenCallSafeSpec prog zlibPointerConfig (zlibExt userExt) gzreadTU_fn_gz_skip
      (GzSkipPre prog gEnv m0 os0) (FrozenGzSkipPost prog gEnv m0 os0) :=
  gzrdWeakenPostPre S (fun _ _ _ _ _ _ hp h => gzr_skipFrozen_of_coh hp h)
    (fun hslot hp hpo => gzrd_skipPostFrozen_stack hslot hp hpo)
    (fun hslot hp hpo => gzrd_skipPostFrozen_drop hslot (gzrd_skipPostFrozen_stack hslot hp hpo).2.1 hp hpo)

/-! ## 5. The strengthened post: `size` unchanged or was `0`, and `ret = -1 → x.have' = 0`
(with `FrozenGzSkipPostCoh`'s `ret = 0 → skip' = 0` this exports `skip ≠ 0 → x.have = 0`) -/

def GzrdSkipSzPost (tags : TypeEnv) (m : Mem) (args : List Val) (ret : Val) (m' : Mem) : Prop :=
  ∀ gz, args = [.ptr gz 0] → GzrdSkipSzOK tags gz m m' ∧
    (∀ r : BitVec 32, ret = .int .i32 r → r.toInt = -1 →
      readNatField? tags m' (.ptr gz 0) "gzFile_s" "have" = some 0)

def FrozenGzSkipPostCohSz (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState)
    (m : Mem) (os : OSState) (args : List Val) (ret : Val) (m' : Mem) (os' : OSState) : Prop :=
  FrozenGzSkipPostCoh prog gEnv m0 os0 m os args ret m' os' ∧ GzrdSkipSzPost prog.tags m args ret m'

theorem gzrd_skipPostSz_of_inv {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {m : Mem} {os : OSState} {gw : GzWitness} {m1 : Mem} {os1 : OSState} {gw1 : GzWitness} {r : BitVec 32}
    (hstep0 : GzReadStepPre prog gEnv m0 os0 m os gw)
    (I : GzrdSkipInv prog gEnv m0 os0 m os gw m1 os1 gw1) (hr : r.toInt = 0 ∨ r.toInt = -1)
    (hsk0 : r.toInt = 0 → readIntField? prog.tags m1 (.ptr gw1.gzBid 0) "gz_state" "skip" = some 0)
    (hh : r.toInt = -1 → readNatField? prog.tags m1 (.ptr gw.gzBid 0) "gzFile_s" "have" = some 0) :
    FrozenGzSkipPostCohSz prog gEnv m0 os0 m os [.ptr gw.gzBid 0] (.int .i32 r) m1 os1 := by
  refine ⟨gzrd_skipPost_of_inv hstep0 I hr hsk0, fun gz hgz => ?_⟩
  simp only [List.cons.injEq, Val.ptr.injEq, and_true] at hgz
  subst hgz
  exact ⟨I.2.2.2.2.2, fun r' hr' h1 => by cases hr'; exact hh h1⟩

theorem gzrd_skipPostSz_ext {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {m m1 m2 : Mem} {os os' : OSState} {args : List Val} {rv : Val}
    (hle : m1.nextBlock ≤ m2.nextBlock) (hblks : ∀ b, m2.blocks b = m1.blocks b)
    (hpo : FrozenGzSkipPostCohSz prog gEnv m0 os0 m os args rv m1 os') :
    FrozenGzSkipPostCohSz prog gEnv m0 os0 m os args rv m2 os' := by
  refine ⟨gzrd_skipPostCoh_ext hle hblks hpo.1, fun gz hgz => ?_⟩
  obtain ⟨a, b⟩ := hpo.2 gz hgz
  refine ⟨?_, fun r hr h1 => (readNatField?_congr_block _ (hblks _)).trans (b r hr h1)⟩
  rcases a with e | z
  · exact Or.inl ((readNatField?_congr_block _ (hblks _)).trans e)
  · exact Or.inr z

theorem gzrd_skipPostSz_drop {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {m_clean m m_after : Mem} {os os' : OSState} {args : List Val} {rv : Val} {bs : List BlockId}
    (hslot : StackSlotExt bs m_clean m)
    (hstk : ∀ x ∈ bs, ∀ b0, m.blocks x = some b0 → b0.kind = .stack → m_after.blocks x = some b0)
    (hp : GzSkipPre prog gEnv m0 os0 m_clean os args)
    (hpo : FrozenGzSkipPostCohSz prog gEnv m0 os0 m os args rv m_after os') :
    FrozenGzSkipPostCohSz prog gEnv m0 os0 m_clean os args rv (dropBlks m_after bs) os' := by
  refine ⟨gzrd_skipPostCoh_drop hslot hstk hp hpo.1, fun gz hgz => ?_⟩
  obtain ⟨gw0, hargs0, hst0, _⟩ := hp
  have e0 : gz = gw0.gzBid := by
    rw [hargs0] at hgz; simp only [List.cons.injEq, Val.ptr.injEq, and_true] at hgz; exact hgz.symm
  subst e0
  obtain ⟨gblk, hgb, _⟩ := hst0.2.1.2.1
  have hnb : gw0.gzBid ∉ bs := hslot.not_mem_of_some hgb
  have hag : m.blocks gw0.gzBid = m_clean.blocks gw0.gzBid := hslot.agree _ hnb
  have hdr : (dropBlks m_after bs).blocks gw0.gzBid = m_after.blocks gw0.gzBid := dropBlks_blocks_not_mem _ _ hnb
  obtain ⟨a, b⟩ := hpo.2 _ hgz
  refine ⟨?_, fun r hr h1 => (readNatField?_congr_block _ hdr).trans (b r hr h1)⟩
  rcases a with e | z
  · exact Or.inl (by rw [readNatField?_congr_block _ hdr, e, readNatField?_congr_block _ hag])
  · exact Or.inr (by rw [← readNatField?_congr_block _ hag]; exact z)

/-- `gz_skip` against the strengthened post, from a `vcFnSafeSplit` proof of its body. -/
noncomputable def gzrdSkipSpecSzOfVC {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (specs : SafeSpecEnv prog zlibPointerConfig (zlibExt userExt)) (cfgS cfgT : AnnConfig)
    (hvc : vcFnSafeSplit prog zlibPointerConfig specs gzreadTU_fn_gz_skip
      (annotateCStmt cfgS gzreadTU_fn_gz_skip.body) (annotateCStmt cfgT gzreadTU_fn_gz_skip.body)
      (GzSkipPre prog gEnv m0 os0) (FrozenGzSkipPostCohSz prog gEnv m0 os0)) :
    FrozenCallSafeSpec prog zlibPointerConfig (zlibExt userExt) gzreadTU_fn_gz_skip
      (GzSkipPre prog gEnv m0 os0) (FrozenGzSkipPostCohSz prog gEnv m0 os0) :=
  FrozenCallSafeSpec.of_vcFnSafeSplit_local specs gzreadTU_fn_gz_skip
    (annotateCStmt cfgS gzreadTU_fn_gz_skip.body) (annotateCStmt cfgT gzreadTU_fn_gz_skip.body) _ _
    h.prog_fns_gz_skip (erase_annotateCStmt _ _) (erase_annotateCStmt _ _) gzrd_skip_params_scalar (Or.inl rfl)
    gzrd_skipPostSz_ext gzrd_skipPre_mono (fun hslot hp hpo => gzrd_skipPostCoh_stack hslot hp hpo.1)
    (fun hslot hp hpo => gzrd_skipPostSz_drop hslot (gzrd_skipPostCoh_stack hslot hp hpo.1).2.1 hp hpo) hvc

/-- The coherent `gz_skip` spec from the strengthened one. -/
noncomputable def gzrdSkipCohOfSz {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} {userExt : ExtHandler}
    (S : FrozenCallSafeSpec prog zlibPointerConfig (zlibExt userExt) gzreadTU_fn_gz_skip
      (GzSkipPre prog gEnv m0 os0) (FrozenGzSkipPostCohSz prog gEnv m0 os0)) :
    FrozenCallSafeSpec prog zlibPointerConfig (zlibExt userExt) gzreadTU_fn_gz_skip
      (GzSkipPre prog gEnv m0 os0) (FrozenGzSkipPostCoh prog gEnv m0 os0) :=
  gzrdWeakenPostPre S (fun _ _ _ _ _ _ _ h => h.1) (fun hslot hp hpo => gzrd_skipPostCoh_stack hslot hp hpo)
    (fun hslot hp hpo => gzrd_skipPostCoh_drop hslot (gzrd_skipPostCoh_stack hslot hp hpo).2.1 hp hpo)

end Zlib.Proof.GzreadRd
