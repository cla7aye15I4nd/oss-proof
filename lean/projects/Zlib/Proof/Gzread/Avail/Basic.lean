import Zlib.Proof.Gzread.Load.Basic

/-! # `gz_load` / `gz_avail` Strengthened Preconditions (`Zlib.Proof.GzreadAvail`)

Findings against the frozen `GzLoadPre` / `GzAvailPre` (`Zlib/Proof/FrozenSpecs.lean`), checked
against `Zlib/Code/gzread.c.lean` (`gz_load`, `gz_avail`) and `GzStateInvBase` (`Zlib/Proof/Invariant.lean`):

(All five findings below have been folded into the frozen predicates.)

1. `x.have` position overflow.  `GzLoadPre` already forces `hb = gw.gzBid → hoff = 0`, i.e. the only
   admissible in-`gz_state` out-parameter is `&state->x.have` (offset 0 of `gzFile_s x`, which is the
   first member of `gz_state`; `&strm->avail_in` at offset `136 + 8` is excluded by this clause, and
   the patched `gz_avail` passes the stack local `&got` anyway).  So "points at `x.have`" is exactly
   `hb = gw.gzBid`.  In that case `gz_load` stores `*have = 0` and then `*have += ret` for arbitrary
   `read` results `ret ≤ len - *have`, so `GzStateInvCore` in the post needs
   `0 ≤ xPos + have'` and `xPos + have' ≤ 2^63` for every `have' ≤ len`, i.e.
   `0 ≤ xPos ∧ xPos + len ≤ 2^63`.  `GzStateInvBase` only gives `0 ≤ xPos + xHave` (old `xHave`,
   which is overwritten) and `xPos + xHave ≤ 2^63`; e.g. `xPos = 2^63 - 1`, `xHave = 0`, `len = 2`
   breaks the post.  (`gz_fetch` calls with `x.have = 0` and `len = 2 * size` after `gz_room`-style
   clamping, so the real caller satisfies the clause.)

2. `eof` / `again` coupling.  `GzStateInvBase` (mode `GZ_READ`) requires
   `eof ≠ 0 → again = 0 ∨ avail_in = 0`.  `gz_load` leaves `eof` untouched on a blocked read
   (`read` returns `-1`, `errno ∈ {EAGAIN, EWOULDBLOCK}`, which `ReadPost` permits) but sets
   `again = 1`; with `eof ≠ 0` and `avail_in ≠ 0` at entry the post invariant fails.  Real callers:
   `gz_avail` only calls when `eof == 0`; `gz_fetch` (`how == COPY`) has `avail_in == 0` by the
   invariant clause `how = 1 → avail_in = 0`.

3. `gz_avail` and `how == COPY`.  `gz_avail` performs `strm->avail_in += got`; when `how = 1`
   (`COPY`) the invariant clause `how = 1 → avail_in = 0` breaks as soon as `got > 0`.  `GzAvailPre`
   does not exclude `how = 1`.  Real callers (`gz_look`: `how == LOOK`, `gz_decomp`: `how == GZIP`)
   satisfy `how ≠ 1`.  Everything else `GzLoadPreStrong` needs at the `gz_avail` call site follows from
   `GzAvailPre` (`&got` is a fresh stack slot, so clause 1 is vacuous; clause 2 holds via `eof == 0`).
   The same `how ≠ 1` fact must then be carried by the frozen `GzLookPre` / `GzDecompPre` callers.

4. `gz_avail` vs. the frozen `gz_load` post.  `GzAvailPost` asserts `gzFile_s.{have,next,pos}`
   unchanged, but `FrozenGzLoadPost` lets `gz_load` write anywhere in `gw.gzBid`; and after
   `avail_in += got` the clause `eof ≠ 0 → again = 0 ∨ avail_in = 0` needs `again' = 0`, which the
   frozen post does not expose.  See `GzLoadPostExtra`.

5. `gz_fetch` (`COPY`) call site.  Clause 1 is established there only through `gz_room`, but the
   frozen `GzRoomPost` gives just `r ≤ max`; it additionally needs
   `0 < xPos → r = 0 ∨ xPos + r ≤ 2^63 - 1` (true for the code), plus `0 ≤ xPos` from `x.have = 0`.
-/

namespace Zlib.Proof

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Gzread Zlib.Proof.GzlibCore

set_option maxRecDepth 200000

/-! ## 1. Strengthened predicates

The clauses formerly defined here (`GzLoadExtra`, `GzLoadPostExtra`, `GzAvailExtra`, and the
`*Strong` wrappers) are now part of the frozen `GzLoadPre`, `FrozenGzLoadPost` (with
`GzLoadPostExtra`), and `GzAvailPre` in `Zlib.Proof.FrozenSpecs`. -/

abbrev GzLoadPreStrong := @GzLoadPre
abbrev FrozenGzLoadPostStrong := @FrozenGzLoadPost
abbrev GzAvailPreStrong := @GzAvailPre

/-- Clause (1) yields exactly the `GzStateInvCore` (`tightPos = false`) position bounds for any
stored count `have' ≤ len`. -/
theorem gzLoadExtra_pos_bounds {xPos : Int} {len have' : Nat}
    (h : 0 ≤ xPos ∧ xPos + (len : Int) ≤ 2 ^ 63) (hle : have' ≤ len) :
    0 ≤ xPos + (have' : Int) ∧ xPos + (have' : Int) ≤ 2 ^ 63 := by omega

/-! ## 2. Standalone `gz_load` loop arithmetic (kept out of the VC context) -/

/-- `max = ((unsigned)-1 >> 2) + 1 = 2^30`. -/
theorem gz_load_max_val : (BitVec.ofInt 32 (-1)) >>> 2 + 1 = BitVec.ofNat 32 (2 ^ 30) := by decide

/-- `get = len - *have` does not wrap while `*have ≤ len`. -/
theorem gz_load_get_toNat {len hv : BitVec 32} (h : hv.toNat ≤ len.toNat) :
    (len - hv).toNat = len.toNat - hv.toNat := BitVec.toNat_sub_of_le h

/-- `get` after `if (get > max) get = max;` -/
theorem gz_load_clamp_toNat {g : BitVec 32} :
    (if 2 ^ 30 < g.toNat then BitVec.ofNat 32 (2 ^ 30) else g).toNat = min g.toNat (2 ^ 30) := by
  split
  · rename_i h; simp only [BitVec.toNat_ofNat]; omega
  · rename_i h; omega

/-- Zero extension of `get` to the `size_t` argument of `read`. -/
theorem gz_load_cnt_toNat (g : BitVec 32) : (BitVec.ofNat 64 g.toNat).toNat = g.toNat := by
  have := g.isLt; rw [BitVec.toNat_ofNat]; omega

/-- `(int)read(...)` for a successful read of `k ≤ 2^30` bytes. -/
theorem gz_load_ret_cast_toInt {k : Nat} (hk : k ≤ 2 ^ 30) :
    (BitVec.ofInt 32 (BitVec.ofNat 64 k).toInt).toInt = (k : Int) := by
  have h64 : (BitVec.ofNat 64 k).toInt = (k : Int) := by
    rw [BitVec.toInt_eq_toNat_bmod, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    exact Int.bmod_eq_of_le (by omega) (by omega)
  rw [h64, BitVec.toInt_ofInt]; exact Int.bmod_eq_of_le (by omega) (by omega)

/-- `(unsigned)ret` for `0 ≤ ret = k ≤ 2^30`. -/
theorem gz_load_ret_u32_toNat {k : Nat} (hk : k ≤ 2 ^ 30) :
    (BitVec.ofInt 32 (BitVec.ofInt 32 (BitVec.ofNat 64 k).toInt).toInt).toNat = k := by
  rw [gz_load_ret_cast_toInt hk, BitVec.toNat_ofInt]; omega

/-- `(int)read(...)` for a failed read (`-1`). -/
theorem gz_load_ret_neg_cast : (BitVec.ofInt 32 (BitVec.ofInt 64 (-1)).toInt).toInt = -1 := by decide

/-- `*have += (unsigned)ret` does not wrap, and the loop measure `len - *have` strictly drops. -/
theorem gz_load_have_add {hv len : BitVec 32} {k : Nat} (h : hv.toNat + k ≤ len.toNat) :
    (hv + BitVec.ofNat 32 k).toNat = hv.toNat + k := by
  have := len.isLt; rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega

theorem gz_load_meas_lt {hv len : Nat} {k : Nat} (hk : 0 < k) (h : hv + k ≤ len) :
    len - (hv + k) < len - hv := by omega

/-- One loop iteration: `k ≤ min (len - have) 2^30` keeps `have + k ≤ len`. -/
theorem gz_load_step_le {hv len k : Nat} (hle : hv ≤ len) (hk : k ≤ min (len - hv) (2 ^ 30)) :
    hv + k ≤ len ∧ k ≤ 2 ^ 30 := by omega

/-! ## 2. `strm.msg` does not alias the `strerror` buffer at `gz_load` entry

`GzReadStepPreCore` carries `GzStrmMsgSafe` (see `Zlib.Proof.Invariant`); for a `GZ_READ` handle
with `size > 0` (both part of `GzLoadPre`) it is exactly the unconditional `StrmMsgSafe` used by the
`gz_load` error-path proof, so `GzLoadErrAliasObl` is vacuous. -/

/-- From any `GZ_READ` step precondition with `size > 0`: `state->strm.msg` is not the current
`strerror` buffer. -/
theorem GzReadStepPreCore.strmMsgSafe {tP : Bool} {prog : Prog} {gEnv : Env} {m0 m : Mem} {os0 os : OSState}
    {gw : GzWitness} (hpre : GzReadStepPreCore tP prog gEnv m0 os0 m os gw) {sz : Nat}
    (hsz : readNatField? prog.tags m (.ptr gw.gzBid 0) "gz_state" "size" = some sz) (hpos : 0 < sz) :
    ∀ old, os.strerrorBlk = some old → ∀ mb,
      readField? prog.tags m (.ptr gw.gzBid 136) "z_stream_s" "msg" = some (.ptr mb 0) → mb ≠ old :=
  hpre.2.2.2.2.2 sz hsz hpos hpre.2.2.1

/-- At `gz_load` entry (`GzLoadPre`), `StrmMsgSafe prog.tags m os gw.gzBid` holds. -/
theorem GzLoadPre.strmMsgSafe {prog : Prog} {gEnv : Env} {m0 m : Mem} {os0 os : OSState} {gz : BlockId}
    {bufPtr havePtr : Val} {len : BitVec 32}
    (hpre : GzLoadPre prog gEnv m0 os0 m os [.ptr gz 0, bufPtr, .int .u32 len, havePtr]) :
    ∀ old, os.strerrorBlk = some old → ∀ mb,
      readField? prog.tags m (.ptr gz 136) "z_stream_s" "msg" = some (.ptr mb 0) → mb ≠ old := by
  obtain ⟨gw, _, _, _, _, _, hargs, hstep, hrest⟩ := hpre
  obtain ⟨sz, hsz, hpos⟩ := hrest.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  injection hargs with h1 _
  injection h1 with h2 _
  subst h2
  exact hstep.strmMsgSafe hsz hpos

end Zlib.Proof
