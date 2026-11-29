import Zlib.Proof.GzwriteZeroPreds
import Zlib.Proof.GzwriteCompSpecC
import Zlib.Proof.GzwriteWrUniq
import Zlib.Proof.GzlibSeekBase

/-! # `gzwrite.c` above `gz_comp`: audit, corrected interfaces, bundle (`Zlib.Proof.GzwriteWrBase`)

## Call graph (patched source `Zlib/Gzwrite.lean`; `gz_error` is `gzlib.c`)

```
gzwrite   (233) -> gz_error(Z_OK|Z_DATA_ERROR) -> gz_write
gzfwrite  (256) -> gz_error(Z_OK|Z_STREAM_ERROR) -> gz_write
gzputc    (281) -> gz_error(Z_OK) -> [skip] gz_zero -> fast path `state->in[have] = c` | gz_write(state, buf, 1)
gzputs    (320) -> gz_error(Z_OK|Z_STREAM_ERROR) -> strlen -> gz_write
gzprintf  (421) -> gzvprintf (361) -> gz_error(Z_OK) -> [size==0] gz_init -> [skip] gz_zero -> gz_vacate
                   -> vsnprintf -> gz_error(Z_DATA_ERROR) -> gz_vacate -> gz_error(Z_BUF_ERROR)
gzflush   (435) -> gz_error(Z_OK) -> [skip] gz_zero -> gz_comp(state, flush)
gzsetparams(459)-> gz_error(Z_OK) -> [skip] gz_zero -> [size && avail_in] gz_comp(Z_BLOCK) -> deflateParams
gzclose_w (492) -> [skip] gz_zero -> gz_comp(Z_FINISH) -> [size] deflateEnd, free(out), free(in)
                   -> gz_error(Z_OK) -> free(path) -> close -> free(state)
gz_write  (165) -> [size==0] gz_init -> [skip] gz_zero -> gz_error(Z_DATA_ERROR "position overflow")
                   -> small: loop { memcpy(state->in + have, buf, copy); gz_comp(Z_NO_FLUSH) }
                   -> large: [avail_in] gz_comp(Z_NO_FLUSH); next_in = buf; loop { avail_in = n; gz_comp(Z_NO_FLUSH) }
gz_vacate (344) -> gz_comp(Z_NO_FLUSH) -> memmove
gz_zero   (131) -> [size==0] gz_init -> [avail_in] gz_comp -> loop { memset; gz_comp }
```
Note: the patched `gz_write` is NOT the upstream one quoted in the task brief: it tests `state->skip` and calls
`gz_zero(state)` (one argument), checks `GZ_OFF_MAX - x.pos` before copying ("position overflow"), updates `x.pos`
by the bytes actually consumed, and returns `put - len` on a non-blocking stall.

## Frozen interfaces used (`FrozenSpecs.lean` §3.7)
* `gz_init`  : `GzInitPre` (= `GzWriteStepPre` + `size = 0`) / `FrozenGzInitPost`.
* `gz_comp`  : `GzCompPre` (`GzWriteStepPreCore false`, `0 ≤ flush ≤ 5`, `size = 0` or readable `next_in`
  disjoint from the library blocks other than `in`) / `FrozenGzCompPost`; coherent `GzCompPostC` (lower layer).
* `gz_zero`  : `GzZeroPre` (= `GzWriteStepPre`) / `FrozenGzZeroPost`.
* `gz_write` : `GzWritePre` (`GzWriteStepPre`, `len = 0 ∨ Readable buf len`, `buf` disjoint from owned/errno/strerror)
  / `FrozenGzWritePost`.
* `gz_vacate`: `GzVacatePre` / `FrozenGzVacatePost`;  `gzvprintf`: `GzVprintfPre` / `FrozenGzVprintfPost`;
  `gzclose_w`: `GzCloseWPre` (= `GzCloseRPre`: `ZlibInv ∧ GzReady`) / `FrozenGzCloseWPost`.
* `deflateParams`: `DeflateParamsPre` / `FrozenDeflateParamsPost`;  `deflateEnd`: `DeflateEndPre` / `FrozenDeflateEndPost`.
* public: `gzwrite_contract` … `gzclose_w_contract` (fields `*_safe` of `FrozenGzwriteSpecs`).

## Findings (W1 …)
W1. Incoherent posts `FrozenGzInitPost`, `FrozenGzZeroPost`, `FrozenGzWritePost`, `FrozenGzVacatePost`: the pre-witness
  `gw` of `∃ gw gw', args = [.ptr gw.gzBid 0, …] ∧ FrozenGzWriteStepPost m os gw m' os' gw'` is constrained only by
  `gzBid`, so its `ownedList` is arbitrary and the frame `FramePreserved m m' (gw.ownedList ∪ …)` / the effect bound
  `TouchesBlock mr b ∨ mb b → b ∈ gw.ownedList ∨ …` say nothing about user blocks.  A caller can therefore not derive
  (a) that the user buffer of `gz_write` is unchanged/readable after `gz_init` / `gz_zero`, (b) the frame and the
  `OSLocalEffect` bound of any public `ContractSafe` post (every public write function calls one of them).  Fix: the
  coherent forms `GzInitPostC`, `GzZeroPostC`, `GzWritePostC`, `GzVacatePostC` below (for every pre-witness of the
  call, a frozen step from that witness); each implies its frozen post (`…PostC.toFrozen`).  The lower layer proves
  `gz_init` / `gz_zero` only against the frozen posts (`gzInitSpecF`, `gzZeroSpec`); its `gz_zero` proof consumes the
  incoherent `gz_init` post (`GzwZeroBodyHyp`, witness `gwE` existential), so `GzZeroPostC` needs `GzInitPostC` first.
W2. `GzCompPostC` coherence is guarded by `0 < size` on entry.  `gzflush` (`gz_comp(state, flush)` right after the
  optional `gz_zero`, line 455) and `gzclose_w` (line 509) call `gz_comp` on a handle with `size = 0` (a file opened for
  writing and flushed/closed before any write: the common case), where `gz_comp` runs `gz_init`.  Neither function can
  obtain the frame/effect bound for that path.  Fix: `GzCompPostC2` (adds the coherent step for `size = 0`).
W3. (= lower-layer audit item 2, still open in `Invariant.lean:3165-3166`) `GzStateInvBase` write branch allows
  `o + availIn ≤ 2 * size` (`next_in = in + o`).  `gz_write`'s small path (lines 189-195) computes
  `have = next_in + avail_in - in`, `copy = state->size - have` (unsigned): for `size < have ≤ 2*size` the
  subtraction wraps, `copy := len`, and `memcpy(state->in + have, buf, len)` writes `[have, have + len)` with
  `have + len` up to `3*size - 1 > 2*size = sizeof(in)`.  So `gz_write` is NOT provable from the frozen `GzWritePre`.
  Fix (global): `o + availIn ≤ size` in the `checkWriteIn` clause (true at every public boundary: `gzputc` checks
  `have < size`; `gzvprintf` undoes `avail_in += len` when the second `gz_vacate` returns 1).  Locally: `gz_write` is
  proved against `GzWritePreT` (`GzWritePre` + `GzwwTight`, below); the public callers of `gz_write` (`gzwrite`,
  `gzfwrite`, `gzputs`, `gzputc` slow path) can only supply `GzwwTight` once the invariant is tightened.
  (`gzputc`'s fast path itself is safe under the frozen invariant: it writes `in[have]` only for `have < size`.)
W4. `GzZeroPost` has no `r = 0 → avail_in = 0`; with W3 fixed globally it is not needed (the tight clause is carried by
  `GzWriteStepPost`).  Without the global fix, `gz_write` after `gz_zero` needs `GzwwTight` in the post:
  `GzZeroPostC` therefore also states `r = 0 → avail_in = 0` (true: the last `gz_comp(Z_NO_FLUSH)` drained).
W5. `gzflush` contract vs `zlib.h`: zlib.h says "The parameter flush is as in the deflate() function"; the code rejects
  `flush ∉ [0, Z_FINISH]`, i.e. `Z_BLOCK` (5) and `Z_TREES` (6), with `Z_STREAM_ERROR` (line 449).  The contract
  (`requires gz_ready(file)`, `ensures view' == view`) does not restrict `flush`, so it is NOT stricter than the
  documentation; the deviation is functional only.  Termination of `gz_comp` for `flush ∈ {1,2,3}` is the open
  lower-layer audit item 18.
W6. `gzsetparams`: `level` / `strategy` are not validated before `state->level = level` (lines 487-488) and the return of
  `deflateParams` is ignored.  Safe: `GzStateInvBase` puts no range constraint on `level`/`strategy`, and the next
  `deflateInit2` (in `gz_init`) rejects bad values (`gz_init` returns -1).  `DeflateParamsPre` needs
  `availIn = 0 ∨ Readable next_in` and `next_in`/`next_out` in different blocks: provided by the write invariant
  (`in ≠ out`).  No predicate change.
W7. `GzWritePre` separation: the public contracts give `disjoint_owned(buf)` (all library-owned blocks) and
  `gz_to_contractSafe` gives `buf` disjoint from `errno`/`strerror`; together these are exactly the `DisjointFrom`
  clause of `GzWritePre`.  `GzCompPre`'s input clause admits `next_in` in the user's buffer (it only excludes
  gz/path/msg/errno/strerror/out/stream blocks, not "must be `state->in`"), so the large-write branch
  (`state->strm.next_in = buf`) needs no change.  Readability for the `k`-th chunk comes from `Readable m buf len`
  plus the frame of `gz_comp` (the user block is not owned), which needs W1's coherent posts.
W8. `gzprintf` / `gzvprintf`: `%n` is rejected by the libc model (`SafeFmtString`, docs/SAFETY.md §TCB line 49);
  the variadic arguments are never dereferenced by the model, so `forall(a in vaArgs, disjoint_owned(a))` is unused
  (as lower-layer audit item 5).  `next[state->size - 1] = 0` with `next = in + have`, `have ≤ size` (from
  `GzVacatePost` r = 0) stays inside the `2*size` block.  No change for safety.
W9. `FrozenGzCloseWPost`: `∀ b, alloced b → False` is correct only because every block `gz_comp`'s internal
  `gz_init` allocates is freed before return; it needs W2's coherent `gz_comp` step for `size = 0` to be derivable.

## Contents
Corrected predicates (`GzInitPostC`, `GzZeroPostC`, `GzCompPostC2`, `GzWritePostC`, `GzVacatePostC`, `GzwwTight`,
`GzWritePreT`), their relation to the frozen ones, and the bundle `frozenGzwriteSpecs`. -/

namespace Zlib.Proof.GzwriteWr
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Gzwrite Zlib.Proof Zlib.Proof.GzlibCore

/-- W1: coherent `gz_init` post. -/
def GzInitPostC (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState)
    (m : Mem) (os : OSState) (args : List Val) (ret : Val) (m' : Mem) (os' : OSState) : Prop :=
  FrozenGzInitPost prog gEnv m0 os0 m os args ret m' os' ∧
  ∀ gw : GzWitness, args = [.ptr gw.gzBid 0] → GzWriteStepPre prog gEnv m0 os0 m os gw →
    ∃ gw', gw'.gzBid = gw.gzBid ∧ FrozenGzWriteStepPost prog gEnv m0 os0 m os gw m' os' gw'

/-- W1 + W4: coherent `gz_zero` post (with `avail_in = 0` on success). -/
def GzZeroPostC (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState)
    (m : Mem) (os : OSState) (args : List Val) (ret : Val) (m' : Mem) (os' : OSState) : Prop :=
  FrozenGzZeroPost prog gEnv m0 os0 m os args ret m' os' ∧
  ∀ gw : GzWitness, args = [.ptr gw.gzBid 0] → GzWriteStepPre prog gEnv m0 os0 m os gw →
    ∃ gw', gw'.gzBid = gw.gzBid ∧ FrozenGzWriteStepPost prog gEnv m0 os0 m os gw m' os' gw' ∧
      (ret = .int .i32 0 → readNatField? prog.tags m' (.ptr gw.gzBid 136) "z_stream_s" "avail_in" = some 0)

/-- W2: `GzCompPostC` plus the coherent step when `gz_comp` itself runs `gz_init` (`size = 0` on entry). -/
def GzCompPostC2 (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState)
    (m : Mem) (os : OSState) (args : List Val) (ret : Val) (m' : Mem) (os' : OSState) : Prop :=
  GzCompPostC prog gEnv m0 os0 m os args ret m' os' ∧
  ∀ (gw : GzWitness) (flush : BitVec 32), args = [.ptr gw.gzBid 0, .int .i32 flush] →
    GzWriteStepPreCore false prog gEnv m0 os0 m os gw →
    readNatField? prog.tags m (.ptr gw.gzBid 0) "gz_state" "size" = some 0 →
    ∃ gw', gw'.gzBid = gw.gzBid ∧ FrozenGzWriteStepPostCore false prog gEnv m0 os0 m os gw m' os' gw'

/-- W1: coherent `gz_write` post. -/
def GzWritePostC (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState)
    (m : Mem) (os : OSState) (args : List Val) (ret : Val) (m' : Mem) (os' : OSState) : Prop :=
  FrozenGzWritePost prog gEnv m0 os0 m os args ret m' os' ∧
  ∀ (gw : GzWitness) bufPtr (len : BitVec 64), args = [.ptr gw.gzBid 0, bufPtr, .int .u64 len] →
    GzWriteStepPre prog gEnv m0 os0 m os gw →
    ∃ gw', gw'.gzBid = gw.gzBid ∧ FrozenGzWriteStepPost prog gEnv m0 os0 m os gw m' os' gw' ∧
      (GzWriteRest prog.tags m gw.gzBid → GzWriteRest prog.tags m' gw.gzBid)

/-- W1: coherent `gz_vacate` post. -/
def GzVacatePostC (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState)
    (m : Mem) (os : OSState) (args : List Val) (ret : Val) (m' : Mem) (os' : OSState) : Prop :=
  FrozenGzVacatePost prog gEnv m0 os0 m os args ret m' os' ∧
  ∀ gw : GzWitness, args = [.ptr gw.gzBid 0] → GzWriteStepPre prog gEnv m0 os0 m os gw →
    ∃ gw', gw'.gzBid = gw.gzBid ∧ FrozenGzWriteStepPost prog gEnv m0 os0 m os gw m' os' gw'

/-- W3: the tight input-buffer clause `next_in + avail_in ≤ in + size` (empty input: no constraint, the code resets
`next_in = in` first). -/
def GzwwTight (tags : TypeEnv) (m : Mem) (gz : BlockId) : Prop :=
  ∀ sz, readNatField? tags m (.ptr gz 0) "gz_state" "size" = some sz → 0 < sz →
    ∃ nextIn availIn,
      readField? tags m (.ptr gz 136) "z_stream_s" "next_in" = some nextIn ∧
      readNatField? tags m (.ptr gz 136) "z_stream_s" "avail_in" = some availIn ∧
      (availIn = 0 ∨ ∃ (ib : BlockId) (o : Nat), nextIn = .ptr ib (Int64.ofNat o) ∧ o + availIn ≤ sz)

/-- W3: `gz_write` pre with the tight clause. -/
def GzWritePreT (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState)
    (m : Mem) (os : OSState) (args : List Val) : Prop :=
  GzWritePre prog gEnv m0 os0 m os args ∧ ∀ gz, args.head? = some (.ptr gz 0) → GzwwTight prog.tags m gz

/-! ## Relations to the frozen predicates -/

theorem GzInitPostC.toFrozen {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {m : Mem} {os : OSState} {args : List Val} {ret : Val} {m' : Mem} {os' : OSState}
    (h : GzInitPostC prog gEnv m0 os0 m os args ret m' os') : FrozenGzInitPost prog gEnv m0 os0 m os args ret m' os' :=
  h.1

theorem GzZeroPostC.toFrozen {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {m : Mem} {os : OSState} {args : List Val} {ret : Val} {m' : Mem} {os' : OSState}
    (h : GzZeroPostC prog gEnv m0 os0 m os args ret m' os') : FrozenGzZeroPost prog gEnv m0 os0 m os args ret m' os' :=
  h.1

theorem GzCompPostC2.toC {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {m : Mem} {os : OSState} {args : List Val} {ret : Val} {m' : Mem} {os' : OSState}
    (h : GzCompPostC2 prog gEnv m0 os0 m os args ret m' os') : GzCompPostC prog gEnv m0 os0 m os args ret m' os' :=
  h.1

theorem GzCompPostC2.toFrozen {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {m : Mem} {os : OSState} {args : List Val} {ret : Val} {m' : Mem} {os' : OSState}
    (h : GzCompPostC2 prog gEnv m0 os0 m os args ret m' os') : FrozenGzCompPost prog gEnv m0 os0 m os args ret m' os' :=
  h.1.1.1

theorem GzWritePostC.toFrozen {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {m : Mem} {os : OSState} {args : List Val} {ret : Val} {m' : Mem} {os' : OSState}
    (h : GzWritePostC prog gEnv m0 os0 m os args ret m' os') : FrozenGzWritePost prog gEnv m0 os0 m os args ret m' os' :=
  h.1

theorem GzVacatePostC.toFrozen {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {m : Mem} {os : OSState} {args : List Val} {ret : Val} {m' : Mem} {os' : OSState}
    (h : GzVacatePostC prog gEnv m0 os0 m os args ret m' os') : FrozenGzVacatePost prog gEnv m0 os0 m os args ret m' os' :=
  h.1

theorem GzWritePreT.toFrozen {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {m : Mem} {os : OSState} {args : List Val}
    (h : GzWritePreT prog gEnv m0 os0 m os args) : GzWritePre prog gEnv m0 os0 m os args :=
  h.1

/-- The tight clause implies the frozen (`2 * size`) one's bound (sanity check of W3's direction). -/
theorem gzww_tight_le_two {sz o a : Nat} (h : o + a ≤ sz) : o + a ≤ 2 * sz := by omega

/-- A coherent step for the pre-witness, pushed into the frozen post's existential. -/
theorem gzww_coh_toFrozenStep {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {m : Mem} {os : OSState} {args : List Val} {m' : Mem} {os' : OSState} {gw : GzWitness}
    (hargs : args = [.ptr gw.gzBid 0])
    (hc : ∃ gw', gw'.gzBid = gw.gzBid ∧ FrozenGzWriteStepPost prog gEnv m0 os0 m os gw m' os' gw') :
    ∃ gw gw' : GzWitness, args = [.ptr gw.gzBid 0] ∧ FrozenGzWriteStepPost prog gEnv m0 os0 m os gw m' os' gw' :=
  let ⟨gw', _, hs⟩ := hc; ⟨gw, gw', hargs, hs⟩

/-! ## The bundle -/

/-- `FrozenGzwriteSpecs` from the lower layer (`I`, `Z`, `CF`) and the remaining obligations, each a named
hypothesis: the eight public `ContractSafe` theorems and the four internal fields above the lower layer. -/
def frozenGzwriteSpecs {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} {userWrite : BlockSet}
    (_h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (I : FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) gzwriteTU_fn_gz_init
      (GzInitPre prog gEnv m0 os0) (FrozenGzInitPost prog gEnv m0 os0))
    (Z : FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) gzwriteTU_fn_gz_zero
      (GzZeroPre prog gEnv m0 os0) (FrozenGzZeroPost prog gEnv m0 os0))
    (CF : FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) gzwriteTU_fn_gz_comp
      (GzCompPre prog gEnv m0 os0) (FrozenGzCompPost prog gEnv m0 os0))
    (hW : FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) gzwriteTU_fn_gz_write
      (GzWritePre prog gEnv m0 os0) (FrozenGzWritePost prog gEnv m0 os0))
    (hV : FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) gzwriteTU_fn_gz_vacate
      (GzVacatePre prog gEnv m0 os0) (FrozenGzVacatePost prog gEnv m0 os0))
    (hVP : FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) gzwriteTU_fn_gzvprintf
      (GzVprintfPre prog gEnv m0 os0) (FrozenGzVprintfPost prog gEnv m0 os0))
    (hCW : FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) gzwriteTU_fn_gzclose_w
      (GzCloseWPre prog gEnv m0 os0) (FrozenGzCloseWPost prog gEnv m0 os0))
    (hgzwrite : ContractSafe prog gEnv (zlibExt userExt) (ZlibInv prog gEnv m0 os0) userWrite gzwrite_contract)
    (hgzfwrite : ContractSafe prog gEnv (zlibExt userExt) (ZlibInv prog gEnv m0 os0) userWrite gzfwrite_contract)
    (hgzputc : ContractSafe prog gEnv (zlibExt userExt) (ZlibInv prog gEnv m0 os0) userWrite gzputc_contract)
    (hgzputs : ContractSafe prog gEnv (zlibExt userExt) (ZlibInv prog gEnv m0 os0) userWrite gzputs_contract)
    (hgzprintf : ContractSafe prog gEnv (zlibExt userExt) (ZlibInv prog gEnv m0 os0) userWrite gzprintf_contract)
    (hgzflush : ContractSafe prog gEnv (zlibExt userExt) (ZlibInv prog gEnv m0 os0) userWrite gzflush_contract)
    (hgzsetparams : ContractSafe prog gEnv (zlibExt userExt) (ZlibInv prog gEnv m0 os0) userWrite gzsetparams_contract)
    (hgzclose_w : ContractSafe prog gEnv (zlibExt userExt) (ZlibInv prog gEnv m0 os0) userWrite gzclose_w_contract) :
    FrozenGzwriteSpecs prog gEnv m0 os0 userWrite userExt where
  gzwrite_safe := hgzwrite
  gzfwrite_safe := hgzfwrite
  gzputc_safe := hgzputc
  gzputs_safe := hgzputs
  gzprintf_safe := hgzprintf
  gzflush_safe := hgzflush
  gzsetparams_safe := hgzsetparams
  gzclose_w_safe := hgzclose_w
  gzclose_w := hCW
  gz_init := I
  gz_comp := CF
  gz_zero := Z
  gz_write := hW
  gz_vacate := hV
  gzvprintf := hVP

end Zlib.Proof.GzwriteWr
