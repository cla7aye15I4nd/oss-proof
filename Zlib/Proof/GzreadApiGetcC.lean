import Zlib.Proof.GzreadApiGetc_

/-! # `gzgetc` / `gzgetc_` from a body VC annotated with the stack slot `buf` (`Zlib.Proof.GzreadApiGetcC`)

`gzgetc` declares `unsigned char buf[1]`, an array: its body VC is stated for `gzraGetcCfg` (`buf` a stack slot),
not for the empty annotation of `gzraGetcSpec`.

## Hand-off: finding R15 (REFUTED by the C check; the gap is in `GzStateInv`, not in the C code)

`gzgetc`'s fast path (`Zlib/Gzread.lean` l. 428–431: `if (state->x.have) { x.have--; x.pos++; return *(x.next)++; }`)
needs `x.pos + 1 + skip ≤ GZ_OFF_MAX`, which `GzStateInv` (`xPos + skip ≤ MAX`, `xPos + xHave ≤ MAX`) does not give
when `skip ≠ 0` and `x.have ≠ 0`. The suspected trace was:
1. `gzseek64(file, GZ_OFF_MAX, SEEK_SET)` on a fresh read handle (`Zlib/Gzlib.lean` l. 246 ff.; l. 309
   `state->skip = offset;` after consuming `min(have, offset)`, so `have = 0`, `pos + skip = MAX`).
2. `gzungetc`: l. 456–457 `gz_look` fills `x.have` (COPY) while the skip is pending; l. 465 `gz_skip`:
   l. 255–256 `gz_skip_have` consumes it; then l. 265 `gz_fetch` (l. 220–224 COPY → `gz_load`, l. 20–48) reads a
   few bytes into `x.have` and then fails (`read() < 0`, not `BLOCKED`: l. 42 `gz_error(state, Z_ERRNO, zstrerror())`,
   so after step 2 `err = Z_ERRNO (-1)`, `again = 0`). The suspicion was that `gz_skip` returns -1 here with
   `x.have > 0`, `skip > 0`.
3. `gzgetc`: the error test l. 421–424 does not return (`x.have ≠ 0`), the fast path makes `pos + skip = MAX + 1`.
4. `gztell64` (`Zlib/Gzlib.lean` l. 335 `state->x.pos + (state->past ? 0 : state->skip)`) overflows.
Refuted at step 2: the patched `gz_skip` (l. 265 `if (gz_fetch(state) == -1 && state->x.have == 0) return -1;`)
continues the loop when the failed fetch left output, so `gz_skip_have` consumes it; the next `gz_fetch` returns -1
at l. 209–210 (`err = Z_ERRNO`, `!again`) with `x.have == 0`. Every exit of `gz_skip` has `x.have = 0` (ret -1) or
`skip = 0` (ret 0), now exported by `gzrdSkipSpecSz` (`FrozenGzSkipPostCohSz`), and `gz_skip_have`'s post
(`GzrdSkipHaveExtra`) states `have' = 0 ∨ skip' = 0`. The invariant clause `skip ≠ 0 → x.have = 0` is true
(C check under UBSan/ASan) and goes into `GzStateInv` in the spec pass; until then `gzgetc` / `gzgetc_` are closed (`GzreadApiGetcW6`) from it as the one named hypothesis
`GzraSkipHaveClause`. -/

namespace Zlib.Proof.GzreadApi
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Gzread Zlib.Proof Zlib.Proof.GzlibCore Zlib.Proof.GzreadRd
  Zlib.Proof.GzwriteApi
set_option maxRecDepth 200000

def gzraGetcCfg : AnnConfig := { stkVars := ["buf"] }

/-- `gzraSpecOfVC` for any annotation. -/
noncomputable def gzraSpecOfVCCfg {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} {userExt : ExtHandler}
    {retOk : Val → Prop} (specs : SafeSpecEnv prog zlibPointerConfig (zlibExt userExt)) (fn : FnDef) (cfg : AnnConfig)
    (hfn : prog.fns fn.name = some fn) (hsc : ∀ p ∈ fn.params, isScalarPlaceTy p.ty = true)
    (hret : fn.retTy.isVoid = false)
    (hvc : vcFnSafeSplit prog zlibPointerConfig specs fn (annotateCStmt cfg fn.body) (annotateCStmt cfg fn.body)
      (GzraPre prog gEnv m0 os0) (GzraPost retOk prog gEnv m0 os0)) :
    FrozenCallSafeSpec prog zlibPointerConfig (zlibExt userExt) fn (GzraPre prog gEnv m0 os0)
      (GzraPost retOk prog gEnv m0 os0) :=
  FrozenCallSafeSpec.of_vcFnSafeSplit_local specs fn (annotateCStmt cfg fn.body) (annotateCStmt cfg fn.body) _ _
    hfn (erase_annotateCStmt _ _) (erase_annotateCStmt _ _) hsc (Or.inl hret)
    (fun hle hblks hpo => gzra_post_ext hle hblks hpo) gzra_pre_mono
    (fun hslot hp hpo => let hs := gzra_post_stack hslot hp hpo
      ⟨hs.1, fun x _ blk hbm hk => (hs.2 x blk hbm hk).1 id, fun x blk hbm hk => (hs.2 x blk hbm hk).2⟩)
    (fun hslot hp hpo => gzra_post_drop hslot
      (fun x _ blk hbm hk => ((gzra_post_stack hslot hp hpo).2 x blk hbm hk).1 id) hp hpo) hvc

private theorem gzra_gzgetc_params_scalarC : ∀ q ∈ gzreadTU_fn_gzgetc.params, isScalarPlaceTy q.ty = true :=
  fun q hq => by simp only [gzreadTU_fn_gzgetc, List.mem_cons, List.not_mem_nil, or_false] at hq; subst hq; rfl

/-- The body VC of `gzgetc` (stack slot `buf`). -/
abbrev GzraGetcVC (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) {userExt : ExtHandler}
    (specsG : SafeSpecEnv prog zlibPointerConfig (zlibExt userExt)) : Prop :=
  vcFnSafeSplit prog zlibPointerConfig specsG gzreadTU_fn_gzgetc
    (annotateCStmt gzraGetcCfg gzreadTU_fn_gzgetc.body) (annotateCStmt gzraGetcCfg gzreadTU_fn_gzgetc.body)
    (GzraPre prog gEnv m0 os0) (GzraPost gzraRetI32 prog gEnv m0 os0)

noncomputable def gzraGetcSpecC {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) {userExt : ExtHandler}
    (specsG : SafeSpecEnv prog zlibPointerConfig (zlibExt userExt)) (VG : GzraGetcVC prog gEnv m0 os0 specsG) :
    FrozenCallSafeSpec prog zlibPointerConfig (zlibExt userExt) gzreadTU_fn_gzgetc (GzraPre prog gEnv m0 os0)
      (GzraPost gzraRetI32 prog gEnv m0 os0) :=
  gzraSpecOfVCCfg specsG gzreadTU_fn_gzgetc gzraGetcCfg h.prog_fns_gzgetc gzra_gzgetc_params_scalarC rfl VG

theorem gzra_gzgetc_safeC {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {userWrite : BlockSet} {userExt : ExtHandler} (h : InitLibzAllProps prog gEnv m0 os0)
    (hW10 : ∀ v owned m os, ZlibInv prog gEnv m0 os0 v owned m os → GzwaStrerrorApart v os)
    (specsG : SafeSpecEnv prog zlibPointerConfig (zlibExt userExt)) (VG : GzraGetcVC prog gEnv m0 os0 specsG) :
    ContractSafe prog gEnv (zlibExt userExt) (ZlibInv prog gEnv m0 os0) userWrite gzgetc_contract :=
  gzra_gzgetc_safeOfVC h hW10 VG

theorem gzra_gzgetc__safeC {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {userWrite : BlockSet} {userExt : ExtHandler} (h : InitLibzAllProps prog gEnv m0 os0)
    (hW10 : ∀ v owned m os, ZlibInv prog gEnv m0 os0 v owned m os → GzwaStrerrorApart v os)
    (specsG : SafeSpecEnv prog zlibPointerConfig (zlibExt userExt)) (VG : GzraGetcVC prog gEnv m0 os0 specsG) :
    ContractSafe prog gEnv (zlibExt userExt) (ZlibInv prog gEnv m0 os0) userWrite gzgetc__contract :=
  gzra_gzgetc__safeOfVC h hW10 (gzra_gzgetc__vc h (gzraGetcSpecC h specsG VG))

end Zlib.Proof.GzreadApi
