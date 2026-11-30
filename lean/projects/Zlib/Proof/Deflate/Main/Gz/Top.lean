import Zlib.Proof.Deflate.Main.Gz.Bytes

/-!
# `deflate()` gzip header states — top-level (`Zlib.Proof.DeflateMainGzTop`)

## Hand-off (newest state of the `DeflateMainGz*` / `DeflateMainTrl*` files)

* Trailer: `DeflateMainTrlTop.dmTrailer_of3 : DMTrlPreExtra → DMTrlGz8 → DMTrlFin → DMTrailer` (Z1–Z3 in
  `DeflateMainTrlPost`). Proved: both early returns (`dmt_post_ret`), `wrap == 2` test, zlib `putShortMSB` pair
  (room from Z1), `flush_pending`, `wrap = -wrap`, final ternary return.
* Gzip states: `dmGzStatesC_of_parts` below (target `DMGzStatesC`, corrected predicates Z4/Z5 in
  `DeflateMainGz`). The shared `DMGzStates` is not provable (Z4: `DMDispPre` demands `avail_out ≠ 0`).
  `DMGzCrc` is blocked by Z6 (`DeflateMainGzCrc.dmg_z6_crc32_params`: `deflateMainSpecs` inserts `crc32` /
  `crc32_z` with the definition's parameter types instead of the prototype's; use `crc32ProtoCallSpec`).
* Next leaf: `DMGzNullBytes` (recipe in `DeflateMainGzNullB`), then the pure tails (`DMGzNullFin`,
  `DMGzHcrcFin`, `DMGzStStep i`, `DMTrlFin`), which all need one composition lemma "DMMid m3 mm + local
  st/pbuf writes + `flush_pending` mm → m' ⇒ post m3 → m'" (model: `DeflateMainRetPost.dmRetPost_of`).

`dmGzStatesC_of_parts`: `DMGzStatesC` (corrected boundary predicates `DMGzPreC` → `DMDispPreC`, see
`DeflateMainGz`) from the remaining named hypotheses:
* GZIP block: `DMGzCrc` (`strm->adler = crc32(0, Z_NULL, 0)`), `DMGzNullBytes` (7 bytes of the NULL
  header), `DMGzNullFin` (pure tail of the NULL branch), `DMGzNullElse` (the non-NULL branch);
  proved: the block split, the magic bytes (`dmGzMagic_of`), the `gzhead == NULL` test, `status = BUSY`,
  the flush-and-return.
* EXTRA / NAME / COMMENT: `DMGzIfVC i` (the `if (gzhead->X != NULL) { … }` statement) and `DMGzStStep i`
  (pure step after `status = NEXT`); proved: the split and the status write.
* HCRC: `DMGzIfVC 4`, `DMGzHcrcFin` (pure tail); proved: split, status write, flush-and-return.
-/

namespace Zlib.Proof.DeflateMainGz

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Deflate Zlib.Proof Zlib.Proof.DeflateMainTrl

theorem dmGzStatesC_of_parts {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (B : DeflateBlockFns prog gEnv m0 os0 userExt)
    (hcrc : DMGzCrc h userExt B) (hnb : DMGzNullBytes h userExt B) (hnf : DMGzNullFin prog gEnv m0 os0)
    (hne : DMGzNullElse h userExt B)
    (if1 : DMGzIfVC h userExt B 1) (st1 : DMGzStStep prog gEnv m0 os0 1)
    (if2 : DMGzIfVC h userExt B 2) (st2 : DMGzStStep prog gEnv m0 os0 2)
    (if3 : DMGzIfVC h userExt B 3) (st3 : DMGzStStep prog gEnv m0 os0 3)
    (if4 : DMGzIfVC h userExt B 4) (hf4 : DMGzHcrcFin prog gEnv m0 os0) :
    DMGzStatesC h userExt B :=
  dmGzStatesC_of h userExt B
    (dmGzBody0_of h userExt B hcrc (dmGzMagic_of h userExt B)
      (dmGzIfNull_of h userExt B (dmGzNullThen_of h userExt B hnb hnf) hne))
    (dmGzBodyI_of h userExt B 1 (by decide) (by decide) if1 st1)
    (dmGzBodyI_of h userExt B 2 (by decide) (by decide) if2 st2)
    (dmGzBodyI_of h userExt B 3 (by decide) (by decide) if3 st3)
    (dmGzBody4_of h userExt B if4 hf4)

end Zlib.Proof.DeflateMainGz
