import OpenLDAP.Code.include.«lutil_hash.h»
import OpenLDAP.Contract

/-! `libraries/liblutil/hash.c` — 32-bit FNV-1 and 64-bit FNV-1a hash routines
from OpenLDAP (`liblutil`).
Copyright 2000-2026 The OpenLDAP Foundation.
Portions Copyright 2000-2003 Kurt D. Zeilenga. All rights reserved.
Licensed under the OpenLDAP Public License (`patches/OPENLDAP-LICENSE`). -/

namespace OpenLDAP.Hash

open C99 Machine

c_spec_lib C99.Spec
c_spec_pred hash32_offset [tags, m'] := OpenLDAP.Spec.Hash32Offset
c_spec_pred hash32_init [tags, m] := OpenLDAP.Spec.Hash32Init
c_spec_pred hash32_updated [tags, m, m'] := OpenLDAP.Spec.Hash32Updated
c_spec_pred hash32_digest [tags, m, m'] := OpenLDAP.Spec.Hash32Digest
c_spec_pred hash64_offset [tags, m'] := OpenLDAP.Spec.Hash64Offset
c_spec_pred hash64_init [tags, m] := OpenLDAP.Spec.Hash64Init
c_spec_pred hash64_updated [tags, m, m'] := OpenLDAP.Spec.Hash64Updated
c_spec_pred hash64_digest [tags, m, m'] := OpenLDAP.Spec.Hash64Digest

c_tu_begin hashTU "libraries/liblutil/hash.c"
c_include_local "portable.h"
c_include "lutil_hash.h"

c_pp "#define HASH_OFFSET 0x811c9dc5U"
c_pp "#define HASH_PRIME 16777619"
c_pp "#define HASH64_OFFSET 0xcbf29ce484222325ULL"
c_define_const HASH_OFFSET := 0x811c9dc5U
c_define_const HASH_PRIME := 16777619
c_define_const HASH64_OFFSET := 0xcbf29ce484222325ULL

c_fn void lutil_HASHInit(lutil_HASH_CTX *ctx)
  requires valid(ctx);
  modifies ctx;
  ensures hash32_offset(ctx);
{
  ctx->hash = HASH_OFFSET;
}

c_fn void lutil_HASHUpdate(lutil_HASH_CTX *ctx, const unsigned char *buf, ber_len_t len)
  requires valid(ctx) && hash32_init(ctx) && readable(buf, len);
  modifies ctx;
  ensures hash32_updated(ctx, buf, len);
{
  const unsigned char *p;
  const unsigned char *e;
  ber_uint_t h;

  p = buf;
  e = &buf[len];

  h = ctx->hash;

  while (p < e) {
    h *= HASH_PRIME;
    h ^= *p++;
  }

  ctx->hash = h;
}

c_fn void lutil_HASHFinal(unsigned char *digest, lutil_HASH_CTX *ctx)
  requires writable(digest, 4) && hash32_init(ctx);
  modifies digest;
  ensures hash32_digest(digest, ctx);
{
  ber_uint_t h = ctx->hash;

  digest[0] = h & 0xffU;
  digest[1] = (h >> 8) & 0xffU;
  digest[2] = (h >> 16) & 0xffU;
  digest[3] = (h >> 24) & 0xffU;
}

c_fn void lutil_HASH64Init(lutil_HASH_CTX *ctx)
  requires valid(ctx);
  modifies ctx;
  ensures hash64_offset(ctx);
{
  ctx->hash64 = HASH64_OFFSET;
}

c_fn void lutil_HASH64Update(lutil_HASH_CTX *ctx, const unsigned char *buf, ber_len_t len)
  requires valid(ctx) && hash64_init(ctx) && readable(buf, len);
  modifies ctx;
  ensures hash64_updated(ctx, buf, len);
{
  const unsigned char *p;
  const unsigned char *e;
  unsigned long long h;

  p = buf;
  e = &buf[len];

  h = ctx->hash64;

  while (p < e) {
    h ^= *p++;
    h += (h << 1) + (h << 4) + (h << 5) +
      (h << 7) + (h << 8) + (h << 40);
  }

  ctx->hash64 = h;
}

c_fn void lutil_HASH64Final(unsigned char *digest, lutil_HASH_CTX *ctx)
  requires writable(digest, 8) && hash64_init(ctx);
  modifies digest;
  ensures hash64_digest(digest, ctx);
{
  unsigned long long h = ctx->hash64;

  digest[0] = h & 0xffU;
  digest[1] = (h >> 8) & 0xffU;
  digest[2] = (h >> 16) & 0xffU;
  digest[3] = (h >> 24) & 0xffU;
  digest[4] = (h >> 32) & 0xffU;
  digest[5] = (h >> 40) & 0xffU;
  digest[6] = (h >> 48) & 0xffU;
  digest[7] = (h >> 56) & 0xffU;
}

c_tu_end hashTU

end OpenLDAP.Hash
