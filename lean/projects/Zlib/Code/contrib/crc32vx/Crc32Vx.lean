-- upstream-unit: zlib-s390x contrib/crc32vx/crc32_vx.c
import C99.DSL.Code
import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace Zlib.Code.contrib.crc32vx.Crc32Vx

open C99

c_tu_begin sourceTU "crc32_vx.c"

c_include "vecintrin.h"

c_typedef unsigned long size_t;

c_typedef size_t z_size_t;

c_typedef unsigned char Byte;

c_typedef unsigned long uLong;

c_typedef Byte Bytef;

c_typedef unsigned int __uint32_t;

c_proto extern uLong crc32_z(uLong crc, const Bytef * buf, z_size_t len);

c_typedef __uint32_t uint32_t;

c_typedef unsigned long uintptr_t;

c_typedef _Atomic(_Bool) atomic_bool;

c_typedef _Atomic(int) atomic_int;

c_struct atomic_flag {
  atomic_bool _Value;
};

c_typedef struct atomic_flag atomic_flag;

c_typedef struct {
  atomic_flag begun;
  atomic_int done;
} z_once_t;

#[unproved]
c_fn static void z_once(z_once_t * state, void (*init)(void)) {
  if (!__c11_atomic_load(&state->done, 5)) {
    if (__c11_atomic_exchange(&(&state->begun)->_Value, 1, 5))
      while (!__c11_atomic_load(&state->done, 5))
        ;
    else {
      init();
      __c11_atomic_store(&state->done, 1, 5);
    }
  }
}

abbrev «z_once» := sourceTU_fn_z_once

c_global extern unsigned long (*crc32_z_hook)(unsigned long, const unsigned char *, z_size_t);

c_pp "extern unsigned long getauxval(unsigned long) __attribute__((nothrow));"
c_proto extern unsigned long getauxval(unsigned long __type);

c_typedef __c_vector(16) unsigned char uv16qi;

c_typedef __c_vector(16) unsigned int uv4si;

c_typedef __c_vector(16) unsigned long long uv2di;

#[unproved]
c_fn static uint32_t crc32_le_vgfm_16(uint32_t crc, const unsigned char * buf, size_t len) {
  const uv16qi perm_le2be = {
    15, 14, 13, 12, 11, 10, 9, 8,
    7, 6, 5, 4, 3, 2, 1, 0
  };
  const uv2di r2r1 = { 7631803798L, 5708721108L };
  const uv2di r4r3 = { 3433693342U, 6259578832L };
  const uv2di r5 = { 0, 5969371428L };
  const uv2di ru_poly = { 0, 8439010881L };
  const uv2di crc_poly = { 0, 7976584769L };
  uv2di v0 = { 0, 0 };
  v0 = (uv2di)vec_insert(crc, (uv4si)v0, 3);
  uv2di v1 = vec_perm(((const uv2di *)buf)[0], ((const uv2di *)buf)[0], perm_le2be);
  uv2di v2 = vec_perm(((const uv2di *)buf)[1], ((const uv2di *)buf)[1], perm_le2be);
  uv2di v3 = vec_perm(((const uv2di *)buf)[2], ((const uv2di *)buf)[2], perm_le2be);
  uv2di v4 = vec_perm(((const uv2di *)buf)[3], ((const uv2di *)buf)[3], perm_le2be);
  v1 ^= v0;
  buf += 64;
  len -= 64;
  while (len >= 64) {
    uv16qi part1 = vec_perm(((const uv16qi *)buf)[0], ((const uv16qi *)buf)[0], perm_le2be);
    uv16qi part2 = vec_perm(((const uv16qi *)buf)[1], ((const uv16qi *)buf)[1], perm_le2be);
    uv16qi part3 = vec_perm(((const uv16qi *)buf)[2], ((const uv16qi *)buf)[2], perm_le2be);
    uv16qi part4 = vec_perm(((const uv16qi *)buf)[3], ((const uv16qi *)buf)[3], perm_le2be);
    v1 = (uv2di)vec_gfmsum_accum_128(r2r1, v1, part1);
    v2 = (uv2di)vec_gfmsum_accum_128(r2r1, v2, part2);
    v3 = (uv2di)vec_gfmsum_accum_128(r2r1, v3, part3);
    v4 = (uv2di)vec_gfmsum_accum_128(r2r1, v4, part4);
    buf += 64;
    len -= 64;
  }
  v1 = (uv2di)vec_gfmsum_accum_128(r4r3, v1, (uv16qi)v2);
  v1 = (uv2di)vec_gfmsum_accum_128(r4r3, v1, (uv16qi)v3);
  v1 = (uv2di)vec_gfmsum_accum_128(r4r3, v1, (uv16qi)v4);
  while (len >= 16) {
    v2 = vec_perm(*(const uv2di *)buf, *(const uv2di *)buf, perm_le2be);
    v1 = (uv2di)vec_gfmsum_accum_128(r4r3, v1, (uv16qi)v2);
    buf += 16;
    len -= 16;
  }
  uv16qi v9 = {
    0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0
  };
  v9 = vec_insert((unsigned char)64, v9, 7);
  v0 = vec_srb(r4r3, (uv2di)v9);
  v0[0] = 1;
  v1 = (uv2di)vec_gfmsum_128(v0, v1);
  v9 = vec_insert((unsigned char)32, v9, 7);
  v2 = vec_srb(v1, (uv2di)v9);
  v1 = vec_unpackl((uv4si)v1);
  v1 = (uv2di)vec_gfmsum_accum_128(r5, v1, (uv16qi)v2);
  v2 = vec_unpackl((uv4si)v1);
  v2 = (uv2di)vec_gfmsum_128(ru_poly, v2);
  v2 = vec_unpackl((uv4si)v2);
  v2 = (uv2di)vec_gfmsum_accum_128(crc_poly, v2, (uv16qi)v1);
  return ((uv4si)v2)[2];
}

abbrev «crc32_le_vgfm_16» := sourceTU_fn_crc32_le_vgfm_16

#[unproved]
c_fn static unsigned long s390_crc32_vx(unsigned long crc, const unsigned char * buf, z_size_t len) {
  uintptr_t prealign;
  uintptr_t aligned;
  uintptr_t remaining;
  if (buf == 0)
    return 0UL;
  if (len < 64 + (16L - 1))
    return crc32_z(crc, buf, len);
  if ((uintptr_t)buf & (16L - 1)) {
    prealign = 16L - ((uintptr_t)buf & (16L - 1));
    len -= prealign;
    crc = crc32_z(crc, buf, prealign);
    buf += prealign;
  }
  aligned = len & ~(16L - 1);
  remaining = len & (16L - 1);
  crc = crc32_le_vgfm_16(crc ^ 4294967295U, buf, (size_t)aligned) ^ 4294967295U;
  if (remaining)
    crc = crc32_z(crc, buf + aligned, remaining);
  return crc;
}

abbrev «s390_crc32_vx» := sourceTU_fn_s390_crc32_vx

c_global static z_once_t s390_crc32_made = { { 0 }, 0 };

#[unproved]
c_fn static void s390_crc32_setup(...) {
  unsigned long hwcap = getauxval(16);
  if (hwcap & 2048)
    crc32_z_hook = s390_crc32_vx;
  else
    crc32_z_hook = crc32_z;
}

abbrev «s390_crc32_setup» := sourceTU_fn_s390_crc32_setup

#[unproved]
c_fn static unsigned long s390_crc32_init(unsigned long crc, const unsigned char * buf, z_size_t len) {
  z_once(&s390_crc32_made, s390_crc32_setup);
  return crc32_z_hook(crc, buf, len);
}

abbrev «s390_crc32_init» := sourceTU_fn_s390_crc32_init

c_global unsigned long (*crc32_z_hook)(unsigned long, const unsigned char *, z_size_t) = s390_crc32_init;

c_tu_end sourceTU

end Zlib.Code.contrib.crc32vx.Crc32Vx
