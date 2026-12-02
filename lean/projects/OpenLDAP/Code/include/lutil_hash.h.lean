import C99.DSL

/-! The part of `include/lutil_hash.h` and `include/lber_types.h` used by
`libraries/liblutil/hash.c`.
Copyright 1998-2026 The OpenLDAP Foundation. All rights reserved.
Licensed under the OpenLDAP Public License (`patches/OPENLDAP-LICENSE`). -/

namespace OpenLDAP.Hash

open C99

c_header_begin hashABI "include/lutil_hash.h"

c_typedef unsigned int ber_uint_t;
c_typedef unsigned long ber_len_t;

c_typedef union lutil_HASHContext {
  ber_uint_t hash;
  unsigned long long hash64;
} lutil_HASH_CTX;

c_header_end hashABI

end OpenLDAP.Hash
