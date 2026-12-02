import C99.DSL

/-! The part of the ngtcp2 public ABI used by the version query.
Copyright 2019 ngtcp2 contributors, MIT license in `patches/NGTCP2-LICENSE`. -/

namespace Ngtcp2.Version

open C99

c_header_begin versionABI "lib/includes/ngtcp2/ngtcp2.h"

c_typedef struct ngtcp2_info {
  int age;
  int version_num;
  const char *version_str;
} ngtcp2_info;

c_header_end versionABI

end Ngtcp2.Version
