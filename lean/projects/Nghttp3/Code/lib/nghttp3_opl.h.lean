import Nghttp3.Code.lib.includes.nghttp3.«nghttp3.h»

/-! Internal intrusive object pool freelist from nghttp3 upstream main (`lib/nghttp3_opl.h`).
Copyright 2022 nghttp3 and ngtcp2 contributors, MIT license. -/

namespace Nghttp3.Opl

open C99

c_header_begin oplABI "lib/nghttp3_opl.h"
c_include "nghttp3/nghttp3.h"

c_typedef struct nghttp3_opl_entry nghttp3_opl_entry;

c_struct nghttp3_opl_entry {
  nghttp3_opl_entry *next;
};

c_typedef struct nghttp3_opl {
  nghttp3_opl_entry *head;
} nghttp3_opl;

c_proto void nghttp3_opl_init(nghttp3_opl *opl);
c_proto void nghttp3_opl_push(nghttp3_opl *opl, nghttp3_opl_entry *ent);
c_proto nghttp3_opl_entry *nghttp3_opl_pop(nghttp3_opl *opl);
c_proto void nghttp3_opl_clear(nghttp3_opl *opl);

c_header_end oplABI

end Nghttp3.Opl
