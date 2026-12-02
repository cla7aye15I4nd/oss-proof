import Nghttp3.Code.lib.«nghttp3_opl.h»

/-! Intrusive singly-linked object memory pool from nghttp3 upstream main.
Copyright 2022 nghttp3 and ngtcp2 contributors, MIT license. -/

namespace Nghttp3.Opl

open C99 Machine

c_tu_begin oplTU "lib/nghttp3_opl.c"
c_include_local "nghttp3_opl.h"

c_fn void nghttp3_opl_init(nghttp3_opl *opl) {
  opl->head = ((void *)0);
}

c_fn void nghttp3_opl_push(nghttp3_opl *opl, nghttp3_opl_entry *ent) {
  ent->next = opl->head;
  opl->head = ent;
}

c_fn nghttp3_opl_entry *nghttp3_opl_pop(nghttp3_opl *opl) {
  nghttp3_opl_entry *ent = opl->head;

  if (!ent) {
    return ((void *)0);
  }

  opl->head = ent->next;

  return ent;
}

c_fn void nghttp3_opl_clear(nghttp3_opl *opl) {
  opl->head = ((void *)0);
}

c_tu_end oplTU

end Nghttp3.Opl
