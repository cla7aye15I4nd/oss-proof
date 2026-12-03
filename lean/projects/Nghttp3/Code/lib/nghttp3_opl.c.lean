import Nghttp3.Code.lib.«nghttp3_opl.h»
import Nghttp3.Contract

/-! Intrusive singly-linked object memory pool from nghttp3 upstream main.
Copyright 2022 nghttp3 and ngtcp2 contributors, MIT license. -/

namespace Nghttp3.Opl

open C99 Machine

c_spec_lib C99.Spec
c_spec_pred opl_pop_pre [tags, owned, m] := Nghttp3.Spec.OplPopPre
c_spec_pred opl_pop_post [tags, m, m'] := Nghttp3.Spec.OplPopPost

c_tu_begin oplTU "lib/nghttp3_opl.c"
c_include_local "nghttp3_opl.h"

c_fn void nghttp3_opl_init(nghttp3_opl *opl)
  requires valid(opl) && disjoint_owned(opl);
  modifies opl;
  ensures initialized(opl->head) && opl->head == NULL;
{
  opl->head = ((void *)0);
}

c_fn void nghttp3_opl_push(nghttp3_opl *opl, nghttp3_opl_entry *ent)
  requires valid(opl) && valid(ent) && disjoint_owned(opl, ent) && initialized(opl->head);
  requires lean(Nghttp3.Spec.SeparatedSlices opl 8 ent 8);
  modifies opl, ent;
  ensures opl->head == ent && lean(C99.Spec.readField? tags m' ent "nghttp3_opl_entry" "next" = C99.Spec.readField? tags m opl "nghttp3_opl" "head");
{
  ent->next = opl->head;
  opl->head = ent;
}

c_fn nghttp3_opl_entry *nghttp3_opl_pop(nghttp3_opl *opl)
  requires opl_pop_pre(opl);
  modifies opl;
  ensures opl_pop_post(opl, ret);
{
  nghttp3_opl_entry *ent = opl->head;

  if (!ent) {
    return ((void *)0);
  }

  opl->head = ent->next;

  return ent;
}

c_fn void nghttp3_opl_clear(nghttp3_opl *opl)
  requires valid(opl) && disjoint_owned(opl);
  modifies opl;
  ensures initialized(opl->head) && opl->head == NULL;
{
  opl->head = ((void *)0);
}

c_tu_end oplTU

end Nghttp3.Opl
