import C99.DSL
import Ngtcp2.Contract

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace Ngtcp2.Opl

open C99 Machine

c_spec_lib C99.Spec
c_spec_pred struct_valid [tags, m] := Ngtcp2.Spec.StructValid
c_spec_pred struct_valid_out [tags, m'] := Ngtcp2.Spec.StructValid
c_spec_pred struct_writable [tags, owned, m] := Ngtcp2.Spec.StructWritable
c_spec_pred struct_mut_valid [tags, owned, m] := Ngtcp2.Spec.StructMutValid

c_tu_begin sourceTU "lib/ngtcp2_opl.c"

c_fwd struct ngtcp2_opl_entry;

c_typedef struct ngtcp2_opl_entry ngtcp2_opl_entry;

c_struct ngtcp2_opl_entry {
  ngtcp2_opl_entry * next;
};

c_struct ngtcp2_opl {
  ngtcp2_opl_entry * head;
};

c_typedef struct ngtcp2_opl ngtcp2_opl;

c_proto void ngtcp2_opl_init(ngtcp2_opl * opl);

c_proto void ngtcp2_opl_push(ngtcp2_opl * opl, ngtcp2_opl_entry * ent);

c_proto ngtcp2_opl_entry * ngtcp2_opl_pop(ngtcp2_opl * opl);

c_proto void ngtcp2_opl_clear(ngtcp2_opl * opl);

c_fn void ngtcp2_opl_init(ngtcp2_opl * opl)
  requires struct_writable(opl, lean("ngtcp2_opl"));
  modifies opl;
  ensures true;
{
  opl->head = ((void *)0);
}

c_fn void ngtcp2_opl_push(ngtcp2_opl * opl, ngtcp2_opl_entry * ent) {
  ent->next = opl->head;
  opl->head = ent;
}

c_fn ngtcp2_opl_entry * ngtcp2_opl_pop(ngtcp2_opl * opl) {
  ngtcp2_opl_entry * ent = opl->head;
  if (!ent) {
    return ((void *)0);
  }
  opl->head = ent->next;
  return ent;
}

c_fn void ngtcp2_opl_clear(ngtcp2_opl * opl)
  requires struct_writable(opl, lean("ngtcp2_opl"));
  modifies opl;
  ensures true;
{
  opl->head = ((void *)0);
}

c_tu_end sourceTU

end Ngtcp2.Opl
