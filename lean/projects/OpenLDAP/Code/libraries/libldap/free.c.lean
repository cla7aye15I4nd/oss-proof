import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenLDAP.Libldap.Free

open C99

c_tu_begin sourceTU "libraries/libldap/free.c"

c_typedef unsigned long ber_len_t;

c_struct berval {
  ber_len_t bv_len;
  char * bv_val;
};

c_proto extern void ber_bvecfree(struct berval * * bv);

c_proto extern void * ber_memalloc_x(ber_len_t s, void * ctx);

c_proto extern void * ber_memrealloc_x(void * p, ber_len_t s, void * ctx);

c_proto extern void * ber_memcalloc_x(ber_len_t n, ber_len_t s, void * ctx);

c_proto extern void ber_memfree_x(void * p, void * ctx);

c_proto extern void ber_memvfree_x(void * * vector, void * ctx);

c_proto extern char * ber_strdup_x(const char * arg0, void * ctx);

c_fwd union mod_vals_u;

c_union mod_vals_u {
  char * * modv_strvals;
  struct berval * * modv_bvals;
};

c_struct ldapmod {
  int mod_op;
  char * mod_type;
  union mod_vals_u mod_vals;
};

c_typedef struct ldapmod LDAPMod;

c_proto extern void * ldap_memalloc(ber_len_t s);

c_proto extern void * ldap_memrealloc(void * p, ber_len_t s);

c_proto extern void * ldap_memcalloc(ber_len_t n, ber_len_t s);

c_proto extern void ldap_memfree(void * p);

c_proto extern void ldap_memvfree(void * * v);

c_proto extern char * ldap_strdup(const char * arg0);

c_proto extern void ldap_mods_free(LDAPMod * * mods, int freemods);

c_fn void ldap_memfree(void * p) {
  (ber_memfree_x((p), ((void *)0)));
}

c_fn void ldap_memvfree(void * * v) {
  (ber_memvfree_x((void * *)(v), ((void *)0)));
}

c_fn void * ldap_memalloc(ber_len_t s) {
  return (ber_memalloc_x((s), ((void *)0)));
}

c_fn void * ldap_memcalloc(ber_len_t n, ber_len_t s) {
  return (ber_memcalloc_x((n), (s), ((void *)0)));
}

c_fn void * ldap_memrealloc(void * p, ber_len_t s) {
  return (ber_memrealloc_x((p), (s), ((void *)0)));
}

c_fn char * ldap_strdup(const char * p) {
  return (ber_strdup_x((p), ((void *)0)));
}

c_fn void ldap_mods_free(LDAPMod * * mods, int freemods) {
  int i;
  if (mods == ((void *)0))
    return;
  for (i = 0; mods[i] != ((void *)0); i++) {
    if (mods[i]->mod_op & (128)) {
      if (mods[i]->mod_vals.modv_bvals != ((void *)0))
        ber_bvecfree(mods[i]->mod_vals.modv_bvals);
    } else
      if (mods[i]->mod_vals.modv_strvals != ((void *)0)) {
        (ber_memvfree_x((void * *)(mods[i]->mod_vals.modv_strvals), ((void *)0)));
      }
    if (mods[i]->mod_type != ((void *)0)) {
      (ber_memfree_x((mods[i]->mod_type), ((void *)0)));
    }
    (ber_memfree_x(((char *)mods[i]), ((void *)0)));
  }
  if (freemods) {
    (ber_memfree_x(((char *)mods), ((void *)0)));
  }
}

c_tu_end sourceTU

end OpenLDAP.Libldap.Free
