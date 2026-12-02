import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenLDAP.Libldap.Addentry

open C99

c_tu_begin sourceTU "libraries/libldap/addentry.c"

c_typedef long __time_t;

c_pp "extern void __assert_fail(const char *, const char *, unsigned int, const char *) __attribute__((nothrow, cold, noreturn));"
c_proto extern void __assert_fail(const char * __assertion, const char * __file, unsigned int __line, const char * __function);

c_typedef __time_t time_t;

c_typedef int ber_int_t;

c_typedef unsigned long ber_tag_t;

c_typedef unsigned long ber_len_t;

c_fwd struct berelement;

c_typedef struct berelement BerElement;

c_struct lber_options {
  short lbo_valid;
  unsigned short lbo_options;
  int lbo_debug;
};

c_struct berelement {
  struct lber_options ber_opts;
  ber_tag_t ber_tag;
  ber_len_t ber_len;
  ber_tag_t ber_usertag;
  char * ber_buf;
  char * ber_ptr;
  char * ber_end;
  char * ber_sos_ptr;
  char * ber_rwptr;
  void * ber_memctx;
};

c_fwd struct ldapmsg;

c_typedef struct ldapmsg LDAPMessage;

c_proto extern LDAPMessage * ldap_delete_result_entry(LDAPMessage * * list, LDAPMessage * e);

c_proto extern void ldap_add_result_entry(LDAPMessage * * list, LDAPMessage * e);

c_fwd struct ldapmsg;

c_struct ldapmsg {
  ber_int_t lm_msgid;
  ber_tag_t lm_msgtype;
  BerElement * lm_ber;
  struct ldapmsg * lm_chain;
  struct ldapmsg * lm_chain_tail;
  struct ldapmsg * lm_next;
  time_t lm_time;
};

c_fn LDAPMessage * ldap_delete_result_entry(LDAPMessage * * list, LDAPMessage * e) {
  LDAPMessage * tmp;
  LDAPMessage * prev = ((void *)0);
  ((void)(sizeof(((list != ((void *)0)) ? 1 : 0))), __c_stmt_expr({ if (list != ((void *)0)) { } else __assert_fail("list != NULL", "addentry.c", 37, __PRETTY_FUNCTION__); }));
  ((void)(sizeof(((e != ((void *)0)) ? 1 : 0))), __c_stmt_expr({ if (e != ((void *)0)) { } else __assert_fail("e != NULL", "addentry.c", 38, __PRETTY_FUNCTION__); }));
  for (tmp = *list; tmp != ((void *)0) && tmp != e; tmp = tmp->lm_chain)
    prev = tmp;
  if (tmp == ((void *)0))
    return (((void *)0));
  if (prev == ((void *)0)) {
    if (tmp->lm_chain)
      tmp->lm_chain->lm_chain_tail = (*list)->lm_chain_tail;
    *list = tmp->lm_chain;
  } else {
    prev->lm_chain = tmp->lm_chain;
    if (prev->lm_chain == ((void *)0))
      (*list)->lm_chain_tail = prev;
  }
  tmp->lm_chain = ((void *)0);
  return (tmp);
}

c_fn void ldap_add_result_entry(LDAPMessage * * list, LDAPMessage * e) {
  ((void)(sizeof(((list != ((void *)0)) ? 1 : 0))), __c_stmt_expr({ if (list != ((void *)0)) { } else __assert_fail("list != NULL", "addentry.c", 63, __PRETTY_FUNCTION__); }));
  ((void)(sizeof(((e != ((void *)0)) ? 1 : 0))), __c_stmt_expr({ if (e != ((void *)0)) { } else __assert_fail("e != NULL", "addentry.c", 64, __PRETTY_FUNCTION__); }));
  e->lm_chain = *list;
  if (*list)
    e->lm_chain_tail = (*list)->lm_chain_tail;
  else
    e->lm_chain_tail = e;
  *list = e;
}

c_tu_end sourceTU

end OpenLDAP.Libldap.Addentry
