import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenLDAP.Libldap.Schema

open C99

c_tu_begin sourceTU "libraries/libldap/schema.c"


c_typedef unsigned long size_t;

c_pp "extern int snprintf(char *restrict, size_t, const char *restrict, ...) __attribute__((nothrow));"
c_proto extern int snprintf(char * __s, size_t __maxlen, const char * __format, ...);

c_pp "extern int atoi(const char *) __attribute__((nothrow, pure, nonnull(1)));"
c_proto extern int atoi(const char * __nptr);

c_pp "extern long strtol(const char *restrict, char **restrict, int) __attribute__((nothrow, nonnull(1)));"
c_proto extern long strtol(const char * __nptr, char * * __endptr, int __base);

c_pp "extern inline int atoi(const char *) __attribute__((pure, nonnull(1), gnu_inline, nothrow));"
c_pp "extern inline __attribute__((gnu_inline)) int atoi(const char * __nptr) {"
c_pp "  return (int)strtol(__nptr, (char * *)((void *)0), 10);"
c_pp "}"

c_pp "extern void * memmove(void *, const void *, size_t) __attribute__((nothrow, nonnull(1, 2)));"
c_proto extern void * memmove(void * __dest, const void * __src, size_t __n);

c_pp "extern char * strncpy(char *restrict, const char *restrict, size_t) __attribute__((nothrow, nonnull(1, 2)));"
c_proto extern char * strncpy(char * __dest, const char * __src, size_t __n);

c_pp "extern char * strchr(const char *, int) __attribute__((nothrow, pure, nonnull(1)));"
c_proto extern char * strchr(const char * __s, int __c);

c_pp "extern unsigned long strlen(const char *) __attribute__((nothrow, pure, nonnull(1)));"
c_proto extern unsigned long strlen(const char * __s);

c_pp "extern int strcasecmp(const char *, const char *) __attribute__((nothrow, pure, nonnull(1, 2)));"
c_proto extern int strcasecmp(const char * __s1, const char * __s2);

c_pp "extern int strncasecmp(const char *, const char *, size_t) __attribute__((nothrow, pure, nonnull(1, 2)));"
c_proto extern int strncasecmp(const char * __s1, const char * __s2, size_t __n);

c_typedef unsigned long ber_len_t;

c_struct berval {
  ber_len_t bv_len;
  char * bv_val;
};

c_proto extern void * ber_memalloc_x(ber_len_t s, void * ctx);

c_proto extern void * ber_memrealloc_x(void * p, ber_len_t s, void * ctx);

c_proto extern void * ber_memcalloc_x(ber_len_t n, ber_len_t s, void * ctx);

c_proto extern void ber_memfree_x(void * p, void * ctx);

c_proto extern void ber_memvfree_x(void * * vector, void * ctx);

c_proto extern char * ldap_int_parse_numericoid(const char * * sp, int * code, const int flags);

c_struct ldap_schema_extension_item {
  char * lsei_name;
  char * * lsei_values;
};

c_typedef struct ldap_schema_extension_item LDAPSchemaExtensionItem;

c_struct ldap_syntax {
  char * syn_oid;
  char * * syn_names;
  char * syn_desc;
  LDAPSchemaExtensionItem * * syn_extensions;
};

c_typedef struct ldap_syntax LDAPSyntax;

c_struct ldap_matchingrule {
  char * mr_oid;
  char * * mr_names;
  char * mr_desc;
  int mr_obsolete;
  char * mr_syntax_oid;
  LDAPSchemaExtensionItem * * mr_extensions;
};

c_typedef struct ldap_matchingrule LDAPMatchingRule;

c_struct ldap_matchingruleuse {
  char * mru_oid;
  char * * mru_names;
  char * mru_desc;
  int mru_obsolete;
  char * * mru_applies_oids;
  LDAPSchemaExtensionItem * * mru_extensions;
};

c_typedef struct ldap_matchingruleuse LDAPMatchingRuleUse;

c_struct ldap_attributetype {
  char * at_oid;
  char * * at_names;
  char * at_desc;
  int at_obsolete;
  char * at_sup_oid;
  char * at_equality_oid;
  char * at_ordering_oid;
  char * at_substr_oid;
  char * at_syntax_oid;
  int at_syntax_len;
  int at_single_value;
  int at_collective;
  int at_no_user_mod;
  int at_usage;
  LDAPSchemaExtensionItem * * at_extensions;
};

c_typedef struct ldap_attributetype LDAPAttributeType;

c_struct ldap_objectclass {
  char * oc_oid;
  char * * oc_names;
  char * oc_desc;
  int oc_obsolete;
  char * * oc_sup_oids;
  int oc_kind;
  char * * oc_at_oids_must;
  char * * oc_at_oids_may;
  LDAPSchemaExtensionItem * * oc_extensions;
};

c_typedef struct ldap_objectclass LDAPObjectClass;

c_struct ldap_contentrule {
  char * cr_oid;
  char * * cr_names;
  char * cr_desc;
  char * * cr_sup_oids;
  int cr_obsolete;
  char * * cr_oc_oids_aux;
  char * * cr_at_oids_must;
  char * * cr_at_oids_may;
  char * * cr_at_oids_not;
  LDAPSchemaExtensionItem * * cr_extensions;
};

c_typedef struct ldap_contentrule LDAPContentRule;

c_struct ldap_nameform {
  char * nf_oid;
  char * * nf_names;
  char * nf_desc;
  int nf_obsolete;
  char * nf_objectclass;
  char * * nf_at_oids_must;
  char * * nf_at_oids_may;
  LDAPSchemaExtensionItem * * nf_extensions;
};

c_typedef struct ldap_nameform LDAPNameForm;

c_struct ldap_structurerule {
  int sr_ruleid;
  char * * sr_names;
  char * sr_desc;
  int sr_obsolete;
  char * sr_nameform;
  int sr_nsup_ruleids;
  int * sr_sup_ruleids;
  LDAPSchemaExtensionItem * * sr_extensions;
};

c_typedef struct ldap_structurerule LDAPStructureRule;

c_proto extern const char * ldap_syntax2name(LDAPSyntax * syn);

c_proto extern const char * ldap_matchingrule2name(LDAPMatchingRule * mr);

c_proto extern const char * ldap_matchingruleuse2name(LDAPMatchingRuleUse * mru);

c_proto extern const char * ldap_attributetype2name(LDAPAttributeType * at);

c_proto extern const char * ldap_objectclass2name(LDAPObjectClass * oc);

c_proto extern const char * ldap_contentrule2name(LDAPContentRule * cr);

c_proto extern const char * ldap_nameform2name(LDAPNameForm * nf);

c_proto extern const char * ldap_structurerule2name(LDAPStructureRule * sr);

c_proto extern void ldap_syntax_free(LDAPSyntax * syn);

c_proto extern void ldap_matchingrule_free(LDAPMatchingRule * mr);

c_proto extern void ldap_matchingruleuse_free(LDAPMatchingRuleUse * mr);

c_proto extern void ldap_attributetype_free(LDAPAttributeType * at);

c_proto extern void ldap_objectclass_free(LDAPObjectClass * oc);

c_proto extern void ldap_contentrule_free(LDAPContentRule * cr);

c_proto extern void ldap_nameform_free(LDAPNameForm * nf);

c_proto extern void ldap_structurerule_free(LDAPStructureRule * sr);

c_proto extern LDAPStructureRule * ldap_str2structurerule(const char * s, int * code, const char * * errp, const unsigned int flags);

c_proto extern LDAPNameForm * ldap_str2nameform(const char * s, int * code, const char * * errp, const unsigned int flags);

c_proto extern LDAPContentRule * ldap_str2contentrule(const char * s, int * code, const char * * errp, const unsigned int flags);

c_proto extern LDAPObjectClass * ldap_str2objectclass(const char * s, int * code, const char * * errp, const unsigned int flags);

c_proto extern LDAPAttributeType * ldap_str2attributetype(const char * s, int * code, const char * * errp, const unsigned int flags);

c_proto extern LDAPSyntax * ldap_str2syntax(const char * s, int * code, const char * * errp, const unsigned int flags);

c_proto extern LDAPMatchingRule * ldap_str2matchingrule(const char * s, int * code, const char * * errp, const unsigned int flags);

c_proto extern LDAPMatchingRuleUse * ldap_str2matchingruleuse(const char * s, int * code, const char * * errp, const unsigned int flags);

c_proto extern char * ldap_structurerule2str(LDAPStructureRule * sr);

c_proto extern struct berval * ldap_structurerule2bv(LDAPStructureRule * sr, struct berval * bv);

c_proto extern char * ldap_nameform2str(LDAPNameForm * nf);

c_proto extern struct berval * ldap_nameform2bv(LDAPNameForm * nf, struct berval * bv);

c_proto extern char * ldap_contentrule2str(LDAPContentRule * cr);

c_proto extern struct berval * ldap_contentrule2bv(LDAPContentRule * cr, struct berval * bv);

c_proto extern char * ldap_objectclass2str(LDAPObjectClass * oc);

c_proto extern struct berval * ldap_objectclass2bv(LDAPObjectClass * oc, struct berval * bv);

c_proto extern char * ldap_attributetype2str(LDAPAttributeType * at);

c_proto extern struct berval * ldap_attributetype2bv(LDAPAttributeType * at, struct berval * bv);

c_proto extern char * ldap_syntax2str(LDAPSyntax * syn);

c_proto extern struct berval * ldap_syntax2bv(LDAPSyntax * syn, struct berval * bv);

c_proto extern char * ldap_matchingrule2str(LDAPMatchingRule * mr);

c_proto extern struct berval * ldap_matchingrule2bv(LDAPMatchingRule * mr, struct berval * bv);

c_proto extern char * ldap_matchingruleuse2str(LDAPMatchingRuleUse * mru);

c_proto extern struct berval * ldap_matchingruleuse2bv(LDAPMatchingRuleUse * mru, struct berval * bv);

c_pp "extern char * ldap_scherr2str(int) __attribute__((const));"
c_proto extern char * ldap_scherr2str(int code);

c_global static const char EndOfInput[13] = "end of input";

c_fn static const char * choose_name(char * * names, const char * fallback) {
  return (names != ((void *)0) && names[0] != ((void *)0)) ? names[0] : fallback;
}

c_fn const char * ldap_syntax2name(LDAPSyntax * syn) {
  if (!syn)
    return ((void *)0);
  return (syn->syn_oid);
}

c_fn const char * ldap_matchingrule2name(LDAPMatchingRule * mr) {
  if (!mr)
    return ((void *)0);
  return (choose_name(mr->mr_names, mr->mr_oid));
}

c_fn const char * ldap_matchingruleuse2name(LDAPMatchingRuleUse * mru) {
  if (!mru)
    return ((void *)0);
  return (choose_name(mru->mru_names, mru->mru_oid));
}

c_fn const char * ldap_attributetype2name(LDAPAttributeType * at) {
  if (!at)
    return ((void *)0);
  return (choose_name(at->at_names, at->at_oid));
}

c_fn const char * ldap_objectclass2name(LDAPObjectClass * oc) {
  if (!oc)
    return ((void *)0);
  return (choose_name(oc->oc_names, oc->oc_oid));
}

c_fn const char * ldap_contentrule2name(LDAPContentRule * cr) {
  if (!cr)
    return ((void *)0);
  return (choose_name(cr->cr_names, cr->cr_oid));
}

c_fn const char * ldap_nameform2name(LDAPNameForm * nf) {
  if (!nf)
    return ((void *)0);
  return (choose_name(nf->nf_names, nf->nf_oid));
}

c_fn const char * ldap_structurerule2name(LDAPStructureRule * sr) {
  if (!sr)
    return ((void *)0);
  return (choose_name(sr->sr_names, ((void *)0)));
}

c_struct safe_string {
  char * val;
  ber_len_t size;
  ber_len_t pos;
  int at_whsp;
};

c_typedef struct safe_string safe_string;

c_fn static safe_string * new_safe_string(int size) {
  safe_string * ss;
  ss = (ber_memalloc_x(((sizeof(safe_string))), ((void *)0)));
  if (!ss)
    return (((void *)0));
  ss->val = (ber_memalloc_x((size), ((void *)0)));
  if (!ss->val) {
    (ber_memfree_x((ss), ((void *)0)));
    return (((void *)0));
  }
  ss->size = size;
  ss->pos = 0;
  ss->at_whsp = 0;
  return ss;
}

c_fn static void safe_string_free(safe_string * ss) {
  if (!ss)
    return;
  (ber_memfree_x((ss->val), ((void *)0)));
  (ber_memfree_x((ss), ((void *)0)));
}

c_fn static char * safe_strdup(safe_string * ss) {
  char * ret = (ber_memalloc_x((ss->pos + 1), ((void *)0)));
  if (!ret)
    return ((void *)0);
  (memmove(((ret)), ((ss->val)), ((ss->pos))));
  ret[ss->pos] = '\x00';
  return ret;
}

c_fn static int append_to_safe_string(safe_string * ss, char * s) {
  int l = strlen(s);
  char * temp;
  if (!ss->val)
    return -1;
  if (ss->pos + l >= ss->size - 1) {
    ss->size *= 2;
    if (ss->pos + l >= ss->size - 1) {
      ss->size = ss->pos + l + 1;
    }
    temp = (ber_memrealloc_x((ss->val), (ss->size), ((void *)0)));
    if (!temp) {
      (ber_memfree_x((ss->val), ((void *)0)));
      return -1;
    }
    ss->val = temp;
  }
  strncpy(&ss->val[ss->pos], s, l);
  ss->pos += l;
  if (ss->pos > 0 && ((ss->val[ss->pos - 1]) == ' ' || (ss->val[ss->pos - 1]) == '\x09' || (ss->val[ss->pos - 1]) == '\x0a'))
    ss->at_whsp = 1;
  else
    ss->at_whsp = 0;
  return 0;
}

c_fn static int print_literal(safe_string * ss, char * s) {
  return (append_to_safe_string(ss, s));
}

c_fn static int print_whsp(safe_string * ss) {
  if (ss->at_whsp)
    return (append_to_safe_string(ss, ""));
  else
    return (append_to_safe_string(ss, " "));
}

c_fn static int print_numericoid(safe_string * ss, char * s) {
  if (s)
    return (append_to_safe_string(ss, s));
  else
    return (append_to_safe_string(ss, ""));
}

c_fn static int print_qdstring(safe_string * ss, char * s) {
  print_whsp(ss);
  print_literal(ss, "'");
  append_to_safe_string(ss, s);
  print_literal(ss, "'");
  return (print_whsp(ss));
}

c_fn static int print_qdescr(safe_string * ss, char * s) {
  print_whsp(ss);
  print_literal(ss, "'");
  append_to_safe_string(ss, s);
  print_literal(ss, "'");
  return (print_whsp(ss));
}

c_fn static int print_qdescrlist(safe_string * ss, char * * sa) {
  char * * sp;
  int ret = 0;
  for (sp = sa; *sp; sp++) {
    ret = print_qdescr(ss, *sp);
  }
  return (ret);
}

c_fn static int print_qdescrs(safe_string * ss, char * * sa) {
  if (!sa[0] || (sa[0] && sa[1])) {
    print_whsp(ss);
    print_literal(ss, "(");
    print_qdescrlist(ss, sa);
    print_literal(ss, ")");
    return (print_whsp(ss));
  } else {
    return (print_qdescr(ss, *sa));
  }
}

c_fn static int print_woid(safe_string * ss, char * s) {
  print_whsp(ss);
  append_to_safe_string(ss, s);
  return print_whsp(ss);
}

c_fn static int print_oidlist(safe_string * ss, char * * sa) {
  char * * sp;
  for (sp = sa; *(sp + 1); sp++) {
    print_woid(ss, *sp);
    print_literal(ss, "$");
  }
  return (print_woid(ss, *sp));
}

c_fn static int print_oids(safe_string * ss, char * * sa) {
  if (!sa || !sa[0]) {
    return 0;
  }
  if (sa[0] && sa[1]) {
    print_literal(ss, "(");
    print_oidlist(ss, sa);
    print_whsp(ss);
    return (print_literal(ss, ")"));
  } else {
    return (print_woid(ss, *sa));
  }
}

c_fn static int print_noidlen(safe_string * ss, char * s, int l) {
  char buf[64];
  int ret;
  ret = print_numericoid(ss, s);
  if (l) {
    snprintf(buf, (sizeof(buf)), "{%d}", l);
    ret = print_literal(ss, buf);
  }
  return (ret);
}

c_fn static int print_ruleid(safe_string * ss, int rid) {
  char buf[64];
  snprintf(buf, (sizeof(buf)), "%d", rid);
  return print_literal(ss, buf);
}

c_fn static int print_ruleids(safe_string * ss, int n, int * rids) {
  int i;
  if (n == 1) {
    print_ruleid(ss, rids[0]);
    return print_whsp(ss);
  } else {
    print_literal(ss, "(");
    for (i = 0; i < n; i++) {
      print_whsp(ss);
      print_ruleid(ss, rids[i]);
    }
    print_whsp(ss);
    return print_literal(ss, ")");
  }
}

c_fn static int print_extensions(safe_string * ss, LDAPSchemaExtensionItem * * extensions) {
  LDAPSchemaExtensionItem * * ext;
  if (extensions) {
    print_whsp(ss);
    for (ext = extensions; *ext != ((void *)0); ext++) {
      print_literal(ss, (*ext)->lsei_name);
      print_whsp(ss);
      print_qdescrs(ss, (*ext)->lsei_values);
      print_whsp(ss);
    }
  }
  return 0;
}

c_fn char * ldap_syntax2str(LDAPSyntax * syn) {
  struct berval bv;
  if (ldap_syntax2bv(syn, &bv))
    return (bv.bv_val);
  else
    return ((void *)0);
}

c_fn struct berval * ldap_syntax2bv(LDAPSyntax * syn, struct berval * bv) {
  safe_string * ss;
  if (!syn || !bv)
    return ((void *)0);
  ss = new_safe_string(256);
  if (!ss)
    return ((void *)0);
  print_literal(ss, "(");
  print_whsp(ss);
  print_numericoid(ss, syn->syn_oid);
  print_whsp(ss);
  if (syn->syn_desc) {
    print_literal(ss, "DESC");
    print_qdstring(ss, syn->syn_desc);
  }
  print_whsp(ss);
  print_extensions(ss, syn->syn_extensions);
  print_literal(ss, ")");
  bv->bv_val = safe_strdup(ss);
  bv->bv_len = ss->pos;
  safe_string_free(ss);
  return (bv);
}

c_fn char * ldap_matchingrule2str(LDAPMatchingRule * mr) {
  struct berval bv;
  if (ldap_matchingrule2bv(mr, &bv))
    return (bv.bv_val);
  else
    return ((void *)0);
}

c_fn struct berval * ldap_matchingrule2bv(LDAPMatchingRule * mr, struct berval * bv) {
  safe_string * ss;
  if (!mr || !bv)
    return ((void *)0);
  ss = new_safe_string(256);
  if (!ss)
    return ((void *)0);
  print_literal(ss, "(");
  print_whsp(ss);
  print_numericoid(ss, mr->mr_oid);
  print_whsp(ss);
  if (mr->mr_names) {
    print_literal(ss, "NAME");
    print_qdescrs(ss, mr->mr_names);
  }
  if (mr->mr_desc) {
    print_literal(ss, "DESC");
    print_qdstring(ss, mr->mr_desc);
  }
  if (mr->mr_obsolete) {
    print_literal(ss, "OBSOLETE");
    print_whsp(ss);
  }
  if (mr->mr_syntax_oid) {
    print_literal(ss, "SYNTAX");
    print_whsp(ss);
    print_literal(ss, mr->mr_syntax_oid);
    print_whsp(ss);
  }
  print_whsp(ss);
  print_extensions(ss, mr->mr_extensions);
  print_literal(ss, ")");
  bv->bv_val = safe_strdup(ss);
  bv->bv_len = ss->pos;
  safe_string_free(ss);
  return (bv);
}

c_fn char * ldap_matchingruleuse2str(LDAPMatchingRuleUse * mru) {
  struct berval bv;
  if (ldap_matchingruleuse2bv(mru, &bv))
    return (bv.bv_val);
  else
    return ((void *)0);
}

c_fn struct berval * ldap_matchingruleuse2bv(LDAPMatchingRuleUse * mru, struct berval * bv) {
  safe_string * ss;
  if (!mru || !bv)
    return ((void *)0);
  ss = new_safe_string(256);
  if (!ss)
    return ((void *)0);
  print_literal(ss, "(");
  print_whsp(ss);
  print_numericoid(ss, mru->mru_oid);
  print_whsp(ss);
  if (mru->mru_names) {
    print_literal(ss, "NAME");
    print_qdescrs(ss, mru->mru_names);
  }
  if (mru->mru_desc) {
    print_literal(ss, "DESC");
    print_qdstring(ss, mru->mru_desc);
  }
  if (mru->mru_obsolete) {
    print_literal(ss, "OBSOLETE");
    print_whsp(ss);
  }
  if (mru->mru_applies_oids) {
    print_literal(ss, "APPLIES");
    print_whsp(ss);
    print_oids(ss, mru->mru_applies_oids);
    print_whsp(ss);
  }
  print_whsp(ss);
  print_extensions(ss, mru->mru_extensions);
  print_literal(ss, ")");
  bv->bv_val = safe_strdup(ss);
  bv->bv_len = ss->pos;
  safe_string_free(ss);
  return (bv);
}

c_fn char * ldap_objectclass2str(LDAPObjectClass * oc) {
  struct berval bv;
  if (ldap_objectclass2bv(oc, &bv))
    return (bv.bv_val);
  else
    return ((void *)0);
}

c_fn struct berval * ldap_objectclass2bv(LDAPObjectClass * oc, struct berval * bv) {
  safe_string * ss;
  if (!oc || !bv)
    return ((void *)0);
  ss = new_safe_string(256);
  if (!ss)
    return ((void *)0);
  print_literal(ss, "(");
  print_whsp(ss);
  print_numericoid(ss, oc->oc_oid);
  print_whsp(ss);
  if (oc->oc_names) {
    print_literal(ss, "NAME");
    print_qdescrs(ss, oc->oc_names);
  }
  if (oc->oc_desc) {
    print_literal(ss, "DESC");
    print_qdstring(ss, oc->oc_desc);
  }
  if (oc->oc_obsolete) {
    print_literal(ss, "OBSOLETE");
    print_whsp(ss);
  }
  if (oc->oc_sup_oids) {
    print_literal(ss, "SUP");
    print_whsp(ss);
    print_oids(ss, oc->oc_sup_oids);
    print_whsp(ss);
  }
  switch (oc->oc_kind) {
  case 0:
    print_literal(ss, "ABSTRACT");
  break;
  case 1:
    print_literal(ss, "STRUCTURAL");
  break;
  case 2:
    print_literal(ss, "AUXILIARY");
  break;
  default:
    print_literal(ss, "KIND-UNKNOWN");
  break;
  }
  print_whsp(ss);
  if (oc->oc_at_oids_must) {
    print_literal(ss, "MUST");
    print_whsp(ss);
    print_oids(ss, oc->oc_at_oids_must);
    print_whsp(ss);
  }
  if (oc->oc_at_oids_may) {
    print_literal(ss, "MAY");
    print_whsp(ss);
    print_oids(ss, oc->oc_at_oids_may);
    print_whsp(ss);
  }
  print_whsp(ss);
  print_extensions(ss, oc->oc_extensions);
  print_literal(ss, ")");
  bv->bv_val = safe_strdup(ss);
  bv->bv_len = ss->pos;
  safe_string_free(ss);
  return (bv);
}

c_fn char * ldap_contentrule2str(LDAPContentRule * cr) {
  struct berval bv;
  if (ldap_contentrule2bv(cr, &bv))
    return (bv.bv_val);
  else
    return ((void *)0);
}

c_fn struct berval * ldap_contentrule2bv(LDAPContentRule * cr, struct berval * bv) {
  safe_string * ss;
  if (!cr || !bv)
    return ((void *)0);
  ss = new_safe_string(256);
  if (!ss)
    return ((void *)0);
  print_literal(ss, "(");
  print_whsp(ss);
  print_numericoid(ss, cr->cr_oid);
  print_whsp(ss);
  if (cr->cr_names) {
    print_literal(ss, "NAME");
    print_qdescrs(ss, cr->cr_names);
  }
  if (cr->cr_desc) {
    print_literal(ss, "DESC");
    print_qdstring(ss, cr->cr_desc);
  }
  if (cr->cr_obsolete) {
    print_literal(ss, "OBSOLETE");
    print_whsp(ss);
  }
  if (cr->cr_oc_oids_aux) {
    print_literal(ss, "AUX");
    print_whsp(ss);
    print_oids(ss, cr->cr_oc_oids_aux);
    print_whsp(ss);
  }
  if (cr->cr_at_oids_must) {
    print_literal(ss, "MUST");
    print_whsp(ss);
    print_oids(ss, cr->cr_at_oids_must);
    print_whsp(ss);
  }
  if (cr->cr_at_oids_may) {
    print_literal(ss, "MAY");
    print_whsp(ss);
    print_oids(ss, cr->cr_at_oids_may);
    print_whsp(ss);
  }
  if (cr->cr_at_oids_not) {
    print_literal(ss, "NOT");
    print_whsp(ss);
    print_oids(ss, cr->cr_at_oids_not);
    print_whsp(ss);
  }
  print_whsp(ss);
  print_extensions(ss, cr->cr_extensions);
  print_literal(ss, ")");
  bv->bv_val = safe_strdup(ss);
  bv->bv_len = ss->pos;
  safe_string_free(ss);
  return (bv);
}

c_fn char * ldap_structurerule2str(LDAPStructureRule * sr) {
  struct berval bv;
  if (ldap_structurerule2bv(sr, &bv))
    return (bv.bv_val);
  else
    return ((void *)0);
}

c_fn struct berval * ldap_structurerule2bv(LDAPStructureRule * sr, struct berval * bv) {
  safe_string * ss;
  if (!sr || !bv)
    return ((void *)0);
  ss = new_safe_string(256);
  if (!ss)
    return ((void *)0);
  print_literal(ss, "(");
  print_whsp(ss);
  print_ruleid(ss, sr->sr_ruleid);
  print_whsp(ss);
  if (sr->sr_names) {
    print_literal(ss, "NAME");
    print_qdescrs(ss, sr->sr_names);
  }
  if (sr->sr_desc) {
    print_literal(ss, "DESC");
    print_qdstring(ss, sr->sr_desc);
  }
  if (sr->sr_obsolete) {
    print_literal(ss, "OBSOLETE");
    print_whsp(ss);
  }
  print_literal(ss, "FORM");
  print_whsp(ss);
  print_woid(ss, sr->sr_nameform);
  print_whsp(ss);
  if (sr->sr_nsup_ruleids) {
    print_literal(ss, "SUP");
    print_whsp(ss);
    print_ruleids(ss, sr->sr_nsup_ruleids, sr->sr_sup_ruleids);
    print_whsp(ss);
  }
  print_whsp(ss);
  print_extensions(ss, sr->sr_extensions);
  print_literal(ss, ")");
  bv->bv_val = safe_strdup(ss);
  bv->bv_len = ss->pos;
  safe_string_free(ss);
  return (bv);
}

c_fn char * ldap_nameform2str(LDAPNameForm * nf) {
  struct berval bv;
  if (ldap_nameform2bv(nf, &bv))
    return (bv.bv_val);
  else
    return ((void *)0);
}

c_fn struct berval * ldap_nameform2bv(LDAPNameForm * nf, struct berval * bv) {
  safe_string * ss;
  if (!nf || !bv)
    return ((void *)0);
  ss = new_safe_string(256);
  if (!ss)
    return ((void *)0);
  print_literal(ss, "(");
  print_whsp(ss);
  print_numericoid(ss, nf->nf_oid);
  print_whsp(ss);
  if (nf->nf_names) {
    print_literal(ss, "NAME");
    print_qdescrs(ss, nf->nf_names);
  }
  if (nf->nf_desc) {
    print_literal(ss, "DESC");
    print_qdstring(ss, nf->nf_desc);
  }
  if (nf->nf_obsolete) {
    print_literal(ss, "OBSOLETE");
    print_whsp(ss);
  }
  print_literal(ss, "OC");
  print_whsp(ss);
  print_woid(ss, nf->nf_objectclass);
  print_whsp(ss);
  if (nf->nf_at_oids_must) {
    print_literal(ss, "MUST");
    print_whsp(ss);
    print_oids(ss, nf->nf_at_oids_must);
    print_whsp(ss);
  }
  if (nf->nf_at_oids_may) {
    print_literal(ss, "MAY");
    print_whsp(ss);
    print_oids(ss, nf->nf_at_oids_may);
    print_whsp(ss);
  }
  print_whsp(ss);
  print_extensions(ss, nf->nf_extensions);
  print_literal(ss, ")");
  bv->bv_val = safe_strdup(ss);
  bv->bv_len = ss->pos;
  safe_string_free(ss);
  return (bv);
}

c_fn char * ldap_attributetype2str(LDAPAttributeType * at) {
  struct berval bv;
  if (ldap_attributetype2bv(at, &bv))
    return (bv.bv_val);
  else
    return ((void *)0);
}

c_fn struct berval * ldap_attributetype2bv(LDAPAttributeType * at, struct berval * bv) {
  safe_string * ss;
  if (!at || !bv)
    return ((void *)0);
  ss = new_safe_string(256);
  if (!ss)
    return ((void *)0);
  print_literal(ss, "(");
  print_whsp(ss);
  print_numericoid(ss, at->at_oid);
  print_whsp(ss);
  if (at->at_names) {
    print_literal(ss, "NAME");
    print_qdescrs(ss, at->at_names);
  }
  if (at->at_desc) {
    print_literal(ss, "DESC");
    print_qdstring(ss, at->at_desc);
  }
  if (at->at_obsolete) {
    print_literal(ss, "OBSOLETE");
    print_whsp(ss);
  }
  if (at->at_sup_oid) {
    print_literal(ss, "SUP");
    print_woid(ss, at->at_sup_oid);
  }
  if (at->at_equality_oid) {
    print_literal(ss, "EQUALITY");
    print_woid(ss, at->at_equality_oid);
  }
  if (at->at_ordering_oid) {
    print_literal(ss, "ORDERING");
    print_woid(ss, at->at_ordering_oid);
  }
  if (at->at_substr_oid) {
    print_literal(ss, "SUBSTR");
    print_woid(ss, at->at_substr_oid);
  }
  if (at->at_syntax_oid) {
    print_literal(ss, "SYNTAX");
    print_whsp(ss);
    print_noidlen(ss, at->at_syntax_oid, at->at_syntax_len);
    print_whsp(ss);
  }
  if (at->at_single_value == 1) {
    print_literal(ss, "SINGLE-VALUE");
    print_whsp(ss);
  }
  if (at->at_collective == 1) {
    print_literal(ss, "COLLECTIVE");
    print_whsp(ss);
  }
  if (at->at_no_user_mod == 1) {
    print_literal(ss, "NO-USER-MODIFICATION");
    print_whsp(ss);
  }
  if (at->at_usage != 0) {
    print_literal(ss, "USAGE");
    print_whsp(ss);
    switch (at->at_usage) {
    case 1:
      print_literal(ss, "directoryOperation");
    break;
    case 2:
      print_literal(ss, "distributedOperation");
    break;
    case 3:
      print_literal(ss, "dSAOperation");
    break;
    default:
      print_literal(ss, "UNKNOWN");
    break;
    }
  }
  print_whsp(ss);
  print_extensions(ss, at->at_extensions);
  print_literal(ss, ")");
  bv->bv_val = safe_strdup(ss);
  bv->bv_len = ss->pos;
  safe_string_free(ss);
  return (bv);
}

c_enum tk_t {
  TK_NOENDQUOTE = -2,
  TK_OUTOFMEM = -1,
  TK_EOS = 0,
  TK_UNEXPCHAR = 1,
  TK_BAREWORD = 2,
  TK_QDSTRING = 3,
  TK_LEFTPAREN = 4,
  TK_RIGHTPAREN = 5,
  TK_DOLLAR = 6,
  TK_QDESCR = 3
};

c_typedef enum tk_t tk_t;

c_fn static tk_t get_token(const char * * sp, char * * token_val) {
  tk_t kind;
  const char * p;
  const char * q;
  char * res;
  *token_val = ((void *)0);
  switch (**sp) {
  case '\x00':
    kind = TK_EOS;
  break;
  case '(':
    kind = TK_LEFTPAREN;
  (*sp)++;
  break;
  case ')':
    kind = TK_RIGHTPAREN;
  (*sp)++;
  break;
  case '$':
    kind = TK_DOLLAR;
  (*sp)++;
  break;
  case '\x27':
    kind = TK_QDSTRING;
  (*sp)++;
  p = *sp;
  while (**sp != '\x27' && **sp != '\x00')
    (*sp)++;
  if (**sp == '\x27') {
    q = *sp;
    res = (ber_memalloc_x((q - p + 1), ((void *)0)));
    if (!res) {
      kind = TK_OUTOFMEM;
    } else {
      strncpy(res, p, q - p);
      res[q - p] = '\x00';
      *token_val = res;
    }
    (*sp)++;
  } else {
    kind = TK_NOENDQUOTE;
  }
  break;
  default:
    kind = TK_BAREWORD;
  p = *sp;
  while (!((**sp) == ' ' || (**sp) == '\x09' || (**sp) == '\x0a') && **sp != '(' && **sp != ')' && **sp != '$' && **sp != '\x27' && **sp != '{' && **sp != '\x00')
    (*sp)++;
  q = *sp;
  res = (ber_memalloc_x((q - p + 1), ((void *)0)));
  if (!res) {
    kind = TK_OUTOFMEM;
  } else {
    strncpy(res, p, q - p);
    res[q - p] = '\x00';
    *token_val = res;
  }
  break;
  }
  return kind;
}

c_fn static void parse_whsp(const char * * sp) {
  while (**sp && ((**sp) == ' ' || (**sp) == '\x09' || (**sp) == '\x0a'))
    (*sp)++;
}

c_fn char * ldap_int_parse_numericoid(const char * * sp, int * code, const int flags) {
  char * res = ((void *)0);
  const char * start = *sp;
  int len;
  int quoted = 0;
  if (flags & 2U && **sp == '\x27') {
    quoted = 1;
    (*sp)++;
    start++;
  }
  while (**sp) {
    if (!((**sp) >= '0' && (**sp) <= '9')) {
      *code = 5;
      return ((void *)0);
    }
    (*sp)++;
    while (((**sp) >= '0' && (**sp) <= '9'))
      (*sp)++;
    if (**sp != '.')
      break;
    (*sp)++;
  }
  len = *sp - start;
  if (flags & 2U && quoted) {
    if (**sp == '\x27') {
      (*sp)++;
    } else {
      *code = 2;
      return ((void *)0);
    }
  }
  if (flags & 128U) {
    res = (char *)start;
  } else {
    res = (ber_memalloc_x((len + 1), ((void *)0)));
    if (!res) {
      *code = 1;
      return (((void *)0));
    }
    strncpy(res, start, len);
    res[len] = '\x00';
  }
  return (res);
}

c_fn int ldap_int_parse_ruleid(const char * * sp, int * code, const int flags, int * ruleid) {
  *ruleid = 0;
  if (!((**sp) >= '0' && (**sp) <= '9')) {
    *code = 5;
    return -1;
  }
  *ruleid = (**sp) - '0';
  (*sp)++;
  while (((**sp) >= '0' && (**sp) <= '9')) {
    int digit = (**sp) - '0';
    if (*ruleid > (2147483647 - digit) / 10) {
      *code = 2;
      return -1;
    }
    *ruleid *= 10;
    *ruleid += digit;
    (*sp)++;
  }
  return 0;
}

c_fn static char * * parse_qdescrs(const char * * sp, int * code) {
  char * * res;
  char * * res1;
  tk_t kind;
  char * sval;
  int size;
  int pos;
  parse_whsp(sp);
  kind = get_token(sp, &sval);
  if (kind == TK_LEFTPAREN) {
    size = 3;
    res = (ber_memcalloc_x((3), ((sizeof(char *))), ((void *)0)));
    if (!res) {
      *code = 1;
      return ((void *)0);
    }
    pos = 0;
    while (1) {
      parse_whsp(sp);
      kind = get_token(sp, &sval);
      if (kind == TK_RIGHTPAREN)
        break;
      if (kind == TK_QDESCR) {
        if (pos == size - 2) {
          size++;
          res1 = (ber_memrealloc_x((res), (size * (sizeof(char *))), ((void *)0)));
          if (!res1) {
            (ber_memvfree_x((void * *)(res), ((void *)0)));
            (ber_memfree_x((sval), ((void *)0)));
            *code = 1;
            return (((void *)0));
          }
          res = res1;
        }
        res[pos++] = sval;
        res[pos] = ((void *)0);
        parse_whsp(sp);
      } else {
        (ber_memvfree_x((void * *)(res), ((void *)0)));
        (ber_memfree_x((sval), ((void *)0)));
        *code = 2;
        return (((void *)0));
      }
    }
    parse_whsp(sp);
    return (res);
  } else
    if (kind == TK_QDESCR) {
      res = (ber_memcalloc_x((2), ((sizeof(char *))), ((void *)0)));
      if (!res) {
        *code = 1;
        return ((void *)0);
      }
      res[0] = sval;
      res[1] = ((void *)0);
      parse_whsp(sp);
      return res;
    } else {
      (ber_memfree_x((sval), ((void *)0)));
      *code = 6;
      return ((void *)0);
    }
}

c_fn static char * parse_woid(const char * * sp, int * code) {
  char * sval;
  tk_t kind;
  parse_whsp(sp);
  kind = get_token(sp, &sval);
  if (kind != TK_BAREWORD) {
    (ber_memfree_x((sval), ((void *)0)));
    *code = 2;
    return ((void *)0);
  }
  parse_whsp(sp);
  return sval;
}

c_fn static char * parse_noidlen(const char * * sp, int * code, int * len, int flags) {
  char * sval;
  const char * savepos;
  int quoted = 0;
  int allow_quoted = (flags & 2U);
  int allow_oidmacro = (flags & 16U);
  *len = 0;
  if (allow_quoted && **sp == '\x27') {
    quoted = 1;
    (*sp)++;
  }
  savepos = *sp;
  sval = ldap_int_parse_numericoid(sp, code, 0);
  if (!sval) {
    if (allow_oidmacro && *sp == savepos && *code == 5) {
      if (get_token(sp, &sval) != TK_BAREWORD) {
        if (sval != ((void *)0)) {
          (ber_memfree_x((sval), ((void *)0)));
        }
        return ((void *)0);
      }
    } else {
      return ((void *)0);
    }
  }
  if (**sp == '{') {
    (*sp)++;
    *len = atoi(*sp);
    while (((**sp) >= '0' && (**sp) <= '9'))
      (*sp)++;
    if (**sp != '}') {
      *code = 2;
      (ber_memfree_x((sval), ((void *)0)));
      return ((void *)0);
    }
    (*sp)++;
  }
  if (allow_quoted && quoted) {
    if (**sp == '\x27') {
      (*sp)++;
    } else {
      *code = 2;
      (ber_memfree_x((sval), ((void *)0)));
      return ((void *)0);
    }
  }
  return sval;
}

c_fn static char * * parse_oids(const char * * sp, int * code, const int allow_quoted) {
  char * * res;
  char * * res1;
  tk_t kind;
  char * sval;
  int size;
  int pos;
  parse_whsp(sp);
  kind = get_token(sp, &sval);
  if (kind == TK_LEFTPAREN) {
    size = 3;
    res = (ber_memcalloc_x((3), ((sizeof(char *))), ((void *)0)));
    if (!res) {
      *code = 1;
      return ((void *)0);
    }
    pos = 0;
    parse_whsp(sp);
    kind = get_token(sp, &sval);
    if (kind == TK_BAREWORD || (allow_quoted && kind == TK_QDSTRING)) {
      res[pos++] = sval;
      res[pos] = ((void *)0);
    } else
      if (kind == TK_RIGHTPAREN) {
        parse_whsp(sp);
        (ber_memfree_x((res), ((void *)0)));
        return ((void *)0);
      } else {
        *code = 2;
        (ber_memfree_x((sval), ((void *)0)));
        (ber_memvfree_x((void * *)(res), ((void *)0)));
        return ((void *)0);
      }
    parse_whsp(sp);
    while (1) {
      kind = get_token(sp, &sval);
      if (kind == TK_RIGHTPAREN)
        break;
      if (kind == TK_DOLLAR) {
        parse_whsp(sp);
        kind = get_token(sp, &sval);
        if (kind == TK_BAREWORD || (allow_quoted && kind == TK_QDSTRING)) {
          if (pos == size - 2) {
            size++;
            res1 = (ber_memrealloc_x((res), (size * (sizeof(char *))), ((void *)0)));
            if (!res1) {
              (ber_memfree_x((sval), ((void *)0)));
              (ber_memvfree_x((void * *)(res), ((void *)0)));
              *code = 1;
              return (((void *)0));
            }
            res = res1;
          }
          res[pos++] = sval;
          res[pos] = ((void *)0);
        } else {
          *code = 2;
          (ber_memfree_x((sval), ((void *)0)));
          (ber_memvfree_x((void * *)(res), ((void *)0)));
          return ((void *)0);
        }
        parse_whsp(sp);
      } else {
        *code = 2;
        (ber_memfree_x((sval), ((void *)0)));
        (ber_memvfree_x((void * *)(res), ((void *)0)));
        return ((void *)0);
      }
    }
    parse_whsp(sp);
    return (res);
  } else
    if (kind == TK_BAREWORD || (allow_quoted && kind == TK_QDSTRING)) {
      res = (ber_memcalloc_x((2), ((sizeof(char *))), ((void *)0)));
      if (!res) {
        (ber_memfree_x((sval), ((void *)0)));
        *code = 1;
        return ((void *)0);
      }
      res[0] = sval;
      res[1] = ((void *)0);
      parse_whsp(sp);
      return res;
    } else {
      (ber_memfree_x((sval), ((void *)0)));
      *code = 6;
      return ((void *)0);
    }
}

c_fn static int add_extension(LDAPSchemaExtensionItem * * * extensions, char * name, char * * values) {
  int n;
  LDAPSchemaExtensionItem * * tmp;
  LDAPSchemaExtensionItem * ext;
  ext = (ber_memcalloc_x((1), ((sizeof(LDAPSchemaExtensionItem))), ((void *)0)));
  if (!ext)
    return 1;
  ext->lsei_name = name;
  ext->lsei_values = values;
  if (!*extensions) {
    *extensions = (ber_memcalloc_x((2), ((sizeof(LDAPSchemaExtensionItem *))), ((void *)0)));
    if (!*extensions) {
      (ber_memfree_x((ext), ((void *)0)));
      return 1;
    }
    n = 0;
  } else {
    for (n = 0; (*extensions)[n] != ((void *)0); n++)
      ;
    tmp = (ber_memrealloc_x((*extensions), ((n + 2) * (sizeof(LDAPSchemaExtensionItem *))), ((void *)0)));
    if (!tmp) {
      (ber_memfree_x((ext), ((void *)0)));
      return 1;
    }
    *extensions = tmp;
  }
  (*extensions)[n] = ext;
  (*extensions)[n + 1] = ((void *)0);
  return 0;
}

c_fn static void free_extensions(LDAPSchemaExtensionItem * * extensions) {
  LDAPSchemaExtensionItem * * ext;
  if (extensions) {
    for (ext = extensions; *ext != ((void *)0); ext++) {
      (ber_memfree_x(((*ext)->lsei_name), ((void *)0)));
      (ber_memvfree_x((void * *)((*ext)->lsei_values), ((void *)0)));
      (ber_memfree_x((*ext), ((void *)0)));
    }
    (ber_memfree_x((extensions), ((void *)0)));
  }
}

c_fn void ldap_syntax_free(LDAPSyntax * syn) {
  if (!syn)
    return;
  (ber_memfree_x((syn->syn_oid), ((void *)0)));
  if (syn->syn_names)
    (ber_memvfree_x((void * *)(syn->syn_names), ((void *)0)));
  if (syn->syn_desc)
    (ber_memfree_x((syn->syn_desc), ((void *)0)));
  free_extensions(syn->syn_extensions);
  (ber_memfree_x((syn), ((void *)0)));
}

c_fn LDAPSyntax * ldap_str2syntax(const char * s, int * code, const char * * errp, const unsigned int flags) {
  tk_t kind;
  const char * ss = s;
  char * sval;
  int seen_name = 0;
  int seen_desc = 0;
  LDAPSyntax * syn;
  char * * ext_vals;
  if (!s) {
    *code = 10;
    *errp = "";
    return ((void *)0);
  }
  *errp = s;
  syn = (ber_memcalloc_x((1), ((sizeof(LDAPSyntax))), ((void *)0)));
  if (!syn) {
    *code = 1;
    return ((void *)0);
  }
  kind = get_token(&ss, &sval);
  if (kind != TK_LEFTPAREN) {
    (ber_memfree_x((sval), ((void *)0)));
    *code = 3;
    ldap_syntax_free(syn);
    return ((void *)0);
  }
  parse_whsp(&ss);
  syn->syn_oid = ldap_int_parse_numericoid(&ss, code, 0);
  if (!syn->syn_oid) {
    *errp = ss;
    ldap_syntax_free(syn);
    return ((void *)0);
  }
  parse_whsp(&ss);
  while (1) {
    kind = get_token(&ss, &sval);
    switch (kind) {
    case TK_EOS:
      *code = 4;
    *errp = EndOfInput;
    ldap_syntax_free(syn);
    return ((void *)0);
    case TK_RIGHTPAREN:
      return syn;
    case TK_BAREWORD:
      if (!strcasecmp(sval, "NAME")) {
        (ber_memfree_x((sval), ((void *)0)));
        if (seen_name) {
          *code = 9;
          *errp = ss;
          ldap_syntax_free(syn);
          return (((void *)0));
        }
        seen_name = 1;
        syn->syn_names = parse_qdescrs(&ss, code);
        if (!syn->syn_names) {
          if (*code != 1)
            *code = 6;
          *errp = ss;
          ldap_syntax_free(syn);
          return ((void *)0);
        }
      } else
        if (!strcasecmp(sval, "DESC")) {
          (ber_memfree_x((sval), ((void *)0)));
          if (seen_desc) {
            *code = 9;
            *errp = ss;
            ldap_syntax_free(syn);
            return (((void *)0));
          }
          seen_desc = 1;
          parse_whsp(&ss);
          kind = get_token(&ss, &sval);
          if (kind != TK_QDSTRING) {
            *code = 2;
            *errp = ss;
            (ber_memfree_x((sval), ((void *)0)));
            ldap_syntax_free(syn);
            return ((void *)0);
          }
          syn->syn_desc = sval;
          parse_whsp(&ss);
        } else
          if (sval[0] == 'X' && sval[1] == '-') {
            ext_vals = parse_qdescrs(&ss, code);
            if (!ext_vals) {
              *errp = ss;
              (ber_memfree_x((sval), ((void *)0)));
              ldap_syntax_free(syn);
              return ((void *)0);
            }
            if (add_extension(&syn->syn_extensions, sval, ext_vals)) {
              *code = 1;
              *errp = ss;
              (ber_memfree_x((sval), ((void *)0)));
              (ber_memvfree_x((void * *)(ext_vals), ((void *)0)));
              ldap_syntax_free(syn);
              return ((void *)0);
            }
          } else {
            *code = 2;
            *errp = ss;
            (ber_memfree_x((sval), ((void *)0)));
            ldap_syntax_free(syn);
            return ((void *)0);
          }
    break;
    default:
      *code = 2;
    *errp = ss;
    (ber_memfree_x((sval), ((void *)0)));
    ldap_syntax_free(syn);
    return ((void *)0);
    }
  }
}

c_fn void ldap_matchingrule_free(LDAPMatchingRule * mr) {
  if (!mr)
    return;
  (ber_memfree_x((mr->mr_oid), ((void *)0)));
  if (mr->mr_names)
    (ber_memvfree_x((void * *)(mr->mr_names), ((void *)0)));
  if (mr->mr_desc)
    (ber_memfree_x((mr->mr_desc), ((void *)0)));
  if (mr->mr_syntax_oid)
    (ber_memfree_x((mr->mr_syntax_oid), ((void *)0)));
  free_extensions(mr->mr_extensions);
  (ber_memfree_x((mr), ((void *)0)));
}

c_fn LDAPMatchingRule * ldap_str2matchingrule(const char * s, int * code, const char * * errp, const unsigned int flags) {
  tk_t kind;
  const char * ss = s;
  char * sval;
  int seen_name = 0;
  int seen_desc = 0;
  int seen_obsolete = 0;
  int seen_syntax = 0;
  LDAPMatchingRule * mr;
  char * * ext_vals;
  const char * savepos;
  if (!s) {
    *code = 10;
    *errp = "";
    return ((void *)0);
  }
  *errp = s;
  mr = (ber_memcalloc_x((1), ((sizeof(LDAPMatchingRule))), ((void *)0)));
  if (!mr) {
    *code = 1;
    return ((void *)0);
  }
  kind = get_token(&ss, &sval);
  if (kind != TK_LEFTPAREN) {
    *code = 3;
    (ber_memfree_x((sval), ((void *)0)));
    ldap_matchingrule_free(mr);
    return ((void *)0);
  }
  parse_whsp(&ss);
  savepos = ss;
  mr->mr_oid = ldap_int_parse_numericoid(&ss, code, flags);
  if (!mr->mr_oid) {
    if (flags & 1U) {
      ss = savepos;
      kind = get_token(&ss, &sval);
      if (kind == TK_BAREWORD) {
        if (!strcasecmp(sval, "NAME") || !strcasecmp(sval, "DESC") || !strcasecmp(sval, "OBSOLETE") || !strcasecmp(sval, "SYNTAX") || !strncasecmp(sval, "X-", 2)) {
          ss = savepos;
        } else {
        }
      }
      (ber_memfree_x((sval), ((void *)0)));
    } else {
      *errp = ss;
      ldap_matchingrule_free(mr);
      return ((void *)0);
    }
  }
  parse_whsp(&ss);
  while (1) {
    kind = get_token(&ss, &sval);
    switch (kind) {
    case TK_EOS:
      *code = 4;
    *errp = EndOfInput;
    ldap_matchingrule_free(mr);
    return ((void *)0);
    case TK_RIGHTPAREN:
      if (!seen_syntax) {
        *code = 11;
        ldap_matchingrule_free(mr);
        return ((void *)0);
      }
    return mr;
    case TK_BAREWORD:
      if (!strcasecmp(sval, "NAME")) {
        (ber_memfree_x((sval), ((void *)0)));
        if (seen_name) {
          *code = 9;
          *errp = ss;
          ldap_matchingrule_free(mr);
          return (((void *)0));
        }
        seen_name = 1;
        mr->mr_names = parse_qdescrs(&ss, code);
        if (!mr->mr_names) {
          if (*code != 1)
            *code = 6;
          *errp = ss;
          ldap_matchingrule_free(mr);
          return ((void *)0);
        }
      } else
        if (!strcasecmp(sval, "DESC")) {
          (ber_memfree_x((sval), ((void *)0)));
          if (seen_desc) {
            *code = 9;
            *errp = ss;
            ldap_matchingrule_free(mr);
            return (((void *)0));
          }
          seen_desc = 1;
          parse_whsp(&ss);
          kind = get_token(&ss, &sval);
          if (kind != TK_QDSTRING) {
            *code = 2;
            *errp = ss;
            (ber_memfree_x((sval), ((void *)0)));
            ldap_matchingrule_free(mr);
            return ((void *)0);
          }
          mr->mr_desc = sval;
          parse_whsp(&ss);
        } else
          if (!strcasecmp(sval, "OBSOLETE")) {
            (ber_memfree_x((sval), ((void *)0)));
            if (seen_obsolete) {
              *code = 9;
              *errp = ss;
              ldap_matchingrule_free(mr);
              return (((void *)0));
            }
            seen_obsolete = 1;
            mr->mr_obsolete = 1;
            parse_whsp(&ss);
          } else
            if (!strcasecmp(sval, "SYNTAX")) {
              (ber_memfree_x((sval), ((void *)0)));
              if (seen_syntax) {
                *code = 9;
                *errp = ss;
                ldap_matchingrule_free(mr);
                return (((void *)0));
              }
              seen_syntax = 1;
              parse_whsp(&ss);
              mr->mr_syntax_oid = ldap_int_parse_numericoid(&ss, code, flags);
              if (!mr->mr_syntax_oid) {
                *errp = ss;
                ldap_matchingrule_free(mr);
                return ((void *)0);
              }
              parse_whsp(&ss);
            } else
              if (sval[0] == 'X' && sval[1] == '-') {
                ext_vals = parse_qdescrs(&ss, code);
                if (!ext_vals) {
                  *errp = ss;
                  (ber_memfree_x((sval), ((void *)0)));
                  ldap_matchingrule_free(mr);
                  return ((void *)0);
                }
                if (add_extension(&mr->mr_extensions, sval, ext_vals)) {
                  *code = 1;
                  *errp = ss;
                  (ber_memfree_x((sval), ((void *)0)));
                  (ber_memvfree_x((void * *)(ext_vals), ((void *)0)));
                  ldap_matchingrule_free(mr);
                  return ((void *)0);
                }
              } else {
                *code = 2;
                *errp = ss;
                (ber_memfree_x((sval), ((void *)0)));
                ldap_matchingrule_free(mr);
                return ((void *)0);
              }
    break;
    default:
      *code = 2;
    *errp = ss;
    (ber_memfree_x((sval), ((void *)0)));
    ldap_matchingrule_free(mr);
    return ((void *)0);
    }
  }
}

c_fn void ldap_matchingruleuse_free(LDAPMatchingRuleUse * mru) {
  if (!mru)
    return;
  (ber_memfree_x((mru->mru_oid), ((void *)0)));
  if (mru->mru_names)
    (ber_memvfree_x((void * *)(mru->mru_names), ((void *)0)));
  if (mru->mru_desc)
    (ber_memfree_x((mru->mru_desc), ((void *)0)));
  if (mru->mru_applies_oids)
    (ber_memvfree_x((void * *)(mru->mru_applies_oids), ((void *)0)));
  free_extensions(mru->mru_extensions);
  (ber_memfree_x((mru), ((void *)0)));
}

c_fn LDAPMatchingRuleUse * ldap_str2matchingruleuse(const char * s, int * code, const char * * errp, const unsigned int flags) {
  tk_t kind;
  const char * ss = s;
  char * sval;
  int seen_name = 0;
  int seen_desc = 0;
  int seen_obsolete = 0;
  int seen_applies = 0;
  LDAPMatchingRuleUse * mru;
  char * * ext_vals;
  const char * savepos;
  if (!s) {
    *code = 10;
    *errp = "";
    return ((void *)0);
  }
  *errp = s;
  mru = (ber_memcalloc_x((1), ((sizeof(LDAPMatchingRuleUse))), ((void *)0)));
  if (!mru) {
    *code = 1;
    return ((void *)0);
  }
  kind = get_token(&ss, &sval);
  if (kind != TK_LEFTPAREN) {
    *code = 3;
    (ber_memfree_x((sval), ((void *)0)));
    ldap_matchingruleuse_free(mru);
    return ((void *)0);
  }
  parse_whsp(&ss);
  savepos = ss;
  mru->mru_oid = ldap_int_parse_numericoid(&ss, code, flags);
  if (!mru->mru_oid) {
    if (flags & 1U) {
      ss = savepos;
      kind = get_token(&ss, &sval);
      if (kind == TK_BAREWORD) {
        if (!strcasecmp(sval, "NAME") || !strcasecmp(sval, "DESC") || !strcasecmp(sval, "OBSOLETE") || !strcasecmp(sval, "APPLIES") || !strncasecmp(sval, "X-", 2)) {
          ss = savepos;
        } else {
        }
      }
      (ber_memfree_x((sval), ((void *)0)));
    } else {
      *errp = ss;
      ldap_matchingruleuse_free(mru);
      return ((void *)0);
    }
  }
  parse_whsp(&ss);
  while (1) {
    kind = get_token(&ss, &sval);
    switch (kind) {
    case TK_EOS:
      *code = 4;
    *errp = EndOfInput;
    ldap_matchingruleuse_free(mru);
    return ((void *)0);
    case TK_RIGHTPAREN:
      if (!seen_applies) {
        *code = 11;
        ldap_matchingruleuse_free(mru);
        return ((void *)0);
      }
    return mru;
    case TK_BAREWORD:
      if (!strcasecmp(sval, "NAME")) {
        (ber_memfree_x((sval), ((void *)0)));
        if (seen_name) {
          *code = 9;
          *errp = ss;
          ldap_matchingruleuse_free(mru);
          return (((void *)0));
        }
        seen_name = 1;
        mru->mru_names = parse_qdescrs(&ss, code);
        if (!mru->mru_names) {
          if (*code != 1)
            *code = 6;
          *errp = ss;
          ldap_matchingruleuse_free(mru);
          return ((void *)0);
        }
      } else
        if (!strcasecmp(sval, "DESC")) {
          (ber_memfree_x((sval), ((void *)0)));
          if (seen_desc) {
            *code = 9;
            *errp = ss;
            ldap_matchingruleuse_free(mru);
            return (((void *)0));
          }
          seen_desc = 1;
          parse_whsp(&ss);
          kind = get_token(&ss, &sval);
          if (kind != TK_QDSTRING) {
            *code = 2;
            *errp = ss;
            (ber_memfree_x((sval), ((void *)0)));
            ldap_matchingruleuse_free(mru);
            return ((void *)0);
          }
          mru->mru_desc = sval;
          parse_whsp(&ss);
        } else
          if (!strcasecmp(sval, "OBSOLETE")) {
            (ber_memfree_x((sval), ((void *)0)));
            if (seen_obsolete) {
              *code = 9;
              *errp = ss;
              ldap_matchingruleuse_free(mru);
              return (((void *)0));
            }
            seen_obsolete = 1;
            mru->mru_obsolete = 1;
            parse_whsp(&ss);
          } else
            if (!strcasecmp(sval, "APPLIES")) {
              (ber_memfree_x((sval), ((void *)0)));
              if (seen_applies) {
                *code = 9;
                *errp = ss;
                ldap_matchingruleuse_free(mru);
                return (((void *)0));
              }
              seen_applies = 1;
              mru->mru_applies_oids = parse_oids(&ss, code, flags);
              if (!mru->mru_applies_oids && *code != 0) {
                *errp = ss;
                ldap_matchingruleuse_free(mru);
                return ((void *)0);
              }
            } else
              if (sval[0] == 'X' && sval[1] == '-') {
                ext_vals = parse_qdescrs(&ss, code);
                if (!ext_vals) {
                  *errp = ss;
                  (ber_memfree_x((sval), ((void *)0)));
                  ldap_matchingruleuse_free(mru);
                  return ((void *)0);
                }
                if (add_extension(&mru->mru_extensions, sval, ext_vals)) {
                  *code = 1;
                  *errp = ss;
                  (ber_memfree_x((sval), ((void *)0)));
                  (ber_memvfree_x((void * *)(ext_vals), ((void *)0)));
                  ldap_matchingruleuse_free(mru);
                  return ((void *)0);
                }
              } else {
                *code = 2;
                *errp = ss;
                (ber_memfree_x((sval), ((void *)0)));
                ldap_matchingruleuse_free(mru);
                return ((void *)0);
              }
    break;
    default:
      *code = 2;
    *errp = ss;
    (ber_memfree_x((sval), ((void *)0)));
    ldap_matchingruleuse_free(mru);
    return ((void *)0);
    }
  }
}

c_fn void ldap_attributetype_free(LDAPAttributeType * at) {
  if (!at)
    return;
  (ber_memfree_x((at->at_oid), ((void *)0)));
  if (at->at_names)
    (ber_memvfree_x((void * *)(at->at_names), ((void *)0)));
  if (at->at_desc)
    (ber_memfree_x((at->at_desc), ((void *)0)));
  if (at->at_sup_oid)
    (ber_memfree_x((at->at_sup_oid), ((void *)0)));
  if (at->at_equality_oid)
    (ber_memfree_x((at->at_equality_oid), ((void *)0)));
  if (at->at_ordering_oid)
    (ber_memfree_x((at->at_ordering_oid), ((void *)0)));
  if (at->at_substr_oid)
    (ber_memfree_x((at->at_substr_oid), ((void *)0)));
  if (at->at_syntax_oid)
    (ber_memfree_x((at->at_syntax_oid), ((void *)0)));
  free_extensions(at->at_extensions);
  (ber_memfree_x((at), ((void *)0)));
}

c_fn LDAPAttributeType * ldap_str2attributetype(const char * s, int * code, const char * * errp, const unsigned int flags) {
  tk_t kind;
  const char * ss = s;
  char * sval;
  int seen_name = 0;
  int seen_desc = 0;
  int seen_obsolete = 0;
  int seen_sup = 0;
  int seen_equality = 0;
  int seen_ordering = 0;
  int seen_substr = 0;
  int seen_syntax = 0;
  int seen_usage = 0;
  LDAPAttributeType * at;
  char * * ext_vals;
  const char * savepos;
  if (!s) {
    *code = 10;
    *errp = "";
    return ((void *)0);
  }
  *errp = s;
  at = (ber_memcalloc_x((1), ((sizeof(LDAPAttributeType))), ((void *)0)));
  if (!at) {
    *code = 1;
    return ((void *)0);
  }
  kind = get_token(&ss, &sval);
  if (kind != TK_LEFTPAREN) {
    *code = 3;
    (ber_memfree_x((sval), ((void *)0)));
    ldap_attributetype_free(at);
    return ((void *)0);
  }
  parse_whsp(&ss);
  savepos = ss;
  at->at_oid = ldap_int_parse_numericoid(&ss, code, 0);
  if (!at->at_oid) {
    if ((flags & (1U | 16U)) && (ss == savepos)) {
      ss = savepos;
      kind = get_token(&ss, &sval);
      if (kind == TK_BAREWORD) {
        if (!strcasecmp(sval, "NAME") || !strcasecmp(sval, "DESC") || !strcasecmp(sval, "OBSOLETE") || !strcasecmp(sval, "SUP") || !strcasecmp(sval, "EQUALITY") || !strcasecmp(sval, "ORDERING") || !strcasecmp(sval, "SUBSTR") || !strcasecmp(sval, "SYNTAX") || !strcasecmp(sval, "SINGLE-VALUE") || !strcasecmp(sval, "COLLECTIVE") || !strcasecmp(sval, "NO-USER-MODIFICATION") || !strcasecmp(sval, "USAGE") || !strncasecmp(sval, "X-", 2)) {
          ss = savepos;
        } else
          if (flags & 16U) {
            int len = ss - savepos;
            at->at_oid = (ber_memalloc_x((len + 1), ((void *)0)));
            if (!at->at_oid) {
              ldap_attributetype_free(at);
              return ((void *)0);
            }
            strncpy(at->at_oid, savepos, len);
            at->at_oid[len] = 0;
          }
      }
      (ber_memfree_x((sval), ((void *)0)));
    } else {
      *errp = ss;
      ldap_attributetype_free(at);
      return ((void *)0);
    }
  }
  parse_whsp(&ss);
  while (1) {
    kind = get_token(&ss, &sval);
    switch (kind) {
    case TK_EOS:
      *code = 4;
    *errp = EndOfInput;
    ldap_attributetype_free(at);
    return ((void *)0);
    case TK_RIGHTPAREN:
      return at;
    case TK_BAREWORD:
      if (!strcasecmp(sval, "NAME")) {
        (ber_memfree_x((sval), ((void *)0)));
        if (seen_name) {
          *code = 9;
          *errp = ss;
          ldap_attributetype_free(at);
          return (((void *)0));
        }
        seen_name = 1;
        at->at_names = parse_qdescrs(&ss, code);
        if (!at->at_names) {
          if (*code != 1)
            *code = 6;
          *errp = ss;
          ldap_attributetype_free(at);
          return ((void *)0);
        }
      } else
        if (!strcasecmp(sval, "DESC")) {
          (ber_memfree_x((sval), ((void *)0)));
          if (seen_desc) {
            *code = 9;
            *errp = ss;
            ldap_attributetype_free(at);
            return (((void *)0));
          }
          seen_desc = 1;
          parse_whsp(&ss);
          kind = get_token(&ss, &sval);
          if (kind != TK_QDSTRING) {
            *code = 2;
            *errp = ss;
            (ber_memfree_x((sval), ((void *)0)));
            ldap_attributetype_free(at);
            return ((void *)0);
          }
          at->at_desc = sval;
          parse_whsp(&ss);
        } else
          if (!strcasecmp(sval, "OBSOLETE")) {
            (ber_memfree_x((sval), ((void *)0)));
            if (seen_obsolete) {
              *code = 9;
              *errp = ss;
              ldap_attributetype_free(at);
              return (((void *)0));
            }
            seen_obsolete = 1;
            at->at_obsolete = 1;
            parse_whsp(&ss);
          } else
            if (!strcasecmp(sval, "SUP")) {
              (ber_memfree_x((sval), ((void *)0)));
              if (seen_sup) {
                *code = 9;
                *errp = ss;
                ldap_attributetype_free(at);
                return (((void *)0));
              }
              seen_sup = 1;
              at->at_sup_oid = parse_woid(&ss, code);
              if (!at->at_sup_oid) {
                *errp = ss;
                ldap_attributetype_free(at);
                return ((void *)0);
              }
            } else
              if (!strcasecmp(sval, "EQUALITY")) {
                (ber_memfree_x((sval), ((void *)0)));
                if (seen_equality) {
                  *code = 9;
                  *errp = ss;
                  ldap_attributetype_free(at);
                  return (((void *)0));
                }
                seen_equality = 1;
                at->at_equality_oid = parse_woid(&ss, code);
                if (!at->at_equality_oid) {
                  *errp = ss;
                  ldap_attributetype_free(at);
                  return ((void *)0);
                }
              } else
                if (!strcasecmp(sval, "ORDERING")) {
                  (ber_memfree_x((sval), ((void *)0)));
                  if (seen_ordering) {
                    *code = 9;
                    *errp = ss;
                    ldap_attributetype_free(at);
                    return (((void *)0));
                  }
                  seen_ordering = 1;
                  at->at_ordering_oid = parse_woid(&ss, code);
                  if (!at->at_ordering_oid) {
                    *errp = ss;
                    ldap_attributetype_free(at);
                    return ((void *)0);
                  }
                } else
                  if (!strcasecmp(sval, "SUBSTR")) {
                    (ber_memfree_x((sval), ((void *)0)));
                    if (seen_substr) {
                      *code = 9;
                      *errp = ss;
                      ldap_attributetype_free(at);
                      return (((void *)0));
                    }
                    seen_substr = 1;
                    at->at_substr_oid = parse_woid(&ss, code);
                    if (!at->at_substr_oid) {
                      *errp = ss;
                      ldap_attributetype_free(at);
                      return ((void *)0);
                    }
                  } else
                    if (!strcasecmp(sval, "SYNTAX")) {
                      (ber_memfree_x((sval), ((void *)0)));
                      if (seen_syntax) {
                        *code = 9;
                        *errp = ss;
                        ldap_attributetype_free(at);
                        return (((void *)0));
                      }
                      seen_syntax = 1;
                      parse_whsp(&ss);
                      savepos = ss;
                      at->at_syntax_oid = parse_noidlen(&ss, code, &at->at_syntax_len, flags);
                      if (!at->at_syntax_oid) {
                        if (flags & 16U) {
                          kind = get_token(&ss, &sval);
                          if (kind == TK_BAREWORD) {
                            char * sp = strchr(sval, '{');
                            at->at_syntax_oid = sval;
                            if (sp) {
                              *sp++ = 0;
                              at->at_syntax_len = atoi(sp);
                              while (((*sp) >= '0' && (*sp) <= '9'))
                                sp++;
                              if (*sp != '}') {
                                *code = 2;
                                *errp = ss;
                                ldap_attributetype_free(at);
                                return ((void *)0);
                              }
                            }
                          } else {
                            *code = 2;
                            *errp = ss;
                            (ber_memfree_x((sval), ((void *)0)));
                            ldap_attributetype_free(at);
                            return ((void *)0);
                          }
                        } else {
                          *errp = ss;
                          ldap_attributetype_free(at);
                          return ((void *)0);
                        }
                      }
                      parse_whsp(&ss);
                    } else
                      if (!strcasecmp(sval, "SINGLE-VALUE")) {
                        (ber_memfree_x((sval), ((void *)0)));
                        if (at->at_single_value) {
                          *code = 9;
                          *errp = ss;
                          ldap_attributetype_free(at);
                          return (((void *)0));
                        }
                        at->at_single_value = 1;
                        parse_whsp(&ss);
                      } else
                        if (!strcasecmp(sval, "COLLECTIVE")) {
                          (ber_memfree_x((sval), ((void *)0)));
                          if (at->at_collective) {
                            *code = 9;
                            *errp = ss;
                            ldap_attributetype_free(at);
                            return (((void *)0));
                          }
                          at->at_collective = 1;
                          parse_whsp(&ss);
                        } else
                          if (!strcasecmp(sval, "NO-USER-MODIFICATION")) {
                            (ber_memfree_x((sval), ((void *)0)));
                            if (at->at_no_user_mod) {
                              *code = 9;
                              *errp = ss;
                              ldap_attributetype_free(at);
                              return (((void *)0));
                            }
                            at->at_no_user_mod = 1;
                            parse_whsp(&ss);
                          } else
                            if (!strcasecmp(sval, "USAGE")) {
                              (ber_memfree_x((sval), ((void *)0)));
                              if (seen_usage) {
                                *code = 9;
                                *errp = ss;
                                ldap_attributetype_free(at);
                                return (((void *)0));
                              }
                              seen_usage = 1;
                              parse_whsp(&ss);
                              kind = get_token(&ss, &sval);
                              if (kind != TK_BAREWORD) {
                                *code = 2;
                                *errp = ss;
                                (ber_memfree_x((sval), ((void *)0)));
                                ldap_attributetype_free(at);
                                return ((void *)0);
                              }
                              if (!strcasecmp(sval, "userApplications"))
                                at->at_usage = 0;
                              else
                                if (!strcasecmp(sval, "directoryOperation"))
                                  at->at_usage = 1;
                                else
                                  if (!strcasecmp(sval, "distributedOperation"))
                                    at->at_usage = 2;
                                  else
                                    if (!strcasecmp(sval, "dSAOperation"))
                                      at->at_usage = 3;
                                    else {
                                      *code = 2;
                                      *errp = ss;
                                      (ber_memfree_x((sval), ((void *)0)));
                                      ldap_attributetype_free(at);
                                      return ((void *)0);
                                    }
                              (ber_memfree_x((sval), ((void *)0)));
                              parse_whsp(&ss);
                            } else
                              if (sval[0] == 'X' && sval[1] == '-') {
                                ext_vals = parse_qdescrs(&ss, code);
                                if (!ext_vals) {
                                  *errp = ss;
                                  (ber_memfree_x((sval), ((void *)0)));
                                  ldap_attributetype_free(at);
                                  return ((void *)0);
                                }
                                if (add_extension(&at->at_extensions, sval, ext_vals)) {
                                  *code = 1;
                                  *errp = ss;
                                  (ber_memfree_x((sval), ((void *)0)));
                                  (ber_memvfree_x((void * *)(ext_vals), ((void *)0)));
                                  ldap_attributetype_free(at);
                                  return ((void *)0);
                                }
                              } else {
                                *code = 2;
                                *errp = ss;
                                (ber_memfree_x((sval), ((void *)0)));
                                ldap_attributetype_free(at);
                                return ((void *)0);
                              }
    break;
    default:
      *code = 2;
    *errp = ss;
    (ber_memfree_x((sval), ((void *)0)));
    ldap_attributetype_free(at);
    return ((void *)0);
    }
  }
}

c_fn void ldap_objectclass_free(LDAPObjectClass * oc) {
  if (!oc)
    return;
  (ber_memfree_x((oc->oc_oid), ((void *)0)));
  if (oc->oc_names)
    (ber_memvfree_x((void * *)(oc->oc_names), ((void *)0)));
  if (oc->oc_desc)
    (ber_memfree_x((oc->oc_desc), ((void *)0)));
  if (oc->oc_sup_oids)
    (ber_memvfree_x((void * *)(oc->oc_sup_oids), ((void *)0)));
  if (oc->oc_at_oids_must)
    (ber_memvfree_x((void * *)(oc->oc_at_oids_must), ((void *)0)));
  if (oc->oc_at_oids_may)
    (ber_memvfree_x((void * *)(oc->oc_at_oids_may), ((void *)0)));
  free_extensions(oc->oc_extensions);
  (ber_memfree_x((oc), ((void *)0)));
}

c_fn LDAPObjectClass * ldap_str2objectclass(const char * s, int * code, const char * * errp, const unsigned int flags) {
  tk_t kind;
  const char * ss = s;
  char * sval;
  int seen_name = 0;
  int seen_desc = 0;
  int seen_obsolete = 0;
  int seen_sup = 0;
  int seen_kind = 0;
  int seen_must = 0;
  int seen_may = 0;
  LDAPObjectClass * oc;
  char * * ext_vals;
  const char * savepos;
  if (!s) {
    *code = 10;
    *errp = "";
    return ((void *)0);
  }
  *errp = s;
  oc = (ber_memcalloc_x((1), ((sizeof(LDAPObjectClass))), ((void *)0)));
  if (!oc) {
    *code = 1;
    return ((void *)0);
  }
  oc->oc_kind = 1;
  kind = get_token(&ss, &sval);
  if (kind != TK_LEFTPAREN) {
    *code = 3;
    (ber_memfree_x((sval), ((void *)0)));
    ldap_objectclass_free(oc);
    return ((void *)0);
  }
  parse_whsp(&ss);
  savepos = ss;
  oc->oc_oid = ldap_int_parse_numericoid(&ss, code, 0);
  if (!oc->oc_oid) {
    if ((flags & 63U) && (ss == savepos)) {
      ss = savepos;
      kind = get_token(&ss, &sval);
      if (kind == TK_BAREWORD) {
        if (!strcasecmp(sval, "NAME") || !strcasecmp(sval, "DESC") || !strcasecmp(sval, "OBSOLETE") || !strcasecmp(sval, "SUP") || !strcasecmp(sval, "ABSTRACT") || !strcasecmp(sval, "STRUCTURAL") || !strcasecmp(sval, "AUXILIARY") || !strcasecmp(sval, "MUST") || !strcasecmp(sval, "MAY") || !strncasecmp(sval, "X-", 2)) {
          ss = savepos;
        } else
          if (flags & 16U) {
            int len = ss - savepos;
            oc->oc_oid = (ber_memalloc_x((len + 1), ((void *)0)));
            if (!oc->oc_oid) {
              ldap_objectclass_free(oc);
              return ((void *)0);
            }
            strncpy(oc->oc_oid, savepos, len);
            oc->oc_oid[len] = 0;
          }
      }
      (ber_memfree_x((sval), ((void *)0)));
      *code = 0;
    } else {
      *errp = ss;
      ldap_objectclass_free(oc);
      return ((void *)0);
    }
  }
  parse_whsp(&ss);
  while (1) {
    kind = get_token(&ss, &sval);
    switch (kind) {
    case TK_EOS:
      *code = 4;
    *errp = EndOfInput;
    ldap_objectclass_free(oc);
    return ((void *)0);
    case TK_RIGHTPAREN:
      return oc;
    case TK_BAREWORD:
      if (!strcasecmp(sval, "NAME")) {
        (ber_memfree_x((sval), ((void *)0)));
        if (seen_name) {
          *code = 9;
          *errp = ss;
          ldap_objectclass_free(oc);
          return (((void *)0));
        }
        seen_name = 1;
        oc->oc_names = parse_qdescrs(&ss, code);
        if (!oc->oc_names) {
          if (*code != 1)
            *code = 6;
          *errp = ss;
          ldap_objectclass_free(oc);
          return ((void *)0);
        }
      } else
        if (!strcasecmp(sval, "DESC")) {
          (ber_memfree_x((sval), ((void *)0)));
          if (seen_desc) {
            *code = 9;
            *errp = ss;
            ldap_objectclass_free(oc);
            return (((void *)0));
          }
          seen_desc = 1;
          parse_whsp(&ss);
          kind = get_token(&ss, &sval);
          if (kind != TK_QDSTRING) {
            *code = 2;
            *errp = ss;
            (ber_memfree_x((sval), ((void *)0)));
            ldap_objectclass_free(oc);
            return ((void *)0);
          }
          oc->oc_desc = sval;
          parse_whsp(&ss);
        } else
          if (!strcasecmp(sval, "OBSOLETE")) {
            (ber_memfree_x((sval), ((void *)0)));
            if (seen_obsolete) {
              *code = 9;
              *errp = ss;
              ldap_objectclass_free(oc);
              return (((void *)0));
            }
            seen_obsolete = 1;
            oc->oc_obsolete = 1;
            parse_whsp(&ss);
          } else
            if (!strcasecmp(sval, "SUP")) {
              (ber_memfree_x((sval), ((void *)0)));
              if (seen_sup) {
                *code = 9;
                *errp = ss;
                ldap_objectclass_free(oc);
                return (((void *)0));
              }
              seen_sup = 1;
              oc->oc_sup_oids = parse_oids(&ss, code, flags);
              if (!oc->oc_sup_oids && *code != 0) {
                *errp = ss;
                ldap_objectclass_free(oc);
                return ((void *)0);
              }
              *code = 0;
            } else
              if (!strcasecmp(sval, "ABSTRACT")) {
                (ber_memfree_x((sval), ((void *)0)));
                if (seen_kind) {
                  *code = 9;
                  *errp = ss;
                  ldap_objectclass_free(oc);
                  return (((void *)0));
                }
                seen_kind = 1;
                oc->oc_kind = 0;
                parse_whsp(&ss);
              } else
                if (!strcasecmp(sval, "STRUCTURAL")) {
                  (ber_memfree_x((sval), ((void *)0)));
                  if (seen_kind) {
                    *code = 9;
                    *errp = ss;
                    ldap_objectclass_free(oc);
                    return (((void *)0));
                  }
                  seen_kind = 1;
                  oc->oc_kind = 1;
                  parse_whsp(&ss);
                } else
                  if (!strcasecmp(sval, "AUXILIARY")) {
                    (ber_memfree_x((sval), ((void *)0)));
                    if (seen_kind) {
                      *code = 9;
                      *errp = ss;
                      ldap_objectclass_free(oc);
                      return (((void *)0));
                    }
                    seen_kind = 1;
                    oc->oc_kind = 2;
                    parse_whsp(&ss);
                  } else
                    if (!strcasecmp(sval, "MUST")) {
                      (ber_memfree_x((sval), ((void *)0)));
                      if (seen_must) {
                        *code = 9;
                        *errp = ss;
                        ldap_objectclass_free(oc);
                        return (((void *)0));
                      }
                      seen_must = 1;
                      oc->oc_at_oids_must = parse_oids(&ss, code, 0);
                      if (!oc->oc_at_oids_must && *code != 0) {
                        *errp = ss;
                        ldap_objectclass_free(oc);
                        return ((void *)0);
                      }
                      *code = 0;
                      parse_whsp(&ss);
                    } else
                      if (!strcasecmp(sval, "MAY")) {
                        (ber_memfree_x((sval), ((void *)0)));
                        if (seen_may) {
                          *code = 9;
                          *errp = ss;
                          ldap_objectclass_free(oc);
                          return (((void *)0));
                        }
                        seen_may = 1;
                        oc->oc_at_oids_may = parse_oids(&ss, code, 0);
                        if (!oc->oc_at_oids_may && *code != 0) {
                          *errp = ss;
                          ldap_objectclass_free(oc);
                          return ((void *)0);
                        }
                        *code = 0;
                        parse_whsp(&ss);
                      } else
                        if (sval[0] == 'X' && sval[1] == '-') {
                          ext_vals = parse_qdescrs(&ss, code);
                          if (!ext_vals) {
                            *errp = ss;
                            (ber_memfree_x((sval), ((void *)0)));
                            ldap_objectclass_free(oc);
                            return ((void *)0);
                          }
                          *code = 0;
                          if (add_extension(&oc->oc_extensions, sval, ext_vals)) {
                            *code = 1;
                            *errp = ss;
                            (ber_memfree_x((sval), ((void *)0)));
                            (ber_memvfree_x((void * *)(ext_vals), ((void *)0)));
                            ldap_objectclass_free(oc);
                            return ((void *)0);
                          }
                        } else {
                          *code = 2;
                          *errp = ss;
                          (ber_memfree_x((sval), ((void *)0)));
                          ldap_objectclass_free(oc);
                          return ((void *)0);
                        }
    break;
    default:
      *code = 2;
    *errp = ss;
    (ber_memfree_x((sval), ((void *)0)));
    ldap_objectclass_free(oc);
    return ((void *)0);
    }
  }
}

c_fn void ldap_contentrule_free(LDAPContentRule * cr) {
  if (!cr)
    return;
  (ber_memfree_x((cr->cr_oid), ((void *)0)));
  if (cr->cr_names)
    (ber_memvfree_x((void * *)(cr->cr_names), ((void *)0)));
  if (cr->cr_desc)
    (ber_memfree_x((cr->cr_desc), ((void *)0)));
  if (cr->cr_oc_oids_aux)
    (ber_memvfree_x((void * *)(cr->cr_oc_oids_aux), ((void *)0)));
  if (cr->cr_at_oids_must)
    (ber_memvfree_x((void * *)(cr->cr_at_oids_must), ((void *)0)));
  if (cr->cr_at_oids_may)
    (ber_memvfree_x((void * *)(cr->cr_at_oids_may), ((void *)0)));
  if (cr->cr_at_oids_not)
    (ber_memvfree_x((void * *)(cr->cr_at_oids_not), ((void *)0)));
  free_extensions(cr->cr_extensions);
  (ber_memfree_x((cr), ((void *)0)));
}

c_fn LDAPContentRule * ldap_str2contentrule(const char * s, int * code, const char * * errp, const unsigned int flags) {
  tk_t kind;
  const char * ss = s;
  char * sval;
  int seen_name = 0;
  int seen_desc = 0;
  int seen_obsolete = 0;
  int seen_aux = 0;
  int seen_must = 0;
  int seen_may = 0;
  int seen_not = 0;
  LDAPContentRule * cr;
  char * * ext_vals;
  const char * savepos;
  if (!s) {
    *code = 10;
    *errp = "";
    return ((void *)0);
  }
  *errp = s;
  cr = (ber_memcalloc_x((1), ((sizeof(LDAPContentRule))), ((void *)0)));
  if (!cr) {
    *code = 1;
    return ((void *)0);
  }
  kind = get_token(&ss, &sval);
  if (kind != TK_LEFTPAREN) {
    *code = 3;
    (ber_memfree_x((sval), ((void *)0)));
    ldap_contentrule_free(cr);
    return ((void *)0);
  }
  parse_whsp(&ss);
  savepos = ss;
  cr->cr_oid = ldap_int_parse_numericoid(&ss, code, 0);
  if (!cr->cr_oid) {
    if ((flags & 63U) && (ss == savepos)) {
      ss = savepos;
      kind = get_token(&ss, &sval);
      if (kind == TK_BAREWORD) {
        if (!strcasecmp(sval, "NAME") || !strcasecmp(sval, "DESC") || !strcasecmp(sval, "OBSOLETE") || !strcasecmp(sval, "AUX") || !strcasecmp(sval, "MUST") || !strcasecmp(sval, "MAY") || !strcasecmp(sval, "NOT") || !strncasecmp(sval, "X-", 2)) {
          ss = savepos;
        } else
          if (flags & 16U) {
            int len = ss - savepos;
            cr->cr_oid = (ber_memalloc_x((len + 1), ((void *)0)));
            if (!cr->cr_oid) {
              ldap_contentrule_free(cr);
              return ((void *)0);
            }
            strncpy(cr->cr_oid, savepos, len);
            cr->cr_oid[len] = 0;
          }
      }
      (ber_memfree_x((sval), ((void *)0)));
    } else {
      *errp = ss;
      ldap_contentrule_free(cr);
      return ((void *)0);
    }
  }
  parse_whsp(&ss);
  while (1) {
    kind = get_token(&ss, &sval);
    switch (kind) {
    case TK_EOS:
      *code = 4;
    *errp = EndOfInput;
    ldap_contentrule_free(cr);
    return ((void *)0);
    case TK_RIGHTPAREN:
      return cr;
    case TK_BAREWORD:
      if (!strcasecmp(sval, "NAME")) {
        (ber_memfree_x((sval), ((void *)0)));
        if (seen_name) {
          *code = 9;
          *errp = ss;
          ldap_contentrule_free(cr);
          return (((void *)0));
        }
        seen_name = 1;
        cr->cr_names = parse_qdescrs(&ss, code);
        if (!cr->cr_names) {
          if (*code != 1)
            *code = 6;
          *errp = ss;
          ldap_contentrule_free(cr);
          return ((void *)0);
        }
      } else
        if (!strcasecmp(sval, "DESC")) {
          (ber_memfree_x((sval), ((void *)0)));
          if (seen_desc) {
            *code = 9;
            *errp = ss;
            ldap_contentrule_free(cr);
            return (((void *)0));
          }
          seen_desc = 1;
          parse_whsp(&ss);
          kind = get_token(&ss, &sval);
          if (kind != TK_QDSTRING) {
            *code = 2;
            *errp = ss;
            (ber_memfree_x((sval), ((void *)0)));
            ldap_contentrule_free(cr);
            return ((void *)0);
          }
          cr->cr_desc = sval;
          parse_whsp(&ss);
        } else
          if (!strcasecmp(sval, "OBSOLETE")) {
            (ber_memfree_x((sval), ((void *)0)));
            if (seen_obsolete) {
              *code = 9;
              *errp = ss;
              ldap_contentrule_free(cr);
              return (((void *)0));
            }
            seen_obsolete = 1;
            cr->cr_obsolete = 1;
            parse_whsp(&ss);
          } else
            if (!strcasecmp(sval, "AUX")) {
              (ber_memfree_x((sval), ((void *)0)));
              if (seen_aux) {
                *code = 9;
                *errp = ss;
                ldap_contentrule_free(cr);
                return (((void *)0));
              }
              seen_aux = 1;
              cr->cr_oc_oids_aux = parse_oids(&ss, code, 0);
              if (!cr->cr_oc_oids_aux) {
                *errp = ss;
                ldap_contentrule_free(cr);
                return ((void *)0);
              }
              parse_whsp(&ss);
            } else
              if (!strcasecmp(sval, "MUST")) {
                (ber_memfree_x((sval), ((void *)0)));
                if (seen_must) {
                  *code = 9;
                  *errp = ss;
                  ldap_contentrule_free(cr);
                  return (((void *)0));
                }
                seen_must = 1;
                cr->cr_at_oids_must = parse_oids(&ss, code, 0);
                if (!cr->cr_at_oids_must && *code != 0) {
                  *errp = ss;
                  ldap_contentrule_free(cr);
                  return ((void *)0);
                }
                parse_whsp(&ss);
              } else
                if (!strcasecmp(sval, "MAY")) {
                  (ber_memfree_x((sval), ((void *)0)));
                  if (seen_may) {
                    *code = 9;
                    *errp = ss;
                    ldap_contentrule_free(cr);
                    return (((void *)0));
                  }
                  seen_may = 1;
                  cr->cr_at_oids_may = parse_oids(&ss, code, 0);
                  if (!cr->cr_at_oids_may && *code != 0) {
                    *errp = ss;
                    ldap_contentrule_free(cr);
                    return ((void *)0);
                  }
                  parse_whsp(&ss);
                } else
                  if (!strcasecmp(sval, "NOT")) {
                    (ber_memfree_x((sval), ((void *)0)));
                    if (seen_not) {
                      *code = 9;
                      *errp = ss;
                      ldap_contentrule_free(cr);
                      return (((void *)0));
                    }
                    seen_not = 1;
                    cr->cr_at_oids_not = parse_oids(&ss, code, 0);
                    if (!cr->cr_at_oids_not && *code != 0) {
                      *errp = ss;
                      ldap_contentrule_free(cr);
                      return ((void *)0);
                    }
                    parse_whsp(&ss);
                  } else
                    if (sval[0] == 'X' && sval[1] == '-') {
                      ext_vals = parse_qdescrs(&ss, code);
                      if (!ext_vals) {
                        *errp = ss;
                        (ber_memfree_x((sval), ((void *)0)));
                        ldap_contentrule_free(cr);
                        return ((void *)0);
                      }
                      if (add_extension(&cr->cr_extensions, sval, ext_vals)) {
                        *code = 1;
                        *errp = ss;
                        (ber_memfree_x((sval), ((void *)0)));
                        (ber_memvfree_x((void * *)(ext_vals), ((void *)0)));
                        ldap_contentrule_free(cr);
                        return ((void *)0);
                      }
                    } else {
                      *code = 2;
                      *errp = ss;
                      (ber_memfree_x((sval), ((void *)0)));
                      ldap_contentrule_free(cr);
                      return ((void *)0);
                    }
    break;
    default:
      *code = 2;
    *errp = ss;
    (ber_memfree_x((sval), ((void *)0)));
    ldap_contentrule_free(cr);
    return ((void *)0);
    }
  }
}

c_fn void ldap_structurerule_free(LDAPStructureRule * sr) {
  if (!sr)
    return;
  if (sr->sr_names)
    (ber_memvfree_x((void * *)(sr->sr_names), ((void *)0)));
  if (sr->sr_desc)
    (ber_memfree_x((sr->sr_desc), ((void *)0)));
  if (sr->sr_nameform)
    (ber_memfree_x((sr->sr_nameform), ((void *)0)));
  if (sr->sr_sup_ruleids)
    (ber_memfree_x((sr->sr_sup_ruleids), ((void *)0)));
  free_extensions(sr->sr_extensions);
  (ber_memfree_x((sr), ((void *)0)));
}

c_fn LDAPStructureRule * ldap_str2structurerule(const char * s, int * code, const char * * errp, const unsigned int flags) {
  tk_t kind;
  int ret;
  const char * ss = s;
  char * sval;
  int seen_name = 0;
  int seen_desc = 0;
  int seen_obsolete = 0;
  int seen_nameform = 0;
  LDAPStructureRule * sr;
  char * * ext_vals;
  const char * savepos;
  if (!s) {
    *code = 10;
    *errp = "";
    return ((void *)0);
  }
  *errp = s;
  sr = (ber_memcalloc_x((1), ((sizeof(LDAPStructureRule))), ((void *)0)));
  if (!sr) {
    *code = 1;
    return ((void *)0);
  }
  kind = get_token(&ss, &sval);
  if (kind != TK_LEFTPAREN) {
    *code = 3;
    (ber_memfree_x((sval), ((void *)0)));
    ldap_structurerule_free(sr);
    return ((void *)0);
  }
  parse_whsp(&ss);
  savepos = ss;
  ret = ldap_int_parse_ruleid(&ss, code, 0, &sr->sr_ruleid);
  if (ret) {
    *errp = ss;
    ldap_structurerule_free(sr);
    return ((void *)0);
  }
  parse_whsp(&ss);
  while (1) {
    kind = get_token(&ss, &sval);
    switch (kind) {
    case TK_EOS:
      *code = 4;
    *errp = EndOfInput;
    ldap_structurerule_free(sr);
    return ((void *)0);
    case TK_RIGHTPAREN:
      if (!seen_nameform) {
        *code = 11;
        ldap_structurerule_free(sr);
        return ((void *)0);
      }
    return sr;
    case TK_BAREWORD:
      if (!strcasecmp(sval, "NAME")) {
        (ber_memfree_x((sval), ((void *)0)));
        if (seen_name) {
          *code = 9;
          *errp = ss;
          ldap_structurerule_free(sr);
          return (((void *)0));
        }
        seen_name = 1;
        sr->sr_names = parse_qdescrs(&ss, code);
        if (!sr->sr_names) {
          if (*code != 1)
            *code = 6;
          *errp = ss;
          ldap_structurerule_free(sr);
          return ((void *)0);
        }
      } else
        if (!strcasecmp(sval, "DESC")) {
          (ber_memfree_x((sval), ((void *)0)));
          if (seen_desc) {
            *code = 9;
            *errp = ss;
            ldap_structurerule_free(sr);
            return (((void *)0));
          }
          seen_desc = 1;
          parse_whsp(&ss);
          kind = get_token(&ss, &sval);
          if (kind != TK_QDSTRING) {
            *code = 2;
            *errp = ss;
            (ber_memfree_x((sval), ((void *)0)));
            ldap_structurerule_free(sr);
            return ((void *)0);
          }
          sr->sr_desc = sval;
          parse_whsp(&ss);
        } else
          if (!strcasecmp(sval, "OBSOLETE")) {
            (ber_memfree_x((sval), ((void *)0)));
            if (seen_obsolete) {
              *code = 9;
              *errp = ss;
              ldap_structurerule_free(sr);
              return (((void *)0));
            }
            seen_obsolete = 1;
            sr->sr_obsolete = 1;
            parse_whsp(&ss);
          } else
            if (!strcasecmp(sval, "FORM")) {
              (ber_memfree_x((sval), ((void *)0)));
              if (seen_nameform) {
                *code = 9;
                *errp = ss;
                ldap_structurerule_free(sr);
                return (((void *)0));
              }
              seen_nameform = 1;
              sr->sr_nameform = parse_woid(&ss, code);
              if (!sr->sr_nameform) {
                *errp = ss;
                ldap_structurerule_free(sr);
                return ((void *)0);
              }
              parse_whsp(&ss);
            } else
              if (sval[0] == 'X' && sval[1] == '-') {
                ext_vals = parse_qdescrs(&ss, code);
                if (!ext_vals) {
                  *errp = ss;
                  (ber_memfree_x((sval), ((void *)0)));
                  ldap_structurerule_free(sr);
                  return ((void *)0);
                }
                if (add_extension(&sr->sr_extensions, sval, ext_vals)) {
                  *code = 1;
                  *errp = ss;
                  (ber_memfree_x((sval), ((void *)0)));
                  (ber_memvfree_x((void * *)(ext_vals), ((void *)0)));
                  ldap_structurerule_free(sr);
                  return ((void *)0);
                }
              } else {
                *code = 2;
                *errp = ss;
                (ber_memfree_x((sval), ((void *)0)));
                ldap_structurerule_free(sr);
                return ((void *)0);
              }
    break;
    default:
      *code = 2;
    *errp = ss;
    (ber_memfree_x((sval), ((void *)0)));
    ldap_structurerule_free(sr);
    return ((void *)0);
    }
  }
}

c_fn void ldap_nameform_free(LDAPNameForm * nf) {
  if (!nf)
    return;
  (ber_memfree_x((nf->nf_oid), ((void *)0)));
  if (nf->nf_names)
    (ber_memvfree_x((void * *)(nf->nf_names), ((void *)0)));
  if (nf->nf_desc)
    (ber_memfree_x((nf->nf_desc), ((void *)0)));
  if (nf->nf_objectclass)
    (ber_memfree_x((nf->nf_objectclass), ((void *)0)));
  if (nf->nf_at_oids_must)
    (ber_memvfree_x((void * *)(nf->nf_at_oids_must), ((void *)0)));
  if (nf->nf_at_oids_may)
    (ber_memvfree_x((void * *)(nf->nf_at_oids_may), ((void *)0)));
  free_extensions(nf->nf_extensions);
  (ber_memfree_x((nf), ((void *)0)));
}

c_fn LDAPNameForm * ldap_str2nameform(const char * s, int * code, const char * * errp, const unsigned int flags) {
  tk_t kind;
  const char * ss = s;
  char * sval;
  int seen_name = 0;
  int seen_desc = 0;
  int seen_obsolete = 0;
  int seen_class = 0;
  int seen_must = 0;
  int seen_may = 0;
  LDAPNameForm * nf;
  char * * ext_vals;
  const char * savepos;
  if (!s) {
    *code = 10;
    *errp = "";
    return ((void *)0);
  }
  *errp = s;
  nf = (ber_memcalloc_x((1), ((sizeof(LDAPNameForm))), ((void *)0)));
  if (!nf) {
    *code = 1;
    return ((void *)0);
  }
  kind = get_token(&ss, &sval);
  if (kind != TK_LEFTPAREN) {
    *code = 3;
    (ber_memfree_x((sval), ((void *)0)));
    ldap_nameform_free(nf);
    return ((void *)0);
  }
  parse_whsp(&ss);
  savepos = ss;
  nf->nf_oid = ldap_int_parse_numericoid(&ss, code, 0);
  if (!nf->nf_oid) {
    *errp = ss;
    ldap_nameform_free(nf);
    return ((void *)0);
  }
  parse_whsp(&ss);
  while (1) {
    kind = get_token(&ss, &sval);
    switch (kind) {
    case TK_EOS:
      *code = 4;
    *errp = EndOfInput;
    ldap_nameform_free(nf);
    return ((void *)0);
    case TK_RIGHTPAREN:
      if (!seen_class || !seen_must) {
        *code = 11;
        ldap_nameform_free(nf);
        return ((void *)0);
      }
    return nf;
    case TK_BAREWORD:
      if (!strcasecmp(sval, "NAME")) {
        (ber_memfree_x((sval), ((void *)0)));
        if (seen_name) {
          *code = 9;
          *errp = ss;
          ldap_nameform_free(nf);
          return (((void *)0));
        }
        seen_name = 1;
        nf->nf_names = parse_qdescrs(&ss, code);
        if (!nf->nf_names) {
          if (*code != 1)
            *code = 6;
          *errp = ss;
          ldap_nameform_free(nf);
          return ((void *)0);
        }
      } else
        if (!strcasecmp(sval, "DESC")) {
          (ber_memfree_x((sval), ((void *)0)));
          if (seen_desc) {
            *code = 9;
            *errp = ss;
            ldap_nameform_free(nf);
            return (((void *)0));
          }
          seen_desc = 1;
          parse_whsp(&ss);
          kind = get_token(&ss, &sval);
          if (kind != TK_QDSTRING) {
            *code = 2;
            *errp = ss;
            (ber_memfree_x((sval), ((void *)0)));
            ldap_nameform_free(nf);
            return ((void *)0);
          }
          nf->nf_desc = sval;
          parse_whsp(&ss);
        } else
          if (!strcasecmp(sval, "OBSOLETE")) {
            (ber_memfree_x((sval), ((void *)0)));
            if (seen_obsolete) {
              *code = 9;
              *errp = ss;
              ldap_nameform_free(nf);
              return (((void *)0));
            }
            seen_obsolete = 1;
            nf->nf_obsolete = 1;
            parse_whsp(&ss);
          } else
            if (!strcasecmp(sval, "OC")) {
              (ber_memfree_x((sval), ((void *)0)));
              if (seen_class) {
                *code = 9;
                *errp = ss;
                ldap_nameform_free(nf);
                return (((void *)0));
              }
              seen_class = 1;
              nf->nf_objectclass = parse_woid(&ss, code);
              if (!nf->nf_objectclass) {
                *errp = ss;
                ldap_nameform_free(nf);
                return ((void *)0);
              }
            } else
              if (!strcasecmp(sval, "MUST")) {
                (ber_memfree_x((sval), ((void *)0)));
                if (seen_must) {
                  *code = 9;
                  *errp = ss;
                  ldap_nameform_free(nf);
                  return (((void *)0));
                }
                seen_must = 1;
                nf->nf_at_oids_must = parse_oids(&ss, code, 0);
                if (!nf->nf_at_oids_must) {
                  if (*code == 0)
                    *code = 2;
                  *errp = ss;
                  ldap_nameform_free(nf);
                  return ((void *)0);
                }
                parse_whsp(&ss);
              } else
                if (!strcasecmp(sval, "MAY")) {
                  (ber_memfree_x((sval), ((void *)0)));
                  if (seen_may) {
                    *code = 9;
                    *errp = ss;
                    ldap_nameform_free(nf);
                    return (((void *)0));
                  }
                  seen_may = 1;
                  nf->nf_at_oids_may = parse_oids(&ss, code, 0);
                  if (!nf->nf_at_oids_may && *code != 0) {
                    *errp = ss;
                    ldap_nameform_free(nf);
                    return ((void *)0);
                  }
                  parse_whsp(&ss);
                } else
                  if (sval[0] == 'X' && sval[1] == '-') {
                    ext_vals = parse_qdescrs(&ss, code);
                    if (!ext_vals) {
                      *errp = ss;
                      (ber_memfree_x((sval), ((void *)0)));
                      ldap_nameform_free(nf);
                      return ((void *)0);
                    }
                    if (add_extension(&nf->nf_extensions, sval, ext_vals)) {
                      *code = 1;
                      *errp = ss;
                      (ber_memfree_x((sval), ((void *)0)));
                      (ber_memvfree_x((void * *)(ext_vals), ((void *)0)));
                      ldap_nameform_free(nf);
                      return ((void *)0);
                    }
                  } else {
                    *code = 2;
                    *errp = ss;
                    (ber_memfree_x((sval), ((void *)0)));
                    ldap_nameform_free(nf);
                    return ((void *)0);
                  }
    break;
    default:
      *code = 2;
    *errp = ss;
    (ber_memfree_x((sval), ((void *)0)));
    ldap_nameform_free(nf);
    return ((void *)0);
    }
  }
}

c_global static char *const err2text[13] = {
  "Success", "Out of memory", "Unexpected token", "Missing opening parenthesis", "Missing closing parenthesis", "Expecting digit", "Expecting a name", "Bad description",
  "Bad superiors", "Duplicate option", "Unexpected end of data", "Missing required field", "Out of order field"
};

c_fn char * ldap_scherr2str(int code) {
  if (code < 0 || code >= (int)((sizeof((err2text))) / (sizeof(char *)))) {
    return "Unknown error";
  } else {
    return err2text[code];
  }
}

c_tu_end sourceTU

end OpenLDAP.Libldap.Schema
