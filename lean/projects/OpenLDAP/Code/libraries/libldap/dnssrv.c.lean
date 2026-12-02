import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenLDAP.Libldap.Dnssrv

open C99

c_tu_begin sourceTU "libraries/libldap/dnssrv.c"


c_typedef unsigned long size_t;

c_typedef unsigned short __u_short;

c_typedef long __time_t;

c_pp "extern void __assert_fail(const char *, const char *, unsigned int, const char *) __attribute__((nothrow, cold, noreturn));"
c_proto extern void __assert_fail(const char * __assertion, const char * __file, unsigned int __line, const char * __function);

c_pp "extern int sprintf(char *restrict, const char *restrict, ...) __attribute__((nothrow));"
c_proto extern int sprintf(char * __s, const char * __format, ...);

c_typedef __u_short u_short;

c_typedef __time_t time_t;

c_struct __pthread_internal_list {
  struct __pthread_internal_list * __prev;
  struct __pthread_internal_list * __next;
};

c_typedef struct __pthread_internal_list __pthread_list_t;

c_struct __pthread_mutex_s {
  int __lock;
  unsigned int __count;
  int __owner;
  unsigned int __nusers;
  int __kind;
  short __spins;
  short __unused;
  __pthread_list_t __list;
};

c_typedef union {
  struct __pthread_mutex_s __data;
  char __size[40];
  long __align;
} pthread_mutex_t;

c_typedef int (*__compar_fn_t)(const void *, const void *);

c_pp "extern void qsort(void *, size_t, size_t, __compar_fn_t) __attribute__((nonnull(1, 4)));"
c_proto extern void qsort(void * __base, size_t __nmemb, size_t __size, __compar_fn_t __compar);

c_pp "extern void * memmove(void *, const void *, size_t) __attribute__((nothrow, nonnull(1, 2)));"
c_proto extern void * memmove(void * __dest, const void * __src, size_t __n);

c_pp "extern int memcmp(const void *, const void *, size_t) __attribute__((nothrow, pure, nonnull(1, 2)));"
c_proto extern int memcmp(const void * __s1, const void * __s2, size_t __n);

c_pp "extern char * strcpy(char *restrict, const char *restrict) __attribute__((nothrow, nonnull(1, 2)));"
c_proto extern char * strcpy(char * __dest, const char * __src);

c_pp "extern char * strncpy(char *restrict, const char *restrict, size_t) __attribute__((nothrow, nonnull(1, 2)));"
c_proto extern char * strncpy(char * __dest, const char * __src, size_t __n);

c_pp "extern int strncmp(const char *, const char *, size_t) __attribute__((nothrow, pure, nonnull(1, 2)));"
c_proto extern int strncmp(const char * __s1, const char * __s2, size_t __n);

c_pp "extern unsigned long strlen(const char *) __attribute__((nothrow, pure, nonnull(1)));"
c_proto extern unsigned long strlen(const char * __s);

c_pp "extern int strncasecmp(const char *, const char *, size_t) __attribute__((nothrow, pure, nonnull(1, 2)));"
c_proto extern int strncasecmp(const char * __s1, const char * __s2, size_t __n);

c_enum __ns_type {
  ns_t_invalid = 0,
  ns_t_a = 1,
  ns_t_ns = 2,
  ns_t_md = 3,
  ns_t_mf = 4,
  ns_t_cname = 5,
  ns_t_soa = 6,
  ns_t_mb = 7,
  ns_t_mg = 8,
  ns_t_mr = 9,
  ns_t_null = 10,
  ns_t_wks = 11,
  ns_t_ptr = 12,
  ns_t_hinfo = 13,
  ns_t_minfo = 14,
  ns_t_mx = 15,
  ns_t_txt = 16,
  ns_t_rp = 17,
  ns_t_afsdb = 18,
  ns_t_x25 = 19,
  ns_t_isdn = 20,
  ns_t_rt = 21,
  ns_t_nsap = 22,
  ns_t_nsap_ptr = 23,
  ns_t_sig = 24,
  ns_t_key = 25,
  ns_t_px = 26,
  ns_t_gpos = 27,
  ns_t_aaaa = 28,
  ns_t_loc = 29,
  ns_t_nxt = 30,
  ns_t_eid = 31,
  ns_t_nimloc = 32,
  ns_t_srv = 33,
  ns_t_atma = 34,
  ns_t_naptr = 35,
  ns_t_kx = 36,
  ns_t_cert = 37,
  ns_t_a6 = 38,
  ns_t_dname = 39,
  ns_t_sink = 40,
  ns_t_opt = 41,
  ns_t_apl = 42,
  ns_t_ds = 43,
  ns_t_sshfp = 44,
  ns_t_ipseckey = 45,
  ns_t_rrsig = 46,
  ns_t_nsec = 47,
  ns_t_dnskey = 48,
  ns_t_dhcid = 49,
  ns_t_nsec3 = 50,
  ns_t_nsec3param = 51,
  ns_t_tlsa = 52,
  ns_t_smimea = 53,
  ns_t_hip = 55,
  ns_t_ninfo = 56,
  ns_t_rkey = 57,
  ns_t_talink = 58,
  ns_t_cds = 59,
  ns_t_cdnskey = 60,
  ns_t_openpgpkey = 61,
  ns_t_csync = 62,
  ns_t_spf = 99,
  ns_t_uinfo = 100,
  ns_t_uid = 101,
  ns_t_gid = 102,
  ns_t_unspec = 103,
  ns_t_nid = 104,
  ns_t_l32 = 105,
  ns_t_l64 = 106,
  ns_t_lp = 107,
  ns_t_eui48 = 108,
  ns_t_eui64 = 109,
  ns_t_tkey = 249,
  ns_t_tsig = 250,
  ns_t_ixfr = 251,
  ns_t_axfr = 252,
  ns_t_mailb = 253,
  ns_t_maila = 254,
  ns_t_any = 255,
  ns_t_uri = 256,
  ns_t_caa = 257,
  ns_t_avc = 258,
  ns_t_ta = 32768,
  ns_t_dlv = 32769,
  ns_t_max = 65536
};

c_enum __ns_class {
  ns_c_invalid = 0,
  ns_c_in = 1,
  ns_c_2 = 2,
  ns_c_chaos = 3,
  ns_c_hs = 4,
  ns_c_none = 254,
  ns_c_any = 255,
  ns_c_max = 65536
};

c_pp "int res_query(const char *, int, int, unsigned char *, int) __attribute__((nothrow));"
c_proto int res_query(const char * arg0, int arg1, int arg2, unsigned char * arg3, int arg4);

c_pp "int dn_expand(const unsigned char *, const unsigned char *, const unsigned char *, char *, int) __attribute__((nothrow));"
c_proto int dn_expand(const unsigned char * arg0, const unsigned char * arg1, const unsigned char * arg2, char * arg3, int arg4);

c_proto extern char * ldap_pvt_strtok(char * str, const char * delim, char * * pos);

c_pp "extern time_t time(time_t *) __attribute__((nothrow));"
c_proto extern time_t time(time_t * __timer);

c_typedef unsigned long ber_len_t;

c_struct berval {
  ber_len_t bv_len;
  char * bv_val;
};

c_proto extern void * ber_memalloc_x(ber_len_t s, void * ctx);

c_proto extern void * ber_memrealloc_x(void * p, ber_len_t s, void * ctx);

c_proto extern void ber_memfree_x(void * p, void * ctx);

c_proto extern char * ber_strdup_x(const char * arg0, void * ctx);

c_typedef pthread_mutex_t ldap_int_thread_mutex_t;

c_typedef ldap_int_thread_mutex_t ldap_pvt_thread_mutex_t;

c_proto extern int ldap_pvt_thread_mutex_lock(ldap_pvt_thread_mutex_t * mutex);

c_proto extern int ldap_pvt_thread_mutex_unlock(ldap_pvt_thread_mutex_t * mutex);

c_proto extern int ldap_domain2dn(const char * domain, char * * dn);

c_proto extern int ldap_dn2domain(const char * dn, char * * domain);

c_proto extern int ldap_domain2hostlist(const char * domain, char * * hostlist);

c_proto extern int ldap_domain2hostlist_proto(const char * domain, char * * hostlist, char * proto);

c_struct ldap_ava {
  struct berval la_attr;
  struct berval la_value;
  unsigned int la_flags;
  void * la_private;
};

c_typedef struct ldap_ava LDAPAVA;

c_typedef LDAPAVA * * LDAPRDN;

c_typedef LDAPRDN * LDAPDN;

c_proto extern void ldap_dnfree(LDAPDN dn);

c_proto extern int ldap_str2dn(const char * str, LDAPDN * dn, unsigned int flags);

c_typedef unsigned int ac_uint4;

c_global extern ldap_pvt_thread_mutex_t ldap_int_resolv_mutex;

c_fn int ldap_dn2domain(const char * dn_in, char * * domainp) {
  int i;
  int j;
  char * ndomain;
  LDAPDN dn = ((void *)0);
  LDAPRDN rdn = ((void *)0);
  LDAPAVA * ava = ((void *)0);
  struct berval domain = { 0L, ((void *)0) };
  static const struct berval DC = { ((sizeof(("DC"))) - 1), (char *)("DC") };
  static const struct berval DCOID = { ((sizeof(("0.9.2342.19200300.100.1.25"))) - 1), (char *)("0.9.2342.19200300.100.1.25") };
  ((void)(sizeof(((dn_in != ((void *)0)) ? 1 : 0))), __c_stmt_expr({ if (dn_in != ((void *)0)) { } else __assert_fail("dn_in != NULL", "dnssrv.c", 53, __PRETTY_FUNCTION__); }));
  ((void)(sizeof(((domainp != ((void *)0)) ? 1 : 0))), __c_stmt_expr({ if (domainp != ((void *)0)) { } else __assert_fail("domainp != NULL", "dnssrv.c", 54, __PRETTY_FUNCTION__); }));
  *domainp = ((void *)0);
  if (ldap_str2dn(dn_in, &dn, 0U) != 0) {
    return -2;
  }
  if (dn)
    for (i = 0; dn[i] != ((void *)0); i++) {
      rdn = dn[i];
      for (j = 0; rdn[j] != ((void *)0); j++) {
        ava = rdn[j];
        if (rdn[j + 1] == ((void *)0) && (ava->la_flags & 1U) && ava->la_value.bv_len && (((&ava->la_attr)->bv_len < (&DC)->bv_len ? -1 : ((&ava->la_attr)->bv_len > (&DC)->bv_len ? 1 : strncasecmp((&ava->la_attr)->bv_val, (&DC)->bv_val, (&ava->la_attr)->bv_len))) == 0 || ((&ava->la_attr)->bv_len < (&DCOID)->bv_len ? -1 : ((&ava->la_attr)->bv_len > (&DCOID)->bv_len ? 1 : memcmp((&ava->la_attr)->bv_val, (&DCOID)->bv_val, (&ava->la_attr)->bv_len))) == 0)) {
          if (domain.bv_len == 0) {
            ndomain = (ber_memrealloc_x((domain.bv_val), (ava->la_value.bv_len + 1), ((void *)0)));
            if (ndomain == ((void *)0)) {
              goto return_error;
            }
            domain.bv_val = ndomain;
            (memmove(((domain.bv_val)), ((ava->la_value.bv_val)), ((ava->la_value.bv_len))));
            domain.bv_len = ava->la_value.bv_len;
            domain.bv_val[domain.bv_len] = '\x00';
          } else {
            ndomain = (ber_memrealloc_x((domain.bv_val), (ava->la_value.bv_len + (sizeof(("."))) + domain.bv_len), ((void *)0)));
            if (ndomain == ((void *)0)) {
              goto return_error;
            }
            domain.bv_val = ndomain;
            domain.bv_val[domain.bv_len++] = '.';
            (memmove(((&domain.bv_val[domain.bv_len])), ((ava->la_value.bv_val)), ((ava->la_value.bv_len))));
            domain.bv_len += ava->la_value.bv_len;
            domain.bv_val[domain.bv_len] = '\x00';
          }
        } else {
          domain.bv_len = 0;
        }
      }
    }
  if (domain.bv_len == 0 && domain.bv_val != ((void *)0)) {
    (ber_memfree_x((domain.bv_val), ((void *)0)));
    domain.bv_val = ((void *)0);
  }
  ldap_dnfree(dn);
  *domainp = domain.bv_val;
  return 0;
  return_error:
  ldap_dnfree(dn);
  (ber_memfree_x((domain.bv_val), ((void *)0)));
  return -1;
}

c_fn int ldap_domain2dn(const char * domain_in, char * * dnp) {
  char * domain;
  char * s;
  char * tok_r;
  char * dn;
  char * dntmp;
  size_t loc;
  ((void)(sizeof(((domain_in != ((void *)0)) ? 1 : 0))), __c_stmt_expr({ if (domain_in != ((void *)0)) { } else __assert_fail("domain_in != NULL", "dnssrv.c", 134, __PRETTY_FUNCTION__); }));
  ((void)(sizeof(((dnp != ((void *)0)) ? 1 : 0))), __c_stmt_expr({ if (dnp != ((void *)0)) { } else __assert_fail("dnp != NULL", "dnssrv.c", 135, __PRETTY_FUNCTION__); }));
  domain = (ber_strdup_x((domain_in), ((void *)0)));
  if (domain == ((void *)0)) {
    return (-10);
  }
  dn = ((void *)0);
  loc = 0;
  for (s = ldap_pvt_strtok(domain, ".", &tok_r); s != ((void *)0); s = ldap_pvt_strtok(((void *)0), ".", &tok_r)) {
    size_t len = strlen(s);
    dntmp = (char *)(ber_memrealloc_x((dn), (loc + (sizeof((",dc="))) + len), ((void *)0)));
    if (dntmp == ((void *)0)) {
      if (dn != ((void *)0))
        (ber_memfree_x((dn), ((void *)0)));
      (ber_memfree_x((domain), ((void *)0)));
      return (-10);
    }
    dn = dntmp;
    if (loc > 0) {
      strcpy(dn + loc, ",");
      loc++;
    }
    strcpy(dn + loc, "dc=");
    loc += (sizeof(("dc="))) - 1;
    strcpy(dn + loc, s);
    loc += len;
  }
  (ber_memfree_x((domain), ((void *)0)));
  *dnp = dn;
  return 0;
}

c_struct srv_record {
  u_short priority;
  u_short weight;
  u_short port;
  char hostname[254];
};

c_typedef struct srv_record srv_record;

c_global static ac_uint4 srv_seed;

c_fn static void srv_srand(int seed) {
  srv_seed = seed;
}

c_fn static ac_uint4 srv_rand(void) {
  ac_uint4 val = srv_seed;
  val ^= val << 13;
  val ^= val >> 17;
  val ^= val << 5;
  srv_seed = val;
  return val;
}

c_fn static int srv_cmp(const void * aa, const void * bb) {
  srv_record * a = (srv_record *)aa;
  srv_record * b = (srv_record *)bb;
  int i = a->priority - b->priority;
  if (i)
    return i;
  return b->weight - a->weight;
}

c_fn static void srv_shuffle(srv_record * a, int n) {
  int i;
  int j;
  int total = 0;
  int r;
  int p;
  for (i = 0; i < n; i++)
    total += a[i].weight;
  for (p = n; p > 1; a++, p.-) {
    if (!total) {
      j = srv_rand() % p;
    } else {
      r = srv_rand() % (total + 1);
      for (j = 0; j < p; j++) {
        r -= a[j].weight;
        if (r < 0) {
          total -= a[j].weight;
          break;
        }
      }
    }
    if (j && j < p) {
      srv_record t = a[0];
      a[0] = a[j];
      a[j] = t;
    }
  }
}

c_fn int ldap_domain2hostlist(const char * domain, char * * list) {
  return ldap_domain2hostlist_proto(domain, list, "ldap");
}

c_fn int ldap_domain2hostlist_proto(const char * domain, char * * list, char * proto) {
  char * request;
  char * hostlist = ((void *)0);
  srv_record * hostent_head = ((void *)0);
  int i;
  int j;
  int rc;
  int len;
  int cur = 0;
  unsigned char reply[65536];
  int hostent_count = 0;
  ((void)(sizeof(((domain != ((void *)0)) ? 1 : 0))), __c_stmt_expr({ if (domain != ((void *)0)) { } else __assert_fail("domain != NULL", "dnssrv.c", 281, __PRETTY_FUNCTION__); }));
  ((void)(sizeof(((list != ((void *)0)) ? 1 : 0))), __c_stmt_expr({ if (list != ((void *)0)) { } else __assert_fail("list != NULL", "dnssrv.c", 282, __PRETTY_FUNCTION__); }));
  if (*domain == '\x00') {
    return (-9);
  }
  len = strlen(proto);
  if (len < 4 || len > 5 || strncmp(proto, "ldap", 4) || (len == 5 && proto[4] != 's')) {
    return (-9);
  }
  request = (ber_memalloc_x((strlen(domain) + len + (sizeof(("_._tcp.")))), ((void *)0)));
  if (request == ((void *)0)) {
    return (-10);
  }
  sprintf(request, "_%s._tcp.%s", proto, domain);
  ldap_pvt_thread_mutex_lock(&ldap_int_resolv_mutex);
  rc = 52;
  len = res_query(request, ns_c_in, ns_t_srv, reply, (sizeof((reply))));
  if (len >= 0) {
    unsigned char * p;
    unsigned char * rend = reply + len;
    char host[65536];
    int status;
    u_short query_id;
    u_short port;
    u_short priority;
    u_short weight;
    p = reply;
    query_id = (p[0] << 8) | p[1];
    p += 12;
    status = dn_expand(reply, rend, p, host, (sizeof((host))));
    if (status < 0) {
      goto out;
    }
    p += status;
    p += 4;
    while (p < rend) {
      int type;
      int class;
      int ttl;
      int size;
      status = dn_expand(reply, rend, p, host, (sizeof((host))));
      if (status < 0) {
        goto out;
      }
      p += status;
      if (rend - p < 10)
        goto out;
      type = (p[0] << 8) | p[1];
      p += 2;
      class = (p[0] << 8) | p[1];
      p += 2;
      ttl = (p[0] << 24) | (p[1] << 16) | (p[2] << 8) | p[3];
      p += 4;
      size = (p[0] << 8) | p[1];
      p += 2;
      if (type == ns_t_srv) {
        if ((size < 6) || (p + 6 >= rend))
          goto out;
        status = dn_expand(reply, rend, p + 6, host, (sizeof((host))));
        if (status < 0) {
          goto out;
        }
        priority = (p[0] << 8) | p[1];
        weight = (p[2] << 8) | p[3];
        port = (p[4] << 8) | p[5];
        if (port == 0 || host[0] == '\x00') {
          goto add_size;
        }
        hostent_head = (srv_record *)(ber_memrealloc_x((hostent_head), ((hostent_count + 1) * ((sizeof(srv_record)))), ((void *)0)));
        if (hostent_head == ((void *)0)) {
          rc = (-10);
          goto out;
        }
        hostent_head[hostent_count].priority = priority;
        hostent_head[hostent_count].weight = weight;
        hostent_head[hostent_count].port = port;
        strncpy(hostent_head[hostent_count].hostname, host, 254 - 1);
        hostent_head[hostent_count].hostname[254 - 1] = '\x00';
        hostent_count++;
      }
      add_size:
      ;
      p += size;
    }
    if (!hostent_head)
      goto out;
    qsort(hostent_head, hostent_count, (sizeof(srv_record)), srv_cmp);
    if (!srv_seed) {
      int seed = time(((void *)0)) ^ query_id;
      if (!seed)
        seed++;
      srv_srand(seed);
    }
    j = 0;
    priority = hostent_head[0].priority;
    for (i = 1; i < hostent_count; i++) {
      if (hostent_head[i].priority != priority) {
        priority = hostent_head[i].priority;
        if (i - j > 1)
          srv_shuffle(hostent_head + j, i - j);
        j = i;
      }
    }
    if (i - j > 1)
      srv_shuffle(hostent_head + j, i - j);
    for (i = 0; i < hostent_count; i++) {
      int buflen;
      buflen = strlen(hostent_head[i].hostname) + ((sizeof((":65535 "))) - 1);
      hostlist = (char *)(ber_memrealloc_x((hostlist), (cur + buflen + 1), ((void *)0)));
      if (hostlist == ((void *)0)) {
        rc = (-10);
        goto out;
      }
      if (cur > 0) {
        hostlist[cur++] = ' ';
      }
      cur += sprintf(&hostlist[cur], "%s:%hu", hostent_head[i].hostname, hostent_head[i].port);
    }
  }
  if (hostlist == ((void *)0)) {
    rc = 52;
    goto out;
  }
  rc = 0;
  *list = hostlist;
  out:
  ldap_pvt_thread_mutex_unlock(&ldap_int_resolv_mutex);
  if (request != ((void *)0)) {
    (ber_memfree_x((request), ((void *)0)));
  }
  if (hostent_head != ((void *)0)) {
    (ber_memfree_x((hostent_head), ((void *)0)));
  }
  if (rc != 0 && hostlist != ((void *)0)) {
    (ber_memfree_x((hostlist), ((void *)0)));
  }
  return rc;
}

c_tu_end sourceTU

end OpenLDAP.Libldap.Dnssrv
