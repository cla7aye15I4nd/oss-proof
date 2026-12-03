import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace Krb5.LibKadm5.KadmRpcXdr

open C99

c_tu_begin sourceTU "src/lib/kadm5/kadm_rpc_xdr.c"


c_typedef unsigned char __u_char;

c_typedef unsigned int __u_int;

c_typedef unsigned char __uint8_t;

c_typedef short __int16_t;

c_typedef unsigned short __uint16_t;

c_typedef int __int32_t;

c_typedef unsigned int __uint32_t;

c_typedef char * __caddr_t;

c_typedef __u_char u_char;

c_typedef __u_int u_int;

c_typedef __caddr_t caddr_t;

c_typedef unsigned long size_t;

c_typedef __int16_t int16_t;

c_typedef __int32_t int32_t;

c_typedef __uint8_t uint8_t;

c_typedef __uint16_t uint16_t;

c_typedef __uint32_t uint32_t;

c_pp "extern void * malloc(size_t) __attribute__((nothrow, malloc));"
c_proto extern void * malloc(size_t __size);

c_pp "extern void free(void *) __attribute__((nothrow));"
c_proto extern void free(void * __ptr);

c_typedef int32_t rpc_inline_t;

c_typedef int bool_t;

c_enum xdr_op { XDR_ENCODE = 0, XDR_DECODE = 1, XDR_FREE = 2 };

c_fwd struct xdr_ops;

c_fwd struct XDR;

c_struct xdr_ops {
  bool_t (*x_getlong)(struct XDR *, long *);
  bool_t (*x_putlong)(struct XDR *, long *);
  bool_t (*x_getbytes)(struct XDR *, caddr_t, u_int);
  bool_t (*x_putbytes)(struct XDR *, caddr_t, u_int);
  u_int (*x_getpostn)(struct XDR *);
  bool_t (*x_setpostn)(struct XDR *, u_int);
  rpc_inline_t * (*x_inline)(struct XDR *, int);
  void (*x_destroy)(struct XDR *);
};

c_struct XDR {
  enum xdr_op x_op;
  struct xdr_ops * x_ops;
  caddr_t x_public;
  void * x_private;
  caddr_t x_base;
  int x_handy;
};

c_typedef struct XDR XDR;

c_typedef bool_t (*xdrproc_t)(XDR *, void *);

c_proto extern bool_t gssrpc_xdr_int(XDR * arg0, int * arg1);

c_proto extern bool_t gssrpc_xdr_u_int(XDR * arg0, u_int * arg1);

c_proto extern bool_t gssrpc_xdr_long(XDR * arg0, long * arg1);

c_proto extern bool_t gssrpc_xdr_bool(XDR * arg0, bool_t * arg1);

c_proto extern bool_t gssrpc_xdr_array(XDR * arg0, caddr_t * arg1, u_int * arg2, u_int arg3, u_int arg4, xdrproc_t arg5);

c_proto extern bool_t gssrpc_xdr_bytes(XDR * arg0, char * * arg1, u_int * arg2, u_int arg3);

c_proto extern bool_t gssrpc_xdr_opaque(XDR * arg0, caddr_t arg1, u_int arg2);

c_proto extern bool_t gssrpc_xdr_u_char(XDR * arg0, u_char * arg1);

c_proto extern bool_t gssrpc_xdr_int32(XDR * arg0, int32_t * arg1);

c_proto extern bool_t gssrpc_xdr_u_int32(XDR * arg0, uint32_t * arg1);

c_proto extern void gssrpc_xdr_free(xdrproc_t arg0, void * arg1);

c_typedef uint8_t krb5_octet;

c_typedef int16_t krb5_int16;

c_typedef uint16_t krb5_ui_2;

c_typedef int32_t krb5_int32;

c_typedef uint32_t krb5_ui_4;

c_typedef unsigned int krb5_boolean;

c_typedef unsigned int krb5_kvno;

c_typedef krb5_int32 krb5_enctype;

c_typedef krb5_int32 krb5_flags;

c_typedef krb5_int32 krb5_timestamp;

c_typedef krb5_int32 krb5_deltat;

c_typedef krb5_int32 krb5_error_code;

c_typedef krb5_error_code krb5_magic;

c_struct _krb5_data {
  krb5_magic magic;
  unsigned int length;
  char * data;
};

c_typedef struct _krb5_data krb5_data;

c_struct krb5_principal_data {
  krb5_magic magic;
  krb5_data realm;
  krb5_data * data;
  krb5_int32 length;
  krb5_int32 type;
};

c_typedef struct krb5_principal_data krb5_principal_data;

c_typedef krb5_principal_data * krb5_principal;

c_typedef const krb5_principal_data * krb5_const_principal;

c_fwd struct _krb5_context;

c_typedef struct _krb5_context * krb5_context;

c_struct _krb5_keyblock {
  krb5_magic magic;
  krb5_enctype enctype;
  unsigned int length;
  krb5_octet * contents;
};

c_typedef struct _krb5_keyblock krb5_keyblock;

c_proto krb5_error_code krb5_parse_name(krb5_context context, const char * name, krb5_principal * principal_out);

c_proto krb5_error_code krb5_unparse_name(krb5_context context, krb5_const_principal principal, char * * name);

c_proto void krb5_free_principal(krb5_context context, krb5_principal val);

c_pp "extern int * __errno_location(void) __attribute__((nothrow, const));"
c_proto extern int * __errno_location(void);

c_struct _krb5_tl_data {
  struct _krb5_tl_data * tl_data_next;
  krb5_int16 tl_data_type;
  krb5_ui_2 tl_data_length;
  krb5_octet * tl_data_contents;
};

c_typedef struct _krb5_tl_data krb5_tl_data;

c_struct krb5_string_attr_st {
  char * key;
  char * value;
};

c_typedef struct krb5_string_attr_st krb5_string_attr;

c_struct _krb5_key_data {
  krb5_int16 key_data_ver;
  krb5_ui_2 key_data_kvno;
  krb5_int16 key_data_type[2];
  krb5_ui_2 key_data_length[2];
  krb5_octet * key_data_contents[2];
};

c_typedef struct _krb5_key_data krb5_key_data;

c_struct _krb5_keysalt {
  krb5_int16 type;
  krb5_data data;
};

c_typedef struct _krb5_keysalt krb5_keysalt;

c_struct __krb5_key_salt_tuple {
  krb5_enctype ks_enctype;
  krb5_int32 ks_salttype;
};

c_typedef struct __krb5_key_salt_tuple krb5_key_salt_tuple;

c_typedef long kadm5_ret_t;

c_struct _kadm5_principal_ent_t {
  krb5_principal principal;
  krb5_timestamp princ_expire_time;
  krb5_timestamp last_pwd_change;
  krb5_timestamp pw_expiration;
  krb5_deltat max_life;
  krb5_principal mod_name;
  krb5_timestamp mod_date;
  krb5_flags attributes;
  krb5_kvno kvno;
  krb5_kvno mkvno;
  char * policy;
  long aux_attributes;
  krb5_deltat max_renewable_life;
  krb5_timestamp last_success;
  krb5_timestamp last_failed;
  krb5_kvno fail_auth_count;
  krb5_int16 n_key_data;
  krb5_int16 n_tl_data;
  krb5_tl_data * tl_data;
  krb5_key_data * key_data;
};

c_typedef struct _kadm5_principal_ent_t kadm5_principal_ent_rec;

c_struct _kadm5_policy_ent_t {
  char * policy;
  long pw_min_life;
  long pw_max_life;
  long pw_min_length;
  long pw_min_classes;
  long pw_history_num;
  long policy_refcnt;
  krb5_kvno pw_max_fail;
  krb5_deltat pw_failcnt_interval;
  krb5_deltat pw_lockout_duration;
  krb5_flags attributes;
  krb5_deltat max_life;
  krb5_deltat max_renewable_life;
  char * allowed_keysalts;
  krb5_int16 n_tl_data;
  krb5_tl_data * tl_data;
};

c_typedef struct _kadm5_policy_ent_t kadm5_policy_ent_rec;

c_struct _kadm5_key_data {
  krb5_kvno kvno;
  krb5_keyblock key;
  krb5_keysalt salt;
};

c_typedef struct _kadm5_key_data kadm5_key_data;

c_proto krb5_error_code kadm5_init_krb5_context(krb5_context * arg0);

c_struct cprinc_arg {
  krb5_ui_4 api_version;
  kadm5_principal_ent_rec rec;
  long mask;
  char * passwd;
};

c_typedef struct cprinc_arg cprinc_arg;

c_struct cprinc3_arg {
  krb5_ui_4 api_version;
  kadm5_principal_ent_rec rec;
  long mask;
  int n_ks_tuple;
  krb5_key_salt_tuple * ks_tuple;
  char * passwd;
};

c_typedef struct cprinc3_arg cprinc3_arg;

c_struct generic_ret {
  krb5_ui_4 api_version;
  kadm5_ret_t code;
};

c_typedef struct generic_ret generic_ret;

c_struct dprinc_arg {
  krb5_ui_4 api_version;
  krb5_principal princ;
};

c_typedef struct dprinc_arg dprinc_arg;

c_struct mprinc_arg {
  krb5_ui_4 api_version;
  kadm5_principal_ent_rec rec;
  long mask;
};

c_typedef struct mprinc_arg mprinc_arg;

c_struct rprinc_arg {
  krb5_ui_4 api_version;
  krb5_principal src;
  krb5_principal dest;
};

c_typedef struct rprinc_arg rprinc_arg;

c_struct gprincs_arg {
  krb5_ui_4 api_version;
  char * exp;
};

c_typedef struct gprincs_arg gprincs_arg;

c_struct gprincs_ret {
  krb5_ui_4 api_version;
  kadm5_ret_t code;
  char * * princs;
  int count;
};

c_typedef struct gprincs_ret gprincs_ret;

c_struct chpass_arg {
  krb5_ui_4 api_version;
  krb5_principal princ;
  char * pass;
};

c_typedef struct chpass_arg chpass_arg;

c_struct chpass3_arg {
  krb5_ui_4 api_version;
  krb5_principal princ;
  krb5_boolean keepold;
  int n_ks_tuple;
  krb5_key_salt_tuple * ks_tuple;
  char * pass;
};

c_typedef struct chpass3_arg chpass3_arg;

c_struct setkey_arg {
  krb5_ui_4 api_version;
  krb5_principal princ;
  krb5_keyblock * keyblocks;
  int n_keys;
};

c_typedef struct setkey_arg setkey_arg;

c_struct setkey3_arg {
  krb5_ui_4 api_version;
  krb5_principal princ;
  krb5_boolean keepold;
  int n_ks_tuple;
  krb5_key_salt_tuple * ks_tuple;
  krb5_keyblock * keyblocks;
  int n_keys;
};

c_typedef struct setkey3_arg setkey3_arg;

c_struct setkey4_arg {
  krb5_ui_4 api_version;
  krb5_principal princ;
  krb5_boolean keepold;
  kadm5_key_data * key_data;
  int n_key_data;
};

c_typedef struct setkey4_arg setkey4_arg;

c_struct chrand_arg {
  krb5_ui_4 api_version;
  krb5_principal princ;
};

c_typedef struct chrand_arg chrand_arg;

c_struct chrand3_arg {
  krb5_ui_4 api_version;
  krb5_principal princ;
  krb5_boolean keepold;
  int n_ks_tuple;
  krb5_key_salt_tuple * ks_tuple;
};

c_typedef struct chrand3_arg chrand3_arg;

c_struct chrand_ret {
  krb5_ui_4 api_version;
  kadm5_ret_t code;
  krb5_keyblock key;
  krb5_keyblock * keys;
  int n_keys;
};

c_typedef struct chrand_ret chrand_ret;

c_struct gprinc_arg {
  krb5_ui_4 api_version;
  krb5_principal princ;
  long mask;
};

c_typedef struct gprinc_arg gprinc_arg;

c_struct gprinc_ret {
  krb5_ui_4 api_version;
  kadm5_ret_t code;
  kadm5_principal_ent_rec rec;
};

c_typedef struct gprinc_ret gprinc_ret;

c_struct cpol_arg {
  krb5_ui_4 api_version;
  kadm5_policy_ent_rec rec;
  long mask;
};

c_typedef struct cpol_arg cpol_arg;

c_struct dpol_arg {
  krb5_ui_4 api_version;
  char * name;
};

c_typedef struct dpol_arg dpol_arg;

c_struct mpol_arg {
  krb5_ui_4 api_version;
  kadm5_policy_ent_rec rec;
  long mask;
};

c_typedef struct mpol_arg mpol_arg;

c_struct gpol_arg {
  krb5_ui_4 api_version;
  char * name;
};

c_typedef struct gpol_arg gpol_arg;

c_struct gpol_ret {
  krb5_ui_4 api_version;
  kadm5_ret_t code;
  kadm5_policy_ent_rec rec;
};

c_typedef struct gpol_ret gpol_ret;

c_struct gpols_arg {
  krb5_ui_4 api_version;
  char * exp;
};

c_typedef struct gpols_arg gpols_arg;

c_struct gpols_ret {
  krb5_ui_4 api_version;
  kadm5_ret_t code;
  char * * pols;
  int count;
};

c_typedef struct gpols_ret gpols_ret;

c_struct getprivs_ret {
  krb5_ui_4 api_version;
  kadm5_ret_t code;
  long privs;
};

c_typedef struct getprivs_ret getprivs_ret;

c_struct purgekeys_arg {
  krb5_ui_4 api_version;
  krb5_principal princ;
  int keepkvno;
};

c_typedef struct purgekeys_arg purgekeys_arg;

c_struct gstrings_arg {
  krb5_ui_4 api_version;
  krb5_principal princ;
};

c_typedef struct gstrings_arg gstrings_arg;

c_struct gstrings_ret {
  krb5_ui_4 api_version;
  kadm5_ret_t code;
  krb5_string_attr * strings;
  int count;
};

c_typedef struct gstrings_ret gstrings_ret;

c_struct sstring_arg {
  krb5_ui_4 api_version;
  krb5_principal princ;
  char * key;
  char * value;
};

c_typedef struct sstring_arg sstring_arg;

c_struct getpkeys_arg {
  krb5_ui_4 api_version;
  krb5_principal princ;
  krb5_kvno kvno;
};

c_typedef struct getpkeys_arg getpkeys_arg;

c_struct getpkeys_ret {
  krb5_ui_4 api_version;
  kadm5_ret_t code;
  kadm5_key_data * key_data;
  int n_key_data;
};

c_typedef struct getpkeys_ret getpkeys_ret;

c_struct calias_arg {
  krb5_ui_4 api_version;
  krb5_principal alias;
  krb5_principal target;
};

c_typedef struct calias_arg calias_arg;

c_pp "extern void * memset(void *, int, size_t) __attribute__((nothrow, nonnull(1)));"
c_proto extern void * memset(void * __s, int __c, size_t __n);

c_pp "extern void * memchr(const void *, int, size_t) __attribute__((nothrow, pure, nonnull(1)));"
c_proto extern void * memchr(const void * __s, int __c, size_t __n);

c_pp "extern unsigned long strlen(const char *) __attribute__((nothrow, pure, nonnull(1)));"
c_proto extern unsigned long strlen(const char * __s);

c_proto bool_t xdr_ui_4(XDR * xdrs, krb5_ui_4 * objp);

c_proto bool_t xdr_nullstring(XDR * xdrs, char * * objp);

c_proto bool_t xdr_nulltype(XDR * xdrs, void * * objp, xdrproc_t proc);

c_proto bool_t xdr_krb5_timestamp(XDR * xdrs, krb5_timestamp * objp);

c_proto bool_t xdr_krb5_kvno(XDR * xdrs, krb5_kvno * objp);

c_proto bool_t xdr_krb5_deltat(XDR * xdrs, krb5_deltat * objp);

c_proto bool_t xdr_krb5_flags(XDR * xdrs, krb5_flags * objp);

c_proto bool_t xdr_krb5_ui_4(XDR * xdrs, krb5_ui_4 * objp);

c_proto bool_t xdr_krb5_int16(XDR * xdrs, krb5_int16 * objp);

c_proto bool_t xdr_krb5_ui_2(XDR * xdrs, krb5_ui_2 * objp);

c_proto bool_t xdr_krb5_key_data_nocontents(XDR * xdrs, krb5_key_data * objp);

c_proto bool_t xdr_krb5_key_salt_tuple(XDR * xdrs, krb5_key_salt_tuple * objp);

c_proto bool_t xdr_krb5_tl_data(XDR * xdrs, krb5_tl_data * * tl_data_head);

c_proto bool_t xdr_kadm5_ret_t(XDR * xdrs, kadm5_ret_t * objp);

c_proto bool_t xdr_kadm5_principal_ent_rec(XDR * xdrs, kadm5_principal_ent_rec * objp);

c_proto bool_t xdr_kadm5_policy_ent_rec(XDR * xdrs, kadm5_policy_ent_rec * objp);

c_proto bool_t xdr_cprinc_arg(XDR * xdrs, cprinc_arg * objp);

c_proto bool_t xdr_cprinc3_arg(XDR * xdrs, cprinc3_arg * objp);

c_proto bool_t xdr_generic_ret(XDR * xdrs, generic_ret * objp);

c_proto bool_t xdr_dprinc_arg(XDR * xdrs, dprinc_arg * objp);

c_proto bool_t xdr_mprinc_arg(XDR * xdrs, mprinc_arg * objp);

c_proto bool_t xdr_rprinc_arg(XDR * xdrs, rprinc_arg * objp);

c_proto bool_t xdr_chpass_arg(XDR * xdrs, chpass_arg * objp);

c_proto bool_t xdr_chpass3_arg(XDR * xdrs, chpass3_arg * objp);

c_proto bool_t xdr_setkey_arg(XDR * xdrs, setkey_arg * objp);

c_proto bool_t xdr_setkey3_arg(XDR * xdrs, setkey3_arg * objp);

c_proto bool_t xdr_setkey4_arg(XDR * xdrs, setkey4_arg * objp);

c_proto bool_t xdr_chrand_arg(XDR * xdrs, chrand_arg * objp);

c_proto bool_t xdr_chrand3_arg(XDR * xdrs, chrand3_arg * objp);

c_proto bool_t xdr_chrand_ret(XDR * xdrs, chrand_ret * objp);

c_proto bool_t xdr_gprinc_arg(XDR * xdrs, gprinc_arg * objp);

c_proto bool_t xdr_gprinc_ret(XDR * xdrs, gprinc_ret * objp);

c_proto bool_t xdr_gprincs_arg(XDR * xdrs, gprincs_arg * objp);

c_proto bool_t xdr_gprincs_ret(XDR * xdrs, gprincs_ret * objp);

c_proto bool_t xdr_cpol_arg(XDR * xdrs, cpol_arg * objp);

c_proto bool_t xdr_dpol_arg(XDR * xdrs, dpol_arg * objp);

c_proto bool_t xdr_mpol_arg(XDR * xdrs, mpol_arg * objp);

c_proto bool_t xdr_gpol_arg(XDR * xdrs, gpol_arg * objp);

c_proto bool_t xdr_gpol_ret(XDR * xdrs, gpol_ret * objp);

c_proto bool_t xdr_gpols_arg(XDR * xdrs, gpols_arg * objp);

c_proto bool_t xdr_gpols_ret(XDR * xdrs, gpols_ret * objp);

c_proto bool_t xdr_getprivs_ret(XDR * xdrs, getprivs_ret * objp);

c_proto bool_t xdr_purgekeys_arg(XDR * xdrs, purgekeys_arg * objp);

c_proto bool_t xdr_gstrings_arg(XDR * xdrs, gstrings_arg * objp);

c_proto bool_t xdr_gstrings_ret(XDR * xdrs, gstrings_ret * objp);

c_proto bool_t xdr_sstring_arg(XDR * xdrs, sstring_arg * objp);

c_proto bool_t xdr_krb5_principal(XDR * xdrs, krb5_principal * objp);

c_proto bool_t xdr_krb5_octet(XDR * xdrs, krb5_octet * objp);

c_proto bool_t xdr_krb5_enctype(XDR * xdrs, krb5_enctype * objp);

c_proto bool_t xdr_krb5_salttype(XDR * xdrs, krb5_int32 * objp);

c_proto bool_t xdr_krb5_keyblock(XDR * xdrs, krb5_keyblock * objp);

c_proto bool_t xdr_krb5_string_attr(XDR * xdrs, krb5_string_attr * objp);

c_proto bool_t xdr_kadm5_key_data(XDR * xdrs, kadm5_key_data * objp);

c_proto bool_t xdr_getpkeys_arg(XDR * xdrs, getpkeys_arg * objp);

c_proto bool_t xdr_getpkeys_ret(XDR * xdrs, getpkeys_ret * objp);

c_proto bool_t xdr_calias_arg(XDR * xdrs, calias_arg * objp);

c_proto static bool_t _xdr_kadm5_principal_ent_rec(XDR * xdrs, kadm5_principal_ent_rec * objp, int v);

c_proto static bool_t _xdr_kadm5_policy_ent_rec(XDR * xdrs, kadm5_policy_ent_rec * objp, int vers);

c_fn bool_t xdr_ui_4(XDR * xdrs, krb5_ui_4 * objp) {
  return gssrpc_xdr_u_int32(xdrs, (uint32_t *)objp);
}

c_fn bool_t xdr_nullstring(XDR * xdrs, char * * objp) {
  u_int size;
  if (xdrs->x_op == XDR_ENCODE) {
    if (*objp == ((void *)0))
      size = 0;
    else
      size = strlen(*objp) + 1;
  }
  if (!gssrpc_xdr_u_int(xdrs, &size) || (size > (64U * 1024U) && xdrs->x_op != XDR_FREE)) {
    return (0);
  }
  switch (xdrs->x_op) {
  case XDR_DECODE:
    if (size == 0) {
      *objp = ((void *)0);
      return (1);
    } else
      if (*objp == ((void *)0)) {
        *objp = (char *)malloc(size);
        if (*objp == ((void *)0)) {
          (*__errno_location()) = 12;
          return (0);
        }
      }
  if (!gssrpc_xdr_opaque(xdrs, *objp, size))
    return (0);
  if ((*objp)[size - 1] != '\x00')
    return (0);
  if (memchr(*objp, '\x00', size - 1) != ((void *)0))
    return (0);
  return (1);
  case XDR_ENCODE:
    if (size != 0)
      return (gssrpc_xdr_opaque(xdrs, *objp, size));
  return (1);
  case XDR_FREE:
    if (*objp != ((void *)0))
      free(*objp);
  *objp = ((void *)0);
  return (1);
  }
  return (0);
}

c_fn bool_t xdr_nulltype(XDR * xdrs, void * * objp, xdrproc_t proc) {
  bool_t null;
  switch (xdrs->x_op) {
  case XDR_DECODE:
    if (!gssrpc_xdr_bool(xdrs, &null))
      return (0);
  if (null) {
    *objp = ((void *)0);
    return (1);
  }
  return (*proc)(xdrs, objp);
  case XDR_ENCODE:
    if (*objp == ((void *)0))
      null = (1);
    else
      null = (0);
  if (!gssrpc_xdr_bool(xdrs, &null))
    return (0);
  if (null == (0))
    return (*proc)(xdrs, objp);
  return (1);
  case XDR_FREE:
    if (*objp)
      return (*proc)(xdrs, objp);
  return (1);
  }
  return (0);
}

c_fn bool_t xdr_krb5_timestamp(XDR * xdrs, krb5_timestamp * objp) {
  if (!gssrpc_xdr_int32(xdrs, (int32_t *)objp)) {
    return ((0));
  }
  return ((1));
}

c_fn bool_t xdr_krb5_kvno(XDR * xdrs, krb5_kvno * objp) {
  return gssrpc_xdr_u_int(xdrs, objp);
}

c_fn bool_t xdr_krb5_deltat(XDR * xdrs, krb5_deltat * objp) {
  if (!gssrpc_xdr_int32(xdrs, (int32_t *)objp)) {
    return ((0));
  }
  return ((1));
}

c_fn bool_t xdr_krb5_flags(XDR * xdrs, krb5_flags * objp) {
  if (!gssrpc_xdr_int32(xdrs, (int32_t *)objp)) {
    return ((0));
  }
  return ((1));
}

c_fn bool_t xdr_krb5_ui_4(XDR * xdrs, krb5_ui_4 * objp) {
  if (!gssrpc_xdr_u_int32(xdrs, (uint32_t *)objp)) {
    return ((0));
  }
  return ((1));
}

c_fn bool_t xdr_krb5_int16(XDR * xdrs, krb5_int16 * objp) {
  int tmp;
  tmp = (int)*objp;
  if (!gssrpc_xdr_int(xdrs, &tmp))
    return ((0));
  *objp = (krb5_int16)tmp;
  return ((1));
}

c_fn bool_t xdr_krb5_ui_2(XDR * xdrs, krb5_ui_2 * objp) {
  unsigned int tmp;
  tmp = (unsigned int)*objp;
  if (!gssrpc_xdr_u_int(xdrs, &tmp))
    return ((0));
  *objp = (krb5_ui_2)tmp;
  return ((1));
}

c_fn static bool_t xdr_krb5_boolean(XDR * xdrs, krb5_boolean * kbool) {
  bool_t val;
  switch (xdrs->x_op) {
  case XDR_DECODE:
    if (!gssrpc_xdr_bool(xdrs, &val))
      return (0);
  *kbool = (val == (0)) ? (0) : (1);
  return (1);
  case XDR_ENCODE:
    val = *kbool ? (1) : (0);
  return gssrpc_xdr_bool(xdrs, &val);
  case XDR_FREE:
    return (1);
  }
  return (0);
}

c_fn bool_t xdr_krb5_key_data_nocontents(XDR * xdrs, krb5_key_data * objp) {
  unsigned int tmp;
  if (xdrs->x_op == XDR_DECODE)
    memset(objp, 0, (sizeof(krb5_key_data)));
  if (!xdr_krb5_int16(xdrs, &objp->key_data_ver)) {
    return ((0));
  }
  if (!xdr_krb5_ui_2(xdrs, &objp->key_data_kvno)) {
    return ((0));
  }
  if (!xdr_krb5_int16(xdrs, &objp->key_data_type[0])) {
    return ((0));
  }
  if (objp->key_data_ver > 1) {
    if (!xdr_krb5_int16(xdrs, &objp->key_data_type[1])) {
      return ((0));
    }
  }
  if (xdrs->x_op == XDR_FREE) {
    tmp = (unsigned int)objp->key_data_length[0];
    if (!gssrpc_xdr_bytes(xdrs, (char * *)&objp->key_data_contents[0], &tmp, (64U * 1024U)))
      return (0);
    tmp = (unsigned int)objp->key_data_length[1];
    if (!gssrpc_xdr_bytes(xdrs, (char * *)&objp->key_data_contents[1], &tmp, (64U * 1024U)))
      return (0);
  }
  return ((1));
}

c_fn bool_t xdr_krb5_key_salt_tuple(XDR * xdrs, krb5_key_salt_tuple * objp) {
  if (!xdr_krb5_enctype(xdrs, &objp->ks_enctype))
    return (0);
  if (!xdr_krb5_salttype(xdrs, &objp->ks_salttype))
    return (0);
  return (1);
}

c_fn bool_t xdr_krb5_tl_data(XDR * xdrs, krb5_tl_data * * tl_data_head) {
  krb5_tl_data * tl = ((void *)0);
  krb5_tl_data * tl2 = ((void *)0);
  bool_t more;
  unsigned int len;
  XDR fxdrs;
  switch (xdrs->x_op) {
  case XDR_FREE:
    tl = tl2 = *tl_data_head;
  while (tl) {
    tl2 = tl->tl_data_next;
    free(tl->tl_data_contents);
    free(tl);
    tl = tl2;
  }
  *tl_data_head = ((void *)0);
  break;
  case XDR_ENCODE:
    tl = *tl_data_head;
  while (1) {
    more = (tl != ((void *)0));
    if (!gssrpc_xdr_bool(xdrs, &more))
      return (0);
    if (tl == ((void *)0))
      break;
    if (!xdr_krb5_int16(xdrs, &tl->tl_data_type))
      return (0);
    len = tl->tl_data_length;
    if (!gssrpc_xdr_bytes(xdrs, (char * *)&tl->tl_data_contents, &len, (64U * 1024U)))
      return (0);
    tl = tl->tl_data_next;
  }
  break;
  case XDR_DECODE:
    tl = ((void *)0);
  while (1) {
    if (!gssrpc_xdr_bool(xdrs, &more))
      goto decode_fail;
    if (more == (0))
      break;
    tl2 = (krb5_tl_data *)malloc((sizeof(krb5_tl_data)));
    if (tl2 == ((void *)0))
      goto decode_fail;
    memset(tl2, 0, (sizeof(krb5_tl_data)));
    if (!xdr_krb5_int16(xdrs, &tl2->tl_data_type))
      goto decode_fail;
    if (!gssrpc_xdr_bytes(xdrs, (char * *)&tl2->tl_data_contents, &len, (64U * 1024U)))
      goto decode_fail;
    tl2->tl_data_length = len;
    tl2->tl_data_next = tl;
    tl = tl2;
    tl2 = ((void *)0);
  }
  *tl_data_head = tl;
  break;
  }
  return (1);
  decode_fail:
  fxdrs.x_op = XDR_FREE;
  (void)xdr_krb5_tl_data(&fxdrs, &tl);
  (void)xdr_krb5_tl_data(&fxdrs, &tl2);
  return (0);
}

c_fn bool_t xdr_kadm5_ret_t(XDR * xdrs, kadm5_ret_t * objp) {
  uint32_t tmp;
  if (xdrs->x_op == XDR_ENCODE)
    tmp = (uint32_t)*objp;
  if (!gssrpc_xdr_u_int32(xdrs, &tmp))
    return ((0));
  if (xdrs->x_op == XDR_DECODE)
    *objp = (kadm5_ret_t)tmp;
  return ((1));
}

c_fn bool_t xdr_kadm5_principal_ent_rec(XDR * xdrs, kadm5_principal_ent_rec * objp) {
  return _xdr_kadm5_principal_ent_rec(xdrs, objp, (305420032 | 3));
}

c_fn static bool_t _xdr_kadm5_principal_ent_rec(XDR * xdrs, kadm5_principal_ent_rec * objp, int v) {
  unsigned int n;
  bool_t r;
  if (!xdr_krb5_principal(xdrs, &objp->principal)) {
    return ((0));
  }
  if (!xdr_krb5_timestamp(xdrs, &objp->princ_expire_time)) {
    return ((0));
  }
  if (!xdr_krb5_timestamp(xdrs, &objp->last_pwd_change)) {
    return ((0));
  }
  if (!xdr_krb5_timestamp(xdrs, &objp->pw_expiration)) {
    return ((0));
  }
  if (!xdr_krb5_deltat(xdrs, &objp->max_life)) {
    return ((0));
  }
  if (!xdr_nulltype(xdrs, (void * *)&objp->mod_name, (xdrproc_t)xdr_krb5_principal)) {
    return ((0));
  }
  if (!xdr_krb5_timestamp(xdrs, &objp->mod_date)) {
    return ((0));
  }
  if (!xdr_krb5_flags(xdrs, &objp->attributes)) {
    return ((0));
  }
  if (!xdr_krb5_kvno(xdrs, &objp->kvno)) {
    return ((0));
  }
  if (!xdr_krb5_kvno(xdrs, &objp->mkvno)) {
    return ((0));
  }
  if (!xdr_nullstring(xdrs, &objp->policy)) {
    return ((0));
  }
  if (!gssrpc_xdr_long(xdrs, &objp->aux_attributes)) {
    return ((0));
  }
  if (!xdr_krb5_deltat(xdrs, &objp->max_renewable_life)) {
    return ((0));
  }
  if (!xdr_krb5_timestamp(xdrs, &objp->last_success)) {
    return ((0));
  }
  if (!xdr_krb5_timestamp(xdrs, &objp->last_failed)) {
    return ((0));
  }
  if (!xdr_krb5_kvno(xdrs, &objp->fail_auth_count)) {
    return ((0));
  }
  if (!xdr_krb5_int16(xdrs, &objp->n_key_data)) {
    return ((0));
  }
  if (xdrs->x_op == XDR_DECODE && objp->n_key_data < 0) {
    return ((0));
  }
  if (!xdr_krb5_int16(xdrs, &objp->n_tl_data)) {
    return ((0));
  }
  if (!xdr_nulltype(xdrs, (void * *)&objp->tl_data, (xdrproc_t)xdr_krb5_tl_data)) {
    return (0);
  }
  n = objp->n_key_data;
  r = gssrpc_xdr_array(xdrs, (caddr_t *)&objp->key_data, &n, objp->n_key_data, (sizeof(krb5_key_data)), (xdrproc_t)xdr_krb5_key_data_nocontents);
  objp->n_key_data = n;
  if (!r) {
    return ((0));
  }
  return ((1));
}

c_fn static bool_t _xdr_kadm5_policy_ent_rec(XDR * xdrs, kadm5_policy_ent_rec * objp, int vers) {
  if (!xdr_nullstring(xdrs, &objp->policy)) {
    return ((0));
  }
  if (!gssrpc_xdr_long(xdrs, &objp->pw_min_life)) {
    return ((0));
  }
  if (!gssrpc_xdr_long(xdrs, &objp->pw_max_life)) {
    return ((0));
  }
  if (!gssrpc_xdr_long(xdrs, &objp->pw_min_length)) {
    return ((0));
  }
  if (!gssrpc_xdr_long(xdrs, &objp->pw_min_classes)) {
    return ((0));
  }
  if (!gssrpc_xdr_long(xdrs, &objp->pw_history_num)) {
    return ((0));
  }
  if (!gssrpc_xdr_long(xdrs, &objp->policy_refcnt)) {
    return ((0));
  }
  if (xdrs->x_op == XDR_DECODE) {
    objp->pw_max_fail = 0;
    objp->pw_failcnt_interval = 0;
    objp->pw_lockout_duration = 0;
    objp->attributes = 0;
    objp->max_life = 0;
    objp->max_renewable_life = 0;
    objp->allowed_keysalts = ((void *)0);
    objp->n_tl_data = 0;
    objp->tl_data = ((void *)0);
  }
  if (vers >= (305420032 | 3)) {
    if (!xdr_krb5_kvno(xdrs, &objp->pw_max_fail))
      return ((0));
    if (!xdr_krb5_deltat(xdrs, &objp->pw_failcnt_interval))
      return ((0));
    if (!xdr_krb5_deltat(xdrs, &objp->pw_lockout_duration))
      return ((0));
  }
  if (vers >= (305420032 | 4)) {
    if (!xdr_krb5_flags(xdrs, &objp->attributes)) {
      return ((0));
    }
    if (!xdr_krb5_deltat(xdrs, &objp->max_life)) {
      return ((0));
    }
    if (!xdr_krb5_deltat(xdrs, &objp->max_renewable_life)) {
      return ((0));
    }
    if (!xdr_nullstring(xdrs, &objp->allowed_keysalts)) {
      return ((0));
    }
    if (!xdr_krb5_int16(xdrs, &objp->n_tl_data)) {
      return ((0));
    }
    if (!xdr_nulltype(xdrs, (void * *)&objp->tl_data, (xdrproc_t)xdr_krb5_tl_data)) {
      return (0);
    }
  }
  return ((1));
}

c_fn bool_t xdr_kadm5_policy_ent_rec(XDR * xdrs, kadm5_policy_ent_rec * objp) {
  return _xdr_kadm5_policy_ent_rec(xdrs, objp, (305420032 | 4));
}

c_fn bool_t xdr_cprinc_arg(XDR * xdrs, cprinc_arg * objp) {
  if (!xdr_ui_4(xdrs, &objp->api_version)) {
    return ((0));
  }
  if (!_xdr_kadm5_principal_ent_rec(xdrs, &objp->rec, objp->api_version)) {
    return ((0));
  }
  if (!gssrpc_xdr_long(xdrs, &objp->mask)) {
    return ((0));
  }
  if (!xdr_nullstring(xdrs, &objp->passwd)) {
    return ((0));
  }
  return ((1));
}

c_fn bool_t xdr_cprinc3_arg(XDR * xdrs, cprinc3_arg * objp) {
  if (!xdr_ui_4(xdrs, &objp->api_version)) {
    return ((0));
  }
  if (!_xdr_kadm5_principal_ent_rec(xdrs, &objp->rec, objp->api_version)) {
    return ((0));
  }
  if (!gssrpc_xdr_long(xdrs, &objp->mask)) {
    return ((0));
  }
  if (!gssrpc_xdr_array(xdrs, (caddr_t *)&objp->ks_tuple, (unsigned int *)&objp->n_ks_tuple, 8192U, (sizeof(krb5_key_salt_tuple)), (xdrproc_t)xdr_krb5_key_salt_tuple)) {
    return ((0));
  }
  if (!xdr_nullstring(xdrs, &objp->passwd)) {
    return ((0));
  }
  return ((1));
}

c_fn bool_t xdr_generic_ret(XDR * xdrs, generic_ret * objp) {
  if (!xdr_ui_4(xdrs, &objp->api_version)) {
    return ((0));
  }
  if (!xdr_kadm5_ret_t(xdrs, &objp->code)) {
    return ((0));
  }
  return ((1));
}

c_fn bool_t xdr_dprinc_arg(XDR * xdrs, dprinc_arg * objp) {
  if (!xdr_ui_4(xdrs, &objp->api_version)) {
    return ((0));
  }
  if (!xdr_krb5_principal(xdrs, &objp->princ)) {
    return ((0));
  }
  return ((1));
}

c_fn bool_t xdr_mprinc_arg(XDR * xdrs, mprinc_arg * objp) {
  if (!xdr_ui_4(xdrs, &objp->api_version)) {
    return ((0));
  }
  if (!_xdr_kadm5_principal_ent_rec(xdrs, &objp->rec, objp->api_version)) {
    return ((0));
  }
  if (!gssrpc_xdr_long(xdrs, &objp->mask)) {
    return ((0));
  }
  return ((1));
}

c_fn bool_t xdr_rprinc_arg(XDR * xdrs, rprinc_arg * objp) {
  if (!xdr_ui_4(xdrs, &objp->api_version)) {
    return ((0));
  }
  if (!xdr_krb5_principal(xdrs, &objp->src)) {
    return ((0));
  }
  if (!xdr_krb5_principal(xdrs, &objp->dest)) {
    return ((0));
  }
  return ((1));
}

c_fn bool_t xdr_gprincs_arg(XDR * xdrs, gprincs_arg * objp) {
  if (!xdr_ui_4(xdrs, &objp->api_version)) {
    return ((0));
  }
  if (!xdr_nullstring(xdrs, &objp->exp)) {
    return ((0));
  }
  return ((1));
}

c_fn bool_t xdr_gprincs_ret(XDR * xdrs, gprincs_ret * objp) {
  if (!xdr_ui_4(xdrs, &objp->api_version)) {
    return ((0));
  }
  if (!xdr_kadm5_ret_t(xdrs, &objp->code)) {
    return ((0));
  }
  if (objp->code == 0) {
    if (!gssrpc_xdr_int(xdrs, &objp->count)) {
      return ((0));
    }
    if (!gssrpc_xdr_array(xdrs, (caddr_t *)&objp->princs, (unsigned int *)&objp->count, ~0, (sizeof(char *)), (xdrproc_t)xdr_nullstring)) {
      return ((0));
    }
  }
  return ((1));
}

c_fn bool_t xdr_chpass_arg(XDR * xdrs, chpass_arg * objp) {
  if (!xdr_ui_4(xdrs, &objp->api_version)) {
    return ((0));
  }
  if (!xdr_krb5_principal(xdrs, &objp->princ)) {
    return ((0));
  }
  if (!xdr_nullstring(xdrs, &objp->pass)) {
    return ((0));
  }
  return ((1));
}

c_fn bool_t xdr_chpass3_arg(XDR * xdrs, chpass3_arg * objp) {
  if (!xdr_ui_4(xdrs, &objp->api_version)) {
    return ((0));
  }
  if (!xdr_krb5_principal(xdrs, &objp->princ)) {
    return ((0));
  }
  if (!xdr_krb5_boolean(xdrs, &objp->keepold)) {
    return ((0));
  }
  if (!gssrpc_xdr_array(xdrs, (caddr_t *)&objp->ks_tuple, (unsigned int *)&objp->n_ks_tuple, 8192U, (sizeof(krb5_key_salt_tuple)), (xdrproc_t)xdr_krb5_key_salt_tuple)) {
    return ((0));
  }
  if (!xdr_nullstring(xdrs, &objp->pass)) {
    return ((0));
  }
  return ((1));
}

c_fn bool_t xdr_setkey_arg(XDR * xdrs, setkey_arg * objp) {
  if (!xdr_ui_4(xdrs, &objp->api_version)) {
    return ((0));
  }
  if (!xdr_krb5_principal(xdrs, &objp->princ)) {
    return ((0));
  }
  if (!gssrpc_xdr_array(xdrs, (caddr_t *)&objp->keyblocks, (unsigned int *)&objp->n_keys, 8192U, (sizeof(krb5_keyblock)), (xdrproc_t)xdr_krb5_keyblock)) {
    return ((0));
  }
  return ((1));
}

c_fn bool_t xdr_setkey3_arg(XDR * xdrs, setkey3_arg * objp) {
  if (!xdr_ui_4(xdrs, &objp->api_version)) {
    return ((0));
  }
  if (!xdr_krb5_principal(xdrs, &objp->princ)) {
    return ((0));
  }
  if (!xdr_krb5_boolean(xdrs, &objp->keepold)) {
    return ((0));
  }
  if (!gssrpc_xdr_array(xdrs, (caddr_t *)&objp->ks_tuple, (unsigned int *)&objp->n_ks_tuple, 8192U, (sizeof(krb5_key_salt_tuple)), (xdrproc_t)xdr_krb5_key_salt_tuple)) {
    return ((0));
  }
  if (!gssrpc_xdr_array(xdrs, (caddr_t *)&objp->keyblocks, (unsigned int *)&objp->n_keys, 8192U, (sizeof(krb5_keyblock)), (xdrproc_t)xdr_krb5_keyblock)) {
    return ((0));
  }
  return ((1));
}

c_fn bool_t xdr_setkey4_arg(XDR * xdrs, setkey4_arg * objp) {
  if (!xdr_ui_4(xdrs, &objp->api_version)) {
    return (0);
  }
  if (!xdr_krb5_principal(xdrs, &objp->princ)) {
    return (0);
  }
  if (!xdr_krb5_boolean(xdrs, &objp->keepold)) {
    return (0);
  }
  if (!gssrpc_xdr_array(xdrs, (caddr_t *)&objp->key_data, (unsigned int *)&objp->n_key_data, 8192U, (sizeof(kadm5_key_data)), (xdrproc_t)xdr_kadm5_key_data)) {
    return (0);
  }
  return (1);
}

c_fn bool_t xdr_chrand_arg(XDR * xdrs, chrand_arg * objp) {
  if (!xdr_ui_4(xdrs, &objp->api_version)) {
    return ((0));
  }
  if (!xdr_krb5_principal(xdrs, &objp->princ)) {
    return ((0));
  }
  return ((1));
}

c_fn bool_t xdr_chrand3_arg(XDR * xdrs, chrand3_arg * objp) {
  if (!xdr_ui_4(xdrs, &objp->api_version)) {
    return ((0));
  }
  if (!xdr_krb5_principal(xdrs, &objp->princ)) {
    return ((0));
  }
  if (!xdr_krb5_boolean(xdrs, &objp->keepold)) {
    return ((0));
  }
  if (!gssrpc_xdr_array(xdrs, (caddr_t *)&objp->ks_tuple, (unsigned int *)&objp->n_ks_tuple, 8192U, (sizeof(krb5_key_salt_tuple)), (xdrproc_t)xdr_krb5_key_salt_tuple)) {
    return ((0));
  }
  return ((1));
}

c_fn bool_t xdr_chrand_ret(XDR * xdrs, chrand_ret * objp) {
  if (!xdr_ui_4(xdrs, &objp->api_version)) {
    return ((0));
  }
  if (!xdr_kadm5_ret_t(xdrs, &objp->code)) {
    return ((0));
  }
  if (objp->code == 0) {
    if (!gssrpc_xdr_array(xdrs, (char * *)&objp->keys, (unsigned int *)&objp->n_keys, 8192U, (sizeof(krb5_keyblock)), (xdrproc_t)xdr_krb5_keyblock))
      return (0);
  }
  return ((1));
}

c_fn bool_t xdr_gprinc_arg(XDR * xdrs, gprinc_arg * objp) {
  if (!xdr_ui_4(xdrs, &objp->api_version)) {
    return ((0));
  }
  if (!xdr_krb5_principal(xdrs, &objp->princ)) {
    return ((0));
  }
  if (!gssrpc_xdr_long(xdrs, &objp->mask)) {
    return (0);
  }
  return ((1));
}

c_fn bool_t xdr_gprinc_ret(XDR * xdrs, gprinc_ret * objp) {
  if (!xdr_ui_4(xdrs, &objp->api_version)) {
    return ((0));
  }
  if (!xdr_kadm5_ret_t(xdrs, &objp->code)) {
    return ((0));
  }
  if (objp->code == 0) {
    if (!_xdr_kadm5_principal_ent_rec(xdrs, &objp->rec, objp->api_version)) {
      return ((0));
    }
  }
  return ((1));
}

c_fn bool_t xdr_cpol_arg(XDR * xdrs, cpol_arg * objp) {
  if (!xdr_ui_4(xdrs, &objp->api_version)) {
    return ((0));
  }
  if (!_xdr_kadm5_policy_ent_rec(xdrs, &objp->rec, objp->api_version)) {
    return ((0));
  }
  if (!gssrpc_xdr_long(xdrs, &objp->mask)) {
    return ((0));
  }
  return ((1));
}

c_fn bool_t xdr_dpol_arg(XDR * xdrs, dpol_arg * objp) {
  if (!xdr_ui_4(xdrs, &objp->api_version)) {
    return ((0));
  }
  if (!xdr_nullstring(xdrs, &objp->name)) {
    return ((0));
  }
  return ((1));
}

c_fn bool_t xdr_mpol_arg(XDR * xdrs, mpol_arg * objp) {
  if (!xdr_ui_4(xdrs, &objp->api_version)) {
    return ((0));
  }
  if (!_xdr_kadm5_policy_ent_rec(xdrs, &objp->rec, objp->api_version)) {
    return ((0));
  }
  if (!gssrpc_xdr_long(xdrs, &objp->mask)) {
    return ((0));
  }
  return ((1));
}

c_fn bool_t xdr_gpol_arg(XDR * xdrs, gpol_arg * objp) {
  if (!xdr_ui_4(xdrs, &objp->api_version)) {
    return ((0));
  }
  if (!xdr_nullstring(xdrs, &objp->name)) {
    return ((0));
  }
  return ((1));
}

c_fn bool_t xdr_gpol_ret(XDR * xdrs, gpol_ret * objp) {
  if (!xdr_ui_4(xdrs, &objp->api_version)) {
    return ((0));
  }
  if (!xdr_kadm5_ret_t(xdrs, &objp->code)) {
    return ((0));
  }
  if (objp->code == 0) {
    if (!_xdr_kadm5_policy_ent_rec(xdrs, &objp->rec, objp->api_version))
      return ((0));
  }
  return ((1));
}

c_fn bool_t xdr_gpols_arg(XDR * xdrs, gpols_arg * objp) {
  if (!xdr_ui_4(xdrs, &objp->api_version)) {
    return ((0));
  }
  if (!xdr_nullstring(xdrs, &objp->exp)) {
    return ((0));
  }
  return ((1));
}

c_fn bool_t xdr_gpols_ret(XDR * xdrs, gpols_ret * objp) {
  if (!xdr_ui_4(xdrs, &objp->api_version)) {
    return ((0));
  }
  if (!xdr_kadm5_ret_t(xdrs, &objp->code)) {
    return ((0));
  }
  if (objp->code == 0) {
    if (!gssrpc_xdr_int(xdrs, &objp->count)) {
      return ((0));
    }
    if (!gssrpc_xdr_array(xdrs, (caddr_t *)&objp->pols, (unsigned int *)&objp->count, 8192U, (sizeof(char *)), (xdrproc_t)xdr_nullstring)) {
      return ((0));
    }
  }
  return ((1));
}

c_fn bool_t xdr_getprivs_ret(XDR * xdrs, getprivs_ret * objp) {
  if (!xdr_ui_4(xdrs, &objp->api_version)) {
    return ((0));
  }
  if (!xdr_kadm5_ret_t(xdrs, &objp->code) || !gssrpc_xdr_long(xdrs, &objp->privs))
    return (0);
  return (1);
}

c_fn bool_t xdr_purgekeys_arg(XDR * xdrs, purgekeys_arg * objp) {
  if (!xdr_ui_4(xdrs, &objp->api_version)) {
    return ((0));
  }
  if (!xdr_krb5_principal(xdrs, &objp->princ)) {
    return ((0));
  }
  if (!gssrpc_xdr_int(xdrs, &objp->keepkvno)) {
    return (0);
  }
  return ((1));
}

c_fn bool_t xdr_gstrings_arg(XDR * xdrs, gstrings_arg * objp) {
  if (!xdr_ui_4(xdrs, &objp->api_version)) {
    return ((0));
  }
  if (!xdr_krb5_principal(xdrs, &objp->princ)) {
    return ((0));
  }
  return ((1));
}

c_fn bool_t xdr_gstrings_ret(XDR * xdrs, gstrings_ret * objp) {
  if (!xdr_ui_4(xdrs, &objp->api_version)) {
    return ((0));
  }
  if (!xdr_kadm5_ret_t(xdrs, &objp->code)) {
    return ((0));
  }
  if (objp->code == 0) {
    if (!gssrpc_xdr_int(xdrs, &objp->count)) {
      return ((0));
    }
    if (!gssrpc_xdr_array(xdrs, (caddr_t *)&objp->strings, (unsigned int *)&objp->count, 8192U, (sizeof(krb5_string_attr)), (xdrproc_t)xdr_krb5_string_attr)) {
      return ((0));
    }
  }
  return ((1));
}

c_fn bool_t xdr_sstring_arg(XDR * xdrs, sstring_arg * objp) {
  if (!xdr_ui_4(xdrs, &objp->api_version)) {
    return ((0));
  }
  if (!xdr_krb5_principal(xdrs, &objp->princ)) {
    return ((0));
  }
  if (!xdr_nullstring(xdrs, &objp->key)) {
    return ((0));
  }
  if (!xdr_nullstring(xdrs, &objp->value)) {
    return ((0));
  }
  return ((1));
}

c_fn bool_t xdr_krb5_principal(XDR * xdrs, krb5_principal * objp) {
  int ret;
  char * p = ((void *)0);
  krb5_principal pr = ((void *)0);
  static krb5_context context = ((void *)0);
  bool_t success = (0);
  if (!context && kadm5_init_krb5_context(&context))
    goto cleanup;
  switch (xdrs->x_op) {
  case XDR_ENCODE:
    if (*objp) {
      if ((ret = krb5_unparse_name(context, *objp, &p)) != 0)
        goto cleanup;
    }
  if (!xdr_nullstring(xdrs, &p))
    goto cleanup;
  break;
  case XDR_DECODE:
    if (!xdr_nullstring(xdrs, &p))
      goto cleanup;
  if (p) {
    ret = krb5_parse_name(context, p, &pr);
    if (ret != 0)
      goto cleanup;
    *objp = pr;
  } else
    *objp = ((void *)0);
  break;
  case XDR_FREE:
    if (*objp != ((void *)0))
      krb5_free_principal(context, *objp);
  *objp = ((void *)0);
  break;
  }
  success = (1);
  cleanup:
  free(p);
  return success;
}

c_fn bool_t xdr_krb5_octet(XDR * xdrs, krb5_octet * objp) {
  if (!gssrpc_xdr_u_char(xdrs, objp))
    return ((0));
  return ((1));
}

c_fn bool_t xdr_krb5_enctype(XDR * xdrs, krb5_enctype * objp) {
  if (!gssrpc_xdr_int32(xdrs, (int32_t *)objp))
    return ((0));
  return ((1));
}

c_fn bool_t xdr_krb5_salttype(XDR * xdrs, krb5_int32 * objp) {
  if (!gssrpc_xdr_int32(xdrs, (int32_t *)objp))
    return (0);
  return (1);
}

c_fn bool_t xdr_krb5_keyblock(XDR * xdrs, krb5_keyblock * objp) {
  char * cp;
  bool_t r;
  if (!xdr_krb5_enctype(xdrs, &objp->enctype))
    return (0);
  cp = (char *)objp->contents;
  r = gssrpc_xdr_bytes(xdrs, &cp, &objp->length, (64U * 1024U));
  objp->contents = (uint8_t *)cp;
  return r;
}

c_fn bool_t xdr_krb5_string_attr(XDR * xdrs, krb5_string_attr * objp) {
  if (!xdr_nullstring(xdrs, &objp->key))
    return (0);
  if (!xdr_nullstring(xdrs, &objp->value))
    return (0);
  if (xdrs->x_op == XDR_DECODE && (objp->key == ((void *)0) || objp->value == ((void *)0)))
    return (0);
  return (1);
}

c_fn bool_t xdr_kadm5_key_data(XDR * xdrs, kadm5_key_data * objp) {
  if (!xdr_krb5_kvno(xdrs, &objp->kvno))
    return (0);
  if (!xdr_krb5_keyblock(xdrs, &objp->key))
    return (0);
  if (!xdr_krb5_int16(xdrs, &objp->salt.type))
    return (0);
  if (!gssrpc_xdr_bytes(xdrs, &objp->salt.data.data, &objp->salt.data.length, (64U * 1024U)))
    return (0);
  return (1);
}

c_fn bool_t xdr_getpkeys_arg(XDR * xdrs, getpkeys_arg * objp) {
  if (!xdr_ui_4(xdrs, &objp->api_version)) {
    return (0);
  }
  if (!xdr_krb5_principal(xdrs, &objp->princ)) {
    return (0);
  }
  if (!xdr_krb5_kvno(xdrs, &objp->kvno)) {
    return (0);
  }
  return (1);
}

c_fn bool_t xdr_getpkeys_ret(XDR * xdrs, getpkeys_ret * objp) {
  if (!xdr_ui_4(xdrs, &objp->api_version)) {
    return (0);
  }
  if (!xdr_kadm5_ret_t(xdrs, &objp->code)) {
    return (0);
  }
  if (objp->code == 0) {
    if (!gssrpc_xdr_array(xdrs, (caddr_t *)&objp->key_data, (unsigned int *)&objp->n_key_data, 8192U, (sizeof(kadm5_key_data)), (xdrproc_t)xdr_kadm5_key_data)) {
      return (0);
    }
  }
  return (1);
}

c_fn bool_t xdr_calias_arg(XDR * xdrs, calias_arg * objp) {
  if (!xdr_ui_4(xdrs, &objp->api_version)) {
    return ((0));
  }
  if (!xdr_krb5_principal(xdrs, &objp->alias)) {
    return ((0));
  }
  if (!xdr_krb5_principal(xdrs, &objp->target)) {
    return ((0));
  }
  return ((1));
}

c_tu_end sourceTU

end Krb5.LibKadm5.KadmRpcXdr
