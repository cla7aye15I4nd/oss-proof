import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.CryptoCmp.CmpUtil

open C99

c_tu_begin sourceTU "crypto/cmp/cmp_util.c"


c_typedef unsigned long size_t;

c_typedef unsigned char __uint8_t;

c_typedef unsigned int __uint32_t;

c_typedef unsigned long __uint64_t;

c_typedef long __off_t;

c_typedef long __off64_t;

c_fwd struct _IO_FILE;

c_typedef struct _IO_FILE FILE;

c_fwd struct _IO_marker;

c_fwd struct _IO_codecvt;

c_fwd struct _IO_wide_data;

c_typedef void _IO_lock_t;

c_struct _IO_FILE {
  int _flags;
  char * _IO_read_ptr;
  char * _IO_read_end;
  char * _IO_read_base;
  char * _IO_write_base;
  char * _IO_write_ptr;
  char * _IO_write_end;
  char * _IO_buf_base;
  char * _IO_buf_end;
  char * _IO_save_base;
  char * _IO_backup_base;
  char * _IO_save_end;
  struct _IO_marker * _markers;
  struct _IO_FILE * _chain;
  int _fileno;
  int _flags2 : 24;
  char _short_backupbuf[1];
  __off_t _old_offset;
  unsigned short _cur_column;
  signed char _vtable_offset;
  char _shortbuf[1];
  _IO_lock_t * _lock;
  __off64_t _offset;
  struct _IO_codecvt * _codecvt;
  struct _IO_wide_data * _wide_data;
  struct _IO_FILE * _freeres_list;
  void * _freeres_buf;
  struct _IO_FILE * * _prevchain;
  int _mode;
  int _unused3;
  __uint64_t _total_written;
  char _unused2[8];
};

c_global extern FILE * stderr;

c_pp "extern int snprintf(char *restrict, size_t, const char *restrict, ...) __attribute__((nothrow));"
c_proto extern int snprintf(char * __s, size_t __maxlen, const char * __format, ...);

c_pp "extern int strcmp(const char *, const char *) __attribute__((nothrow, pure, nonnull(1, 2)));"
c_proto extern int strcmp(const char * __s1, const char * __s2);

c_pp "extern int strncmp(const char *, const char *, size_t) __attribute__((nothrow, pure, nonnull(1, 2)));"
c_proto extern int strncmp(const char * __s1, const char * __s2, size_t __n);

c_pp "extern char * strchr(const char *, int) __attribute__((nothrow, pure, nonnull(1)));"
c_proto extern char * strchr(const char * __s, int __c);

c_pp "extern unsigned long strlen(const char *) __attribute__((nothrow, pure, nonnull(1)));"
c_proto extern unsigned long strlen(const char * __s);

c_typedef __uint8_t uint8_t;

c_typedef __uint32_t uint32_t;

c_typedef __uint64_t uint64_t;

c_pp "extern long strtol(const char *restrict, char **restrict, int) __attribute__((nothrow, nonnull(1)));"
c_proto extern long strtol(const char * __nptr, char * * __endptr, int __base);

c_fwd struct stack_st;

c_typedef struct stack_st OPENSSL_STACK;

c_proto int OPENSSL_sk_num(const OPENSSL_STACK * arg0);

c_proto void * OPENSSL_sk_value(const OPENSSL_STACK * arg0, int arg1);

c_proto int OPENSSL_sk_push(OPENSSL_STACK * st, const void * data);

c_fwd struct asn1_string_st;

c_typedef struct asn1_string_st ASN1_INTEGER;

c_typedef struct asn1_string_st ASN1_ENUMERATED;

c_typedef struct asn1_string_st ASN1_BIT_STRING;

c_typedef struct asn1_string_st ASN1_OCTET_STRING;

c_typedef struct asn1_string_st ASN1_PRINTABLESTRING;

c_typedef struct asn1_string_st ASN1_T61STRING;

c_typedef struct asn1_string_st ASN1_IA5STRING;

c_typedef struct asn1_string_st ASN1_GENERALSTRING;

c_typedef struct asn1_string_st ASN1_UNIVERSALSTRING;

c_typedef struct asn1_string_st ASN1_BMPSTRING;

c_typedef struct asn1_string_st ASN1_UTCTIME;

c_typedef struct asn1_string_st ASN1_TIME;

c_typedef struct asn1_string_st ASN1_GENERALIZEDTIME;

c_typedef struct asn1_string_st ASN1_VISIBLESTRING;

c_typedef struct asn1_string_st ASN1_UTF8STRING;

c_typedef struct asn1_string_st ASN1_STRING;

c_typedef int ASN1_BOOLEAN;

c_typedef int ASN1_NULL;

c_fwd struct asn1_type_st;

c_typedef struct asn1_type_st ASN1_TYPE;

c_fwd struct asn1_object_st;

c_typedef struct asn1_object_st ASN1_OBJECT;

c_fwd struct bio_st;

c_typedef struct bio_st BIO;

c_fwd struct buf_mem_st;

c_typedef struct buf_mem_st BUF_MEM;

c_fwd struct x509_st;

c_typedef struct x509_st X509;

c_fwd struct X509_algor_st;

c_typedef struct X509_algor_st X509_ALGOR;

c_fwd struct X509_name_st;

c_typedef struct X509_name_st X509_NAME;

c_fwd struct X509_pubkey_st;

c_typedef struct X509_pubkey_st X509_PUBKEY;

c_fwd struct x509_store_st;

c_typedef struct x509_store_st X509_STORE;

c_fwd struct X509_POLICY_CACHE_st;

c_typedef struct X509_POLICY_CACHE_st X509_POLICY_CACHE;

c_fwd struct AUTHORITY_KEYID_st;

c_typedef struct AUTHORITY_KEYID_st AUTHORITY_KEYID;

c_fwd struct NAME_CONSTRAINTS_st;

c_typedef struct NAME_CONSTRAINTS_st NAME_CONSTRAINTS;

c_fwd struct crypto_ex_data_st;

c_typedef struct crypto_ex_data_st CRYPTO_EX_DATA;

c_fwd struct ossl_lib_ctx_st;

c_typedef struct ossl_lib_ctx_st OSSL_LIB_CTX;

c_typedef void CRYPTO_RWLOCK;

c_proto size_t OPENSSL_strlcpy(char * dst, const char * src, size_t siz);

c_fwd struct stack_st_void;

c_struct crypto_ex_data_st {
  OSSL_LIB_CTX * ctx;
  struct stack_st_void * sk;
};

c_fwd struct stack_st_void;

c_proto char * CRYPTO_strndup(const char * str, size_t s, const char * file, int line);

c_proto BIO * BIO_new_fp(FILE * stream, int close_flag);

c_proto int BIO_free(BIO * a);

c_proto int BIO_printf(BIO * bio, const char * format, ...);

c_proto int OSSL_trace_set_channel(int category, BIO * channel);

c_typedef int OSSL_CMP_severity;

c_typedef int (*OSSL_CMP_log_cb_t)(const char *, const char *, int, OSSL_CMP_severity, const char *);

c_proto int OSSL_CMP_print_to_bio(BIO * bio, const char * component, const char * file, int line, OSSL_CMP_severity level, const char * msg);

c_struct buf_mem_st {
  size_t length;
  char * data;
  size_t max;
  unsigned long flags;
};

c_fwd struct stack_st_X509_ALGOR;

c_struct ASN1_ENCODING_st {
  unsigned char * enc;
  long len;
  int modified;
};

c_typedef struct ASN1_ENCODING_st ASN1_ENCODING;

c_fwd struct ASN1_VALUE_st;

c_typedef struct ASN1_VALUE_st ASN1_VALUE;

c_struct asn1_type_st {
  int type;
  union {
    char * ptr;
    ASN1_BOOLEAN boolean;
    ASN1_STRING * asn1_string;
    ASN1_OBJECT * object;
    ASN1_INTEGER * integer;
    ASN1_ENUMERATED * enumerated;
    ASN1_BIT_STRING * bit_string;
    ASN1_OCTET_STRING * octet_string;
    ASN1_PRINTABLESTRING * printablestring;
    ASN1_T61STRING * t61string;
    ASN1_IA5STRING * ia5string;
    ASN1_GENERALSTRING * generalstring;
    ASN1_BMPSTRING * bmpstring;
    ASN1_UNIVERSALSTRING * universalstring;
    ASN1_UTCTIME * utctime;
    ASN1_GENERALIZEDTIME * generalizedtime;
    ASN1_VISIBLESTRING * visiblestring;
    ASN1_UTF8STRING * utf8string;
    ASN1_STRING * set;
    ASN1_STRING * sequence;
    ASN1_VALUE * asn1_value;
  } value;
};

c_fwd struct stack_st_ASN1_OBJECT;

c_proto extern ASN1_OCTET_STRING * ASN1_OCTET_STRING_new(void);

c_proto extern void ASN1_OCTET_STRING_free(ASN1_OCTET_STRING * a);

c_proto extern ASN1_OCTET_STRING * ASN1_OCTET_STRING_dup(const ASN1_OCTET_STRING * a);

c_proto int ASN1_OCTET_STRING_set(ASN1_OCTET_STRING * str, const unsigned char * data, int len);

c_fwd struct stack_st_ASN1_UTF8STRING;

c_pp "__attribute__((unused))"
c_fn static inline ASN1_UTF8STRING * ossl_check_ASN1_UTF8STRING_type(ASN1_UTF8STRING * ptr) {
  return ptr;
}

c_pp "__attribute__((unused))"
c_fn static inline OPENSSL_STACK * ossl_check_ASN1_UTF8STRING_sk_type(struct stack_st_ASN1_UTF8STRING * sk) {
  return (OPENSSL_STACK *)sk;
}

c_proto extern ASN1_UTF8STRING * ASN1_UTF8STRING_new(void);

c_proto extern void ASN1_UTF8STRING_free(ASN1_UTF8STRING * a);

c_fwd struct stack_st_X509;

c_pp "__attribute__((unused))"
c_fn static inline const OPENSSL_STACK * ossl_check_const_X509_sk_type(const struct stack_st_X509 * sk) {
  return (const OPENSSL_STACK *)sk;
}

c_struct X509_algor_st {
  ASN1_OBJECT * algorithm;
  ASN1_TYPE * parameter;
};

c_struct X509_val_st {
  ASN1_TIME * notBefore;
  ASN1_TIME * notAfter;
};

c_typedef struct X509_val_st X509_VAL;

c_fwd struct stack_st_X509_NAME_ENTRY;

c_fwd struct stack_st_X509_EXTENSION;

c_fwd struct x509_cert_aux_st;

c_typedef struct x509_cert_aux_st X509_CERT_AUX;

c_fwd struct x509_cinf_st;

c_typedef struct x509_cinf_st X509_CINF;

c_proto int X509_STORE_add_cert(X509_STORE * xs, const X509 * x);

c_proto int X509_self_signed(const X509 * cert, int verify_signature);

c_fwd struct stack_st_GENERAL_NAME;

c_typedef struct stack_st_GENERAL_NAME GENERAL_NAMES;

c_fwd struct stack_st_DIST_POINT;

c_struct AUTHORITY_KEYID_st {
  ASN1_OCTET_STRING * keyid;
  GENERAL_NAMES * issuer;
  ASN1_INTEGER * serial;
};

c_fwd struct stack_st_GENERAL_SUBTREE;

c_struct NAME_CONSTRAINTS_st {
  struct stack_st_GENERAL_SUBTREE * permittedSubtrees;
  struct stack_st_GENERAL_SUBTREE * excludedSubtrees;
};

c_fwd struct stack_st_ASIdOrRange;

c_typedef struct stack_st_ASIdOrRange ASIdOrRanges;

c_struct ASIdentifierChoice_st {
  int type;
  union {
    ASN1_NULL * inherit;
    ASIdOrRanges * asIdsOrRanges;
  } u;
};

c_typedef struct ASIdentifierChoice_st ASIdentifierChoice;

c_struct ASIdentifiers_st {
  ASIdentifierChoice * asnum;
  ASIdentifierChoice * rdi;
};

c_fwd struct stack_st_IPAddressFamily;

c_pp "__attribute__((unused))"
c_fn static inline int ERR_GET_REASON(unsigned long errcode) {
  if ((((errcode) & ((unsigned int)2147483647 + 1)) != 0))
    return errcode & ((unsigned int)2147483647);
  return errcode & 8388607;
}

c_proto void ERR_new(void);

c_proto void ERR_set_debug(const char * file, int line, const char * func);

c_proto void ERR_set_error(int lib, int reason, const char * fmt, ...);

c_proto unsigned long ERR_get_error_all(const char * * file, int * line, const char * * func, const char * * data, int * flags);

c_proto const char * ERR_lib_error_string(unsigned long e);

c_proto const char * ERR_reason_error_string(unsigned long e);

c_typedef struct {
  _Atomic(int) val;
} CRYPTO_REF_COUNT;

c_struct asn1_string_st {
  int length;
  int type;
  unsigned char * data;
  long flags;
};

c_struct asn1_object_st {
  const char * sn;
  const char * ln;
  int nid;
  int length;
  const unsigned char * data;
  int flags;
};

c_proto int ossl_asn1_string_set1_data(ASN1_STRING * str, const uint8_t * data, size_t len);

c_struct X509_name_st {
  struct stack_st_X509_NAME_ENTRY * entries;
  int modified;
  BUF_MEM * bytes;
  unsigned char * canon_enc;
  int canon_enclen;
  uint64_t canon_hash;
};

c_struct x509_cert_aux_st {
  struct stack_st_ASN1_OBJECT * trust;
  struct stack_st_ASN1_OBJECT * reject;
  ASN1_UTF8STRING * alias;
  ASN1_OCTET_STRING * keyid;
  struct stack_st_X509_ALGOR * other;
};

c_struct x509_cinf_st {
  ASN1_INTEGER * version;
  ASN1_INTEGER serialNumber;
  X509_ALGOR signature;
  X509_NAME * issuer;
  X509_VAL validity;
  X509_NAME * subject;
  X509_PUBKEY * key;
  ASN1_BIT_STRING * issuerUID;
  ASN1_BIT_STRING * subjectUID;
  struct stack_st_X509_EXTENSION * extensions;
  ASN1_ENCODING enc;
};

c_struct x509_st {
  X509_CINF cert_info;
  X509_ALGOR sig_alg;
  ASN1_BIT_STRING signature;
  CRYPTO_REF_COUNT references;
  CRYPTO_EX_DATA ex_data;
  long ex_pathlen;
  long ex_pcpathlen;
  uint32_t ex_flags;
  uint32_t ex_kusage;
  uint32_t ex_xkusage;
  uint32_t ex_nscert;
  ASN1_OCTET_STRING * skid;
  AUTHORITY_KEYID * akid;
  X509_POLICY_CACHE * policy_cache;
  struct stack_st_DIST_POINT * crldp;
  struct stack_st_GENERAL_NAME * altname;
  NAME_CONSTRAINTS * nc;
  struct stack_st_IPAddressFamily * rfc3779_addr;
  struct ASIdentifiers_st * rfc3779_asid;
  unsigned char fingerprint[8];
  X509_CERT_AUX * aux;
  CRYPTO_RWLOCK * lock;
  volatile int ex_cached;
  ASN1_OCTET_STRING * distinguishing_id;
};

c_proto int openssl_strerror_r(int errnum, char * buf, size_t buflen);

c_fn int OSSL_CMP_log_open(void) {
  return 1;
}

c_fn void OSSL_CMP_log_close(void) {
  (void)OSSL_trace_set_channel(11, ((void *)0));
}

c_fn static OSSL_CMP_severity parse_level(const char * level) {
  const char * end_level = strchr(level, ':');
  int len;
  char level_copy[6];
  if (end_level == ((void *)0))
    return -1;
  if (strncmp(level, "CMP ", (sizeof(("CMP "))) - 1) == 0)
    level += strlen("CMP ");
  len = (int)(end_level - level);
  if (len > 5)
    return -1;
  OPENSSL_strlcpy(level_copy, level, len + 1);
  return strcmp(level_copy, "EMERG") == 0 ? 0 : strcmp(level_copy, "ALERT") == 0 ? 1 : strcmp(level_copy, "CRIT") == 0 ? 2 : strcmp(level_copy, "ERROR") == 0 ? 3 : strcmp(level_copy, "WARN") == 0 ? 4 : strcmp(level_copy, "NOTE") == 0 ? 5 : strcmp(level_copy, "INFO") == 0 ? 6 : strcmp(level_copy, "DEBUG") == 0 ? 7 : -1;
}

c_fn const char * ossl_cmp_log_parse_metadata(const char * buf, OSSL_CMP_severity * level, char * * func, char * * file, int * line) {
  const char * p_func = buf;
  const char * p_file = buf == ((void *)0) ? ((void *)0) : strchr(buf, ':');
  const char * p_level = buf;
  const char * msg = buf;
  *level = -1;
  *func = ((void *)0);
  *file = ((void *)0);
  *line = 0;
  if (p_file != ((void *)0)) {
    const char * p_line = strchr(++p_file, ':');
    if ((*level = parse_level(buf)) < 0 && p_line != ((void *)0)) {
      char * p_level_tmp = (char *)p_level;
      const long line_number = strtol(++p_line, &p_level_tmp, 10);
      p_level = p_level_tmp;
      if (p_level > p_line && *(p_level++) == ':') {
        if ((*level = parse_level(p_level)) >= 0) {
          *func = CRYPTO_strndup(p_func, p_file - 1 - p_func, "crypto/cmp/cmp_util.c", 98);
          *file = CRYPTO_strndup(p_file, p_line - 1 - p_file, "crypto/cmp/cmp_util.c", 99);
          *line = (int)line_number;
          msg = strchr(p_level, ':');
          if (msg != ((void *)0) && *++msg == ' ')
            msg++;
        }
      }
    }
  }
  return msg;
}

c_fn static const char * improve_location_name(const char * func, const char * fallback) {
  if (fallback == ((void *)0))
    return func == ((void *)0) ? "(unknown function)" : func;
  return func == ((void *)0) || *func == '\x00' || strcmp(func, "(unknown function)") == 0 ? fallback : func;
}

c_fn int OSSL_CMP_print_to_bio(BIO * bio, const char * component, const char * file, int line, OSSL_CMP_severity level, const char * msg) {
  const char * level_string = level == 0 ? "EMERG" : level == 1 ? "ALERT" : level == 2 ? "CRIT" : level == 3 ? "error" : level == 4 ? "warning" : level == 5 ? "NOTE" : level == 6 ? "info" : level == 7 ? "DEBUG" : "(unknown level)";
  return BIO_printf(bio, "CMP %s: %s\x0a", level_string, msg) >= 0;
}

c_fn void OSSL_CMP_print_errors_cb(OSSL_CMP_log_cb_t log_fn) {
  unsigned long err;
  char msg[4096];
  const char * file = ((void *)0);
  const char * func = ((void *)0);
  const char * data = ((void *)0);
  int line;
  int flags;
  while ((err = ERR_get_error_all(&file, &line, &func, &data, &flags)) != 0) {
    const char * component = improve_location_name(func, ERR_lib_error_string(err));
    unsigned long reason = ERR_GET_REASON(err);
    const char * rs = ((void *)0);
    char rsbuf[256];
    if ((((err) & ((unsigned int)2147483647 + 1)) != 0)) {
      if (openssl_strerror_r(reason, rsbuf, (sizeof((rsbuf)))))
        rs = rsbuf;
    } else {
      rs = ERR_reason_error_string(err);
    }
    if (rs == ((void *)0)) {
      snprintf(rsbuf, (sizeof((rsbuf))), "reason(%lu)", reason);
      rs = rsbuf;
    }
    if (data != ((void *)0) && (flags & 2) != 0)
      snprintf(msg, (sizeof((msg))), "%s:%s", rs, data);
    else
      snprintf(msg, (sizeof((msg))), "%s", rs);
    if (log_fn == ((void *)0)) {
      BIO * bio = BIO_new_fp(stderr, 0);
      if (bio != ((void *)0)) {
        OSSL_CMP_print_to_bio(bio, component, file, line, 3, msg);
        BIO_free(bio);
      }
    } else {
      if (log_fn(component, file, line, 3, msg) <= 0)
        break;
    }
  }
}

c_fn int ossl_cmp_X509_STORE_add1_certs(X509_STORE * store, struct stack_st_X509 * certs, int only_self_signed) {
  int i;
  if (store == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/cmp/cmp_util.c", 207, __func__), ERR_set_error)((58), (103), ((void *)0));
    return 0;
  }
  if (certs == ((void *)0))
    return 1;
  for (i = 0; i < OPENSSL_sk_num(ossl_check_const_X509_sk_type(certs)); i++) {
    X509 * cert = ((X509 *)OPENSSL_sk_value(ossl_check_const_X509_sk_type(certs), (i)));
    if (!only_self_signed || X509_self_signed(cert, 0) == 1)
      if (!X509_STORE_add_cert(store, cert))
        return 0;
  }
  return 1;
}

c_fn int ossl_cmp_sk_ASN1_UTF8STRING_push_str(struct stack_st_ASN1_UTF8STRING * sk, const char * text, size_t len) {
  ASN1_UTF8STRING * utf8string;
  if (!__builtin_expect(!!((sk != ((void *)0) && (text != ((void *)0) || len == 0)) != 0), 1))
    return 0;
  if ((utf8string = ASN1_UTF8STRING_new()) == ((void *)0))
    return 0;
  if (!ossl_asn1_string_set1_data(utf8string, (const uint8_t *)text, len))
    goto err;
  if (!OPENSSL_sk_push(ossl_check_ASN1_UTF8STRING_sk_type(sk), ossl_check_ASN1_UTF8STRING_type(utf8string)))
    goto err;
  return 1;
  err:
  ASN1_UTF8STRING_free(utf8string);
  return 0;
}

c_fn int ossl_cmp_asn1_octet_string_set1(ASN1_OCTET_STRING * * tgt, const ASN1_OCTET_STRING * src) {
  ASN1_OCTET_STRING * new;
  if (tgt == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/cmp/cmp_util.c", 249, __func__), ERR_set_error)((58), (103), ((void *)0));
    return 0;
  }
  if (*tgt == src)
    return 1;
  if (src != ((void *)0)) {
    if ((new = ASN1_OCTET_STRING_dup(src)) == ((void *)0))
      return 0;
  } else {
    new = ((void *)0);
  }
  ASN1_OCTET_STRING_free(*tgt);
  *tgt = new;
  return 1;
}

c_fn int ossl_cmp_asn1_octet_string_set1_bytes(ASN1_OCTET_STRING * * tgt, const unsigned char * bytes, int len) {
  ASN1_OCTET_STRING * new = ((void *)0);
  if (tgt == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/cmp/cmp_util.c", 273, __func__), ERR_set_error)((58), (103), ((void *)0));
    return 0;
  }
  if (bytes != ((void *)0)) {
    if ((new = ASN1_OCTET_STRING_new()) == ((void *)0) || !(ASN1_OCTET_STRING_set(new, bytes, len))) {
      ASN1_OCTET_STRING_free(new);
      return 0;
    }
  }
  ASN1_OCTET_STRING_free(*tgt);
  *tgt = new;
  return 1;
}

c_tu_end sourceTU

end OpenSSL.CryptoCmp.CmpUtil
