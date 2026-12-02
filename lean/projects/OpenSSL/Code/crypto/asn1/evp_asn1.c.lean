import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.CryptoAsn1.EvpAsn1

open C99

c_tu_begin sourceTU "crypto/asn1/evp_asn1.c"


c_typedef unsigned long size_t;

c_typedef int __int32_t;

c_typedef __int32_t int32_t;

c_pp "extern void * memcpy(void *restrict, const void *restrict, size_t) __attribute__((nothrow, nonnull(1, 2)));"
c_proto extern void * memcpy(void * __dest, const void * __src, size_t __n);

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

c_typedef struct asn1_string_st ASN1_GENERALIZEDTIME;

c_typedef struct asn1_string_st ASN1_VISIBLESTRING;

c_typedef struct asn1_string_st ASN1_UTF8STRING;

c_typedef struct asn1_string_st ASN1_STRING;

c_typedef int ASN1_BOOLEAN;

c_fwd struct asn1_type_st;

c_typedef struct asn1_type_st ASN1_TYPE;

c_fwd struct asn1_object_st;

c_typedef struct asn1_object_st ASN1_OBJECT;

c_fwd struct ASN1_ITEM_st;

c_typedef struct ASN1_ITEM_st ASN1_ITEM;

c_fwd struct ASN1_TEMPLATE_st;

c_typedef struct ASN1_TEMPLATE_st ASN1_TEMPLATE;

c_fwd struct ASN1_VALUE_st;

c_typedef struct ASN1_VALUE_st ASN1_VALUE;

c_typedef_fn const ASN1_ITEM * ASN1_ITEM_EXP(void);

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

c_proto void ASN1_TYPE_set(ASN1_TYPE * a, int type, void * value);

c_proto ASN1_TYPE * ASN1_TYPE_pack_sequence(const ASN1_ITEM * it, void * s, ASN1_TYPE * * t);

c_proto void * ASN1_TYPE_unpack_sequence(const ASN1_ITEM * it, const ASN1_TYPE * t);

c_proto size_t ASN1_STRING_get_length(const ASN1_STRING * x);

c_proto const unsigned char * ASN1_STRING_get0_data(const ASN1_STRING * x);

c_proto extern ASN1_OCTET_STRING * ASN1_OCTET_STRING_new(void);

c_proto extern void ASN1_OCTET_STRING_free(ASN1_OCTET_STRING * a);

c_proto extern const ASN1_ITEM * ASN1_OCTET_STRING_it(void);

c_proto int ASN1_OCTET_STRING_set(ASN1_OCTET_STRING * str, const unsigned char * data, int len);

c_proto void ASN1_item_free(ASN1_VALUE * val, const ASN1_ITEM * it);

c_proto void ERR_new(void);

c_proto void ERR_set_debug(const char * file, int line, const char * func);

c_proto void ERR_set_error(int lib, int reason, const char * fmt, ...);

c_struct ASN1_TEMPLATE_st {
  unsigned long flags;
  long tag;
  unsigned long offset;
  const char * field_name;
  ASN1_ITEM_EXP * item;
};

c_struct ASN1_ITEM_st {
  char itype;
  long utype;
  const ASN1_TEMPLATE * templates;
  long tcount;
  const void * funcs;
  long size;
  const char * sname;
};

c_proto extern const ASN1_ITEM * INT32_it(void);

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

c_fn int ASN1_TYPE_set_octetstring(ASN1_TYPE * a, unsigned char * data, int len) {
  ASN1_STRING * os;
  if ((os = ASN1_OCTET_STRING_new()) == ((void *)0))
    return 0;
  if (!ASN1_OCTET_STRING_set(os, data, len)) {
    ASN1_OCTET_STRING_free(os);
    return 0;
  }
  ASN1_TYPE_set(a, 4, os);
  return 1;
}

c_fn int ASN1_TYPE_get_octetstring(const ASN1_TYPE * a, unsigned char * data, int max_len) {
  int ret;
  int num;
  size_t tmp;
  const unsigned char * p;
  if ((a->type != 4) || (a->value.octet_string == ((void *)0))) {
    (ERR_new(), ERR_set_debug("crypto/asn1/evp_asn1.c", 41, __func__), ERR_set_error)((13), (109), ((void *)0));
    return -1;
  }
  p = ASN1_STRING_get0_data(a->value.octet_string);
  tmp = ASN1_STRING_get_length(a->value.octet_string);
  if (tmp > 2147483647) {
    (ERR_new(), ERR_set_debug("crypto/asn1/evp_asn1.c", 47, __func__), ERR_set_error)((13), (223), ((void *)0));
    return -1;
  }
  ret = (int)tmp;
  if (ret < max_len)
    num = ret;
  else
    num = max_len;
  if (num > 0 && data != ((void *)0))
    memcpy(data, p, num);
  return ret;
}

c_fn static inline void asn1_type_init_oct(ASN1_OCTET_STRING * oct, unsigned char * data, int len) {
  oct->data = data;
  oct->type = 4;
  oct->length = len;
  oct->flags = 0;
}

c_fn static int asn1_type_get_int_oct(ASN1_OCTET_STRING * oct, int32_t anum, long * num, unsigned char * data, int max_len) {
  int ret;
  int n;
  size_t tmp;
  if (num != ((void *)0))
    *num = anum;
  tmp = ASN1_STRING_get_length(oct);
  if (tmp > 2147483647)
    tmp = 2147483647;
  ret = (int)tmp;
  if (max_len > ret)
    n = ret;
  else
    n = max_len;
  if (data != ((void *)0) && n > 0)
    memcpy(data, ASN1_STRING_get0_data(oct), n);
  return ret;
}

c_typedef struct {
  int32_t num;
  ASN1_OCTET_STRING * oct;
} asn1_int_oct;

c_global static const ASN1_TEMPLATE asn1_int_oct_seq_tt[2] = { { ((1 << 12)), (0), __builtin_offsetof(asn1_int_oct, num), "num", (INT32_it) }, { (0), (0), __builtin_offsetof(asn1_int_oct, oct), "oct", (ASN1_OCTET_STRING_it) } };

c_fn static const ASN1_ITEM * asn1_int_oct_it(void) {
  static const ASN1_ITEM local_it = { 1, 16, asn1_int_oct_seq_tt, (sizeof((asn1_int_oct_seq_tt))) / (sizeof(ASN1_TEMPLATE)), ((void *)0), (sizeof(asn1_int_oct)), "asn1_int_oct" };
  return &local_it;
}

c_fn int ASN1_TYPE_set_int_octetstring(ASN1_TYPE * a, long num, unsigned char * data, int len) {
  asn1_int_oct atmp;
  ASN1_OCTET_STRING oct;
  atmp.num = num;
  atmp.oct = &oct;
  asn1_type_init_oct(&oct, data, len);
  if (ASN1_TYPE_pack_sequence((asn1_int_oct_it()), &atmp, &a))
    return 1;
  return 0;
}

c_fn int ASN1_TYPE_get_int_octetstring(const ASN1_TYPE * a, long * num, unsigned char * data, int max_len) {
  asn1_int_oct * atmp = ((void *)0);
  int ret = -1;
  if ((a->type != 16) || (a->value.sequence == ((void *)0))) {
    goto err;
  }
  atmp = ASN1_TYPE_unpack_sequence((asn1_int_oct_it()), a);
  if (atmp == ((void *)0))
    goto err;
  ret = asn1_type_get_int_oct(atmp->oct, atmp->num, num, data, max_len);
  if (ret == -1) {
    err:
    (ERR_new(), ERR_set_debug("crypto/asn1/evp_asn1.c", 156, __func__), ERR_set_error)((13), (109), ((void *)0));
  }
  ASN1_item_free(((void *)(1 ? atmp : (asn1_int_oct *)0)), (asn1_int_oct_it()));
  return ret;
}

c_typedef struct {
  ASN1_OCTET_STRING * oct;
  int32_t num;
} asn1_oct_int;

c_global static const ASN1_TEMPLATE asn1_oct_int_seq_tt[2] = { { (0), (0), __builtin_offsetof(asn1_oct_int, oct), "oct", (ASN1_OCTET_STRING_it) }, { ((1 << 12)), (0), __builtin_offsetof(asn1_oct_int, num), "num", (INT32_it) } };

c_fn static const ASN1_ITEM * asn1_oct_int_it(void) {
  static const ASN1_ITEM local_it = { 1, 16, asn1_oct_int_seq_tt, (sizeof((asn1_oct_int_seq_tt))) / (sizeof(ASN1_TEMPLATE)), ((void *)0), (sizeof(asn1_oct_int)), "asn1_oct_int" };
  return &local_it;
}

c_fn int ossl_asn1_type_set_octetstring_int(ASN1_TYPE * a, long num, unsigned char * data, int len) {
  asn1_oct_int atmp;
  ASN1_OCTET_STRING oct;
  atmp.num = num;
  atmp.oct = &oct;
  asn1_type_init_oct(&oct, data, len);
  if (ASN1_TYPE_pack_sequence((asn1_oct_int_it()), &atmp, &a))
    return 1;
  return 0;
}

c_fn int ossl_asn1_type_get_octetstring_int(const ASN1_TYPE * a, long * num, unsigned char * data, int max_len) {
  asn1_oct_int * atmp = ((void *)0);
  int ret = -1;
  if ((a->type != 16) || (a->value.sequence == ((void *)0)))
    goto err;
  atmp = ASN1_TYPE_unpack_sequence((asn1_oct_int_it()), a);
  if (atmp == ((void *)0))
    goto err;
  ret = asn1_type_get_int_oct(atmp->oct, atmp->num, num, data, max_len);
  if (ret == -1) {
    err:
    (ERR_new(), ERR_set_debug("crypto/asn1/evp_asn1.c", 218, __func__), ERR_set_error)((13), (109), ((void *)0));
  }
  ASN1_item_free(((void *)(1 ? atmp : (asn1_oct_int *)0)), (asn1_oct_int_it()));
  return ret;
}

c_tu_end sourceTU

end OpenSSL.CryptoAsn1.EvpAsn1
