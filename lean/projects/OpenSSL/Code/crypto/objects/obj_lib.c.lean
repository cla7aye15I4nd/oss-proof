import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.CryptoObjects.ObjLib

open C99

c_tu_begin sourceTU "crypto/objects/obj_lib.c"


c_typedef unsigned long size_t;

c_pp "extern int memcmp(const void *, const void *, size_t) __attribute__((nothrow, pure, nonnull(1, 2)));"
c_proto extern int memcmp(const void * __s1, const void * __s2, size_t __n);

c_fwd struct asn1_object_st;

c_typedef struct asn1_object_st ASN1_OBJECT;

c_proto void * CRYPTO_memdup(const void * str, size_t siz, const char * file, int line);

c_proto char * CRYPTO_strdup(const char * str, const char * file, int line);

c_proto void ASN1_OBJECT_free(ASN1_OBJECT * a);

c_proto void ERR_new(void);

c_proto void ERR_set_debug(const char * file, int line, const char * func);

c_proto void ERR_set_error(int lib, int reason, const char * fmt, ...);

c_struct asn1_object_st {
  const char * sn;
  const char * ln;
  int nid;
  int length;
  const unsigned char * data;
  int flags;
};

c_proto ASN1_OBJECT * ossl_asn1_object_new(void);

c_fn ASN1_OBJECT * OBJ_dup(const ASN1_OBJECT * o) {
  ASN1_OBJECT * r;
  if (o == ((void *)0))
    return ((void *)0);
  if (!(o->flags & 1))
    return (ASN1_OBJECT *)o;
  r = ossl_asn1_object_new();
  if (r == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/objects/obj_lib.c", 29, __func__), ERR_set_error)((8), ((13 | (2 << 18L))), ((void *)0));
    return ((void *)0);
  }
  r->flags = o->flags | (1 | 4 | 8);
  if (o->length > 0 && (r->data = CRYPTO_memdup((o->data), o->length, "crypto/objects/obj_lib.c", 37)) == ((void *)0))
    goto err;
  r->length = o->length;
  r->nid = o->nid;
  if (o->ln != ((void *)0) && (r->ln = CRYPTO_strdup(o->ln, "crypto/objects/obj_lib.c", 43)) == ((void *)0))
    goto err;
  if (o->sn != ((void *)0) && (r->sn = CRYPTO_strdup(o->sn, "crypto/objects/obj_lib.c", 46)) == ((void *)0))
    goto err;
  return r;
  err:
  ASN1_OBJECT_free(r);
  return ((void *)0);
}

c_fn int OBJ_cmp(const ASN1_OBJECT * a, const ASN1_OBJECT * b) {
  int ret;
  ret = (a->length - b->length);
  if (ret)
    return ret;
  if (a->length == 0)
    return 0;
  return memcmp(a->data, b->data, a->length);
}

c_tu_end sourceTU

end OpenSSL.CryptoObjects.ObjLib
