import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.CryptoCms.CmsIo

open C99

c_tu_begin sourceTU "crypto/cms/cms_io.c"


c_typedef unsigned long size_t;

c_typedef int __int32_t;

c_typedef unsigned long __uint64_t;

c_typedef long __off_t;

c_typedef long __off64_t;

c_typedef __int32_t int32_t;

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

c_fwd struct bio_st;

c_typedef struct bio_st BIO;

c_fwd struct evp_cipher_st;

c_typedef struct evp_cipher_st EVP_CIPHER;

c_fwd struct X509_algor_st;

c_typedef struct X509_algor_st X509_ALGOR;

c_fwd struct ossl_lib_ctx_st;

c_typedef struct ossl_lib_ctx_st OSSL_LIB_CTX;

c_typedef_fn int pem_password_cb(char *, int, int, void *);

c_proto void CRYPTO_free(void * ptr, const char * file, int line);

c_fwd struct bio_method_st;

c_typedef struct bio_method_st BIO_METHOD;

c_proto const BIO_METHOD * BIO_s_file(void);

c_proto BIO * BIO_new(const BIO_METHOD * type);

c_proto int BIO_free(BIO * a);

c_proto long BIO_ctrl(BIO * bp, int cmd, long larg, void * parg);

c_fwd struct stack_st_X509_ALGOR;

c_fwd struct ASN1_TEMPLATE_st;

c_typedef struct ASN1_TEMPLATE_st ASN1_TEMPLATE;

c_fwd struct ASN1_VALUE_st;

c_typedef struct ASN1_VALUE_st ASN1_VALUE;

c_typedef_fn int i2d_of_void(const void *, unsigned char * *);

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

c_proto extern ASN1_OCTET_STRING * ASN1_OCTET_STRING_new(void);

c_proto void * ASN1_item_d2i_bio_ex(const ASN1_ITEM * it, BIO * in, void * pval, OSSL_LIB_CTX * libctx, const char * propq);

c_proto int ASN1_item_i2d_bio(const ASN1_ITEM * it, BIO * out, const void * x);

c_proto BIO * BIO_new_NDEF(BIO * out, ASN1_VALUE * val, const ASN1_ITEM * it);

c_proto int i2d_ASN1_bio_stream(BIO * out, ASN1_VALUE * val, BIO * in, int flags, const ASN1_ITEM * it);

c_proto int PEM_write_bio_ASN1_stream(BIO * out, ASN1_VALUE * val, BIO * in, int flags, const char * hdr, const ASN1_ITEM * it);

c_proto int SMIME_write_ASN1_ex(BIO * bio, ASN1_VALUE * val, BIO * data, int flags, int ctype_nid, int econt_nid, struct stack_st_X509_ALGOR * mdalgs, const ASN1_ITEM * it, OSSL_LIB_CTX * libctx, const char * propq);

c_proto ASN1_VALUE * SMIME_read_ASN1_ex(BIO * bio, int flags, BIO * * bcont, const ASN1_ITEM * it, ASN1_VALUE * * x, OSSL_LIB_CTX * libctx, const char * propq);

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

c_proto int OBJ_obj2nid(const ASN1_OBJECT * o);

c_struct X509_algor_st {
  ASN1_OBJECT * algorithm;
  ASN1_TYPE * parameter;
};

c_fwd struct stack_st_X509_ATTRIBUTE;

c_proto void ERR_new(void);

c_proto void ERR_set_debug(const char * file, int line, const char * func);

c_proto void ERR_set_error(int lib, int reason, const char * fmt, ...);

c_proto int ERR_set_mark(void);

c_proto int ERR_pop_to_mark(void);

c_proto int PEM_bytes_read_bio(unsigned char * * pdata, long * plen, char * * pnm, const char * name, BIO * bp, pem_password_cb * cb, void * u);

c_proto int PEM_ASN1_write_bio(i2d_of_void * i2d, const char * name, BIO * bp, const void * x, const EVP_CIPHER * enc, const unsigned char * kstr, int klen, pem_password_cb * cb, void * u);

c_proto int PEM_ASN1_write(i2d_of_void * i2d, const char * name, FILE * fp, const void * x, const EVP_CIPHER * enc, const unsigned char * kstr, int klen, pem_password_cb * callback, void * u);

c_fwd struct CMS_EnvelopedData_st;

c_typedef struct CMS_EnvelopedData_st CMS_EnvelopedData;

c_fwd struct CMS_ContentInfo_st;

c_typedef struct CMS_ContentInfo_st CMS_ContentInfo;

c_fwd struct CMS_SignedData_st;

c_typedef struct CMS_SignedData_st CMS_SignedData;

c_fwd struct stack_st_CMS_SignerInfo;

c_fwd struct stack_st_CMS_RecipientInfo;

c_fwd struct stack_st_CMS_RevocationInfoChoice;

c_proto extern CMS_ContentInfo * d2i_CMS_ContentInfo(CMS_ContentInfo * * a, const unsigned char * * in, long len);

c_proto extern int i2d_CMS_ContentInfo(const CMS_ContentInfo * a, unsigned char * * out);

c_proto extern const ASN1_ITEM * CMS_ContentInfo_it(void);

c_proto ASN1_OCTET_STRING * * CMS_get0_content(CMS_ContentInfo * cms);

c_proto CMS_ContentInfo * SMIME_read_CMS_ex(BIO * bio, int flags, BIO * * bcont, CMS_ContentInfo * * ci);

c_proto const ASN1_OBJECT * CMS_get0_eContentType(CMS_ContentInfo * cms);

c_fwd struct CMS_EncapsulatedContentInfo_st;

c_typedef struct CMS_EncapsulatedContentInfo_st CMS_EncapsulatedContentInfo;

c_fwd struct CMS_OriginatorInfo_st;

c_typedef struct CMS_OriginatorInfo_st CMS_OriginatorInfo;

c_fwd struct CMS_EncryptedContentInfo_st;

c_typedef struct CMS_EncryptedContentInfo_st CMS_EncryptedContentInfo;

c_fwd struct CMS_DigestedData_st;

c_typedef struct CMS_DigestedData_st CMS_DigestedData;

c_fwd struct CMS_EncryptedData_st;

c_typedef struct CMS_EncryptedData_st CMS_EncryptedData;

c_fwd struct CMS_AuthenticatedData_st;

c_typedef struct CMS_AuthenticatedData_st CMS_AuthenticatedData;

c_fwd struct CMS_AuthEnvelopedData_st;

c_typedef struct CMS_AuthEnvelopedData_st CMS_AuthEnvelopedData;

c_fwd struct CMS_CompressedData_st;

c_typedef struct CMS_CompressedData_st CMS_CompressedData;

c_fwd struct CMS_CTX_st;

c_typedef struct CMS_CTX_st CMS_CTX;

c_struct CMS_CTX_st {
  OSSL_LIB_CTX * libctx;
  char * propq;
};

c_struct CMS_ContentInfo_st {
  ASN1_OBJECT * contentType;
  union {
    ASN1_OCTET_STRING * data;
    CMS_SignedData * signedData;
    CMS_EnvelopedData * envelopedData;
    CMS_DigestedData * digestedData;
    CMS_EncryptedData * encryptedData;
    CMS_AuthEnvelopedData * authEnvelopedData;
    CMS_AuthenticatedData * authenticatedData;
    CMS_CompressedData * compressedData;
    ASN1_TYPE * other;
    void * otherData;
  } d;
  CMS_CTX ctx;
  int contentIncomplete;
};

c_fwd struct stack_st_CMS_CertificateChoices;

c_struct CMS_SignedData_st {
  int32_t version;
  struct stack_st_X509_ALGOR * digestAlgorithms;
  CMS_EncapsulatedContentInfo * encapContentInfo;
  struct stack_st_CMS_CertificateChoices * certificates;
  struct stack_st_CMS_RevocationInfoChoice * crls;
  struct stack_st_CMS_SignerInfo * signerInfos;
};

c_struct CMS_EncapsulatedContentInfo_st {
  ASN1_OBJECT * eContentType;
  ASN1_OCTET_STRING * eContent;
  int partial;
};

c_struct CMS_EnvelopedData_st {
  int32_t version;
  CMS_OriginatorInfo * originatorInfo;
  struct stack_st_CMS_RecipientInfo * recipientInfos;
  CMS_EncryptedContentInfo * encryptedContentInfo;
  struct stack_st_X509_ATTRIBUTE * unprotectedAttrs;
};

c_struct CMS_OriginatorInfo_st {
  struct stack_st_CMS_CertificateChoices * certificates;
  struct stack_st_CMS_RevocationInfoChoice * crls;
};

c_struct CMS_EncryptedContentInfo_st {
  ASN1_OBJECT * contentType;
  X509_ALGOR * contentEncryptionAlgorithm;
  ASN1_OCTET_STRING * encryptedContent;
  const EVP_CIPHER * cipher;
  unsigned char * key;
  size_t keylen;
  unsigned char * tag;
  size_t taglen;
  int debug;
  int havenocert;
  int harderr;
};

c_struct CMS_DigestedData_st {
  int32_t version;
  X509_ALGOR * digestAlgorithm;
  CMS_EncapsulatedContentInfo * encapContentInfo;
  ASN1_OCTET_STRING * digest;
};

c_struct CMS_EncryptedData_st {
  int32_t version;
  CMS_EncryptedContentInfo * encryptedContentInfo;
  struct stack_st_X509_ATTRIBUTE * unprotectedAttrs;
};

c_struct CMS_AuthenticatedData_st {
  int32_t version;
  CMS_OriginatorInfo * originatorInfo;
  struct stack_st_CMS_RecipientInfo * recipientInfos;
  X509_ALGOR * macAlgorithm;
  X509_ALGOR * digestAlgorithm;
  CMS_EncapsulatedContentInfo * encapContentInfo;
  struct stack_st_X509_ATTRIBUTE * authAttrs;
  ASN1_OCTET_STRING * mac;
  struct stack_st_X509_ATTRIBUTE * unauthAttrs;
};

c_struct CMS_AuthEnvelopedData_st {
  int32_t version;
  CMS_OriginatorInfo * originatorInfo;
  struct stack_st_CMS_RecipientInfo * recipientInfos;
  CMS_EncryptedContentInfo * authEncryptedContentInfo;
  struct stack_st_X509_ATTRIBUTE * authAttrs;
  ASN1_OCTET_STRING * mac;
  struct stack_st_X509_ATTRIBUTE * unauthAttrs;
};

c_struct CMS_CompressedData_st {
  int32_t version;
  X509_ALGOR * compressionAlgorithm;
  struct stack_st_CMS_RecipientInfo * recipientInfos;
  CMS_EncapsulatedContentInfo * encapContentInfo;
};

c_proto const CMS_CTX * ossl_cms_get0_cmsctx(const CMS_ContentInfo * cms);

c_proto OSSL_LIB_CTX * ossl_cms_ctx_get0_libctx(const CMS_CTX * ctx);

c_proto const char * ossl_cms_ctx_get0_propq(const CMS_CTX * ctx);

c_proto void ossl_cms_infos_set_cmsctx(CMS_ContentInfo * ci);

c_proto int ossl_cms_stream(CMS_ContentInfo * cms);

c_fn int ossl_cms_stream(CMS_ContentInfo * cms) {
  ASN1_OCTET_STRING * * pos;
  pos = CMS_get0_content(cms);
  if (pos == ((void *)0))
    return 0;
  if (*pos == ((void *)0))
    *pos = ASN1_OCTET_STRING_new();
  if (*pos != ((void *)0)) {
    cms->contentIncomplete = 0;
    return 1;
  }
  (ERR_new(), ERR_set_debug("crypto/cms/cms_io.c", 30, __func__), ERR_set_error)((46), ((46 | (2 << 18L))), ((void *)0));
  return 0;
}

c_fn int CMS_stream(unsigned char * * * boundary, CMS_ContentInfo * cms) {
  if (boundary != ((void *)0))
    *boundary = ((void *)0);
  return ossl_cms_stream(cms);
}

c_fn CMS_ContentInfo * d2i_CMS_bio(BIO * bp, CMS_ContentInfo * * cms) {
  CMS_ContentInfo * ci;
  const CMS_CTX * ctx = ossl_cms_get0_cmsctx(cms == ((void *)0) ? ((void *)0) : *cms);
  ci = ASN1_item_d2i_bio_ex((CMS_ContentInfo_it()), bp, cms, ossl_cms_ctx_get0_libctx(ctx), ossl_cms_ctx_get0_propq(ctx));
  if (ci != ((void *)0)) {
    ERR_set_mark();
    ossl_cms_infos_set_cmsctx(ci);
    ERR_pop_to_mark();
  }
  return ci;
}

c_fn int i2d_CMS_bio(BIO * bp, CMS_ContentInfo * cms) {
  return ASN1_item_i2d_bio((CMS_ContentInfo_it()), bp, cms);
}

c_fn CMS_ContentInfo * PEM_read_bio_CMS(BIO * bp, CMS_ContentInfo * * x, pem_password_cb * cb, void * u) {
  const unsigned char * p = ((void *)0);
  unsigned char * data = ((void *)0);
  long len;
  CMS_ContentInfo * ret = ((void *)0);
  if (!PEM_bytes_read_bio(&data, &len, ((void *)0), "CMS", bp, cb, u))
    return ((void *)0);
  p = data;
  ret = d2i_CMS_ContentInfo(x, &p, len);
  if (ret == ((void *)0))
    (ERR_new(), ERR_set_debug("crypto/cms/cms_io.c", 64, __func__), ERR_set_error)((9), ((13 | (2 << 18L))), ((void *)0));
  CRYPTO_free(data, "crypto/cms/cms_io.c", 64);
  return ret;
}

c_fn CMS_ContentInfo * PEM_read_CMS(FILE * fp, CMS_ContentInfo * * x, pem_password_cb * cb, void * u) {
  BIO * b;
  const unsigned char * p = ((void *)0);
  unsigned char * data = ((void *)0);
  long len;
  CMS_ContentInfo * ret = ((void *)0);
  if ((b = BIO_new(BIO_s_file())) == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/cms/cms_io.c", 64, __func__), ERR_set_error)((9), ((7 | (2 << 18L))), ((void *)0));
    return ((void *)0);
  }
  BIO_ctrl(b, 106, 0, (char *)(fp));
  if (PEM_bytes_read_bio(&data, &len, ((void *)0), "CMS", b, cb, u)) {
    p = data;
    ret = d2i_CMS_ContentInfo(x, &p, len);
    if (ret == ((void *)0))
      (ERR_new(), ERR_set_debug("crypto/cms/cms_io.c", 64, __func__), ERR_set_error)((9), ((13 | (2 << 18L))), ((void *)0));
  }
  BIO_free(b);
  CRYPTO_free(data, "crypto/cms/cms_io.c", 64);
  return ret;
}

c_fn int PEM_write_bio_CMS(BIO * out, const CMS_ContentInfo * x) {
  return PEM_ASN1_write_bio((i2d_of_void *)i2d_CMS_ContentInfo, "CMS", out, x, ((void *)0), ((void *)0), 0, ((void *)0), ((void *)0));
}

c_fn int PEM_write_CMS(FILE * out, const CMS_ContentInfo * x) {
  return PEM_ASN1_write((i2d_of_void *)i2d_CMS_ContentInfo, "CMS", out, x, ((void *)0), ((void *)0), 0, ((void *)0), ((void *)0));
}

c_fn BIO * BIO_new_CMS(BIO * out, CMS_ContentInfo * cms) {
  return BIO_new_NDEF(out, (ASN1_VALUE *)cms, (CMS_ContentInfo_it()));
}

c_fn int i2d_CMS_bio_stream(BIO * out, CMS_ContentInfo * cms, BIO * in, int flags) {
  return i2d_ASN1_bio_stream(out, (ASN1_VALUE *)cms, in, flags, (CMS_ContentInfo_it()));
}

c_fn int PEM_write_bio_CMS_stream(BIO * out, CMS_ContentInfo * cms, BIO * in, int flags) {
  return PEM_write_bio_ASN1_stream(out, (ASN1_VALUE *)cms, in, flags, "CMS", (CMS_ContentInfo_it()));
}

c_fn int SMIME_write_CMS(BIO * bio, CMS_ContentInfo * cms, BIO * data, int flags) {
  struct stack_st_X509_ALGOR * mdalgs;
  int ctype_nid = OBJ_obj2nid(cms->contentType);
  int econt_nid = OBJ_obj2nid(CMS_get0_eContentType(cms));
  const CMS_CTX * ctx = ossl_cms_get0_cmsctx(cms);
  if (ctype_nid == 22)
    mdalgs = cms->d.signedData->digestAlgorithms;
  else
    mdalgs = ((void *)0);
  return SMIME_write_ASN1_ex(bio, (ASN1_VALUE *)cms, data, flags, ctype_nid, econt_nid, mdalgs, (CMS_ContentInfo_it()), ossl_cms_ctx_get0_libctx(ctx), ossl_cms_ctx_get0_propq(ctx));
}

c_fn CMS_ContentInfo * SMIME_read_CMS_ex(BIO * bio, int flags, BIO * * bcont, CMS_ContentInfo * * cms) {
  CMS_ContentInfo * ci;
  const CMS_CTX * ctx = ossl_cms_get0_cmsctx(cms == ((void *)0) ? ((void *)0) : *cms);
  ci = (CMS_ContentInfo *)SMIME_read_ASN1_ex(bio, flags, bcont, (CMS_ContentInfo_it()), (ASN1_VALUE * *)cms, ossl_cms_ctx_get0_libctx(ctx), ossl_cms_ctx_get0_propq(ctx));
  if (ci != ((void *)0)) {
    ERR_set_mark();
    ossl_cms_infos_set_cmsctx(ci);
    ERR_pop_to_mark();
  }
  return ci;
}

c_fn CMS_ContentInfo * SMIME_read_CMS(BIO * bio, BIO * * bcont) {
  return SMIME_read_CMS_ex(bio, 0, bcont, ((void *)0));
}

c_tu_end sourceTU

end OpenSSL.CryptoCms.CmsIo
