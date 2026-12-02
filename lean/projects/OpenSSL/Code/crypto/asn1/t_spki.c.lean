import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.CryptoAsn1.TSpki

open C99

c_tu_begin sourceTU "crypto/asn1/t_spki.c"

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

c_fwd struct asn1_pctx_st;

c_typedef struct asn1_pctx_st ASN1_PCTX;

c_fwd struct bio_st;

c_typedef struct bio_st BIO;

c_fwd struct evp_pkey_st;

c_typedef struct evp_pkey_st EVP_PKEY;

c_fwd struct X509_algor_st;

c_typedef struct X509_algor_st X509_ALGOR;

c_fwd struct X509_pubkey_st;

c_typedef struct X509_pubkey_st X509_PUBKEY;

c_proto int BIO_write(BIO * b, const void * data, int dlen);

c_proto int BIO_printf(BIO * bio, const char * format, ...);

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

c_proto const char * OBJ_nid2ln(int n);

c_proto int OBJ_obj2nid(const ASN1_OBJECT * o);

c_proto void EVP_PKEY_free(EVP_PKEY * pkey);

c_proto int EVP_PKEY_print_public(BIO * out, const EVP_PKEY * pkey, int indent, ASN1_PCTX * pctx);

c_struct X509_algor_st {
  ASN1_OBJECT * algorithm;
  ASN1_TYPE * parameter;
};

c_struct Netscape_spkac_st {
  X509_PUBKEY * pubkey;
  ASN1_IA5STRING * challenge;
};

c_typedef struct Netscape_spkac_st NETSCAPE_SPKAC;

c_struct Netscape_spki_st {
  NETSCAPE_SPKAC * spkac;
  X509_ALGOR sig_algor;
  ASN1_BIT_STRING * signature;
};

c_typedef struct Netscape_spki_st NETSCAPE_SPKI;

c_proto EVP_PKEY * X509_PUBKEY_get(const X509_PUBKEY * key);

c_proto int X509_PUBKEY_get0_param(ASN1_OBJECT * * ppkalg, const unsigned char * * pk, int * ppklen, X509_ALGOR * * pa, const X509_PUBKEY * pub);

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

c_struct asn1_pctx_st {
  unsigned long flags;
  unsigned long nm_flags;
  unsigned long cert_flags;
  unsigned long oid_flags;
  unsigned long str_flags;
};

c_fn int NETSCAPE_SPKI_print(BIO * out, const NETSCAPE_SPKI * spki) {
  EVP_PKEY * pkey;
  ASN1_IA5STRING * chal;
  ASN1_OBJECT * spkioid;
  int i;
  int n;
  char * s;
  BIO_printf(out, "Netscape SPKI:\x0a");
  X509_PUBKEY_get0_param(&spkioid, ((void *)0), ((void *)0), ((void *)0), spki->spkac->pubkey);
  i = OBJ_obj2nid(spkioid);
  BIO_printf(out, "  Public Key Algorithm: %s\x0a", (i == 0) ? "UNKNOWN" : OBJ_nid2ln(i));
  pkey = X509_PUBKEY_get(spki->spkac->pubkey);
  if (pkey == ((void *)0))
    BIO_printf(out, "  Unable to load public key\x0a");
  else {
    EVP_PKEY_print_public(out, pkey, 4, ((void *)0));
    EVP_PKEY_free(pkey);
  }
  chal = spki->spkac->challenge;
  if (chal->length)
    BIO_printf(out, "  Challenge String: %.*s\x0a", chal->length, chal->data);
  i = OBJ_obj2nid(spki->sig_algor.algorithm);
  BIO_printf(out, "  Signature Algorithm: %s", (i == 0) ? "UNKNOWN" : OBJ_nid2ln(i));
  n = spki->signature->length;
  s = (char *)spki->signature->data;
  for (i = 0; i < n; i++) {
    if ((i % 24) == 0)
      BIO_write(out, "\x0a      ", 7);
    BIO_printf(out, "%02x%s", (unsigned char)s[i], ((i + 1) == n) ? "" : ":");
  }
  BIO_write(out, "\x0a", 1);
  return 1;
}

c_tu_end sourceTU

end OpenSSL.CryptoAsn1.TSpki
