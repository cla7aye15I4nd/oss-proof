import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.CryptoAsn1.TBitst

open C99

c_tu_begin sourceTU "crypto/asn1/t_bitst.c"

c_pp "extern int strcmp(const char *, const char *) __attribute__((nothrow, pure, nonnull(1, 2)));"
c_proto extern int strcmp(const char * __s1, const char * __s2);

c_fwd struct asn1_string_st;

c_typedef struct asn1_string_st ASN1_BIT_STRING;

c_fwd struct bio_st;

c_typedef struct bio_st BIO;

c_proto int BIO_puts(BIO * bp, const char * buf);

c_proto int BIO_printf(BIO * bio, const char * format, ...);

c_struct BIT_STRING_BITNAME_st {
  int bitnum;
  const char * lname;
  const char * sname;
};

c_typedef struct BIT_STRING_BITNAME_st BIT_STRING_BITNAME;

c_proto int ASN1_BIT_STRING_set_bit(ASN1_BIT_STRING * a, int n, int value);

c_proto int ASN1_BIT_STRING_get_bit(const ASN1_BIT_STRING * a, int n);

c_proto int ASN1_BIT_STRING_num_asc(const char * name, BIT_STRING_BITNAME * tbl);

c_fn int ASN1_BIT_STRING_name_print(BIO * out, ASN1_BIT_STRING * bs, BIT_STRING_BITNAME * tbl, int indent) {
  BIT_STRING_BITNAME * bnam;
  char first = 1;
  int last_seen_bit = -1;
  if (BIO_printf(out, "%*s", indent, "") < 0)
    return 0;
  for (bnam = tbl; bnam->lname; bnam++) {
    if (last_seen_bit == bnam->bitnum)
      continue;
    last_seen_bit = bnam->bitnum;
    if (ASN1_BIT_STRING_get_bit(bs, bnam->bitnum)) {
      if (!first)
        if (BIO_puts(out, ", ") < 1)
          return 0;
      if (BIO_puts(out, bnam->lname) < 1)
        return 0;
      first = 0;
    }
  }
  if (BIO_puts(out, "\x0a") < 1)
    return 0;
  return 1;
}

c_fn int ASN1_BIT_STRING_set_asc(ASN1_BIT_STRING * bs, const char * name, int value, BIT_STRING_BITNAME * tbl) {
  int bitnum;
  bitnum = ASN1_BIT_STRING_num_asc(name, tbl);
  if (bitnum < 0)
    return 0;
  if (bs) {
    if (!ASN1_BIT_STRING_set_bit(bs, bitnum, value))
      return 0;
  }
  return 1;
}

c_fn int ASN1_BIT_STRING_num_asc(const char * name, BIT_STRING_BITNAME * tbl) {
  BIT_STRING_BITNAME * bnam;
  for (bnam = tbl; bnam->lname; bnam++) {
    if ((strcmp(bnam->sname, name) == 0) || (strcmp(bnam->lname, name) == 0))
      return bnam->bitnum;
  }
  return -1;
}

c_tu_end sourceTU

end OpenSSL.CryptoAsn1.TBitst
