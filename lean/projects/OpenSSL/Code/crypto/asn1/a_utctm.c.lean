import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.CryptoAsn1.AUtctm

open C99

c_tu_begin sourceTU "crypto/asn1/a_utctm.c"


c_typedef unsigned long size_t;

c_typedef long __time_t;

c_typedef __time_t time_t;

c_struct tm {
  int tm_sec;
  int tm_min;
  int tm_hour;
  int tm_mday;
  int tm_mon;
  int tm_year;
  int tm_wday;
  int tm_yday;
  int tm_isdst;
  long tm_gmtoff;
  const char * tm_zone;
};

c_pp "extern unsigned long strlen(const char *) __attribute__((nothrow, pure, nonnull(1)));"
c_proto extern unsigned long strlen(const char * __s);

c_fwd struct asn1_string_st;

c_typedef struct asn1_string_st ASN1_UTCTIME;

c_typedef struct asn1_string_st ASN1_TIME;

c_typedef struct asn1_string_st ASN1_STRING;

c_fwd struct ASN1_ITEM_st;

c_typedef struct ASN1_ITEM_st ASN1_ITEM;

c_fwd struct bio_st;

c_typedef struct bio_st BIO;

c_proto struct tm * OPENSSL_gmtime(const time_t * timer, struct tm * result);

c_proto int OPENSSL_gmtime_adj(struct tm * tm, int offset_day, long offset_sec);

c_proto int OPENSSL_gmtime_diff(int * pday, int * psec, const struct tm * from, const struct tm * to);

c_fwd struct ASN1_TEMPLATE_st;

c_typedef struct ASN1_TEMPLATE_st ASN1_TEMPLATE;

c_typedef_fn const ASN1_ITEM * ASN1_ITEM_EXP(void);

c_proto int ASN1_STRING_copy(ASN1_STRING * dst, const ASN1_STRING * str);

c_proto int ASN1_UTCTIME_check(const ASN1_UTCTIME * a);

c_proto ASN1_UTCTIME * ASN1_UTCTIME_adj(ASN1_UTCTIME * s, time_t t, int offset_day, long offset_sec);

c_proto extern const ASN1_ITEM * ASN1_UTCTIME_it(void);

c_proto void * ASN1_item_dup(const ASN1_ITEM * it, const void * x);

c_proto int ASN1_TIME_print(BIO * bp, const ASN1_TIME * tm);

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

c_struct asn1_string_st {
  int length;
  int type;
  unsigned char * data;
  long flags;
};

c_proto ASN1_TIME * ossl_asn1_time_from_tm(ASN1_TIME * s, struct tm * ts, int type);

c_proto int ossl_asn1_time_to_tm(struct tm * tm, const ASN1_TIME * d);

c_proto int ossl_asn1_utctime_to_tm(struct tm * tm, const ASN1_UTCTIME * d);

c_fn ASN1_UTCTIME * ASN1_UTCTIME_dup(const ASN1_UTCTIME * x) {
  return ASN1_item_dup((ASN1_UTCTIME_it()), x);
}

c_fn int ossl_asn1_utctime_to_tm(struct tm * tm, const ASN1_UTCTIME * d) {
  if (d->type != 23)
    return 0;
  return ossl_asn1_time_to_tm(tm, d);
}

c_fn int ASN1_UTCTIME_check(const ASN1_UTCTIME * d) {
  return ossl_asn1_utctime_to_tm(((void *)0), d);
}

c_fn int ASN1_UTCTIME_set_string(ASN1_UTCTIME * s, const char * str) {
  ASN1_UTCTIME t;
  size_t len;
  if ((len = strlen(str)) >= 2147483647)
    return 0;
  t.type = 23;
  t.length = (int)len;
  t.data = (unsigned char *)str;
  t.flags = 0;
  if (!ASN1_UTCTIME_check(&t))
    return 0;
  if (s != ((void *)0) && !ASN1_STRING_copy(s, &t))
    return 0;
  return 1;
}

c_fn ASN1_UTCTIME * ASN1_UTCTIME_set(ASN1_UTCTIME * s, time_t t) {
  return ASN1_UTCTIME_adj(s, t, 0, 0);
}

c_fn ASN1_UTCTIME * ASN1_UTCTIME_adj(ASN1_UTCTIME * s, time_t t, int offset_day, long offset_sec) {
  struct tm * ts;
  struct tm data;
  ts = OPENSSL_gmtime(&t, &data);
  if (ts == ((void *)0))
    return ((void *)0);
  if (offset_day || offset_sec) {
    if (!OPENSSL_gmtime_adj(ts, offset_day, offset_sec))
      return ((void *)0);
  }
  return ossl_asn1_time_from_tm(s, ts, 23);
}

c_fn int ASN1_UTCTIME_cmp_time_t(const ASN1_UTCTIME * s, time_t t) {
  struct tm stm;
  struct tm ttm;
  int day;
  int sec;
  if (!ossl_asn1_utctime_to_tm(&stm, s))
    return -2;
  if (OPENSSL_gmtime(&t, &ttm) == ((void *)0))
    return -2;
  if (!OPENSSL_gmtime_diff(&day, &sec, &ttm, &stm))
    return -2;
  if (day > 0 || sec > 0)
    return 1;
  if (day < 0 || sec < 0)
    return -1;
  return 0;
}

c_fn int ASN1_UTCTIME_print(BIO * bp, const ASN1_UTCTIME * tm) {
  if (tm->type != 23)
    return 0;
  return ASN1_TIME_print(bp, tm);
}

c_tu_end sourceTU

end OpenSSL.CryptoAsn1.AUtctm
