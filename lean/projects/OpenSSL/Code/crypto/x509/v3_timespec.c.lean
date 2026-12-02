import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.CryptoX509.V3Timespec

open C99

c_tu_begin sourceTU "crypto/x509/v3_timespec.c"

c_typedef long __int64_t;

c_typedef __int64_t int64_t;

c_fwd struct stack_st;

c_typedef struct stack_st OPENSSL_STACK;

c_proto int OPENSSL_sk_num(const OPENSSL_STACK * arg0);

c_proto void * OPENSSL_sk_value(const OPENSSL_STACK * arg0, int arg1);

c_fwd struct asn1_string_st;

c_typedef struct asn1_string_st ASN1_INTEGER;

c_typedef struct asn1_string_st ASN1_BIT_STRING;

c_typedef struct asn1_string_st ASN1_TIME;

c_typedef struct asn1_string_st ASN1_GENERALIZEDTIME;

c_typedef int ASN1_BOOLEAN;

c_typedef int ASN1_NULL;

c_fwd struct ASN1_ITEM_st;

c_typedef struct ASN1_ITEM_st ASN1_ITEM;

c_fwd struct bio_st;

c_typedef struct bio_st BIO;

c_fwd struct evp_pkey_st;

c_typedef struct evp_pkey_st EVP_PKEY;

c_fwd struct x509_st;

c_typedef struct x509_st X509;

c_fwd struct X509_crl_st;

c_typedef struct X509_crl_st X509_CRL;

c_proto int BIO_puts(BIO * bp, const char * buf);

c_proto int BIO_printf(BIO * bio, const char * format, ...);

c_fwd struct ASN1_TEMPLATE_st;

c_typedef struct ASN1_TEMPLATE_st ASN1_TEMPLATE;

c_fwd struct ASN1_VALUE_st;

c_typedef struct ASN1_VALUE_st ASN1_VALUE;

c_typedef_fn const ASN1_ITEM * ASN1_ITEM_EXP(void);

c_proto extern const ASN1_ITEM * ASN1_BIT_STRING_it(void);

c_proto int ASN1_BIT_STRING_get_bit(const ASN1_BIT_STRING * a, int n);

c_fwd struct stack_st_ASN1_INTEGER;

c_pp "__attribute__((unused))"
c_fn static inline const OPENSSL_STACK * ossl_check_const_ASN1_INTEGER_sk_type(const struct stack_st_ASN1_INTEGER * sk) {
  return (const OPENSSL_STACK *)sk;
}

c_proto extern const ASN1_ITEM * ASN1_INTEGER_it(void);

c_proto extern const ASN1_ITEM * ASN1_ENUMERATED_it(void);

c_proto extern const ASN1_ITEM * ASN1_NULL_it(void);

c_proto extern const ASN1_ITEM * ASN1_GENERALIZEDTIME_it(void);

c_proto int ASN1_INTEGER_get_int64(int64_t * pr, const ASN1_INTEGER * a);

c_proto ASN1_VALUE * ASN1_item_new(const ASN1_ITEM * it);

c_proto void ASN1_item_free(ASN1_VALUE * val, const ASN1_ITEM * it);

c_proto ASN1_VALUE * ASN1_item_d2i(ASN1_VALUE * * val, const unsigned char * * in, long len, const ASN1_ITEM * it);

c_proto int ASN1_item_i2d(const ASN1_VALUE * val, unsigned char * * out, const ASN1_ITEM * it);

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

c_proto extern const ASN1_ITEM * ASN1_FBOOLEAN_it(void);

c_fwd struct X509_req_st;

c_typedef struct X509_req_st X509_REQ;

c_fwd struct stack_st_CONF_VALUE;

c_typedef void * (*X509V3_EXT_NEW)(void);

c_typedef void (*X509V3_EXT_FREE)(void *);

c_typedef void * (*X509V3_EXT_D2I)(void *, const unsigned char * *, long);

c_typedef int (*X509V3_EXT_I2D)(const void *, unsigned char * *);

c_fwd struct v3_ext_method;

c_typedef struct stack_st_CONF_VALUE * (*X509V3_EXT_I2V)(const struct v3_ext_method *, void *, struct stack_st_CONF_VALUE *);

c_fwd struct v3_ext_ctx;

c_typedef void * (*X509V3_EXT_V2I)(const struct v3_ext_method *, struct v3_ext_ctx *, struct stack_st_CONF_VALUE *);

c_typedef char * (*X509V3_EXT_I2S)(const struct v3_ext_method *, void *);

c_typedef void * (*X509V3_EXT_S2I)(const struct v3_ext_method *, struct v3_ext_ctx *, const char *);

c_typedef int (*X509V3_EXT_I2R)(const struct v3_ext_method *, void *, BIO *, int);

c_typedef void * (*X509V3_EXT_R2I)(const struct v3_ext_method *, struct v3_ext_ctx *, const char *);

c_struct v3_ext_method {
  int ext_nid;
  int ext_flags;
  ASN1_ITEM_EXP * it;
  X509V3_EXT_NEW ext_new;
  X509V3_EXT_FREE ext_free;
  X509V3_EXT_D2I d2i;
  X509V3_EXT_I2D i2d;
  X509V3_EXT_I2S i2s;
  X509V3_EXT_S2I s2i;
  X509V3_EXT_I2V i2v;
  X509V3_EXT_V2I v2i;
  X509V3_EXT_I2R i2r;
  X509V3_EXT_R2I r2i;
  void * usr_data;
};

c_struct X509V3_CONF_METHOD_st {
  char * (*get_string)(void *, const char *, const char *);
  struct stack_st_CONF_VALUE * (*get_section)(void *, const char *);
  void (*free_string)(void *, char *);
  void (*free_section)(void *, struct stack_st_CONF_VALUE *);
};

c_typedef struct X509V3_CONF_METHOD_st X509V3_CONF_METHOD;

c_struct v3_ext_ctx {
  int flags;
  X509 * issuer_cert;
  X509 * subject_cert;
  X509_REQ * subject_req;
  X509_CRL * crl;
  X509V3_CONF_METHOD * db_meth;
  void * db;
  EVP_PKEY * issuer_pkey;
};

c_typedef struct v3_ext_method X509V3_EXT_METHOD;

c_struct OSSL_TIME_SPEC_ABSOLUTE_st {
  ASN1_GENERALIZEDTIME * startTime;
  ASN1_GENERALIZEDTIME * endTime;
};

c_typedef struct OSSL_TIME_SPEC_ABSOLUTE_st OSSL_TIME_SPEC_ABSOLUTE;

c_struct OSSL_DAY_TIME_st {
  ASN1_INTEGER * hour;
  ASN1_INTEGER * minute;
  ASN1_INTEGER * second;
};

c_typedef struct OSSL_DAY_TIME_st OSSL_DAY_TIME;

c_struct OSSL_DAY_TIME_BAND_st {
  OSSL_DAY_TIME * startDayTime;
  OSSL_DAY_TIME * endDayTime;
};

c_typedef struct OSSL_DAY_TIME_BAND_st OSSL_DAY_TIME_BAND;

c_struct OSSL_NAMED_DAY_st {
  int type;
  union {
    ASN1_INTEGER * intNamedDays;
    ASN1_BIT_STRING * bitNamedDays;
  } choice;
};

c_typedef struct OSSL_NAMED_DAY_st OSSL_NAMED_DAY;

c_struct OSSL_TIME_SPEC_X_DAY_OF_st {
  int type;
  union {
    OSSL_NAMED_DAY * first;
    OSSL_NAMED_DAY * second;
    OSSL_NAMED_DAY * third;
    OSSL_NAMED_DAY * fourth;
    OSSL_NAMED_DAY * fifth;
  } choice;
};

c_typedef struct OSSL_TIME_SPEC_X_DAY_OF_st OSSL_TIME_SPEC_X_DAY_OF;

c_struct OSSL_TIME_SPEC_DAY_st {
  int type;
  union {
    struct stack_st_ASN1_INTEGER * intDay;
    ASN1_BIT_STRING * bitDay;
    OSSL_TIME_SPEC_X_DAY_OF * dayOf;
  } choice;
};

c_typedef struct OSSL_TIME_SPEC_DAY_st OSSL_TIME_SPEC_DAY;

c_struct OSSL_TIME_SPEC_WEEKS_st {
  int type;
  union {
    ASN1_NULL * allWeeks;
    struct stack_st_ASN1_INTEGER * intWeek;
    ASN1_BIT_STRING * bitWeek;
  } choice;
};

c_typedef struct OSSL_TIME_SPEC_WEEKS_st OSSL_TIME_SPEC_WEEKS;

c_struct OSSL_TIME_SPEC_MONTH_st {
  int type;
  union {
    ASN1_NULL * allMonths;
    struct stack_st_ASN1_INTEGER * intMonth;
    ASN1_BIT_STRING * bitMonth;
  } choice;
};

c_typedef struct OSSL_TIME_SPEC_MONTH_st OSSL_TIME_SPEC_MONTH;

c_fwd struct stack_st_OSSL_DAY_TIME_BAND;

c_struct OSSL_TIME_PERIOD_st {
  struct stack_st_OSSL_DAY_TIME_BAND * timesOfDay;
  OSSL_TIME_SPEC_DAY * days;
  OSSL_TIME_SPEC_WEEKS * weeks;
  OSSL_TIME_SPEC_MONTH * months;
  struct stack_st_ASN1_INTEGER * years;
};

c_typedef struct OSSL_TIME_PERIOD_st OSSL_TIME_PERIOD;

c_fwd struct stack_st_OSSL_TIME_PERIOD;

c_struct OSSL_TIME_SPEC_TIME_st {
  int type;
  union {
    OSSL_TIME_SPEC_ABSOLUTE * absolute;
    struct stack_st_OSSL_TIME_PERIOD * periodic;
  } choice;
};

c_typedef struct OSSL_TIME_SPEC_TIME_st OSSL_TIME_SPEC_TIME;

c_struct OSSL_TIME_SPEC_st {
  OSSL_TIME_SPEC_TIME * time;
  ASN1_BOOLEAN notThisTime;
  ASN1_INTEGER * timeZone;
};

c_typedef struct OSSL_TIME_SPEC_st OSSL_TIME_SPEC;

c_proto extern const ASN1_ITEM * OSSL_DAY_TIME_it(void);

c_proto extern const ASN1_ITEM * OSSL_DAY_TIME_BAND_it(void);

c_proto extern const ASN1_ITEM * OSSL_TIME_SPEC_DAY_it(void);

c_proto extern const ASN1_ITEM * OSSL_TIME_SPEC_WEEKS_it(void);

c_proto extern const ASN1_ITEM * OSSL_TIME_SPEC_MONTH_it(void);

c_proto extern const ASN1_ITEM * OSSL_NAMED_DAY_it(void);

c_proto extern const ASN1_ITEM * OSSL_TIME_SPEC_X_DAY_OF_it(void);

c_proto extern const ASN1_ITEM * OSSL_TIME_SPEC_ABSOLUTE_it(void);

c_proto extern const ASN1_ITEM * OSSL_TIME_SPEC_TIME_it(void);

c_proto extern const ASN1_ITEM * OSSL_TIME_SPEC_it(void);

c_proto extern const ASN1_ITEM * OSSL_TIME_PERIOD_it(void);

c_fwd struct stack_st_OSSL_TIME_PERIOD;

c_pp "__attribute__((unused))"
c_fn static inline const OPENSSL_STACK * ossl_check_const_OSSL_TIME_PERIOD_sk_type(const struct stack_st_OSSL_TIME_PERIOD * sk) {
  return (const OPENSSL_STACK *)sk;
}

c_fwd struct stack_st_OSSL_DAY_TIME_BAND;

c_pp "__attribute__((unused))"
c_fn static inline const OPENSSL_STACK * ossl_check_const_OSSL_DAY_TIME_BAND_sk_type(const struct stack_st_OSSL_DAY_TIME_BAND * sk) {
  return (const OPENSSL_STACK *)sk;
}

c_struct asn1_string_st {
  int length;
  int type;
  unsigned char * data;
  long flags;
};

c_proto int ossl_asn1_time_print_ex(BIO * bp, const ASN1_TIME * tm, unsigned long flags);

c_global static const char *const WEEKDAY_NAMES[7] = { "SUN", "MON", "TUE", "WED", "THU", "FRI", "SAT" };

c_global static const char *const WEEK_NAMES[5] = { "first", "second", "third", "fourth", "final" };

c_global static const char *const MONTH_NAMES[12] = {
  "JAN", "FEB", "MAR", "APR", "MAY", "JUN", "JUL", "AUG",
  "SEPT", "OCT", "NOV", "DEC"
};

c_global static const ASN1_TEMPLATE OSSL_TIME_SPEC_ABSOLUTE_seq_tt[2] = { { (((2 << 3) | (2 << 6)) | ((1))), (0), __builtin_offsetof(OSSL_TIME_SPEC_ABSOLUTE, startTime), "startTime", (ASN1_GENERALIZEDTIME_it) }, { (((2 << 3) | (2 << 6)) | ((1))), (1), __builtin_offsetof(OSSL_TIME_SPEC_ABSOLUTE, endTime), "endTime", (ASN1_GENERALIZEDTIME_it) } };

c_fn const ASN1_ITEM * OSSL_TIME_SPEC_ABSOLUTE_it(void) {
  static const ASN1_ITEM local_it = { 1, 16, OSSL_TIME_SPEC_ABSOLUTE_seq_tt, (sizeof((OSSL_TIME_SPEC_ABSOLUTE_seq_tt))) / (sizeof(ASN1_TEMPLATE)), ((void *)0), (sizeof(OSSL_TIME_SPEC_ABSOLUTE)), "OSSL_TIME_SPEC_ABSOLUTE" };
  return &local_it;
}

c_global static const ASN1_TEMPLATE OSSL_DAY_TIME_seq_tt[3] = { { (((2 << 3) | (2 << 6)) | ((1))), (0), __builtin_offsetof(OSSL_DAY_TIME, hour), "hour", (ASN1_INTEGER_it) }, { (((2 << 3) | (2 << 6)) | ((1))), (1), __builtin_offsetof(OSSL_DAY_TIME, minute), "minute", (ASN1_INTEGER_it) }, { (((2 << 3) | (2 << 6)) | ((1))), (2), __builtin_offsetof(OSSL_DAY_TIME, second), "second", (ASN1_INTEGER_it) } };

c_fn const ASN1_ITEM * OSSL_DAY_TIME_it(void) {
  static const ASN1_ITEM local_it = { 1, 16, OSSL_DAY_TIME_seq_tt, (sizeof((OSSL_DAY_TIME_seq_tt))) / (sizeof(ASN1_TEMPLATE)), ((void *)0), (sizeof(OSSL_DAY_TIME)), "OSSL_DAY_TIME" };
  return &local_it;
}

c_global static const ASN1_TEMPLATE OSSL_DAY_TIME_BAND_seq_tt[2] = { { (((2 << 3) | (2 << 6)) | ((1))), (0), __builtin_offsetof(OSSL_DAY_TIME_BAND, startDayTime), "startDayTime", (OSSL_DAY_TIME_it) }, { (((2 << 3) | (2 << 6)) | ((1))), (1), __builtin_offsetof(OSSL_DAY_TIME_BAND, endDayTime), "endDayTime", (OSSL_DAY_TIME_it) } };

c_fn const ASN1_ITEM * OSSL_DAY_TIME_BAND_it(void) {
  static const ASN1_ITEM local_it = { 1, 16, OSSL_DAY_TIME_BAND_seq_tt, (sizeof((OSSL_DAY_TIME_BAND_seq_tt))) / (sizeof(ASN1_TEMPLATE)), ((void *)0), (sizeof(OSSL_DAY_TIME_BAND)), "OSSL_DAY_TIME_BAND" };
  return &local_it;
}

c_global static const ASN1_TEMPLATE OSSL_NAMED_DAY_ch_tt[2] = { { ((1 << 1)), (0), __builtin_offsetof(OSSL_NAMED_DAY, choice.intNamedDays), "choice.intNamedDays", (ASN1_ENUMERATED_it) }, { (0), (0), __builtin_offsetof(OSSL_NAMED_DAY, choice.bitNamedDays), "choice.bitNamedDays", (ASN1_BIT_STRING_it) } };

c_fn const ASN1_ITEM * OSSL_NAMED_DAY_it(void) {
  static const ASN1_ITEM local_it = { 2, __builtin_offsetof(OSSL_NAMED_DAY, type), OSSL_NAMED_DAY_ch_tt, (sizeof((OSSL_NAMED_DAY_ch_tt))) / (sizeof(ASN1_TEMPLATE)), ((void *)0), (sizeof(OSSL_NAMED_DAY)), "OSSL_NAMED_DAY" };
  return &local_it;
}

c_global static const ASN1_TEMPLATE OSSL_TIME_SPEC_X_DAY_OF_ch_tt[5] = { { (((2 << 3) | (2 << 6)) | (0)), (1), __builtin_offsetof(OSSL_TIME_SPEC_X_DAY_OF, choice.first), "choice.first", (OSSL_NAMED_DAY_it) }, { (((2 << 3) | (2 << 6)) | (0)), (2), __builtin_offsetof(OSSL_TIME_SPEC_X_DAY_OF, choice.second), "choice.second", (OSSL_NAMED_DAY_it) }, { (((2 << 3) | (2 << 6)) | (0)), (3), __builtin_offsetof(OSSL_TIME_SPEC_X_DAY_OF, choice.third), "choice.third", (OSSL_NAMED_DAY_it) }, { (((2 << 3) | (2 << 6)) | (0)), (4), __builtin_offsetof(OSSL_TIME_SPEC_X_DAY_OF, choice.fourth), "choice.fourth", (OSSL_NAMED_DAY_it) }, { (((2 << 3) | (2 << 6)) | (0)), (5), __builtin_offsetof(OSSL_TIME_SPEC_X_DAY_OF, choice.fifth), "choice.fifth", (OSSL_NAMED_DAY_it) } };

c_fn const ASN1_ITEM * OSSL_TIME_SPEC_X_DAY_OF_it(void) {
  static const ASN1_ITEM local_it = { 2, __builtin_offsetof(OSSL_TIME_SPEC_X_DAY_OF, type), OSSL_TIME_SPEC_X_DAY_OF_ch_tt, (sizeof((OSSL_TIME_SPEC_X_DAY_OF_ch_tt))) / (sizeof(ASN1_TEMPLATE)), ((void *)0), (sizeof(OSSL_TIME_SPEC_X_DAY_OF)), "OSSL_TIME_SPEC_X_DAY_OF" };
  return &local_it;
}

c_global static const ASN1_TEMPLATE OSSL_TIME_SPEC_DAY_ch_tt[3] = { { ((1 << 1)), (0), __builtin_offsetof(OSSL_TIME_SPEC_DAY, choice.intDay), "choice.intDay", (ASN1_INTEGER_it) }, { (0), (0), __builtin_offsetof(OSSL_TIME_SPEC_DAY, choice.bitDay), "choice.bitDay", (ASN1_BIT_STRING_it) }, { (0), (0), __builtin_offsetof(OSSL_TIME_SPEC_DAY, choice.dayOf), "choice.dayOf", (OSSL_TIME_SPEC_X_DAY_OF_it) } };

c_fn const ASN1_ITEM * OSSL_TIME_SPEC_DAY_it(void) {
  static const ASN1_ITEM local_it = { 2, __builtin_offsetof(OSSL_TIME_SPEC_DAY, type), OSSL_TIME_SPEC_DAY_ch_tt, (sizeof((OSSL_TIME_SPEC_DAY_ch_tt))) / (sizeof(ASN1_TEMPLATE)), ((void *)0), (sizeof(OSSL_TIME_SPEC_DAY)), "OSSL_TIME_SPEC_DAY" };
  return &local_it;
}

c_global static const ASN1_TEMPLATE OSSL_TIME_SPEC_WEEKS_ch_tt[3] = { { (0), (0), __builtin_offsetof(OSSL_TIME_SPEC_WEEKS, choice.allWeeks), "choice.allWeeks", (ASN1_NULL_it) }, { ((1 << 1)), (0), __builtin_offsetof(OSSL_TIME_SPEC_WEEKS, choice.intWeek), "choice.intWeek", (ASN1_INTEGER_it) }, { (0), (0), __builtin_offsetof(OSSL_TIME_SPEC_WEEKS, choice.bitWeek), "choice.bitWeek", (ASN1_BIT_STRING_it) } };

c_fn const ASN1_ITEM * OSSL_TIME_SPEC_WEEKS_it(void) {
  static const ASN1_ITEM local_it = { 2, __builtin_offsetof(OSSL_TIME_SPEC_WEEKS, type), OSSL_TIME_SPEC_WEEKS_ch_tt, (sizeof((OSSL_TIME_SPEC_WEEKS_ch_tt))) / (sizeof(ASN1_TEMPLATE)), ((void *)0), (sizeof(OSSL_TIME_SPEC_WEEKS)), "OSSL_TIME_SPEC_WEEKS" };
  return &local_it;
}

c_global static const ASN1_TEMPLATE OSSL_TIME_SPEC_MONTH_ch_tt[3] = { { (0), (0), __builtin_offsetof(OSSL_TIME_SPEC_MONTH, choice.allMonths), "choice.allMonths", (ASN1_NULL_it) }, { ((1 << 1)), (0), __builtin_offsetof(OSSL_TIME_SPEC_MONTH, choice.intMonth), "choice.intMonth", (ASN1_INTEGER_it) }, { (0), (0), __builtin_offsetof(OSSL_TIME_SPEC_MONTH, choice.bitMonth), "choice.bitMonth", (ASN1_BIT_STRING_it) } };

c_fn const ASN1_ITEM * OSSL_TIME_SPEC_MONTH_it(void) {
  static const ASN1_ITEM local_it = { 2, __builtin_offsetof(OSSL_TIME_SPEC_MONTH, type), OSSL_TIME_SPEC_MONTH_ch_tt, (sizeof((OSSL_TIME_SPEC_MONTH_ch_tt))) / (sizeof(ASN1_TEMPLATE)), ((void *)0), (sizeof(OSSL_TIME_SPEC_MONTH)), "OSSL_TIME_SPEC_MONTH" };
  return &local_it;
}

c_global static const ASN1_TEMPLATE OSSL_TIME_PERIOD_seq_tt[5] = { { (((2 << 3) | (2 << 6)) | ((1 << 1) | (1))), (0), __builtin_offsetof(OSSL_TIME_PERIOD, timesOfDay), "timesOfDay", (OSSL_DAY_TIME_BAND_it) }, { (((2 << 3) | (2 << 6)) | ((1))), (1), __builtin_offsetof(OSSL_TIME_PERIOD, days), "days", (OSSL_TIME_SPEC_DAY_it) }, { (((2 << 3) | (2 << 6)) | ((1))), (2), __builtin_offsetof(OSSL_TIME_PERIOD, weeks), "weeks", (OSSL_TIME_SPEC_WEEKS_it) }, { (((2 << 3) | (2 << 6)) | ((1))), (3), __builtin_offsetof(OSSL_TIME_PERIOD, months), "months", (OSSL_TIME_SPEC_MONTH_it) }, { (((2 << 3) | (2 << 6)) | ((1 << 1) | (1))), (4), __builtin_offsetof(OSSL_TIME_PERIOD, years), "years", (ASN1_INTEGER_it) } };

c_fn const ASN1_ITEM * OSSL_TIME_PERIOD_it(void) {
  static const ASN1_ITEM local_it = { 1, 16, OSSL_TIME_PERIOD_seq_tt, (sizeof((OSSL_TIME_PERIOD_seq_tt))) / (sizeof(ASN1_TEMPLATE)), ((void *)0), (sizeof(OSSL_TIME_PERIOD)), "OSSL_TIME_PERIOD" };
  return &local_it;
}

c_global static const ASN1_TEMPLATE OSSL_TIME_SPEC_TIME_ch_tt[2] = { { (0), (0), __builtin_offsetof(OSSL_TIME_SPEC_TIME, choice.absolute), "choice.absolute", (OSSL_TIME_SPEC_ABSOLUTE_it) }, { ((1 << 1)), (0), __builtin_offsetof(OSSL_TIME_SPEC_TIME, choice.periodic), "choice.periodic", (OSSL_TIME_PERIOD_it) } };

c_fn const ASN1_ITEM * OSSL_TIME_SPEC_TIME_it(void) {
  static const ASN1_ITEM local_it = { 2, __builtin_offsetof(OSSL_TIME_SPEC_TIME, type), OSSL_TIME_SPEC_TIME_ch_tt, (sizeof((OSSL_TIME_SPEC_TIME_ch_tt))) / (sizeof(ASN1_TEMPLATE)), ((void *)0), (sizeof(OSSL_TIME_SPEC_TIME)), "OSSL_TIME_SPEC_TIME" };
  return &local_it;
}

c_global static const ASN1_TEMPLATE OSSL_TIME_SPEC_seq_tt[3] = { { (0), (0), __builtin_offsetof(OSSL_TIME_SPEC, time), "time", (OSSL_TIME_SPEC_TIME_it) }, { ((1)), (0), __builtin_offsetof(OSSL_TIME_SPEC, notThisTime), "notThisTime", (ASN1_FBOOLEAN_it) }, { ((1)), (0), __builtin_offsetof(OSSL_TIME_SPEC, timeZone), "timeZone", (ASN1_INTEGER_it) } };

c_fn const ASN1_ITEM * OSSL_TIME_SPEC_it(void) {
  static const ASN1_ITEM local_it = { 1, 16, OSSL_TIME_SPEC_seq_tt, (sizeof((OSSL_TIME_SPEC_seq_tt))) / (sizeof(ASN1_TEMPLATE)), ((void *)0), (sizeof(OSSL_TIME_SPEC)), "OSSL_TIME_SPEC" };
  return &local_it;
}

c_fn OSSL_DAY_TIME * d2i_OSSL_DAY_TIME(OSSL_DAY_TIME * * a, const unsigned char * * in, long len) {
  return (OSSL_DAY_TIME *)ASN1_item_d2i((ASN1_VALUE * *)a, in, len, (OSSL_DAY_TIME_it()));
}

c_fn int i2d_OSSL_DAY_TIME(const OSSL_DAY_TIME * a, unsigned char * * out) {
  return ASN1_item_i2d((const ASN1_VALUE *)a, out, (OSSL_DAY_TIME_it()));
}

c_fn OSSL_DAY_TIME * OSSL_DAY_TIME_new(void) {
  return (OSSL_DAY_TIME *)ASN1_item_new((OSSL_DAY_TIME_it()));
}

c_fn void OSSL_DAY_TIME_free(OSSL_DAY_TIME * a) {
  ASN1_item_free((ASN1_VALUE *)a, (OSSL_DAY_TIME_it()));
}

c_fn OSSL_DAY_TIME_BAND * d2i_OSSL_DAY_TIME_BAND(OSSL_DAY_TIME_BAND * * a, const unsigned char * * in, long len) {
  return (OSSL_DAY_TIME_BAND *)ASN1_item_d2i((ASN1_VALUE * *)a, in, len, (OSSL_DAY_TIME_BAND_it()));
}

c_fn int i2d_OSSL_DAY_TIME_BAND(const OSSL_DAY_TIME_BAND * a, unsigned char * * out) {
  return ASN1_item_i2d((const ASN1_VALUE *)a, out, (OSSL_DAY_TIME_BAND_it()));
}

c_fn OSSL_DAY_TIME_BAND * OSSL_DAY_TIME_BAND_new(void) {
  return (OSSL_DAY_TIME_BAND *)ASN1_item_new((OSSL_DAY_TIME_BAND_it()));
}

c_fn void OSSL_DAY_TIME_BAND_free(OSSL_DAY_TIME_BAND * a) {
  ASN1_item_free((ASN1_VALUE *)a, (OSSL_DAY_TIME_BAND_it()));
}

c_fn OSSL_TIME_SPEC_DAY * d2i_OSSL_TIME_SPEC_DAY(OSSL_TIME_SPEC_DAY * * a, const unsigned char * * in, long len) {
  return (OSSL_TIME_SPEC_DAY *)ASN1_item_d2i((ASN1_VALUE * *)a, in, len, (OSSL_TIME_SPEC_DAY_it()));
}

c_fn int i2d_OSSL_TIME_SPEC_DAY(const OSSL_TIME_SPEC_DAY * a, unsigned char * * out) {
  return ASN1_item_i2d((const ASN1_VALUE *)a, out, (OSSL_TIME_SPEC_DAY_it()));
}

c_fn OSSL_TIME_SPEC_DAY * OSSL_TIME_SPEC_DAY_new(void) {
  return (OSSL_TIME_SPEC_DAY *)ASN1_item_new((OSSL_TIME_SPEC_DAY_it()));
}

c_fn void OSSL_TIME_SPEC_DAY_free(OSSL_TIME_SPEC_DAY * a) {
  ASN1_item_free((ASN1_VALUE *)a, (OSSL_TIME_SPEC_DAY_it()));
}

c_fn OSSL_TIME_SPEC_WEEKS * d2i_OSSL_TIME_SPEC_WEEKS(OSSL_TIME_SPEC_WEEKS * * a, const unsigned char * * in, long len) {
  return (OSSL_TIME_SPEC_WEEKS *)ASN1_item_d2i((ASN1_VALUE * *)a, in, len, (OSSL_TIME_SPEC_WEEKS_it()));
}

c_fn int i2d_OSSL_TIME_SPEC_WEEKS(const OSSL_TIME_SPEC_WEEKS * a, unsigned char * * out) {
  return ASN1_item_i2d((const ASN1_VALUE *)a, out, (OSSL_TIME_SPEC_WEEKS_it()));
}

c_fn OSSL_TIME_SPEC_WEEKS * OSSL_TIME_SPEC_WEEKS_new(void) {
  return (OSSL_TIME_SPEC_WEEKS *)ASN1_item_new((OSSL_TIME_SPEC_WEEKS_it()));
}

c_fn void OSSL_TIME_SPEC_WEEKS_free(OSSL_TIME_SPEC_WEEKS * a) {
  ASN1_item_free((ASN1_VALUE *)a, (OSSL_TIME_SPEC_WEEKS_it()));
}

c_fn OSSL_TIME_SPEC_MONTH * d2i_OSSL_TIME_SPEC_MONTH(OSSL_TIME_SPEC_MONTH * * a, const unsigned char * * in, long len) {
  return (OSSL_TIME_SPEC_MONTH *)ASN1_item_d2i((ASN1_VALUE * *)a, in, len, (OSSL_TIME_SPEC_MONTH_it()));
}

c_fn int i2d_OSSL_TIME_SPEC_MONTH(const OSSL_TIME_SPEC_MONTH * a, unsigned char * * out) {
  return ASN1_item_i2d((const ASN1_VALUE *)a, out, (OSSL_TIME_SPEC_MONTH_it()));
}

c_fn OSSL_TIME_SPEC_MONTH * OSSL_TIME_SPEC_MONTH_new(void) {
  return (OSSL_TIME_SPEC_MONTH *)ASN1_item_new((OSSL_TIME_SPEC_MONTH_it()));
}

c_fn void OSSL_TIME_SPEC_MONTH_free(OSSL_TIME_SPEC_MONTH * a) {
  ASN1_item_free((ASN1_VALUE *)a, (OSSL_TIME_SPEC_MONTH_it()));
}

c_fn OSSL_NAMED_DAY * d2i_OSSL_NAMED_DAY(OSSL_NAMED_DAY * * a, const unsigned char * * in, long len) {
  return (OSSL_NAMED_DAY *)ASN1_item_d2i((ASN1_VALUE * *)a, in, len, (OSSL_NAMED_DAY_it()));
}

c_fn int i2d_OSSL_NAMED_DAY(const OSSL_NAMED_DAY * a, unsigned char * * out) {
  return ASN1_item_i2d((const ASN1_VALUE *)a, out, (OSSL_NAMED_DAY_it()));
}

c_fn OSSL_NAMED_DAY * OSSL_NAMED_DAY_new(void) {
  return (OSSL_NAMED_DAY *)ASN1_item_new((OSSL_NAMED_DAY_it()));
}

c_fn void OSSL_NAMED_DAY_free(OSSL_NAMED_DAY * a) {
  ASN1_item_free((ASN1_VALUE *)a, (OSSL_NAMED_DAY_it()));
}

c_fn OSSL_TIME_SPEC_X_DAY_OF * d2i_OSSL_TIME_SPEC_X_DAY_OF(OSSL_TIME_SPEC_X_DAY_OF * * a, const unsigned char * * in, long len) {
  return (OSSL_TIME_SPEC_X_DAY_OF *)ASN1_item_d2i((ASN1_VALUE * *)a, in, len, (OSSL_TIME_SPEC_X_DAY_OF_it()));
}

c_fn int i2d_OSSL_TIME_SPEC_X_DAY_OF(const OSSL_TIME_SPEC_X_DAY_OF * a, unsigned char * * out) {
  return ASN1_item_i2d((const ASN1_VALUE *)a, out, (OSSL_TIME_SPEC_X_DAY_OF_it()));
}

c_fn OSSL_TIME_SPEC_X_DAY_OF * OSSL_TIME_SPEC_X_DAY_OF_new(void) {
  return (OSSL_TIME_SPEC_X_DAY_OF *)ASN1_item_new((OSSL_TIME_SPEC_X_DAY_OF_it()));
}

c_fn void OSSL_TIME_SPEC_X_DAY_OF_free(OSSL_TIME_SPEC_X_DAY_OF * a) {
  ASN1_item_free((ASN1_VALUE *)a, (OSSL_TIME_SPEC_X_DAY_OF_it()));
}

c_fn OSSL_TIME_SPEC_ABSOLUTE * d2i_OSSL_TIME_SPEC_ABSOLUTE(OSSL_TIME_SPEC_ABSOLUTE * * a, const unsigned char * * in, long len) {
  return (OSSL_TIME_SPEC_ABSOLUTE *)ASN1_item_d2i((ASN1_VALUE * *)a, in, len, (OSSL_TIME_SPEC_ABSOLUTE_it()));
}

c_fn int i2d_OSSL_TIME_SPEC_ABSOLUTE(const OSSL_TIME_SPEC_ABSOLUTE * a, unsigned char * * out) {
  return ASN1_item_i2d((const ASN1_VALUE *)a, out, (OSSL_TIME_SPEC_ABSOLUTE_it()));
}

c_fn OSSL_TIME_SPEC_ABSOLUTE * OSSL_TIME_SPEC_ABSOLUTE_new(void) {
  return (OSSL_TIME_SPEC_ABSOLUTE *)ASN1_item_new((OSSL_TIME_SPEC_ABSOLUTE_it()));
}

c_fn void OSSL_TIME_SPEC_ABSOLUTE_free(OSSL_TIME_SPEC_ABSOLUTE * a) {
  ASN1_item_free((ASN1_VALUE *)a, (OSSL_TIME_SPEC_ABSOLUTE_it()));
}

c_fn OSSL_TIME_SPEC_TIME * d2i_OSSL_TIME_SPEC_TIME(OSSL_TIME_SPEC_TIME * * a, const unsigned char * * in, long len) {
  return (OSSL_TIME_SPEC_TIME *)ASN1_item_d2i((ASN1_VALUE * *)a, in, len, (OSSL_TIME_SPEC_TIME_it()));
}

c_fn int i2d_OSSL_TIME_SPEC_TIME(const OSSL_TIME_SPEC_TIME * a, unsigned char * * out) {
  return ASN1_item_i2d((const ASN1_VALUE *)a, out, (OSSL_TIME_SPEC_TIME_it()));
}

c_fn OSSL_TIME_SPEC_TIME * OSSL_TIME_SPEC_TIME_new(void) {
  return (OSSL_TIME_SPEC_TIME *)ASN1_item_new((OSSL_TIME_SPEC_TIME_it()));
}

c_fn void OSSL_TIME_SPEC_TIME_free(OSSL_TIME_SPEC_TIME * a) {
  ASN1_item_free((ASN1_VALUE *)a, (OSSL_TIME_SPEC_TIME_it()));
}

c_fn OSSL_TIME_SPEC * d2i_OSSL_TIME_SPEC(OSSL_TIME_SPEC * * a, const unsigned char * * in, long len) {
  return (OSSL_TIME_SPEC *)ASN1_item_d2i((ASN1_VALUE * *)a, in, len, (OSSL_TIME_SPEC_it()));
}

c_fn int i2d_OSSL_TIME_SPEC(const OSSL_TIME_SPEC * a, unsigned char * * out) {
  return ASN1_item_i2d((const ASN1_VALUE *)a, out, (OSSL_TIME_SPEC_it()));
}

c_fn OSSL_TIME_SPEC * OSSL_TIME_SPEC_new(void) {
  return (OSSL_TIME_SPEC *)ASN1_item_new((OSSL_TIME_SPEC_it()));
}

c_fn void OSSL_TIME_SPEC_free(OSSL_TIME_SPEC * a) {
  ASN1_item_free((ASN1_VALUE *)a, (OSSL_TIME_SPEC_it()));
}

c_fn OSSL_TIME_PERIOD * d2i_OSSL_TIME_PERIOD(OSSL_TIME_PERIOD * * a, const unsigned char * * in, long len) {
  return (OSSL_TIME_PERIOD *)ASN1_item_d2i((ASN1_VALUE * *)a, in, len, (OSSL_TIME_PERIOD_it()));
}

c_fn int i2d_OSSL_TIME_PERIOD(const OSSL_TIME_PERIOD * a, unsigned char * * out) {
  return ASN1_item_i2d((const ASN1_VALUE *)a, out, (OSSL_TIME_PERIOD_it()));
}

c_fn OSSL_TIME_PERIOD * OSSL_TIME_PERIOD_new(void) {
  return (OSSL_TIME_PERIOD *)ASN1_item_new((OSSL_TIME_PERIOD_it()));
}

c_fn void OSSL_TIME_PERIOD_free(OSSL_TIME_PERIOD * a) {
  ASN1_item_free((ASN1_VALUE *)a, (OSSL_TIME_PERIOD_it()));
}

c_fn static int i2r_OSSL_TIME_SPEC_ABSOLUTE(X509V3_EXT_METHOD * method, OSSL_TIME_SPEC_ABSOLUTE * time, BIO * out, int indent) {
  if (time->startTime != ((void *)0) && time->endTime != ((void *)0)) {
    if (!BIO_puts(out, "Any time between "))
      return 0;
    if (!ossl_asn1_time_print_ex(out, time->startTime, 0))
      return 0;
    if (!BIO_puts(out, " and "))
      return 0;
    if (!ossl_asn1_time_print_ex(out, time->endTime, 0))
      return 0;
  } else
    if (time->startTime != ((void *)0)) {
      if (!BIO_puts(out, "Any time after "))
        return 0;
      if (!ossl_asn1_time_print_ex(out, time->startTime, 0))
        return 0;
      if (BIO_printf(out, "%.*s", time->startTime->length, time->startTime->length ? time->startTime->data : (const unsigned char *)"") <= 0)
        return 0;
    } else
      if (time->endTime != ((void *)0)) {
        if (!BIO_puts(out, "Any time until "))
          return 0;
        if (!ossl_asn1_time_print_ex(out, time->endTime, 0))
          return 0;
      } else {
        return BIO_puts(out, "INVALID (EMPTY)");
      }
  return 1;
}

c_fn static int i2r_OSSL_DAY_TIME(X509V3_EXT_METHOD * method, OSSL_DAY_TIME * dt, BIO * out, int indent) {
  int64_t h = 0;
  int64_t m = 0;
  int64_t s = 0;
  if (!dt->hour || !ASN1_INTEGER_get_int64(&h, dt->hour))
    return 0;
  if (dt->minute && !ASN1_INTEGER_get_int64(&m, dt->minute))
    return 0;
  if (dt->second && !ASN1_INTEGER_get_int64(&s, dt->second))
    return 0;
  return BIO_printf(out, "%02lld:%02lld:%02lld", (long long)h, (long long)m, (long long)s) > 0;
}

c_fn static int i2r_OSSL_DAY_TIME_BAND(X509V3_EXT_METHOD * method, OSSL_DAY_TIME_BAND * band, BIO * out, int indent) {
  if (band->startDayTime) {
    if (!i2r_OSSL_DAY_TIME(method, band->startDayTime, out, indent))
      return 0;
  } else
    if (!BIO_puts(out, "00:00:00")) {
      return 0;
    }
  if (!BIO_puts(out, " - "))
    return 0;
  if (band->endDayTime) {
    if (!i2r_OSSL_DAY_TIME(method, band->endDayTime, out, indent))
      return 0;
  } else
    if (!BIO_puts(out, "23:59:59")) {
      return 0;
    }
  return 1;
}

c_fn static int print_int_month(BIO * out, int64_t month) {
  switch (month) {
  case (1):
    return BIO_puts(out, "JAN");
  case (2):
    return BIO_puts(out, "FEB");
  case (3):
    return BIO_puts(out, "MAR");
  case (4):
    return BIO_puts(out, "APR");
  case (5):
    return BIO_puts(out, "MAY");
  case (6):
    return BIO_puts(out, "JUN");
  case (7):
    return BIO_puts(out, "JUL");
  case (8):
    return BIO_puts(out, "AUG");
  case (9):
    return BIO_puts(out, "SEP");
  case (10):
    return BIO_puts(out, "OCT");
  case (11):
    return BIO_puts(out, "NOV");
  case (12):
    return BIO_puts(out, "DEC");
  default:
    return 0;
  }
  return 0;
}

c_fn static int print_bit_month(BIO * out, ASN1_BIT_STRING * bs) {
  int i = 0;
  int j = 0;
  for (; i <= 11; i++) {
    if (ASN1_BIT_STRING_get_bit(bs, i)) {
      if (j > 0 && !BIO_puts(out, ", "))
        return 0;
      j++;
      if (!BIO_puts(out, MONTH_NAMES[i]))
        return 0;
    }
  }
  return 1;
}

c_fn static int print_bit_week(BIO * out, ASN1_BIT_STRING * bs) {
  int i = 0;
  int j = 0;
  for (; i <= 4; i++) {
    if (ASN1_BIT_STRING_get_bit(bs, i)) {
      if (j > 0 && !BIO_puts(out, ", "))
        return 0;
      j++;
      if (!BIO_puts(out, WEEK_NAMES[i]))
        return 0;
    }
  }
  return 1;
}

c_fn static int print_day_of_week(BIO * out, ASN1_BIT_STRING * bs) {
  int i = 0;
  int j = 0;
  for (; i <= 6; i++) {
    if (ASN1_BIT_STRING_get_bit(bs, i)) {
      if (j > 0 && !BIO_puts(out, ", "))
        return 0;
      j++;
      if (!BIO_puts(out, WEEKDAY_NAMES[i]))
        return 0;
    }
  }
  return 1;
}

c_fn static int print_int_day_of_week(BIO * out, int64_t dow) {
  switch (dow) {
  case (1):
    return BIO_puts(out, "SUN");
  case (2):
    return BIO_puts(out, "MON");
  case (3):
    return BIO_puts(out, "TUE");
  case (4):
    return BIO_puts(out, "WED");
  case (5):
    return BIO_puts(out, "THU");
  case (6):
    return BIO_puts(out, "FRI");
  case (7):
    return BIO_puts(out, "SAT");
  default:
    return 0;
  }
  return 0;
}

c_fn static int print_int_named_day(BIO * out, int64_t nd) {
  switch (nd) {
  case (1):
    return BIO_puts(out, "SUN");
  case (2):
    return BIO_puts(out, "MON");
  case (3):
    return BIO_puts(out, "TUE");
  case (4):
    return BIO_puts(out, "WED");
  case (5):
    return BIO_puts(out, "THU");
  case (6):
    return BIO_puts(out, "FRI");
  case (7):
    return BIO_puts(out, "SAT");
  default:
    return 0;
  }
  return 0;
}

c_fn static int print_bit_named_day(BIO * out, ASN1_BIT_STRING * bs) {
  return print_day_of_week(out, bs);
}

c_fn static int i2r_OSSL_PERIOD(X509V3_EXT_METHOD * method, OSSL_TIME_PERIOD * p, BIO * out, int indent) {
  int i;
  OSSL_DAY_TIME_BAND * band;
  ASN1_INTEGER * big_val;
  int64_t small_val;
  OSSL_NAMED_DAY * nd;
  if (BIO_printf(out, "%*sPeriod:\x0a", indent, "") <= 0)
    return 0;
  if (p->timesOfDay) {
    if (BIO_printf(out, "%*sDaytime bands:\x0a", indent + 4, "") <= 0)
      return 0;
    for (i = 0; i < OPENSSL_sk_num(ossl_check_const_OSSL_DAY_TIME_BAND_sk_type(p->timesOfDay)); i++) {
      band = ((OSSL_DAY_TIME_BAND *)OPENSSL_sk_value(ossl_check_const_OSSL_DAY_TIME_BAND_sk_type(p->timesOfDay), (i)));
      if (BIO_printf(out, "%*s", indent + 8, "") <= 0)
        return 0;
      if (!i2r_OSSL_DAY_TIME_BAND(method, band, out, indent + 8))
        return 0;
      if (!BIO_puts(out, "\x0a"))
        return 0;
    }
  }
  if (p->days) {
    if (p->days->type == 0) {
      if (p->weeks != ((void *)0)) {
        if (BIO_printf(out, "%*sDays of the week: ", indent + 4, "") <= 0)
          return 0;
      } else
        if (p->months != ((void *)0)) {
          if (BIO_printf(out, "%*sDays of the month: ", indent + 4, "") <= 0)
            return 0;
        } else
          if (p->years != ((void *)0)) {
            if (BIO_printf(out, "%*sDays of the year: ", indent + 4, "") <= 0)
              return 0;
          }
    } else {
      if (BIO_printf(out, "%*sDays: ", indent + 4, "") <= 0)
        return 0;
    }
    switch (p->days->type) {
    case (0):
      for (i = 0; i < OPENSSL_sk_num(ossl_check_const_ASN1_INTEGER_sk_type(p->days->choice.intDay)); i++) {
        big_val = ((ASN1_INTEGER *)OPENSSL_sk_value(ossl_check_const_ASN1_INTEGER_sk_type(p->days->choice.intDay), (i)));
        if (!ASN1_INTEGER_get_int64(&small_val, big_val))
          return 0;
        if (i > 0 && !BIO_puts(out, ", "))
          return 0;
        if (p->weeks != ((void *)0)) {
          if (!print_int_day_of_week(out, small_val))
            return 0;
        } else
          if (BIO_printf(out, "%lld", (long long)small_val) <= 0) {
            return 0;
          }
      }
    break;
    case (1):
      if (!print_day_of_week(out, p->days->choice.bitDay))
        return 0;
    break;
    case (2):
      switch (p->days->choice.dayOf->type) {
      case (0):
        if (!BIO_puts(out, "FIRST "))
          return 0;
      nd = p->days->choice.dayOf->choice.first;
      break;
      case (1):
        if (!BIO_puts(out, "SECOND "))
          return 0;
      nd = p->days->choice.dayOf->choice.second;
      break;
      case (2):
        if (!BIO_puts(out, "THIRD "))
          return 0;
      nd = p->days->choice.dayOf->choice.third;
      break;
      case (3):
        if (!BIO_puts(out, "FOURTH "))
          return 0;
      nd = p->days->choice.dayOf->choice.fourth;
      break;
      case (4):
        if (!BIO_puts(out, "FIFTH "))
          return 0;
      nd = p->days->choice.dayOf->choice.fifth;
      break;
      default:
        return 0;
      }
    switch (nd->type) {
    case (0):
      if (!ASN1_INTEGER_get_int64(&small_val, nd->choice.intNamedDays))
        return 0;
    if (!print_int_named_day(out, small_val))
      return 0;
    break;
    case (1):
      if (!print_bit_named_day(out, nd->choice.bitNamedDays))
        return 0;
    break;
    default:
      return 0;
    }
    break;
    default:
      return 0;
    }
    if (!BIO_puts(out, "\x0a"))
      return 0;
  }
  if (p->weeks) {
    if (p->weeks->type == 1) {
      if (p->months != ((void *)0)) {
        if (BIO_printf(out, "%*sWeeks of the month: ", indent + 4, "") <= 0)
          return 0;
      } else
        if (p->years != ((void *)0)) {
          if (BIO_printf(out, "%*sWeeks of the year: ", indent + 4, "") <= 0)
            return 0;
        }
    } else {
      if (BIO_printf(out, "%*sWeeks: ", indent + 4, "") <= 0)
        return 0;
    }
    switch (p->weeks->type) {
    case (0):
      if (!BIO_puts(out, "ALL"))
        return 0;
    break;
    case (1):
      for (i = 0; i < OPENSSL_sk_num(ossl_check_const_ASN1_INTEGER_sk_type(p->weeks->choice.intWeek)); i++) {
        big_val = ((ASN1_INTEGER *)OPENSSL_sk_value(ossl_check_const_ASN1_INTEGER_sk_type(p->weeks->choice.intWeek), (i)));
        if (!ASN1_INTEGER_get_int64(&small_val, big_val))
          return 0;
        if (i > 0 && !BIO_puts(out, ", "))
          return 0;
        if (!BIO_printf(out, "%lld", (long long)small_val))
          return 0;
      }
    break;
    case (2):
      if (!print_bit_week(out, p->weeks->choice.bitWeek))
        return 0;
    break;
    default:
      return 0;
    }
    if (!BIO_puts(out, "\x0a"))
      return 0;
  }
  if (p->months) {
    if (BIO_printf(out, "%*sMonths: ", indent + 4, "") <= 0)
      return 0;
    switch (p->months->type) {
    case (0):
      if (!BIO_puts(out, "ALL"))
        return 0;
    break;
    case (1):
      for (i = 0; i < OPENSSL_sk_num(ossl_check_const_ASN1_INTEGER_sk_type(p->months->choice.intMonth)); i++) {
        big_val = ((ASN1_INTEGER *)OPENSSL_sk_value(ossl_check_const_ASN1_INTEGER_sk_type(p->months->choice.intMonth), (i)));
        if (!ASN1_INTEGER_get_int64(&small_val, big_val))
          return 0;
        if (i > 0 && !BIO_puts(out, ", "))
          return 0;
        if (!print_int_month(out, small_val))
          return 0;
      }
    break;
    case (2):
      if (!print_bit_month(out, p->months->choice.bitMonth))
        return 0;
    break;
    default:
      return 0;
    }
    if (!BIO_puts(out, "\x0a"))
      return 0;
  }
  if (p->years) {
    if (BIO_printf(out, "%*sYears: ", indent + 4, "") <= 0)
      return 0;
    for (i = 0; i < OPENSSL_sk_num(ossl_check_const_ASN1_INTEGER_sk_type(p->years)); i++) {
      big_val = ((ASN1_INTEGER *)OPENSSL_sk_value(ossl_check_const_ASN1_INTEGER_sk_type(p->years), (i)));
      if (!ASN1_INTEGER_get_int64(&small_val, big_val))
        return 0;
      if (i > 0 && !BIO_puts(out, ", "))
        return 0;
      if (BIO_printf(out, "%04lld", (long long)small_val) <= 0)
        return 0;
    }
  }
  return 1;
}

c_fn static int i2r_OSSL_TIME_SPEC_TIME(X509V3_EXT_METHOD * method, OSSL_TIME_SPEC_TIME * time, BIO * out, int indent) {
  OSSL_TIME_PERIOD * tp;
  int i;
  switch (time->type) {
  case (0):
    if (BIO_printf(out, "%*sAbsolute: ", indent, "") <= 0)
      return 0;
  if (i2r_OSSL_TIME_SPEC_ABSOLUTE(method, time->choice.absolute, out, indent + 4) <= 0)
    return 0;
  return BIO_puts(out, "\x0a");
  case (1):
    if (BIO_printf(out, "%*sPeriodic:\x0a", indent, "") <= 0)
      return 0;
  for (i = 0; i < OPENSSL_sk_num(ossl_check_const_OSSL_TIME_PERIOD_sk_type(time->choice.periodic)); i++) {
    if (i > 0 && !BIO_puts(out, "\x0a"))
      return 0;
    tp = ((OSSL_TIME_PERIOD *)OPENSSL_sk_value(ossl_check_const_OSSL_TIME_PERIOD_sk_type(time->choice.periodic), (i)));
    if (!i2r_OSSL_PERIOD(method, tp, out, indent + 4))
      return 0;
  }
  return BIO_puts(out, "\x0a");
  default:
    return 0;
  }
  return 0;
}

c_fn static int i2r_OSSL_TIME_SPEC(X509V3_EXT_METHOD * method, OSSL_TIME_SPEC * time, BIO * out, int indent) {
  int64_t tz;
  if (time->timeZone) {
    if (ASN1_INTEGER_get_int64(&tz, time->timeZone) != 1)
      return 0;
    if (BIO_printf(out, "%*sTimezone: UTC%+03lld:00\x0a", indent, "", (long long)tz) <= 0)
      return 0;
  }
  if (time->notThisTime > 0) {
    if (BIO_printf(out, "%*sNOT this time:\x0a", indent, "") <= 0)
      return 0;
  } else
    if (BIO_printf(out, "%*sTime:\x0a", indent, "") <= 0) {
      return 0;
    }
  return i2r_OSSL_TIME_SPEC_TIME(method, time->time, out, indent + 4);
}

c_global const X509V3_EXT_METHOD ossl_v3_time_specification = {
  1299, 4, (OSSL_TIME_SPEC_it), 0, 0, 0, 0, 0,
  0, 0, 0, (X509V3_EXT_I2R)i2r_OSSL_TIME_SPEC, ((void *)0), ((void *)0)
};

c_tu_end sourceTU

end OpenSSL.CryptoX509.V3Timespec
