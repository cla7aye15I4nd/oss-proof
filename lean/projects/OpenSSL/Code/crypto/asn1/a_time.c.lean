import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.CryptoAsn1.ATime

open C99

c_tu_begin sourceTU "crypto/asn1/a_time.c"


c_typedef unsigned long size_t;

c_typedef unsigned char __uint8_t;

c_typedef long __time_t;

c_pp "extern int snprintf(char *restrict, size_t, const char *restrict, ...) __attribute__((nothrow));"
c_proto extern int snprintf(char * __s, size_t __maxlen, const char * __format, ...);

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

c_pp "extern time_t time(time_t *) __attribute__((nothrow));"
c_proto extern time_t time(time_t * __timer);

c_typedef __uint8_t uint8_t;

c_fwd struct asn1_string_st;

c_typedef struct asn1_string_st ASN1_UTCTIME;

c_typedef struct asn1_string_st ASN1_TIME;

c_typedef struct asn1_string_st ASN1_GENERALIZEDTIME;

c_typedef struct asn1_string_st ASN1_STRING;

c_fwd struct ASN1_ITEM_st;

c_typedef struct ASN1_ITEM_st ASN1_ITEM;

c_fwd struct bio_st;

c_typedef struct bio_st BIO;

c_proto struct tm * OPENSSL_gmtime(const time_t * timer, struct tm * result);

c_proto int OPENSSL_gmtime_adj(struct tm * tm, int offset_day, long offset_sec);

c_proto int OPENSSL_gmtime_diff(int * pday, int * psec, const struct tm * from, const struct tm * to);

c_proto int BIO_write(BIO * b, const void * data, int dlen);

c_proto int BIO_printf(BIO * bio, const char * format, ...);

c_fwd struct ASN1_TEMPLATE_st;

c_typedef struct ASN1_TEMPLATE_st ASN1_TEMPLATE;

c_fwd struct ASN1_VALUE_st;

c_typedef struct ASN1_VALUE_st ASN1_VALUE;

c_typedef_fn const ASN1_ITEM * ASN1_ITEM_EXP(void);

c_proto ASN1_STRING * ASN1_STRING_new(void);

c_proto void ASN1_STRING_free(ASN1_STRING * a);

c_proto int ASN1_UTCTIME_check(const ASN1_UTCTIME * a);

c_proto int ASN1_UTCTIME_set_string(ASN1_UTCTIME * s, const char * str);

c_proto int ASN1_GENERALIZEDTIME_check(const ASN1_GENERALIZEDTIME * a);

c_proto int ASN1_GENERALIZEDTIME_set_string(ASN1_GENERALIZEDTIME * s, const char * str);

c_proto int ASN1_TIME_diff(int * pday, int * psec, const ASN1_TIME * from, const ASN1_TIME * to);

c_proto extern const ASN1_ITEM * ASN1_TIME_it(void);

c_proto ASN1_TIME * ASN1_TIME_adj(ASN1_TIME * s, time_t t, int offset_day, long offset_sec);

c_proto int ASN1_TIME_set_string(ASN1_TIME * s, const char * str);

c_proto int ASN1_TIME_to_tm(const ASN1_TIME * s, struct tm * tm);

c_proto void * ASN1_item_dup(const ASN1_ITEM * it, const void * x);

c_proto int ASN1_TIME_print_ex(BIO * bp, const ASN1_TIME * tm, unsigned long flags);

c_proto ASN1_VALUE * ASN1_item_new(const ASN1_ITEM * it);

c_proto void ASN1_item_free(ASN1_VALUE * val, const ASN1_ITEM * it);

c_proto ASN1_VALUE * ASN1_item_d2i(ASN1_VALUE * * val, const unsigned char * * in, long len, const ASN1_ITEM * it);

c_proto int ASN1_item_i2d(const ASN1_VALUE * val, unsigned char * * out, const ASN1_ITEM * it);

c_struct asn1_string_st {
  int length;
  int type;
  unsigned char * data;
  long flags;
};

c_proto int ossl_asn1_time_print_ex(BIO * bp, const ASN1_TIME * tm, unsigned long flags);

c_proto int ossl_asn1_string_set1_data(ASN1_STRING * str, const uint8_t * data, size_t len);

c_proto ASN1_TIME * ossl_asn1_time_from_tm(ASN1_TIME * s, struct tm * ts, int type);

c_proto int ossl_ascii_isdigit(int c);

c_pp "extern void * memset(void *, int, size_t) __attribute__((nothrow, nonnull(1)));"
c_proto extern void * memset(void * __s, int __c, size_t __n);

c_pp "extern unsigned long strlen(const char *) __attribute__((nothrow, pure, nonnull(1)));"
c_proto extern unsigned long strlen(const char * __s);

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

c_proto int ossl_asn1_time_to_tm(struct tm * tm, const ASN1_TIME * d);

c_fn const ASN1_ITEM * ASN1_TIME_it(void) {
  static const ASN1_ITEM local_it = { 5, 16384 | 32768, ((void *)0), 0, ((void *)0), (sizeof(ASN1_STRING)), "ASN1_TIME" };
  return &local_it;
}

c_fn ASN1_TIME * d2i_ASN1_TIME(ASN1_TIME * * a, const unsigned char * * in, long len) {
  return (ASN1_TIME *)ASN1_item_d2i((ASN1_VALUE * *)a, in, len, (ASN1_TIME_it()));
}

c_fn int i2d_ASN1_TIME(const ASN1_TIME * a, unsigned char * * out) {
  return ASN1_item_i2d((const ASN1_VALUE *)a, out, (ASN1_TIME_it()));
}

c_fn ASN1_TIME * ASN1_TIME_new(void) {
  return (ASN1_TIME *)ASN1_item_new((ASN1_TIME_it()));
}

c_fn void ASN1_TIME_free(ASN1_TIME * a) {
  ASN1_item_free((ASN1_VALUE *)a, (ASN1_TIME_it()));
}

c_fn ASN1_TIME * ASN1_TIME_dup(const ASN1_TIME * x) {
  return ASN1_item_dup((ASN1_TIME_it()), x);
}

c_fn static int is_utc(const int year) {
  if (50 <= year && year <= 149)
    return 1;
  return 0;
}

c_fn static int leap_year(const int year) {
  if (year % 400 == 0 || (year % 100 != 0 && year % 4 == 0))
    return 1;
  return 0;
}

c_fn static void determine_days(struct tm * tm) {
  static const int ydays[12] = {
    0, 31, 59, 90, 120, 151, 181, 212,
    243, 273, 304, 334
  };
  int y = tm->tm_year + 1900;
  int m = tm->tm_mon;
  int d = tm->tm_mday;
  int c;
  tm->tm_yday = ydays[m] + d - 1;
  if (m >= 2) {
    tm->tm_yday += leap_year(y);
    m += 2;
  } else {
    m += 14;
    y.-;
  }
  c = y / 100;
  y %= 100;
  tm->tm_wday = (d + (13 * m) / 5 + y + y / 4 + c / 4 + 5 * c + 6) % 7;
}

c_fn int ossl_asn1_time_to_tm(struct tm * tm, const ASN1_TIME * d) {
  static const int min[9] = {
    0, 0, 1, 1, 0, 0, 0, 0,
    0
  };
  static const int max[9] = {
    99, 99, 12, 31, 23, 59, 59, 12,
    59
  };
  static const int mdays[12] = {
    31, 28, 31, 30, 31, 30, 31, 31,
    30, 31, 30, 31
  };
  char * a;
  int n;
  int i;
  int i2;
  int l;
  int o;
  int min_l;
  int end = 6;
  int btz = 5;
  int md;
  struct tm tmp;
  const char upper_z = 'Z';
  const char num_zero = '0';
  const char period = '.';
  const char minus = '-';
  const char plus = '+';
  if (d->type == 23) {
    min_l = 13;
  } else
    if (d->type == 24) {
      end = 7;
      btz = 6;
      min_l = 15;
    } else {
      return 0;
    }
  l = d->length;
  a = (char *)d->data;
  o = 0;
  memset(&tmp, 0, (sizeof((tmp))));
  if (l < min_l)
    goto err;
  for (i = 0; i < end; i++) {
    if ((i == btz) && ((a[o] == upper_z) || (a[o] == plus) || (a[o] == minus))) {
      i++;
      break;
    }
    if (!ossl_ascii_isdigit(a[o]))
      goto err;
    n = a[o] - num_zero;
    if (++o == l)
      goto err;
    if (!ossl_ascii_isdigit(a[o]))
      goto err;
    n = (n * 10) + a[o] - num_zero;
    if (++o == l)
      goto err;
    i2 = (d->type == 23) ? i + 1 : i;
    if ((n < min[i2]) || (n > max[i2]))
      goto err;
    switch (i2) {
    case 0:
      tmp.tm_year = n * 100 - 1900;
    break;
    case 1:
      if (d->type == 23)
        tmp.tm_year = n < 50 ? n + 100 : n;
      else
        tmp.tm_year += n;
    break;
    case 2:
      tmp.tm_mon = n - 1;
    break;
    case 3:
      if (tmp.tm_mon == 1) {
        md = mdays[1] + leap_year(tmp.tm_year + 1900);
      } else {
        md = mdays[tmp.tm_mon];
      }
    if (n > md)
      goto err;
    tmp.tm_mday = n;
    determine_days(&tmp);
    break;
    case 4:
      tmp.tm_hour = n;
    break;
    case 5:
      tmp.tm_min = n;
    break;
    case 6:
      tmp.tm_sec = n;
    break;
    }
  }
  if (d->type == 24 && a[o] == period) {
    if (++o == l)
      goto err;
    i = o;
    while ((o < l) && ossl_ascii_isdigit(a[o]))
      o++;
    if (i == o)
      goto err;
    if (o == l)
      goto err;
  }
  if (a[o] == upper_z) {
    o++;
  } else
    if (((a[o] == plus) || (a[o] == minus))) {
      int offsign = a[o] == minus ? 1 : -1;
      int offset = 0;
      o++;
      if (o + 4 != l)
        goto err;
      for (i = end; i < end + 2; i++) {
        if (!ossl_ascii_isdigit(a[o]))
          goto err;
        n = a[o] - num_zero;
        o++;
        if (!ossl_ascii_isdigit(a[o]))
          goto err;
        n = (n * 10) + a[o] - num_zero;
        i2 = (d->type == 23) ? i + 1 : i;
        if ((n < min[i2]) || (n > max[i2]))
          goto err;
        if (tm != ((void *)0)) {
          if (i == end)
            offset = n * 3600;
          else
            if (i == end + 1)
              offset += n * 60;
        }
        o++;
      }
      if (offset && !OPENSSL_gmtime_adj(&tmp, 0, offset * offsign))
        goto err;
    } else {
      goto err;
    }
  if (o == l) {
    if (tm != ((void *)0))
      *tm = tmp;
    return 1;
  }
  err:
  return 0;
}

c_fn ASN1_TIME * ossl_asn1_time_from_tm(ASN1_TIME * s, struct tm * ts, int type) {
  char * p;
  ASN1_TIME * tmps = ((void *)0);
  const int len = 20;
  int ret;
  if (type == -1) {
    if (is_utc(ts->tm_year))
      type = 23;
    else
      type = 24;
  } else
    if (type == 23) {
      if (!is_utc(ts->tm_year))
        goto err;
    } else
      if (type != 24) {
        goto err;
      }
  if (s == ((void *)0))
    tmps = ASN1_STRING_new();
  else
    tmps = s;
  if (tmps == ((void *)0))
    return ((void *)0);
  if (!ossl_asn1_string_set1_data(tmps, ((void *)0), len))
    goto err;
  tmps->type = type;
  p = (char *)tmps->data;
  if (ts->tm_mon > 2147483647 - 1)
    goto err;
  if (type == 24) {
    if (ts->tm_year > 2147483647 - 1900)
      goto err;
    ret = snprintf(p, len, "%04d%02d%02d%02d%02d%02dZ", ts->tm_year + 1900, ts->tm_mon + 1, ts->tm_mday, ts->tm_hour, ts->tm_min, ts->tm_sec);
  } else {
    ret = snprintf(p, len, "%02d%02d%02d%02d%02d%02dZ", ts->tm_year % 100, ts->tm_mon + 1, ts->tm_mday, ts->tm_hour, ts->tm_min, ts->tm_sec);
  }
  if (ret < 0 || ret >= len)
    goto err;
  tmps->length = ret;
  return tmps;
  err:
  if (tmps != s)
    ASN1_STRING_free(tmps);
  return ((void *)0);
}

c_fn ASN1_TIME * ASN1_TIME_set(ASN1_TIME * s, time_t t) {
  return ASN1_TIME_adj(s, t, 0, 0);
}

c_fn ASN1_TIME * ASN1_TIME_adj(ASN1_TIME * s, time_t t, int offset_day, long offset_sec) {
  struct tm * ts;
  struct tm data;
  ts = OPENSSL_gmtime(&t, &data);
  if (ts == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/asn1/a_time.c", 324, __func__), ERR_set_error)((13), (173), ((void *)0));
    return ((void *)0);
  }
  if (offset_day || offset_sec) {
    if (!OPENSSL_gmtime_adj(ts, offset_day, offset_sec))
      return ((void *)0);
  }
  return ossl_asn1_time_from_tm(s, ts, -1);
}

c_fn int ASN1_TIME_check(const ASN1_TIME * t) {
  if (t->type == 24)
    return ASN1_GENERALIZEDTIME_check(t);
  else
    if (t->type == 23)
      return ASN1_UTCTIME_check(t);
  return 0;
}

c_fn ASN1_GENERALIZEDTIME * ASN1_TIME_to_generalizedtime(const ASN1_TIME * t, ASN1_GENERALIZEDTIME * * out) {
  ASN1_GENERALIZEDTIME * ret = ((void *)0);
  struct tm tm;
  if (!ASN1_TIME_to_tm(t, &tm))
    return ((void *)0);
  if (out != ((void *)0))
    ret = *out;
  ret = ossl_asn1_time_from_tm(ret, &tm, 24);
  if (out != ((void *)0) && ret != ((void *)0))
    *out = ret;
  return ret;
}

c_fn int ASN1_TIME_set_string(ASN1_TIME * s, const char * str) {
  if (ASN1_UTCTIME_set_string(s, str))
    return 1;
  return ASN1_GENERALIZEDTIME_set_string(s, str);
}

c_fn int ASN1_TIME_set_string_X509(ASN1_TIME * s, const char * str) {
  ASN1_TIME t;
  struct tm tm;
  size_t len;
  len = strlen(str);
  switch (len) {
  case 13:
    t.type = 23;
  break;
  case 15:
    t.type = 24;
  break;
  default:
    return 0;
  }
  if (str[len - 1] != 90)
    return 0;
  t.length = (int)len;
  t.data = (unsigned char *)str;
  if (!ossl_asn1_time_to_tm(&tm, &t))
    return 0;
  if (s != ((void *)0)) {
    if (is_utc(tm.tm_year) && len == 15)
      return ASN1_TIME_set_string(s, str + 2);
    return ASN1_TIME_set_string(s, str);
  }
  return 1;
}

c_fn int ASN1_TIME_to_tm(const ASN1_TIME * s, struct tm * tm) {
  if (s == ((void *)0)) {
    time_t now_t;
    time(&now_t);
    memset(tm, 0, (sizeof((*tm))));
    if (OPENSSL_gmtime(&now_t, tm) != ((void *)0))
      return 1;
    return 0;
  }
  return ossl_asn1_time_to_tm(tm, s);
}

c_fn int ASN1_TIME_diff(int * pday, int * psec, const ASN1_TIME * from, const ASN1_TIME * to) {
  struct tm tm_from;
  struct tm tm_to;
  if (!ASN1_TIME_to_tm(from, &tm_from))
    return 0;
  if (!ASN1_TIME_to_tm(to, &tm_to))
    return 0;
  return OPENSSL_gmtime_diff(pday, psec, &tm_from, &tm_to);
}

c_global static const char _asn1_mon[12][4] = {
  "Jan", "Feb", "Mar", "Apr", "May", "Jun", "Jul", "Aug",
  "Sep", "Oct", "Nov", "Dec"
};

c_fn int ASN1_TIME_print(BIO * bp, const ASN1_TIME * tm) {
  return ASN1_TIME_print_ex(bp, tm, 0UL);
}

c_fn int ASN1_TIME_print_ex(BIO * bp, const ASN1_TIME * tm, unsigned long flags) {
  return ossl_asn1_time_print_ex(bp, tm, flags) > 0;
}

c_fn int ossl_asn1_time_print_ex(BIO * bp, const ASN1_TIME * tm, unsigned long flags) {
  char * v;
  int l;
  struct tm stm;
  const char period = 46;
  if (!ossl_asn1_time_to_tm(&stm, tm))
    return BIO_write(bp, "Bad time value", 14) ? -1 : 0;
  l = tm->length;
  v = (char *)tm->data;
  if (tm->type == 24) {
    char * f = ((void *)0);
    int f_len = 0;
    if (tm->length > 15 && v[14] == period) {
      f = &v[15];
      f_len = 0;
      while (15 + f_len < l && ossl_ascii_isdigit(f[f_len]))
        ++f_len;
    }
    if (f_len > 0) {
      if ((flags & 15UL) == 1UL) {
        return BIO_printf(bp, "%4d-%02d-%02d %02d:%02d:%02d.%.*sZ", stm.tm_year + 1900, stm.tm_mon + 1, stm.tm_mday, stm.tm_hour, stm.tm_min, stm.tm_sec, f_len, f) > 0;
      } else {
        return BIO_printf(bp, "%s %2d %02d:%02d:%02d.%.*s %d GMT", _asn1_mon[stm.tm_mon], stm.tm_mday, stm.tm_hour, stm.tm_min, stm.tm_sec, f_len, f, stm.tm_year + 1900) > 0;
      }
    }
  }
  if ((flags & 15UL) == 1UL) {
    return BIO_printf(bp, "%4d-%02d-%02d %02d:%02d:%02dZ", stm.tm_year + 1900, stm.tm_mon + 1, stm.tm_mday, stm.tm_hour, stm.tm_min, stm.tm_sec) > 0;
  } else {
    return BIO_printf(bp, "%s %2d %02d:%02d:%02d %d GMT", _asn1_mon[stm.tm_mon], stm.tm_mday, stm.tm_hour, stm.tm_min, stm.tm_sec, stm.tm_year + 1900) > 0;
  }
}

c_fn int ASN1_TIME_cmp_time_t(const ASN1_TIME * s, time_t t) {
  struct tm stm;
  struct tm ttm;
  int day;
  int sec;
  if (!ASN1_TIME_to_tm(s, &stm))
    return -2;
  if (!OPENSSL_gmtime(&t, &ttm))
    return -2;
  if (!OPENSSL_gmtime_diff(&day, &sec, &ttm, &stm))
    return -2;
  if (day > 0 || sec > 0)
    return 1;
  if (day < 0 || sec < 0)
    return -1;
  return 0;
}

c_fn int ASN1_TIME_normalize(ASN1_TIME * t) {
  struct tm tm;
  if (t == ((void *)0) || !ASN1_TIME_to_tm(t, &tm))
    return 0;
  return ossl_asn1_time_from_tm(t, &tm, -1) != ((void *)0);
}

c_fn int ASN1_TIME_compare(const ASN1_TIME * a, const ASN1_TIME * b) {
  int day;
  int sec;
  if (!ASN1_TIME_diff(&day, &sec, b, a))
    return -2;
  if (day > 0 || sec > 0)
    return 1;
  if (day < 0 || sec < 0)
    return -1;
  return 0;
}

c_tu_end sourceTU

end OpenSSL.CryptoAsn1.ATime
