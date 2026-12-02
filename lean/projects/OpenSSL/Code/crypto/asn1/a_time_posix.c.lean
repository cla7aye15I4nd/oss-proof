import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.CryptoAsn1.ATimePosix

open C99

c_tu_begin sourceTU "crypto/asn1/a_time_posix.c"


c_typedef int __int32_t;

c_typedef long __int64_t;

c_typedef long __time_t;

c_typedef __int32_t int32_t;

c_typedef __int64_t int64_t;

c_typedef unsigned long size_t;

c_pp "extern void * memset(void *, int, size_t) __attribute__((nothrow, nonnull(1)));"
c_proto extern void * memset(void * __s, int __c, size_t __n);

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

c_fwd struct asn1_string_st;

c_typedef struct asn1_string_st ASN1_TIME;

c_pp "void OPENSSL_die(const char *, const char *, int) __attribute__((noreturn));"
c_proto void OPENSSL_die(const char * assertion, const char * file, int line);

c_proto int OPENSSL_posix_to_tm(int64_t time, struct tm * out_tm);

c_proto int OPENSSL_tm_to_posix(const struct tm * tm, int64_t * out);

c_struct asn1_string_st {
  int length;
  int type;
  unsigned char * data;
  long flags;
};

c_proto ASN1_TIME * ossl_asn1_time_from_tm(ASN1_TIME * s, struct tm * ts, int type);

c_proto int ossl_asn1_time_time_t_to_tm(const time_t * time, struct tm * out_tm);

c_proto int ossl_asn1_time_tm_to_time_t(const struct tm * tm, time_t * out);

c_fn static int is_valid_date(int64_t year, int64_t month, int64_t day) {
  int days_in_month;
  if (day < 1 || year < 0 || year > 9999)
    return 0;
  switch (month) {
  case 1:
  case 3:
  case 5:
  case 7:
  case 8:
  case 10:
  case 12:
    days_in_month = 31;
  break;
  case 4:
  case 6:
  case 9:
  case 11:
    days_in_month = 30;
  break;
  case 2:
    if ((year % 4 == 0 && year % 100 != 0) || year % 400 == 0)
      days_in_month = 29;
    else
      days_in_month = 28;
  break;
  default:
    return 0;
  }
  return day <= days_in_month;
}

c_fn static int is_valid_time(int64_t hours, int64_t minutes, int64_t seconds) {
  return hours >= 0 && minutes >= 0 && seconds >= 0 && hours <= 23 && minutes <= 59 && seconds <= 59;
}

c_fn static int is_valid_posix_time(int64_t time) {
  return -62167219200L <= time && time <= 253402300799L;
}

c_fn static int posix_time_from_utc(int64_t year, int64_t month, int64_t day, int64_t hours, int64_t minutes, int64_t seconds, int64_t * out_time) {
  int64_t era;
  int64_t year_of_era;
  int64_t day_of_year;
  int64_t day_of_era;
  int64_t posix_days;
  if (!is_valid_date(year, month, day) || !is_valid_time(hours, minutes, seconds))
    return 0;
  if (month <= 2)
    year.-;
  era = (year >= 0 ? year : year - 399) / 400;
  year_of_era = year - era * 400;
  day_of_year = (153 * (month > 2 ? month - 3 : month + 9) + 2) / 5 + day - 1;
  day_of_era = year_of_era * 365 + year_of_era / 4 - year_of_era / 100 + day_of_year;
  posix_days = era * 146097 + day_of_era - 719468;
  *out_time = posix_days * (int64_t)(24 * (int64_t)(60 * 60)) + hours * (int64_t)(60 * 60) + minutes * 60 + seconds;
  return 1;
}

c_fn static int utc_from_posix_time(int64_t time, int * out_year, int * out_month, int * out_day, int * out_hours, int * out_minutes, int * out_seconds) {
  int64_t days;
  int64_t leftover_seconds;
  int64_t era;
  int64_t day_of_era;
  int64_t year_of_era;
  int64_t day_of_year;
  int64_t month_of_year;
  if (!is_valid_posix_time(time))
    return 0;
  days = time / (int64_t)(24 * (int64_t)(60 * 60));
  leftover_seconds = time % (int64_t)(24 * (int64_t)(60 * 60));
  if (leftover_seconds < 0) {
    days.-;
    leftover_seconds += (int64_t)(24 * (int64_t)(60 * 60));
  }
  days += 719468;
  era = (days > 0 ? days : days - 146096) / 146097;
  day_of_era = days - era * 146097;
  year_of_era = (day_of_era - day_of_era / 1460 + day_of_era / 36524 - day_of_era / 146096) / 365;
  *out_year = (int)(year_of_era + era * 400);
  day_of_year = day_of_era - (365 * year_of_era + year_of_era / 4 - year_of_era / 100);
  month_of_year = (5 * day_of_year + 2) / 153;
  *out_month = (int)(month_of_year < 10 ? month_of_year + 3 : month_of_year - 9);
  if (*out_month <= 2)
    (*out_year)++;
  *out_day = (int)(day_of_year - (153 * month_of_year + 2) / 5 + 1);
  *out_hours = (int)leftover_seconds / (int64_t)(60 * 60);
  leftover_seconds %= (int64_t)(60 * 60);
  *out_minutes = (int)leftover_seconds / 60;
  *out_seconds = (int)leftover_seconds % 60;
  return 1;
}

c_fn int OPENSSL_tm_to_posix(const struct tm * tm, int64_t * out) {
  return posix_time_from_utc(tm->tm_year + (int64_t)1900, tm->tm_mon + (int64_t)1, tm->tm_mday, tm->tm_hour, tm->tm_min, tm->tm_sec, out);
}

c_fn int OPENSSL_posix_to_tm(int64_t time, struct tm * out_tm) {
  struct tm tmp_tm = { 0 };
  memset(out_tm, 0, (sizeof((*out_tm))));
  if (!utc_from_posix_time(time, &tmp_tm.tm_year, &tmp_tm.tm_mon, &tmp_tm.tm_mday, &tmp_tm.tm_hour, &tmp_tm.tm_min, &tmp_tm.tm_sec))
    return 0;
  tmp_tm.tm_year -= 1900;
  tmp_tm.tm_mon -= 1;
  *out_tm = tmp_tm;
  return 1;
}

c_fn int ossl_asn1_time_tm_to_time_t(const struct tm * tm, time_t * out) {
  int64_t posix_time;
  time_t test_t = -1;
  int bad_idea_bears = (test_t > 0);
  if (!OPENSSL_tm_to_posix(tm, &posix_time))
    return 0;
  if ((sizeof(time_t)) == (sizeof(int32_t)) && ((!bad_idea_bears && (posix_time > (2147483647) || posix_time < (-2147483647 - 1))) || (bad_idea_bears && (posix_time > (4294967295U) || posix_time < 0))))
    return 0;
  *out = posix_time;
  return 1;
}

c_fn int ossl_asn1_time_time_t_to_tm(const time_t * time, struct tm * out_tm) {
  int64_t posix_time = *time;
  return OPENSSL_posix_to_tm(posix_time, out_tm);
}

c_fn int OPENSSL_timegm(const struct tm * tm, time_t * out) {
  return ossl_asn1_time_tm_to_time_t(tm, out);
}

c_fn struct tm * OPENSSL_gmtime(const time_t * time, struct tm * out_tm) {
  if (!ossl_asn1_time_time_t_to_tm(time, out_tm))
    return ((void *)0);
  return out_tm;
}

c_fn int OPENSSL_gmtime_adj(struct tm * tm, int offset_day, long offset_sec) {
  int64_t posix_time;
  if (!OPENSSL_tm_to_posix(tm, &posix_time))
    return 0;
  (void)((2147483647 <= (9223372036854775807L) / (int64_t)(24 * (int64_t)(60 * 60))) ? 0 : (OPENSSL_die("assertion failed: INT_MAX <= INT64_MAX / SECS_PER_DAY", "crypto/asn1/a_time_posix.c", 229), 1));
  (void)((253402300799L <= (9223372036854775807L) - 2147483647 * (int64_t)(24 * (int64_t)(60 * 60))) ? 0 : (OPENSSL_die("assertion failed: MAX_POSIX_TIME <= INT64_MAX - INT_MAX * SECS_PER_DAY", "crypto/asn1/a_time_posix.c", 230), 1));
  (void)((-62167219200L >= (-9223372036854775807L - 1) - (-2147483647 - 1) * (int64_t)(24 * (int64_t)(60 * 60))) ? 0 : (OPENSSL_die("assertion failed: MIN_POSIX_TIME >= INT64_MIN - INT_MIN * SECS_PER_DAY", "crypto/asn1/a_time_posix.c", 231), 1));
  posix_time += offset_day * (int64_t)(24 * (int64_t)(60 * 60));
  if (posix_time > 0 && offset_sec > (9223372036854775807L) - posix_time)
    return 0;
  if (posix_time < 0 && offset_sec < (-9223372036854775807L - 1) - posix_time)
    return 0;
  posix_time += offset_sec;
  if (!OPENSSL_posix_to_tm(posix_time, tm))
    return 0;
  return 1;
}

c_fn int OPENSSL_gmtime_diff(int * out_days, int * out_secs, const struct tm * from, const struct tm * to) {
  int64_t time_to;
  int64_t time_from;
  int64_t timediff;
  int64_t daydiff;
  if (!OPENSSL_tm_to_posix(to, &time_to) || !OPENSSL_tm_to_posix(from, &time_from))
    return 0;
  (void)(((int64_t)(24 * (int64_t)(60 * 60)) <= 2147483647) ? 0 : (OPENSSL_die("assertion failed: SECS_PER_DAY <= INT_MAX", "crypto/asn1/a_time_posix.c", 256), 1));
  (void)(((253402300799L - -62167219200L) / (int64_t)(24 * (int64_t)(60 * 60)) <= 2147483647) ? 0 : (OPENSSL_die("assertion failed: (MAX_POSIX_TIME - MIN_POSIX_TIME) / SECS_PER_DAY <= INT_MAX", "crypto/asn1/a_time_posix.c", 257), 1));
  timediff = time_to - time_from;
  daydiff = timediff / (int64_t)(24 * (int64_t)(60 * 60));
  timediff %= (int64_t)(24 * (int64_t)(60 * 60));
  if (out_secs != ((void *)0))
    *out_secs = (int)timediff;
  if (out_days != ((void *)0))
    *out_days = (int)daydiff;
  return 1;
}

c_fn int ossl_posix_to_asn1_time(int64_t posix_time, ASN1_TIME * * out_time) {
  struct tm ts;
  if (!OPENSSL_posix_to_tm(posix_time, &ts))
    return 0;
  if ((*out_time = ossl_asn1_time_from_tm(*out_time, &ts, -1)) == ((void *)0))
    return 0;
  return 1;
}

c_tu_end sourceTU

end OpenSSL.CryptoAsn1.ATimePosix
