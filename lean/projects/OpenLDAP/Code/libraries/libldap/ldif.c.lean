import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenLDAP.Libldap.Ldif

open C99

c_tu_begin sourceTU "libraries/libldap/ldif.c"


c_typedef unsigned long size_t;

c_typedef unsigned long __uint64_t;

c_typedef long __off_t;

c_typedef long __off64_t;

c_pp "extern void __assert_fail(const char *, const char *, unsigned int, const char *) __attribute__((nothrow, cold, noreturn));"
c_proto extern void __assert_fail(const char * __assertion, const char * __file, unsigned int __line, const char * __function);

c_fwd struct _IO_FILE;

c_fwd struct _IO_FILE;

c_typedef struct _IO_FILE FILE;

c_fwd struct _IO_FILE;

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

c_pp "extern int fclose(FILE *) __attribute__((nonnull(1)));"
c_proto extern int fclose(FILE * __stream);

c_pp "extern FILE * fopen(const char *restrict, const char *restrict) __attribute__((malloc));"
c_proto extern FILE * fopen(const char * __filename, const char * __modes);

c_pp "extern FILE * fmemopen(void *, size_t, const char *) __attribute__((nothrow, malloc));"
c_proto extern FILE * fmemopen(void * __s, size_t __len, const char * __modes);

c_pp "extern char * fgets(char *restrict, int, FILE *restrict) __attribute__((nonnull(3)));"
c_proto extern char * fgets(char * __s, int __n, FILE * __stream);

c_pp "extern int feof(FILE *) __attribute__((nothrow, nonnull(1)));"
c_proto extern int feof(FILE * __stream);

c_pp "extern int ferror(FILE *) __attribute__((nothrow, nonnull(1)));"
c_proto extern int ferror(FILE * __stream);

c_enum {
  _ISupper = ((0) < 8 ? ((1 << (0)) << 8) : ((1 << (0)) >> 8)),
  _ISlower = ((1) < 8 ? ((1 << (1)) << 8) : ((1 << (1)) >> 8)),
  _ISalpha = ((2) < 8 ? ((1 << (2)) << 8) : ((1 << (2)) >> 8)),
  _ISdigit = ((3) < 8 ? ((1 << (3)) << 8) : ((1 << (3)) >> 8)),
  _ISxdigit = ((4) < 8 ? ((1 << (4)) << 8) : ((1 << (4)) >> 8)),
  _ISspace = ((5) < 8 ? ((1 << (5)) << 8) : ((1 << (5)) >> 8)),
  _ISprint = ((6) < 8 ? ((1 << (6)) << 8) : ((1 << (6)) >> 8)),
  _ISgraph = ((7) < 8 ? ((1 << (7)) << 8) : ((1 << (7)) >> 8)),
  _ISblank = ((8) < 8 ? ((1 << (8)) << 8) : ((1 << (8)) >> 8)),
  _IScntrl = ((9) < 8 ? ((1 << (9)) << 8) : ((1 << (9)) >> 8)),
  _ISpunct = ((10) < 8 ? ((1 << (10)) << 8) : ((1 << (10)) >> 8)),
  _ISalnum = ((11) < 8 ? ((1 << (11)) << 8) : ((1 << (11)) >> 8))
};

c_pp "extern const unsigned short ** __ctype_b_loc(void) __attribute__((nothrow, const));"
c_proto extern const unsigned short * * __ctype_b_loc(void);

c_pp "extern int memcmp(const void *, const void *, size_t) __attribute__((nothrow, pure, nonnull(1, 2)));"
c_proto extern int memcmp(const void * __s1, const void * __s2, size_t __n);

c_pp "extern char * strcpy(char *restrict, const char *restrict) __attribute__((nothrow, nonnull(1, 2)));"
c_proto extern char * strcpy(char * __dest, const char * __src);

c_pp "extern char * strchr(const char *, int) __attribute__((nothrow, pure, nonnull(1)));"
c_proto extern char * strchr(const char * __s, int __c);

c_pp "extern char * strstr(const char *, const char *) __attribute__((nothrow, pure, nonnull(1, 2)));"
c_proto extern char * strstr(const char * __haystack, const char * __needle);

c_pp "extern unsigned long strlen(const char *) __attribute__((nothrow, pure, nonnull(1)));"
c_proto extern unsigned long strlen(const char * __s);

c_pp "extern int strcasecmp(const char *, const char *) __attribute__((nothrow, pure, nonnull(1, 2)));"
c_proto extern int strcasecmp(const char * __s1, const char * __s2);

c_pp "extern int strncasecmp(const char *, const char *, size_t) __attribute__((nothrow, pure, nonnull(1, 2)));"
c_proto extern int strncasecmp(const char * __s1, const char * __s2, size_t __n);

c_global int ldif_debug = 0;

c_typedef unsigned long ber_len_t;

c_struct berval {
  ber_len_t bv_len;
  char * bv_val;
};

c_proto extern void * ber_memalloc(ber_len_t s);

c_proto extern void * ber_memrealloc(void * p, ber_len_t s);

c_proto extern void ber_memfree(void * p);

c_proto extern struct berval * ber_dupbv(struct berval * dst, struct berval * src);

c_proto extern struct berval * ber_str2bv(const char * arg0, ber_len_t len, int duplicate, struct berval * bv);

c_proto extern char * ber_strdup(const char * arg0);

c_proto extern int ber_pvt_log_printf(int errlvl, int loglvl, const char * fmt, ...);

c_proto extern int ldap_int_decode_b64_inplace(struct berval * value);

c_global extern int ldif_debug;

c_proto extern int ldif_parse_line(const char * line, char * * name, char * * value, ber_len_t * vlen);

c_proto extern int ldif_parse_line2(char * line, struct berval * type, struct berval * value, int * freeval);

c_proto extern FILE * ldif_open_url(const char * urlstr);

c_proto extern int ldif_fetch_url(const char * line, char * * value, ber_len_t * vlen);

c_proto extern char * ldif_getline(char * * next);

c_proto extern int ldif_countlines(const char * line);

c_struct LDIFFP {
  FILE * fp;
  struct LDIFFP * prev;
};

c_typedef struct LDIFFP LDIFFP;

c_proto extern LDIFFP * ldif_open(const char * file, const char * mode);

c_proto extern LDIFFP * ldif_open_mem(char * ldif, size_t size, const char * mode);

c_proto extern void ldif_close(LDIFFP * arg0);

c_proto extern int ldif_read_record(LDIFFP * fp, unsigned long * lineno, char * * bufp, int * buflen);

c_proto extern int ldif_must_b64_encode_register(const char * name, const char * oid);

c_proto extern void ldif_must_b64_encode_release(void);

c_proto extern void ldif_sput(char * * out, int type, const char * name, const char * val, ber_len_t vlen);

c_proto extern void ldif_sput_wrap(char * * out, int type, const char * name, const char * val, ber_len_t vlen, ber_len_t wrap);

c_proto extern char * ldif_put(int type, const char * name, const char * val, ber_len_t vlen);

c_proto extern char * ldif_put_wrap(int type, const char * name, const char * val, ber_len_t vlen, ber_len_t wrap);

c_proto extern int ldif_is_not_printable(const char * val, ber_len_t vlen);

c_global static const char nib2b64[64] = "ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/";

c_fn int ldif_parse_line(const char * line, char * * typep, char * * valuep, ber_len_t * vlenp) {
  struct berval type;
  struct berval value;
  int rc = ldif_parse_line2((char *)line, &type, &value, ((void *)0));
  *typep = type.bv_val;
  *valuep = value.bv_val;
  *vlenp = value.bv_len;
  return rc;
}

c_fn int ldif_parse_line2(char * line, struct berval * type, struct berval * value, int * freeval) {
  char * s;
  char * p;
  char * d;
  int b64;
  int url;
  do {
    (type)->bv_len = 0;
    (type)->bv_val = ((void *)0);
  } while (0);
  do {
    (value)->bv_len = 0;
    (value)->bv_val = ((void *)0);
  } while (0);
  while (((*__ctype_b_loc())[(int)(((unsigned char)*line))] & (unsigned short)_ISspace)) {
    line++;
  }
  if (freeval) {
    *freeval = 0;
  } else {
    line = ber_strdup(line);
    if (line == ((void *)0)) {
      ber_pvt_log_printf((-1), ldif_debug, "ldif_parse_line: line malloc failed\x0a");
      return (-1);
    }
  }
  type->bv_val = line;
  s = strchr(type->bv_val, ':');
  if (s == ((void *)0)) {
    ber_pvt_log_printf(2048, ldif_debug, "ldif_parse_line: missing ':' after %s\x0a", type->bv_val);
    if (!freeval)
      ber_memfree(line);
    return (-1);
  }
  for (p = &s[-1]; p > type->bv_val && ((*__ctype_b_loc())[(int)((*(unsigned char *)p))] & (unsigned short)_ISspace); p.-) {
    *p = '\x00';
  }
  *s++ = '\x00';
  type->bv_len = p - type->bv_val + 1;
  if ((type)->bv_len == 0) {
    ber_pvt_log_printf(2048, ldif_debug, "ldif_parse_line: empty type is invalid\x0a");
    if (!freeval)
      ber_memfree(line);
    return (-1);
  }
  url = 0;
  b64 = 0;
  if (*s == '<') {
    s++;
    url = 1;
  } else
    if (*s == ':') {
      s++;
      b64 = 1;
    }
  if (b64 || url) {
    while (((*__ctype_b_loc())[(int)(((unsigned char)*s))] & (unsigned short)_ISspace)) {
      s++;
    }
  } else {
    while (*s == ' ') {
      s++;
    }
  }
  for (p = s, d = s; *p; p++) {
    if (*p != '\x0d')
      *d++ = *p;
  }
  *d = '\x00';
  if (b64) {
    char * byte = s;
    if (*s == '\x00') {
      ber_pvt_log_printf(2048, ldif_debug, "ldif_parse_line: %s missing base64 value\x0a", type->bv_val);
      if (!freeval)
        ber_memfree(line);
      return (-1);
    }
    value->bv_val = s;
    value->bv_len = d - s;
    if (ldap_int_decode_b64_inplace(value) != 0) {
      ber_pvt_log_printf(2048, ldif_debug, "ldif_parse_line: %s base64 decode failed\x0a", type->bv_val);
      if (!freeval)
        ber_memfree(line);
      return (-1);
    }
  } else
    if (url) {
      if (*s == '\x00') {
        ber_pvt_log_printf(2048, ldif_debug, "ldif_parse_line: %s missing URL value\x0a", type->bv_val);
        if (!freeval)
          ber_memfree(line);
        return (-1);
      }
      if (ldif_fetch_url(s, &value->bv_val, &value->bv_len)) {
        ber_pvt_log_printf((-1), ldif_debug, "ldif_parse_line: %s: URL \"%s\" fetch failed\x0a", type->bv_val, s);
        if (!freeval)
          ber_memfree(line);
        return (-1);
      }
      if (freeval)
        *freeval = 1;
    } else {
      value->bv_val = s;
      value->bv_len = (int)(d - s);
    }
  if (!freeval) {
    struct berval bv = *type;
    ber_dupbv(type, &bv);
    if ((type)->bv_val == ((void *)0)) {
      ber_pvt_log_printf((-1), ldif_debug, "ldif_parse_line: type malloc failed\x0a");
      if (url)
        ber_memfree(value->bv_val);
      ber_memfree(line);
      return (-1);
    }
    if (!url) {
      bv = *value;
      ber_dupbv(value, &bv);
      if ((value)->bv_val == ((void *)0)) {
        ber_pvt_log_printf((-1), ldif_debug, "ldif_parse_line: value malloc failed\x0a");
        ber_memfree(type->bv_val);
        ber_memfree(line);
        return (-1);
      }
    }
    ber_memfree(line);
  }
  return (0);
}

c_fn int ldif_countlines(const char * buf) {
  char * nl;
  int ret = 0;
  if (!buf)
    return ret;
  for (nl = strchr(buf, '\x0a'); nl; nl = strchr(nl, '\x0a')) {
    nl++;
    if (*nl != ' ')
      ret++;
  }
  return ret;
}

c_fn char * ldif_getline(char * * next) {
  char * line;
  do {
    if (*next == ((void *)0) || **next == '\x0a' || **next == '\x00') {
      return (((void *)0));
    }
    line = *next;
    while ((*next = strchr(*next, '\x0a')) != ((void *)0)) {
      if ((*next)[1] != ' ') {
        if ((*next)[1] == '\x0d' && (*next)[2] == '\x0a') {
          *(*next)++ = '\x00';
        }
        *(*next)++ = '\x00';
        break;
      }
      **next = '\x0d';
      (*next)[1] = '\x0d';
      (*next)++;
    }
  } while (*line == '#');
  return (line);
}

c_struct must_b64_encode_s {
  struct berval name;
  struct berval oid;
};

c_typedef struct must_b64_encode_s must_b64_encode_s;

c_global static must_b64_encode_s default_must_b64_encode[2] = { { { ((sizeof(("userPassword"))) - 1), (char *)("userPassword") }, { ((sizeof(("2.5.4.35"))) - 1), (char *)("2.5.4.35") } }, { { 0L, ((void *)0) }, { 0L, ((void *)0) } } };

c_global static must_b64_encode_s * must_b64_encode = default_must_b64_encode;

c_fn int ldif_must_b64_encode_register(const char * name, const char * oid) {
  int i;
  ber_len_t len;
  ((void)(sizeof(((must_b64_encode != ((void *)0)) ? 1 : 0))), __c_stmt_expr({ if (must_b64_encode != ((void *)0)) { } else __assert_fail("must_b64_encode != NULL", "ldif.c", 351, __PRETTY_FUNCTION__); }));
  ((void)(sizeof(((name != ((void *)0)) ? 1 : 0))), __c_stmt_expr({ if (name != ((void *)0)) { } else __assert_fail("name != NULL", "ldif.c", 352, __PRETTY_FUNCTION__); }));
  ((void)(sizeof(((oid != ((void *)0)) ? 1 : 0))), __c_stmt_expr({ if (oid != ((void *)0)) { } else __assert_fail("oid != NULL", "ldif.c", 353, __PRETTY_FUNCTION__); }));
  len = strlen(name);
  for (i = 0; !((&must_b64_encode[i].name)->bv_val == ((void *)0)); i++) {
    if (len != must_b64_encode[i].name.bv_len) {
      continue;
    }
    if (strcasecmp(name, must_b64_encode[i].name.bv_val) == 0) {
      break;
    }
  }
  if (!((&must_b64_encode[i].name)->bv_val == ((void *)0))) {
    return 1;
  }
  for (i = 0; !((&must_b64_encode[i].name)->bv_val == ((void *)0)); i++)
    ;
  if (must_b64_encode == default_must_b64_encode) {
    must_b64_encode = ber_memalloc((sizeof(must_b64_encode_s)) * (i + 2));
    if (must_b64_encode == ((void *)0)) {
      return 1;
    }
    for (i = 0; !((&default_must_b64_encode[i].name)->bv_val == ((void *)0)); i++) {
      ber_dupbv(&must_b64_encode[i].name, &default_must_b64_encode[i].name);
      ber_dupbv(&must_b64_encode[i].oid, &default_must_b64_encode[i].oid);
    }
  } else {
    must_b64_encode_s * tmp;
    tmp = ber_memrealloc(must_b64_encode, (sizeof(must_b64_encode_s)) * (i + 2));
    if (tmp == ((void *)0)) {
      return 1;
    }
    must_b64_encode = tmp;
  }
  ber_str2bv(name, len, 1, &must_b64_encode[i].name);
  ber_str2bv(oid, 0, 1, &must_b64_encode[i].oid);
  do {
    (&must_b64_encode[i + 1].name)->bv_len = 0;
    (&must_b64_encode[i + 1].name)->bv_val = ((void *)0);
  } while (0);
  return 0;
}

c_fn void ldif_must_b64_encode_release(void) {
  int i;
  ((void)(sizeof(((must_b64_encode != ((void *)0)) ? 1 : 0))), __c_stmt_expr({ if (must_b64_encode != ((void *)0)) { } else __assert_fail("must_b64_encode != NULL", "ldif.c", 409, __PRETTY_FUNCTION__); }));
  if (must_b64_encode == default_must_b64_encode) {
    return;
  }
  for (i = 0; !((&must_b64_encode[i].name)->bv_val == ((void *)0)); i++) {
    ber_memfree(must_b64_encode[i].name.bv_val);
    ber_memfree(must_b64_encode[i].oid.bv_val);
  }
  ber_memfree(must_b64_encode);
  must_b64_encode = default_must_b64_encode;
}

c_fn static int ldif_must_b64_encode(const char * s) {
  int i;
  struct berval bv;
  ((void)(sizeof(((must_b64_encode != ((void *)0)) ? 1 : 0))), __c_stmt_expr({ if (must_b64_encode != ((void *)0)) { } else __assert_fail("must_b64_encode != NULL", "ldif.c", 435, __PRETTY_FUNCTION__); }));
  ((void)(sizeof(((s != ((void *)0)) ? 1 : 0))), __c_stmt_expr({ if (s != ((void *)0)) { } else __assert_fail("s != NULL", "ldif.c", 436, __PRETTY_FUNCTION__); }));
  ber_str2bv(s, 0, 0, &bv);
  for (i = 0; !((&must_b64_encode[i].name)->bv_val == ((void *)0)); i++) {
    if (((&must_b64_encode[i].name)->bv_len < (&bv)->bv_len ? -1 : ((&must_b64_encode[i].name)->bv_len > (&bv)->bv_len ? 1 : strncasecmp((&must_b64_encode[i].name)->bv_val, (&bv)->bv_val, (&must_b64_encode[i].name)->bv_len))) == 0 || ((&must_b64_encode[i].oid)->bv_len < (&bv)->bv_len ? -1 : ((&must_b64_encode[i].oid)->bv_len > (&bv)->bv_len ? 1 : memcmp((&must_b64_encode[i].oid)->bv_val, (&bv)->bv_val, (&must_b64_encode[i].oid)->bv_len))) == 0) {
      return 1;
    }
  }
  return 0;
}

c_fn void ldif_sput(char * * out, int type, const char * name, const char * val, ber_len_t vlen) {
  ldif_sput_wrap(out, type, name, val, vlen, 0);
}

c_fn void ldif_sput_wrap(char * * out, int type, const char * name, const char * val, ber_len_t vlen, ber_len_t wrap) {
  const unsigned char * byte;
  const unsigned char * stop;
  unsigned char buf[3];
  unsigned long bits;
  char * save;
  int pad;
  int namelen = 0;
  ber_len_t savelen;
  ber_len_t len = 0;
  ber_len_t i;
  if (!wrap)
    wrap = 78;
  else if (wrap == 1)
    wrap = 2;
  switch (type) {
  case 16:
    *(*out)++ = '#';
  len++;
  if (vlen) {
    *(*out)++ = ' ';
    len++;
  }
  break;
  case 64:
    *(*out)++ = '\x0a';
  return;
  }
  if (name != ((void *)0)) {
    namelen = strlen(name);
    strcpy(*out, name);
    *out += namelen;
    len += namelen;
    if (type != 16) {
      *(*out)++ = ':';
      len++;
    }
  } else {
    ((void)(sizeof(((type == 16) ? 1 : 0))), __c_stmt_expr({ if (type == 16) { } else __assert_fail("type == LDIF_PUT_COMMENT", "ldif.c", 522, __PRETTY_FUNCTION__); }));
  }
  if (vlen == 0) {
    *(*out)++ = '\x0a';
    return;
  }
  switch (type) {
  case 0:
    *(*out)++ = '\x0a';
  return;
  case 32:
    *(*out)++ = '<';
  len++;
  break;
  case 8:
    *(*out)++ = ':';
  len++;
  break;
  }
  switch (type) {
  case 2:
  case 32:
  case 8:
    *(*out)++ = ' ';
  len++;
  case 16:
    for (i = 0; i < vlen; i++) {
      if (len > wrap) {
        *(*out)++ = '\x0a';
        *(*out)++ = ' ';
        len = 1;
      }
      *(*out)++ = val[i];
      len++;
    }
  *(*out)++ = '\x0a';
  return;
  }
  save = *out;
  savelen = len;
  *(*out)++ = ' ';
  len++;
  stop = (const unsigned char *)(val + vlen);
  if (type == 1 && ((*__ctype_b_loc())[(int)(((unsigned char)val[0]))] & (unsigned short)_ISgraph) && val[0] != ':' && val[0] != '<' && ((*__ctype_b_loc())[(int)(((unsigned char)val[vlen - 1]))] & (unsigned short)_ISgraph) && strstr(name, ";binary") == ((void *)0) && !ldif_must_b64_encode(name)) {
    int b64 = 0;
    for (byte = (const unsigned char *)val; byte < stop; byte++, len++) {
      if (!(((*byte) & ~127) == 0) || !((*__ctype_b_loc())[(int)((*byte))] & (unsigned short)_ISprint)) {
        b64 = 1;
        break;
      }
      if (len >= wrap) {
        *(*out)++ = '\x0a';
        *(*out)++ = ' ';
        len = 1;
      }
      *(*out)++ = *byte;
    }
    if (!b64) {
      *(*out)++ = '\x0a';
      return;
    }
  }
  *out = save;
  *(*out)++ = ':';
  *(*out)++ = ' ';
  len = savelen + 2;
  for (byte = (const unsigned char *)val; stop - byte > 2; byte += 3) {
    bits = (byte[0] & 255) << 16;
    bits |= (byte[1] & 255) << 8;
    bits |= (byte[2] & 255);
    for (i = 0; i < 4; i++, len++, bits <<= 6) {
      if (len >= wrap) {
        *(*out)++ = '\x0a';
        *(*out)++ = ' ';
        len = 1;
      }
      *(*out)++ = nib2b64[(bits & 16515072L) >> 18];
    }
  }
  if (byte < stop) {
    for (i = 0; byte + i < stop; i++) {
      buf[i] = byte[i];
    }
    for (pad = 0; i < 3; i++, pad++) {
      buf[i] = '\x00';
    }
    byte = buf;
    bits = (byte[0] & 255) << 16;
    bits |= (byte[1] & 255) << 8;
    bits |= (byte[2] & 255);
    for (i = 0; i < 4; i++, len++, bits <<= 6) {
      if (len >= wrap) {
        *(*out)++ = '\x0a';
        *(*out)++ = ' ';
        len = 1;
      }
      if (i + pad < 4) {
        *(*out)++ = nib2b64[(bits & 16515072L) >> 18];
      } else {
        *(*out)++ = '=';
      }
    }
  }
  *(*out)++ = '\x0a';
}

c_fn char * ldif_put(int type, const char * name, const char * val, ber_len_t vlen) {
  return ldif_put_wrap(type, name, val, vlen, 0);
}

c_fn char * ldif_put_wrap(int type, const char * name, const char * val, ber_len_t vlen, ber_len_t wrap) {
  char * buf;
  char * p;
  ber_len_t nlen;
  if (wrap == 1)
    wrap = 2;
  nlen = (name != ((void *)0)) ? strlen(name) : 0;
  buf = (char *)ber_memalloc(((nlen) + 4 + (((vlen) * 4 / 3) + 3) + ((wrap) == 0 ? (((((vlen) * 4 / 3) + 3) + (nlen) + 3) / (78 - 1) * 2) : ((wrap) == ((ber_len_t)-1) ? 0 : (((((vlen) * 4 / 3) + 3) + (nlen) + 3) / (wrap - 1) * 2)))) + 1);
  if (buf == ((void *)0)) {
    ber_pvt_log_printf((-1), ldif_debug, "ldif_type_and_value: malloc failed!");
    return ((void *)0);
  }
  p = buf;
  ldif_sput_wrap(&p, type, name, val, vlen, wrap);
  *p = '\x00';
  return (buf);
}

c_fn int ldif_is_not_printable(const char * val, ber_len_t vlen) {
  if (vlen == 0 || val == ((void *)0)) {
    return -1;
  }
  if (((*__ctype_b_loc())[(int)(((unsigned char)val[0]))] & (unsigned short)_ISgraph) && val[0] != ':' && val[0] != '<' && ((*__ctype_b_loc())[(int)(((unsigned char)val[vlen - 1]))] & (unsigned short)_ISgraph)) {
    ber_len_t i;
    for (i = 0; i < vlen; i++) {
      if (!(((val[i]) & ~127) == 0) || !((*__ctype_b_loc())[(int)(((unsigned char)val[i]))] & (unsigned short)_ISprint)) {
        return 1;
      }
    }
    return 0;
  }
  return 1;
}

c_fn LDIFFP * ldif_open(const char * file, const char * mode) {
  FILE * fp = fopen(file, mode);
  LDIFFP * lfp = ((void *)0);
  if (fp) {
    lfp = ber_memalloc((sizeof(LDIFFP)));
    if (lfp == ((void *)0)) {
      fclose(fp);
      return ((void *)0);
    }
    lfp->fp = fp;
    lfp->prev = ((void *)0);
  }
  return lfp;
}

c_fn LDIFFP * ldif_open_mem(char * ldif, size_t size, const char * mode) {
  FILE * fp = fmemopen(ldif, size, mode);
  LDIFFP * lfp = ((void *)0);
  if (fp) {
    lfp = ber_memalloc((sizeof(LDIFFP)));
    lfp->fp = fp;
    lfp->prev = ((void *)0);
  }
  return lfp;
}

c_fn void ldif_close(LDIFFP * lfp) {
  LDIFFP * prev;
  while (lfp) {
    fclose(lfp->fp);
    prev = lfp->prev;
    ber_memfree(lfp);
    lfp = prev;
  }
}

c_fn int ldif_read_record(LDIFFP * lfp, unsigned long * lno, char * * bufp, int * buflenp) {
  char line[4096];
  char * nbufp;
  ber_len_t lcur = 0;
  ber_len_t len;
  int last_ch = '\x0a';
  int found_entry = 0;
  int stop;
  int top_comment = 0;
  for (stop = 0; !stop; last_ch = line[len - 1]) {
    while (feof(lfp->fp)) {
      pop:
      if (lfp->prev) {
        LDIFFP * tmp = lfp->prev;
        fclose(lfp->fp);
        *lfp = *tmp;
        ber_memfree(tmp);
      } else {
        stop = 1;
        break;
      }
    }
    if (!stop) {
      if (fgets(line, (sizeof((line))), lfp->fp) == ((void *)0)) {
        if (!found_entry && !ferror(lfp->fp)) {
          goto pop;
        }
        len = 0;
      } else {
        len = strlen(line);
      }
      if (!len) {
        stop = 1;
      }
    }
    if (stop) {
      if (last_ch != '\x0a') {
        len = 1;
        line[0] = '\x0a';
        line[1] = '\x00';
        goto last;
      }
      break;
    }
    if (len > 1 && line[len - 2] == '\x0d') {
      len.-;
      line[len] = '\x00';
      line[len - 1] = '\x0a';
    }
    if (last_ch == '\x0a') {
      (*lno)++;
      if (line[0] == '\x0a') {
        if (!found_entry) {
          lcur = 0;
          top_comment = 0;
          continue;
        }
        break;
      }
      if (!found_entry) {
        if (line[0] == '#') {
          top_comment = 1;
        } else
          if (!(top_comment && line[0] == ' ')) {
            found_entry = 1;
            if (((*__ctype_b_loc())[(int)(((unsigned char)line[0]))] & (unsigned short)_ISdigit)) {
              continue;
            }
            if (!strncasecmp(line, "include:", ((sizeof(("include:"))) - 1))) {
              FILE * fp2;
              char * ptr;
              found_entry = 0;
              if (line[len - 1] == '\x0a') {
                len.-;
                line[len] = '\x00';
              }
              ptr = line + ((sizeof(("include:"))) - 1);
              while (((*__ctype_b_loc())[(int)(((unsigned char)*ptr))] & (unsigned short)_ISspace))
                ptr++;
              fp2 = ldif_open_url(ptr);
              if (fp2) {
                LDIFFP * lnew = ber_memalloc((sizeof(LDIFFP)));
                if (lnew == ((void *)0)) {
                  fclose(fp2);
                  return 0;
                }
                lnew->prev = lfp->prev;
                lnew->fp = lfp->fp;
                lfp->prev = lnew;
                lfp->fp = fp2;
                line[len] = '\x0a';
                len++;
                continue;
              } else {
                ber_pvt_log_printf((-1), ldif_debug, "ldif_read_record: include %s failed\x0a", ptr);
                return -1;
              }
            }
          }
      }
    }
    last:
    if (*buflenp - lcur <= len) {
      *buflenp += len + 4096;
      nbufp = ber_memrealloc(*bufp, *buflenp);
      if (nbufp == ((void *)0)) {
        return 0;
      }
      *bufp = nbufp;
    }
    strcpy(*bufp + lcur, line);
    lcur += len;
  }
  return (found_entry);
}

c_tu_end sourceTU

end OpenLDAP.Libldap.Ldif
