import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenLDAP.Liblber.Io

open C99

c_tu_begin sourceTU "libraries/liblber/io.c"


c_typedef unsigned long size_t;

c_pp "extern void __assert_fail(const char *, const char *, unsigned int, const char *) __attribute__((nothrow, cold, noreturn));"
c_proto extern void __assert_fail(const char * __assertion, const char * __file, unsigned int __line, const char * __function);

c_pp "extern int * __errno_location(void) __attribute__((nothrow, const));"
c_proto extern int * __errno_location(void);

c_pp "extern void * memmove(void *, const void *, size_t) __attribute__((nothrow, nonnull(1, 2)));"
c_proto extern void * memmove(void * __dest, const void * __src, size_t __n);

c_pp "extern void * memset(void *, int, size_t) __attribute__((nothrow, nonnull(1)));"
c_proto extern void * memset(void * __s, int __c, size_t __n);

c_typedef unsigned long ber_tag_t;

c_typedef int ber_socket_t;

c_typedef unsigned long ber_len_t;

c_typedef long ber_slen_t;

c_fwd struct berelement;

c_typedef struct berelement BerElement;

c_fwd struct sockbuf;

c_typedef struct sockbuf Sockbuf;

c_fwd struct sockbuf_io;

c_typedef struct sockbuf_io Sockbuf_IO;

c_struct sockbuf_io_desc {
  int sbiod_level;
  Sockbuf * sbiod_sb;
  Sockbuf_IO * sbiod_io;
  void * sbiod_pvt;
  struct sockbuf_io_desc * sbiod_next;
};

c_typedef struct sockbuf_io_desc Sockbuf_IO_Desc;

c_struct sockbuf_io {
  int (*sbi_setup)(Sockbuf_IO_Desc *, void *);
  int (*sbi_remove)(Sockbuf_IO_Desc *);
  int (*sbi_ctrl)(Sockbuf_IO_Desc *, int, void *);
  ber_slen_t (*sbi_read)(Sockbuf_IO_Desc *, void *, ber_len_t);
  ber_slen_t (*sbi_write)(Sockbuf_IO_Desc *, void *, ber_len_t);
  int (*sbi_close)(Sockbuf_IO_Desc *);
};

c_struct berval {
  ber_len_t bv_len;
  char * bv_val;
};

c_proto extern ber_slen_t ber_skip_data(BerElement * ber, ber_len_t len);

c_proto extern ber_slen_t ber_read(BerElement * ber, char * buf, ber_len_t len);

c_proto extern ber_slen_t ber_write(BerElement * ber, const char * buf, ber_len_t len, int zero);

c_proto extern void ber_free(BerElement * ber, int freebuf);

c_proto extern void ber_free_buf(BerElement * ber);

c_proto extern int ber_flush2(Sockbuf * sb, BerElement * ber, int freeit);

c_proto extern int ber_flush(Sockbuf * sb, BerElement * ber, int freeit);

c_proto extern BerElement * ber_alloc(void);

c_proto extern BerElement * der_alloc(void);

c_proto extern BerElement * ber_alloc_t(int beroptions);

c_proto extern BerElement * ber_dup(BerElement * ber);

c_proto extern ber_tag_t ber_get_next(Sockbuf * sb, ber_len_t * len, BerElement * ber);

c_proto extern void ber_init2(BerElement * ber, struct berval * bv, int options);

c_proto extern void ber_init_w_nullc(BerElement * ber, int options);

c_proto extern void ber_reset(BerElement * ber, int was_writing);

c_proto extern BerElement * ber_init(struct berval * bv);

c_proto extern int ber_flatten(BerElement * ber, struct berval * * bvPtr);

c_proto extern int ber_flatten2(BerElement * ber, struct berval * bv, int alloc);

c_proto extern int ber_remaining(BerElement * ber);

c_proto extern void * ber_memcalloc(ber_len_t n, ber_len_t s);

c_proto extern int ber_pvt_log_printf(int errlvl, int loglvl, const char * fmt, ...);

c_proto extern void * ber_memalloc_x(ber_len_t s, void * ctx);

c_proto extern void * ber_memrealloc_x(void * p, ber_len_t s, void * ctx);

c_proto extern void ber_memfree_x(void * p, void * ctx);

c_struct lber_options {
  short lbo_valid;
  unsigned short lbo_options;
  int lbo_debug;
};

c_global extern struct lber_options ber_int_options;

c_struct berelement {
  struct lber_options ber_opts;
  ber_tag_t ber_tag;
  ber_len_t ber_len;
  ber_tag_t ber_usertag;
  char * ber_buf;
  char * ber_ptr;
  char * ber_end;
  char * ber_sos_ptr;
  char * ber_rwptr;
  void * ber_memctx;
};

c_struct sockbuf {
  struct lber_options sb_opts;
  Sockbuf_IO_Desc * sb_iod;
  ber_socket_t sb_fd;
  ber_len_t sb_max_incoming;
  unsigned int sb_trans_needs_read : 1;
  unsigned int sb_trans_needs_write : 1;
};

c_proto extern int ber_realloc(BerElement * ber, ber_len_t len);

c_proto extern char * ber_start(BerElement * arg0);

c_proto extern int ber_len(BerElement * arg0);

c_proto extern int ber_ptrlen(BerElement * arg0);

c_proto extern void ber_rewind(BerElement * arg0);

c_proto extern int ber_log_bprint(int errlvl, int loglvl, const char * data, ber_len_t len);

c_proto extern int ber_log_dump(int errlvl, int loglvl, BerElement * ber, int inout);

c_proto extern ber_slen_t ber_int_sb_read(Sockbuf * sb, void * buf, ber_len_t len);

c_proto extern ber_slen_t ber_int_sb_write(Sockbuf * sb, void * buf, ber_len_t len);

c_fn ber_slen_t ber_skip_data(BerElement * ber, ber_len_t len) {
  ber_len_t actuallen;
  ber_len_t nleft;
  ((void)(sizeof(((ber != ((void *)0)) ? 1 : 0))), __c_stmt_expr({ if (ber != ((void *)0)) { } else __assert_fail("ber != NULL", "io.c", 57, __PRETTY_FUNCTION__); }));
  ((void)(sizeof(((((ber)->ber_opts.lbo_valid == 2)) ? 1 : 0))), __c_stmt_expr({ if ((ber)->ber_opts.lbo_valid == 2) { } else __assert_fail("LBER_VALID( ber )", "io.c", 58, __PRETTY_FUNCTION__); }));
  nleft = ((ber)->ber_end - (ber)->ber_ptr);
  actuallen = nleft < len ? nleft : len;
  ber->ber_ptr += actuallen;
  ber->ber_tag = (ber->ber_ptr < ber->ber_end) ? *(unsigned char *)ber->ber_ptr : ((ber_tag_t)-1);
  return ((ber_slen_t)actuallen);
}

c_fn ber_slen_t ber_read(BerElement * ber, char * buf, ber_len_t len) {
  ber_len_t actuallen;
  ber_len_t nleft;
  ((void)(sizeof(((ber != ((void *)0)) ? 1 : 0))), __c_stmt_expr({ if (ber != ((void *)0)) { } else __assert_fail("ber != NULL", "io.c", 82, __PRETTY_FUNCTION__); }));
  ((void)(sizeof(((buf != ((void *)0)) ? 1 : 0))), __c_stmt_expr({ if (buf != ((void *)0)) { } else __assert_fail("buf != NULL", "io.c", 83, __PRETTY_FUNCTION__); }));
  ((void)(sizeof(((((ber)->ber_opts.lbo_valid == 2)) ? 1 : 0))), __c_stmt_expr({ if ((ber)->ber_opts.lbo_valid == 2) { } else __assert_fail("LBER_VALID( ber )", "io.c", 84, __PRETTY_FUNCTION__); }));
  nleft = ((ber)->ber_end - (ber)->ber_ptr);
  actuallen = nleft < len ? nleft : len;
  (memmove(((buf)), ((ber->ber_ptr)), ((actuallen))));
  ber->ber_ptr += actuallen;
  return ((ber_slen_t)actuallen);
}

c_fn ber_slen_t ber_write(BerElement * ber, const char * buf, ber_len_t len, int zero) {
  char * * p;
  ((void)(sizeof(((ber != ((void *)0)) ? 1 : 0))), __c_stmt_expr({ if (ber != ((void *)0)) { } else __assert_fail("ber != NULL", "io.c", 109, __PRETTY_FUNCTION__); }));
  ((void)(sizeof(((buf != ((void *)0)) ? 1 : 0))), __c_stmt_expr({ if (buf != ((void *)0)) { } else __assert_fail("buf != NULL", "io.c", 110, __PRETTY_FUNCTION__); }));
  ((void)(sizeof(((((ber)->ber_opts.lbo_valid == 2)) ? 1 : 0))), __c_stmt_expr({ if ((ber)->ber_opts.lbo_valid == 2) { } else __assert_fail("LBER_VALID( ber )", "io.c", 111, __PRETTY_FUNCTION__); }));
  if (zero != 0) {
    ber_pvt_log_printf((-1), ber->ber_opts.lbo_debug, "%s", "ber_write: nonzero 4th argument not supported\x0a");
    return (-1);
  }
  p = ber->ber_sos_ptr == ((void *)0) ? &ber->ber_ptr : &ber->ber_sos_ptr;
  if (len > (ber_len_t)(ber->ber_end - *p)) {
    if (ber_realloc(ber, len) != 0)
      return (-1);
  }
  (memmove(((*p)), ((buf)), ((len))));
  *p += len;
  return ((ber_slen_t)len);
}

c_fn int ber_realloc(BerElement * ber, ber_len_t len) {
  ber_len_t total;
  ber_len_t offset;
  ber_len_t sos_offset;
  ber_len_t rw_offset;
  char * buf;
  ((void)(sizeof(((ber != ((void *)0)) ? 1 : 0))), __c_stmt_expr({ if (ber != ((void *)0)) { } else __assert_fail("ber != NULL", "io.c", 136, __PRETTY_FUNCTION__); }));
  ((void)(sizeof(((((ber)->ber_opts.lbo_valid == 2)) ? 1 : 0))), __c_stmt_expr({ if ((ber)->ber_opts.lbo_valid == 2) { } else __assert_fail("LBER_VALID( ber )", "io.c", 137, __PRETTY_FUNCTION__); }));
  if (++len == 0) {
    return (-1);
  }
  total = ((ber)->ber_end - (ber)->ber_buf);
  total += len < 4060 ? 4060 : len;
  if (total < len || total > (ber_len_t)-1 / 2) {
    return (-1);
  }
  buf = ber->ber_buf;
  offset = ber->ber_ptr - buf;
  sos_offset = ber->ber_sos_ptr ? ber->ber_sos_ptr - buf : 0;
  rw_offset = ber->ber_rwptr ? ber->ber_rwptr - buf : 0;
  buf = (char *)ber_memrealloc_x(buf, total, ber->ber_memctx);
  if (buf == ((void *)0)) {
    return (-1);
  }
  ber->ber_buf = buf;
  ber->ber_end = buf + total - 1;
  ber->ber_ptr = buf + offset;
  if (sos_offset)
    ber->ber_sos_ptr = buf + sos_offset;
  if (ber->ber_rwptr)
    ber->ber_rwptr = buf + rw_offset;
  return (0);
}

c_fn void ber_free_buf(BerElement * ber) {
  ((void)(sizeof(((((ber)->ber_opts.lbo_valid == 2)) ? 1 : 0))), __c_stmt_expr({ if ((ber)->ber_opts.lbo_valid == 2) { } else __assert_fail("LBER_VALID( ber )", "io.c", 191, __PRETTY_FUNCTION__); }));
  if (ber->ber_buf)
    ber_memfree_x(ber->ber_buf, ber->ber_memctx);
  ber->ber_buf = ((void *)0);
  ber->ber_sos_ptr = ((void *)0);
  ber->ber_opts.lbo_valid = 0;
}

c_fn void ber_free(BerElement * ber, int freebuf) {
  if (ber == ((void *)0)) {
    ((void)0);
    return;
  }
  if (freebuf)
    ber_free_buf(ber);
  ber_memfree_x((char *)ber, ((void *)0));
}

c_fn int ber_flush(Sockbuf * sb, BerElement * ber, int freeit) {
  return ber_flush2(sb, ber, freeit ? (1) : (0));
}

c_fn int ber_flush2(Sockbuf * sb, BerElement * ber, int freeit) {
  ber_len_t towrite;
  ber_slen_t rc;
  ((void)(sizeof(((sb != ((void *)0)) ? 1 : 0))), __c_stmt_expr({ if (sb != ((void *)0)) { } else __assert_fail("sb != NULL", "io.c", 227, __PRETTY_FUNCTION__); }));
  ((void)(sizeof(((ber != ((void *)0)) ? 1 : 0))), __c_stmt_expr({ if (ber != ((void *)0)) { } else __assert_fail("ber != NULL", "io.c", 228, __PRETTY_FUNCTION__); }));
  ((void)(sizeof(((((sb)->sb_opts.lbo_valid == 3)) ? 1 : 0))), __c_stmt_expr({ if ((sb)->sb_opts.lbo_valid == 3) { } else __assert_fail("SOCKBUF_VALID( sb )", "io.c", 229, __PRETTY_FUNCTION__); }));
  ((void)(sizeof(((((ber)->ber_opts.lbo_valid == 2)) ? 1 : 0))), __c_stmt_expr({ if ((ber)->ber_opts.lbo_valid == 2) { } else __assert_fail("LBER_VALID( ber )", "io.c", 230, __PRETTY_FUNCTION__); }));
  if (ber->ber_rwptr == ((void *)0)) {
    ber->ber_rwptr = ber->ber_buf;
  }
  towrite = ber->ber_ptr - ber->ber_rwptr;
  if (sb->sb_opts.lbo_debug) {
    ber_pvt_log_printf(1, sb->sb_opts.lbo_debug, "ber_flush2: %ld bytes to sd %ld%s\x0a", towrite, (long)sb->sb_fd, ber->ber_rwptr != ber->ber_buf ? " (re-flush)" : "");
    ber_log_bprint(16, sb->sb_opts.lbo_debug, ber->ber_rwptr, towrite);
  }
  while (towrite > 0) {
    rc = ber_int_sb_write(sb, ber->ber_rwptr, towrite);
    if (rc <= 0) {
      if (freeit & (2))
        ber_free(ber, 1);
      return -1;
    }
    towrite -= rc;
    ber->ber_rwptr += rc;
  }
  if (freeit & (1))
    ber_free(ber, 1);
  return 0;
}

c_fn BerElement * ber_alloc_t(int options) {
  BerElement * ber;
  ber = (BerElement *)ber_memcalloc((1), ((sizeof(BerElement))));
  if (ber == ((void *)0)) {
    return ((void *)0);
  }
  ber->ber_opts.lbo_valid = 2;
  ber->ber_tag = ((ber_tag_t)-1);
  ber->ber_opts.lbo_options = options;
  ber->ber_opts.lbo_debug = ber_int_options.lbo_debug;
  ((void)(sizeof(((((ber)->ber_opts.lbo_valid == 2)) ? 1 : 0))), __c_stmt_expr({ if ((ber)->ber_opts.lbo_valid == 2) { } else __assert_fail("LBER_VALID( ber )", "io.c", 282, __PRETTY_FUNCTION__); }));
  return ber;
}

c_fn BerElement * ber_alloc(void) {
  return ber_alloc_t(0);
}

c_fn BerElement * der_alloc(void) {
  return ber_alloc_t(1);
}

c_fn BerElement * ber_dup(BerElement * ber) {
  BerElement * new;
  ((void)(sizeof(((ber != ((void *)0)) ? 1 : 0))), __c_stmt_expr({ if (ber != ((void *)0)) { } else __assert_fail("ber != NULL", "io.c", 303, __PRETTY_FUNCTION__); }));
  ((void)(sizeof(((((ber)->ber_opts.lbo_valid == 2)) ? 1 : 0))), __c_stmt_expr({ if ((ber)->ber_opts.lbo_valid == 2) { } else __assert_fail("LBER_VALID( ber )", "io.c", 304, __PRETTY_FUNCTION__); }));
  if ((new = ber_alloc_t(ber->ber_opts.lbo_options)) == ((void *)0)) {
    return ((void *)0);
  }
  *new = *ber;
  ((void)(sizeof(((((new)->ber_opts.lbo_valid == 2)) ? 1 : 0))), __c_stmt_expr({ if ((new)->ber_opts.lbo_valid == 2) { } else __assert_fail("LBER_VALID( new )", "io.c", 312, __PRETTY_FUNCTION__); }));
  return (new);
}

c_fn void ber_init2(BerElement * ber, struct berval * bv, int options) {
  ((void)(sizeof(((ber != ((void *)0)) ? 1 : 0))), __c_stmt_expr({ if (ber != ((void *)0)) { } else __assert_fail("ber != NULL", "io.c", 320, __PRETTY_FUNCTION__); }));
  (void)memset((char *)ber, '\x00', (sizeof(BerElement)));
  ber->ber_opts.lbo_valid = 2;
  ber->ber_tag = ((ber_tag_t)-1);
  ber->ber_opts.lbo_options = (char)options;
  ber->ber_opts.lbo_debug = ber_int_options.lbo_debug;
  if (bv != ((void *)0)) {
    ber->ber_buf = bv->bv_val;
    ber->ber_ptr = ber->ber_buf;
    ber->ber_end = ber->ber_buf + bv->bv_len;
  }
  ((void)(sizeof(((((ber)->ber_opts.lbo_valid == 2)) ? 1 : 0))), __c_stmt_expr({ if ((ber)->ber_opts.lbo_valid == 2) { } else __assert_fail("LBER_VALID( ber )", "io.c", 334, __PRETTY_FUNCTION__); }));
}

c_fn void ber_init_w_nullc(BerElement * ber, int options) {
  ber_init2(ber, ((void *)0), options);
}

c_fn BerElement * ber_init(struct berval * bv) {
  BerElement * ber;
  ((void)(sizeof(((bv != ((void *)0)) ? 1 : 0))), __c_stmt_expr({ if (bv != ((void *)0)) { } else __assert_fail("bv != NULL", "io.c", 353, __PRETTY_FUNCTION__); }));
  if (bv == ((void *)0)) {
    return ((void *)0);
  }
  ber = ber_alloc_t(0);
  if (ber == ((void *)0)) {
    return ((void *)0);
  }
  if (bv->bv_len > 0) {
    if (bv->bv_val == ((void *)0) || ((ber_len_t)ber_write(ber, bv->bv_val, bv->bv_len, 0)) != bv->bv_len) {
      ber_free(ber, 1);
      return ((void *)0);
    }
  } else
    if (ber_realloc(ber, 0) != 0) {
      ber_free(ber, 1);
      return ((void *)0);
    }
  ber_reset(ber, 1);
  if (ber->ber_end != ((void *)0)) {
    *ber->ber_end = '\x00';
  }
  return ber;
}

c_fn int ber_flatten2(BerElement * ber, struct berval * bv, int alloc) {
  ((void)(sizeof(((bv != ((void *)0)) ? 1 : 0))), __c_stmt_expr({ if (bv != ((void *)0)) { } else __assert_fail("bv != NULL", "io.c", 401, __PRETTY_FUNCTION__); }));
  if (bv == ((void *)0)) {
    return -1;
  }
  if (ber == ((void *)0)) {
    bv->bv_val = ((void *)0);
    bv->bv_len = 0;
  } else
    if (ber->ber_sos_ptr != ((void *)0)) {
      return -1;
    } else {
      ber_len_t len = ((ber)->ber_ptr - (ber)->ber_buf);
      if (alloc) {
        bv->bv_val = (char *)ber_memalloc_x(len + 1, ber->ber_memctx);
        if (bv->bv_val == ((void *)0)) {
          return -1;
        }
        (memmove(((bv->bv_val)), ((ber->ber_buf)), ((len))));
        bv->bv_val[len] = '\x00';
      } else
        if (ber->ber_buf != ((void *)0)) {
          bv->bv_val = ber->ber_buf;
          bv->bv_val[len] = '\x00';
        } else {
          bv->bv_val = "";
        }
      bv->bv_len = len;
    }
  return 0;
}

c_fn int ber_flatten(BerElement * ber, struct berval * * bvPtr) {
  struct berval * bv;
  int rc;
  ((void)(sizeof(((bvPtr != ((void *)0)) ? 1 : 0))), __c_stmt_expr({ if (bvPtr != ((void *)0)) { } else __assert_fail("bvPtr != NULL", "io.c", 445, __PRETTY_FUNCTION__); }));
  if (bvPtr == ((void *)0)) {
    return -1;
  }
  bv = ber_memalloc_x((sizeof(struct berval)), ber ? ber->ber_memctx : ((void *)0));
  if (bv == ((void *)0)) {
    return -1;
  }
  rc = ber_flatten2(ber, bv, 1);
  if (rc == -1) {
    ber_memfree_x(bv, ber ? ber->ber_memctx : ((void *)0));
  } else {
    *bvPtr = bv;
  }
  return rc;
}

c_fn void ber_reset(BerElement * ber, int was_writing) {
  ((void)(sizeof(((ber != ((void *)0)) ? 1 : 0))), __c_stmt_expr({ if (ber != ((void *)0)) { } else __assert_fail("ber != NULL", "io.c", 467, __PRETTY_FUNCTION__); }));
  ((void)(sizeof(((((ber)->ber_opts.lbo_valid == 2)) ? 1 : 0))), __c_stmt_expr({ if ((ber)->ber_opts.lbo_valid == 2) { } else __assert_fail("LBER_VALID( ber )", "io.c", 468, __PRETTY_FUNCTION__); }));
  if (was_writing) {
    ber->ber_end = ber->ber_ptr;
    ber->ber_ptr = ber->ber_buf;
  } else {
    ber->ber_ptr = ber->ber_end;
  }
  ber->ber_rwptr = ((void *)0);
}

c_fn ber_tag_t ber_get_next(Sockbuf * sb, ber_len_t * len, BerElement * ber) {
  ((void)(sizeof(((sb != ((void *)0)) ? 1 : 0))), __c_stmt_expr({ if (sb != ((void *)0)) { } else __assert_fail("sb != NULL", "io.c", 495, __PRETTY_FUNCTION__); }));
  ((void)(sizeof(((len != ((void *)0)) ? 1 : 0))), __c_stmt_expr({ if (len != ((void *)0)) { } else __assert_fail("len != NULL", "io.c", 496, __PRETTY_FUNCTION__); }));
  ((void)(sizeof(((ber != ((void *)0)) ? 1 : 0))), __c_stmt_expr({ if (ber != ((void *)0)) { } else __assert_fail("ber != NULL", "io.c", 497, __PRETTY_FUNCTION__); }));
  ((void)(sizeof(((((sb)->sb_opts.lbo_valid == 3)) ? 1 : 0))), __c_stmt_expr({ if ((sb)->sb_opts.lbo_valid == 3) { } else __assert_fail("SOCKBUF_VALID( sb )", "io.c", 498, __PRETTY_FUNCTION__); }));
  ((void)(sizeof(((((ber)->ber_opts.lbo_valid == 2)) ? 1 : 0))), __c_stmt_expr({ if ((ber)->ber_opts.lbo_valid == 2) { } else __assert_fail("LBER_VALID( ber )", "io.c", 499, __PRETTY_FUNCTION__); }));
  if (ber->ber_opts.lbo_debug & 1) {
    ber_pvt_log_printf(1, ber->ber_opts.lbo_debug, "ber_get_next\x0a");
  }
  if (ber->ber_rwptr == ((void *)0)) {
    ((void)(sizeof(((ber->ber_buf == ((void *)0)) ? 1 : 0))), __c_stmt_expr({ if (ber->ber_buf == ((void *)0)) { } else __assert_fail("ber->ber_buf == NULL", "io.c", 528, __PRETTY_FUNCTION__); }));
    ber->ber_rwptr = (char *)&ber->ber_len - 1;
    ber->ber_ptr = ber->ber_rwptr;
    ber->ber_tag = 0;
  }
  while (ber->ber_rwptr > (char *)&ber->ber_tag && ber->ber_rwptr < (char *)&ber->ber_len + 4 * 2) {
    ber_slen_t sblen;
    char buf[7];
    ber_len_t tlen = 0;
    ((void)((*__errno_location()) = (0)));
    sblen = ((char *)&ber->ber_len + 4 * 2 - 1) - ber->ber_rwptr;
    if (sblen < 1)
      sblen = 1;
    sblen = ber_int_sb_read(sb, ber->ber_rwptr, sblen);
    if (sblen <= 0)
      return ((ber_tag_t)-1);
    ber->ber_rwptr += sblen;
    if (ber->ber_ptr == (char *)&ber->ber_len - 1) {
      ber_tag_t tag;
      unsigned char * p = (unsigned char *)ber->ber_ptr;
      tag = *p++;
      if ((tag & ((ber_tag_t)31U)) == ((ber_tag_t)31U)) {
        ber_len_t i;
        for (i = 1; (char *)p < ber->ber_rwptr; i++) {
          tag <<= 8;
          tag |= *p++;
          if (!(tag & ((ber_tag_t)128U)))
            break;
          if (i == (sizeof(ber_tag_t)) - 1) {
            ((void)((*__errno_location()) = (34)));
            return ((ber_tag_t)-1);
          }
        }
        if ((char *)p == ber->ber_rwptr) {
          ((void)((*__errno_location()) = (11)));
          return ((ber_tag_t)-1);
        }
      }
      ber->ber_tag = tag;
      ber->ber_ptr = (char *)p;
    }
    if (ber->ber_ptr == ber->ber_rwptr) {
      ((void)((*__errno_location()) = (11)));
      return ((ber_tag_t)-1);
    }
    if (*ber->ber_ptr & 128) {
      int i;
      unsigned char * p = (unsigned char *)ber->ber_ptr;
      int llen = *p++ & 127;
      if (llen > 4) {
        ((void)((*__errno_location()) = (34)));
        return ((ber_tag_t)-1);
      }
      if (ber->ber_rwptr - (char *)p < llen) {
        ((void)((*__errno_location()) = (11)));
        return ((ber_tag_t)-1);
      }
      for (i = 0; i < llen; i++) {
        tlen <<= 8;
        tlen |= *p++;
      }
      ber->ber_ptr = (char *)p;
    } else {
      tlen = *(unsigned char *)ber->ber_ptr++;
    }
    if (ber->ber_ptr < (char *)&ber->ber_usertag) {
      if (ber->ber_rwptr < (char *)&ber->ber_usertag) {
        sblen = ber->ber_rwptr - ber->ber_ptr;
      } else {
        sblen = (char *)&ber->ber_usertag - ber->ber_ptr;
      }
      (memmove(((buf)), ((ber->ber_ptr)), ((sblen))));
      ber->ber_ptr += sblen;
    } else {
      sblen = 0;
    }
    ber->ber_len = tlen;
    if (ber->ber_len == 0) {
      ((void)((*__errno_location()) = (34)));
      return ((ber_tag_t)-1);
    }
    if (sb->sb_max_incoming && ber->ber_len > sb->sb_max_incoming) {
      ber_pvt_log_printf(8, ber->ber_opts.lbo_debug, "ber_get_next: sockbuf_max_incoming exceeded (%ld > %ld)\x0a", ber->ber_len, sb->sb_max_incoming);
      ((void)((*__errno_location()) = (34)));
      return ((ber_tag_t)-1);
    }
    if (ber->ber_buf == ((void *)0)) {
      ber_len_t l = ber->ber_rwptr - ber->ber_ptr;
      if (ber->ber_len < sblen + l) {
        ((void)((*__errno_location()) = (34)));
        return ((ber_tag_t)-1);
      }
      ber->ber_buf = (char *)ber_memalloc_x(ber->ber_len + 1, ber->ber_memctx);
      if (ber->ber_buf == ((void *)0)) {
        return ((ber_tag_t)-1);
      }
      ber->ber_end = ber->ber_buf + ber->ber_len;
      if (sblen) {
        (memmove(((ber->ber_buf)), ((buf)), ((sblen))));
      }
      if (l > 0) {
        (memmove(((ber->ber_buf + sblen)), ((ber->ber_ptr)), ((l))));
        sblen += l;
      }
      *ber->ber_end = '\x00';
      ber->ber_ptr = ber->ber_buf;
      ber->ber_usertag = 0;
      if ((ber_len_t)sblen == ber->ber_len) {
        goto done;
      }
      ber->ber_rwptr = ber->ber_buf + sblen;
    }
  }
  if ((ber->ber_rwptr >= ber->ber_buf) && (ber->ber_rwptr < ber->ber_end)) {
    ber_slen_t res;
    ber_slen_t to_go;
    to_go = ber->ber_end - ber->ber_rwptr;
    if (to_go < 0)
      return ((ber_tag_t)-1);
    ((void)((*__errno_location()) = (0)));
    res = ber_int_sb_read(sb, ber->ber_rwptr, to_go);
    if (res <= 0)
      return ((ber_tag_t)-1);
    ber->ber_rwptr += res;
    if (res < to_go) {
      ((void)((*__errno_location()) = (11)));
      return ((ber_tag_t)-1);
    }
    done:
    ber->ber_rwptr = ((void *)0);
    *len = ber->ber_len;
    if (ber->ber_opts.lbo_debug) {
      ber_pvt_log_printf(1, ber->ber_opts.lbo_debug, "ber_get_next: tag 0x%lx len %ld contents:\x0a", ber->ber_tag, ber->ber_len);
      ber_log_dump(16, ber->ber_opts.lbo_debug, ber, 1);
    }
    return (ber->ber_tag);
  }
  return ((ber_tag_t)-1);
}

c_fn char * ber_start(BerElement * ber) {
  return ber->ber_buf;
}

c_fn int ber_len(BerElement * ber) {
  return (ber->ber_end - ber->ber_buf);
}

c_fn int ber_ptrlen(BerElement * ber) {
  return (ber->ber_ptr - ber->ber_buf);
}

c_fn void ber_rewind(BerElement * ber) {
  ber->ber_rwptr = ((void *)0);
  ber->ber_sos_ptr = ((void *)0);
  ber->ber_end = ber->ber_ptr;
  ber->ber_ptr = ber->ber_buf;
}

c_fn int ber_remaining(BerElement * ber) {
  return ((ber)->ber_end - (ber)->ber_ptr);
}

c_tu_end sourceTU

end OpenLDAP.Liblber.Io
