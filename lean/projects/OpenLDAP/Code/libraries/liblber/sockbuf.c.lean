import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenLDAP.Liblber.Sockbuf

open C99

c_tu_begin sourceTU "libraries/liblber/sockbuf.c"


c_typedef unsigned long size_t;

c_typedef long __ssize_t;

c_pp "extern void __assert_fail(const char *, const char *, unsigned int, const char *) __attribute__((nothrow, cold, noreturn));"
c_proto extern void __assert_fail(const char * __assertion, const char * __file, unsigned int __line, const char * __function);

c_typedef __ssize_t ssize_t;

c_pp "extern int * __errno_location(void) __attribute__((nothrow, const));"
c_proto extern int * __errno_location(void);

c_enum { SHUT_RD = 0, SHUT_WR, SHUT_RDWR };

c_pp "extern int shutdown(int, int) __attribute__((nothrow));"
c_proto extern int shutdown(int __fd, int __how);

c_pp "extern void * memmove(void *, const void *, size_t) __attribute__((nothrow, nonnull(1, 2)));"
c_proto extern void * memmove(void * __dest, const void * __src, size_t __n);

c_pp "extern void * memset(void *, int, size_t) __attribute__((nothrow, nonnull(1)));"
c_proto extern void * memset(void * __s, int __c, size_t __n);

c_pp "extern char * strcpy(char *restrict, const char *restrict) __attribute__((nothrow, nonnull(1, 2)));"
c_proto extern char * strcpy(char * __dest, const char * __src);

c_pp "extern unsigned long strlen(const char *) __attribute__((nothrow, pure, nonnull(1)));"
c_proto extern unsigned long strlen(const char * __s);

c_pp "extern int strerror_r(int, char *, size_t) __asm__(\"__xpg_strerror_r\") __attribute__((nothrow, nonnull(2)));"
c_proto extern int strerror_r(int __errnum, char * __buf, size_t __buflen);

c_proto extern int close(int __fd);

c_proto extern ssize_t read(int __fd, void * __buf, size_t __nbytes);

c_proto extern ssize_t write(int __fd, const void * __buf, size_t __n);

c_proto extern int fcntl(int __fd, int __cmd, ...);

c_typedef int ber_socket_t;

c_typedef unsigned long ber_len_t;

c_typedef long ber_slen_t;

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

c_proto extern Sockbuf * ber_sockbuf_alloc(void);

c_proto extern void ber_sockbuf_free(Sockbuf * sb);

c_proto extern int ber_sockbuf_add_io(Sockbuf * sb, Sockbuf_IO * sbio, int layer, void * arg);

c_proto extern int ber_sockbuf_remove_io(Sockbuf * sb, Sockbuf_IO * sbio, int layer);

c_proto extern int ber_sockbuf_ctrl(Sockbuf * sb, int opt, void * arg);

c_global extern Sockbuf_IO ber_sockbuf_io_tcp;

c_global extern Sockbuf_IO ber_sockbuf_io_readahead;

c_global extern Sockbuf_IO ber_sockbuf_io_fd;

c_global extern Sockbuf_IO ber_sockbuf_io_debug;

c_proto extern void * ber_memalloc(ber_len_t s);

c_proto extern void * ber_memrealloc(void * p, ber_len_t s);

c_proto extern void * ber_memcalloc(ber_len_t n, ber_len_t s);

c_proto extern void ber_memfree(void * p);

c_struct sockbuf_buf {
  ber_len_t buf_size;
  ber_len_t buf_ptr;
  ber_len_t buf_end;
  char * buf_base;
};

c_typedef struct sockbuf_buf Sockbuf_Buf;

c_proto extern int ber_pvt_log_printf(int errlvl, int loglvl, const char * fmt, ...);

c_proto extern ber_slen_t ber_pvt_sb_do_write(Sockbuf_IO_Desc * sbiod, Sockbuf_Buf * buf_out);

c_proto extern void ber_pvt_sb_buf_init(Sockbuf_Buf * buf);

c_proto extern void ber_pvt_sb_buf_destroy(Sockbuf_Buf * buf);

c_proto extern int ber_pvt_sb_grow_buffer(Sockbuf_Buf * buf, ber_len_t minsize);

c_proto extern ber_len_t ber_pvt_sb_copy_out(Sockbuf_Buf * sbb, char * buf, ber_len_t len);

c_proto extern int ber_pvt_socket_set_nonblock(ber_socket_t sd, int nb);

c_struct lber_options {
  short lbo_valid;
  unsigned short lbo_options;
  int lbo_debug;
};

c_global extern struct lber_options ber_int_options;

c_struct sockbuf {
  struct lber_options sb_opts;
  Sockbuf_IO_Desc * sb_iod;
  ber_socket_t sb_fd;
  ber_len_t sb_max_incoming;
  unsigned int sb_trans_needs_read : 1;
  unsigned int sb_trans_needs_write : 1;
};

c_proto extern int ber_log_bprint(int errlvl, int loglvl, const char * data, ber_len_t len);

c_proto extern int ber_int_sb_init(Sockbuf * sb);

c_proto extern int ber_int_sb_close(Sockbuf * sb);

c_proto extern int ber_int_sb_destroy(Sockbuf * sb);

c_proto extern ber_slen_t ber_int_sb_read(Sockbuf * sb, void * buf, ber_len_t len);

c_proto extern ber_slen_t ber_int_sb_write(Sockbuf * sb, void * buf, ber_len_t len);

c_fn Sockbuf * ber_sockbuf_alloc(void) {
  Sockbuf * sb;
  sb = ber_memcalloc((1), ((sizeof(Sockbuf))));
  if (sb == ((void *)0))
    return ((void *)0);
  ber_int_sb_init(sb);
  return sb;
}

c_fn void ber_sockbuf_free(Sockbuf * sb) {
  ((void)(sizeof(((sb != ((void *)0)) ? 1 : 0))), __c_stmt_expr({ if (sb != ((void *)0)) { } else __assert_fail("sb != NULL", "sockbuf.c", 71, __PRETTY_FUNCTION__); }));
  ((void)(sizeof(((((sb)->sb_opts.lbo_valid == 3)) ? 1 : 0))), __c_stmt_expr({ if ((sb)->sb_opts.lbo_valid == 3) { } else __assert_fail("SOCKBUF_VALID( sb )", "sockbuf.c", 72, __PRETTY_FUNCTION__); }));
  ber_int_sb_close(sb);
  ber_int_sb_destroy(sb);
  ber_memfree((sb));
}

c_fn int ber_sockbuf_ctrl(Sockbuf * sb, int opt, void * arg) {
  Sockbuf_IO_Desc * p;
  int ret = 0;
  ((void)(sizeof(((sb != ((void *)0)) ? 1 : 0))), __c_stmt_expr({ if (sb != ((void *)0)) { } else __assert_fail("sb != NULL", "sockbuf.c", 88, __PRETTY_FUNCTION__); }));
  ((void)(sizeof(((((sb)->sb_opts.lbo_valid == 3)) ? 1 : 0))), __c_stmt_expr({ if ((sb)->sb_opts.lbo_valid == 3) { } else __assert_fail("SOCKBUF_VALID( sb )", "sockbuf.c", 89, __PRETTY_FUNCTION__); }));
  switch (opt) {
  case 3:
    p = sb->sb_iod;
  while (p && p->sbiod_io != (Sockbuf_IO *)arg) {
    p = p->sbiod_next;
  }
  if (p) {
    ret = 1;
  }
  break;
  case 1:
    if (arg != ((void *)0)) {
      *((ber_socket_t *)arg) = sb->sb_fd;
    }
  ret = (sb->sb_fd == (-1) ? -1 : 1);
  break;
  case 2:
    sb->sb_fd = *((ber_socket_t *)arg);
  ret = 1;
  break;
  case 4:
    ret = ber_pvt_socket_set_nonblock(sb->sb_fd, arg != ((void *)0)) ? -1 : 1;
  break;
  case 10:
    {
      char buf[4096];
      do {
        ret = ber_int_sb_read(sb, buf, (sizeof((buf))));
      } while (ret == (sizeof((buf))));
      ret = 1;
    }
  break;
  case 11:
    ret = (sb->sb_trans_needs_read ? 1 : 0);
  break;
  case 12:
    ret = (sb->sb_trans_needs_write ? 1 : 0);
  break;
  case 13:
    if (arg != ((void *)0)) {
      *((ber_len_t *)arg) = sb->sb_max_incoming;
    }
  ret = 1;
  break;
  case 14:
    sb->sb_max_incoming = *((ber_len_t *)arg);
  ret = 1;
  break;
  case 15:
    break;
  default:
    if (sb->sb_iod == ((void *)0) || sb->sb_iod->sbiod_io->sbi_ctrl == ((void *)0)) {
      return -1;
    }
    ret = sb->sb_iod->sbiod_io->sbi_ctrl(sb->sb_iod, opt, arg);
  break;
  }
  return ret;
}

c_fn int ber_sockbuf_add_io(Sockbuf * sb, Sockbuf_IO * sbio, int layer, void * arg) {
  Sockbuf_IO_Desc * d;
  Sockbuf_IO_Desc * p;
  Sockbuf_IO_Desc * * q;
  ((void)(sizeof(((sb != ((void *)0)) ? 1 : 0))), __c_stmt_expr({ if (sb != ((void *)0)) { } else __assert_fail("sb != NULL", "sockbuf.c", 183, __PRETTY_FUNCTION__); }));
  ((void)(sizeof(((((sb)->sb_opts.lbo_valid == 3)) ? 1 : 0))), __c_stmt_expr({ if ((sb)->sb_opts.lbo_valid == 3) { } else __assert_fail("SOCKBUF_VALID( sb )", "sockbuf.c", 184, __PRETTY_FUNCTION__); }));
  if (sbio == ((void *)0)) {
    return -1;
  }
  q = &sb->sb_iod;
  p = *q;
  while (p && p->sbiod_level > layer) {
    q = &p->sbiod_next;
    p = *q;
  }
  d = ber_memalloc(((sizeof((*d)))));
  if (d == ((void *)0)) {
    return -1;
  }
  d->sbiod_level = layer;
  d->sbiod_sb = sb;
  d->sbiod_io = sbio;
  memset(&d->sbiod_pvt, '\x00', (sizeof((d->sbiod_pvt))));
  d->sbiod_next = p;
  *q = d;
  if (sbio->sbi_setup != ((void *)0) && (sbio->sbi_setup(d, arg) < 0)) {
    *q = p;
    ber_memfree((d));
    return -1;
  }
  return 0;
}

c_fn int ber_sockbuf_remove_io(Sockbuf * sb, Sockbuf_IO * sbio, int layer) {
  Sockbuf_IO_Desc * p;
  Sockbuf_IO_Desc * * q;
  ((void)(sizeof(((sb != ((void *)0)) ? 1 : 0))), __c_stmt_expr({ if (sb != ((void *)0)) { } else __assert_fail("sb != NULL", "sockbuf.c", 223, __PRETTY_FUNCTION__); }));
  ((void)(sizeof(((((sb)->sb_opts.lbo_valid == 3)) ? 1 : 0))), __c_stmt_expr({ if ((sb)->sb_opts.lbo_valid == 3) { } else __assert_fail("SOCKBUF_VALID( sb )", "sockbuf.c", 224, __PRETTY_FUNCTION__); }));
  if (sb->sb_iod == ((void *)0)) {
    return -1;
  }
  q = &sb->sb_iod;
  while (*q != ((void *)0)) {
    p = *q;
    if (layer == p->sbiod_level && p->sbiod_io == sbio) {
      if (p->sbiod_io->sbi_remove != ((void *)0) && p->sbiod_io->sbi_remove(p) < 0) {
        return -1;
      }
      *q = p->sbiod_next;
      ber_memfree((p));
      break;
    }
    q = &p->sbiod_next;
  }
  return 0;
}

c_fn void ber_pvt_sb_buf_init(Sockbuf_Buf * buf) {
  buf->buf_base = ((void *)0);
  buf->buf_ptr = 0;
  buf->buf_end = 0;
  buf->buf_size = 0;
}

c_fn void ber_pvt_sb_buf_destroy(Sockbuf_Buf * buf) {
  ((void)(sizeof(((buf != ((void *)0)) ? 1 : 0))), __c_stmt_expr({ if (buf != ((void *)0)) { } else __assert_fail("buf != NULL", "sockbuf.c", 261, __PRETTY_FUNCTION__); }));
  if (buf->buf_base) {
    ber_memfree((buf->buf_base));
  }
  ber_pvt_sb_buf_init(buf);
}

c_fn int ber_pvt_sb_grow_buffer(Sockbuf_Buf * buf, ber_len_t minsize) {
  ber_len_t pw;
  char * p;
  ((void)(sizeof(((buf != ((void *)0)) ? 1 : 0))), __c_stmt_expr({ if (buf != ((void *)0)) { } else __assert_fail("buf != NULL", "sockbuf.c", 275, __PRETTY_FUNCTION__); }));
  for (pw = 4096; pw < minsize; pw <<= 1) {
    if (pw > (65536 * 256))
      return -1;
  }
  if (buf->buf_size < pw) {
    p = ber_memrealloc((buf->buf_base), (pw));
    if (p == ((void *)0))
      return -1;
    buf->buf_base = p;
    buf->buf_size = pw;
  }
  return 0;
}

c_fn ber_len_t ber_pvt_sb_copy_out(Sockbuf_Buf * sbb, char * buf, ber_len_t len) {
  ber_len_t max;
  ((void)(sizeof(((buf != ((void *)0)) ? 1 : 0))), __c_stmt_expr({ if (buf != ((void *)0)) { } else __assert_fail("buf != NULL", "sockbuf.c", 295, __PRETTY_FUNCTION__); }));
  ((void)(sizeof(((sbb != ((void *)0)) ? 1 : 0))), __c_stmt_expr({ if (sbb != ((void *)0)) { } else __assert_fail("sbb != NULL", "sockbuf.c", 296, __PRETTY_FUNCTION__); }));
  max = sbb->buf_end - sbb->buf_ptr;
  max = (max < len) ? max : len;
  if (max) {
    (memmove(((buf)), ((sbb->buf_base + sbb->buf_ptr)), ((max))));
    sbb->buf_ptr += max;
    if (sbb->buf_ptr >= sbb->buf_end) {
      sbb->buf_ptr = sbb->buf_end = 0;
    }
  }
  return max;
}

c_fn ber_slen_t ber_pvt_sb_do_write(Sockbuf_IO_Desc * sbiod, Sockbuf_Buf * buf_out) {
  ber_len_t to_go;
  ber_slen_t ret;
  ((void)(sizeof(((sbiod != ((void *)0)) ? 1 : 0))), __c_stmt_expr({ if (sbiod != ((void *)0)) { } else __assert_fail("sbiod != NULL", "sockbuf.c", 319, __PRETTY_FUNCTION__); }));
  ((void)(sizeof(((((sbiod->sbiod_sb)->sb_opts.lbo_valid == 3)) ? 1 : 0))), __c_stmt_expr({ if ((sbiod->sbiod_sb)->sb_opts.lbo_valid == 3) { } else __assert_fail("SOCKBUF_VALID( sbiod->sbiod_sb )", "sockbuf.c", 320, __PRETTY_FUNCTION__); }));
  to_go = buf_out->buf_end - buf_out->buf_ptr;
  ((void)(sizeof(((to_go > 0) ? 1 : 0))), __c_stmt_expr({ if (to_go > 0) { } else __assert_fail("to_go > 0", "sockbuf.c", 323, __PRETTY_FUNCTION__); }));
  for (; ; ) {
    ret = ((sbiod)->sbiod_next->sbiod_io->sbi_write((sbiod)->sbiod_next, buf_out->buf_base + buf_out->buf_ptr, to_go));
    if ((ret < 0) && ((*__errno_location()) == 4))
      continue;
    break;
  }
  if (ret <= 0)
    return ret;
  buf_out->buf_ptr += ret;
  if (buf_out->buf_ptr == buf_out->buf_end) {
    buf_out->buf_end = buf_out->buf_ptr = 0;
  }
  return ret;
}

c_fn int ber_pvt_socket_set_nonblock(ber_socket_t sd, int nb) {
  int flags = fcntl(sd, 3);
  if (nb) {
    flags |= 2048;
  } else {
    flags &= ~2048;
  }
  return fcntl(sd, 4, flags);
}

c_fn int ber_int_sb_init(Sockbuf * sb) {
  ((void)(sizeof(((sb != ((void *)0)) ? 1 : 0))), __c_stmt_expr({ if (sb != ((void *)0)) { } else __assert_fail("sb != NULL", "sockbuf.c", 365, __PRETTY_FUNCTION__); }));
  sb->sb_opts.lbo_valid = 3;
  sb->sb_opts.lbo_options = 0;
  sb->sb_opts.lbo_debug = ber_int_options.lbo_debug;
  sb->sb_fd = (-1);
  sb->sb_iod = ((void *)0);
  sb->sb_trans_needs_read = 0;
  sb->sb_trans_needs_write = 0;
  ((void)(sizeof(((((sb)->sb_opts.lbo_valid == 3)) ? 1 : 0))), __c_stmt_expr({ if ((sb)->sb_opts.lbo_valid == 3) { } else __assert_fail("SOCKBUF_VALID( sb )", "sockbuf.c", 375, __PRETTY_FUNCTION__); }));
  return 0;
}

c_fn int ber_int_sb_close(Sockbuf * sb) {
  Sockbuf_IO_Desc * p;
  ((void)(sizeof(((sb != ((void *)0)) ? 1 : 0))), __c_stmt_expr({ if (sb != ((void *)0)) { } else __assert_fail("sb != NULL", "sockbuf.c", 384, __PRETTY_FUNCTION__); }));
  p = sb->sb_iod;
  while (p) {
    if (p->sbiod_io->sbi_close && p->sbiod_io->sbi_close(p) < 0) {
      return -1;
    }
    p = p->sbiod_next;
  }
  sb->sb_fd = (-1);
  return 0;
}

c_fn int ber_int_sb_destroy(Sockbuf * sb) {
  Sockbuf_IO_Desc * p;
  ((void)(sizeof(((sb != ((void *)0)) ? 1 : 0))), __c_stmt_expr({ if (sb != ((void *)0)) { } else __assert_fail("sb != NULL", "sockbuf.c", 404, __PRETTY_FUNCTION__); }));
  ((void)(sizeof(((((sb)->sb_opts.lbo_valid == 3)) ? 1 : 0))), __c_stmt_expr({ if ((sb)->sb_opts.lbo_valid == 3) { } else __assert_fail("SOCKBUF_VALID( sb )", "sockbuf.c", 405, __PRETTY_FUNCTION__); }));
  while (sb->sb_iod) {
    p = sb->sb_iod->sbiod_next;
    ber_sockbuf_remove_io(sb, sb->sb_iod->sbiod_io, sb->sb_iod->sbiod_level);
    sb->sb_iod = p;
  }
  return ber_int_sb_init(sb);
}

c_fn ber_slen_t ber_int_sb_read(Sockbuf * sb, void * buf, ber_len_t len) {
  ber_slen_t ret;
  ((void)(sizeof(((buf != ((void *)0)) ? 1 : 0))), __c_stmt_expr({ if (buf != ((void *)0)) { } else __assert_fail("buf != NULL", "sockbuf.c", 422, __PRETTY_FUNCTION__); }));
  ((void)(sizeof(((sb != ((void *)0)) ? 1 : 0))), __c_stmt_expr({ if (sb != ((void *)0)) { } else __assert_fail("sb != NULL", "sockbuf.c", 423, __PRETTY_FUNCTION__); }));
  ((void)(sizeof(((sb->sb_iod != ((void *)0)) ? 1 : 0))), __c_stmt_expr({ if (sb->sb_iod != ((void *)0)) { } else __assert_fail("sb->sb_iod != NULL", "sockbuf.c", 424, __PRETTY_FUNCTION__); }));
  ((void)(sizeof(((((sb)->sb_opts.lbo_valid == 3)) ? 1 : 0))), __c_stmt_expr({ if ((sb)->sb_opts.lbo_valid == 3) { } else __assert_fail("SOCKBUF_VALID( sb )", "sockbuf.c", 425, __PRETTY_FUNCTION__); }));
  for (; ; ) {
    ret = sb->sb_iod->sbiod_io->sbi_read(sb->sb_iod, buf, len);
    if ((ret < 0) && ((*__errno_location()) == 4))
      continue;
    break;
  }
  return ret;
}

c_fn ber_slen_t ber_int_sb_write(Sockbuf * sb, void * buf, ber_len_t len) {
  ber_slen_t ret;
  ((void)(sizeof(((buf != ((void *)0)) ? 1 : 0))), __c_stmt_expr({ if (buf != ((void *)0)) { } else __assert_fail("buf != NULL", "sockbuf.c", 444, __PRETTY_FUNCTION__); }));
  ((void)(sizeof(((sb != ((void *)0)) ? 1 : 0))), __c_stmt_expr({ if (sb != ((void *)0)) { } else __assert_fail("sb != NULL", "sockbuf.c", 445, __PRETTY_FUNCTION__); }));
  ((void)(sizeof(((sb->sb_iod != ((void *)0)) ? 1 : 0))), __c_stmt_expr({ if (sb->sb_iod != ((void *)0)) { } else __assert_fail("sb->sb_iod != NULL", "sockbuf.c", 446, __PRETTY_FUNCTION__); }));
  ((void)(sizeof(((((sb)->sb_opts.lbo_valid == 3)) ? 1 : 0))), __c_stmt_expr({ if ((sb)->sb_opts.lbo_valid == 3) { } else __assert_fail("SOCKBUF_VALID( sb )", "sockbuf.c", 447, __PRETTY_FUNCTION__); }));
  for (; ; ) {
    ret = sb->sb_iod->sbiod_io->sbi_write(sb->sb_iod, buf, len);
    if ((ret < 0) && ((*__errno_location()) == 4))
      continue;
    break;
  }
  return ret;
}

c_fn static ber_slen_t sb_stream_read(Sockbuf_IO_Desc * sbiod, void * buf, ber_len_t len) {
  ((void)(sizeof(((sbiod != ((void *)0)) ? 1 : 0))), __c_stmt_expr({ if (sbiod != ((void *)0)) { } else __assert_fail("sbiod != NULL", "sockbuf.c", 468, __PRETTY_FUNCTION__); }));
  ((void)(sizeof(((((sbiod->sbiod_sb)->sb_opts.lbo_valid == 3)) ? 1 : 0))), __c_stmt_expr({ if ((sbiod->sbiod_sb)->sb_opts.lbo_valid == 3) { } else __assert_fail("SOCKBUF_VALID( sbiod->sbiod_sb )", "sockbuf.c", 469, __PRETTY_FUNCTION__); }));
  return read(sbiod->sbiod_sb->sb_fd, buf, len);
}

c_fn static ber_slen_t sb_stream_write(Sockbuf_IO_Desc * sbiod, void * buf, ber_len_t len) {
  ((void)(sizeof(((sbiod != ((void *)0)) ? 1 : 0))), __c_stmt_expr({ if (sbiod != ((void *)0)) { } else __assert_fail("sbiod != NULL", "sockbuf.c", 505, __PRETTY_FUNCTION__); }));
  ((void)(sizeof(((((sbiod->sbiod_sb)->sb_opts.lbo_valid == 3)) ? 1 : 0))), __c_stmt_expr({ if ((sbiod->sbiod_sb)->sb_opts.lbo_valid == 3) { } else __assert_fail("SOCKBUF_VALID( sbiod->sbiod_sb )", "sockbuf.c", 506, __PRETTY_FUNCTION__); }));
  return write(sbiod->sbiod_sb->sb_fd, buf, len);
}

c_fn static int sb_stream_close(Sockbuf_IO_Desc * sbiod) {
  ((void)(sizeof(((sbiod != ((void *)0)) ? 1 : 0))), __c_stmt_expr({ if (sbiod != ((void *)0)) { } else __assert_fail("sbiod != NULL", "sockbuf.c", 547, __PRETTY_FUNCTION__); }));
  ((void)(sizeof(((((sbiod->sbiod_sb)->sb_opts.lbo_valid == 3)) ? 1 : 0))), __c_stmt_expr({ if ((sbiod->sbiod_sb)->sb_opts.lbo_valid == 3) { } else __assert_fail("SOCKBUF_VALID( sbiod->sbiod_sb )", "sockbuf.c", 548, __PRETTY_FUNCTION__); }));
  if (sbiod->sbiod_sb->sb_fd != (-1))
    (shutdown(sbiod->sbiod_sb->sb_fd, SHUT_RDWR), close(sbiod->sbiod_sb->sb_fd));
  return 0;
}

c_fn static int sb_stream_setup(Sockbuf_IO_Desc * sbiod, void * arg) {
  ((void)(sizeof(((sbiod != ((void *)0)) ? 1 : 0))), __c_stmt_expr({ if (sbiod != ((void *)0)) { } else __assert_fail("sbiod != NULL", "sockbuf.c", 557, __PRETTY_FUNCTION__); }));
  if (arg != ((void *)0)) {
    sbiod->sbiod_sb->sb_fd = *((int *)arg);
  }
  return 0;
}

c_fn static int sb_stream_ctrl(Sockbuf_IO_Desc * sbiod, int opt, void * arg) {
  return 0;
}

c_global Sockbuf_IO ber_sockbuf_io_tcp = { sb_stream_setup, ((void *)0), sb_stream_ctrl, sb_stream_read, sb_stream_write, sb_stream_close };

c_fn static int sb_rdahead_setup(Sockbuf_IO_Desc * sbiod, void * arg) {
  Sockbuf_Buf * p;
  ber_len_t sz;
  ((void)(sizeof(((sbiod != ((void *)0)) ? 1 : 0))), __c_stmt_expr({ if (sbiod != ((void *)0)) { } else __assert_fail("sbiod != NULL", "sockbuf.c", 591, __PRETTY_FUNCTION__); }));
  if (arg == ((void *)0)) {
    sz = 16384;
  } else
    if (*((int *)arg) <= 0) {
      return -1;
    } else {
      sz = (ber_len_t)*((int *)arg);
    }
  p = ber_memalloc(((sizeof((*p)))));
  if (p == ((void *)0))
    return -1;
  ber_pvt_sb_buf_init(p);
  if (ber_pvt_sb_grow_buffer(p, sz) != 0) {
    ber_pvt_sb_buf_destroy(p);
    ber_memfree((p));
    return -1;
  }
  sbiod->sbiod_pvt = p;
  return 0;
}

c_fn static int sb_rdahead_remove(Sockbuf_IO_Desc * sbiod) {
  Sockbuf_Buf * p;
  ((void)(sizeof(((sbiod != ((void *)0)) ? 1 : 0))), __c_stmt_expr({ if (sbiod != ((void *)0)) { } else __assert_fail("sbiod != NULL", "sockbuf.c", 621, __PRETTY_FUNCTION__); }));
  p = (Sockbuf_Buf *)sbiod->sbiod_pvt;
  if (p->buf_ptr != p->buf_end)
    return -1;
  ber_pvt_sb_buf_destroy((Sockbuf_Buf *)(sbiod->sbiod_pvt));
  ber_memfree((sbiod->sbiod_pvt));
  sbiod->sbiod_pvt = ((void *)0);
  return 0;
}

c_fn static ber_slen_t sb_rdahead_read(Sockbuf_IO_Desc * sbiod, void * buf, ber_len_t len) {
  Sockbuf_Buf * p;
  ber_slen_t bufptr = 0;
  ber_slen_t ret;
  ber_slen_t max;
  ((void)(sizeof(((sbiod != ((void *)0)) ? 1 : 0))), __c_stmt_expr({ if (sbiod != ((void *)0)) { } else __assert_fail("sbiod != NULL", "sockbuf.c", 640, __PRETTY_FUNCTION__); }));
  ((void)(sizeof(((((sbiod->sbiod_sb)->sb_opts.lbo_valid == 3)) ? 1 : 0))), __c_stmt_expr({ if ((sbiod->sbiod_sb)->sb_opts.lbo_valid == 3) { } else __assert_fail("SOCKBUF_VALID( sbiod->sbiod_sb )", "sockbuf.c", 641, __PRETTY_FUNCTION__); }));
  ((void)(sizeof(((sbiod->sbiod_next != ((void *)0)) ? 1 : 0))), __c_stmt_expr({ if (sbiod->sbiod_next != ((void *)0)) { } else __assert_fail("sbiod->sbiod_next != NULL", "sockbuf.c", 642, __PRETTY_FUNCTION__); }));
  p = (Sockbuf_Buf *)sbiod->sbiod_pvt;
  ((void)(sizeof(((p->buf_size > 0) ? 1 : 0))), __c_stmt_expr({ if (p->buf_size > 0) { } else __assert_fail("p->buf_size > 0", "sockbuf.c", 646, __PRETTY_FUNCTION__); }));
  ret = ber_pvt_sb_copy_out(p, buf, len);
  bufptr += ret;
  len -= ret;
  if (len == 0)
    return bufptr;
  max = p->buf_size - p->buf_end;
  ret = 0;
  while (max > 0) {
    ret = ((sbiod)->sbiod_next->sbiod_io->sbi_read((sbiod)->sbiod_next, p->buf_base + p->buf_end, max));
    if ((ret < 0) && ((*__errno_location()) == 4))
      continue;
    break;
  }
  if (ret < 0) {
    return (bufptr ? bufptr : ret);
  }
  p->buf_end += ret;
  bufptr += ber_pvt_sb_copy_out(p, (char *)buf + bufptr, len);
  return bufptr;
}

c_fn static ber_slen_t sb_rdahead_write(Sockbuf_IO_Desc * sbiod, void * buf, ber_len_t len) {
  ((void)(sizeof(((sbiod != ((void *)0)) ? 1 : 0))), __c_stmt_expr({ if (sbiod != ((void *)0)) { } else __assert_fail("sbiod != NULL", "sockbuf.c", 678, __PRETTY_FUNCTION__); }));
  ((void)(sizeof(((sbiod->sbiod_next != ((void *)0)) ? 1 : 0))), __c_stmt_expr({ if (sbiod->sbiod_next != ((void *)0)) { } else __assert_fail("sbiod->sbiod_next != NULL", "sockbuf.c", 679, __PRETTY_FUNCTION__); }));
  return ((sbiod)->sbiod_next->sbiod_io->sbi_write((sbiod)->sbiod_next, buf, len));
}

c_fn static int sb_rdahead_close(Sockbuf_IO_Desc * sbiod) {
  ((void)(sizeof(((sbiod != ((void *)0)) ? 1 : 0))), __c_stmt_expr({ if (sbiod != ((void *)0)) { } else __assert_fail("sbiod != NULL", "sockbuf.c", 687, __PRETTY_FUNCTION__); }));
  ber_pvt_sb_buf_destroy((Sockbuf_Buf *)sbiod->sbiod_pvt);
  return 0;
}

c_fn static int sb_rdahead_ctrl(Sockbuf_IO_Desc * sbiod, int opt, void * arg) {
  Sockbuf_Buf * p;
  p = (Sockbuf_Buf *)sbiod->sbiod_pvt;
  if (opt == 8) {
    if (p->buf_ptr != p->buf_end) {
      return 1;
    }
  } else
    if (opt == 9) {
      int sz;
      if (arg == ((void *)0)) {
        return -1;
      }
      sz = *((int *)arg);
      if (sz <= 0) {
        return -1;
      }
      if (p->buf_size >= (ber_len_t)sz) {
        return 0;
      }
      return (ber_pvt_sb_grow_buffer(p, (ber_len_t)sz) ? -1 : 1);
    }
  return ((sbiod)->sbiod_next ? ((sbiod)->sbiod_next->sbiod_io->sbi_ctrl((sbiod)->sbiod_next, opt, arg)) : 0);
}

c_global Sockbuf_IO ber_sockbuf_io_readahead = { sb_rdahead_setup, sb_rdahead_remove, sb_rdahead_ctrl, sb_rdahead_read, sb_rdahead_write, sb_rdahead_close };

c_fn static ber_slen_t sb_fd_read(Sockbuf_IO_Desc * sbiod, void * buf, ber_len_t len) {
  ((void)(sizeof(((sbiod != ((void *)0)) ? 1 : 0))), __c_stmt_expr({ if (sbiod != ((void *)0)) { } else __assert_fail("sbiod != NULL", "sockbuf.c", 741, __PRETTY_FUNCTION__); }));
  ((void)(sizeof(((((sbiod->sbiod_sb)->sb_opts.lbo_valid == 3)) ? 1 : 0))), __c_stmt_expr({ if ((sbiod->sbiod_sb)->sb_opts.lbo_valid == 3) { } else __assert_fail("SOCKBUF_VALID( sbiod->sbiod_sb )", "sockbuf.c", 742, __PRETTY_FUNCTION__); }));
  return read(sbiod->sbiod_sb->sb_fd, buf, len);
}

c_fn static ber_slen_t sb_fd_write(Sockbuf_IO_Desc * sbiod, void * buf, ber_len_t len) {
  ((void)(sizeof(((sbiod != ((void *)0)) ? 1 : 0))), __c_stmt_expr({ if (sbiod != ((void *)0)) { } else __assert_fail("sbiod != NULL", "sockbuf.c", 768, __PRETTY_FUNCTION__); }));
  ((void)(sizeof(((((sbiod->sbiod_sb)->sb_opts.lbo_valid == 3)) ? 1 : 0))), __c_stmt_expr({ if ((sbiod->sbiod_sb)->sb_opts.lbo_valid == 3) { } else __assert_fail("SOCKBUF_VALID( sbiod->sbiod_sb )", "sockbuf.c", 769, __PRETTY_FUNCTION__); }));
  return write(sbiod->sbiod_sb->sb_fd, buf, len);
}

c_fn static int sb_fd_close(Sockbuf_IO_Desc * sbiod) {
  ((void)(sizeof(((sbiod != ((void *)0)) ? 1 : 0))), __c_stmt_expr({ if (sbiod != ((void *)0)) { } else __assert_fail("sbiod != NULL", "sockbuf.c", 777, __PRETTY_FUNCTION__); }));
  ((void)(sizeof(((((sbiod->sbiod_sb)->sb_opts.lbo_valid == 3)) ? 1 : 0))), __c_stmt_expr({ if ((sbiod->sbiod_sb)->sb_opts.lbo_valid == 3) { } else __assert_fail("SOCKBUF_VALID( sbiod->sbiod_sb )", "sockbuf.c", 778, __PRETTY_FUNCTION__); }));
  if (sbiod->sbiod_sb->sb_fd != (-1))
    close(sbiod->sbiod_sb->sb_fd);
  return 0;
}

c_fn static int sb_fd_setup(Sockbuf_IO_Desc * sbiod, void * arg) {
  ((void)(sizeof(((sbiod != ((void *)0)) ? 1 : 0))), __c_stmt_expr({ if (sbiod != ((void *)0)) { } else __assert_fail("sbiod != NULL", "sockbuf.c", 788, __PRETTY_FUNCTION__); }));
  if (arg != ((void *)0))
    sbiod->sbiod_sb->sb_fd = *((int *)arg);
  return 0;
}

c_fn static int sb_fd_ctrl(Sockbuf_IO_Desc * sbiod, int opt, void * arg) {
  return 0;
}

c_global Sockbuf_IO ber_sockbuf_io_fd = { sb_fd_setup, ((void *)0), sb_fd_ctrl, sb_fd_read, sb_fd_write, sb_fd_close };

c_fn static int sb_debug_setup(Sockbuf_IO_Desc * sbiod, void * arg) {
  ((void)(sizeof(((sbiod != ((void *)0)) ? 1 : 0))), __c_stmt_expr({ if (sbiod != ((void *)0)) { } else __assert_fail("sbiod != NULL", "sockbuf.c", 817, __PRETTY_FUNCTION__); }));
  if (arg == ((void *)0))
    arg = "sockbuf_";
  sbiod->sbiod_pvt = ber_memalloc((strlen(arg) + 1));
  if (sbiod->sbiod_pvt == ((void *)0))
    return -1;
  strcpy((char *)sbiod->sbiod_pvt, (char *)arg);
  return 0;
}

c_fn static int sb_debug_remove(Sockbuf_IO_Desc * sbiod) {
  ((void)(sizeof(((sbiod != ((void *)0)) ? 1 : 0))), __c_stmt_expr({ if (sbiod != ((void *)0)) { } else __assert_fail("sbiod != NULL", "sockbuf.c", 831, __PRETTY_FUNCTION__); }));
  ((void)(sizeof(((sbiod->sbiod_pvt != ((void *)0)) ? 1 : 0))), __c_stmt_expr({ if (sbiod->sbiod_pvt != ((void *)0)) { } else __assert_fail("sbiod->sbiod_pvt != NULL", "sockbuf.c", 832, __PRETTY_FUNCTION__); }));
  ber_memfree((sbiod->sbiod_pvt));
  sbiod->sbiod_pvt = ((void *)0);
  return 0;
}

c_fn static int sb_debug_ctrl(Sockbuf_IO_Desc * sbiod, int opt, void * arg) {
  return ((sbiod)->sbiod_next ? ((sbiod)->sbiod_next->sbiod_io->sbi_ctrl((sbiod)->sbiod_next, opt, arg)) : 0);
}

c_fn static ber_slen_t sb_debug_read(Sockbuf_IO_Desc * sbiod, void * buf, ber_len_t len) {
  ber_slen_t ret;
  char ebuf[128];
  ret = ((sbiod)->sbiod_next->sbiod_io->sbi_read((sbiod)->sbiod_next, buf, len));
  if (sbiod->sbiod_sb->sb_opts.lbo_debug & 2) {
    int err = (*__errno_location());
    if (ret < 0) {
      ber_pvt_log_printf(2, sbiod->sbiod_sb->sb_opts.lbo_debug, "%sread: want=%ld error=%s\x0a", (char *)sbiod->sbiod_pvt, (long)len, (strerror_r((err), (ebuf), ((sizeof(ebuf)))) == 0 ? (ebuf) : "Unknown error"));
    } else {
      ber_pvt_log_printf(2, sbiod->sbiod_sb->sb_opts.lbo_debug, "%sread: want=%ld, got=%ld\x0a", (char *)sbiod->sbiod_pvt, (long)len, (long)ret);
      ber_log_bprint(2, sbiod->sbiod_sb->sb_opts.lbo_debug, (const char *)buf, ret);
    }
    ((void)((*__errno_location()) = (err)));
  }
  return ret;
}

c_fn static ber_slen_t sb_debug_write(Sockbuf_IO_Desc * sbiod, void * buf, ber_len_t len) {
  ber_slen_t ret;
  char ebuf[128];
  ret = ((sbiod)->sbiod_next->sbiod_io->sbi_write((sbiod)->sbiod_next, buf, len));
  if (sbiod->sbiod_sb->sb_opts.lbo_debug & 2) {
    int err = (*__errno_location());
    if (ret < 0) {
      ber_pvt_log_printf(2, sbiod->sbiod_sb->sb_opts.lbo_debug, "%swrite: want=%ld error=%s\x0a", (char *)sbiod->sbiod_pvt, (long)len, (strerror_r((err), (ebuf), ((sizeof(ebuf)))) == 0 ? (ebuf) : "Unknown error"));
    } else {
      ber_pvt_log_printf(2, sbiod->sbiod_sb->sb_opts.lbo_debug, "%swrite: want=%ld, written=%ld\x0a", (char *)sbiod->sbiod_pvt, (long)len, (long)ret);
      ber_log_bprint(2, sbiod->sbiod_sb->sb_opts.lbo_debug, (const char *)buf, ret);
    }
    ((void)((*__errno_location()) = (err)));
  }
  return ret;
}

c_global Sockbuf_IO ber_sockbuf_io_debug = { sb_debug_setup, sb_debug_remove, sb_debug_ctrl, sb_debug_read, sb_debug_write, ((void *)0) };

c_tu_end sourceTU

end OpenLDAP.Liblber.Sockbuf
