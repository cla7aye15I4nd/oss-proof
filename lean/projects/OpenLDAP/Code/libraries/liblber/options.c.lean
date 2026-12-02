import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenLDAP.Liblber.Options

open C99

c_tu_begin sourceTU "libraries/liblber/options.c"


c_typedef unsigned long size_t;

c_typedef unsigned long __uint64_t;

c_typedef long __off_t;

c_typedef long __off64_t;

c_pp "extern void __assert_fail(const char *, const char *, unsigned int, const char *) __attribute__((nothrow, cold, noreturn));"
c_proto extern void __assert_fail(const char * __assertion, const char * __file, unsigned int __line, const char * __function);

c_pp "extern void * memmove(void *, const void *, size_t) __attribute__((nothrow, nonnull(1, 2)));"
c_proto extern void * memmove(void * __dest, const void * __src, size_t __n);

c_typedef unsigned long ber_tag_t;

c_typedef int ber_socket_t;

c_typedef unsigned long ber_len_t;

c_typedef long ber_slen_t;

c_typedef void (*BER_LOG_PRINT_FN)(const char *);

c_typedef_fn void * BER_MEMALLOC_FN(ber_len_t, void *);

c_typedef_fn void * BER_MEMCALLOC_FN(ber_len_t, ber_len_t, void *);

c_typedef_fn void * BER_MEMREALLOC_FN(void *, ber_len_t, void *);

c_typedef_fn void BER_MEMFREE_FN(void *, void *);

c_struct lber_memory_fns {
  BER_MEMALLOC_FN * bmf_malloc;
  BER_MEMCALLOC_FN * bmf_calloc;
  BER_MEMREALLOC_FN * bmf_realloc;
  BER_MEMFREE_FN * bmf_free;
};

c_typedef struct lber_memory_fns BerMemoryFunctions;

c_global extern char ber_pvt_opt_on;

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

c_proto extern int ber_get_option(void * item, int option, void * outvalue);

c_proto extern int ber_set_option(void * item, int option, const void * invalue);

c_proto extern int * ber_errno_addr(void);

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

c_global extern BER_LOG_PRINT_FN ber_pvt_log_print;

c_typedef void (*BER_LOG_FN)(FILE *, const char *, int, const char *, ...);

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

c_global extern BER_LOG_FN ber_int_log_proc;

c_global extern FILE * ber_pvt_err_file;

c_global extern BerMemoryFunctions * ber_int_memory_fns;

c_global char ber_pvt_opt_on;

c_global struct lber_options ber_int_options = { 0, 0, 0 };

c_global static BerMemoryFunctions ber_int_memory_fns_datum;

c_fn int ber_get_option(void * item, int option, void * outvalue) {
  const BerElement * ber;
  const Sockbuf * sb;
  if (outvalue == ((void *)0)) {
    (*(ber_errno_addr)()) = 1;
    return (-1);
  }
  if (item == ((void *)0)) {
    switch (option) {
    case 2:
      *(int *)outvalue = ber_int_options.lbo_debug;
    return (0);
    case 32773:
      return (-1);
    case 32772:
      *((FILE * *)outvalue) = (FILE *)ber_pvt_err_file;
    return (0);
    case 32769:
      *(BER_LOG_PRINT_FN *)outvalue = ber_pvt_log_print;
    return (0);
    }
    (*(ber_errno_addr)()) = 1;
    return (-1);
  }
  ber = item;
  sb = item;
  switch (option) {
  case 1:
    ((void)(sizeof(((((ber)->ber_opts.lbo_valid == 2)) ? 1 : 0))), __c_stmt_expr({ if ((ber)->ber_opts.lbo_valid == 2) { } else __assert_fail("LBER_VALID( ber )", "options.c", 84, __PRETTY_FUNCTION__); }));
  *(int *)outvalue = ber->ber_opts.lbo_options;
  return (0);
  case 2:
    ((void)(sizeof(((((ber)->ber_opts.lbo_valid == 2)) ? 1 : 0))), __c_stmt_expr({ if ((ber)->ber_opts.lbo_valid == 2) { } else __assert_fail("LBER_VALID( ber )", "options.c", 89, __PRETTY_FUNCTION__); }));
  *(int *)outvalue = ber->ber_opts.lbo_debug;
  return (0);
  case 3:
    ((void)(sizeof(((((ber)->ber_opts.lbo_valid == 2)) ? 1 : 0))), __c_stmt_expr({ if ((ber)->ber_opts.lbo_valid == 2) { } else __assert_fail("LBER_VALID( ber )", "options.c", 94, __PRETTY_FUNCTION__); }));
  *((ber_len_t *)outvalue) = ((ber)->ber_end - (ber)->ber_ptr);
  return (0);
  case 4:
    ((void)(sizeof(((((ber)->ber_opts.lbo_valid == 2)) ? 1 : 0))), __c_stmt_expr({ if ((ber)->ber_opts.lbo_valid == 2) { } else __assert_fail("LBER_VALID( ber )", "options.c", 99, __PRETTY_FUNCTION__); }));
  *((ber_len_t *)outvalue) = ((ber)->ber_end - (ber)->ber_buf);
  return (0);
  case 5:
    ((void)(sizeof(((((ber)->ber_opts.lbo_valid == 2)) ? 1 : 0))), __c_stmt_expr({ if ((ber)->ber_opts.lbo_valid == 2) { } else __assert_fail("LBER_VALID( ber )", "options.c", 104, __PRETTY_FUNCTION__); }));
  *((ber_len_t *)outvalue) = ((ber)->ber_ptr - (ber)->ber_buf);
  return (0);
  case 6:
    ((void)(sizeof(((((ber)->ber_opts.lbo_valid == 2)) ? 1 : 0))), __c_stmt_expr({ if ((ber)->ber_opts.lbo_valid == 2) { } else __assert_fail("LBER_VALID( ber )", "options.c", 109, __PRETTY_FUNCTION__); }));
  *((void * *)outvalue) = ber->ber_memctx;
  return (0);
  default:
    (*(ber_errno_addr)()) = 1;
  break;
  }
  return (-1);
}

c_fn int ber_set_option(void * item, int option, const void * invalue) {
  BerElement * ber;
  Sockbuf * sb;
  if (invalue == ((void *)0)) {
    (*(ber_errno_addr)()) = 1;
    return (-1);
  }
  if (item == ((void *)0)) {
    switch (option) {
    case 2:
      ber_int_options.lbo_debug = *(const int *)invalue;
    return (0);
    case 32769:
      ber_pvt_log_print = (BER_LOG_PRINT_FN)invalue;
    return (0);
    case 32772:
      ber_pvt_err_file = (void *)invalue;
    return (0);
    case 32773:
      return (-1);
    case 32770:
      if (ber_int_memory_fns == ((void *)0)) {
        const BerMemoryFunctions * f = (const BerMemoryFunctions *)invalue;
        if (!(f->bmf_malloc && f->bmf_calloc && f->bmf_realloc && f->bmf_free)) {
          (*(ber_errno_addr)()) = 1;
          return (-1);
        }
        ber_int_memory_fns = &ber_int_memory_fns_datum;
        (memmove(((ber_int_memory_fns)), ((f)), (((sizeof(BerMemoryFunctions))))));
        return (0);
      }
    break;
    case 32774:
      ber_int_log_proc = (BER_LOG_FN)invalue;
    return (0);
    }
    (*(ber_errno_addr)()) = 1;
    return (-1);
  }
  ber = item;
  sb = item;
  switch (option) {
  case 1:
    ((void)(sizeof(((((ber)->ber_opts.lbo_valid == 2)) ? 1 : 0))), __c_stmt_expr({ if ((ber)->ber_opts.lbo_valid == 2) { } else __assert_fail("LBER_VALID( ber )", "options.c", 201, __PRETTY_FUNCTION__); }));
  ber->ber_opts.lbo_options = *(const int *)invalue;
  return (0);
  case 2:
    ((void)(sizeof(((((ber)->ber_opts.lbo_valid == 2)) ? 1 : 0))), __c_stmt_expr({ if ((ber)->ber_opts.lbo_valid == 2) { } else __assert_fail("LBER_VALID( ber )", "options.c", 206, __PRETTY_FUNCTION__); }));
  ber->ber_opts.lbo_debug = *(const int *)invalue;
  return (0);
  case 3:
    ((void)(sizeof(((((ber)->ber_opts.lbo_valid == 2)) ? 1 : 0))), __c_stmt_expr({ if ((ber)->ber_opts.lbo_valid == 2) { } else __assert_fail("LBER_VALID( ber )", "options.c", 211, __PRETTY_FUNCTION__); }));
  ber->ber_end = &ber->ber_ptr[*(const ber_len_t *)invalue];
  return (0);
  case 4:
    ((void)(sizeof(((((ber)->ber_opts.lbo_valid == 2)) ? 1 : 0))), __c_stmt_expr({ if ((ber)->ber_opts.lbo_valid == 2) { } else __assert_fail("LBER_VALID( ber )", "options.c", 216, __PRETTY_FUNCTION__); }));
  ber->ber_end = &ber->ber_buf[*(const ber_len_t *)invalue];
  return (0);
  case 5:
    ((void)(sizeof(((((ber)->ber_opts.lbo_valid == 2)) ? 1 : 0))), __c_stmt_expr({ if ((ber)->ber_opts.lbo_valid == 2) { } else __assert_fail("LBER_VALID( ber )", "options.c", 221, __PRETTY_FUNCTION__); }));
  ber->ber_ptr = &ber->ber_buf[*(const ber_len_t *)invalue];
  return (0);
  case 6:
    ((void)(sizeof(((((ber)->ber_opts.lbo_valid == 2)) ? 1 : 0))), __c_stmt_expr({ if ((ber)->ber_opts.lbo_valid == 2) { } else __assert_fail("LBER_VALID( ber )", "options.c", 226, __PRETTY_FUNCTION__); }));
  ber->ber_memctx = *(void * *)invalue;
  return (0);
  default:
    (*(ber_errno_addr)()) = 1;
  break;
  }
  return (-1);
}

c_tu_end sourceTU

end OpenLDAP.Liblber.Options
