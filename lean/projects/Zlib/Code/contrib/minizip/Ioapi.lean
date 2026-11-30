-- upstream-unit: zlib-tools contrib/minizip/ioapi.c
import C99.DSL.Code
import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace Zlib.Code.contrib.minizip.Ioapi

open C99

c_tu_begin sourceTU "ioapi.c"


c_typedef unsigned long size_t;

c_typedef unsigned long __uint64_t;

c_typedef long __off_t;

c_typedef long __off64_t;

c_fwd struct _IO_FILE;

c_typedef struct _IO_FILE FILE;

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

c_typedef __off64_t off64_t;

c_pp "extern int fclose(FILE *) __attribute__((nonnull(1)));"
c_proto extern int fclose(FILE * __stream);

c_pp "extern FILE * fopen(const char *restrict, const char *restrict) __attribute__((malloc));"
c_proto extern FILE * fopen(const char * __filename, const char * __modes);

c_pp "extern FILE * fopen64(const char *restrict, const char *restrict) __attribute__((malloc));"
c_proto extern FILE * fopen64(const char * __filename, const char * __modes);

c_pp "extern unsigned long fread(void *restrict, size_t, size_t, FILE *restrict) __attribute__((nonnull(4)));"
c_proto extern unsigned long fread(void * __ptr, size_t __size, size_t __n, FILE * __stream);

c_pp "extern unsigned long fwrite(const void *restrict, size_t, size_t, FILE *restrict) __attribute__((nonnull(4)));"
c_proto extern unsigned long fwrite(const void * __ptr, size_t __size, size_t __n, FILE * __s);

c_pp "extern int fseek(FILE *, long, int) __attribute__((nonnull(1)));"
c_proto extern int fseek(FILE * __stream, long __off, int __whence);

c_pp "extern long ftell(FILE *) __attribute__((nonnull(1)));"
c_proto extern long ftell(FILE * __stream);

c_pp "extern int fseeko64(FILE *, __off64_t, int) __attribute__((nonnull(1)));"
c_proto extern int fseeko64(FILE * __stream, __off64_t __off, int __whence);

c_pp "extern __off64_t ftello64(FILE *) __attribute__((nonnull(1)));"
c_proto extern __off64_t ftello64(FILE * __stream);

c_pp "extern int ferror(FILE *) __attribute__((nothrow, nonnull(1)));"
c_proto extern int ferror(FILE * __stream);

c_typedef unsigned long uLong;

c_typedef void * voidpf;

c_typedef unsigned long ui64_t;

c_typedef ui64_t ZPOS64_T;

c_typedef voidpf (*open_file_func)(voidpf, const char *, int);

c_typedef uLong (*read_file_func)(voidpf, voidpf, void *, uLong);

c_typedef uLong (*write_file_func)(voidpf, voidpf, const void *, uLong);

c_typedef int (*close_file_func)(voidpf, voidpf);

c_typedef int (*testerror_file_func)(voidpf, voidpf);

c_typedef long (*tell_file_func)(voidpf, voidpf);

c_typedef long (*seek_file_func)(voidpf, voidpf, uLong, int);

c_struct zlib_filefunc_def_s {
  open_file_func zopen_file;
  read_file_func zread_file;
  write_file_func zwrite_file;
  tell_file_func ztell_file;
  seek_file_func zseek_file;
  close_file_func zclose_file;
  testerror_file_func zerror_file;
  voidpf opaque;
};

c_typedef struct zlib_filefunc_def_s zlib_filefunc_def;

c_typedef ZPOS64_T (*tell64_file_func)(voidpf, voidpf);

c_typedef long (*seek64_file_func)(voidpf, voidpf, ZPOS64_T, int);

c_typedef voidpf (*open64_file_func)(voidpf, const void *, int);

c_struct zlib_filefunc64_def_s {
  open64_file_func zopen64_file;
  read_file_func zread_file;
  write_file_func zwrite_file;
  tell64_file_func ztell64_file;
  seek64_file_func zseek64_file;
  close_file_func zclose_file;
  testerror_file_func zerror_file;
  voidpf opaque;
};

c_typedef struct zlib_filefunc64_def_s zlib_filefunc64_def;

c_struct zlib_filefunc64_32_def_s {
  zlib_filefunc64_def zfile_func64;
  open_file_func zopen32_file;
  tell_file_func ztell32_file;
  seek_file_func zseek32_file;
};

c_typedef struct zlib_filefunc64_32_def_s zlib_filefunc64_32_def;

#[unproved]
c_fn voidpf call_zopen64(const zlib_filefunc64_32_def * pfilefunc, const void * filename, int mode) {
  if (pfilefunc->zfile_func64.zopen64_file != ((void *)0))
    return (*(pfilefunc->zfile_func64.zopen64_file))(pfilefunc->zfile_func64.opaque, filename, mode);
  else {
    return (*(pfilefunc->zopen32_file))(pfilefunc->zfile_func64.opaque, (const char *)filename, mode);
  }
}

abbrev «call_zopen64» := sourceTU_fn_call_zopen64

#[unproved]
c_fn long call_zseek64(const zlib_filefunc64_32_def * pfilefunc, voidpf filestream, ZPOS64_T offset, int origin) {
  if (pfilefunc->zfile_func64.zseek64_file != ((void *)0))
    return (*(pfilefunc->zfile_func64.zseek64_file))(pfilefunc->zfile_func64.opaque, filestream, offset, origin);
  else {
    uLong offsetTruncated = (uLong)offset;
    if (offsetTruncated != offset)
      return -1;
    else
      return (*(pfilefunc->zseek32_file))(pfilefunc->zfile_func64.opaque, filestream, offsetTruncated, origin);
  }
}

abbrev «call_zseek64» := sourceTU_fn_call_zseek64

#[unproved]
c_fn ZPOS64_T call_ztell64(const zlib_filefunc64_32_def * pfilefunc, voidpf filestream) {
  if (pfilefunc->zfile_func64.zseek64_file != ((void *)0))
    return (*(pfilefunc->zfile_func64.ztell64_file))(pfilefunc->zfile_func64.opaque, filestream);
  else {
    uLong tell_uLong = (uLong)(*(pfilefunc->ztell32_file))(pfilefunc->zfile_func64.opaque, filestream);
    if ((tell_uLong) == (4294967295U))
      return (ZPOS64_T)-1;
    else
      return tell_uLong;
  }
}

abbrev «call_ztell64» := sourceTU_fn_call_ztell64

#[unproved]
c_fn void fill_zlib_filefunc64_32_def_from_filefunc32(zlib_filefunc64_32_def * p_filefunc64_32, const zlib_filefunc_def * p_filefunc32) {
  p_filefunc64_32->zfile_func64.zopen64_file = ((void *)0);
  p_filefunc64_32->zopen32_file = p_filefunc32->zopen_file;
  p_filefunc64_32->zfile_func64.zread_file = p_filefunc32->zread_file;
  p_filefunc64_32->zfile_func64.zwrite_file = p_filefunc32->zwrite_file;
  p_filefunc64_32->zfile_func64.ztell64_file = ((void *)0);
  p_filefunc64_32->zfile_func64.zseek64_file = ((void *)0);
  p_filefunc64_32->zfile_func64.zclose_file = p_filefunc32->zclose_file;
  p_filefunc64_32->zfile_func64.zerror_file = p_filefunc32->zerror_file;
  p_filefunc64_32->zfile_func64.opaque = p_filefunc32->opaque;
  p_filefunc64_32->zseek32_file = p_filefunc32->zseek_file;
  p_filefunc64_32->ztell32_file = p_filefunc32->ztell_file;
}

abbrev «fill_zlib_filefunc64_32_def_from_filefunc32» := sourceTU_fn_fill_zlib_filefunc64_32_def_from_filefunc32

#[unproved]
c_fn static voidpf fopen_file_func(voidpf opaque, const char * filename, int mode) {
  FILE * file = ((void *)0);
  const char * mode_fopen = ((void *)0);
  (void)opaque;
  if ((mode & (3)) == (1))
    mode_fopen = "rb";
  else
    if (mode & (4))
      mode_fopen = "r+b";
    else
      if (mode & (8))
        mode_fopen = "wb";
  if ((filename != ((void *)0)) && (mode_fopen != ((void *)0)))
    file = fopen(filename, mode_fopen);
  return file;
}

abbrev «fopen_file_func» := sourceTU_fn_fopen_file_func

#[unproved]
c_fn static voidpf fopen64_file_func(voidpf opaque, const void * filename, int mode) {
  FILE * file = ((void *)0);
  const char * mode_fopen = ((void *)0);
  (void)opaque;
  if ((mode & (3)) == (1))
    mode_fopen = "rb";
  else
    if (mode & (4))
      mode_fopen = "r+b";
    else
      if (mode & (8))
        mode_fopen = "wb";
  if ((filename != ((void *)0)) && (mode_fopen != ((void *)0)))
    file = fopen64((const char *)filename, mode_fopen);
  return file;
}

abbrev «fopen64_file_func» := sourceTU_fn_fopen64_file_func

#[unproved]
c_fn static uLong fread_file_func(voidpf opaque, voidpf stream, void * buf, uLong size) {
  uLong ret;
  (void)opaque;
  ret = (uLong)fread(buf, 1, (size_t)size, (FILE *)stream);
  return ret;
}

abbrev «fread_file_func» := sourceTU_fn_fread_file_func

#[unproved]
c_fn static uLong fwrite_file_func(voidpf opaque, voidpf stream, const void * buf, uLong size) {
  uLong ret;
  (void)opaque;
  ret = (uLong)fwrite(buf, 1, (size_t)size, (FILE *)stream);
  return ret;
}

abbrev «fwrite_file_func» := sourceTU_fn_fwrite_file_func

#[unproved]
c_fn static long ftell_file_func(voidpf opaque, voidpf stream) {
  long ret;
  (void)opaque;
  ret = ftell((FILE *)stream);
  return ret;
}

abbrev «ftell_file_func» := sourceTU_fn_ftell_file_func

#[unproved]
c_fn static ZPOS64_T ftell64_file_func(voidpf opaque, voidpf stream) {
  ZPOS64_T ret;
  (void)opaque;
  ret = (ZPOS64_T)ftello64((FILE *)stream);
  return ret;
}

abbrev «ftell64_file_func» := sourceTU_fn_ftell64_file_func

#[unproved]
c_fn static long fseek_file_func(voidpf opaque, voidpf stream, uLong offset, int origin) {
  int fseek_origin = 0;
  long ret;
  (void)opaque;
  switch (origin) {
  case (1):
    fseek_origin = 1;
  break;
  case (2):
    fseek_origin = 2;
  break;
  case (0):
    fseek_origin = 0;
  break;
  default:
    return -1;
  }
  ret = 0;
  if (fseek((FILE *)stream, (long)offset, fseek_origin) != 0)
    ret = -1;
  return ret;
}

abbrev «fseek_file_func» := sourceTU_fn_fseek_file_func

#[unproved]
c_fn static long fseek64_file_func(voidpf opaque, voidpf stream, ZPOS64_T offset, int origin) {
  int fseek_origin = 0;
  long ret;
  (void)opaque;
  switch (origin) {
  case (1):
    fseek_origin = 1;
  break;
  case (2):
    fseek_origin = 2;
  break;
  case (0):
    fseek_origin = 0;
  break;
  default:
    return -1;
  }
  ret = 0;
  if (fseeko64((FILE *)stream, (off64_t)offset, fseek_origin) != 0)
    ret = -1;
  return ret;
}

abbrev «fseek64_file_func» := sourceTU_fn_fseek64_file_func

#[unproved]
c_fn static int fclose_file_func(voidpf opaque, voidpf stream) {
  int ret;
  (void)opaque;
  ret = fclose((FILE *)stream);
  return ret;
}

abbrev «fclose_file_func» := sourceTU_fn_fclose_file_func

#[unproved]
c_fn static int ferror_file_func(voidpf opaque, voidpf stream) {
  int ret;
  (void)opaque;
  ret = ferror((FILE *)stream);
  return ret;
}

abbrev «ferror_file_func» := sourceTU_fn_ferror_file_func

#[unproved]
c_fn void fill_fopen_filefunc(zlib_filefunc_def * pzlib_filefunc_def) {
  pzlib_filefunc_def->zopen_file = fopen_file_func;
  pzlib_filefunc_def->zread_file = fread_file_func;
  pzlib_filefunc_def->zwrite_file = fwrite_file_func;
  pzlib_filefunc_def->ztell_file = ftell_file_func;
  pzlib_filefunc_def->zseek_file = fseek_file_func;
  pzlib_filefunc_def->zclose_file = fclose_file_func;
  pzlib_filefunc_def->zerror_file = ferror_file_func;
  pzlib_filefunc_def->opaque = ((void *)0);
}

abbrev «fill_fopen_filefunc» := sourceTU_fn_fill_fopen_filefunc

#[unproved]
c_fn void fill_fopen64_filefunc(zlib_filefunc64_def * pzlib_filefunc_def) {
  pzlib_filefunc_def->zopen64_file = fopen64_file_func;
  pzlib_filefunc_def->zread_file = fread_file_func;
  pzlib_filefunc_def->zwrite_file = fwrite_file_func;
  pzlib_filefunc_def->ztell64_file = ftell64_file_func;
  pzlib_filefunc_def->zseek64_file = fseek64_file_func;
  pzlib_filefunc_def->zclose_file = fclose_file_func;
  pzlib_filefunc_def->zerror_file = ferror_file_func;
  pzlib_filefunc_def->opaque = ((void *)0);
}

abbrev «fill_fopen64_filefunc» := sourceTU_fn_fill_fopen64_filefunc

c_tu_end sourceTU

end Zlib.Code.contrib.minizip.Ioapi
