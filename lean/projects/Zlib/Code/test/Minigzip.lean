-- upstream-unit: zlib-tools test/minigzip.c
import C99.DSL.Code
import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace Zlib.Code.test.Minigzip

open C99

c_tu_begin sourceTU "minigzip.c"


c_typedef unsigned long size_t;

c_typedef size_t z_size_t;

c_typedef const void * voidpc;

c_typedef void * voidp;

c_typedef unsigned long __uint64_t;

c_typedef long __off_t;

c_typedef long __off64_t;

c_typedef __off64_t off64_t;

c_pp "extern int unlink(const char *) __attribute__((nothrow, nonnull(1)));"
c_proto extern int unlink(const char * __name);

c_fwd struct gzFile_s;

c_typedef struct gzFile_s * gzFile;

c_proto extern gzFile gzdopen(int fd, const char * mode);

c_proto extern int gzread(gzFile file, voidp buf, unsigned int len);

c_proto extern int gzwrite(gzFile file, voidpc buf, unsigned int len);

c_proto extern int gzclose(gzFile file);

c_proto extern const char * gzerror(gzFile file, int * errnum);

c_struct gzFile_s {
  unsigned int have;
  unsigned char * next;
  off64_t pos;
};

c_proto extern gzFile gzopen(const char * arg0, const char * arg1);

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

c_global extern FILE * stdin;

c_global extern FILE * stdout;

c_global extern FILE * stderr;

c_pp "extern int fclose(FILE *) __attribute__((nonnull(1)));"
c_proto extern int fclose(FILE * __stream);

c_pp "extern FILE * fopen(const char *restrict, const char *restrict) __attribute__((malloc));"
c_proto extern FILE * fopen(const char * __filename, const char * __modes);

c_pp "extern int fprintf(FILE *restrict, const char *restrict, ...) __attribute__((nonnull(1)));"
c_proto extern int fprintf(FILE * __stream, const char * __format, ...);

c_pp "extern unsigned long fread(void *restrict, size_t, size_t, FILE *restrict) __attribute__((nonnull(4)));"
c_proto extern unsigned long fread(void * __ptr, size_t __size, size_t __n, FILE * __stream);

c_pp "extern unsigned long fwrite(const void *restrict, size_t, size_t, FILE *restrict) __attribute__((nonnull(4)));"
c_proto extern unsigned long fwrite(const void * __ptr, size_t __size, size_t __n, FILE * __s);

c_pp "extern int ferror(FILE *) __attribute__((nothrow, nonnull(1)));"
c_proto extern int ferror(FILE * __stream);

c_pp "extern void perror(const char *) __attribute__((cold));"
c_proto extern void perror(const char * __s);

c_pp "extern int fileno(FILE *) __attribute__((nothrow, nonnull(1)));"
c_proto extern int fileno(FILE * __stream);

c_pp "extern int strcmp(const char *, const char *) __attribute__((nothrow, pure, nonnull(1, 2)));"
c_proto extern int strcmp(const char * __s1, const char * __s2);

c_pp "extern char * strrchr(const char *, int) __attribute__((nothrow, pure, nonnull(1)));"
c_proto extern char * strrchr(const char * __s, int __c);

c_pp "extern unsigned long strlen(const char *) __attribute__((nothrow, pure, nonnull(1)));"
c_proto extern unsigned long strlen(const char * __s);

c_pp "extern void exit(int) __attribute__((nothrow, noreturn));"
c_proto extern void exit(int __status);

#[unproved]
c_fn static char * string_copy(char * dst, const char * src, z_size_t len) {
  if (len == 0)
    return ((void *)0);
  while (.-len) {
    *dst = *src++;
    if (*dst == 0)
      return dst;
    dst++;
  }
  *dst = 0;
  return dst;
}

abbrev «string_copy» := sourceTU_fn_string_copy

c_global static char * prog;

#[unproved]
c_fn static void error(const char * msg) {
  fprintf(stderr, "%s: %s\x0a", prog, msg);
  exit(1);
}

abbrev «error» := sourceTU_fn_error

#[unproved]
c_fn static void gz_compress(FILE * in, gzFile out) {
  char buf[16384];
  int len;
  int err;
  for (; ; ) {
    len = (int)fread(buf, 1, (sizeof((buf))), in);
    if (ferror(in)) {
      perror("fread");
      exit(1);
    }
    if (len == 0)
      break;
    if (gzwrite(out, buf, (unsigned int)len) != len)
      error(gzerror(out, &err));
  }
  fclose(in);
  if (gzclose(out) != 0)
    error("failed gzclose");
}

abbrev «gz_compress» := sourceTU_fn_gz_compress

#[unproved]
c_fn static void gz_uncompress(gzFile in, FILE * out) {
  char buf[16384];
  int len;
  int err;
  for (; ; ) {
    len = gzread(in, buf, (sizeof((buf))));
    if (len < 0)
      error(gzerror(in, &err));
    if (len == 0)
      break;
    if ((int)fwrite(buf, 1, (unsigned int)len, out) != len) {
      error("failed fwrite");
    }
  }
  if (fclose(out))
    error("failed fclose");
  if (gzclose(in) != 0)
    error("failed gzclose");
}

abbrev «gz_uncompress» := sourceTU_fn_gz_uncompress

#[unproved]
c_fn static void file_compress(char * file, char * mode) {
  char outfile[1025];
  char * end;
  FILE * in;
  gzFile out;
  if (strlen(file) + strlen(".gz") >= (sizeof((outfile)))) {
    fprintf(stderr, "%s: filename too long\x0a", prog);
    exit(1);
  }
  end = string_copy(outfile, file, (sizeof((outfile))));
  string_copy(end, ".gz", (sizeof((outfile))) - (z_size_t)(end - outfile));
  in = fopen(file, "rb");
  if (in == ((void *)0)) {
    perror(file);
    exit(1);
  }
  out = gzopen(outfile, mode);
  if (out == ((void *)0)) {
    fclose(in);
    fprintf(stderr, "%s: can't gzopen %s\x0a", prog, outfile);
    exit(1);
  }
  gz_compress(in, out);
  unlink(file);
}

abbrev «file_compress» := sourceTU_fn_file_compress

#[unproved]
c_fn static void file_uncompress(char * file) {
  char buf[1025];
  char * infile;
  char * outfile;
  FILE * out;
  gzFile in;
  z_size_t len = strlen(file);
  if (len + strlen(".gz") >= (sizeof((buf)))) {
    fprintf(stderr, "%s: filename too long\x0a", prog);
    exit(1);
  }
  string_copy(buf, file, (sizeof((buf))));
  if (len > ((sizeof((".gz"))) - 1) && strcmp(file + len - ((sizeof((".gz"))) - 1), ".gz") == 0) {
    infile = file;
    outfile = buf;
    outfile[len - 3] = '\x00';
  } else {
    outfile = file;
    infile = buf;
    string_copy(buf + len, ".gz", (sizeof((buf))) - len);
  }
  in = gzopen(infile, "rb");
  if (in == ((void *)0)) {
    fprintf(stderr, "%s: can't gzopen %s\x0a", prog, infile);
    exit(1);
  }
  out = fopen(outfile, "wb");
  if (out == ((void *)0)) {
    gzclose(in);
    perror(file);
    exit(1);
  }
  gz_uncompress(in, out);
  unlink(infile);
}

abbrev «file_uncompress» := sourceTU_fn_file_uncompress

#[unproved]
c_fn int main(int argc, char * * argv) {
  int copyout = 0;
  int uncompr = 0;
  gzFile file;
  char * bname;
  char outmode[5];
  string_copy(outmode, "wb6 ", (sizeof((outmode))));
  prog = argv[0];
  bname = strrchr(argv[0], '/');
  if (bname)
    bname++;
  else
    bname = argv[0];
  argc.-, argv++;
  if (!strcmp(bname, "gunzip"))
    uncompr = 1;
  else
    if (!strcmp(bname, "zcat"))
      copyout = uncompr = 1;
  while (argc > 0) {
    if (strcmp(*argv, "-c") == 0)
      copyout = 1;
    else
      if (strcmp(*argv, "-d") == 0)
        uncompr = 1;
      else
        if (strcmp(*argv, "-f") == 0)
          outmode[3] = 'f';
        else
          if (strcmp(*argv, "-h") == 0)
            outmode[3] = 'h';
          else
            if (strcmp(*argv, "-r") == 0)
              outmode[3] = 'R';
            else
              if ((*argv)[0] == '-' && (*argv)[1] >= '1' && (*argv)[1] <= '9' && (*argv)[2] == 0)
                outmode[2] = (*argv)[1];
              else
                break;
    argc.-, argv++;
  }
  if (outmode[3] == ' ')
    outmode[3] = 0;
  if (argc == 0) {
    ;
    ;
    if (uncompr) {
      file = gzdopen(fileno(stdin), "rb");
      if (file == ((void *)0))
        error("can't gzdopen stdin");
      gz_uncompress(file, stdout);
    } else {
      file = gzdopen(fileno(stdout), outmode);
      if (file == ((void *)0))
        error("can't gzdopen stdout");
      gz_compress(stdin, file);
    }
  } else {
    if (copyout) {
      ;
    }
    do {
      if (uncompr) {
        if (copyout) {
          file = gzopen(*argv, "rb");
          if (file == ((void *)0))
            fprintf(stderr, "%s: can't gzopen %s\x0a", prog, *argv);
          else
            gz_uncompress(file, stdout);
        } else {
          file_uncompress(*argv);
        }
      } else {
        if (copyout) {
          FILE * in = fopen(*argv, "rb");
          if (in == ((void *)0)) {
            perror(*argv);
          } else {
            file = gzdopen(fileno(stdout), outmode);
            if (file == ((void *)0))
              error("can't gzdopen stdout");
            gz_compress(in, file);
          }
        } else {
          file_compress(*argv, outmode);
        }
      }
    } while (argv++, .-argc);
  }
  return 0;
}

abbrev «main» := sourceTU_fn_main

c_tu_end sourceTU

end Zlib.Code.test.Minigzip
