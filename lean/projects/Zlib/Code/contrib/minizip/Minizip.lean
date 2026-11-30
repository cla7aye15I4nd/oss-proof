-- upstream-unit: zlib-tools contrib/minizip/minizip.c
import C99.DSL.Code
import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace Zlib.Code.contrib.minizip.Minizip

open C99

c_tu_begin sourceTU "minizip.c"


c_typedef unsigned long size_t;

c_typedef unsigned long __uint64_t;

c_typedef unsigned long __dev_t;

c_typedef unsigned int __uid_t;

c_typedef unsigned int __gid_t;

c_typedef unsigned long __ino_t;

c_typedef unsigned int __mode_t;

c_typedef unsigned long __nlink_t;

c_typedef long __off_t;

c_typedef long __off64_t;

c_typedef long __time_t;

c_typedef long __blksize_t;

c_typedef long __blkcnt_t;

c_typedef long __syscall_slong_t;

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

c_pp "extern int fclose(FILE *) __attribute__((nonnull(1)));"
c_proto extern int fclose(FILE * __stream);

c_pp "extern FILE * fopen64(const char *restrict, const char *restrict) __attribute__((malloc));"
c_proto extern FILE * fopen64(const char * __filename, const char * __modes);

c_proto extern int printf(const char * __format, ...);

c_proto extern int scanf(const char * __format, ...);

c_pp "extern int scanf(const char *restrict, ...) __asm__(\"__isoc99_scanf\");"

c_pp "extern unsigned long fread(void *restrict, size_t, size_t, FILE *restrict) __attribute__((nonnull(4)));"
c_proto extern unsigned long fread(void * __ptr, size_t __size, size_t __n, FILE * __stream);

c_pp "extern int fseeko64(FILE *, __off64_t, int) __attribute__((nonnull(1)));"
c_proto extern int fseeko64(FILE * __stream, __off64_t __off, int __whence);

c_pp "extern __off64_t ftello64(FILE *) __attribute__((nonnull(1)));"
c_proto extern __off64_t ftello64(FILE * __stream);

c_pp "extern int feof(FILE *) __attribute__((nothrow, nonnull(1)));"
c_proto extern int feof(FILE * __stream);

c_typedef __time_t time_t;

c_struct timespec {
  __time_t tv_sec;
  __syscall_slong_t tv_nsec;
};

c_pp "extern void * malloc(size_t) __attribute__((nothrow, malloc));"
c_proto extern void * malloc(size_t __size);

c_pp "extern void free(void *) __attribute__((nothrow));"
c_proto extern void free(void * __ptr);

c_pp "extern void exit(int) __attribute__((nothrow, noreturn));"
c_proto extern void exit(int __status);

c_pp "extern char * strncpy(char *restrict, const char *restrict, size_t) __attribute__((nothrow, nonnull(1, 2)));"
c_proto extern char * strncpy(char * __dest, const char * __src, size_t __n);

c_pp "extern char * strcat(char *restrict, const char *restrict) __attribute__((nothrow, nonnull(1, 2)));"
c_proto extern char * strcat(char * __dest, const char * __src);

c_pp "extern int strcmp(const char *, const char *) __attribute__((nothrow, pure, nonnull(1, 2)));"
c_proto extern int strcmp(const char * __s1, const char * __s2);

c_pp "extern unsigned long strlen(const char *) __attribute__((nothrow, pure, nonnull(1)));"
c_proto extern unsigned long strlen(const char * __s);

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

c_pp "extern struct tm * localtime(const time_t *) __attribute__((nothrow));"
c_proto extern struct tm * localtime(const time_t * __timer);

c_struct stat {
  __dev_t st_dev;
  __ino_t st_ino;
  __nlink_t st_nlink;
  __mode_t st_mode;
  __uid_t st_uid;
  __gid_t st_gid;
  int __pad0;
  __dev_t st_rdev;
  __off_t st_size;
  __blksize_t st_blksize;
  __blkcnt_t st_blocks;
  struct timespec st_atim;
  struct timespec st_mtim;
  struct timespec st_ctim;
  __syscall_slong_t __glibc_reserved[3];
};

c_pp "extern int stat(const char *restrict, struct stat *restrict) __attribute__((nothrow, nonnull(1, 2)));"
c_proto extern int stat(const char * __file, struct stat * __buf);

c_typedef size_t z_size_t;

c_typedef unsigned char Byte;

c_typedef unsigned int uInt;

c_typedef unsigned long uLong;

c_typedef Byte Bytef;

c_typedef void * voidp;

c_proto extern uLong crc32_z(uLong crc, const Bytef * buf, z_size_t len);

c_typedef unsigned long ui64_t;

c_typedef ui64_t ZPOS64_T;

c_typedef voidp zipFile;

c_struct tm_zip_s {
  int tm_sec;
  int tm_min;
  int tm_hour;
  int tm_mday;
  int tm_mon;
  int tm_year;
};

c_typedef struct tm_zip_s tm_zip;

c_typedef struct {
  tm_zip tmz_date;
  uLong dosDate;
  uLong internal_fa;
  uLong external_fa;
} zip_fileinfo;

c_proto extern zipFile zipOpen64(const void * pathname, int append);

c_proto extern int zipOpenNewFileInZip3_64(zipFile file, const char * filename, const zip_fileinfo * zipfi, const void * extrafield_local, uInt size_extrafield_local, const void * extrafield_global, uInt size_extrafield_global, const char * comment, int method, int level, int raw, int windowBits, int memLevel, int strategy, const char * password, uLong crcForCrypting, int zip64);

c_proto extern int zipWriteInFileInZip(zipFile file, const void * buf, unsigned int len);

c_proto extern int zipCloseFileInZip(zipFile file);

c_proto extern int zipClose(zipFile file, const char * global_comment);

#[unproved]
c_fn static int filetime(const char * f, tm_zip * tmzip, uLong * dt) {
  (void)dt;
  int ret = 0;
  struct stat s;
  struct tm * filedate;
  time_t tm_t = 0;
  if (strcmp(f, "-") != 0) {
    char name[257];
    size_t len = strlen(f);
    if (len > (256))
      len = (256);
    strncpy(name, f, (256) - 1);
    name[(256)] = '\x00';
    if (name[len - 1] == '/')
      name[len - 1] = '\x00';
    if (stat(name, &s) == 0) {
      tm_t = s.st_mtim.tv_sec;
      ret = 1;
    }
  }
  filedate = localtime(&tm_t);
  tmzip->tm_sec = filedate->tm_sec;
  tmzip->tm_min = filedate->tm_min;
  tmzip->tm_hour = filedate->tm_hour;
  tmzip->tm_mday = filedate->tm_mday;
  tmzip->tm_mon = filedate->tm_mon;
  tmzip->tm_year = filedate->tm_year;
  return ret;
}

abbrev «filetime» := sourceTU_fn_filetime

#[unproved]
c_fn static int check_exist_file(const char * filename) {
  FILE * ftestexist;
  int ret = 1;
  ftestexist = fopen64(filename, "rb");
  if (ftestexist == ((void *)0))
    ret = 0;
  else
    fclose(ftestexist);
  return ret;
}

abbrev «check_exist_file» := sourceTU_fn_check_exist_file

#[unproved]
c_fn static void do_banner(void) {
  printf("MiniZip 1.1, demo of zLib + MiniZip64 package, written by Gilles Vollant\x0a");
  printf("more info on MiniZip at https://www.winimage.com/zLibDll/minizip.html\x0a\x0a");
}

abbrev «do_banner» := sourceTU_fn_do_banner

#[unproved]
c_fn static void do_help(void) {
  printf("Usage : minizip [-o] [-a] [-0 to -9] [-p password] [-j] file.zip [files_to_add]\x0a\x0a  -o  Overwrite existing file.zip\x0a  -a  Append to existing file.zip\x0a  -0  Store only\x0a  -1  Compress faster\x0a  -9  Compress better\x0a\x0a  -j  exclude path. store only the file name.\x0a\x0a");
}

abbrev «do_help» := sourceTU_fn_do_help

#[unproved]
c_fn static int getFileCrc(const char * filenameinzip, void * buf, unsigned long size_buf, unsigned long * result_crc) {
  unsigned long calculate_crc = 0;
  int err = (0);
  FILE * fin = fopen64(filenameinzip, "rb");
  unsigned long size_read = 0;
  if (fin == ((void *)0)) {
    err = ((-1));
  }
  if (err == (0))
    do {
      err = (0);
      size_read = (unsigned long)fread(buf, 1, size_buf, fin);
      if (size_read < size_buf)
        if (feof(fin) == 0) {
          printf("error in reading %s\x0a", filenameinzip);
          err = ((-1));
        }
      if (size_read > 0)
        calculate_crc = crc32_z(calculate_crc, buf, size_read);
    } while ((err == (0)) && (size_read > 0));
  if (fin)
    fclose(fin);
  *result_crc = calculate_crc;
  printf("file %s crc %lx\x0a", filenameinzip, calculate_crc);
  return err;
}

abbrev «getFileCrc» := sourceTU_fn_getFileCrc

#[unproved]
c_fn static int isLargeFile(const char * filename) {
  int largeFile = 0;
  ZPOS64_T pos = 0;
  FILE * pFile = fopen64(filename, "rb");
  if (pFile != ((void *)0)) {
    fseeko64(pFile, 0, 2);
    pos = (ZPOS64_T)ftello64(pFile);
    printf("File : %s is %lu bytes\x0a", filename, pos);
    if (pos >= 4294967295U)
      largeFile = 1;
    fclose(pFile);
  }
  return largeFile;
}

abbrev «isLargeFile» := sourceTU_fn_isLargeFile

#[unproved]
c_fn int main(int argc, char * * argv) {
  int i;
  int opt_overwrite = 0;
  int opt_compress_level = (-1);
  int opt_exclude_path = 0;
  int zipfilenamearg = 0;
  char filename_try[272];
  int zipok;
  int err = 0;
  unsigned long size_buf = 0;
  void * buf = ((void *)0);
  const char * password = ((void *)0);
  do_banner();
  if (argc == 1) {
    do_help();
    return 0;
  } else {
    for (i = 1; i < argc; i++) {
      if ((*argv[i]) == '-') {
        const char * p = argv[i] + 1;
        while ((*p) != '\x00') {
          char c = *(p++);
          if ((c == 'o') || (c == 'O'))
            opt_overwrite = 1;
          if ((c == 'a') || (c == 'A'))
            opt_overwrite = 2;
          if ((c >= '0') && (c <= '9'))
            opt_compress_level = c - '0';
          if ((c == 'j') || (c == 'J'))
            opt_exclude_path = 1;
          if (((c == 'p') || (c == 'P')) && (i + 1 < argc)) {
            password = argv[i + 1];
            i++;
          }
        }
      } else {
        if (zipfilenamearg == 0) {
          zipfilenamearg = i;
        }
      }
    }
  }
  size_buf = (16384);
  buf = (void *)malloc(size_buf);
  if (buf == ((void *)0)) {
    printf("Error allocating memory\x0a");
    return (-104);
  }
  if (zipfilenamearg == 0) {
    zipok = 0;
  } else {
    int len;
    int dot_found = 0;
    zipok = 1;
    strncpy(filename_try, argv[zipfilenamearg], (256) - 1);
    filename_try[(256)] = '\x00';
    len = (int)strlen(filename_try);
    for (i = 0; i < len; i++)
      if (filename_try[i] == '.')
        dot_found = 1;
    if (dot_found == 0)
      strcat(filename_try, ".zip");
    if (opt_overwrite == 2) {
      if (check_exist_file(filename_try) == 0)
        opt_overwrite = 1;
    } else
      if (opt_overwrite == 0)
        if (check_exist_file(filename_try) != 0) {
          char rep = 0;
          do {
            char answer[128];
            int ret;
            printf("The file %s exists. Overwrite ? [y]es, [n]o, [a]ppend : ", filename_try);
            ret = scanf("%1s", answer);
            if (ret != 1) {
              exit(1);
            }
            rep = answer[0];
            if ((rep >= 'a') && (rep <= 'z'))
              rep -= 32;
          } while ((rep != 'Y') && (rep != 'N') && (rep != 'A'));
          if (rep == 'N')
            zipok = 0;
          if (rep == 'A')
            opt_overwrite = 2;
        }
  }
  if (zipok == 1) {
    zipFile zf;
    int errclose;
    zf = zipOpen64(filename_try, (opt_overwrite == 2) ? 2 : 0);
    if (zf == ((void *)0)) {
      printf("error opening %s\x0a", filename_try);
      err = ((-1));
    } else
      printf("creating %s\x0a", filename_try);
    for (i = zipfilenamearg + 1; (i < argc) && (err == (0)); i++) {
      if (!((((*(argv[i])) == '-') || ((*(argv[i])) == '/')) && ((argv[i][1] == 'o') || (argv[i][1] == 'O') || (argv[i][1] == 'a') || (argv[i][1] == 'A') || (argv[i][1] == 'p') || (argv[i][1] == 'P') || ((argv[i][1] >= '0') && (argv[i][1] <= '9'))) && (strlen(argv[i]) == 2))) {
        FILE * fin = ((void *)0);
        size_t size_read;
        const char * filenameinzip = argv[i];
        const char * savefilenameinzip;
        zip_fileinfo zi;
        unsigned long crcFile = 0;
        int zip64 = 0;
        zi.tmz_date.tm_sec = zi.tmz_date.tm_min = zi.tmz_date.tm_hour = zi.tmz_date.tm_mday = zi.tmz_date.tm_mon = zi.tmz_date.tm_year = 0;
        zi.dosDate = 0;
        zi.internal_fa = 0;
        zi.external_fa = 0;
        filetime(filenameinzip, &zi.tmz_date, &zi.dosDate);
        if ((password != ((void *)0)) && (err == (0)))
          err = getFileCrc(filenameinzip, buf, size_buf, &crcFile);
        zip64 = isLargeFile(filenameinzip);
        savefilenameinzip = filenameinzip;
        while (savefilenameinzip[0] == '\x5c' || savefilenameinzip[0] == '/') {
          savefilenameinzip++;
        }
        if (opt_exclude_path) {
          const char * tmpptr;
          const char * lastslash = 0;
          for (tmpptr = savefilenameinzip; *tmpptr; tmpptr++) {
            if (*tmpptr == '\x5c' || *tmpptr == '/') {
              lastslash = tmpptr;
            }
          }
          if (lastslash != ((void *)0)) {
            savefilenameinzip = lastslash + 1;
          }
        }
        err = zipOpenNewFileInZip3_64(zf, savefilenameinzip, &zi, ((void *)0), 0, ((void *)0), 0, ((void *)0), (opt_compress_level != 0) ? 8 : 0, opt_compress_level, 0, -15, 8, 0, password, crcFile, zip64);
        if (err != (0))
          printf("error in opening %s in zipfile\x0a", filenameinzip);
        else {
          fin = fopen64(filenameinzip, "rb");
          if (fin == ((void *)0)) {
            err = ((-1));
            printf("error in opening %s for reading\x0a", filenameinzip);
          }
        }
        if (err == (0))
          do {
            err = (0);
            size_read = fread(buf, 1, size_buf, fin);
            if (size_read < size_buf)
              if (feof(fin) == 0) {
                printf("error in reading %s\x0a", filenameinzip);
                err = ((-1));
              }
            if (size_read > 0) {
              err = zipWriteInFileInZip(zf, buf, (unsigned int)size_read);
              if (err < 0) {
                printf("error in writing %s in the zipfile\x0a", filenameinzip);
              }
            }
          } while ((err == (0)) && (size_read > 0));
        if (fin)
          fclose(fin);
        if (err < 0)
          err = ((-1));
        else {
          err = zipCloseFileInZip(zf);
          if (err != (0))
            printf("error in closing %s in the zipfile\x0a", filenameinzip);
        }
      }
    }
    errclose = zipClose(zf, ((void *)0));
    if (errclose != (0))
      printf("error in closing %s\x0a", filename_try);
  } else {
    do_help();
  }
  free(buf);
  return err;
}

abbrev «main» := sourceTU_fn_main

c_tu_end sourceTU

end Zlib.Code.contrib.minizip.Minizip
