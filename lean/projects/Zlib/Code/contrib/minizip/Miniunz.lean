-- upstream-unit: zlib-tools contrib/minizip/miniunz.c
import C99.DSL.Code
import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace Zlib.Code.contrib.minizip.Miniunz

open C99

c_tu_begin sourceTU "miniunz.c"


c_typedef unsigned long size_t;

c_typedef unsigned long __uint64_t;

c_typedef unsigned int __mode_t;

c_typedef long __off_t;

c_typedef long __off64_t;

c_typedef long __time_t;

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

c_pp "extern unsigned long fwrite(const void *restrict, size_t, size_t, FILE *restrict) __attribute__((nonnull(4)));"
c_proto extern unsigned long fwrite(const void * __ptr, size_t __size, size_t __n, FILE * __s);

c_typedef __time_t time_t;

c_pp "extern void * malloc(size_t) __attribute__((nothrow, malloc));"
c_proto extern void * malloc(size_t __size);

c_pp "extern void free(void *) __attribute__((nothrow));"
c_proto extern void free(void * __ptr);

c_pp "extern void exit(int) __attribute__((nothrow, noreturn));"
c_proto extern void exit(int __status);

c_pp "extern void * memcpy(void *restrict, const void *restrict, size_t) __attribute__((nothrow, nonnull(1, 2)));"
c_proto extern void * memcpy(void * __dest, const void * __src, size_t __n);

c_pp "extern char * strncpy(char *restrict, const char *restrict, size_t) __attribute__((nothrow, nonnull(1, 2)));"
c_proto extern char * strncpy(char * __dest, const char * __src, size_t __n);

c_pp "extern char * strcat(char *restrict, const char *restrict) __attribute__((nothrow, nonnull(1, 2)));"
c_proto extern char * strcat(char * __dest, const char * __src);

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

c_pp "extern time_t mktime(struct tm *) __attribute__((nothrow));"
c_proto extern time_t mktime(struct tm * __tp);

c_pp "extern int * __errno_location(void) __attribute__((nothrow, const));"
c_proto extern int * __errno_location(void);

c_pp "extern int mkdir(const char *, __mode_t) __attribute__((nothrow, nonnull(1)));"
c_proto extern int mkdir(const char * __path, __mode_t __mode);

c_pp "extern int chdir(const char *) __attribute__((nothrow, nonnull(1)));"
c_proto extern int chdir(const char * __path);

c_struct utimbuf {
  __time_t actime;
  __time_t modtime;
};

c_pp "extern int utime(const char *, const struct utimbuf *) __attribute__((nothrow, nonnull(1)));"
c_proto extern int utime(const char * __file, const struct utimbuf * __file_times);

c_typedef unsigned int uInt;

c_typedef unsigned long uLong;

c_typedef void * voidp;

c_typedef unsigned long ui64_t;

c_typedef ui64_t ZPOS64_T;

c_typedef voidp unzFile;

c_struct tm_unz_s {
  int tm_sec;
  int tm_min;
  int tm_hour;
  int tm_mday;
  int tm_mon;
  int tm_year;
};

c_typedef struct tm_unz_s tm_unz;

c_struct unz_global_info64_s {
  ZPOS64_T number_entry;
  uLong size_comment;
};

c_typedef struct unz_global_info64_s unz_global_info64;

c_struct unz_file_info64_s {
  uLong version;
  uLong version_needed;
  uLong flag;
  uLong compression_method;
  uLong dosDate;
  uLong crc;
  ZPOS64_T compressed_size;
  ZPOS64_T uncompressed_size;
  uLong size_filename;
  uLong size_file_extra;
  uLong size_file_comment;
  uLong disk_num_start;
  uLong internal_fa;
  uLong external_fa;
  tm_unz tmu_date;
};

c_typedef struct unz_file_info64_s unz_file_info64;

c_proto extern unzFile unzOpen64(const void * path);

c_proto extern int unzClose(unzFile file);

c_proto extern int unzGetGlobalInfo64(unzFile file, unz_global_info64 * pglobal_info);

c_proto extern int unzGoToNextFile(unzFile file);

c_proto extern int unzLocateFile(unzFile file, const char * szFileName, int iCaseSensitivity);

c_proto extern int unzGetCurrentFileInfo64(unzFile file, unz_file_info64 * pfile_info, char * szFileName, uLong fileNameBufferSize, void * extraField, uLong extraFieldBufferSize, char * szComment, uLong commentBufferSize);

c_proto extern int unzOpenCurrentFilePassword(unzFile file, const char * password);

c_proto extern int unzCloseCurrentFile(unzFile file);

c_proto extern int unzReadCurrentFile(unzFile file, voidp buf, unsigned int len);

#[unproved]
c_fn static void change_file_date(const char * filename, uLong dosdate, tm_unz tmu_date) {
  (void)dosdate;
  struct utimbuf ut;
  struct tm newdate;
  newdate.tm_sec = tmu_date.tm_sec;
  newdate.tm_min = tmu_date.tm_min;
  newdate.tm_hour = tmu_date.tm_hour;
  newdate.tm_mday = tmu_date.tm_mday;
  newdate.tm_mon = tmu_date.tm_mon;
  if (tmu_date.tm_year > 1900)
    newdate.tm_year = tmu_date.tm_year - 1900;
  else
    newdate.tm_year = tmu_date.tm_year;
  newdate.tm_isdst = -1;
  ut.actime = ut.modtime = mktime(&newdate);
  utime(filename, &ut);
}

abbrev «change_file_date» := sourceTU_fn_change_file_date

#[unproved]
c_fn static int mymkdir(const char * dirname) {
  int ret = 0;
  ret = mkdir(dirname, 509);
  return ret;
}

abbrev «mymkdir» := sourceTU_fn_mymkdir

#[unproved]
c_fn static int makedir(const char * newdir) {
  char * buffer;
  char * p;
  size_t len = strlen(newdir);
  if (len == 0)
    return 0;
  buffer = (char *)malloc(len + 1);
  if (buffer == ((void *)0)) {
    printf("Error allocating memory\x0a");
    return (-104);
  }
  memcpy(buffer, newdir, len + 1);
  if (buffer[len - 1] == '/') {
    buffer[len - 1] = '\x00';
  }
  if (mymkdir(buffer) == 0) {
    free(buffer);
    return 1;
  }
  p = buffer + 1;
  while (1) {
    char hold;
    while (*p && *p != '\x5c' && *p != '/')
      p++;
    hold = *p;
    *p = 0;
    if ((mymkdir(buffer) == -1) && ((*__errno_location()) == 2)) {
      printf("couldn't create directory %s\x0a", buffer);
      free(buffer);
      return 0;
    }
    if (hold == 0)
      break;
    *p++ = hold;
  }
  free(buffer);
  return 1;
}

abbrev «makedir» := sourceTU_fn_makedir

#[unproved]
c_fn static void safe_path(char * out, const char * name) {
  char * start = out;
  while (*name != '\x00') {
    const char * comp = name;
    size_t len;
    while (*name != '\x00' && *name != '/' && *name != '\x5c')
      name++;
    len = (size_t)(name - comp);
    if (len == 2 && comp[0] == '.' && comp[1] == '.') {
      if (out > start)
        out.-;
      while (out > start && out[-1] != '/' && out[-1] != '\x5c')
        out.-;
    } else
      if (len != 0 && !(len == 1 && comp[0] == '.')) {
        memcpy(out, comp, len);
        out += len;
        if (*name != '\x00')
          *out++ = *name;
      }
    if (*name != '\x00')
      name++;
  }
  *out = '\x00';
}

abbrev «safe_path» := sourceTU_fn_safe_path

#[unproved]
c_fn static void do_banner(void) {
  printf("MiniUnz 1.1, demo of zLib + Unz package written by Gilles Vollant\x0a");
  printf("more info at https://www.winimage.com/zLibDll/unzip.html\x0a\x0a");
}

abbrev «do_banner» := sourceTU_fn_do_banner

#[unproved]
c_fn static void do_help(void) {
  printf("Usage : miniunz [-e] [-x] [-v] [-l] [-o] [-p password] file.zip [file_to_extr.] [-d extractdir]\x0a\x0a  -e  Extract without pathname (junk paths)\x0a  -x  Extract with pathname\x0a  -v  list files\x0a  -l  list files\x0a  -d  directory to extract into\x0a  -o  overwrite files without prompting\x0a  -p  extract encrypted file using password\x0a\x0a");
}

abbrev «do_help» := sourceTU_fn_do_help

#[unproved]
c_fn static void Display64BitsSize(ZPOS64_T n, int size_char) {
  char number[21];
  int offset = 19;
  int pos_string = 19;
  number[20] = 0;
  for (; ; ) {
    number[offset] = (char)((n % 10) + '0');
    if (number[offset] != '0')
      pos_string = offset;
    n /= 10;
    if (offset == 0)
      break;
    offset.-;
  }
  {
    int size_display_string = 19 - pos_string;
    while (size_char > size_display_string) {
      size_char.-;
      printf(" ");
    }
  }
  printf("%s", &number[pos_string]);
}

abbrev «Display64BitsSize» := sourceTU_fn_Display64BitsSize

#[unproved]
c_fn static int do_list(unzFile uf) {
  uLong i;
  unz_global_info64 gi;
  int err;
  err = unzGetGlobalInfo64(uf, &gi);
  if (err != (0))
    printf("error %d with zipfile in unzGetGlobalInfo\x0a", err);
  printf("  Length  Method     Size Ratio   Date    Time   CRC-32     Name\x0a");
  printf("  ------  ------     ---- -----   ----    ----   ------     ----\x0a");
  for (i = 0; i < gi.number_entry; i++) {
    char filename_inzip[65537];
    unz_file_info64 file_info;
    uLong ratio = 0;
    const char * string_method = "";
    char charCrypt = ' ';
    err = unzGetCurrentFileInfo64(uf, &file_info, filename_inzip, (sizeof((filename_inzip))), ((void *)0), 0, ((void *)0), 0);
    if (err != (0)) {
      printf("error %d with zipfile in unzGetCurrentFileInfo\x0a", err);
      break;
    }
    if (file_info.uncompressed_size > 0)
      ratio = (uLong)((file_info.compressed_size * 100) / file_info.uncompressed_size);
    if ((file_info.flag & 1) != 0)
      charCrypt = '*';
    if (file_info.compression_method == 0)
      string_method = "Stored";
    else
      if (file_info.compression_method == 8) {
        uInt iLevel = (uInt)((file_info.flag & 6) / 2);
        if (iLevel == 0)
          string_method = "Defl:N";
        else
          if (iLevel == 1)
            string_method = "Defl:X";
          else
            string_method = "Defl:F";
      } else
        if (file_info.compression_method == 12) {
          string_method = "BZip2 ";
        } else
          string_method = "Unkn. ";
    Display64BitsSize(file_info.uncompressed_size, 7);
    printf("  %6s%c", string_method, charCrypt);
    Display64BitsSize(file_info.compressed_size, 7);
    printf(" %3lu%%  %2.2lu-%2.2lu-%2.2lu  %2.2lu:%2.2lu  %8.8lx   %s\x0a", ratio, (uLong)file_info.tmu_date.tm_mon + 1, (uLong)file_info.tmu_date.tm_mday, (uLong)file_info.tmu_date.tm_year % 100, (uLong)file_info.tmu_date.tm_hour, (uLong)file_info.tmu_date.tm_min, (uLong)file_info.crc, filename_inzip);
    if ((i + 1) < gi.number_entry) {
      err = unzGoToNextFile(uf);
      if (err != (0)) {
        printf("error %d with zipfile in unzGoToNextFile\x0a", err);
        break;
      }
    }
  }
  return 0;
}

abbrev «do_list» := sourceTU_fn_do_list

#[unproved]
c_fn static int do_extract_currentfile(unzFile uf, const int * popt_extract_without_path, int * popt_overwrite, const char * password) {
  char filename_inzip[65537];
  char write_name[65537];
  char * filename_withoutpath;
  char * p;
  int err = (0);
  FILE * fout = ((void *)0);
  void * buf;
  uInt size_buf;
  unz_file_info64 file_info;
  err = unzGetCurrentFileInfo64(uf, &file_info, filename_inzip, (sizeof((filename_inzip))), ((void *)0), 0, ((void *)0), 0);
  if (err != (0)) {
    printf("error %d with zipfile in unzGetCurrentFileInfo\x0a", err);
    return err;
  }
  size_buf = (8192);
  buf = (void *)malloc(size_buf);
  if (buf == ((void *)0)) {
    printf("Error allocating memory\x0a");
    return (-104);
  }
  p = filename_withoutpath = filename_inzip;
  while ((*p) != '\x00') {
    if (((*p) == '/') || ((*p) == '\x5c'))
      filename_withoutpath = p + 1;
    p++;
  }
  if ((*filename_withoutpath) == '\x00') {
    safe_path(write_name, filename_inzip);
    if (((*popt_extract_without_path) == 0) && (write_name[0] != '\x00')) {
      printf("creating directory: %s\x0a", write_name);
      mymkdir(write_name);
    }
  } else {
    const char * write_filename = write_name;
    int skip = 0;
    if ((*popt_extract_without_path) == 0)
      safe_path(write_name, filename_inzip);
    else
      safe_path(write_name, filename_withoutpath);
    if (write_name[0] == '\x00') {
      printf("skipping %s: no name left to extract to\x0a", filename_inzip);
      skip = 1;
    }
    err = unzOpenCurrentFilePassword(uf, password);
    if (err != (0)) {
      printf("error %d with zipfile in unzOpenCurrentFilePassword\x0a", err);
    }
    if (((*popt_overwrite) == 0) && (err == (0))) {
      char rep = 0;
      FILE * ftestexist;
      ftestexist = fopen64(write_filename, "rb");
      if (ftestexist != ((void *)0)) {
        fclose(ftestexist);
        do {
          char answer[128];
          int ret;
          printf("The file %s exists. Overwrite ? [y]es, [n]o, [A]ll: ", write_filename);
          ret = scanf("%1s", answer);
          if (ret != 1) {
            exit(1);
          }
          rep = answer[0];
          if ((rep >= 'a') && (rep <= 'z'))
            rep -= 32;
        } while ((rep != 'Y') && (rep != 'N') && (rep != 'A'));
      }
      if (rep == 'N')
        skip = 1;
      if (rep == 'A')
        *popt_overwrite = 1;
    }
    if ((skip == 0) && (err == (0))) {
      fout = fopen64(write_filename, "wb");
      if ((fout == ((void *)0)) && ((*popt_extract_without_path) == 0)) {
        char * sep = ((void *)0);
        char * q;
        for (q = write_name; *q != '\x00'; q++)
          if (*q == '/' || *q == '\x5c')
            sep = q;
        if (sep != ((void *)0)) {
          char c = *sep;
          *sep = '\x00';
          makedir(write_name);
          *sep = c;
          fout = fopen64(write_filename, "wb");
        }
      }
      if (fout == ((void *)0)) {
        printf("error opening %s\x0a", write_filename);
      }
    }
    if (fout != ((void *)0)) {
      printf(" extracting: %s\x0a", write_filename);
      do {
        err = unzReadCurrentFile(uf, buf, size_buf);
        if (err < 0) {
          printf("error %d with zipfile in unzReadCurrentFile\x0a", err);
          break;
        }
        if (err > 0)
          if (fwrite(buf, (unsigned int)err, 1, fout) != 1) {
            printf("error in writing extracted file\x0a");
            err = ((-1));
            break;
          }
      } while (err > 0);
      if (fout)
        fclose(fout);
      if (err == 0)
        change_file_date(write_filename, file_info.dosDate, file_info.tmu_date);
    }
    if (err == (0)) {
      err = unzCloseCurrentFile(uf);
      if (err != (0)) {
        printf("error %d with zipfile in unzCloseCurrentFile\x0a", err);
      }
    } else
      unzCloseCurrentFile(uf);
  }
  free(buf);
  return err;
}

abbrev «do_extract_currentfile» := sourceTU_fn_do_extract_currentfile

#[unproved]
c_fn static int do_extract(unzFile uf, int opt_extract_without_path, int opt_overwrite, const char * password) {
  uLong i;
  unz_global_info64 gi;
  int err;
  err = unzGetGlobalInfo64(uf, &gi);
  if (err != (0)) {
    printf("error %d with zipfile in unzGetGlobalInfo\x0a", err);
    return err;
  }
  for (i = 0; i < gi.number_entry; i++) {
    err = do_extract_currentfile(uf, &opt_extract_without_path, &opt_overwrite, password);
    if (err != (0))
      break;
    if ((i + 1) < gi.number_entry) {
      err = unzGoToNextFile(uf);
      if (err != (0)) {
        printf("error %d with zipfile in unzGoToNextFile\x0a", err);
        break;
      }
    }
  }
  return err;
}

abbrev «do_extract» := sourceTU_fn_do_extract

#[unproved]
c_fn static int do_extract_onefile(unzFile uf, const char * filename, int opt_extract_without_path, int opt_overwrite, const char * password) {
  if (unzLocateFile(uf, filename, (0)) != (0)) {
    printf("file %s not found in the zipfile\x0a", filename);
    return 2;
  }
  return do_extract_currentfile(uf, &opt_extract_without_path, &opt_overwrite, password);
}

abbrev «do_extract_onefile» := sourceTU_fn_do_extract_onefile

#[unproved]
c_fn int main(int argc, char * * argv) {
  const char * zipfilename = ((void *)0);
  const char * filename_to_extract = ((void *)0);
  const char * password = ((void *)0);
  char filename_try[272] = "";
  int i;
  int ret_value = 0;
  int opt_do_list = 0;
  int opt_do_extract = 1;
  int opt_do_extract_withoutpath = 0;
  int opt_overwrite = 0;
  int opt_extractdir = 0;
  const char * dirname = ((void *)0);
  unzFile uf = ((void *)0);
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
          if ((c == 'l') || (c == 'L'))
            opt_do_list = 1;
          if ((c == 'v') || (c == 'V'))
            opt_do_list = 1;
          if ((c == 'x') || (c == 'X'))
            opt_do_extract = 1;
          if ((c == 'e') || (c == 'E'))
            opt_do_extract = opt_do_extract_withoutpath = 1;
          if ((c == 'o') || (c == 'O'))
            opt_overwrite = 1;
          if ((c == 'd') || (c == 'D')) {
            opt_extractdir = 1;
            dirname = argv[i + 1];
          }
          if (((c == 'p') || (c == 'P')) && (i + 1 < argc)) {
            password = argv[i + 1];
            i++;
          }
        }
      } else {
        if (zipfilename == ((void *)0))
          zipfilename = argv[i];
        else
          if ((filename_to_extract == ((void *)0)) && (!opt_extractdir))
            filename_to_extract = argv[i];
      }
    }
  }
  if (zipfilename != ((void *)0)) {
    strncpy(filename_try, zipfilename, (256) - 1);
    filename_try[(256)] = '\x00';
    uf = unzOpen64(zipfilename);
    if (uf == ((void *)0)) {
      strcat(filename_try, ".zip");
      uf = unzOpen64(filename_try);
    }
  }
  if (uf == ((void *)0)) {
    printf("Cannot open %s or %s.zip\x0a", zipfilename, zipfilename);
    return 1;
  }
  printf("%s opened\x0a", filename_try);
  if (opt_do_list == 1)
    ret_value = do_list(uf);
  else
    if (opt_do_extract == 1) {
      if (opt_extractdir && chdir(dirname)) {
        printf("Error changing into %s, aborting\x0a", dirname);
        exit(-1);
      }
      if (filename_to_extract == ((void *)0))
        ret_value = do_extract(uf, opt_do_extract_withoutpath, opt_overwrite, password);
      else
        ret_value = do_extract_onefile(uf, filename_to_extract, opt_do_extract_withoutpath, opt_overwrite, password);
    }
  unzClose(uf);
  return ret_value;
}

abbrev «main» := sourceTU_fn_main

c_tu_end sourceTU

end Zlib.Code.contrib.minizip.Miniunz
