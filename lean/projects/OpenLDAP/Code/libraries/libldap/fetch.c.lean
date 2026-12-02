import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenLDAP.Libldap.Fetch

open C99

c_tu_begin sourceTU "libraries/libldap/fetch.c"


c_typedef unsigned long size_t;

c_typedef unsigned long __uint64_t;

c_typedef long __off_t;

c_typedef long __off64_t;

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

c_pp "extern unsigned long fread(void *restrict, size_t, size_t, FILE *restrict) __attribute__((nonnull(4)));"
c_proto extern unsigned long fread(void * __ptr, size_t __size, size_t __n, FILE * __stream);

c_pp "extern void * memmove(void *, const void *, size_t) __attribute__((nothrow, nonnull(1, 2)));"
c_proto extern void * memmove(void * __dest, const void * __src, size_t __n);

c_pp "extern char * strchr(const char *, int) __attribute__((nothrow, pure, nonnull(1)));"
c_proto extern char * strchr(const char * __s, int __c);

c_pp "extern int strncasecmp(const char *, const char *, size_t) __attribute__((nothrow, pure, nonnull(1, 2)));"
c_proto extern int strncasecmp(const char * __s1, const char * __s2, size_t __n);

c_typedef unsigned long ber_len_t;

c_proto extern void * ber_memrealloc(void * p, ber_len_t s);

c_proto extern void ber_memfree(void * p);

c_proto extern char * ber_strdup(const char * arg0);

c_proto extern void ldap_pvt_hex_unescape(char * s);

c_proto extern FILE * ldif_open_url(const char * urlstr);

c_proto extern int ldif_fetch_url(const char * line, char * * value, ber_len_t * vlen);

c_fn FILE * ldif_open_url(const char * urlstr) {
  FILE * url;
  if (strncasecmp("file:", urlstr, (sizeof(("file:"))) - 1) == 0) {
    char * p;
    urlstr += (sizeof(("file:"))) - 1;
    if (urlstr[0] == '/' && urlstr[1] == '/') {
      urlstr += 2;
      if (urlstr[0] != '/') {
        return ((void *)0);
      }
    }
    p = ber_strdup(urlstr);
    if (p == ((void *)0))
      return ((void *)0);
    if ("/"[0] != '/') {
      char * s = p;
      while ((s = strchr(s, '/')))
        *s++ = "/"[0];
    }
    ldap_pvt_hex_unescape(p);
    url = fopen(p, "rb");
    ber_memfree(p);
  } else {
    url = ((void *)0);
  }
  return url;
}

c_fn int ldif_fetch_url(const char * urlstr, char * * valuep, ber_len_t * vlenp) {
  FILE * url;
  char buffer[1024];
  char * p = ((void *)0);
  size_t total;
  size_t bytes;
  *valuep = ((void *)0);
  *vlenp = 0;
  url = ldif_open_url(urlstr);
  if (url == ((void *)0)) {
    return -1;
  }
  total = 0;
  while ((bytes = fread(buffer, 1, (sizeof((buffer))), url)) != 0) {
    char * newp = ber_memrealloc(p, total + bytes + 1);
    if (newp == ((void *)0)) {
      ber_memfree(p);
      fclose(url);
      return -1;
    }
    p = newp;
    (memmove(((&p[total])), ((buffer)), ((bytes))));
    total += bytes;
  }
  fclose(url);
  if (total == 0) {
    char * newp = ber_memrealloc(p, 1);
    if (newp == ((void *)0)) {
      ber_memfree(p);
      return -1;
    }
    p = newp;
  }
  p[total] = '\x00';
  *valuep = p;
  *vlenp = total;
  return 0;
}

c_tu_end sourceTU

end OpenLDAP.Libldap.Fetch
