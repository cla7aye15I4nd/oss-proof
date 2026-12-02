import C99.DSL
import Rtmpdump.Contract

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace Rtmpdump.Hashswf

open C99 Machine

c_spec_lib C99.Spec

c_tu_begin hashswfTU "librtmp/hashswf.c"


c_typedef unsigned long size_t;

c_typedef long ptrdiff_t;

c_typedef unsigned short __uint16_t;

c_typedef unsigned int __uint32_t;

c_typedef long __time_t;

c_typedef long __suseconds_t;

c_typedef unsigned int __socklen_t;

c_pp "extern int snprintf(char *restrict, size_t, const char *restrict, ...) __attribute__((nothrow));"
c_proto extern int snprintf(char * __s, size_t __maxlen, const char * __format, ...);

c_pp "extern int atoi(const char *) __attribute__((nothrow, pure, nonnull(1)));"
c_proto extern int atoi(const char * __nptr);

c_pp "extern long strtol(const char *restrict, char **restrict, int) __attribute__((nothrow, nonnull(1)));"
c_proto extern long strtol(const char * __nptr, char * * __endptr, int __base);

c_pp "extern inline int atoi(const char *) __attribute__((pure, nonnull(1), gnu_inline, nothrow));"
c_pp "extern inline __attribute__((gnu_inline)) int atoi(const char * __nptr) {"
c_pp "  return (int)strtol(__nptr, (char * *)((void *)0), 10);"
c_pp "}"

c_fn static inline __uint16_t __bswap_16(__uint16_t __bsx) {
  return ((__uint16_t)((((__bsx) >> 8) & 255) | (((__bsx) & 255) << 8)));
}

c_struct timeval {
  __time_t tv_sec;
  __suseconds_t tv_usec;
};

c_pp "extern void * memcpy(void *restrict, const void *restrict, size_t) __attribute__((nothrow, nonnull(1, 2)));"
c_proto extern void * memcpy(void * __dest, const void * __src, size_t __n);

c_pp "extern void * memset(void *, int, size_t) __attribute__((nothrow, nonnull(1)));"
c_proto extern void * memset(void * __s, int __c, size_t __n);

c_pp "extern void * memchr(const void *, int, size_t) __attribute__((nothrow, pure, nonnull(1)));"
c_proto extern void * memchr(const void * __s, int __c, size_t __n);

c_pp "extern char * strncpy(char *restrict, const char *restrict, size_t) __attribute__((nothrow, nonnull(1, 2)));"
c_proto extern char * strncpy(char * __dest, const char * __src, size_t __n);

c_pp "extern int strncmp(const char *, const char *, size_t) __attribute__((nothrow, pure, nonnull(1, 2)));"
c_proto extern int strncmp(const char * __s1, const char * __s2, size_t __n);

c_pp "extern char * strchr(const char *, int) __attribute__((nothrow, pure, nonnull(1)));"
c_proto extern char * strchr(const char * __s, int __c);

c_pp "extern char * strrchr(const char *, int) __attribute__((nothrow, pure, nonnull(1)));"
c_proto extern char * strrchr(const char * __s, int __c);

c_pp "extern int strncasecmp(const char *, const char *, size_t) __attribute__((nothrow, pure, nonnull(1, 2)));"
c_proto extern int strncasecmp(const char * __s1, const char * __s2, size_t __n);

c_typedef __socklen_t socklen_t;

c_enum __socket_type {
  SOCK_STREAM = 1,
  SOCK_DGRAM = 2,
  SOCK_RAW = 3,
  SOCK_RDM = 4,
  SOCK_SEQPACKET = 5,
  SOCK_DCCP = 6,
  SOCK_PACKET = 10,
  SOCK_CLOEXEC = 524288,
  SOCK_NONBLOCK = 2048
};

c_typedef unsigned short sa_family_t;

c_struct sockaddr {
  sa_family_t sa_family;
  char sa_data[14];
};

c_pp "extern int socket(int, int, int) __attribute__((nothrow));"
c_proto extern int socket(int __domain, int __type, int __protocol);

c_proto extern int connect(int __fd, const struct sockaddr * __addr, socklen_t __len);

c_pp "extern int setsockopt(int, int, int, const void *, socklen_t) __attribute__((nothrow));"
c_proto extern int setsockopt(int __fd, int __level, int __optname, const void * __optval, socklen_t __optlen);

c_typedef __uint16_t uint16_t;

c_typedef __uint32_t uint32_t;

c_typedef uint32_t in_addr_t;

c_struct in_addr {
  in_addr_t s_addr;
};

c_enum {
  IPPROTO_IP = 0,
  IPPROTO_ICMP = 1,
  IPPROTO_IGMP = 2,
  IPPROTO_IPIP = 4,
  IPPROTO_TCP = 6,
  IPPROTO_EGP = 8,
  IPPROTO_PUP = 12,
  IPPROTO_UDP = 17,
  IPPROTO_IDP = 22,
  IPPROTO_TP = 29,
  IPPROTO_DCCP = 33,
  IPPROTO_IPV6 = 41,
  IPPROTO_RSVP = 46,
  IPPROTO_GRE = 47,
  IPPROTO_ESP = 50,
  IPPROTO_AH = 51,
  IPPROTO_MTP = 92,
  IPPROTO_BEETPH = 94,
  IPPROTO_ENCAP = 98,
  IPPROTO_PIM = 103,
  IPPROTO_COMP = 108,
  IPPROTO_L2TP = 115,
  IPPROTO_SCTP = 132,
  IPPROTO_UDPLITE = 136,
  IPPROTO_MPLS = 137,
  IPPROTO_ETHERNET = 143,
  IPPROTO_RAW = 255,
  IPPROTO_MPTCP = 262,
  IPPROTO_MAX
};

c_typedef uint16_t in_port_t;

c_struct sockaddr_in {
  sa_family_t sin_family;
  in_port_t sin_port;
  struct in_addr sin_addr;
  unsigned char sin_zero[8];
};

c_struct hostent {
  char * h_name;
  char * * h_aliases;
  int h_addrtype;
  int h_length;
  char * * h_addr_list;
};

c_proto extern struct hostent * gethostbyname(const char * __name);

c_pp "extern in_addr_t inet_addr(const char *) __attribute__((nothrow));"
c_proto extern in_addr_t inet_addr(const char * __cp);

c_struct RTMPSockBuf {
  int sb_socket;
  int sb_size;
  char * sb_start;
  char sb_buf[16384];
  int sb_timedout;
  void * sb_ssl;
};

c_typedef struct RTMPSockBuf RTMPSockBuf;

c_proto int RTMPSockBuf_Fill(RTMPSockBuf * sb);

c_proto int RTMPSockBuf_Send(RTMPSockBuf * sb, const char * buf, int len);

c_proto int RTMPSockBuf_Close(RTMPSockBuf * sb);

c_proto int RTMP_HashSWF(const char * url, unsigned int * size, unsigned char * hash, int age);

c_enum {
  RTMP_LOGCRIT = 0,
  RTMP_LOGERROR,
  RTMP_LOGWARNING,
  RTMP_LOGINFO,
  RTMP_LOGDEBUG,
  RTMP_LOGDEBUG2,
  RTMP_LOGALL
};

c_proto void RTMP_Log(int level, const char * format, ...);

c_typedef enum { HTTPRES_OK, HTTPRES_OK_NOT_MODIFIED, HTTPRES_NOT_FOUND, HTTPRES_BAD_REQUEST, HTTPRES_SERVER_ERROR, HTTPRES_REDIRECTED, HTTPRES_LOST_CONNECTION } HTTPResult;

c_struct HTTP_ctx {
  char * date;
  int size;
  int status;
  void * data;
};

c_typedef_fn size_t HTTP_read_callback(void *, size_t, size_t, void *);

c_proto HTTPResult HTTP_get(struct HTTP_ctx * http, const char * url, HTTP_read_callback * cb);

c_fn HTTPResult HTTP_get(struct HTTP_ctx * http, const char * url, HTTP_read_callback * cb) {
  char * host;
  char * path;
  char * p1;
  char * p2;
  char hbuf[256];
  int port = 80;
  int hlen;
  long flen = 0;
  int rc;
  int i;
  int len_known;
  HTTPResult ret = HTTPRES_OK;
  struct sockaddr_in sa;
  RTMPSockBuf sb = { 0, 0, 0, { 0 }, 0, 0 };
  http->status = -1;
  memset(&sa, 0, (sizeof(struct sockaddr_in)));
  sa.sin_family = 2;
  if (strncasecmp(url, "http", 4))
    return HTTPRES_BAD_REQUEST;
  if (url[4] == 's') {
    return HTTPRES_BAD_REQUEST;
  }
  p1 = strchr(url + 4, ':');
  if (!p1 || strncmp(p1, "://", 3))
    return HTTPRES_BAD_REQUEST;
  host = p1 + 3;
  path = strchr(host, '/');
  if (!path || (size_t)(path - host) >= (sizeof((hbuf))))
    return HTTPRES_BAD_REQUEST;
  hlen = (int)(path - host);
  memcpy(hbuf, host, (size_t)hlen);
  hbuf[hlen] = '\x00';
  host = hbuf;
  p1 = strrchr(host, ':');
  if (p1) {
    *p1++ = '\x00';
    port = atoi(p1);
  }
  sa.sin_addr.s_addr = inet_addr(host);
  if (sa.sin_addr.s_addr == ((in_addr_t)4294967295U)) {
    struct hostent * hp = gethostbyname(host);
    if (!hp || !hp->h_addr_list[0])
      return HTTPRES_LOST_CONNECTION;
    sa.sin_addr = *(struct in_addr *)hp->h_addr_list[0];
  }
  sa.sin_port = __bswap_16(port);
  sb.sb_socket = socket(2, SOCK_STREAM, IPPROTO_TCP);
  if (sb.sb_socket == -1)
    return HTTPRES_LOST_CONNECTION;
  {
    int n;
    if (path - url < 0 || path - url > 2147483647 - 1) {
      ret = HTTPRES_BAD_REQUEST;
      goto leave;
    }
    i = snprintf(sb.sb_buf, (sizeof((sb.sb_buf))), "GET %s HTTP/1.0\x0d\x0aUser-Agent: %s\x0d\x0aHost: %s\x0d\x0aReferer: %.*s\x0d\x0a", path, "Mozilla/5.0", host, (int)(path - url + 1), url);
    if (i < 0 || (size_t)i >= (sizeof((sb.sb_buf)))) {
      ret = HTTPRES_BAD_REQUEST;
      goto leave;
    }
    if (http->date && http->date[0]) {
      n = snprintf(sb.sb_buf + i, (sizeof((sb.sb_buf))) - (size_t)i, "If-Modified-Since: %s\x0d\x0a", http->date);
      if (n < 0 || (size_t)n >= (sizeof((sb.sb_buf))) - (size_t)i) {
        ret = HTTPRES_BAD_REQUEST;
        goto leave;
      }
      i += n;
    }
    n = snprintf(sb.sb_buf + i, (sizeof((sb.sb_buf))) - (size_t)i, "\x0d\x0a");
    if (n < 0 || (size_t)n >= (sizeof((sb.sb_buf))) - (size_t)i) {
      ret = HTTPRES_BAD_REQUEST;
      goto leave;
    }
    i += n;
  }
  if (connect(sb.sb_socket, (struct sockaddr *)&sa, (sizeof(struct sockaddr))) < 0) {
    ret = HTTPRES_LOST_CONNECTION;
    goto leave;
  }
  RTMPSockBuf_Send(&sb, sb.sb_buf, i);
  {
    struct timeval tv = { 5, 0 };
    if (setsockopt(sb.sb_socket, 1, 20, (char *)&tv, (sizeof((tv))))) {
      RTMP_Log(RTMP_LOGERROR, "%s, Setting socket timeout to %ds failed!", __FUNCTION__, 5);
    }
  }
  sb.sb_size = 0;
  sb.sb_timedout = 0;
  if (RTMPSockBuf_Fill(&sb) < 1) {
    ret = HTTPRES_LOST_CONNECTION;
    goto leave;
  }
  if (sb.sb_size < 6 || strncmp(sb.sb_buf, "HTTP/1", 6)) {
    ret = HTTPRES_BAD_REQUEST;
    goto leave;
  }
  p1 = memchr(sb.sb_buf, '\x0a', (size_t)sb.sb_size);
  if (!p1) {
    ret = HTTPRES_BAD_REQUEST;
    goto leave;
  }
  p2 = memchr(sb.sb_buf, ' ', (size_t)(p1 - sb.sb_buf));
  if (!p2 || p2 + 1 >= p1) {
    ret = HTTPRES_BAD_REQUEST;
    goto leave;
  }
  rc = atoi(p2 + 1);
  http->status = rc;
  if (rc >= 300) {
    if (rc == 304) {
      ret = HTTPRES_OK_NOT_MODIFIED;
      goto leave;
    } else
      if (rc == 404)
        ret = HTTPRES_NOT_FOUND;
      else
        if (rc >= 500)
          ret = HTTPRES_SERVER_ERROR;
        else
          if (rc >= 400)
            ret = HTTPRES_BAD_REQUEST;
          else
            ret = HTTPRES_REDIRECTED;
  }
  sb.sb_start = p1 + 1;
  sb.sb_size -= (int)(sb.sb_start - sb.sb_buf);
  while (sb.sb_size > 0 && (p2 = memchr(sb.sb_start, '\x0d', (size_t)sb.sb_size))) {
    ptrdiff_t linelen = p2 - sb.sb_start;
    if (*sb.sb_start == '\x0d') {
      if (sb.sb_size < 2) {
        ret = HTTPRES_BAD_REQUEST;
        goto leave;
      }
      sb.sb_start += 2;
      sb.sb_size -= 2;
      break;
    } else
      if (linelen >= (ptrdiff_t)((sizeof(("Content-Length: "))) - 1) && !strncasecmp(sb.sb_start, "Content-Length: ", (sizeof(("Content-Length: "))) - 1)) {
        *p2 = '\x00';
        flen = strtol(sb.sb_start + (sizeof(("Content-Length: "))) - 1, ((void *)0), 10);
        if (flen < 1 || flen > 2147483647) {
          ret = HTTPRES_BAD_REQUEST;
          goto leave;
        }
      } else
        if (linelen >= (ptrdiff_t)((sizeof(("Last-Modified: "))) - 1) && !strncasecmp(sb.sb_start, "Last-Modified: ", (sizeof(("Last-Modified: "))) - 1)) {
          *p2 = '\x00';
          if (http->date) {
            strncpy(http->date, sb.sb_start + (sizeof(("Last-Modified: "))) - 1, 64 - 1);
            http->date[64 - 1] = '\x00';
          }
        }
    if (linelen + 2 > sb.sb_size) {
      ret = HTTPRES_BAD_REQUEST;
      goto leave;
    }
    p2 += 2;
    sb.sb_size -= (int)(p2 - sb.sb_start);
    sb.sb_start = p2;
    if (sb.sb_size < 1) {
      if (RTMPSockBuf_Fill(&sb) < 1) {
        ret = HTTPRES_LOST_CONNECTION;
        goto leave;
      }
    }
  }
  len_known = flen > 0;
  while ((!len_known || flen > 0) && (sb.sb_size > 0 || RTMPSockBuf_Fill(&sb) > 0)) {
    cb(sb.sb_start, 1, sb.sb_size, http->data);
    if (len_known)
      flen -= sb.sb_size;
    if (sb.sb_size > 2147483647 - http->size) {
      ret = HTTPRES_SERVER_ERROR;
      goto leave;
    }
    http->size += sb.sb_size;
    sb.sb_size = 0;
  }
  if (flen > 0)
    ret = HTTPRES_LOST_CONNECTION;
  leave:
  RTMPSockBuf_Close(&sb);
  return ret;
}

c_fn int RTMP_HashSWF(const char * url, unsigned int * size, unsigned char * hash, int age)
  requires true;
  modifies nothing;
  ensures ret == -1;
{
  return -1;
}

c_tu_end hashswfTU

end Rtmpdump.Hashswf
