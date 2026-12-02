import C99.DSL
import Rtmpdump.Contract

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace Rtmpdump.Parseurl

open C99 Machine

c_spec_lib C99.Spec
c_spec_pred parse_playpath_pre [tags, owned, m] := Rtmpdump.Spec.ParsePlaypathPre
c_spec_pred parse_playpath_post [tags, m, m'] := Rtmpdump.Spec.ParsePlaypathPost
c_spec_pred parse_playpath_mod [m] := Rtmpdump.Spec.ParsePlaypathMod
c_spec_pred parse_url_pre [tags, owned, m] := Rtmpdump.Spec.ParseURLPre
c_spec_pred parse_url_post [tags, m, m'] := Rtmpdump.Spec.ParseURLPost
c_spec_pred parse_url_mod [owned, m] := Rtmpdump.Spec.ParseURLMod

c_tu_begin parseurlTU "librtmp/parseurl.c"


c_typedef unsigned long size_t;

c_typedef long ptrdiff_t;

c_pp "extern int atoi(const char *) __attribute__((nothrow, pure, nonnull(1)));"
c_proto extern int atoi(const char * __nptr);

c_pp "extern long strtol(const char *restrict, char **restrict, int) __attribute__((nothrow, nonnull(1)));"
c_proto extern long strtol(const char * __nptr, char * * __endptr, int __base);

c_pp "extern inline int atoi(const char *) __attribute__((pure, nonnull(1), gnu_inline, nothrow));"
c_pp "extern inline __attribute__((gnu_inline)) int atoi(const char * __nptr) {"
c_pp "  return (int)strtol(__nptr, (char * *)((void *)0), 10);"
c_pp "}"

c_pp "extern void * malloc(size_t) __attribute__((nothrow, malloc));"
c_proto extern void * malloc(size_t __size);

c_pp "extern char * strcpy(char *restrict, const char *restrict) __attribute__((nothrow, nonnull(1, 2)));"
c_proto extern char * strcpy(char * __dest, const char * __src);

c_pp "extern int strncmp(const char *, const char *, size_t) __attribute__((nothrow, pure, nonnull(1, 2)));"
c_proto extern int strncmp(const char * __s1, const char * __s2, size_t __n);

c_pp "extern char * strchr(const char *, int) __attribute__((nothrow, pure, nonnull(1)));"
c_proto extern char * strchr(const char * __s, int __c);

c_pp "extern char * strstr(const char *, const char *) __attribute__((nothrow, pure, nonnull(1, 2)));"
c_proto extern char * strstr(const char * __haystack, const char * __needle);

c_pp "extern unsigned long strlen(const char *) __attribute__((nothrow, pure, nonnull(1)));"
c_proto extern unsigned long strlen(const char * __s);

c_pp "extern int strncasecmp(const char *, const char *, size_t) __attribute__((nothrow, pure, nonnull(1, 2)));"
c_proto extern int strncasecmp(const char * __s1, const char * __s2, size_t __n);

c_struct AVal {
  char * av_val;
  int av_len;
};

c_typedef struct AVal AVal;

c_proto int RTMP_ParseURL(const char * url, int * protocol, AVal * host, unsigned int * port, AVal * playpath, AVal * app);

c_proto void RTMP_ParsePlaypath(AVal * in, AVal * out);

c_pp "extern int sscanf(const char *restrict, const char *restrict, ...) __attribute__((nothrow));"
c_proto extern int sscanf(const char * __s, const char * __format, ...);

c_pp "extern int sscanf(const char *restrict, const char *restrict, ...) __asm__(\"__isoc99_sscanf\") __attribute__((nothrow));"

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

c_fn int RTMP_ParseURL(const char * url, int * protocol, AVal * host, unsigned int * port, AVal * playpath, AVal * app)
  requires parse_url_pre(url, protocol, host, port, playpath, app);
  modifies parse_url_mod(protocol, host, port, playpath, app);
  ensures parse_url_post(playpath, ret);
{
  char * p;
  char * end;
  char * col;
  char * ques;
  char * slash;
  RTMP_Log(RTMP_LOGDEBUG, "Parsing...");
  *protocol = 0;
  *port = 0;
  playpath->av_len = 0;
  playpath->av_val = ((void *)0);
  app->av_len = 0;
  app->av_val = ((void *)0);
  p = strstr(url, "://");
  if (!p) {
    RTMP_Log(RTMP_LOGERROR, "RTMP URL: No :// in url!");
    return 0;
  }
  {
    size_t len = (size_t)(p - url);
    if (len == 4 && strncasecmp(url, "rtmp", 4) == 0)
      *protocol = 0;
    else
      if (len == 5 && strncasecmp(url, "rtmpt", 5) == 0)
        *protocol = 1;
      else
        if (len == 5 && strncasecmp(url, "rtmps", 5) == 0)
          *protocol = 4;
        else
          if (len == 5 && strncasecmp(url, "rtmpe", 5) == 0)
            *protocol = 2;
          else
            if (len == 5 && strncasecmp(url, "rtmfp", 5) == 0)
              *protocol = 8;
            else
              if (len == 6 && strncasecmp(url, "rtmpte", 6) == 0)
                *protocol = (1 | 2);
              else
                if (len == 6 && strncasecmp(url, "rtmpts", 6) == 0)
                  *protocol = (1 | 4);
                else {
                  RTMP_Log(RTMP_LOGWARNING, "Unknown protocol!\x0a");
                  goto parsehost;
                }
  }
  RTMP_Log(RTMP_LOGDEBUG, "Parsed protocol: %d", *protocol);
  parsehost:
  p += 3;
  if (*p == 0) {
    RTMP_Log(RTMP_LOGWARNING, "No hostname in URL!");
    return 0;
  }
  end = p + strlen(p);
  col = strchr(p, ':');
  ques = strchr(p, '?');
  slash = strchr(p, '/');
  {
    ptrdiff_t hostlen;
    if (slash)
      hostlen = slash - p;
    else
      hostlen = end - p;
    if (col && col - p < hostlen)
      hostlen = col - p;
    if (hostlen < 256) {
      host->av_val = p;
      host->av_len = (int)hostlen;
      RTMP_Log(RTMP_LOGDEBUG, "Parsed host    : %.*s", (int)hostlen, host->av_val);
    } else {
      RTMP_Log(RTMP_LOGWARNING, "Hostname exceeds 255 characters!");
    }
    p += hostlen;
  }
  if (*p == ':') {
    unsigned int p2;
    p++;
    p2 = atoi(p);
    if (p2 > 65535) {
      RTMP_Log(RTMP_LOGWARNING, "Invalid port number!");
    } else {
      *port = p2;
    }
  }
  if (!slash) {
    RTMP_Log(RTMP_LOGWARNING, "No application or playpath in URL!");
    return 1;
  }
  p = slash + 1;
  {
    char * slash2;
    char * slash3 = ((void *)0);
    char * slash4 = ((void *)0);
    ptrdiff_t applen;
    ptrdiff_t appnamelen;
    slash2 = strchr(p, '/');
    if (slash2)
      slash3 = strchr(slash2 + 1, '/');
    if (slash3)
      slash4 = strchr(slash3 + 1, '/');
    applen = end - p;
    appnamelen = applen;
    if (ques && ques >= p && strstr(p, "slist=")) {
      appnamelen = ques - p;
    } else
      if (strncmp(p, "ondemand/", 9) == 0) {
        applen = 8;
        appnamelen = 8;
      } else {
        if (slash4)
          appnamelen = slash4 - p;
        else
          if (slash3)
            appnamelen = slash3 - p;
          else
            if (slash2)
              appnamelen = slash2 - p;
        applen = appnamelen;
      }
    if (applen > 2147483647)
      return 0;
    app->av_val = p;
    app->av_len = (int)applen;
    RTMP_Log(RTMP_LOGDEBUG, "Parsed app     : %.*s", (int)applen, p);
    p += appnamelen;
  }
  if (*p == '/')
    p++;
  if (end - p) {
    AVal av;
    if (end - p > 2147483647)
      return 0;
    av.av_val = p;
    av.av_len = (int)(end - p);
    RTMP_ParsePlaypath(&av, playpath);
  }
  return 1;
}

c_fn void RTMP_ParsePlaypath(AVal * in, AVal * out)
  requires parse_playpath_pre(in, out);
  modifies parse_playpath_mod(out);
  ensures parse_playpath_post(out);
{
  int addMP4 = 0;
  int addMP3 = 0;
  int subExt = 0;
  const char * playpath = in->av_val;
  const char * temp;
  const char * q;
  const char * ext = ((void *)0);
  const char * ppstart = playpath;
  char * streamname;
  char * destptr;
  char * p;
  int pplen = in->av_len;
  out->av_val = ((void *)0);
  out->av_len = 0;
  if (!playpath || pplen <= 0)
    return;
  {
    size_t slen = strlen(playpath);
    if ((size_t)pplen > slen) {
      if (slen > (size_t)(2147483647 - 5))
        return;
      pplen = (int)slen;
    }
  }
  if ((*ppstart == '?') && (temp = strstr(ppstart, "slist=")) != 0) {
    size_t slen;
    ppstart = temp + 6;
    slen = strlen(ppstart);
    temp = strchr(ppstart, '&');
    if (temp) {
      slen = (size_t)(temp - ppstart);
    }
    if (slen > (size_t)(2147483647 - 5))
      return;
    pplen = (int)slen;
  }
  if (pplen > 2147483647 - 5)
    return;
  q = strchr(ppstart, '?');
  if (pplen >= 4) {
    if (q) {
      if (q - ppstart >= 4 && q - ppstart <= pplen)
        ext = q - 4;
    } else
      ext = &ppstart[pplen - 4];
    if (ext) {
      if ((strncmp(ext, ".f4v", 4) == 0) || (strncmp(ext, ".mp4", 4) == 0)) {
        addMP4 = 1;
        subExt = 1;
      } else
        if ((ppstart == playpath) && (strncmp(ext, ".flv", 4) == 0)) {
          subExt = 1;
        } else
          if (strncmp(ext, ".mp3", 4) == 0) {
            addMP3 = 1;
            subExt = 1;
          }
    }
  }
  streamname = (char *)malloc((size_t)pplen + 4 + 1);
  if (!streamname)
    return;
  destptr = streamname;
  if (addMP4) {
    if (strncmp(ppstart, "mp4:", 4)) {
      strcpy(destptr, "mp4:");
      destptr += 4;
    } else {
      subExt = 0;
    }
  } else
    if (addMP3) {
      if (strncmp(ppstart, "mp3:", 4)) {
        strcpy(destptr, "mp3:");
        destptr += 4;
      } else {
        subExt = 0;
      }
    }
  for (p = (char *)ppstart; pplen > 0; ) {
    if (subExt && p == ext && pplen >= 4) {
      p += 4;
      pplen -= 4;
      continue;
    }
    if (*p == '%' && pplen >= 3) {
      unsigned int c = 0;
      if (sscanf(p + 1, "%02x", &c) == 1) {
        *destptr++ = (char)c;
        pplen -= 3;
        p += 3;
        continue;
      }
    }
    *destptr++ = *p++;
    pplen.-;
  }
  *destptr = '\x00';
  out->av_val = streamname;
  out->av_len = (int)(destptr - streamname);
}

c_tu_end parseurlTU

end Rtmpdump.Parseurl
