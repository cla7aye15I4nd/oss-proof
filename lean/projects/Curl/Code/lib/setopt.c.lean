import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace Curl.Lib.Setopt

open C99

c_tu_begin sourceTU "lib/setopt.c"

c_include "stdarg.h"


c_typedef unsigned char __uint8_t;

c_typedef unsigned short __uint16_t;

c_typedef unsigned int __uint32_t;

c_typedef long __int64_t;

c_typedef unsigned long __uint64_t;

c_typedef long __off_t;

c_typedef long __off64_t;

c_typedef long __time_t;

c_typedef unsigned int __socklen_t;

c_typedef unsigned long size_t;

c_typedef __time_t time_t;

c_struct __pthread_internal_list {
  struct __pthread_internal_list * __prev;
  struct __pthread_internal_list * __next;
};

c_typedef struct __pthread_internal_list __pthread_list_t;

c_struct __pthread_mutex_s {
  int __lock;
  unsigned int __count;
  int __owner;
  unsigned int __nusers;
  int __kind;
  short __spins;
  short __unused;
  __pthread_list_t __list;
};

c_typedef union {
  struct __pthread_mutex_s __data;
  char __size[40];
  long __align;
} pthread_mutex_t;

c_typedef __int64_t int64_t;

c_typedef __socklen_t socklen_t;

c_typedef unsigned short sa_family_t;

c_pp "struct __attribute__((may_alias)) sockaddr;"
c_struct sockaddr {
  sa_family_t sa_family;
  char sa_data[14];
};

c_typedef socklen_t curl_socklen_t;

c_typedef long curl_off_t;

c_fwd struct __va_list_tag;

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

c_global extern FILE * stderr;

c_pp "extern unsigned long fread(void *restrict, size_t, size_t, FILE *restrict) __attribute__((nonnull(4)));"
c_proto extern unsigned long fread(void * __ptr, size_t __size, size_t __n, FILE * __stream);

c_pp "extern unsigned long fwrite(const void *restrict, size_t, size_t, FILE *restrict) __attribute__((nonnull(4)));"
c_proto extern unsigned long fwrite(const void * __ptr, size_t __size, size_t __n, FILE * __s);

c_typedef __uint8_t uint8_t;

c_typedef __uint16_t uint16_t;

c_typedef __uint32_t uint32_t;

c_typedef __uint64_t uint64_t;

c_pp "extern void * memcpy(void *restrict, const void *restrict, size_t) __attribute__((nothrow, nonnull(1, 2)));"
c_proto extern void * memcpy(void * __dest, const void * __src, size_t __n);

c_pp "extern void * memset(void *, int, size_t) __attribute__((nothrow, nonnull(1)));"
c_proto extern void * memset(void * __s, int __c, size_t __n);

c_pp "extern int strcmp(const char *, const char *) __attribute__((nothrow, pure, nonnull(1, 2)));"
c_proto extern int strcmp(const char * __s1, const char * __s2);

c_pp "extern char * strchr(const char *, int) __attribute__((nothrow, pure, nonnull(1)));"
c_proto extern char * strchr(const char * __s, int __c);

c_pp "extern unsigned long strlen(const char *) __attribute__((nothrow, pure, nonnull(1)));"
c_proto extern unsigned long strlen(const char * __s);

c_typedef unsigned int curl_bit;

c_proto unsigned short curlx_sltous(long slnum);

c_proto size_t curlx_sotouz_range(curl_off_t sonum, size_t uzmin, size_t uzmax);

c_typedef void * (*curl_malloc_callback)(size_t);

c_typedef void (*curl_free_callback)(void *);

c_typedef char * (*curl_strdup_callback)(const char *);

c_global extern curl_malloc_callback Curl_cmalloc;

c_global extern curl_free_callback Curl_cfree;

c_global extern curl_strdup_callback Curl_cstrdup;

c_typedef void CURL;

c_typedef int curl_socket_t;

c_typedef enum { CURLSSLBACKEND_NONE = 0, CURLSSLBACKEND_OPENSSL = 1, CURLSSLBACKEND_GNUTLS = 2, CURLSSLBACKEND_NSS = 3, CURLSSLBACKEND_OBSOLETE4 = 4, CURLSSLBACKEND_GSKIT = 5, CURLSSLBACKEND_POLARSSL = 6, CURLSSLBACKEND_WOLFSSL = 7, CURLSSLBACKEND_SCHANNEL = 8, CURLSSLBACKEND_SECURETRANSPORT = 9, CURLSSLBACKEND_AXTLS = 10, CURLSSLBACKEND_MBEDTLS = 11, CURLSSLBACKEND_MESALINK = 12, CURLSSLBACKEND_BEARSSL = 13, CURLSSLBACKEND_RUSTLS = 14 } curl_sslbackend;

c_fwd struct curl_slist;

c_struct curl_httppost {
  struct curl_httppost * next;
  char * name;
  long namelength;
  char * contents;
  long contentslength;
  char * buffer;
  long bufferlength;
  char * contenttype;
  struct curl_slist * contentheader;
  struct curl_httppost * more;
  long flags;
  char * showfilename;
  void * userp;
  curl_off_t contentlen;
};

c_typedef int (*curl_progress_callback)(void *, double, double, double, double);

c_typedef int (*curl_xferinfo_callback)(void *, curl_off_t, curl_off_t, curl_off_t, curl_off_t);

c_typedef size_t (*curl_write_callback)(char *, size_t, size_t, void *);

c_typedef int (*curl_resolver_start_callback)(void *, void *, void *);

c_typedef long (*curl_chunk_bgn_callback)(const void *, void *, int);

c_typedef long (*curl_chunk_end_callback)(void *);

c_typedef int (*curl_fnmatch_callback)(void *, const char *, const char *);

c_typedef int (*curl_seek_callback)(void *, curl_off_t, int);

c_typedef size_t (*curl_read_callback)(char *, size_t, size_t, void *);

c_typedef int (*curl_trailer_callback)(struct curl_slist * *, void *);

c_typedef enum { CURLSOCKTYPE_IPCXN, CURLSOCKTYPE_ACCEPT, CURLSOCKTYPE_LAST } curlsocktype;

c_typedef int (*curl_sockopt_callback)(void *, curl_socket_t, curlsocktype);

c_struct curl_sockaddr {
  int family;
  int socktype;
  int protocol;
  unsigned int addrlen;
  struct sockaddr addr;
};

c_typedef curl_socket_t (*curl_opensocket_callback)(void *, curlsocktype, struct curl_sockaddr *);

c_typedef int (*curl_closesocket_callback)(void *, curl_socket_t);

c_typedef enum { CURLIOE_OK, CURLIOE_UNKNOWNCMD, CURLIOE_FAILRESTART, CURLIOE_LAST } curlioerr;

c_typedef curlioerr (*curl_ioctl_callback)(CURL *, int, void *);

c_typedef enum { CURLINFO_TEXT = 0, CURLINFO_HEADER_IN, CURLINFO_HEADER_OUT, CURLINFO_DATA_IN, CURLINFO_DATA_OUT, CURLINFO_SSL_DATA_IN, CURLINFO_SSL_DATA_OUT, CURLINFO_END } curl_infotype;

c_typedef int (*curl_debug_callback)(CURL *, curl_infotype, char *, size_t, void *);

c_typedef int (*curl_prereq_callback)(void *, char *, char *, int, int);

c_typedef enum { CURLE_OK = 0, CURLE_UNSUPPORTED_PROTOCOL, CURLE_FAILED_INIT, CURLE_URL_MALFORMAT, CURLE_NOT_BUILT_IN, CURLE_COULDNT_RESOLVE_PROXY, CURLE_COULDNT_RESOLVE_HOST, CURLE_COULDNT_CONNECT, CURLE_WEIRD_SERVER_REPLY, CURLE_REMOTE_ACCESS_DENIED, CURLE_FTP_ACCEPT_FAILED, CURLE_FTP_WEIRD_PASS_REPLY, CURLE_FTP_ACCEPT_TIMEOUT, CURLE_FTP_WEIRD_PASV_REPLY, CURLE_FTP_WEIRD_227_FORMAT, CURLE_FTP_CANT_GET_HOST, CURLE_HTTP2, CURLE_FTP_COULDNT_SET_TYPE, CURLE_PARTIAL_FILE, CURLE_FTP_COULDNT_RETR_FILE, CURLE_OBSOLETE20, CURLE_QUOTE_ERROR, CURLE_HTTP_RETURNED_ERROR, CURLE_WRITE_ERROR, CURLE_OBSOLETE24, CURLE_UPLOAD_FAILED, CURLE_READ_ERROR, CURLE_OUT_OF_MEMORY, CURLE_OPERATION_TIMEDOUT, CURLE_OBSOLETE29, CURLE_FTP_PORT_FAILED, CURLE_FTP_COULDNT_USE_REST, CURLE_OBSOLETE32, CURLE_RANGE_ERROR, CURLE_OBSOLETE34, CURLE_SSL_CONNECT_ERROR, CURLE_BAD_DOWNLOAD_RESUME, CURLE_FILE_COULDNT_READ_FILE, CURLE_LDAP_CANNOT_BIND, CURLE_LDAP_SEARCH_FAILED, CURLE_OBSOLETE40, CURLE_OBSOLETE41, CURLE_ABORTED_BY_CALLBACK, CURLE_BAD_FUNCTION_ARGUMENT, CURLE_OBSOLETE44, CURLE_INTERFACE_FAILED, CURLE_OBSOLETE46, CURLE_TOO_MANY_REDIRECTS, CURLE_UNKNOWN_OPTION, CURLE_SETOPT_OPTION_SYNTAX, CURLE_OBSOLETE50, CURLE_OBSOLETE51, CURLE_GOT_NOTHING, CURLE_SSL_ENGINE_NOTFOUND, CURLE_SSL_ENGINE_SETFAILED, CURLE_SEND_ERROR, CURLE_RECV_ERROR, CURLE_OBSOLETE57, CURLE_SSL_CERTPROBLEM, CURLE_SSL_CIPHER, CURLE_PEER_FAILED_VERIFICATION, CURLE_BAD_CONTENT_ENCODING, CURLE_OBSOLETE62, CURLE_FILESIZE_EXCEEDED, CURLE_USE_SSL_FAILED, CURLE_SEND_FAIL_REWIND, CURLE_SSL_ENGINE_INITFAILED, CURLE_LOGIN_DENIED, CURLE_TFTP_NOTFOUND, CURLE_TFTP_PERM, CURLE_REMOTE_DISK_FULL, CURLE_TFTP_ILLEGAL, CURLE_TFTP_UNKNOWNID, CURLE_REMOTE_FILE_EXISTS, CURLE_TFTP_NOSUCHUSER, CURLE_OBSOLETE75, CURLE_OBSOLETE76, CURLE_SSL_CACERT_BADFILE, CURLE_REMOTE_FILE_NOT_FOUND, CURLE_SSH, CURLE_SSL_SHUTDOWN_FAILED, CURLE_AGAIN, CURLE_SSL_CRL_BADFILE, CURLE_SSL_ISSUER_ERROR, CURLE_FTP_PRET_FAILED, CURLE_RTSP_CSEQ_ERROR, CURLE_RTSP_SESSION_ERROR, CURLE_FTP_BAD_FILE_LIST, CURLE_CHUNK_FAILED, CURLE_NO_CONNECTION_AVAILABLE, CURLE_SSL_PINNEDPUBKEYNOTMATCH, CURLE_SSL_INVALIDCERTSTATUS, CURLE_HTTP2_STREAM, CURLE_RECURSIVE_API_CALL, CURLE_AUTH_ERROR, CURLE_HTTP3, CURLE_QUIC_CONNECT_ERROR, CURLE_PROXY, CURLE_SSL_CLIENTCERT, CURLE_UNRECOVERABLE_POLL, CURLE_TOO_LARGE, CURLE_ECH_REQUIRED, CURL_LAST } CURLcode;

c_typedef CURLcode (*curl_ssl_ctx_callback)(CURL *, void *, void *);

c_enum { CURLUSESSL_LAST = 4 };

c_enum { CURLFTPSSL_CCC_LAST = 3 };

c_enum { CURLFTPAUTH_LAST = 3 };

c_enum { CURLFTPMETHOD_LAST = 4 };

c_struct curl_hstsentry {
  char * name;
  size_t namelen;
  unsigned int includeSubDomains : 1;
  char expire[18];
};

c_struct curl_index {
  size_t index;
  size_t total;
};

c_typedef enum { CURLSTS_OK, CURLSTS_DONE, CURLSTS_FAIL } CURLSTScode;

c_typedef CURLSTScode (*curl_hstsread_callback)(CURL *, struct curl_hstsentry *, void *);

c_typedef CURLSTScode (*curl_hstswrite_callback)(CURL *, struct curl_hstsentry *, struct curl_index *, void *);

c_typedef enum { CURLOPT_WRITEDATA = ((10000) + (1)), CURLOPT_URL = ((10000) + (2)), CURLOPT_PORT = ((0) + (3)), CURLOPT_PROXY = ((10000) + (4)), CURLOPT_USERPWD = ((10000) + (5)), CURLOPT_PROXYUSERPWD = ((10000) + (6)), CURLOPT_RANGE = ((10000) + (7)), CURLOPT_READDATA = ((10000) + (9)), CURLOPT_ERRORBUFFER = ((10000) + (10)), CURLOPT_WRITEFUNCTION = ((20000) + (11)), CURLOPT_READFUNCTION = ((20000) + (12)), CURLOPT_TIMEOUT = ((0) + (13)), CURLOPT_INFILESIZE = ((0) + (14)), CURLOPT_POSTFIELDS = ((10000) + (15)), CURLOPT_REFERER = ((10000) + (16)), CURLOPT_FTPPORT = ((10000) + (17)), CURLOPT_USERAGENT = ((10000) + (18)), CURLOPT_LOW_SPEED_LIMIT = ((0) + (19)), CURLOPT_LOW_SPEED_TIME = ((0) + (20)), CURLOPT_RESUME_FROM = ((0) + (21)), CURLOPT_COOKIE = ((10000) + (22)), CURLOPT_HTTPHEADER = ((10000) + (23)), CURLOPT_HTTPPOST = ((10000) + (24)), CURLOPT_SSLCERT = ((10000) + (25)), CURLOPT_KEYPASSWD = ((10000) + (26)), CURLOPT_CRLF = ((0) + (27)), CURLOPT_QUOTE = ((10000) + (28)), CURLOPT_HEADERDATA = ((10000) + (29)), CURLOPT_COOKIEFILE = ((10000) + (31)), CURLOPT_SSLVERSION = ((0) + (32)), CURLOPT_TIMECONDITION = ((0) + (33)), CURLOPT_TIMEVALUE = ((0) + (34)), CURLOPT_CUSTOMREQUEST = ((10000) + (36)), CURLOPT_STDERR = ((10000) + (37)), CURLOPT_POSTQUOTE = ((10000) + (39)), CURLOPT_VERBOSE = ((0) + (41)), CURLOPT_HEADER = ((0) + (42)), CURLOPT_NOPROGRESS = ((0) + (43)), CURLOPT_NOBODY = ((0) + (44)), CURLOPT_FAILONERROR = ((0) + (45)), CURLOPT_UPLOAD = ((0) + (46)), CURLOPT_POST = ((0) + (47)), CURLOPT_DIRLISTONLY = ((0) + (48)), CURLOPT_APPEND = ((0) + (50)), CURLOPT_NETRC = ((0) + (51)), CURLOPT_FOLLOWLOCATION = ((0) + (52)), CURLOPT_TRANSFERTEXT = ((0) + (53)), CURLOPT_PUT = ((0) + (54)), CURLOPT_PROGRESSFUNCTION = ((20000) + (56)), CURLOPT_XFERINFODATA = ((10000) + (57)), CURLOPT_AUTOREFERER = ((0) + (58)), CURLOPT_PROXYPORT = ((0) + (59)), CURLOPT_POSTFIELDSIZE = ((0) + (60)), CURLOPT_HTTPPROXYTUNNEL = ((0) + (61)), CURLOPT_INTERFACE = ((10000) + (62)), CURLOPT_KRBLEVEL = ((10000) + (63)), CURLOPT_SSL_VERIFYPEER = ((0) + (64)), CURLOPT_CAINFO = ((10000) + (65)), CURLOPT_MAXREDIRS = ((0) + (68)), CURLOPT_FILETIME = ((0) + (69)), CURLOPT_TELNETOPTIONS = ((10000) + (70)), CURLOPT_MAXCONNECTS = ((0) + (71)), CURLOPT_FRESH_CONNECT = ((0) + (74)), CURLOPT_FORBID_REUSE = ((0) + (75)), CURLOPT_RANDOM_FILE = ((10000) + (76)), CURLOPT_EGDSOCKET = ((10000) + (77)), CURLOPT_CONNECTTIMEOUT = ((0) + (78)), CURLOPT_HEADERFUNCTION = ((20000) + (79)), CURLOPT_HTTPGET = ((0) + (80)), CURLOPT_SSL_VERIFYHOST = ((0) + (81)), CURLOPT_COOKIEJAR = ((10000) + (82)), CURLOPT_SSL_CIPHER_LIST = ((10000) + (83)), CURLOPT_HTTP_VERSION = ((0) + (84)), CURLOPT_FTP_USE_EPSV = ((0) + (85)), CURLOPT_SSLCERTTYPE = ((10000) + (86)), CURLOPT_SSLKEY = ((10000) + (87)), CURLOPT_SSLKEYTYPE = ((10000) + (88)), CURLOPT_SSLENGINE = ((10000) + (89)), CURLOPT_SSLENGINE_DEFAULT = ((0) + (90)), CURLOPT_DNS_USE_GLOBAL_CACHE = ((0) + (91)), CURLOPT_DNS_CACHE_TIMEOUT = ((0) + (92)), CURLOPT_PREQUOTE = ((10000) + (93)), CURLOPT_DEBUGFUNCTION = ((20000) + (94)), CURLOPT_DEBUGDATA = ((10000) + (95)), CURLOPT_COOKIESESSION = ((0) + (96)), CURLOPT_CAPATH = ((10000) + (97)), CURLOPT_BUFFERSIZE = ((0) + (98)), CURLOPT_NOSIGNAL = ((0) + (99)), CURLOPT_SHARE = ((10000) + (100)), CURLOPT_PROXYTYPE = ((0) + (101)), CURLOPT_ACCEPT_ENCODING = ((10000) + (102)), CURLOPT_PRIVATE = ((10000) + (103)), CURLOPT_HTTP200ALIASES = ((10000) + (104)), CURLOPT_UNRESTRICTED_AUTH = ((0) + (105)), CURLOPT_FTP_USE_EPRT = ((0) + (106)), CURLOPT_HTTPAUTH = ((0) + (107)), CURLOPT_SSL_CTX_FUNCTION = ((20000) + (108)), CURLOPT_SSL_CTX_DATA = ((10000) + (109)), CURLOPT_FTP_CREATE_MISSING_DIRS = ((0) + (110)), CURLOPT_PROXYAUTH = ((0) + (111)), CURLOPT_SERVER_RESPONSE_TIMEOUT = ((0) + (112)), CURLOPT_IPRESOLVE = ((0) + (113)), CURLOPT_MAXFILESIZE = ((0) + (114)), CURLOPT_INFILESIZE_LARGE = ((30000) + (115)), CURLOPT_RESUME_FROM_LARGE = ((30000) + (116)), CURLOPT_MAXFILESIZE_LARGE = ((30000) + (117)), CURLOPT_NETRC_FILE = ((10000) + (118)), CURLOPT_USE_SSL = ((0) + (119)), CURLOPT_POSTFIELDSIZE_LARGE = ((30000) + (120)), CURLOPT_TCP_NODELAY = ((0) + (121)), CURLOPT_FTPSSLAUTH = ((0) + (129)), CURLOPT_IOCTLFUNCTION = ((20000) + (130)), CURLOPT_IOCTLDATA = ((10000) + (131)), CURLOPT_FTP_ACCOUNT = ((10000) + (134)), CURLOPT_COOKIELIST = ((10000) + (135)), CURLOPT_IGNORE_CONTENT_LENGTH = ((0) + (136)), CURLOPT_FTP_SKIP_PASV_IP = ((0) + (137)), CURLOPT_FTP_FILEMETHOD = ((0) + (138)), CURLOPT_LOCALPORT = ((0) + (139)), CURLOPT_LOCALPORTRANGE = ((0) + (140)), CURLOPT_CONNECT_ONLY = ((0) + (141)), CURLOPT_CONV_FROM_NETWORK_FUNCTION = ((20000) + (142)), CURLOPT_CONV_TO_NETWORK_FUNCTION = ((20000) + (143)), CURLOPT_CONV_FROM_UTF8_FUNCTION = ((20000) + (144)), CURLOPT_MAX_SEND_SPEED_LARGE = ((30000) + (145)), CURLOPT_MAX_RECV_SPEED_LARGE = ((30000) + (146)), CURLOPT_FTP_ALTERNATIVE_TO_USER = ((10000) + (147)), CURLOPT_SOCKOPTFUNCTION = ((20000) + (148)), CURLOPT_SOCKOPTDATA = ((10000) + (149)), CURLOPT_SSL_SESSIONID_CACHE = ((0) + (150)), CURLOPT_SSH_AUTH_TYPES = ((0) + (151)), CURLOPT_SSH_PUBLIC_KEYFILE = ((10000) + (152)), CURLOPT_SSH_PRIVATE_KEYFILE = ((10000) + (153)), CURLOPT_FTP_SSL_CCC = ((0) + (154)), CURLOPT_TIMEOUT_MS = ((0) + (155)), CURLOPT_CONNECTTIMEOUT_MS = ((0) + (156)), CURLOPT_HTTP_TRANSFER_DECODING = ((0) + (157)), CURLOPT_HTTP_CONTENT_DECODING = ((0) + (158)), CURLOPT_NEW_FILE_PERMS = ((0) + (159)), CURLOPT_NEW_DIRECTORY_PERMS = ((0) + (160)), CURLOPT_POSTREDIR = ((0) + (161)), CURLOPT_SSH_HOST_PUBLIC_KEY_MD5 = ((10000) + (162)), CURLOPT_OPENSOCKETFUNCTION = ((20000) + (163)), CURLOPT_OPENSOCKETDATA = ((10000) + (164)), CURLOPT_COPYPOSTFIELDS = ((10000) + (165)), CURLOPT_PROXY_TRANSFER_MODE = ((0) + (166)), CURLOPT_SEEKFUNCTION = ((20000) + (167)), CURLOPT_SEEKDATA = ((10000) + (168)), CURLOPT_CRLFILE = ((10000) + (169)), CURLOPT_ISSUERCERT = ((10000) + (170)), CURLOPT_ADDRESS_SCOPE = ((0) + (171)), CURLOPT_CERTINFO = ((0) + (172)), CURLOPT_USERNAME = ((10000) + (173)), CURLOPT_PASSWORD = ((10000) + (174)), CURLOPT_PROXYUSERNAME = ((10000) + (175)), CURLOPT_PROXYPASSWORD = ((10000) + (176)), CURLOPT_NOPROXY = ((10000) + (177)), CURLOPT_TFTP_BLKSIZE = ((0) + (178)), CURLOPT_SOCKS5_GSSAPI_SERVICE = ((10000) + (179)), CURLOPT_SOCKS5_GSSAPI_NEC = ((0) + (180)), CURLOPT_PROTOCOLS = ((0) + (181)), CURLOPT_REDIR_PROTOCOLS = ((0) + (182)), CURLOPT_SSH_KNOWNHOSTS = ((10000) + (183)), CURLOPT_SSH_KEYFUNCTION = ((20000) + (184)), CURLOPT_SSH_KEYDATA = ((10000) + (185)), CURLOPT_MAIL_FROM = ((10000) + (186)), CURLOPT_MAIL_RCPT = ((10000) + (187)), CURLOPT_FTP_USE_PRET = ((0) + (188)), CURLOPT_RTSP_REQUEST = ((0) + (189)), CURLOPT_RTSP_SESSION_ID = ((10000) + (190)), CURLOPT_RTSP_STREAM_URI = ((10000) + (191)), CURLOPT_RTSP_TRANSPORT = ((10000) + (192)), CURLOPT_RTSP_CLIENT_CSEQ = ((0) + (193)), CURLOPT_RTSP_SERVER_CSEQ = ((0) + (194)), CURLOPT_INTERLEAVEDATA = ((10000) + (195)), CURLOPT_INTERLEAVEFUNCTION = ((20000) + (196)), CURLOPT_WILDCARDMATCH = ((0) + (197)), CURLOPT_CHUNK_BGN_FUNCTION = ((20000) + (198)), CURLOPT_CHUNK_END_FUNCTION = ((20000) + (199)), CURLOPT_FNMATCH_FUNCTION = ((20000) + (200)), CURLOPT_CHUNK_DATA = ((10000) + (201)), CURLOPT_FNMATCH_DATA = ((10000) + (202)), CURLOPT_RESOLVE = ((10000) + (203)), CURLOPT_TLSAUTH_USERNAME = ((10000) + (204)), CURLOPT_TLSAUTH_PASSWORD = ((10000) + (205)), CURLOPT_TLSAUTH_TYPE = ((10000) + (206)), CURLOPT_TRANSFER_ENCODING = ((0) + (207)), CURLOPT_CLOSESOCKETFUNCTION = ((20000) + (208)), CURLOPT_CLOSESOCKETDATA = ((10000) + (209)), CURLOPT_GSSAPI_DELEGATION = ((0) + (210)), CURLOPT_DNS_SERVERS = ((10000) + (211)), CURLOPT_ACCEPTTIMEOUT_MS = ((0) + (212)), CURLOPT_TCP_KEEPALIVE = ((0) + (213)), CURLOPT_TCP_KEEPIDLE = ((0) + (214)), CURLOPT_TCP_KEEPINTVL = ((0) + (215)), CURLOPT_SSL_OPTIONS = ((0) + (216)), CURLOPT_MAIL_AUTH = ((10000) + (217)), CURLOPT_SASL_IR = ((0) + (218)), CURLOPT_XFERINFOFUNCTION = ((20000) + (219)), CURLOPT_XOAUTH2_BEARER = ((10000) + (220)), CURLOPT_DNS_INTERFACE = ((10000) + (221)), CURLOPT_DNS_LOCAL_IP4 = ((10000) + (222)), CURLOPT_DNS_LOCAL_IP6 = ((10000) + (223)), CURLOPT_LOGIN_OPTIONS = ((10000) + (224)), CURLOPT_SSL_ENABLE_NPN = ((0) + (225)), CURLOPT_SSL_ENABLE_ALPN = ((0) + (226)), CURLOPT_EXPECT_100_TIMEOUT_MS = ((0) + (227)), CURLOPT_PROXYHEADER = ((10000) + (228)), CURLOPT_HEADEROPT = ((0) + (229)), CURLOPT_PINNEDPUBLICKEY = ((10000) + (230)), CURLOPT_UNIX_SOCKET_PATH = ((10000) + (231)), CURLOPT_SSL_VERIFYSTATUS = ((0) + (232)), CURLOPT_SSL_FALSESTART = ((0) + (233)), CURLOPT_PATH_AS_IS = ((0) + (234)), CURLOPT_PROXY_SERVICE_NAME = ((10000) + (235)), CURLOPT_SERVICE_NAME = ((10000) + (236)), CURLOPT_PIPEWAIT = ((0) + (237)), CURLOPT_DEFAULT_PROTOCOL = ((10000) + (238)), CURLOPT_STREAM_WEIGHT = ((0) + (239)), CURLOPT_STREAM_DEPENDS = ((10000) + (240)), CURLOPT_STREAM_DEPENDS_E = ((10000) + (241)), CURLOPT_TFTP_NO_OPTIONS = ((0) + (242)), CURLOPT_CONNECT_TO = ((10000) + (243)), CURLOPT_TCP_FASTOPEN = ((0) + (244)), CURLOPT_KEEP_SENDING_ON_ERROR = ((0) + (245)), CURLOPT_PROXY_CAINFO = ((10000) + (246)), CURLOPT_PROXY_CAPATH = ((10000) + (247)), CURLOPT_PROXY_SSL_VERIFYPEER = ((0) + (248)), CURLOPT_PROXY_SSL_VERIFYHOST = ((0) + (249)), CURLOPT_PROXY_SSLVERSION = ((0) + (250)), CURLOPT_PROXY_TLSAUTH_USERNAME = ((10000) + (251)), CURLOPT_PROXY_TLSAUTH_PASSWORD = ((10000) + (252)), CURLOPT_PROXY_TLSAUTH_TYPE = ((10000) + (253)), CURLOPT_PROXY_SSLCERT = ((10000) + (254)), CURLOPT_PROXY_SSLCERTTYPE = ((10000) + (255)), CURLOPT_PROXY_SSLKEY = ((10000) + (256)), CURLOPT_PROXY_SSLKEYTYPE = ((10000) + (257)), CURLOPT_PROXY_KEYPASSWD = ((10000) + (258)), CURLOPT_PROXY_SSL_CIPHER_LIST = ((10000) + (259)), CURLOPT_PROXY_CRLFILE = ((10000) + (260)), CURLOPT_PROXY_SSL_OPTIONS = ((0) + (261)), CURLOPT_PRE_PROXY = ((10000) + (262)), CURLOPT_PROXY_PINNEDPUBLICKEY = ((10000) + (263)), CURLOPT_ABSTRACT_UNIX_SOCKET = ((10000) + (264)), CURLOPT_SUPPRESS_CONNECT_HEADERS = ((0) + (265)), CURLOPT_REQUEST_TARGET = ((10000) + (266)), CURLOPT_SOCKS5_AUTH = ((0) + (267)), CURLOPT_SSH_COMPRESSION = ((0) + (268)), CURLOPT_MIMEPOST = ((10000) + (269)), CURLOPT_TIMEVALUE_LARGE = ((30000) + (270)), CURLOPT_HAPPY_EYEBALLS_TIMEOUT_MS = ((0) + (271)), CURLOPT_RESOLVER_START_FUNCTION = ((20000) + (272)), CURLOPT_RESOLVER_START_DATA = ((10000) + (273)), CURLOPT_HAPROXYPROTOCOL = ((0) + (274)), CURLOPT_DNS_SHUFFLE_ADDRESSES = ((0) + (275)), CURLOPT_TLS13_CIPHERS = ((10000) + (276)), CURLOPT_PROXY_TLS13_CIPHERS = ((10000) + (277)), CURLOPT_DISALLOW_USERNAME_IN_URL = ((0) + (278)), CURLOPT_DOH_URL = ((10000) + (279)), CURLOPT_UPLOAD_BUFFERSIZE = ((0) + (280)), CURLOPT_UPKEEP_INTERVAL_MS = ((0) + (281)), CURLOPT_CURLU = ((10000) + (282)), CURLOPT_TRAILERFUNCTION = ((20000) + (283)), CURLOPT_TRAILERDATA = ((10000) + (284)), CURLOPT_HTTP09_ALLOWED = ((0) + (285)), CURLOPT_ALTSVC_CTRL = ((0) + (286)), CURLOPT_ALTSVC = ((10000) + (287)), CURLOPT_MAXAGE_CONN = ((0) + (288)), CURLOPT_SASL_AUTHZID = ((10000) + (289)), CURLOPT_MAIL_RCPT_ALLOWFAILS = ((0) + (290)), CURLOPT_SSLCERT_BLOB = ((40000) + (291)), CURLOPT_SSLKEY_BLOB = ((40000) + (292)), CURLOPT_PROXY_SSLCERT_BLOB = ((40000) + (293)), CURLOPT_PROXY_SSLKEY_BLOB = ((40000) + (294)), CURLOPT_ISSUERCERT_BLOB = ((40000) + (295)), CURLOPT_PROXY_ISSUERCERT = ((10000) + (296)), CURLOPT_PROXY_ISSUERCERT_BLOB = ((40000) + (297)), CURLOPT_SSL_EC_CURVES = ((10000) + (298)), CURLOPT_HSTS_CTRL = ((0) + (299)), CURLOPT_HSTS = ((10000) + (300)), CURLOPT_HSTSREADFUNCTION = ((20000) + (301)), CURLOPT_HSTSREADDATA = ((10000) + (302)), CURLOPT_HSTSWRITEFUNCTION = ((20000) + (303)), CURLOPT_HSTSWRITEDATA = ((10000) + (304)), CURLOPT_AWS_SIGV4 = ((10000) + (305)), CURLOPT_DOH_SSL_VERIFYPEER = ((0) + (306)), CURLOPT_DOH_SSL_VERIFYHOST = ((0) + (307)), CURLOPT_DOH_SSL_VERIFYSTATUS = ((0) + (308)), CURLOPT_CAINFO_BLOB = ((40000) + (309)), CURLOPT_PROXY_CAINFO_BLOB = ((40000) + (310)), CURLOPT_SSH_HOST_PUBLIC_KEY_SHA256 = ((10000) + (311)), CURLOPT_PREREQFUNCTION = ((20000) + (312)), CURLOPT_PREREQDATA = ((10000) + (313)), CURLOPT_MAXLIFETIME_CONN = ((0) + (314)), CURLOPT_MIME_OPTIONS = ((0) + (315)), CURLOPT_SSH_HOSTKEYFUNCTION = ((20000) + (316)), CURLOPT_SSH_HOSTKEYDATA = ((10000) + (317)), CURLOPT_PROTOCOLS_STR = ((10000) + (318)), CURLOPT_REDIR_PROTOCOLS_STR = ((10000) + (319)), CURLOPT_WS_OPTIONS = ((0) + (320)), CURLOPT_CA_CACHE_TIMEOUT = ((0) + (321)), CURLOPT_QUICK_EXIT = ((0) + (322)), CURLOPT_HAPROXY_CLIENT_IP = ((10000) + (323)), CURLOPT_SERVER_RESPONSE_TIMEOUT_MS = ((0) + (324)), CURLOPT_ECH = ((10000) + (325)), CURLOPT_TCP_KEEPCNT = ((0) + (326)), CURLOPT_UPLOAD_FLAGS = ((0) + (327)), CURLOPT_SSL_SIGNATURE_ALGORITHMS = ((10000) + (328)), CURLOPT_HTTPSIG_ALGORITHM = ((0) + (329)), CURLOPT_HTTPSIG_KEY = ((10000) + (330)), CURLOPT_HTTPSIG_KEYID = ((10000) + (331)), CURLOPT_HTTPSIG_HEADERS = ((10000) + (332)), CURLOPT_LASTENTRY } CURLoption;

c_enum CURL_NETRC_OPTION { CURL_NETRC_LAST = 3 };

c_enum { CURL_TIMECOND_LAST = 4 };

c_pp "int curl_strequal(const char *, const char *) __attribute__((visibility(\"default\")));"
c_proto int curl_strequal(const char * s1, const char * s2);

c_pp "int curl_strnequal(const char *, const char *, size_t) __attribute__((visibility(\"default\")));"
c_proto int curl_strnequal(const char * s1, const char * s2, size_t n);

c_fwd struct curl_mime;

c_typedef struct curl_mime curl_mime;

c_fwd struct curl_mimepart;

c_typedef struct curl_mimepart curl_mimepart;

c_pp "CURLcode curl_mime_headers(curl_mimepart *, struct curl_slist *, int) __attribute__((visibility(\"default\")));"
c_proto CURLcode curl_mime_headers(curl_mimepart * part, struct curl_slist * headers, int take_ownership);

c_struct curl_slist {
  char * data;
  struct curl_slist * next;
};

c_pp "struct curl_slist * curl_slist_append(struct curl_slist *, const char *) __attribute__((visibility(\"default\")));"
c_proto struct curl_slist * curl_slist_append(struct curl_slist * list, const char * data);

c_pp "void curl_slist_free_all(struct curl_slist *) __attribute__((visibility(\"default\")));"
c_proto void curl_slist_free_all(struct curl_slist * list);

c_struct curl_certinfo {
  int num_of_certs;
  struct curl_slist * * certinfo;
};

c_struct curl_tlssessioninfo {
  curl_sslbackend backend;
  void * internals;
};

c_typedef enum { CURL_LOCK_DATA_NONE = 0, CURL_LOCK_DATA_SHARE, CURL_LOCK_DATA_COOKIE, CURL_LOCK_DATA_DNS, CURL_LOCK_DATA_SSL_SESSION, CURL_LOCK_DATA_CONNECT, CURL_LOCK_DATA_PSL, CURL_LOCK_DATA_HSTS, CURL_LOCK_DATA_LAST } curl_lock_data;

c_typedef enum { CURL_LOCK_ACCESS_NONE = 0, CURL_LOCK_ACCESS_SHARED = 1, CURL_LOCK_ACCESS_SINGLE = 2, CURL_LOCK_ACCESS_LAST } curl_lock_access;

c_typedef void (*curl_lock_function)(CURL *, curl_lock_data, curl_lock_access, void *);

c_typedef void (*curl_unlock_function)(CURL *, curl_lock_data, void *);

c_typedef enum { CURLSHE_OK, CURLSHE_BAD_OPTION, CURLSHE_IN_USE, CURLSHE_INVALID, CURLSHE_NOMEM, CURLSHE_NOT_BUILT_IN, CURLSHE_LAST } CURLSHcode;

c_struct curl_blob {
  void * data;
  size_t len;
  unsigned int flags;
};

c_pp "CURLcode curl_easy_setopt(CURL *, CURLoption, ...) __attribute__((visibility(\"default\")));"
c_proto CURLcode curl_easy_setopt(CURL * curl, CURLoption option, ...);

c_typedef void CURLM;

c_typedef enum { CURLM_CALL_MULTI_PERFORM = -1, CURLM_OK, CURLM_BAD_HANDLE, CURLM_BAD_EASY_HANDLE, CURLM_OUT_OF_MEMORY, CURLM_INTERNAL_ERROR, CURLM_BAD_SOCKET, CURLM_UNKNOWN_OPTION, CURLM_ADDED_ALREADY, CURLM_RECURSIVE_API_CALL, CURLM_WAKEUP_FAILURE, CURLM_BAD_FUNCTION_ARGUMENT, CURLM_ABORTED_BY_CALLBACK, CURLM_UNRECOVERABLE_POLL, CURLM_LAST } CURLMcode;

c_typedef enum { CURLMSG_NONE, CURLMSG_DONE, CURLMSG_LAST } CURLMSG;

c_struct CURLMsg {
  CURLMSG msg;
  CURL * easy_handle;
  union {
    void * whatever;
    CURLcode result;
  } data;
};

c_typedef int (*curl_socket_callback)(CURL *, curl_socket_t, int, void *, void *);

c_typedef int (*curl_multi_timer_callback)(CURLM *, long, void *);

c_fwd struct curl_pushheaders;

c_typedef int (*curl_push_callback)(CURL *, CURL *, size_t, struct curl_pushheaders *, void *);

c_typedef void (*curl_notify_callback)(CURLM *, unsigned int, CURL *, void *);

c_fwd struct Curl_URL;

c_typedef struct Curl_URL CURLU;

c_struct curl_header {
  char * name;
  char * value;
  size_t amount;
  size_t index;
  unsigned int origin;
  void * anchor;
};

c_pp "static void Wcurl_multi_setopt_err_long(void) __attribute__((noinline));"
c_pp "__attribute__((unused))"
c_fn static void Wcurl_multi_setopt_err_long(void) {
  __asm__("" :  : );
}

c_pp "static void Wcurl_multi_setopt_err_curl_off_t(void) __attribute__((noinline));"
c_pp "__attribute__((unused))"
c_fn static void Wcurl_multi_setopt_err_curl_off_t(void) {
  __asm__("" :  : );
}

c_pp "static void Wcurl_multi_setopt_err_cb_data(void) __attribute__((noinline));"
c_pp "__attribute__((unused))"
c_fn static void Wcurl_multi_setopt_err_cb_data(void) {
  __asm__("" :  : );
}

c_pp "static void Wcurl_multi_setopt_err_charpp(void) __attribute__((noinline));"
c_pp "__attribute__((unused))"
c_fn static void Wcurl_multi_setopt_err_charpp(void) {
  __asm__("" :  : );
}

c_pp "static void Wcurl_multi_setopt_err_pushcb(void) __attribute__((noinline));"
c_pp "__attribute__((unused))"
c_fn static void Wcurl_multi_setopt_err_pushcb(void) {
  __asm__("" :  : );
}

c_pp "static void Wcurl_multi_setopt_err_notifycb(void) __attribute__((noinline));"
c_pp "__attribute__((unused))"
c_fn static void Wcurl_multi_setopt_err_notifycb(void) {
  __asm__("" :  : );
}

c_pp "static void Wcurl_multi_setopt_err_socketcb(void) __attribute__((noinline));"
c_pp "__attribute__((unused))"
c_fn static void Wcurl_multi_setopt_err_socketcb(void) {
  __asm__("" :  : );
}

c_pp "static void Wcurl_multi_setopt_err_timercb(void) __attribute__((noinline));"
c_pp "__attribute__((unused))"
c_fn static void Wcurl_multi_setopt_err_timercb(void) {
  __asm__("" :  : );
}

c_pp "static void Wcurl_easy_setopt_err_long(void) __attribute__((noinline));"
c_pp "__attribute__((unused))"
c_fn static void Wcurl_easy_setopt_err_long(void) {
  __asm__("" :  : );
}

c_pp "static void Wcurl_easy_setopt_err_curl_off_t(void) __attribute__((noinline));"
c_pp "__attribute__((unused))"
c_fn static void Wcurl_easy_setopt_err_curl_off_t(void) {
  __asm__("" :  : );
}

c_pp "static void Wcurl_easy_setopt_err_string(void) __attribute__((noinline));"
c_pp "__attribute__((unused))"
c_fn static void Wcurl_easy_setopt_err_string(void) {
  __asm__("" :  : );
}

c_pp "static void Wcurl_easy_setopt_err_write_callback(void) __attribute__((noinline));"
c_pp "__attribute__((unused))"
c_fn static void Wcurl_easy_setopt_err_write_callback(void) {
  __asm__("" :  : );
}

c_pp "static void Wcurl_easy_setopt_err_resolver_start_callback(void) __attribute__((noinline));"
c_pp "__attribute__((unused))"
c_fn static void Wcurl_easy_setopt_err_resolver_start_callback(void) {
  __asm__("" :  : );
}

c_pp "static void Wcurl_easy_setopt_err_read_cb(void) __attribute__((noinline));"
c_pp "__attribute__((unused))"
c_fn static void Wcurl_easy_setopt_err_read_cb(void) {
  __asm__("" :  : );
}

c_pp "static void Wcurl_easy_setopt_err_ioctl_cb(void) __attribute__((noinline));"
c_pp "__attribute__((unused))"
c_fn static void Wcurl_easy_setopt_err_ioctl_cb(void) {
  __asm__("" :  : );
}

c_pp "static void Wcurl_easy_setopt_err_sockopt_cb(void) __attribute__((noinline));"
c_pp "__attribute__((unused))"
c_fn static void Wcurl_easy_setopt_err_sockopt_cb(void) {
  __asm__("" :  : );
}

c_pp "static void Wcurl_easy_setopt_err_opensocket_cb(void) __attribute__((noinline));"
c_pp "__attribute__((unused))"
c_fn static void Wcurl_easy_setopt_err_opensocket_cb(void) {
  __asm__("" :  : );
}

c_pp "static void Wcurl_easy_setopt_err_progress_cb(void) __attribute__((noinline));"
c_pp "__attribute__((unused))"
c_fn static void Wcurl_easy_setopt_err_progress_cb(void) {
  __asm__("" :  : );
}

c_pp "static void Wcurl_easy_setopt_err_xferinfo_cb(void) __attribute__((noinline));"
c_pp "__attribute__((unused))"
c_fn static void Wcurl_easy_setopt_err_xferinfo_cb(void) {
  __asm__("" :  : );
}

c_pp "static void Wcurl_easy_setopt_err_debug_cb(void) __attribute__((noinline));"
c_pp "__attribute__((unused))"
c_fn static void Wcurl_easy_setopt_err_debug_cb(void) {
  __asm__("" :  : );
}

c_pp "static void Wcurl_easy_setopt_err_ssl_ctx_cb(void) __attribute__((noinline));"
c_pp "__attribute__((unused))"
c_fn static void Wcurl_easy_setopt_err_ssl_ctx_cb(void) {
  __asm__("" :  : );
}

c_pp "static void Wcurl_easy_setopt_err_conv_cb(void) __attribute__((noinline));"
c_pp "__attribute__((unused))"
c_fn static void Wcurl_easy_setopt_err_conv_cb(void) {
  __asm__("" :  : );
}

c_pp "static void Wcurl_easy_setopt_err_seek_cb(void) __attribute__((noinline));"
c_pp "__attribute__((unused))"
c_fn static void Wcurl_easy_setopt_err_seek_cb(void) {
  __asm__("" :  : );
}

c_pp "static void Wcurl_easy_setopt_err_cb_data(void) __attribute__((noinline));"
c_pp "__attribute__((unused))"
c_fn static void Wcurl_easy_setopt_err_cb_data(void) {
  __asm__("" :  : );
}

c_pp "static void Wcurl_easy_setopt_err_chunk_bgn_cb(void) __attribute__((noinline));"
c_pp "__attribute__((unused))"
c_fn static void Wcurl_easy_setopt_err_chunk_bgn_cb(void) {
  __asm__("" :  : );
}

c_pp "static void Wcurl_easy_setopt_err_chunk_end_cb(void) __attribute__((noinline));"
c_pp "__attribute__((unused))"
c_fn static void Wcurl_easy_setopt_err_chunk_end_cb(void) {
  __asm__("" :  : );
}

c_pp "static void Wcurl_easy_setopt_err_close_socket_cb(void) __attribute__((noinline));"
c_pp "__attribute__((unused))"
c_fn static void Wcurl_easy_setopt_err_close_socket_cb(void) {
  __asm__("" :  : );
}

c_pp "static void Wcurl_easy_setopt_err_fnmatch_cb(void) __attribute__((noinline));"
c_pp "__attribute__((unused))"
c_fn static void Wcurl_easy_setopt_err_fnmatch_cb(void) {
  __asm__("" :  : );
}

c_pp "static void Wcurl_easy_setopt_err_hstsread_cb(void) __attribute__((noinline));"
c_pp "__attribute__((unused))"
c_fn static void Wcurl_easy_setopt_err_hstsread_cb(void) {
  __asm__("" :  : );
}

c_pp "static void Wcurl_easy_setopt_err_hstswrite_cb(void) __attribute__((noinline));"
c_pp "__attribute__((unused))"
c_fn static void Wcurl_easy_setopt_err_hstswrite_cb(void) {
  __asm__("" :  : );
}

c_pp "static void Wcurl_easy_setopt_err_ssh_key_cb(void) __attribute__((noinline));"
c_pp "__attribute__((unused))"
c_fn static void Wcurl_easy_setopt_err_ssh_key_cb(void) {
  __asm__("" :  : );
}

c_pp "static void Wcurl_easy_setopt_err_ssh_hostkey_cb(void) __attribute__((noinline));"
c_pp "__attribute__((unused))"
c_fn static void Wcurl_easy_setopt_err_ssh_hostkey_cb(void) {
  __asm__("" :  : );
}

c_pp "static void Wcurl_easy_setopt_err_interleave_cb(void) __attribute__((noinline));"
c_pp "__attribute__((unused))"
c_fn static void Wcurl_easy_setopt_err_interleave_cb(void) {
  __asm__("" :  : );
}

c_pp "static void Wcurl_easy_setopt_err_prereq_cb(void) __attribute__((noinline));"
c_pp "__attribute__((unused))"
c_fn static void Wcurl_easy_setopt_err_prereq_cb(void) {
  __asm__("" :  : );
}

c_pp "static void Wcurl_easy_setopt_err_trailer_cb(void) __attribute__((noinline));"
c_pp "__attribute__((unused))"
c_fn static void Wcurl_easy_setopt_err_trailer_cb(void) {
  __asm__("" :  : );
}

c_pp "static void Wcurl_easy_setopt_err_error_buffer(void) __attribute__((noinline));"
c_pp "__attribute__((unused))"
c_fn static void Wcurl_easy_setopt_err_error_buffer(void) {
  __asm__("" :  : );
}

c_pp "static void Wcurl_easy_setopt_err_curlu(void) __attribute__((noinline));"
c_pp "__attribute__((unused))"
c_fn static void Wcurl_easy_setopt_err_curlu(void) {
  __asm__("" :  : );
}

c_pp "static void Wcurl_easy_setopt_err_curl(void) __attribute__((noinline));"
c_pp "__attribute__((unused))"
c_fn static void Wcurl_easy_setopt_err_curl(void) {
  __asm__("" :  : );
}

c_pp "static void Wcurl_easy_setopt_err_FILE(void) __attribute__((noinline));"
c_pp "__attribute__((unused))"
c_fn static void Wcurl_easy_setopt_err_FILE(void) {
  __asm__("" :  : );
}

c_pp "static void Wcurl_easy_setopt_err_postfields(void) __attribute__((noinline));"
c_pp "__attribute__((unused))"
c_fn static void Wcurl_easy_setopt_err_postfields(void) {
  __asm__("" :  : );
}

c_pp "static void Wcurl_easy_setopt_err_curl_httpost(void) __attribute__((noinline));"
c_pp "__attribute__((unused))"
c_fn static void Wcurl_easy_setopt_err_curl_httpost(void) {
  __asm__("" :  : );
}

c_pp "static void Wcurl_easy_setopt_err_curl_mimepost(void) __attribute__((noinline));"
c_pp "__attribute__((unused))"
c_fn static void Wcurl_easy_setopt_err_curl_mimepost(void) {
  __asm__("" :  : );
}

c_pp "static void Wcurl_easy_setopt_err_curl_slist(void) __attribute__((noinline));"
c_pp "__attribute__((unused))"
c_fn static void Wcurl_easy_setopt_err_curl_slist(void) {
  __asm__("" :  : );
}

c_pp "static void Wcurl_easy_setopt_err_CURLSH(void) __attribute__((noinline));"
c_pp "__attribute__((unused))"
c_fn static void Wcurl_easy_setopt_err_CURLSH(void) {
  __asm__("" :  : );
}

c_pp "static void Wcurl_easy_getinfo_err_string(void) __attribute__((noinline));"
c_pp "__attribute__((unused))"
c_fn static void Wcurl_easy_getinfo_err_string(void) {
  __asm__("" :  : );
}

c_pp "static void Wcurl_easy_getinfo_err_long(void) __attribute__((noinline));"
c_pp "__attribute__((unused))"
c_fn static void Wcurl_easy_getinfo_err_long(void) {
  __asm__("" :  : );
}

c_pp "static void Wcurl_easy_getinfo_err_double(void) __attribute__((noinline));"
c_pp "__attribute__((unused))"
c_fn static void Wcurl_easy_getinfo_err_double(void) {
  __asm__("" :  : );
}

c_pp "static void Wcurl_easy_getinfo_err_curl_slist(void) __attribute__((noinline));"
c_pp "__attribute__((unused))"
c_fn static void Wcurl_easy_getinfo_err_curl_slist(void) {
  __asm__("" :  : );
}

c_pp "static void Wcurl_easy_getinfo_err_curl_tlssessioninfo(void) __attribute__((noinline));"
c_pp "__attribute__((unused))"
c_fn static void Wcurl_easy_getinfo_err_curl_tlssessioninfo(void) {
  __asm__("" :  : );
}

c_pp "static void Wcurl_easy_getinfo_err_curl_certinfo(void) __attribute__((noinline));"
c_pp "__attribute__((unused))"
c_fn static void Wcurl_easy_getinfo_err_curl_certinfo(void) {
  __asm__("" :  : );
}

c_pp "static void Wcurl_easy_getinfo_err_curl_socket(void) __attribute__((noinline));"
c_pp "__attribute__((unused))"
c_fn static void Wcurl_easy_getinfo_err_curl_socket(void) {
  __asm__("" :  : );
}

c_pp "static void Wcurl_easy_getinfo_err_curl_off_t(void) __attribute__((noinline));"
c_pp "__attribute__((unused))"
c_fn static void Wcurl_easy_getinfo_err_curl_off_t(void) {
  __asm__("" :  : );
}

c_proto void curlx_strzero(void * buf);

c_typedef curl_off_t timediff_t;

c_struct curltime {
  time_t tv_sec;
  int tv_usec;
};

c_typedef enum { CURL_EAPI_FN_easy_cleanup, CURL_EAPI_FN_easy_duphandle, CURL_EAPI_FN_easy_getinfo, CURL_EAPI_FN_easy_header, CURL_EAPI_FN_easy_nextheader, CURL_EAPI_FN_easy_pause, CURL_EAPI_FN_easy_perform_ev, CURL_EAPI_FN_easy_perform, CURL_EAPI_FN_easy_recv, CURL_EAPI_FN_easy_reset, CURL_EAPI_FN_easy_send, CURL_EAPI_FN_easy_setopt, CURL_EAPI_FN_easy_ssls_export, CURL_EAPI_FN_easy_ssls_import, CURL_EAPI_FN_easy_upkeep, CURL_EAPI_FN_ws_recv, CURL_EAPI_FN_ws_send, CURL_EAPI_FN_ws_start_frame, CURL_EAPI_FN_LAST } Curl_eapi_fn;

c_struct Curl_eapi_stack {
  uint16_t count;
  uint16_t calls[7];
};

c_fwd struct Curl_easy;

c_struct Curl_eapi_guard {
  struct Curl_easy * data;
  uint16_t depth;
};

c_proto _Bool Curl_eapi_enter(struct Curl_eapi_guard * guard, CURL * curl, Curl_eapi_fn fn, CURLcode * presult);

c_proto void Curl_eapi_leave(struct Curl_eapi_guard * guard);

c_struct Curl_mapi_stack {
  uint8_t count;
  uint8_t calls[15];
};

c_typedef void (*Curl_llist_dtor)(void *, void *);

c_fwd struct Curl_llist_node;

c_struct Curl_llist {
  struct Curl_llist_node * _head;
  struct Curl_llist_node * _tail;
  Curl_llist_dtor _dtor;
  size_t _size;
};

c_struct Curl_llist_node {
  struct Curl_llist * _list;
  void * _ptr;
  struct Curl_llist_node * _prev;
  struct Curl_llist_node * _next;
};

c_struct CookieInfo {
  struct Curl_llist cookielist[63];
  curl_off_t next_expiration;
  unsigned int numcookies;
  unsigned int lastct;
  curl_bit running : 1;
};

c_fwd struct Curl_easy;

c_fwd struct connectdata;

c_proto CURLcode Curl_cookie_add(struct Curl_easy * data, struct CookieInfo * ci, const char * lineptr, const char * domain, const char * path, const int flags);

c_proto void Curl_cookie_clearall(struct CookieInfo * ci);

c_proto void Curl_cookie_clearsess(struct CookieInfo * ci);

c_proto void Curl_flush_cookies(struct Curl_easy * data, _Bool cleanup);

c_proto void Curl_cookie_cleanup(struct CookieInfo * ci);

c_proto struct CookieInfo * Curl_cookie_init(void);

c_proto CURLcode Curl_cookie_loadfiles(struct Curl_easy * data, int flags);

c_typedef _Atomic(unsigned int) atomic_uint;

c_typedef atomic_uint curl_refcount;

c_fwd struct Curl_easy;

c_struct Curl_creds {
  const char * user;
  const char * passwd;
  const char * oauth_bearer;
  const char * sasl_authzid;
  const char * sasl_service;
  curl_refcount refcount;
  uint8_t source;
  size_t bufsize;
  char buf[1];
};

c_fwd struct bufq;

c_fwd struct Curl_cfilter;

c_fwd struct Curl_easy;

c_fwd struct connectdata;

c_fwd struct ip_quadruple;

c_typedef_fn void Curl_cft_destroy_this(struct Curl_cfilter *, struct Curl_easy *);

c_typedef_fn CURLcode Curl_cft_shutdown(struct Curl_cfilter *, struct Curl_easy *, _Bool *);

c_typedef_fn CURLcode Curl_cft_connect(struct Curl_cfilter *, struct Curl_easy *, _Bool *);

c_fwd struct easy_pollset;

c_typedef_fn CURLcode Curl_cft_adjust_pollset(struct Curl_cfilter *, struct Curl_easy *, struct easy_pollset *);

c_typedef_fn _Bool Curl_cft_data_pending(struct Curl_cfilter *, const struct Curl_easy *);

c_typedef_fn CURLcode Curl_cft_send(struct Curl_cfilter *, struct Curl_easy *, const uint8_t *, size_t, _Bool, size_t *);

c_typedef_fn CURLcode Curl_cft_recv(struct Curl_cfilter *, struct Curl_easy *, char *, size_t, size_t *);

c_typedef_fn _Bool Curl_cft_conn_is_alive(struct Curl_cfilter *, struct Curl_easy *, _Bool *);

c_typedef_fn CURLcode Curl_cft_conn_keep_alive(struct Curl_cfilter *, struct Curl_easy *);

c_typedef_fn CURLcode Curl_cft_cntrl(struct Curl_cfilter *, struct Curl_easy *, int, int, void *);

c_typedef_fn CURLcode Curl_cft_query(struct Curl_cfilter *, struct Curl_easy *, int, int *, void *);

c_struct Curl_cftype {
  const char * name;
  int flags;
  int log_level;
  Curl_cft_destroy_this * destroy;
  Curl_cft_connect * do_connect;
  Curl_cft_shutdown * do_shutdown;
  Curl_cft_adjust_pollset * adjust_pollset;
  Curl_cft_data_pending * has_data_pending;
  Curl_cft_send * do_send;
  Curl_cft_recv * do_recv;
  Curl_cft_cntrl * cntrl;
  Curl_cft_conn_is_alive * is_alive;
  Curl_cft_conn_keep_alive * keep_alive;
  Curl_cft_query * query;
};

c_fwd struct Curl_cfchain;

c_struct Curl_cfilter {
  const struct Curl_cftype * cft;
  struct Curl_cfilter * next;
  void * ctx;
  struct Curl_cfchain * chain;
  curl_bit connected : 1;
  curl_bit shutdown : 1;
};

c_struct Curl_cfchain {
  struct Curl_cfilter * cf;
  struct connectdata * conn;
  struct Curl_cfchain * parent;
  timediff_t shutdown_start_ms;
  timediff_t shutdown_timeout_ms;
  curl_socket_t sock;
  curl_bit primary : 1;
  curl_bit ipv6 : 1;
};

c_struct bufref {
  void (*dtor)(void *);
  const unsigned char * ptr;
  size_t len;
};

c_proto void Curl_bufref_set(struct bufref * br, const void * ptr, size_t len, void (*dtor)(void *));

c_proto void Curl_bufref_free(struct bufref * br);

c_struct dynbuf {
  char * bufr;
  size_t leng;
  size_t allc;
  size_t toobig;
};

c_fwd struct connectdata;

c_typedef void (*Curl_hash_dtor)(void *);

c_typedef void (*Curl_hash_elem_dtor)(const void *, size_t, void *);

c_struct Curl_hash_element {
  struct Curl_hash_element * next;
  void * ptr;
  Curl_hash_elem_dtor dtor;
  size_t key_len;
  char key[1];
};

c_struct Curl_hash {
  struct Curl_hash_element * * table;
  Curl_hash_dtor dtor;
  size_t slots;
  size_t size;
  uint8_t type;
};

c_struct Curl_str {
  const char * str;
  size_t len;
};

c_struct Curl_frzn_strs {
  struct Curl_str * strs;
  size_t n;
  struct Curl_str s;
};

c_proto void Curl_frzn_strs_safefree(struct Curl_frzn_strs * * pfstrs);

c_proto struct Curl_frzn_strs * Curl_frzn_strs_from_slist(struct curl_slist * src);

c_proto struct Curl_frzn_strs * Curl_frzn_strs_add(struct Curl_frzn_strs * src, const char * str);

c_fwd struct Curl_scheme;

c_struct Curl_peer {
  const struct Curl_scheme * scheme;
  char * hostname;
  char * zoneid;
  curl_refcount refcount;
  uint32_t scopeid;
  uint16_t port;
  curl_bit unix_socket : 1;
  curl_bit abstract_uds : 1;
  curl_bit ipv6 : 1;
  char user_hostname[1];
};

c_proto void Curl_peer_unlink(struct Curl_peer * * ppeer);

c_fwd struct Curl_easy;

c_fwd struct connectdata;

c_struct proxy_info {
  struct Curl_peer * peer;
  struct Curl_creds * creds;
  uint8_t proxytype;
};

c_fwd struct Curl_easy;

c_struct Curl_tree {
  struct Curl_tree * smaller;
  struct Curl_tree * larger;
  struct Curl_tree * same;
  timediff_t key;
  uint32_t id;
  curl_bit registered : 1;
};

c_struct Curl_timeouts {
  struct Curl_tree * tree;
  time_t time_base_sec;
};

c_struct buf_chunk {
  struct buf_chunk * next;
  size_t dlen;
  size_t r_offset;
  size_t w_offset;
  union {
    uint8_t data[1];
    void * dummy;
  } x;
};

c_struct bufc_pool {
  struct buf_chunk * spare;
  size_t chunk_size;
  size_t spare_count;
  size_t spare_max;
};

c_struct bufq {
  struct buf_chunk * head;
  struct buf_chunk * tail;
  struct buf_chunk * spare;
  struct bufc_pool * pool;
  size_t chunk_count;
  size_t max_chunks;
  size_t chunk_size;
  int opts;
};

c_fwd struct UserDefined;

c_fwd struct Curl_creader;

c_fwd struct Curl_cwriter;

c_struct SingleRequest {
  curl_off_t size;
  curl_off_t maxdownload;
  curl_off_t bytecount;
  curl_off_t writebytecount;
  curl_off_t offset;
  struct curltime start;
  unsigned int headerbytecount;
  unsigned int allheadercount;
  unsigned int deductheadercount;
  int headerline;
  int httpcode;
  uint8_t httpversion_sent;
  uint8_t httpversion;
  uint8_t upgr101;
  uint8_t io_flags;
  struct {
    struct Curl_cwriter * stack;
    curl_bit paused : 1;
  } writer;
  struct {
    struct Curl_creader * stack;
  } reader;
  struct bufq sendbuf;
  size_t sendbuf_hds_len;
  time_t timeofdoc;
  char * location;
  char * newurl;
  char * hd_auth;
  char * hd_proxy_auth;
  char * cookiehost;
  unsigned char setcookies;
  curl_bit header : 1;
  curl_bit done : 1;
  curl_bit content_range : 1;
  curl_bit download_done : 1;
  curl_bit eos_written : 1;
  curl_bit eos_read : 1;
  curl_bit eos_sent : 1;
  curl_bit rewind_read : 1;
  curl_bit upload_done : 1;
  curl_bit upload_aborted : 1;
  curl_bit ignorebody : 1;
  curl_bit http_bodyless : 1;
  curl_bit chunk : 1;
  curl_bit resp_trailer : 1;
  curl_bit ignore_cl : 1;
  curl_bit upload_chunky : 1;
  curl_bit no_body : 1;
  curl_bit authneg : 1;
  curl_bit sendbuf_init : 1;
  curl_bit reader_started : 1;
  curl_bit refused_stream : 1;
};

c_fwd struct Curl_easy;

c_struct Curl_rlimit {
  int64_t rate_per_sec;
  int64_t burst_per_sec;
  int64_t rate_per_step;
  int64_t burst_per_step;
  timediff_t step_us;
  int64_t tokens;
  timediff_t spare_us;
  struct curltime ts;
  curl_bit blocked : 1;
};

c_proto void Curl_rlimit_change(struct Curl_rlimit * r, int64_t rate_per_sec, int64_t burst_per_sec);

c_fwd struct Curl_easy;

c_struct store_netrc {
  struct dynbuf filebuf;
  char * filename;
  curl_bit loaded : 1;
};

c_struct u8_strset {
  char * * data;
  uint8_t * ids;
  uint8_t * psl;
  char * sdata[8];
  uint8_t sids[8];
  uint8_t spsl[8];
  uint16_t count;
  uint8_t slotbits;
  uint8_t slotmask;
};

c_proto const char * Curl_u8_strset_get(struct u8_strset * set, uint8_t id);

c_proto CURLcode Curl_u8_strset_setx(struct u8_strset * set, uint8_t id, const char * str, size_t slen);

c_proto CURLcode Curl_u8_strset_setn(struct u8_strset * set, uint8_t id, char * str);

c_proto void Curl_u8_strset_unset(struct u8_strset * set, uint8_t id);

c_fwd struct Curl_easy;

c_fwd struct Curl_resolv_async;

c_fwd struct Curl_multi;

c_struct Curl_addrinfo {
  int ai_flags;
  int ai_family;
  int ai_socktype;
  int ai_protocol;
  curl_socklen_t ai_addrlen;
  char * ai_canonname;
  struct sockaddr * ai_addr;
  struct Curl_addrinfo * ai_next;
};

c_fwd struct connectdata;

c_fwd struct async_thrdd_item;

c_struct async_thrdd_ctx {
  struct async_thrdd_item * res_A;
  struct async_thrdd_item * res_AAAA;
  curl_bit processed_A : 1;
  curl_bit processed_AAAA : 1;
};

c_fwd struct doh_probes;

c_struct Curl_resolv_async {
  struct Curl_resolv_async * next;
  struct Curl_peer * peer;
  struct Curl_addrinfo * ai_A;
  struct Curl_addrinfo * ai_AAAA;
  struct async_thrdd_ctx thrdd;
  struct doh_probes * doh;
  struct curltime start;
  timediff_t interval_end;
  timediff_t timeout_ms;
  CURLcode result;
  uint32_t poll_interval;
  uint32_t id;
  uint8_t dns_queries;
  uint8_t dns_responses;
  uint8_t transport;
  uint8_t queries_ongoing;
  curl_bit is_ipaddr : 1;
  curl_bit is_ipv4addr : 1;
  curl_bit for_proxy : 1;
  curl_bit done : 1;
  curl_bit shutdown : 1;
  curl_bit negative_answer : 1;
};

c_fwd struct Curl_easy;

c_fwd struct connectdata;

c_fwd struct Curl_multi;

c_fwd struct Curl_easy;

c_fwd struct connectdata;

c_struct ssl_filter_config {
  char * CApath;
  char * CAfile;
  char * issuercert;
  char * clientcert;
  char * cipher_list;
  char * cipher_list13;
  char * signature_algorithms;
  char * pinned_key;
  char * CRLfile;
  char * cert_type;
  char * key;
  char * key_type;
  char * key_passwd;
  struct curl_blob * cert_blob;
  struct curl_blob * ca_info_blob;
  struct curl_blob * issuercert_blob;
  struct curl_blob * key_blob;
  char * curves;
  uint32_t version_max;
  uint8_t ssl_options;
  uint8_t version;
  curl_bit verifypeer : 1;
  curl_bit verifyhost : 1;
  curl_bit verifystatus : 1;
  curl_bit native_ca_store : 1;
  curl_bit cache_session : 1;
  curl_bit deep_copy : 1;
  curl_bit earlydata : 1;
  curl_bit auto_client_cert : 1;
  curl_bit enable_beast : 1;
  curl_bit no_partialchain : 1;
  curl_bit no_revoke : 1;
  curl_bit revoke_best_effort : 1;
};

c_struct ssl_easy_config {
  long certverifyresult;
  uint32_t version_max;
  uint8_t version;
  uint8_t ssl_options;
  curl_bit verifypeer : 1;
  curl_bit verifyhost : 1;
  curl_bit verifystatus : 1;
  curl_bit cache_session : 1;
  curl_bit certinfo : 1;
  curl_bit custom_cafile : 1;
  curl_bit custom_capath : 1;
  curl_bit custom_cablob : 1;
};

c_proto void Curl_ssl_conn_config_update(struct Curl_easy * data, _Bool for_proxy);

c_typedef_fn CURLcode Curl_send(struct Curl_easy *, const uint8_t *, size_t, _Bool, size_t *);

c_typedef_fn CURLcode Curl_recv(struct Curl_easy *, char *, size_t, size_t *);

c_enum mimekind {
  MIMEKIND_NONE = 0,
  MIMEKIND_DATA,
  MIMEKIND_FILE,
  MIMEKIND_CALLBACK,
  MIMEKIND_MULTIPART,
  MIMEKIND_LAST
};

c_enum mimestate {
  MIMESTATE_BEGIN,
  MIMESTATE_CURLHEADERS,
  MIMESTATE_USERHEADERS,
  MIMESTATE_EOH,
  MIMESTATE_BODY,
  MIMESTATE_BOUNDARY1,
  MIMESTATE_BOUNDARY2,
  MIMESTATE_CONTENT,
  MIMESTATE_END,
  MIMESTATE_LAST
};

c_struct mime_encoder {
  const char * name;
  size_t (*encodefunc)(char *, size_t, _Bool, curl_mimepart *);
  curl_off_t (*sizefunc)(curl_mimepart *);
};

c_struct mime_encoder_state {
  size_t pos;
  size_t bufbeg;
  size_t bufend;
  char buf[256];
};

c_struct mime_state {
  enum mimestate state;
  void * ptr;
  curl_off_t offset;
};

c_struct curl_mime {
  curl_mimepart * parent;
  curl_mimepart * firstpart;
  curl_mimepart * lastpart;
  char boundary[47];
  struct mime_state state;
};

c_struct curl_mimepart {
  curl_mime * parent;
  curl_mimepart * nextpart;
  enum mimekind kind;
  unsigned int flags;
  char * data;
  curl_read_callback readfunc;
  curl_seek_callback seekfunc;
  curl_free_callback freefunc;
  void * arg;
  FILE * fp;
  struct curl_slist * curlheaders;
  struct curl_slist * userheaders;
  char * mimetype;
  char * filename;
  char * name;
  curl_off_t datasize;
  struct mime_state state;
  const struct mime_encoder * encoder;
  struct mime_encoder_state encstate;
  size_t lastreadstatus;
};

c_proto void Curl_mime_initpart(struct curl_mimepart * part);

c_proto void Curl_mime_cleanpart(struct curl_mimepart * part);

c_proto CURLcode Curl_mime_set_subparts(struct curl_mimepart * part, struct curl_mime * subparts, int take_ownership);

c_fwd struct Curl_easy;

c_fwd struct connectdata;

c_typedef curl_off_t curl_prot_t;

c_typedef enum { FOLLOW_NONE, FOLLOW_FAKE, FOLLOW_RETRY, FOLLOW_REDIR } followtype;

c_typedef enum { DOMORE_GOBACK = -1, DOMORE_INCOMPLETE = 0, DOMORE_DONE = 1 } domore;

c_struct Curl_protocol {
  CURLcode (*setup_connection)(struct Curl_easy *, struct connectdata *);
  CURLcode (*setup_filters)(struct Curl_easy *, struct Curl_cfilter *);
  CURLcode (*do_it)(struct Curl_easy *, _Bool *);
  CURLcode (*done)(struct Curl_easy *, CURLcode, _Bool);
  CURLcode (*do_more)(struct Curl_easy *, domore *);
  CURLcode (*connect_it)(struct Curl_easy *, _Bool *);
  CURLcode (*connecting)(struct Curl_easy *, _Bool *);
  CURLcode (*doing)(struct Curl_easy *, _Bool *);
  CURLcode (*proto_pollset)(struct Curl_easy *, struct easy_pollset *);
  CURLcode (*doing_pollset)(struct Curl_easy *, struct easy_pollset *);
  CURLcode (*domore_pollset)(struct Curl_easy *, struct easy_pollset *);
  CURLcode (*perform_pollset)(struct Curl_easy *, struct easy_pollset *);
  CURLcode (*disconnect)(struct Curl_easy *, struct connectdata *, _Bool);
  CURLcode (*write_resp)(struct Curl_easy *, const char *, size_t, _Bool);
  CURLcode (*write_resp_hd)(struct Curl_easy *, const char *, size_t, _Bool);
  _Bool (*connection_is_dead)(struct Curl_easy *, struct connectdata *);
  void (*attach)(struct Curl_easy *, struct connectdata *);
  CURLcode (*follow)(struct Curl_easy *, const char *, followtype);
};

c_struct Curl_scheme {
  const char * name;
  const struct Curl_protocol * run;
  curl_prot_t protocol;
  curl_prot_t family;
  uint32_t flags;
  uint16_t defport;
};

c_proto const struct Curl_scheme * Curl_getn_scheme(const char * scheme, size_t len);

c_enum {
  HTTPREQ_GET,
  HTTPREQ_POST,
  HTTPREQ_POST_FORM,
  HTTPREQ_POST_MIME,
  HTTPREQ_PUT,
  HTTPREQ_HEAD
};

c_typedef unsigned char http_majors;

c_struct http_negotiation {
  unsigned char rcvd_min;
  http_majors wanted;
  http_majors allowed;
  http_majors preferred;
  curl_bit h2_upgrade : 1;
  curl_bit h2_prior_knowledge : 1;
  curl_bit accept_09 : 1;
  curl_bit only_10 : 1;
};

c_typedef void (*wildcard_dtor)(void *);

c_fwd struct ftp_wc;

c_struct WildcardData {
  char * path;
  char * pattern;
  struct Curl_llist filelist;
  struct ftp_wc * ftpwc;
  wildcard_dtor dtor;
  unsigned char state;
};

c_fwd struct Curl_easy;

c_struct uint32_bset {
  uint64_t * slots;
  uint32_t nslots;
  uint32_t first_slot_used;
};

c_struct uint32_tbl {
  void * * rows;
  uint32_t nrows;
  uint32_t nentries;
  uint32_t last_key_added;
};

c_fwd struct connectdata;

c_fwd struct Curl_easy;

c_fwd struct Curl_multi;

c_fwd struct Curl_share;

c_struct cpool {
  struct uint32_tbl conns;
  struct uint32_bset idles;
  struct Curl_hash dest2bundle;
  curl_off_t next_connection_id;
  curl_off_t next_easy_id;
  struct curltime last_cleanup;
  struct Curl_share * share;
  curl_bit locked : 1;
  curl_bit initialized : 1;
  curl_bit in_shutdown : 1;
};

c_struct ptrarray {
  void * * data;
  uint32_t n;
  uint32_t capacity;
};

c_fwd struct connectdata;

c_fwd struct Curl_easy;

c_fwd struct Curl_multi;

c_fwd struct Curl_share;

c_struct cshutdn {
  struct ptrarray conns;
};

c_fwd struct Curl_easy;

c_fwd struct Curl_multi;

c_struct curl_multi_ev {
  struct Curl_hash sh_entries;
};

c_fwd struct Curl_easy;

c_fwd struct Curl_multi;

c_fwd struct mntfy_chunk;

c_struct curl_multi_ntfy {
  curl_notify_callback ntfy_cb;
  void * ntfy_cb_data;
  struct mntfy_chunk * head;
  struct mntfy_chunk * tail;
  uint32_t flags;
  CURLMcode failure;
};

c_fwd struct Curl_easy;

c_fwd struct connectdata;

c_fwd struct Curl_multi;

c_struct Curl_dnscache {
  struct Curl_hash entries;
};

c_fwd struct connectdata;

c_fwd struct Curl_easy;

c_struct Curl_fixed_buf {
  size_t len;
  char data[1];
};

c_fwd struct Curl_ssl_scache;

c_fwd struct curl_thrdq;

c_struct Curl_multi {
  uint32_t magic;
  uint32_t xfers_alive;
  uint32_t xfers_really_alive;
  uint32_t max_concurrent_streams;
  curl_off_t xfers_total_ever;
  struct uint32_tbl xfers;
  struct uint32_bset process;
  struct uint32_bset dirty;
  struct uint32_bset pending;
  struct uint32_bset msgsent;
  struct Curl_mapi_stack callstack;
  struct Curl_timeouts timeouts;
  struct Curl_easy * admin;
  curl_socket_callback socket_cb;
  void * socket_userp;
  curl_push_callback push_cb;
  void * push_userp;
  struct Curl_dnscache dnscache;
  struct Curl_ssl_scache * ssl_scache;
  struct curl_thrdq * resolv_thrdq;
  struct Curl_fixed_buf * xfer_buf;
  struct Curl_fixed_buf * xfer_ulbuf;
  struct Curl_fixed_buf * xfer_sockbuf;
  struct curl_multi_ev ev;
  struct curl_multi_ntfy ntfy;
  struct Curl_hash proto_hash;
  struct cshutdn cshutdn;
  struct cpool cpool;
  timediff_t last_expire_offset_us;
  curl_multi_timer_callback timer_cb;
  void * timer_userp;
  curl_socket_t wakeup_pair[2];
  curl_socket_t wakeup_internal[2];
  uint32_t max_host_connections;
  uint32_t max_total_connections;
  uint32_t maxconnects;
  uint32_t last_pending_mid;
  uint32_t last_resolv_id;
  curl_bit ipv6_works : 1;
  curl_bit multiplexing : 1;
  curl_bit recheckstate : 1;
  curl_bit ssl_seeded : 1;
  curl_bit dead : 1;
  curl_bit last_timeout_set : 1;
  curl_bit xfer_buf_borrowed : 1;
  curl_bit xfer_ulbuf_borrowed : 1;
  curl_bit xfer_sockbuf_borrowed : 1;
  curl_bit quick_exit : 1;
};

c_fwd struct Curl_easy;

c_fwd struct connectdata;

c_fwd struct ip_quadruple;

c_proto CURLcode Curl_parse_interface(const char * input, char * * dev, char * * iface, char * * host);

c_struct digestdata {
  struct Curl_creds * creds;
  struct Curl_peer * origin;
  char * nonce;
  char * cnonce;
  char * realm;
  char * opaque;
  char * qop;
  char * algorithm;
  int nc;
  uint8_t algo;
  curl_bit stale : 1;
  curl_bit userhash : 1;
};

c_struct ConnectBits {
  curl_bit connect_only : 1;
  curl_bit origin_is_proxy : 1;
  curl_bit socks5_authenticated : 1;
  curl_bit want_recv : 1;
  curl_bit want_send : 1;
  curl_bit close : 1;
  curl_bit reuse : 1;
  curl_bit altused : 1;
  curl_bit do_more : 1;
  curl_bit protoconnstart : 1;
  curl_bit retry : 1;
  curl_bit ftp_use_epsv : 1;
  curl_bit ftp_use_eprt : 1;
  curl_bit ftp_use_data_ssl : 1;
  curl_bit bound : 1;
  curl_bit upgrade_in_progress : 1;
  curl_bit multiplex : 1;
  curl_bit tcp_fastopen : 1;
  curl_bit tls_enable_alpn : 1;
  curl_bit sock_accepted : 1;
  curl_bit parallel_connect : 1;
  curl_bit aborted : 1;
  curl_bit no_reuse : 1;
  curl_bit shutdown_handler : 1;
  curl_bit shutdown_filters : 1;
  curl_bit dns_resolved : 1;
};

c_struct ip_quadruple {
  char remote_ip[46];
  char local_ip[46];
  uint16_t remote_port;
  uint16_t local_port;
  uint8_t transport;
};

c_struct connectdata {
  curl_off_t connection_id;
  struct Curl_multi * attached_multi;
  struct Curl_peer * origin;
  struct Curl_peer * via_peer;
  struct Curl_peer * origin2;
  struct Curl_peer * via_peer2;
  struct Curl_creds * creds;
  struct Curl_peer * creds_origin;
  const struct Curl_scheme * scheme;
  struct Curl_hash meta_hash;
  char * destination;
  struct curltime created;
  timediff_t lastused_ms;
  timediff_t lastchecked_ms;
  timediff_t lastupkeep_ms;
  timediff_t connect_start_ms;
  struct proxy_info socks_proxy;
  struct proxy_info http_proxy;
  struct Curl_cfchain chain;
  Curl_recv * do_recv;
  Curl_send * do_send;
  curl_closesocket_callback fclosesocket;
  void * closesocket_client;
  struct ssl_filter_config ssl_config;
  struct ssl_filter_config proxy_ssl_config;
  char * options;
  char * interface_opts;
  struct ConnectBits bits;
  uint32_t attached_xfers;
  uint32_t cpid;
  uint32_t scope_id;
  uint16_t localportrange;
  uint16_t localport;
  uint8_t transport_wanted;
  uint8_t ip_version;
  uint8_t httpversion_seen;
  uint8_t gssapi_delegation;
};

c_struct PureInfo {
  struct ip_quadruple primary;
  struct curl_certinfo certs;
  time_t filetime;
  curl_off_t request_size;
  curl_off_t numconnects;
  char * contenttype;
  char * wouldredirect;
  char * effective_url;
  curl_off_t retry_after;
  const char * conn_scheme;
  int httpcode;
  int httpproxycode;
  int httpversion;
  uint32_t conn_protocol;
  uint32_t proxyauthavail;
  uint32_t httpauthavail;
  uint32_t proxyauthpicked;
  uint32_t httpauthpicked;
  uint32_t header_size;
  uint8_t pxcode;
  curl_bit timecond : 1;
  curl_bit used_proxy : 1;
};

c_struct pgrs_dir {
  curl_off_t total_size;
  curl_off_t cur_size;
  curl_off_t speed;
  struct Curl_rlimit rlimit;
};

c_struct Progress {
  struct curltime now;
  struct curltime start;
  struct pgrs_dir ul;
  struct pgrs_dir dl;
  curl_off_t deliver;
  curl_off_t current_speed;
  curl_off_t earlydata_sent;
  struct {
    timediff_t startop_us;
    timediff_t startsingle_us;
    timediff_t startqueue_us;
    timediff_t startredirect_us;
    timediff_t lastshow_us;
  } delta;
  struct {
    timediff_t spent_us;
    timediff_t queued_us;
    timediff_t nslookup_us;
    timediff_t connect_us;
    timediff_t appconnect_us;
    timediff_t pretransfer_us;
    timediff_t starttransfer_us;
    timediff_t posttransfer_us;
  } total;
  curl_off_t speed_amount[6];
  timediff_t speed_time[6];
  uint32_t speeder_c;
  curl_bit hide : 1;
  curl_bit ul_size_known : 1;
  curl_bit dl_size_known : 1;
  curl_bit headers_out : 1;
  curl_bit callback : 1;
  curl_bit startransfer_added : 1;
};

c_struct auth {
  uint32_t want;
  uint32_t picked;
  uint32_t avail;
  curl_bit done : 1;
  curl_bit multipass : 1;
};

c_struct expire_timers {
  struct Curl_tree splaynode;
  timediff_t offset_us[13];
  uint8_t next[13];
  uint8_t first;
};

c_struct urlpieces {
  char * options;
  char * path;
  char * query;
};

c_fwd struct curl_trc_feat;

c_struct UrlState {
  struct Curl_peer * initial_origin;
  struct Curl_peer * origin;
  struct curltime keeps_speed;
  struct dynbuf headerb;
  int os_errno;
  int requests;
  void (*prev_signal)(int);
  char * envproxy;
  struct digestdata digest;
  struct digestdata proxydigest;
  struct auth authhost;
  struct auth authproxy;
  struct Curl_resolv_async * async;
  struct expire_timers timeouts;
  char * most_recent_ftp_entrypath;
  char * range;
  curl_off_t resume_from;
  curl_off_t infilesize;
  curl_read_callback fread_func;
  void * in;
  CURLU * uh;
  struct urlpieces up;
  struct bufref url;
  struct bufref referer;
  curl_mimepart * mimepost;
  curl_mimepart * formp;
  struct Curl_llist httphdrs;
  struct curl_header headerout[2];
  unsigned int nh_origin;
  int nh_request;
  size_t nh_count;
  struct curl_slist * cookielist;
  struct curl_trc_feat * feat;
  struct store_netrc netrc;
  struct Curl_creds * creds;
  char * rangeline;
  char * http_host;
  struct http_negotiation http_neg;
  struct Curl_peer * rtsp_session_origin;
  char * session_id;
  uint8_t rtp_channel_mask[32];
  uint32_t rtsp_next_client_CSeq;
  uint32_t rtsp_next_server_CSeq;
  uint32_t rtsp_CSeq_recv;
  curl_off_t last_conn_id;
  uint32_t last_cpid;
  uint16_t followlocation;
  uint8_t retrycount;
  uint8_t httpreq;
  curl_bit really_alive : 1;
  curl_bit this_is_a_follow : 1;
  curl_bit errorbuf : 1;
  curl_bit allow_port : 1;
  curl_bit authproblem : 1;
  curl_bit wildcardmatch : 1;
  curl_bit disableexpect : 1;
  curl_bit use_range : 1;
  curl_bit rangestringalloc : 1;
  curl_bit done : 1;
  curl_bit cookie_engine : 1;
  curl_bit prefer_ascii : 1;
  curl_bit list_only : 1;
  curl_bit wildcard_resolve : 1;
  curl_bit upload : 1;
  curl_bit internal : 1;
  curl_bit http_ignorecustom : 1;
  curl_bit http_hd_te : 1;
  curl_bit http_hd_upgrade : 1;
  curl_bit http_hd_h2_settings : 1;
  curl_bit maybe_folded : 1;
  curl_bit leading_unfold : 1;
  curl_bit still_connecting : 1;
  curl_bit resolve_loaded : 1;
};

c_enum dupstring {
  STRING_CERT,
  STRING_CERT_TYPE,
  STRING_KEY,
  STRING_KEY_PASSWD,
  STRING_KEY_TYPE,
  STRING_SSL_CAPATH,
  STRING_SSL_CAFILE,
  STRING_SSL_PINNEDPUBLICKEY,
  STRING_SSL_CIPHER_LIST,
  STRING_SSL_CIPHER13_LIST,
  STRING_SSL_CRLFILE,
  STRING_SSL_ISSUERCERT,
  STRING_SERVICE_NAME,
  STRING_CERT_PROXY,
  STRING_CERT_TYPE_PROXY,
  STRING_KEY_PROXY,
  STRING_KEY_PASSWD_PROXY,
  STRING_KEY_TYPE_PROXY,
  STRING_SSL_CAPATH_PROXY,
  STRING_SSL_CAFILE_PROXY,
  STRING_SSL_PINNEDPUBLICKEY_PROXY,
  STRING_SSL_CIPHER_LIST_PROXY,
  STRING_SSL_CIPHER13_LIST_PROXY,
  STRING_SSL_CRLFILE_PROXY,
  STRING_SSL_ISSUERCERT_PROXY,
  STRING_PROXY_SERVICE_NAME,
  STRING_COOKIE,
  STRING_COOKIEJAR,
  STRING_CUSTOMREQUEST,
  STRING_DEFAULT_PROTOCOL,
  STRING_INTERFACE_OPT,
  STRING_ENCODING,
  STRING_FTP_ACCOUNT,
  STRING_FTP_ALTERNATIVE_TO_USER,
  STRING_FTPPORT,
  STRING_NETRC_FILE,
  STRING_PROXY,
  STRING_PRE_PROXY,
  STRING_SET_RANGE,
  STRING_SET_REFERER,
  STRING_SET_URL,
  STRING_USERAGENT,
  STRING_SSL_ENGINE,
  STRING_USERNAME,
  STRING_PASSWORD,
  STRING_OPTIONS,
  STRING_PROXYUSERNAME,
  STRING_PROXYPASSWORD,
  STRING_NOPROXY,
  STRING_RTSP_SESSION_ID,
  STRING_RTSP_STREAM_URI,
  STRING_RTSP_TRANSPORT,
  STRING_MAIL_FROM,
  STRING_MAIL_AUTH,
  STRING_BEARER,
  STRING_UNIX_SOCKET_PATH,
  STRING_TARGET,
  STRING_DOH,
  STRING_ALTSVC,
  STRING_HSTS,
  STRING_SASL_AUTHZID,
  STRING_SSL_EC_CURVES,
  STRING_AWS_SIGV4,
  STRING_HAPROXY_CLIENT_IP,
  STRING_ECH_CONFIG,
  STRING_ECH_PUBLIC,
  STRING_SSL_SIGNATURE_ALGORITHMS,
  STRING_LAST
};

c_enum dupblob {
  BLOB_CERT,
  BLOB_KEY,
  BLOB_SSL_ISSUERCERT,
  BLOB_CAINFO,
  BLOB_CERT_PROXY,
  BLOB_KEY_PROXY,
  BLOB_SSL_ISSUERCERT_PROXY,
  BLOB_CAINFO_PROXY,
  BLOB_LAST
};

c_struct UserDefined {
  FILE * err;
  void * debugdata;
  char * errorbuffer;
  void * out;
  void * in_set;
  void * writeheader;
  uint32_t httpauth;
  uint32_t proxyauth;
  void * postfields;
  curl_seek_callback seek_func;
  curl_off_t postfieldsize;
  curl_write_callback fwrite_func;
  curl_write_callback fwrite_header;
  curl_write_callback fwrite_rtp;
  curl_read_callback fread_func_set;
  curl_progress_callback fprogress;
  curl_xferinfo_callback fxferinfo;
  curl_debug_callback fdebug;
  curl_ioctl_callback ioctl_func;
  curl_sockopt_callback fsockopt;
  void * sockopt_client;
  curl_opensocket_callback fopensocket;
  void * opensocket_client;
  curl_closesocket_callback fclosesocket;
  void * closesocket_client;
  curl_prereq_callback fprereq;
  void * prereq_userp;
  void * seek_client;
  curl_hstsread_callback hsts_read;
  void * hsts_read_userp;
  curl_hstswrite_callback hsts_write;
  void * hsts_write_userp;
  void * progress_client;
  void * ioctl_client;
  timediff_t conn_max_idle_ms;
  timediff_t conn_max_age_ms;
  curl_off_t filesize;
  curl_off_t low_speed_limit;
  curl_off_t max_send_speed;
  curl_off_t max_recv_speed;
  curl_off_t set_resume_from;
  struct curl_slist * headers;
  struct curl_httppost * httppost;
  struct {
    struct Curl_frzn_strs * resolve;
    struct Curl_frzn_strs * connect_to;
    struct Curl_frzn_strs * hsts_files;
    struct Curl_frzn_strs * http200aliases;
    struct Curl_frzn_strs * quote;
    struct Curl_frzn_strs * postquote;
    struct Curl_frzn_strs * prequote;
    struct Curl_frzn_strs * mail_rcpt;
    struct Curl_frzn_strs * telnet_options;
    curl_mimepart * mimepostp;
    char * str_copypostfields;
    struct curl_blob * blobs[8];
  } a;
  time_t timevalue;
  struct ssl_easy_config ssl;
  curl_ssl_ctx_callback ssl_fsslctx;
  void * ssl_fsslctxp;
  struct ssl_easy_config proxy_ssl;
  struct curl_slist * proxyheaders;
  uint16_t proxyport;
  uint8_t proxytype;
  uint8_t socks5auth;
  timediff_t dns_cache_timeout_ms;
  uint32_t buffer_size;
  uint32_t upload_buffer_size;
  void * private_data;
  curl_off_t max_filesize;
  timediff_t accepttimeout;
  struct u8_strset strings;
  uint32_t new_file_perms;
  uint32_t scope_id;
  curl_prot_t allowed_protocols;
  curl_prot_t redir_protocols;
  void * rtp_out;
  curl_chunk_bgn_callback chunk_bgn;
  curl_chunk_end_callback chunk_end;
  curl_fnmatch_callback fnmatch;
  void * fnmatch_data;
  void * wildcardptr;
  timediff_t timeout;
  timediff_t connecttimeout;
  timediff_t happy_eyeballs_timeout;
  timediff_t server_response_timeout;
  timediff_t shutdowntimeout;
  curl_resolver_start_callback resolver_start;
  void * resolver_start_client;
  timediff_t upkeep_interval_ms;
  CURLU * uh;
  void * trailer_data;
  curl_trailer_callback trailer_callback;
  int ssl_ca_cache_timeout;
  int tcp_keepidle;
  int tcp_keepintvl;
  int tcp_keepcnt;
  uint32_t maxconnects;
  short maxredirs;
  uint16_t expect_100_timeout;
  uint16_t use_port;
  uint16_t low_speed_time;
  uint16_t localport;
  uint16_t localportrange;
  uint16_t tftp_blksize;
  uint8_t rtspreq;
  uint8_t use_netrc;
  uint8_t ftp_create_missing_dirs;
  uint8_t ftp_filemethod;
  uint8_t ftpsslauth;
  uint8_t ftp_ccc;
  uint8_t httpsig_algorithm;
  uint8_t use_ssl;
  uint8_t timecondition;
  uint8_t method;
  uint8_t httpwant;
  uint8_t ipver;
  uint8_t upload_flags;
  uint8_t http_follow_mode;
  curl_bit connect_only : 1;
  curl_bit connect_only_ws : 1;
  curl_bit mail_rcpt_allowfails : 1;
  curl_bit mime_formescape : 1;
  curl_bit is_fread_set : 1;
  curl_bit tftp_no_options : 1;
  curl_bit sep_headers : 1;
  curl_bit cookiesession : 1;
  curl_bit crlf : 1;
  curl_bit quick_exit : 1;
  curl_bit get_filetime : 1;
  curl_bit tunnel_thru_httpproxy : 1;
  curl_bit prefer_ascii : 1;
  curl_bit remote_append : 1;
  curl_bit list_only : 1;
  curl_bit ftp_use_port : 1;
  curl_bit ftp_use_epsv : 1;
  curl_bit ftp_use_eprt : 1;
  curl_bit ftp_use_pret : 1;
  curl_bit ftp_skip_ip : 1;
  curl_bit wildcard_enabled : 1;
  curl_bit http_fail_on_error : 1;
  curl_bit http_keep_sending_on_error : 1;
  curl_bit http_transfer_encoding : 1;
  curl_bit allow_auth_to_other_hosts : 1;
  curl_bit include_header : 1;
  curl_bit http_set_referer : 1;
  curl_bit http_auto_referer : 1;
  curl_bit opt_no_body : 1;
  curl_bit verbose : 1;
  curl_bit reuse_forbid : 1;
  curl_bit reuse_fresh : 1;
  curl_bit no_signal : 1;
  curl_bit tcp_nodelay : 1;
  curl_bit ignorecl : 1;
  curl_bit http_te_skip : 1;
  curl_bit http_ce_skip : 1;
  curl_bit proxy_transfer_mode : 1;
  curl_bit socks5_auth_only : 1;
  curl_bit sasl_ir : 1;
  curl_bit tcp_keepalive : 1;
  curl_bit tcp_fastopen : 1;
  curl_bit ssl_enable_alpn : 1;
  curl_bit path_as_is : 1;
  curl_bit pipewait : 1;
  curl_bit suppress_connect_headers : 1;
  curl_bit dns_shuffle_addresses : 1;
  curl_bit haproxyprotocol : 1;
  curl_bit abstract_unix_socket : 1;
  curl_bit disallow_username_in_url : 1;
  curl_bit doh : 1;
  curl_bit doh_verifypeer : 1;
  curl_bit doh_verifyhost : 1;
  curl_bit doh_verifystatus : 1;
  curl_bit http09_allowed : 1;
  curl_bit ws_raw_mode : 1;
  curl_bit ws_no_auto_pong : 1;
  curl_bit post301 : 1;
  curl_bit post302 : 1;
  curl_bit post303 : 1;
  curl_bit engine_default : 1;
  curl_bit never_retry : 1;
};

c_typedef_fn void multi_sub_xfer_done_cb(struct Curl_easy *, struct Curl_easy *, CURLcode);

c_fwd struct altsvcinfo;

c_fwd struct hsts;

c_struct Curl_easy {
  uint32_t magic;
  uint32_t mid;
  struct connectdata * conn;
  struct Curl_multi * multi;
  struct Curl_eapi_stack callstack;
  struct Curl_share * share;
  struct Curl_multi * multi_easy;
  struct CURLMsg msg;
  curl_off_t id;
  multi_sub_xfer_done_cb * sub_xfer_done;
  struct Curl_hash meta_hash;
  struct SingleRequest req;
  struct UserDefined set;
  struct CookieInfo * cookies;
  struct hsts * hsts;
  struct altsvcinfo * asi;
  struct Progress progress;
  struct UrlState state;
  struct WildcardData * wildcard;
  struct PureInfo info;
  struct curl_tlssessioninfo tsi;
  uint32_t master_mid;
  uint8_t mstate;
  uint8_t done;
};

c_proto CURLcode Curl_parse_login_details(const char * login, const size_t len, char * * userp, char * * passwdp, char * * optionsp);

c_fwd struct Curl_cwriter;

c_proto char * Curl_get_content_encodings(void);

c_global extern const unsigned char Curl_touppermap[256];

c_global extern const unsigned char Curl_tolowermap[256];

c_fn static inline char Curl_raw_toupper(char in) {
  return (char)Curl_touppermap[(unsigned char)in];
}

c_fn static inline char Curl_raw_tolower(char in) {
  return (char)Curl_tolowermap[(unsigned char)in];
}

c_fwd struct Curl_ssl_scache;

c_struct Curl_share {
  unsigned int magic;
  unsigned int specifier;
  curl_refcount ref_count;
  pthread_mutex_t lock;
  int has_been_shared;
  curl_lock_function lockfunc;
  curl_unlock_function unlockfunc;
  void * clientdata;
  struct Curl_easy * admin;
  struct cpool cpool;
  struct Curl_dnscache dnscache;
  struct CookieInfo * cookies;
  struct hsts * hsts;
  struct Curl_ssl_scache * ssl_scache;
};

c_proto CURLSHcode Curl_share_lock(struct Curl_easy * data, curl_lock_data type, curl_lock_access accesstype);

c_proto CURLSHcode Curl_share_unlock(struct Curl_easy * data, curl_lock_data type);

c_proto CURLcode Curl_share_easy_unlink(struct Curl_easy * data);

c_proto CURLcode Curl_share_easy_link(struct Curl_easy * data, struct Curl_share * share);

c_proto curl_sslbackend Curl_ssl_backend(void);

c_proto _Bool Curl_ssl_cert_status_request(void);

c_proto _Bool Curl_ssl_supports(struct Curl_easy * data, unsigned int ssl_option);

c_proto void Curl_failf(struct Curl_easy * data, const char * fmt, ...);

c_proto void Curl_infof(struct Curl_easy * data, const char * fmt, ...);

c_struct curl_trc_feat {
  const char * name;
  int log_level;
};

c_proto CURLcode Curl_setopt_SSLVERSION(struct Curl_easy * data, CURLoption option, long arg);

c_proto CURLcode Curl_setstropt(struct Curl_easy * data, enum dupstring id, const char * s);

c_proto CURLcode Curl_setblobopt(struct curl_blob * * blobp, const struct curl_blob * blob);

c_proto CURLcode Curl_vsetopt(struct Curl_easy * data, CURLoption option, va_list param);

c_struct altsvcinfo {
  char * filename;
  struct Curl_llist list;
  long flags;
};

c_proto struct altsvcinfo * Curl_altsvc_init(void);

c_proto CURLcode Curl_altsvc_load(struct altsvcinfo * asi, const char * file);

c_proto CURLcode Curl_altsvc_ctrl(struct Curl_easy * data, const long ctrl);

c_fwd struct hsts;

c_struct hsts {
  struct Curl_llist list;
  char * filename;
  unsigned int flags;
};

c_proto struct hsts * Curl_hsts_init(void);

c_proto void Curl_hsts_cleanup(struct hsts * * hp);

c_proto void * curlx_memdup0(const char * src, size_t length);

c_enum urlreject { REJECT_NADA = 2, REJECT_CTRL, REJECT_ZERO };

c_proto CURLcode Curl_urldecode(const char * string, size_t length, char * * ostring, size_t * olen, enum urlreject ctrl);

c_proto void Curl_auth_digest_cleanup(struct digestdata * digest);

c_fn static CURLcode setopt_set_timeout_sec(timediff_t * ptimeout_ms, long secs) {
  if (secs < 0)
    return CURLE_BAD_FUNCTION_ARGUMENT;
  if (secs > (9223372036854775807L / 1000)) {
    *ptimeout_ms = 9223372036854775807L;
    return CURLE_OK;
  }
  *ptimeout_ms = (timediff_t)secs * 1000;
  return CURLE_OK;
}

c_fn static CURLcode setopt_set_timeout_ms(timediff_t * ptimeout_ms, long ms) {
  if (ms < 0)
    return CURLE_BAD_FUNCTION_ARGUMENT;
  *ptimeout_ms = (timediff_t)ms;
  return CURLE_OK;
}

c_fn CURLcode Curl_setstropt(struct Curl_easy * data, enum dupstring id, const char * s) {
  size_t slen = s ? strlen(s) : 0;
  do {
  } while (0);
  if (s && (slen > 8000000))
    return CURLE_BAD_FUNCTION_ARGUMENT;
  return Curl_u8_strset_setx(&(data)->set.strings, (uint8_t)((uint8_t)id), s, slen);
}

c_fn CURLcode Curl_setblobopt(struct curl_blob * * blobp, const struct curl_blob * blob) {
  do {
    Curl_cfree(*blobp);
    (*blobp) = ((void *)0);
  } while (0);
  if (blob) {
    struct curl_blob * nblob;
    if (!blob->data || !blob->len || (blob->len > 8000000))
      return CURLE_BAD_FUNCTION_ARGUMENT;
    nblob = (struct curl_blob *)Curl_cmalloc((sizeof(struct curl_blob)) + ((blob->flags & 1) ? blob->len : 0));
    if (!nblob)
      return CURLE_OUT_OF_MEMORY;
    *nblob = *blob;
    if (blob->flags & 1) {
      nblob->data = (char *)nblob + (sizeof(struct curl_blob));
      memcpy(nblob->data, blob->data, blob->len);
    }
    *blobp = nblob;
    return CURLE_OK;
  }
  return CURLE_OK;
}

c_fn static CURLcode setstropt_userpwd(const char * option, char * * userp, char * * passwdp) {
  char * user = ((void *)0);
  char * passwd = ((void *)0);
  do {
  } while (0);
  do {
  } while (0);
  if (option) {
    size_t len = strlen(option);
    CURLcode result;
    if (len > 8000000)
      return CURLE_BAD_FUNCTION_ARGUMENT;
    result = Curl_parse_login_details(option, len, &user, &passwd, ((void *)0));
    if (result)
      return result;
  }
  Curl_cfree(*userp);
  *userp = user;
  curlx_strzero(*passwdp);
  Curl_cfree(*passwdp);
  *passwdp = passwd;
  return CURLE_OK;
}

c_fn static CURLcode setstropt_interface(struct Curl_easy * data, char * option) {
  if (option && !option[0])
    option = ((void *)0);
  if (option) {
    CURLcode result = Curl_parse_interface(option, ((void *)0), ((void *)0), ((void *)0));
    if (result)
      return result;
    return Curl_u8_strset_setx(&(data)->set.strings, (uint8_t)(STRING_INTERFACE_OPT), option, strlen(option));
  }
  Curl_u8_strset_unset(&(data)->set.strings, (uint8_t)(STRING_INTERFACE_OPT));
  return CURLE_OK;
}

c_fn static CURLcode protocol2num(const char * str, curl_prot_t * val) {
  *val = 0;
  if (!str)
    return CURLE_BAD_FUNCTION_ARGUMENT;
  if (curl_strequal(str, "all")) {
    *val = ~(curl_prot_t)0;
    return CURLE_OK;
  }
  do {
    const char * token = str;
    size_t tlen;
    str = (const char *)(strchr(str, ','));
    tlen = str ? (size_t)(str - token) : strlen(token);
    if (tlen) {
      const struct Curl_scheme * h = Curl_getn_scheme(token, tlen);
      if (!h || !h->run)
        return CURLE_UNSUPPORTED_PROTOCOL;
      *val |= h->protocol;
    }
  } while (str && str++);
  if (!*val)
    return CURLE_BAD_FUNCTION_ARGUMENT;
  return CURLE_OK;
}

c_fn static CURLcode httpauth(struct Curl_easy * data, _Bool proxy, unsigned long auth) {
  if (auth != ((unsigned long)0)) {
    int bitcheck = 0;
    _Bool authbits = 0;
    if (auth & (((unsigned long)1) << 4)) {
      auth |= (((unsigned long)1) << 1);
      auth &= ~(((unsigned long)1) << 4);
    }
    auth &= ~(((unsigned long)1) << 3);
    auth &= ~(((unsigned long)1) << 2);
    while (bitcheck < 31) {
      if (auth & (1UL << bitcheck++)) {
        authbits = 1;
        break;
      }
    }
    if (!authbits)
      return CURLE_NOT_BUILT_IN;
  }
  if (proxy)
    data->set.proxyauth = (uint32_t)auth;
  else
    data->set.httpauth = (uint32_t)auth;
  return CURLE_OK;
}

c_fn static CURLcode setopt_HTTP_VERSION(struct Curl_easy * data, long arg) {
  switch (arg) {
  case 0L:
    break;
  case 1L:
  case 2L:
    break;
  default:
    if (arg < 0L)
      return CURLE_BAD_FUNCTION_ARGUMENT;
  return CURLE_UNSUPPORTED_PROTOCOL;
  }
  data->set.httpwant = (unsigned char)arg;
  return CURLE_OK;
}

c_fn CURLcode Curl_setopt_SSLVERSION(struct Curl_easy * data, CURLoption option, long arg) {
  {
    long version;
    long version_max;
    struct ssl_easy_config * sslc = &data->set.ssl;
    if (option != CURLOPT_SSLVERSION)
      sslc = &data->set.proxy_ssl;
    version = ((arg) & 65535);
    version_max = (long)((unsigned long)(arg) & 4294901760U);
    if (version < 0L || version == 2L || version == 3L || version >= 8L || version_max < 0L || version_max >= (8L << 16))
      return CURLE_BAD_FUNCTION_ARGUMENT;
    if (version == 0L)
      version = 6L;
    sslc->version = (unsigned char)version;
    sslc->version_max = (unsigned int)version_max;
  }
  return CURLE_OK;
}

c_fn static CURLcode setopt_RTSP_REQUEST(struct Curl_easy * data, long arg) {
  if ((arg <= 0L) || (arg >= 12L))
    return CURLE_BAD_FUNCTION_ARGUMENT;
  data->set.rtspreq = (unsigned char)arg;
  return CURLE_OK;
}

c_fn static CURLcode setopt_long_bool(struct Curl_easy * data, CURLoption option, long arg) {
  _Bool enabled = !!arg;
  int ok = 1;
  struct UserDefined * s = &data->set;
  switch (option) {
  case CURLOPT_FORBID_REUSE:
    s->reuse_forbid = enabled;
  break;
  case CURLOPT_FRESH_CONNECT:
    s->reuse_fresh = enabled;
  break;
  case CURLOPT_VERBOSE:
    s->verbose = enabled;
  break;
  case CURLOPT_HEADER:
    s->include_header = enabled;
  break;
  case CURLOPT_NOPROGRESS:
    data->progress.hide = enabled;
  break;
  case CURLOPT_NOBODY:
    s->opt_no_body = enabled;
  if (s->opt_no_body)
    s->method = HTTPREQ_HEAD;
  else
    if (s->method == HTTPREQ_HEAD)
      s->method = HTTPREQ_GET;
  break;
  case CURLOPT_FAILONERROR:
    s->http_fail_on_error = enabled;
  break;
  case CURLOPT_KEEP_SENDING_ON_ERROR:
    s->http_keep_sending_on_error = enabled;
  break;
  case CURLOPT_UPLOAD:
  case CURLOPT_PUT:
    if (enabled) {
      s->method = HTTPREQ_PUT;
      s->opt_no_body = 0;
    } else
      s->method = HTTPREQ_GET;
  break;
  case CURLOPT_FILETIME:
    s->get_filetime = enabled;
  break;
  case CURLOPT_HTTP09_ALLOWED:
    s->http09_allowed = enabled;
  break;
  case CURLOPT_COOKIESESSION:
    s->cookiesession = enabled;
  break;
  case CURLOPT_AUTOREFERER:
    s->http_auto_referer = enabled;
  break;
  case CURLOPT_TRANSFER_ENCODING:
    s->http_transfer_encoding = enabled;
  break;
  case CURLOPT_UNRESTRICTED_AUTH:
    s->allow_auth_to_other_hosts = enabled;
  break;
  case CURLOPT_HTTP_TRANSFER_DECODING:
    s->http_te_skip = !enabled;
  break;
  case CURLOPT_HTTP_CONTENT_DECODING:
    s->http_ce_skip = !enabled;
  break;
  case CURLOPT_HTTPGET:
    if (enabled) {
      s->method = HTTPREQ_GET;
      s->opt_no_body = 0;
    }
  break;
  case CURLOPT_POST:
    if (enabled) {
      s->method = HTTPREQ_POST;
      s->opt_no_body = 0;
    } else
      s->method = HTTPREQ_GET;
  break;
  case CURLOPT_HTTPPROXYTUNNEL:
    s->tunnel_thru_httpproxy = enabled;
  break;
  case CURLOPT_HAPROXYPROTOCOL:
    s->haproxyprotocol = enabled;
  break;
  case CURLOPT_PROXY_SSL_VERIFYPEER:
    s->proxy_ssl.verifypeer = enabled;
  Curl_ssl_conn_config_update(data, 1);
  break;
  case CURLOPT_PROXY_SSL_VERIFYHOST:
    s->proxy_ssl.verifyhost = enabled;
  ok = 2;
  Curl_ssl_conn_config_update(data, 1);
  break;
  case CURLOPT_PROXY_TRANSFER_MODE:
    s->proxy_transfer_mode = enabled;
  break;
  case CURLOPT_DIRLISTONLY:
    s->list_only = enabled;
  break;
  case CURLOPT_APPEND:
    s->remote_append = enabled;
  break;
  case CURLOPT_FTP_USE_EPRT:
    s->ftp_use_eprt = enabled;
  break;
  case CURLOPT_FTP_USE_EPSV:
    s->ftp_use_epsv = enabled;
  break;
  case CURLOPT_FTP_USE_PRET:
    s->ftp_use_pret = enabled;
  break;
  case CURLOPT_FTP_SKIP_PASV_IP:
    s->ftp_skip_ip = enabled;
  break;
  case CURLOPT_WILDCARDMATCH:
    s->wildcard_enabled = enabled;
  break;
  case CURLOPT_CRLF:
    s->crlf = enabled;
  break;
  case CURLOPT_TFTP_NO_OPTIONS:
    s->tftp_no_options = enabled;
  break;
  case CURLOPT_TRANSFERTEXT:
    s->prefer_ascii = enabled;
  break;
  case CURLOPT_SSL_VERIFYPEER:
    s->ssl.verifypeer = enabled;
  Curl_ssl_conn_config_update(data, 0);
  break;
  case CURLOPT_DOH_SSL_VERIFYPEER:
    s->doh_verifypeer = enabled;
  break;
  case CURLOPT_DOH_SSL_VERIFYHOST:
    s->doh_verifyhost = enabled;
  ok = 2;
  break;
  case CURLOPT_DOH_SSL_VERIFYSTATUS:
    if (!Curl_ssl_cert_status_request())
      return CURLE_NOT_BUILT_IN;
  s->doh_verifystatus = enabled;
  ok = 2;
  break;
  case CURLOPT_SSL_VERIFYHOST:
    s->ssl.verifyhost = enabled;
  ok = 2;
  Curl_ssl_conn_config_update(data, 0);
  break;
  case CURLOPT_SSL_VERIFYSTATUS:
    if (!Curl_ssl_cert_status_request())
      return CURLE_NOT_BUILT_IN;
  s->ssl.verifystatus = enabled;
  Curl_ssl_conn_config_update(data, 0);
  break;
  case CURLOPT_CERTINFO:
    if (Curl_ssl_supports(data, (1 << 1)))
      s->ssl.certinfo = enabled;
    else
      return CURLE_NOT_BUILT_IN;
  break;
  case CURLOPT_NOSIGNAL:
    s->no_signal = enabled;
  break;
  case CURLOPT_TCP_NODELAY:
    s->tcp_nodelay = enabled;
  break;
  case CURLOPT_IGNORE_CONTENT_LENGTH:
    s->ignorecl = enabled;
  break;
  case CURLOPT_SSL_SESSIONID_CACHE:
    s->ssl.cache_session = enabled;
  s->proxy_ssl.cache_session = s->ssl.cache_session;
  break;
  case CURLOPT_MAIL_RCPT_ALLOWFAILS:
    s->mail_rcpt_allowfails = enabled;
  break;
  case CURLOPT_SASL_IR:
    s->sasl_ir = enabled;
  break;
  case CURLOPT_TCP_KEEPALIVE:
    s->tcp_keepalive = enabled;
  break;
  case CURLOPT_TCP_FASTOPEN:
    s->tcp_fastopen = enabled;
  break;
  case CURLOPT_SSL_ENABLE_ALPN:
    s->ssl_enable_alpn = enabled;
  break;
  case CURLOPT_PATH_AS_IS:
    s->path_as_is = enabled;
  break;
  case CURLOPT_PIPEWAIT:
    s->pipewait = enabled;
  break;
  case CURLOPT_SUPPRESS_CONNECT_HEADERS:
    s->suppress_connect_headers = enabled;
  break;
  case CURLOPT_DNS_SHUFFLE_ADDRESSES:
    s->dns_shuffle_addresses = enabled;
  break;
  case CURLOPT_DISALLOW_USERNAME_IN_URL:
    s->disallow_username_in_url = enabled;
  break;
  case CURLOPT_QUICK_EXIT:
    s->quick_exit = enabled;
  break;
  default:
    return CURLE_UNKNOWN_OPTION;
  }
  if ((arg > ok) || (arg < 0))
    do {
      if (((data) && (data)->set.verbose && (!(data)->state.feat || ((data)->state.feat->log_level >= 1))))
        Curl_infof(data, "boolean setopt(%d) got unsupported argument %ld, treated as %d", (int)option, arg, enabled);
    } while (0);
  return CURLE_OK;
}

c_fn static CURLcode value_range(long * value, long below_error, long min, long max) {
  if (*value < below_error)
    return CURLE_BAD_FUNCTION_ARGUMENT;
  else
    if (*value < min)
      *value = min;
    else
      if (*value > max)
        *value = max;
  return CURLE_OK;
}

c_fn static CURLcode setopt_long_net(struct Curl_easy * data, CURLoption option, long arg) {
  CURLcode result = CURLE_OK;
  struct UserDefined * s = &data->set;
  switch (option) {
  case CURLOPT_DNS_CACHE_TIMEOUT:
    if (arg != -1)
      return setopt_set_timeout_sec(&s->dns_cache_timeout_ms, arg);
  s->dns_cache_timeout_ms = -1;
  break;
  case CURLOPT_MAXCONNECTS:
    result = value_range(&arg, 0, 0, 2147483647);
  if (!result)
    s->maxconnects = arg ? (uint32_t)arg : 5;
  break;
  case CURLOPT_SERVER_RESPONSE_TIMEOUT:
    return setopt_set_timeout_sec(&s->server_response_timeout, arg);
  case CURLOPT_SERVER_RESPONSE_TIMEOUT_MS:
    return setopt_set_timeout_ms(&s->server_response_timeout, arg);
  case CURLOPT_LOW_SPEED_LIMIT:
    if (arg < 0)
      result = CURLE_BAD_FUNCTION_ARGUMENT;
    else
      s->low_speed_limit = arg;
  break;
  case CURLOPT_LOW_SPEED_TIME:
    result = value_range(&arg, 0, 0, (32767 * 2 + 1));
  if (!result)
    s->low_speed_time = (uint16_t)arg;
  break;
  case CURLOPT_PORT:
    if ((arg < 0) || (arg > 65535))
      return CURLE_BAD_FUNCTION_ARGUMENT;
  s->use_port = (unsigned short)arg;
  break;
  case CURLOPT_TIMEOUT:
    return setopt_set_timeout_sec(&s->timeout, arg);
  case CURLOPT_TIMEOUT_MS:
    return setopt_set_timeout_ms(&s->timeout, arg);
  case CURLOPT_CONNECTTIMEOUT:
    return setopt_set_timeout_sec(&s->connecttimeout, arg);
  case CURLOPT_CONNECTTIMEOUT_MS:
    return setopt_set_timeout_ms(&s->connecttimeout, arg);
  case CURLOPT_LOCALPORT:
    if ((arg < 0) || (arg > 65535))
      return CURLE_BAD_FUNCTION_ARGUMENT;
  s->localport = curlx_sltous(arg);
  break;
  case CURLOPT_LOCALPORTRANGE:
    if ((arg < 0) || (arg > 65535))
      return CURLE_BAD_FUNCTION_ARGUMENT;
  s->localportrange = curlx_sltous(arg);
  break;
  case CURLOPT_BUFFERSIZE:
    result = value_range(&arg, 0, 1024, (10 * 1024 * 1024));
  if (!result)
    s->buffer_size = (unsigned int)arg;
  break;
  case CURLOPT_UPLOAD_BUFFERSIZE:
    result = value_range(&arg, 0, 16384, (2 * 1024 * 1024));
  if (!result)
    s->upload_buffer_size = (unsigned int)arg;
  break;
  case CURLOPT_MAXFILESIZE:
    if (arg < 0)
      result = CURLE_BAD_FUNCTION_ARGUMENT;
    else
      s->max_filesize = arg;
  break;
  case CURLOPT_IPRESOLVE:
    if ((arg < 0L) || (arg > 2L))
      result = CURLE_BAD_FUNCTION_ARGUMENT;
    else
      s->ipver = (unsigned char)arg;
  break;
  case CURLOPT_CONNECT_ONLY:
    if (arg < 0 || arg > 2)
      result = CURLE_BAD_FUNCTION_ARGUMENT;
    else {
      s->connect_only = !!arg;
      s->connect_only_ws = (arg == 2);
    }
  break;
  case CURLOPT_ADDRESS_SCOPE:
    if ((unsigned long)arg > (2147483647 * 2U + 1U))
      result = CURLE_BAD_FUNCTION_ARGUMENT;
    else
      s->scope_id = (unsigned int)arg;
  break;
  case CURLOPT_TCP_KEEPIDLE:
    result = value_range(&arg, 0, 0, 2147483647);
  if (!result)
    s->tcp_keepidle = (int)arg;
  break;
  case CURLOPT_TCP_KEEPINTVL:
    result = value_range(&arg, 0, 0, 2147483647);
  if (!result)
    s->tcp_keepintvl = (int)arg;
  break;
  case CURLOPT_TCP_KEEPCNT:
    result = value_range(&arg, 0, 0, 2147483647);
  if (!result)
    s->tcp_keepcnt = (int)arg;
  break;
  case CURLOPT_HAPPY_EYEBALLS_TIMEOUT_MS:
    return setopt_set_timeout_ms(&s->happy_eyeballs_timeout, arg);
  case CURLOPT_UPKEEP_INTERVAL_MS:
    return setopt_set_timeout_ms(&s->upkeep_interval_ms, arg);
  case CURLOPT_MAXAGE_CONN:
    return setopt_set_timeout_sec(&s->conn_max_idle_ms, arg);
  case CURLOPT_MAXLIFETIME_CONN:
    return setopt_set_timeout_sec(&s->conn_max_age_ms, arg);
  case CURLOPT_DNS_USE_GLOBAL_CACHE:
    break;
  default:
    return CURLE_UNKNOWN_OPTION;
  }
  return result;
}

c_fn static CURLcode setopt_long_ssl(struct Curl_easy * data, CURLoption option, long arg) {
  CURLcode result = CURLE_OK;
  struct UserDefined * s = &data->set;
  switch (option) {
  case CURLOPT_CA_CACHE_TIMEOUT:
    if (Curl_ssl_supports(data, (1 << 8))) {
      result = value_range(&arg, -1, -1, 2147483647);
      if (!result)
        s->ssl_ca_cache_timeout = (int)arg;
    } else
      result = CURLE_NOT_BUILT_IN;
  break;
  case CURLOPT_SSLVERSION:
  case CURLOPT_PROXY_SSLVERSION:
    return Curl_setopt_SSLVERSION(data, option, arg);
  case CURLOPT_SSL_FALSESTART:
    result = CURLE_NOT_BUILT_IN;
  break;
  case CURLOPT_USE_SSL:
    if ((arg < 0L) || (arg >= CURLUSESSL_LAST))
      result = CURLE_BAD_FUNCTION_ARGUMENT;
    else
      s->use_ssl = (unsigned char)arg;
  break;
  case CURLOPT_SSL_OPTIONS:
    s->ssl.ssl_options = (unsigned char)(arg & 255);
  break;
  case CURLOPT_PROXY_SSL_OPTIONS:
    s->proxy_ssl.ssl_options = (unsigned char)(arg & 255);
  break;
  case CURLOPT_SSL_ENABLE_NPN:
    break;
  case CURLOPT_SSLENGINE_DEFAULT:
    if (Curl_ssl_backend() != CURLSSLBACKEND_OPENSSL)
      return CURLE_NOT_BUILT_IN;
  data->set.engine_default = (arg == 1);
  break;
  default:
    return CURLE_UNKNOWN_OPTION;
  }
  return result;
}

c_fn static void changeproxy(struct Curl_easy * data) {
  Curl_auth_digest_cleanup(&data->state.proxydigest);
  memset(&data->state.authproxy, 0, (sizeof((data->state.authproxy))));
}

c_fn static CURLcode setopt_long_proxy(struct Curl_easy * data, CURLoption option, long arg) {
  struct UserDefined * s = &data->set;
  switch (option) {
  case CURLOPT_PROXYPORT:
    if ((arg < 0) || (arg > (65535)))
      return CURLE_BAD_FUNCTION_ARGUMENT;
  if (arg != s->proxyport)
    changeproxy(data);
  s->proxyport = (uint16_t)arg;
  break;
  case CURLOPT_PROXYAUTH:
    return httpauth(data, 1, (unsigned long)arg);
  case CURLOPT_PROXYTYPE:
    if ((arg < 0L) || (arg > 8L))
      return CURLE_BAD_FUNCTION_ARGUMENT;
  if (arg == 8L)
    return CURLE_NOT_BUILT_IN;
  s->proxytype = (unsigned char)arg;
  break;
  case CURLOPT_SOCKS5_AUTH:
    {
      unsigned long auth = (unsigned long)arg;
      if (auth & ~((((unsigned long)1) << 0) | (((unsigned long)1) << 2) | (((unsigned long)1) << 31)))
        return CURLE_NOT_BUILT_IN;
      if ((auth & (((unsigned long)1) << 31)) && !(auth & ((((unsigned long)1) << 0) | (((unsigned long)1) << 2))))
        return CURLE_BAD_FUNCTION_ARGUMENT;
      s->socks5auth = (unsigned char)(auth & ((((unsigned long)1) << 0) | (((unsigned long)1) << 2)));
      s->socks5_auth_only = !!(auth & (((unsigned long)1) << 31));
      break;
    }
  default:
    return CURLE_UNKNOWN_OPTION;
  }
  return CURLE_OK;
}

c_fn static CURLcode setopt_long_http(struct Curl_easy * data, CURLoption option, long arg) {
  CURLcode result = CURLE_OK;
  struct UserDefined * s = &data->set;
  switch (option) {
  case CURLOPT_FOLLOWLOCATION:
    if ((unsigned long)arg > 3)
      result = CURLE_BAD_FUNCTION_ARGUMENT;
    else
      s->http_follow_mode = (unsigned char)arg;
  break;
  case CURLOPT_MAXREDIRS:
    result = value_range(&arg, -1, -1, 32767);
  if (!result)
    s->maxredirs = (short)arg;
  break;
  case CURLOPT_POSTREDIR:
    if (arg < 0L)
      result = CURLE_BAD_FUNCTION_ARGUMENT;
    else {
      s->post301 = !!(arg & 1L);
      s->post302 = !!(arg & 2L);
      s->post303 = !!(arg & 4L);
    }
  break;
  case CURLOPT_HEADEROPT:
    s->sep_headers = !!(arg & (1L << 0));
  break;
  case CURLOPT_HTTPAUTH:
    return httpauth(data, 0, (unsigned long)arg);
  case CURLOPT_HTTP_VERSION:
    return setopt_HTTP_VERSION(data, arg);
  case CURLOPT_EXPECT_100_TIMEOUT_MS:
    result = value_range(&arg, 0, 0, 65535);
  if (!result)
    s->expect_100_timeout = (unsigned short)arg;
  break;
  case CURLOPT_STREAM_WEIGHT:
    result = CURLE_NOT_BUILT_IN;
  break;
  default:
    return CURLE_UNKNOWN_OPTION;
  }
  return result;
}

c_fn static CURLcode setopt_long_proto(struct Curl_easy * data, CURLoption option, long arg) {
  CURLcode result = CURLE_OK;
  struct UserDefined * s = &data->set;
  switch (option) {
  case CURLOPT_TFTP_BLKSIZE:
    result = value_range(&arg, 0, 8, 65464);
  if (!result)
    s->tftp_blksize = (unsigned short)arg;
  break;
  case CURLOPT_NETRC:
    if ((arg < 0L) || (arg >= CURL_NETRC_LAST))
      result = CURLE_BAD_FUNCTION_ARGUMENT;
    else
      s->use_netrc = (unsigned char)arg;
  break;
  case CURLOPT_FTP_FILEMETHOD:
    if ((arg < 0L) || (arg >= CURLFTPMETHOD_LAST))
      result = CURLE_BAD_FUNCTION_ARGUMENT;
    else
      s->ftp_filemethod = (unsigned char)arg;
  break;
  case CURLOPT_FTP_SSL_CCC:
    if ((arg < 0L) || (arg >= CURLFTPSSL_CCC_LAST))
      result = CURLE_BAD_FUNCTION_ARGUMENT;
    else
      s->ftp_ccc = (unsigned char)arg;
  break;
  case CURLOPT_FTPSSLAUTH:
    if ((arg < 0L) || (arg >= CURLFTPAUTH_LAST))
      result = CURLE_BAD_FUNCTION_ARGUMENT;
    else
      s->ftpsslauth = (unsigned char)arg;
  break;
  case CURLOPT_ACCEPTTIMEOUT_MS:
    return setopt_set_timeout_ms(&s->accepttimeout, arg);
  case CURLOPT_FTP_CREATE_MISSING_DIRS:
    if ((arg < 0L) || (arg > 2L))
      result = CURLE_BAD_FUNCTION_ARGUMENT;
    else
      s->ftp_create_missing_dirs = (unsigned char)arg;
  break;
  case CURLOPT_NEW_FILE_PERMS:
    if ((arg < 0) || (arg > 511))
      result = CURLE_BAD_FUNCTION_ARGUMENT;
    else
      s->new_file_perms = (unsigned int)arg;
  break;
  case CURLOPT_RTSP_REQUEST:
    return setopt_RTSP_REQUEST(data, arg);
  case CURLOPT_RTSP_CLIENT_CSEQ:
    result = value_range(&arg, 0, 0, 2147483647);
  if (!result)
    data->state.rtsp_next_client_CSeq = (uint32_t)arg;
  break;
  case CURLOPT_RTSP_SERVER_CSEQ:
    result = value_range(&arg, 0, 0, 2147483647);
  if (!result)
    data->state.rtsp_next_server_CSeq = (uint32_t)arg;
  break;
  case CURLOPT_PROTOCOLS:
    s->allowed_protocols = (curl_prot_t)arg;
  break;
  case CURLOPT_REDIR_PROTOCOLS:
    s->redir_protocols = (curl_prot_t)arg;
  break;
  case CURLOPT_WS_OPTIONS:
    s->ws_raw_mode = !!(arg & (1L << 0));
  s->ws_no_auto_pong = !!(arg & (1L << 1));
  break;
  default:
    return CURLE_UNKNOWN_OPTION;
  }
  return result;
}

c_fn static CURLcode setopt_long_misc(struct Curl_easy * data, CURLoption option, long arg) {
  struct UserDefined * s = &data->set;
  switch (option) {
  case CURLOPT_TIMECONDITION:
    if ((arg < 0L) || (arg >= CURL_TIMECOND_LAST))
      return CURLE_BAD_FUNCTION_ARGUMENT;
  s->timecondition = (unsigned char)arg;
  break;
  case CURLOPT_TIMEVALUE:
    s->timevalue = (time_t)arg;
  break;
  case CURLOPT_POSTFIELDSIZE:
    if (arg < -1)
      return CURLE_BAD_FUNCTION_ARGUMENT;
  if (s->postfieldsize < arg && s->a.str_copypostfields) {
    do {
      Curl_cfree(s->a.str_copypostfields);
      (s->a.str_copypostfields) = ((void *)0);
    } while (0);
    s->postfields = ((void *)0);
  }
  s->postfieldsize = arg;
  break;
  case CURLOPT_INFILESIZE:
    if (arg < -1)
      return CURLE_BAD_FUNCTION_ARGUMENT;
  s->filesize = arg;
  break;
  case CURLOPT_RESUME_FROM:
    if (arg < -1)
      return CURLE_BAD_FUNCTION_ARGUMENT;
  s->set_resume_from = arg;
  break;
  case CURLOPT_UPLOAD_FLAGS:
    s->upload_flags = (unsigned char)arg;
  break;
  case CURLOPT_MIME_OPTIONS:
    s->mime_formescape = !!(arg & (1L << 0));
  break;
  case CURLOPT_HSTS_CTRL:
    if (arg & (1L << 0)) {
      if (!data->hsts) {
        data->hsts = Curl_hsts_init();
        if (!data->hsts)
          return CURLE_OUT_OF_MEMORY;
      }
      data->hsts->flags = (unsigned int)arg;
    } else
      if (!data->share || (data->hsts != data->share->hsts)) {
        Curl_hsts_cleanup(&data->hsts);
        Curl_frzn_strs_safefree(&data->set.a.hsts_files);
      } else
        data->hsts = ((void *)0);
  break;
  case CURLOPT_ALTSVC_CTRL:
    return Curl_altsvc_ctrl(data, arg);
  default:
    return CURLE_UNKNOWN_OPTION;
  }
  return CURLE_OK;
}

c_typedef CURLcode (*setoptfunc)(struct Curl_easy *, CURLoption, long);

c_fn static CURLcode setopt_long(struct Curl_easy * data, CURLoption option, long arg) {
  static const setoptfunc setopt_call[7] = { setopt_long_bool, setopt_long_net, setopt_long_http, setopt_long_proxy, setopt_long_ssl, setopt_long_proto, setopt_long_misc };
  size_t i;
  for (i = 0; i < ((sizeof((setopt_call))) / (sizeof(((setopt_call)[0])))); i++) {
    CURLcode result = setopt_call[i](data, option, arg);
    if (result != CURLE_UNKNOWN_OPTION)
      return result;
  }
  return CURLE_UNKNOWN_OPTION;
}

c_fn static CURLcode setopt_slist(struct Curl_easy * data, CURLoption option, struct curl_slist * slist) {
  CURLcode result = CURLE_OK;
  struct UserDefined * s = &data->set;
  switch (option) {
  case CURLOPT_PROXYHEADER:
    s->proxyheaders = slist;
  break;
  case CURLOPT_HTTP200ALIASES:
    Curl_frzn_strs_safefree(&s->a.http200aliases);
  s->a.http200aliases = Curl_frzn_strs_from_slist(slist);
  if (slist && !s->a.http200aliases)
    result = CURLE_OUT_OF_MEMORY;
  break;
  case CURLOPT_POSTQUOTE:
    Curl_frzn_strs_safefree(&s->a.postquote);
  s->a.postquote = Curl_frzn_strs_from_slist(slist);
  if (slist && !s->a.postquote)
    result = CURLE_OUT_OF_MEMORY;
  break;
  case CURLOPT_PREQUOTE:
    Curl_frzn_strs_safefree(&s->a.prequote);
  s->a.prequote = Curl_frzn_strs_from_slist(slist);
  if (slist && !s->a.prequote)
    result = CURLE_OUT_OF_MEMORY;
  break;
  case CURLOPT_QUOTE:
    Curl_frzn_strs_safefree(&s->a.quote);
  s->a.quote = Curl_frzn_strs_from_slist(slist);
  if (slist && !s->a.quote)
    result = CURLE_OUT_OF_MEMORY;
  break;
  case CURLOPT_RESOLVE:
    Curl_frzn_strs_safefree(&s->a.resolve);
  s->a.resolve = Curl_frzn_strs_from_slist(slist);
  data->state.resolve_loaded = 0;
  if (slist && !s->a.resolve)
    result = CURLE_OUT_OF_MEMORY;
  break;
  case CURLOPT_HTTPHEADER:
    s->headers = slist;
  if (data->set.a.mimepostp)
    curl_mime_headers(data->set.a.mimepostp, ((void *)0), 0);
  break;
  case CURLOPT_TELNETOPTIONS:
    Curl_frzn_strs_safefree(&s->a.telnet_options);
  s->a.telnet_options = Curl_frzn_strs_from_slist(slist);
  if (slist && !s->a.telnet_options)
    result = CURLE_OUT_OF_MEMORY;
  break;
  case CURLOPT_MAIL_RCPT:
    Curl_frzn_strs_safefree(&s->a.mail_rcpt);
  s->a.mail_rcpt = Curl_frzn_strs_from_slist(slist);
  if (slist && !s->a.mail_rcpt)
    result = CURLE_OUT_OF_MEMORY;
  break;
  case CURLOPT_CONNECT_TO:
    Curl_frzn_strs_safefree(&s->a.connect_to);
  s->a.connect_to = Curl_frzn_strs_from_slist(slist);
  if (slist && !s->a.connect_to)
    result = CURLE_OUT_OF_MEMORY;
  break;
  default:
    return CURLE_UNKNOWN_OPTION;
  }
  return result;
}

c_fn static CURLcode setopt_mimepost(struct Curl_easy * data, curl_mime * mimep) {
  CURLcode result;
  struct UserDefined * s = &data->set;
  if (!s->a.mimepostp) {
    s->a.mimepostp = Curl_cmalloc((sizeof((*s->a.mimepostp))));
    if (!s->a.mimepostp)
      return CURLE_OUT_OF_MEMORY;
    Curl_mime_initpart(s->a.mimepostp);
  }
  result = Curl_mime_set_subparts(s->a.mimepostp, mimep, 0);
  if (!result) {
    s->method = HTTPREQ_POST_MIME;
    s->opt_no_body = 0;
    Curl_mime_cleanpart(data->state.formp);
    do {
      Curl_cfree(data->state.formp);
      (data->state.formp) = ((void *)0);
    } while (0);
    data->state.mimepost = ((void *)0);
  }
  return result;
}

c_fn static CURLcode setopt_share(struct Curl_easy * data, struct Curl_share * set) {
  CURLcode result;
  if (data->conn) {
    do {
      if (((data) && (data)->set.verbose && (!(data)->state.feat || ((data)->state.feat->log_level >= 1))))
        Curl_infof(data, "Cannot change share object while in use");
    } while (0);
    result = CURLE_BAD_FUNCTION_ARGUMENT;
  } else {
    result = Curl_share_easy_unlink(data);
    if (!result)
      result = Curl_share_easy_link(data, set);
  }
  return result;
}

c_fn static CURLcode setopt_pointers(struct Curl_easy * data, CURLoption option, va_list param) {
  CURLcode result = CURLE_OK;
  struct UserDefined * s = &data->set;
  switch (option) {
  case CURLOPT_CURLU:
    Curl_bufref_free(&data->state.url);
  Curl_u8_strset_unset(&(data)->set.strings, (uint8_t)(STRING_SET_URL));
  s->uh = va_arg(param, CURLU *);
  break;
  case CURLOPT_HTTPPOST:
    s->httppost = va_arg(param, struct curl_httppost *);
  s->method = HTTPREQ_POST_FORM;
  s->opt_no_body = 0;
  Curl_mime_cleanpart(data->state.formp);
  do {
    Curl_cfree(data->state.formp);
    (data->state.formp) = ((void *)0);
  } while (0);
  data->state.mimepost = ((void *)0);
  break;
  case CURLOPT_MIMEPOST:
    result = setopt_mimepost(data, va_arg(param, curl_mime *));
  break;
  case CURLOPT_STDERR:
    s->err = va_arg(param, FILE *);
  if (!s->err)
    s->err = stderr;
  break;
  case CURLOPT_SHARE:
    return setopt_share(data, va_arg(param, struct Curl_share *));
  default:
    return CURLE_UNKNOWN_OPTION;
  }
  return result;
}

c_fn static CURLcode cookielist(struct Curl_easy * data, const char * ptr) {
  CURLcode result = CURLE_OK;
  if (!ptr)
    return CURLE_OK;
  if (curl_strequal(ptr, "ALL")) {
    Curl_share_lock(data, CURL_LOCK_DATA_COOKIE, CURL_LOCK_ACCESS_SINGLE);
    Curl_cookie_clearall(data->cookies);
    Curl_share_unlock(data, CURL_LOCK_DATA_COOKIE);
  } else
    if (curl_strequal(ptr, "SESS")) {
      Curl_share_lock(data, CURL_LOCK_DATA_COOKIE, CURL_LOCK_ACCESS_SINGLE);
      Curl_cookie_clearsess(data->cookies);
      Curl_share_unlock(data, CURL_LOCK_DATA_COOKIE);
    } else
      if (curl_strequal(ptr, "FLUSH")) {
        Curl_flush_cookies(data, 0);
      } else
        if (curl_strequal(ptr, "RELOAD")) {
          return Curl_cookie_loadfiles(data, (1 << 3) | (data->set.cookiesession ? (1 << 6) : 0));
        } else {
          if (!data->cookies) {
            data->cookies = Curl_cookie_init();
            if (!data->cookies)
              return CURLE_OUT_OF_MEMORY;
            data->state.cookie_engine = 1;
          }
          if (strlen(ptr) > 8000000)
            return CURLE_BAD_FUNCTION_ARGUMENT;
          Curl_share_lock(data, CURL_LOCK_DATA_COOKIE, CURL_LOCK_ACCESS_SINGLE);
          if (curl_strnequal(ptr, "Set-Cookie:", ((sizeof(("Set-Cookie:"))) - 1)))
            result = Curl_cookie_add(data, data->cookies, ptr + 11, ((void *)0), ((void *)0), (1 << 0) | (1 << 2) | (1 << 3) | (1 << 1));
          else
            result = Curl_cookie_add(data, data->cookies, ptr, ((void *)0), ((void *)0), (1 << 2) | (1 << 3) | (1 << 1));
          Curl_share_unlock(data, CURL_LOCK_DATA_COOKIE);
        }
  return result;
}

c_fn static CURLcode cookiefile(struct Curl_easy * data, const char * ptr) {
  if (ptr) {
    struct curl_slist * cl;
    if (strlen(ptr) > 8000000)
      return CURLE_BAD_FUNCTION_ARGUMENT;
    cl = curl_slist_append(data->state.cookielist, ptr);
    if (!cl) {
      curl_slist_free_all(data->state.cookielist);
      data->state.cookielist = ((void *)0);
      return CURLE_OUT_OF_MEMORY;
    }
    data->state.cookielist = cl;
  } else {
    curl_slist_free_all(data->state.cookielist);
    data->state.cookielist = ((void *)0);
    if (!data->share || (data->cookies != data->share->cookies)) {
      Curl_cookie_clearall(data->cookies);
      Curl_cookie_cleanup(data->cookies);
    }
    data->cookies = ((void *)0);
  }
  return CURLE_OK;
}

c_fn static CURLcode setproxy(struct Curl_easy * data, const char * proxy) {
  const char * str = Curl_u8_strset_get(&(data)->set.strings, (uint8_t)(STRING_PROXY));
  if (str && proxy && !strcmp(str, proxy))
    return CURLE_OK;
  changeproxy(data);
  return Curl_setstropt(data, STRING_PROXY, proxy);
}

c_fn static CURLcode setopt_cptr_proxy(struct Curl_easy * data, CURLoption option, char * ptr) {
  CURLcode result = CURLE_OK;
  struct UserDefined * s = &data->set;
  switch (option) {
  case CURLOPT_PROXYUSERPWD:
    {
      char * u = ((void *)0);
      char * p = ((void *)0);
      result = setstropt_userpwd(ptr, &u, &p);
      if (!result) {
        char * str = ((void *)0);
        Curl_u8_strset_unset(&(data)->set.strings, (uint8_t)(STRING_PROXYUSERNAME));
        Curl_u8_strset_unset(&(data)->set.strings, (uint8_t)(STRING_PROXYPASSWORD));
        if (u) {
          result = Curl_urldecode(u, 0, &str, ((void *)0), REJECT_ZERO);
          if (!result)
            result = Curl_u8_strset_setn(&s->strings, STRING_PROXYUSERNAME, str);
        }
        if (!result && p) {
          str = ((void *)0);
          result = Curl_urldecode(p, 0, &str, ((void *)0), REJECT_ZERO);
          if (!result)
            result = Curl_u8_strset_setn(&s->strings, STRING_PROXYPASSWORD, str);
        }
      }
      Curl_cfree(u);
      curlx_strzero(p);
      Curl_cfree(p);
      break;
    }
  case CURLOPT_PROXYUSERNAME:
    return Curl_setstropt(data, STRING_PROXYUSERNAME, ptr);
  case CURLOPT_PROXYPASSWORD:
    return Curl_setstropt(data, STRING_PROXYPASSWORD, ptr);
  case CURLOPT_NOPROXY:
    return Curl_setstropt(data, STRING_NOPROXY, ptr);
  case CURLOPT_PROXY_SSLCERT:
    return Curl_setstropt(data, STRING_CERT_PROXY, ptr);
  case CURLOPT_PROXY_SSLCERTTYPE:
    return Curl_setstropt(data, STRING_CERT_TYPE_PROXY, ptr);
  case CURLOPT_PROXY_SSLKEY:
    return Curl_setstropt(data, STRING_KEY_PROXY, ptr);
  case CURLOPT_PROXY_KEYPASSWD:
    return Curl_setstropt(data, STRING_KEY_PASSWD_PROXY, ptr);
  case CURLOPT_PROXY_SSLKEYTYPE:
    return Curl_setstropt(data, STRING_KEY_TYPE_PROXY, ptr);
  case CURLOPT_PROXY_SSL_CIPHER_LIST:
    if (Curl_ssl_supports(data, (1 << 9))) {
      return Curl_setstropt(data, STRING_SSL_CIPHER_LIST_PROXY, ptr);
    } else
      return CURLE_NOT_BUILT_IN;
  case CURLOPT_PROXY_TLS13_CIPHERS:
    if (Curl_ssl_supports(data, (1 << 5)))
      return Curl_setstropt(data, STRING_SSL_CIPHER13_LIST_PROXY, ptr);
    else
      return CURLE_NOT_BUILT_IN;
  case CURLOPT_PROXY:
    return setproxy(data, ptr);
  case CURLOPT_PRE_PROXY:
    return Curl_setstropt(data, STRING_PRE_PROXY, ptr);
  case CURLOPT_SOCKS5_GSSAPI_SERVICE:
  case CURLOPT_PROXY_SERVICE_NAME:
    return Curl_setstropt(data, STRING_PROXY_SERVICE_NAME, ptr);
  case CURLOPT_PROXY_PINNEDPUBLICKEY:
    if (Curl_ssl_supports(data, (1 << 2)))
      return Curl_setstropt(data, STRING_SSL_PINNEDPUBLICKEY_PROXY, ptr);
  return CURLE_NOT_BUILT_IN;
  case CURLOPT_HAPROXY_CLIENT_IP:
    result = Curl_setstropt(data, STRING_HAPROXY_CLIENT_IP, ptr);
  s->haproxyprotocol = !!Curl_u8_strset_get(&(data)->set.strings, (uint8_t)(STRING_HAPROXY_CLIENT_IP));
  break;
  case CURLOPT_PROXY_CAINFO:
    result = Curl_setstropt(data, STRING_SSL_CAFILE_PROXY, ptr);
  if (!result)
    s->proxy_ssl.custom_cafile = 1;
  return result;
  case CURLOPT_PROXY_CRLFILE:
    if (Curl_ssl_supports(data, (1 << 13)))
      return Curl_setstropt(data, STRING_SSL_CRLFILE_PROXY, ptr);
  return CURLE_NOT_BUILT_IN;
  case CURLOPT_PROXY_ISSUERCERT:
    if (Curl_ssl_supports(data, (1 << 11)))
      return Curl_setstropt(data, STRING_SSL_ISSUERCERT_PROXY, ptr);
  return CURLE_NOT_BUILT_IN;
  case CURLOPT_PROXY_CAPATH:
    if (Curl_ssl_supports(data, (1 << 0))) {
      result = Curl_setstropt(data, STRING_SSL_CAPATH_PROXY, ptr);
      if (!result)
        s->proxy_ssl.custom_capath = 1;
      return result;
    }
  return CURLE_NOT_BUILT_IN;
  default:
    return CURLE_UNKNOWN_OPTION;
  }
  return result;
}

c_fn static CURLcode setopt_copypostfields(const char * ptr, struct UserDefined * s) {
  CURLcode result = CURLE_OK;
  if (s->postfieldsize < -1)
    return CURLE_BAD_FUNCTION_ARGUMENT;
  if (!ptr || s->postfieldsize == -1) {
    if (ptr && (strlen(ptr) > 8000000))
      return CURLE_BAD_FUNCTION_ARGUMENT;
    if (ptr) {
      char * p = Curl_cstrdup(ptr);
      if (!p)
        return CURLE_OUT_OF_MEMORY;
      Curl_cfree(s->a.str_copypostfields);
      s->a.str_copypostfields = p;
    } else
      do {
        Curl_cfree(s->a.str_copypostfields);
        (s->a.str_copypostfields) = ((void *)0);
      } while (0);
  } else {
    size_t pflen = curlx_sotouz_range(s->postfieldsize, 0, (18446744073709551615UL));
    if (pflen == (18446744073709551615UL))
      return CURLE_OUT_OF_MEMORY;
    else {
      char * p = curlx_memdup0(ptr, pflen);
      if (!p)
        return CURLE_OUT_OF_MEMORY;
      else {
        Curl_cfree(s->a.str_copypostfields);
        s->a.str_copypostfields = p;
      }
    }
  }
  s->postfields = s->a.str_copypostfields;
  s->method = HTTPREQ_POST;
  return result;
}

c_fn static CURLcode setopt_cptr_ssl(struct Curl_easy * data, CURLoption option, char * ptr) {
  CURLcode result = CURLE_OK;
  switch (option) {
  case CURLOPT_KEYPASSWD:
    result = Curl_setstropt(data, STRING_KEY_PASSWD, ptr);
  break;
  case CURLOPT_CAINFO:
    result = Curl_setstropt(data, STRING_SSL_CAFILE, ptr);
  if (!result)
    data->set.ssl.custom_cafile = 1;
  return result;
  case CURLOPT_CAPATH:
    if (Curl_ssl_supports(data, (1 << 0))) {
      result = Curl_setstropt(data, STRING_SSL_CAPATH, ptr);
      if (!result)
        data->set.ssl.custom_capath = 1;
      return result;
    }
  return CURLE_NOT_BUILT_IN;
  case CURLOPT_CRLFILE:
    if (Curl_ssl_supports(data, (1 << 13)))
      return Curl_setstropt(data, STRING_SSL_CRLFILE, ptr);
  return CURLE_NOT_BUILT_IN;
  case CURLOPT_SSL_CIPHER_LIST:
    if (Curl_ssl_supports(data, (1 << 9)))
      return Curl_setstropt(data, STRING_SSL_CIPHER_LIST, ptr);
    else
      return CURLE_NOT_BUILT_IN;
  case CURLOPT_TLS13_CIPHERS:
    if (Curl_ssl_supports(data, (1 << 5)))
      return Curl_setstropt(data, STRING_SSL_CIPHER13_LIST, ptr);
    else
      return CURLE_NOT_BUILT_IN;
  case CURLOPT_RANDOM_FILE:
    break;
  case CURLOPT_EGDSOCKET:
    break;
  case CURLOPT_SSL_CTX_DATA:
    if (Curl_ssl_supports(data, (1 << 3))) {
      data->set.ssl_fsslctxp = ptr;
      break;
    } else
      return CURLE_NOT_BUILT_IN;
  case CURLOPT_SSLCERT:
    return Curl_setstropt(data, STRING_CERT, ptr);
  case CURLOPT_SSLCERTTYPE:
    return Curl_setstropt(data, STRING_CERT_TYPE, ptr);
  case CURLOPT_SSLKEY:
    return Curl_setstropt(data, STRING_KEY, ptr);
  case CURLOPT_SSLKEYTYPE:
    return Curl_setstropt(data, STRING_KEY_TYPE, ptr);
  case CURLOPT_SSLENGINE:
    if (Curl_ssl_backend() != CURLSSLBACKEND_OPENSSL)
      return CURLE_NOT_BUILT_IN;
  result = Curl_setstropt(data, STRING_SSL_ENGINE, ptr);
  break;
  case CURLOPT_ISSUERCERT:
    if (Curl_ssl_supports(data, (1 << 11)))
      return Curl_setstropt(data, STRING_SSL_ISSUERCERT, ptr);
  return CURLE_NOT_BUILT_IN;
  case CURLOPT_SSL_EC_CURVES:
    if (Curl_ssl_supports(data, (1 << 12)))
      return Curl_setstropt(data, STRING_SSL_EC_CURVES, ptr);
  return CURLE_NOT_BUILT_IN;
  case CURLOPT_SSL_SIGNATURE_ALGORITHMS:
    if (Curl_ssl_supports(data, (1 << 10)))
      return Curl_setstropt(data, STRING_SSL_SIGNATURE_ALGORITHMS, ptr);
  return CURLE_NOT_BUILT_IN;
  case CURLOPT_PINNEDPUBLICKEY:
    if (Curl_ssl_supports(data, (1 << 2)))
      return Curl_setstropt(data, STRING_SSL_PINNEDPUBLICKEY, ptr);
  return CURLE_NOT_BUILT_IN;
  case CURLOPT_ECH:
    return CURLE_NOT_BUILT_IN;
  default:
    return CURLE_UNKNOWN_OPTION;
  }
  return result;
}

c_fn static CURLcode setopt_cptr_http_mqtt(struct Curl_easy * data, CURLoption option, char * ptr) {
  CURLcode result = CURLE_OK;
  struct UserDefined * s = &data->set;
  switch (option) {
  case CURLOPT_COPYPOSTFIELDS:
    return setopt_copypostfields(ptr, s);
  case CURLOPT_POSTFIELDS:
    s->postfields = ptr;
  do {
    Curl_cfree(s->a.str_copypostfields);
    (s->a.str_copypostfields) = ((void *)0);
  } while (0);
  s->method = HTTPREQ_POST;
  break;
  case CURLOPT_TRAILERDATA:
    s->trailer_data = ptr;
  break;
  case CURLOPT_ACCEPT_ENCODING:
    if (ptr && !*ptr) {
      ptr = Curl_get_content_encodings();
      if (ptr)
        result = Curl_u8_strset_setn(&(data)->set.strings, (uint8_t)(STRING_ENCODING), ptr);
      else
        result = CURLE_OUT_OF_MEMORY;
      return result;
    }
  return Curl_setstropt(data, STRING_ENCODING, ptr);
  case CURLOPT_AWS_SIGV4:
    result = Curl_setstropt(data, STRING_AWS_SIGV4, ptr);
  if (Curl_u8_strset_get(&(data)->set.strings, (uint8_t)(STRING_AWS_SIGV4)))
    s->httpauth = (((unsigned long)1) << 7);
  else
    s->httpauth &= ~(uint32_t)(((unsigned long)1) << 7);
  break;
  case CURLOPT_REFERER:
    {
      struct bufref * oldref = &data->state.referer;
      result = Curl_setstropt(data, STRING_SET_REFERER, ptr);
      Curl_bufref_free(oldref);
      break;
    }
  case CURLOPT_USERAGENT:
    return Curl_setstropt(data, STRING_USERAGENT, ptr);
  case CURLOPT_COOKIE:
    return Curl_setstropt(data, STRING_COOKIE, ptr);
  case CURLOPT_COOKIEFILE:
    return cookiefile(data, ptr);
  case CURLOPT_COOKIEJAR:
    result = Curl_setstropt(data, STRING_COOKIEJAR, ptr);
  if (!result) {
    if (!data->cookies)
      data->cookies = Curl_cookie_init();
    if (!data->cookies)
      result = CURLE_OUT_OF_MEMORY;
    else
      data->state.cookie_engine = 1;
  }
  break;
  case CURLOPT_COOKIELIST:
    return cookielist(data, ptr);
  default:
    return CURLE_UNKNOWN_OPTION;
  }
  return result;
}

c_fn static CURLcode setopt_cptr_ftp(struct Curl_easy * data, CURLoption option, char * ptr) {
  CURLcode result = CURLE_OK;
  struct UserDefined * s = &data->set;
  switch (option) {
  case CURLOPT_FTPPORT:
    result = Curl_setstropt(data, STRING_FTPPORT, ptr);
  s->ftp_use_port = !!Curl_u8_strset_get(&(data)->set.strings, (uint8_t)(STRING_FTPPORT));
  break;
  case CURLOPT_FTP_ACCOUNT:
    return Curl_setstropt(data, STRING_FTP_ACCOUNT, ptr);
  case CURLOPT_FTP_ALTERNATIVE_TO_USER:
    return Curl_setstropt(data, STRING_FTP_ALTERNATIVE_TO_USER, ptr);
  case CURLOPT_KRBLEVEL:
    return CURLE_NOT_BUILT_IN;
  case CURLOPT_CHUNK_DATA:
    s->wildcardptr = ptr;
  break;
  case CURLOPT_FNMATCH_DATA:
    s->fnmatch_data = ptr;
  break;
  default:
    return CURLE_UNKNOWN_OPTION;
  }
  return result;
}

c_fn static CURLcode setopt_cptr_net(struct Curl_easy * data, CURLoption option, char * ptr) {
  switch (option) {
  case CURLOPT_INTERFACE:
    return setstropt_interface(data, ptr);
  case CURLOPT_UNIX_SOCKET_PATH:
    data->set.abstract_unix_socket = 0;
  return Curl_setstropt(data, STRING_UNIX_SOCKET_PATH, ptr);
  case CURLOPT_ABSTRACT_UNIX_SOCKET:
    data->set.abstract_unix_socket = 1;
  return Curl_setstropt(data, STRING_UNIX_SOCKET_PATH, ptr);
  case CURLOPT_DOH_URL:
    {
      CURLcode result = Curl_setstropt(data, STRING_DOH, ptr);
      data->set.doh = !!Curl_u8_strset_get(&(data)->set.strings, (uint8_t)(STRING_DOH));
      return result;
    }
  default:
    return CURLE_UNKNOWN_OPTION;
  }
}

c_fn static CURLcode setopt_cptr_misc(struct Curl_easy * data, CURLoption option, char * ptr) {
  CURLcode result = CURLE_OK;
  struct UserDefined * s = &data->set;
  switch (option) {
  case CURLOPT_REQUEST_TARGET:
    return Curl_setstropt(data, STRING_TARGET, ptr);
  case CURLOPT_NETRC_FILE:
    return Curl_setstropt(data, STRING_NETRC_FILE, ptr);
  case CURLOPT_CUSTOMREQUEST:
    return Curl_setstropt(data, STRING_CUSTOMREQUEST, ptr);
  case CURLOPT_SERVICE_NAME:
    return Curl_setstropt(data, STRING_SERVICE_NAME, ptr);
  case CURLOPT_HEADERDATA:
    s->writeheader = ptr;
  break;
  case CURLOPT_READDATA:
    s->in_set = ptr;
  break;
  case CURLOPT_WRITEDATA:
    s->out = ptr;
  break;
  case CURLOPT_DEBUGDATA:
    s->debugdata = ptr;
  break;
  case CURLOPT_XFERINFODATA:
    s->progress_client = ptr;
  break;
  case CURLOPT_SEEKDATA:
    s->seek_client = ptr;
  break;
  case CURLOPT_IOCTLDATA:
    s->ioctl_client = ptr;
  break;
  case CURLOPT_SOCKOPTDATA:
    s->sockopt_client = ptr;
  break;
  case CURLOPT_OPENSOCKETDATA:
    s->opensocket_client = ptr;
  break;
  case CURLOPT_RESOLVER_START_DATA:
    s->resolver_start_client = ptr;
  break;
  case CURLOPT_CLOSESOCKETDATA:
    s->closesocket_client = ptr;
  break;
  case CURLOPT_PREREQDATA:
    s->prereq_userp = ptr;
  break;
  case CURLOPT_ERRORBUFFER:
    s->errorbuffer = ptr;
  break;
  case CURLOPT_URL:
    result = Curl_setstropt(data, STRING_SET_URL, ptr);
  Curl_bufref_set(&data->state.url, Curl_u8_strset_get(&(data)->set.strings, (uint8_t)(STRING_SET_URL)), 0, ((void *)0));
  break;
  case CURLOPT_USERPWD:
    {
      char * u = ((void *)0);
      char * p = ((void *)0);
      result = setstropt_userpwd(ptr, &u, &p);
      if (!result) {
        result = Curl_u8_strset_setn(&(data)->set.strings, (uint8_t)(STRING_USERNAME), u);
        u = ((void *)0);
      }
      if (!result) {
        result = Curl_u8_strset_setn(&(data)->set.strings, (uint8_t)(STRING_PASSWORD), p);
        p = ((void *)0);
      }
      Curl_cfree(u);
      Curl_cfree(p);
      return result;
    }
  case CURLOPT_USERNAME:
    return Curl_setstropt(data, STRING_USERNAME, ptr);
  case CURLOPT_PASSWORD:
    return Curl_setstropt(data, STRING_PASSWORD, ptr);
  case CURLOPT_LOGIN_OPTIONS:
    return Curl_setstropt(data, STRING_OPTIONS, ptr);
  case CURLOPT_XOAUTH2_BEARER:
    return Curl_setstropt(data, STRING_BEARER, ptr);
  case CURLOPT_RANGE:
    return Curl_setstropt(data, STRING_SET_RANGE, ptr);
  case CURLOPT_PRIVATE:
    s->private_data = ptr;
  break;
  case CURLOPT_PROTOCOLS_STR:
    if (ptr) {
      curl_prot_t protos;
      result = protocol2num(ptr, &protos);
      if (!result)
        s->allowed_protocols = protos;
    } else
      s->allowed_protocols = (curl_prot_t)((uint64_t)18446744073709551615UL);
  break;
  case CURLOPT_REDIR_PROTOCOLS_STR:
    if (ptr) {
      curl_prot_t protos;
      result = protocol2num(ptr, &protos);
      if (!result)
        s->redir_protocols = protos;
    } else
      s->redir_protocols = (curl_prot_t)((1L << 0) | (1L << 1) | (1L << 2) | (1L << 3));
  break;
  case CURLOPT_DEFAULT_PROTOCOL:
    return Curl_setstropt(data, STRING_DEFAULT_PROTOCOL, ptr);
  case CURLOPT_MAIL_FROM:
    return Curl_setstropt(data, STRING_MAIL_FROM, ptr);
  case CURLOPT_MAIL_AUTH:
    return Curl_setstropt(data, STRING_MAIL_AUTH, ptr);
  case CURLOPT_SASL_AUTHZID:
    return Curl_setstropt(data, STRING_SASL_AUTHZID, ptr);
  case CURLOPT_RTSP_SESSION_ID:
    result = Curl_setstropt(data, STRING_RTSP_SESSION_ID, ptr);
  if (!result) {
    do {
      Curl_cfree(data->state.session_id);
      (data->state.session_id) = ((void *)0);
    } while (0);
    Curl_peer_unlink(&data->state.rtsp_session_origin);
  }
  return result;
  case CURLOPT_RTSP_STREAM_URI:
    return Curl_setstropt(data, STRING_RTSP_STREAM_URI, ptr);
  case CURLOPT_RTSP_TRANSPORT:
    return Curl_setstropt(data, STRING_RTSP_TRANSPORT, ptr);
  case CURLOPT_INTERLEAVEDATA:
    s->rtp_out = ptr;
  break;
  case CURLOPT_TLSAUTH_USERNAME:
  case CURLOPT_TLSAUTH_PASSWORD:
  case CURLOPT_TLSAUTH_TYPE:
  case CURLOPT_PROXY_TLSAUTH_USERNAME:
  case CURLOPT_PROXY_TLSAUTH_PASSWORD:
  case CURLOPT_PROXY_TLSAUTH_TYPE:
    return CURLE_NOT_BUILT_IN;
  case CURLOPT_HSTSREADDATA:
    s->hsts_read_userp = ptr;
  break;
  case CURLOPT_HSTSWRITEDATA:
    s->hsts_write_userp = ptr;
  break;
  case CURLOPT_HSTS:
    if (!data->hsts) {
      data->hsts = Curl_hsts_init();
      if (!data->hsts)
        return CURLE_OUT_OF_MEMORY;
    }
  if (ptr) {
    struct Curl_frzn_strs * nfiles;
    result = Curl_setstropt(data, STRING_HSTS, ptr);
    if (result)
      return result;
    nfiles = Curl_frzn_strs_add(data->set.a.hsts_files, ptr);
    Curl_frzn_strs_safefree(&data->set.a.hsts_files);
    if (!nfiles)
      return CURLE_OUT_OF_MEMORY;
    data->set.a.hsts_files = nfiles;
  } else {
    Curl_frzn_strs_safefree(&data->set.a.hsts_files);
    if (!data->share || (data->hsts != data->share->hsts))
      Curl_hsts_cleanup(&data->hsts);
  }
  break;
  case CURLOPT_ALTSVC:
    if (!data->asi) {
      data->asi = Curl_altsvc_init();
      if (!data->asi)
        return CURLE_OUT_OF_MEMORY;
    }
  result = Curl_setstropt(data, STRING_ALTSVC, ptr);
  if (result)
    break;
  if (ptr)
    return Curl_altsvc_load(data->asi, ptr);
  break;
  case CURLOPT_ECH:
    return CURLE_NOT_BUILT_IN;
  default:
    return CURLE_UNKNOWN_OPTION;
  }
  return result;
}

c_typedef CURLcode (*ptrfunc)(struct Curl_easy *, CURLoption, char *);

c_fn static CURLcode setopt_cptr(struct Curl_easy * data, CURLoption option, char * ptr) {
  static const ptrfunc setopt_call[6] = { setopt_cptr_misc, setopt_cptr_ssl, setopt_cptr_proxy, setopt_cptr_net, setopt_cptr_ftp, setopt_cptr_http_mqtt };
  size_t i;
  for (i = 0; i < ((sizeof((setopt_call))) / (sizeof(((setopt_call)[0])))); i++) {
    CURLcode result = setopt_call[i](data, option, ptr);
    if (result != CURLE_UNKNOWN_OPTION)
      return result;
  }
  return CURLE_UNKNOWN_OPTION;
}

c_fn static CURLcode setopt_func(struct Curl_easy * data, CURLoption option, va_list param) {
  struct UserDefined * s = &data->set;
  switch (option) {
  case CURLOPT_PROGRESSFUNCTION:
    s->fprogress = va_arg(param, curl_progress_callback);
  if (s->fprogress)
    data->progress.callback = 1;
  else
    data->progress.callback = 0;
  break;
  case CURLOPT_XFERINFOFUNCTION:
    s->fxferinfo = va_arg(param, curl_xferinfo_callback);
  if (s->fxferinfo)
    data->progress.callback = 1;
  else
    data->progress.callback = 0;
  break;
  case CURLOPT_DEBUGFUNCTION:
    s->fdebug = va_arg(param, curl_debug_callback);
  break;
  case CURLOPT_HEADERFUNCTION:
    s->fwrite_header = va_arg(param, curl_write_callback);
  break;
  case CURLOPT_WRITEFUNCTION:
    s->fwrite_func = va_arg(param, curl_write_callback);
  if (!s->fwrite_func)
    s->fwrite_func = (curl_write_callback)fwrite;
  break;
  case CURLOPT_READFUNCTION:
    s->fread_func_set = va_arg(param, curl_read_callback);
  if (!s->fread_func_set) {
    s->is_fread_set = 0;
    s->fread_func_set = (curl_read_callback)fread;
  } else
    s->is_fread_set = 1;
  break;
  case CURLOPT_SEEKFUNCTION:
    s->seek_func = va_arg(param, curl_seek_callback);
  break;
  case CURLOPT_IOCTLFUNCTION:
    s->ioctl_func = va_arg(param, curl_ioctl_callback);
  break;
  case CURLOPT_SSL_CTX_FUNCTION:
    if (Curl_ssl_supports(data, (1 << 3))) {
      s->ssl_fsslctx = va_arg(param, curl_ssl_ctx_callback);
      break;
    } else
      return CURLE_NOT_BUILT_IN;
  case CURLOPT_SOCKOPTFUNCTION:
    s->fsockopt = va_arg(param, curl_sockopt_callback);
  break;
  case CURLOPT_OPENSOCKETFUNCTION:
    s->fopensocket = va_arg(param, curl_opensocket_callback);
  break;
  case CURLOPT_CLOSESOCKETFUNCTION:
    s->fclosesocket = va_arg(param, curl_closesocket_callback);
  break;
  case CURLOPT_RESOLVER_START_FUNCTION:
    s->resolver_start = va_arg(param, curl_resolver_start_callback);
  break;
  case CURLOPT_INTERLEAVEFUNCTION:
    s->fwrite_rtp = va_arg(param, curl_write_callback);
  break;
  case CURLOPT_CHUNK_BGN_FUNCTION:
    s->chunk_bgn = va_arg(param, curl_chunk_bgn_callback);
  break;
  case CURLOPT_CHUNK_END_FUNCTION:
    s->chunk_end = va_arg(param, curl_chunk_end_callback);
  break;
  case CURLOPT_FNMATCH_FUNCTION:
    s->fnmatch = va_arg(param, curl_fnmatch_callback);
  break;
  case CURLOPT_TRAILERFUNCTION:
    s->trailer_callback = va_arg(param, curl_trailer_callback);
  break;
  case CURLOPT_HSTSREADFUNCTION:
    s->hsts_read = va_arg(param, curl_hstsread_callback);
  break;
  case CURLOPT_HSTSWRITEFUNCTION:
    s->hsts_write = va_arg(param, curl_hstswrite_callback);
  break;
  case CURLOPT_PREREQFUNCTION:
    s->fprereq = va_arg(param, curl_prereq_callback);
  break;
  default:
    return CURLE_UNKNOWN_OPTION;
  }
  return CURLE_OK;
}

c_fn static CURLcode setopt_offt(struct Curl_easy * data, CURLoption option, curl_off_t offt) {
  struct UserDefined * s = &data->set;
  switch (option) {
  case CURLOPT_TIMEVALUE_LARGE:
    s->timevalue = (time_t)offt;
  break;
  case CURLOPT_POSTFIELDSIZE_LARGE:
    if (offt < -1)
      return CURLE_BAD_FUNCTION_ARGUMENT;
  if (s->postfieldsize < offt && s->a.str_copypostfields) {
    do {
      Curl_cfree(s->a.str_copypostfields);
      (s->a.str_copypostfields) = ((void *)0);
    } while (0);
    s->postfields = ((void *)0);
  }
  s->postfieldsize = offt;
  break;
  case CURLOPT_INFILESIZE_LARGE:
    if (offt < -1)
      return CURLE_BAD_FUNCTION_ARGUMENT;
  s->filesize = offt;
  break;
  case CURLOPT_MAX_SEND_SPEED_LARGE:
    if (offt < 0)
      return CURLE_BAD_FUNCTION_ARGUMENT;
  s->max_send_speed = offt;
  Curl_rlimit_change(&data->progress.ul.rlimit, offt, ((offt) > ((32 * 1024)) ? (offt) : ((32 * 1024))));
  break;
  case CURLOPT_MAX_RECV_SPEED_LARGE:
    if (offt < 0)
      return CURLE_BAD_FUNCTION_ARGUMENT;
  s->max_recv_speed = offt;
  Curl_rlimit_change(&data->progress.dl.rlimit, offt, ((offt) > ((32 * 1024)) ? (offt) : ((32 * 1024))));
  break;
  case CURLOPT_RESUME_FROM_LARGE:
    if (offt < -1)
      return CURLE_BAD_FUNCTION_ARGUMENT;
  s->set_resume_from = offt;
  break;
  case CURLOPT_MAXFILESIZE_LARGE:
    if (offt < 0)
      return CURLE_BAD_FUNCTION_ARGUMENT;
  s->max_filesize = offt;
  break;
  default:
    return CURLE_UNKNOWN_OPTION;
  }
  return CURLE_OK;
}

c_fn static CURLcode setopt_blob(struct Curl_easy * data, CURLoption option, struct curl_blob * blob) {
  struct UserDefined * s = &data->set;
  switch (option) {
  case CURLOPT_SSLCERT_BLOB:
    return Curl_setblobopt(&s->a.blobs[BLOB_CERT], blob);
  case CURLOPT_PROXY_SSLCERT_BLOB:
    return Curl_setblobopt(&s->a.blobs[BLOB_CERT_PROXY], blob);
  case CURLOPT_PROXY_SSLKEY_BLOB:
    return Curl_setblobopt(&s->a.blobs[BLOB_KEY_PROXY], blob);
  case CURLOPT_PROXY_CAINFO_BLOB:
    if (Curl_ssl_supports(data, (1 << 6))) {
      CURLcode result = Curl_setblobopt(&s->a.blobs[BLOB_CAINFO_PROXY], blob);
      if (!result)
        s->proxy_ssl.custom_cablob = 1;
      return result;
    }
  return CURLE_NOT_BUILT_IN;
  case CURLOPT_PROXY_ISSUERCERT_BLOB:
    if (Curl_ssl_supports(data, (1 << 14)))
      return Curl_setblobopt(&s->a.blobs[BLOB_SSL_ISSUERCERT_PROXY], blob);
  return CURLE_NOT_BUILT_IN;
  case CURLOPT_SSLKEY_BLOB:
    return Curl_setblobopt(&s->a.blobs[BLOB_KEY], blob);
  case CURLOPT_CAINFO_BLOB:
    if (Curl_ssl_supports(data, (1 << 6))) {
      CURLcode result = Curl_setblobopt(&s->a.blobs[BLOB_CAINFO], blob);
      if (!result)
        s->ssl.custom_cablob = 1;
      return result;
    }
  return CURLE_NOT_BUILT_IN;
  case CURLOPT_ISSUERCERT_BLOB:
    if (Curl_ssl_supports(data, (1 << 14)))
      return Curl_setblobopt(&s->a.blobs[BLOB_SSL_ISSUERCERT], blob);
  return CURLE_NOT_BUILT_IN;
  default:
    return CURLE_UNKNOWN_OPTION;
  }
}

c_fn CURLcode Curl_vsetopt(struct Curl_easy * data, CURLoption option, va_list param) {
  if (option < 10000)
    return setopt_long(data, option, va_arg(param, long));
  else
    if (option < 20000) {
      switch (option) {
      case CURLOPT_HTTPHEADER:
      case CURLOPT_QUOTE:
      case CURLOPT_POSTQUOTE:
      case CURLOPT_TELNETOPTIONS:
      case CURLOPT_PREQUOTE:
      case CURLOPT_HTTP200ALIASES:
      case CURLOPT_MAIL_RCPT:
      case CURLOPT_RESOLVE:
      case CURLOPT_PROXYHEADER:
      case CURLOPT_CONNECT_TO:
        return setopt_slist(data, option, va_arg(param, struct curl_slist *));
      case CURLOPT_HTTPPOST:
      case CURLOPT_MIMEPOST:
      case CURLOPT_STDERR:
      case CURLOPT_SHARE:
      case CURLOPT_CURLU:
        return setopt_pointers(data, option, param);
      case CURLOPT_STREAM_DEPENDS:
      case CURLOPT_STREAM_DEPENDS_E:
        return CURLE_OK;
      default:
        break;
      }
      return setopt_cptr(data, option, va_arg(param, char *));
    } else
      if (option < 30000)
        return setopt_func(data, option, param);
      else
        if (option < 40000)
          return setopt_offt(data, option, va_arg(param, curl_off_t));
  return setopt_blob(data, option, va_arg(param, struct curl_blob *));
}

c_fn CURLcode curl_easy_setopt(CURL * curl, CURLoption option, ...) {
  struct Curl_eapi_guard guard;
  CURLcode result;
  if (Curl_eapi_enter(&guard, curl, CURL_EAPI_FN_easy_setopt, &result) && (curl)) {
    struct Curl_easy * data = curl;
    va_list arg;
    __builtin_va_start(arg, option);
    result = Curl_vsetopt(data, option, arg);
    __builtin_va_end(arg);
    if (result == CURLE_BAD_FUNCTION_ARGUMENT)
      Curl_failf(data, "setopt 0x%x got bad argument", (unsigned int)option);
  }
  Curl_eapi_leave(&guard);
  return result;
}

c_tu_end sourceTU

end Curl.Lib.Setopt
