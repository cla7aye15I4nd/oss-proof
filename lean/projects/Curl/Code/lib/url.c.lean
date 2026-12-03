import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace Curl.Lib.Url

open C99

c_tu_begin sourceTU "lib/url.c"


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

c_global extern FILE * stdin;

c_global extern FILE * stdout;

c_global extern FILE * stderr;

c_pp "extern unsigned long fread(void *restrict, size_t, size_t, FILE *restrict) __attribute__((nonnull(4)));"
c_proto extern unsigned long fread(void * __ptr, size_t __size, size_t __n, FILE * __stream);

c_pp "extern unsigned long fwrite(const void *restrict, size_t, size_t, FILE *restrict) __attribute__((nonnull(4)));"
c_proto extern unsigned long fwrite(const void * __ptr, size_t __size, size_t __n, FILE * __s);

c_typedef __uint8_t uint8_t;

c_typedef __uint16_t uint16_t;

c_typedef __uint32_t uint32_t;

c_typedef __uint64_t uint64_t;

c_pp "extern void * memset(void *, int, size_t) __attribute__((nothrow, nonnull(1)));"
c_proto extern void * memset(void * __s, int __c, size_t __n);

c_pp "extern void * memchr(const void *, int, size_t) __attribute__((nothrow, pure, nonnull(1)));"
c_proto extern void * memchr(const void * __s, int __c, size_t __n);

c_pp "extern int strcmp(const char *, const char *) __attribute__((nothrow, pure, nonnull(1, 2)));"
c_proto extern int strcmp(const char * __s1, const char * __s2);

c_pp "extern char * strchr(const char *, int) __attribute__((nothrow, pure, nonnull(1)));"
c_proto extern char * strchr(const char * __s, int __c);

c_pp "extern unsigned long strlen(const char *) __attribute__((nothrow, pure, nonnull(1)));"
c_proto extern unsigned long strlen(const char * __s);

c_typedef unsigned int curl_bit;

c_typedef void (*curl_free_callback)(void *);

c_typedef char * (*curl_strdup_callback)(const char *);

c_typedef void * (*curl_calloc_callback)(size_t, size_t);

c_global extern curl_free_callback Curl_cfree;

c_global extern curl_strdup_callback Curl_cstrdup;

c_global extern curl_calloc_callback Curl_ccalloc;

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

c_pp "int curl_strequal(const char *, const char *) __attribute__((visibility(\"default\")));"
c_proto int curl_strequal(const char * s1, const char * s2);

c_pp "int curl_strnequal(const char *, const char *, size_t) __attribute__((visibility(\"default\")));"
c_proto int curl_strnequal(const char * s1, const char * s2, size_t n);

c_fwd struct curl_mime;

c_typedef struct curl_mime curl_mime;

c_fwd struct curl_mimepart;

c_typedef struct curl_mimepart curl_mimepart;

c_pp "void curl_free(void *) __attribute__((visibility(\"default\")));"
c_proto void curl_free(void * p);

c_struct curl_slist {
  char * data;
  struct curl_slist * next;
};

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

c_struct curl_blob {
  void * data;
  size_t len;
  unsigned int flags;
};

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

c_pp "CURLMcode curl_multi_cleanup(CURLM *) __attribute__((visibility(\"default\")));"
c_proto CURLMcode curl_multi_cleanup(CURLM * m);

c_typedef int (*curl_socket_callback)(CURL *, curl_socket_t, int, void *, void *);

c_typedef int (*curl_multi_timer_callback)(CURLM *, long, void *);

c_fwd struct curl_pushheaders;

c_typedef int (*curl_push_callback)(CURL *, CURL *, size_t, struct curl_pushheaders *, void *);

c_typedef void (*curl_notify_callback)(CURLM *, unsigned int, CURL *, void *);

c_typedef enum { CURLUE_OK, CURLUE_BAD_HANDLE, CURLUE_BAD_PARTPOINTER, CURLUE_MALFORMED_INPUT, CURLUE_BAD_PORT_NUMBER, CURLUE_UNSUPPORTED_SCHEME, CURLUE_URLDECODE, CURLUE_OUT_OF_MEMORY, CURLUE_USER_NOT_ALLOWED, CURLUE_UNKNOWN_PART, CURLUE_NO_SCHEME, CURLUE_NO_USER, CURLUE_NO_PASSWORD, CURLUE_NO_OPTIONS, CURLUE_NO_HOST, CURLUE_NO_PORT, CURLUE_NO_QUERY, CURLUE_NO_FRAGMENT, CURLUE_NO_ZONEID, CURLUE_BAD_FILE_URL, CURLUE_BAD_FRAGMENT, CURLUE_BAD_HOSTNAME, CURLUE_BAD_IPV6, CURLUE_BAD_LOGIN, CURLUE_BAD_PASSWORD, CURLUE_BAD_PATH, CURLUE_BAD_QUERY, CURLUE_BAD_SCHEME, CURLUE_BAD_SLASHES, CURLUE_BAD_USER, CURLUE_LACKS_IDN, CURLUE_TOO_LARGE, CURLUE_BACKSLASH, CURLUE_LAST } CURLUcode;

c_typedef enum { CURLUPART_URL, CURLUPART_SCHEME, CURLUPART_USER, CURLUPART_PASSWORD, CURLUPART_OPTIONS, CURLUPART_HOST, CURLUPART_PORT, CURLUPART_PATH, CURLUPART_QUERY, CURLUPART_FRAGMENT, CURLUPART_ZONEID } CURLUPart;

c_fwd struct Curl_URL;

c_typedef struct Curl_URL CURLU;

c_pp "CURLU * curl_url(void) __attribute__((visibility(\"default\")));"
c_proto CURLU * curl_url(void);

c_pp "void curl_url_cleanup(CURLU *) __attribute__((visibility(\"default\")));"
c_proto void curl_url_cleanup(CURLU * u);

c_pp "CURLU * curl_url_dup(const CURLU *) __attribute__((visibility(\"default\")));"
c_proto CURLU * curl_url_dup(const CURLU * in);

c_pp "CURLUcode curl_url_get(const CURLU *, CURLUPart, char **, unsigned int) __attribute__((visibility(\"default\")));"
c_proto CURLUcode curl_url_get(const CURLU * u, CURLUPart what, char * * part, unsigned int flags);

c_pp "CURLUcode curl_url_set(CURLU *, CURLUPart, const char *, unsigned int) __attribute__((visibility(\"default\")));"
c_proto CURLUcode curl_url_set(CURLU * u, CURLUPart what, const char * part, unsigned int flags);

c_pp "const char * curl_url_strerror(CURLUcode) __attribute__((visibility(\"default\")));"
c_proto const char * curl_url_strerror(CURLUcode error);

c_struct curl_header {
  char * name;
  char * value;
  size_t amount;
  size_t index;
  unsigned int origin;
  void * anchor;
};

c_pp "char * curl_maprintf(const char *, ...) __attribute__((visibility(\"default\")));"
c_proto char * curl_maprintf(const char * format, ...);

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

c_proto void curlx_memzero(void * buf, size_t size);

c_typedef curl_off_t timediff_t;

c_struct curltime {
  time_t tv_sec;
  int tv_usec;
};

c_struct Curl_eapi_stack {
  uint16_t count;
  uint16_t calls[7];
};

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

c_proto void Curl_llist_init(struct Curl_llist * l, Curl_llist_dtor dtor);

c_struct CookieInfo {
  struct Curl_llist cookielist[63];
  curl_off_t next_expiration;
  unsigned int numcookies;
  unsigned int lastct;
  curl_bit running : 1;
};

c_fwd struct Curl_easy;

c_fwd struct connectdata;

c_proto void Curl_flush_cookies(struct Curl_easy * data, _Bool cleanup);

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

c_proto CURLcode Curl_creds_create(const char * user, const char * passwd, const char * oauth_bearer, const char * sasl_authzid, const char * sasl_service, uint8_t source, struct Curl_creds * * pcreds);

c_proto CURLcode Curl_creds_merge(const char * user, const char * passwd, struct Curl_creds * creds_in, uint8_t source, struct Curl_creds * * pcreds_out);

c_proto void Curl_creds_link(struct Curl_creds * * pdest, struct Curl_creds * src);

c_proto void Curl_creds_unlink(struct Curl_creds * * pcreds);

c_proto _Bool Curl_creds_same(struct Curl_creds * c1, struct Curl_creds * c2);

c_proto _Bool Curl_creds_equal(struct Curl_creds * c1, struct Curl_creds * c2);

c_proto void Curl_creds_trace(struct Curl_easy * data, struct Curl_creds * creds, const char * msg);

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

c_proto void Curl_cfchain_init(struct Curl_cfchain * chain, struct connectdata * conn, _Bool primary);

c_proto void Curl_cfchain_cleanup(struct Curl_cfchain * chain, struct Curl_easy * data);

c_proto _Bool Curl_conn_is_connected(struct connectdata * conn);

c_proto _Bool Curl_conn_is_ssl(struct connectdata * conn);

c_proto uint8_t Curl_conn_http_version(struct Curl_easy * data, struct connectdata * conn);

c_proto CURLcode Curl_cf_recv(struct Curl_easy * data, char * buf, size_t len, size_t * pnread);

c_proto CURLcode Curl_cf_send(struct Curl_easy * data, const uint8_t * buf, size_t len, _Bool eos, size_t * pnwritten);

c_proto CURLcode Curl_conn_ev_data_setup(struct Curl_easy * data);

c_proto size_t Curl_conn_get_max_concurrent(struct Curl_easy * data, struct connectdata * conn);

c_struct bufref {
  void (*dtor)(void *);
  const unsigned char * ptr;
  size_t len;
};

c_proto void Curl_bufref_init(struct bufref * br);

c_proto void Curl_bufref_set(struct bufref * br, const void * ptr, size_t len, void (*dtor)(void *));

c_proto const char * Curl_bufref_ptr(const struct bufref * br);

c_proto void Curl_bufref_free(struct bufref * br);

c_struct dynbuf {
  char * bufr;
  size_t leng;
  size_t allc;
  size_t toobig;
};

c_proto void curlx_dyn_init(struct dynbuf * s, size_t toobig);

c_proto void curlx_dyn_free(struct dynbuf * s);

c_fwd struct connectdata;

c_typedef void (*Curl_hash_dtor)(void *);

c_typedef void (*Curl_hash_elem_dtor)(const void *, size_t, void *);

c_typedef enum { CURL_HASH_TYPE_BYTES, CURL_HASH_TYPE_SOCKET, CURL_HASH_TYPE_LAST } Curl_hash_type;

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

c_proto void Curl_hash_init(struct Curl_hash * h, size_t slots, Curl_hash_type type, Curl_hash_dtor dtor);

c_proto void * Curl_hash_add2(struct Curl_hash * h, const void * key, size_t key_len, void * p, Curl_hash_elem_dtor dtor);

c_proto int Curl_hash_delete(struct Curl_hash * h, const void * key, size_t key_len);

c_proto void * Curl_hash_pick(struct Curl_hash * h, const void * key, size_t key_len);

c_proto void Curl_hash_destroy(struct Curl_hash * h);

c_struct Curl_str {
  const char * str;
  size_t len;
};

c_proto int curlx_str_number(const char * * linep, curl_off_t * nump, curl_off_t max);

c_struct Curl_frzn_strs {
  struct Curl_str * strs;
  size_t n;
  struct Curl_str s;
};

c_proto void Curl_frzn_strs_safefree(struct Curl_frzn_strs * * pfstrs);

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

c_proto CURLcode Curl_peer_create(struct Curl_easy * data, const struct Curl_scheme * scheme, const char * hostname, uint16_t port, struct Curl_peer * * ppeer);

c_proto CURLcode Curl_peer_uds_create(const struct Curl_scheme * scheme, const char * path, _Bool abstract_unix_socket, struct Curl_peer * * ppeer);

c_proto void Curl_peer_link(struct Curl_peer * * pdest, struct Curl_peer * src);

c_proto void Curl_peer_unlink(struct Curl_peer * * ppeer);

c_proto _Bool Curl_peer_equal(struct Curl_peer * p1, struct Curl_peer * p2);

c_proto _Bool Curl_peer_same_destination(struct Curl_peer * p1, struct Curl_peer * p2);

c_proto CURLcode Curl_peer_from_url(CURLU * uh, struct Curl_easy * data, uint16_t port_override, uint32_t scopeid_override, struct Curl_peer * * ppeer);

c_proto CURLcode Curl_peer_from_connect_to(struct Curl_easy * data, const struct Curl_peer * dest, const char * connect_to, struct Curl_peer * * ppeer);

c_fwd struct Curl_easy;

c_fwd struct connectdata;

c_struct proxy_info {
  struct Curl_peer * peer;
  struct Curl_creds * creds;
  uint8_t proxytype;
};

c_proto CURLcode Curl_proxy_init_conn(struct Curl_easy * data, struct connectdata * conn);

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

c_proto void Curl_req_init(struct SingleRequest * req);

c_proto CURLcode Curl_req_start(struct SingleRequest * req, struct Curl_easy * data);

c_proto void Curl_req_free(struct SingleRequest * req, struct Curl_easy * data);

c_proto void Curl_req_hard_reset(struct SingleRequest * req, struct Curl_easy * data);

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

c_fwd struct Curl_easy;

c_struct store_netrc {
  struct dynbuf filebuf;
  char * filename;
  curl_bit loaded : 1;
};

c_typedef enum { NETRC_OK, NETRC_NO_MATCH, NETRC_SYNTAX_ERROR, NETRC_FILE_MISSING, NETRC_OUT_OF_MEMORY, NETRC_LAST } NETRCcode;

c_proto const char * Curl_netrc_strerror(NETRCcode ret);

c_proto void Curl_netrc_init(struct store_netrc * store);

c_proto void Curl_netrc_cleanup(struct store_netrc * store);

c_proto NETRCcode Curl_netrc_scan(struct Curl_easy * data, struct store_netrc * store, const char * hostname, const char * user, const char * netrcfile, struct Curl_creds * * pcreds);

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

c_proto void Curl_u8_strset_init(struct u8_strset * set);

c_proto void Curl_u8_strset_clear(struct u8_strset * set);

c_proto const char * Curl_u8_strset_get(struct u8_strset * set, uint8_t id);

c_proto void Curl_u8_strset_unset0(struct u8_strset * set, uint8_t id);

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

c_enum alpnid { ALPN_none = 0, ALPN_h1 = (1L << 3), ALPN_h2 = (1L << 4), ALPN_h3 = (1L << 5) };

c_proto void Curl_resolv_destroy_all(struct Curl_easy * data);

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

c_proto void Curl_ssl_config_init(struct ssl_easy_config * sslc);

c_proto void Curl_ssl_config_cleanup(struct ssl_filter_config * sslc);

c_proto CURLcode Curl_ssl_filter_config_tmp_init(struct Curl_easy * data, struct Curl_peer * origin, struct ssl_filter_config * ssl_origin, struct ssl_filter_config * ssl_proxy);

c_proto CURLcode Curl_ssl_conn_config_clone(struct ssl_filter_config * ssl_config, struct ssl_filter_config * proxy_ssl_config, struct connectdata * conn);

c_proto void Curl_ssl_conn_config_cleanup(struct connectdata * conn);

c_proto _Bool Curl_ssl_conn_config_match(struct Curl_easy * data, struct ssl_filter_config * conn_config, struct connectdata * candidate, _Bool proxy);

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

c_proto void Curl_mime_cleanpart(struct curl_mimepart * part);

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

c_global extern const struct Curl_scheme Curl_scheme_http;

c_proto _Bool Curl_ftp_conn_matches(struct Curl_easy * data, struct connectdata * conn);

c_enum { FTPFILE_MULTICWD = 1, FTPFILE_NOCWD = 2, FTPFILE_SINGLECWD = 3 };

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

c_proto void Curl_wildcard_dtor(struct WildcardData * * wcp);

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

c_proto void Curl_conn_close(struct Curl_easy * data, struct connectdata * conn, _Bool aborted);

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

c_proto CURLcode Curl_cpool_add(struct Curl_easy * data, struct connectdata * conn, uint32_t max_total, uint32_t max_host, const struct curltime * pnow);

c_proto timediff_t Curl_cpool_conn_age_ms(struct Curl_easy * data, struct connectdata * conn, const struct curltime * pnow);

c_typedef enum { CPOOL_MATCH_FOUND, CPOOL_MATCH_CONT, CPOOL_MATCH_CLOSE, CPOOL_MATCH_TOO_OLD } cpool_match_result;

c_typedef_fn cpool_match_result Curl_cpool_conn_match_cb(struct connectdata *, void *);

c_typedef_fn _Bool Curl_cpool_done_match_cb(void *);

c_proto _Bool Curl_cpool_find(struct Curl_easy * data, const char * destination, _Bool prune_dead, const struct curltime * pnow, Curl_cpool_conn_match_cb * conn_cb, Curl_cpool_done_match_cb * done_cb, void * userdata);

c_proto _Bool Curl_cpool_conn_seems_healthy(struct connectdata * conn, struct Curl_easy * data, const struct curltime * pnow);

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

c_proto void Curl_ssl_close_all(struct Curl_easy * data);

c_proto void Curl_ssl_free_certinfo(struct Curl_easy * data);

c_proto void Curl_xfer_setup_nop(struct Curl_easy * data);

c_proto void Curl_failf(struct Curl_easy * data, const char * fmt, ...);

c_proto void Curl_infof(struct Curl_easy * data, const char * fmt, ...);

c_proto void Curl_trc_multi(struct Curl_easy * data, const char * fmt, ...);

c_struct curl_trc_feat {
  const char * name;
  int log_level;
};

c_global extern struct curl_trc_feat Curl_trc_feat_multi;

c_typedef enum { TIMER_NONE, TIMER_STARTOP, TIMER_STARTSINGLE, TIMER_POSTQUEUE, TIMER_NAMELOOKUP, TIMER_CONNECT, TIMER_APPCONNECT, TIMER_PRETRANSFER, TIMER_STARTTRANSFER, TIMER_POSTRANSFER, TIMER_REDIRECT, TIMER_LAST } timerid;

c_proto const struct curltime * Curl_pgrs_now(struct Curl_easy * data);

c_proto void Curl_pgrsReset(struct Curl_easy * data);

c_proto void Curl_pgrsTime(struct Curl_easy * data, timerid timer);

c_proto void Curl_pgrsTimeWas(struct Curl_easy * data, timerid timer, struct curltime timestamp);

c_global extern const unsigned char Curl_touppermap[256];

c_global extern const unsigned char Curl_tolowermap[256];

c_fn static inline char Curl_raw_toupper(char in) {
  return (char)Curl_touppermap[(unsigned char)in];
}

c_fn static inline char Curl_raw_tolower(char in) {
  return (char)Curl_tolowermap[(unsigned char)in];
}

c_proto void Curl_strntolower(char * dest, const char * src, size_t n);

c_enum urlreject { REJECT_NADA = 2, REJECT_CTRL, REJECT_ZERO };

c_proto CURLcode Curl_urldecode(const char * string, size_t length, char * * ostring, size_t * olen, enum urlreject ctrl);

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

c_proto CURLcode Curl_share_easy_unlink(struct Curl_easy * data);

c_proto void Curl_http_auth_cleanup_digest(struct Curl_easy * data);

c_proto void Curl_expire_clear_all(struct Curl_easy * data);

c_proto void Curl_attach_connection(struct Curl_easy * data, struct connectdata * conn, _Bool matched);

c_proto void Curl_detach_connection(struct Curl_easy * data);

c_proto _Bool Curl_multiplex_wanted(const struct Curl_multi * multi);

c_proto CURLMcode Curl_multi_remove_handle(struct Curl_multi * multi, struct Curl_easy * data);

c_proto uint32_t Curl_multi_max_concurrent_streams(struct Curl_multi * multi);

c_proto void Curl_initinfo(struct Curl_easy * data);

c_struct Curl_URL {
  char * scheme;
  char * user;
  char * password;
  char * options;
  char * host;
  char * zoneid;
  char * path;
  char * query;
  char * fragment;
  uint16_t portnum;
  curl_bit port_present : 1;
  curl_bit query_present : 1;
  curl_bit fragment_present : 1;
  curl_bit guessed_scheme : 1;
};

c_proto size_t Curl_is_absolute_url(const char * url, char * buf, size_t buflen, _Bool guess_scheme);

c_fwd struct hsts;

c_struct hsts {
  struct Curl_llist list;
  char * filename;
  unsigned int flags;
};

c_proto void Curl_hsts_cleanup(struct hsts * * hp);

c_proto CURLcode Curl_hsts_save(struct Curl_easy * data, struct hsts * h, const char * file);

c_proto _Bool Curl_hsts_applies(struct hsts * h, const struct Curl_peer * dest);

c_proto void * curlx_memdup0(const char * src, size_t length);

c_proto CURLcode Curl_setopt_SSLVERSION(struct Curl_easy * data, CURLoption option, long arg);

c_struct althost {
  char * host;
  uint16_t port;
  enum alpnid alpnid;
};

c_struct altsvc {
  struct althost src;
  struct althost dst;
  time_t expires;
  struct Curl_llist_node node;
  curl_bit persist : 1;
};

c_struct altsvcinfo {
  char * filename;
  struct Curl_llist list;
  long flags;
};

c_proto const char * Curl_alpnid2str(enum alpnid id);

c_proto CURLcode Curl_altsvc_save(struct Curl_easy * data, struct altsvcinfo * asi, const char * file);

c_proto void Curl_altsvc_cleanup(struct altsvcinfo * * asi);

c_proto _Bool Curl_altsvc_lookup(struct altsvcinfo * asi, struct Curl_peer * origin, enum alpnid origin_alpnid, struct altsvc * * dstentry, const int versions, _Bool * psame_destination);

c_proto CURLcode Curl_headers_init(struct Curl_easy * data);

c_proto CURLcode Curl_headers_cleanup(struct Curl_easy * data);

c_proto _Bool Curl_auth_allowed_to_origin(struct Curl_easy * data, struct Curl_peer * origin);

c_proto CURLcode Curl_init_transfer(struct Curl_easy * data, struct connectdata * conn);

c_proto CURLcode Curl_open(struct Curl_easy * * curl);

c_proto void Curl_init_userdefined(struct Curl_easy * data);

c_proto void Curl_freeset(struct Curl_easy * data);

c_proto CURLcode Curl_uc_to_curlcode(CURLUcode uc);

c_proto CURLcode Curl_close(struct Curl_easy * * datap);

c_proto CURLcode Curl_connect(struct Curl_easy * data, _Bool * pconnected);

c_proto void Curl_conn_free(struct Curl_easy * data, struct connectdata * conn);

c_proto CURLcode Curl_parse_login_details(const char * login, const size_t len, char * * userp, char * * passwdp, char * * optionsp);

c_typedef_fn void Curl_meta_dtor(const void *, size_t, void *);

c_proto CURLcode Curl_conn_meta_set(struct connectdata * conn, const char * key, void * meta_data, Curl_meta_dtor * meta_dtor);

c_proto void Curl_conn_meta_remove(struct connectdata * conn, const char * key);

c_proto void * Curl_conn_meta_get(struct connectdata * conn, const char * key);

c_proto struct Curl_easy * Curl_get_admin(struct Curl_easy * data);

c_proto CURLcode Curl_1st_fatal(CURLcode r1, CURLcode r2);

c_proto CURLcode Curl_conn_setup(struct Curl_easy * data, struct connectdata * conn, struct Curl_cfchain * chain, int ssl_mode);

c_proto struct Curl_peer * Curl_conn_get_destination(struct connectdata * conn);

c_proto struct Curl_peer * Curl_conn_get_first_peer(struct connectdata * conn);

c_fn static curl_prot_t get_protocol_family(const struct Curl_scheme * s) {
  do {
  } while (0);
  do {
  } while (0);
  return s->family;
}

c_fn void Curl_freeset(struct Curl_easy * data) {
  enum dupblob j;
  Curl_u8_strset_unset0(&(data)->set.strings, (uint8_t)(STRING_PASSWORD));
  Curl_u8_strset_unset0(&(data)->set.strings, (uint8_t)(STRING_KEY_PASSWD));
  Curl_u8_strset_unset0(&(data)->set.strings, (uint8_t)(STRING_BEARER));
  Curl_u8_strset_unset0(&(data)->set.strings, (uint8_t)(STRING_PROXYPASSWORD));
  Curl_u8_strset_unset0(&(data)->set.strings, (uint8_t)(STRING_KEY_PASSWD_PROXY));
  Curl_u8_strset_clear(&data->set.strings);
  do {
    Curl_cfree(data->set.a.str_copypostfields);
    (data->set.a.str_copypostfields) = ((void *)0);
  } while (0);
  for (j = (enum dupblob)0; j < BLOB_LAST; j++) {
    do {
      Curl_cfree(data->set.a.blobs[j]);
      (data->set.a.blobs[j]) = ((void *)0);
    } while (0);
  }
  Curl_frzn_strs_safefree(&data->set.a.resolve);
  Curl_frzn_strs_safefree(&data->set.a.connect_to);
  Curl_frzn_strs_safefree(&data->set.a.hsts_files);
  Curl_frzn_strs_safefree(&data->set.a.telnet_options);
  Curl_frzn_strs_safefree(&data->set.a.http200aliases);
  Curl_frzn_strs_safefree(&data->set.a.quote);
  Curl_frzn_strs_safefree(&data->set.a.postquote);
  Curl_frzn_strs_safefree(&data->set.a.prequote);
  Curl_frzn_strs_safefree(&data->set.a.mail_rcpt);
  Curl_bufref_free(&data->state.referer);
  Curl_bufref_free(&data->state.url);
  Curl_mime_cleanpart(data->set.a.mimepostp);
  do {
    Curl_cfree(data->set.a.mimepostp);
    (data->set.a.mimepostp) = ((void *)0);
  } while (0);
  curl_slist_free_all(data->state.cookielist);
  data->state.cookielist = ((void *)0);
}

c_fn static void up_free(struct Curl_easy * data) {
  struct urlpieces * up = &data->state.up;
  do {
    Curl_cfree(up->options);
    (up->options) = ((void *)0);
  } while (0);
  do {
    Curl_cfree(up->path);
    (up->path) = ((void *)0);
  } while (0);
  do {
    Curl_cfree(up->query);
    (up->query) = ((void *)0);
  } while (0);
  curl_url_cleanup(data->state.uh);
  data->state.uh = ((void *)0);
}

c_fn CURLcode Curl_close(struct Curl_easy * * datap) {
  struct Curl_easy * data;
  if (!datap || !*datap)
    return CURLE_OK;
  data = *datap;
  *datap = ((void *)0);
  if (!data->state.internal && data->multi) {
    Curl_multi_remove_handle(data->multi, data);
  } else {
    Curl_detach_connection(data);
    if (!data->state.internal && data->multi_easy) {
      curl_multi_cleanup(data->multi_easy);
      data->multi_easy = ((void *)0);
    }
  }
  do {
  } while (0);
  Curl_expire_clear_all(data);
  if (data->state.rangestringalloc)
    Curl_cfree(data->state.range);
  Curl_resolv_destroy_all(data);
  data->set.verbose = 0;
  data->magic = 0;
  Curl_req_free(&data->req, data);
  Curl_ssl_close_all(data);
  Curl_peer_unlink(&data->state.origin);
  Curl_peer_unlink(&data->state.initial_origin);
  Curl_peer_unlink(&data->state.rtsp_session_origin);
  Curl_ssl_free_certinfo(data);
  Curl_bufref_free(&data->state.referer);
  up_free(data);
  curlx_dyn_free(&data->state.headerb);
  Curl_flush_cookies(data, 1);
  Curl_altsvc_save(data, data->asi, Curl_u8_strset_get(&(data)->set.strings, (uint8_t)(STRING_ALTSVC)));
  Curl_altsvc_cleanup(&data->asi);
  Curl_hsts_save(data, data->hsts, Curl_u8_strset_get(&(data)->set.strings, (uint8_t)(STRING_HSTS)));
  if (!data->share || (data->hsts != data->share->hsts))
    Curl_hsts_cleanup(&data->hsts);
  Curl_http_auth_cleanup_digest(data);
  do {
    Curl_cfree(data->state.most_recent_ftp_entrypath);
    (data->state.most_recent_ftp_entrypath) = ((void *)0);
  } while (0);
  do {
    Curl_cfree(data->info.contenttype);
    (data->info.contenttype) = ((void *)0);
  } while (0);
  do {
    Curl_cfree(data->info.wouldredirect);
    (data->info.wouldredirect) = ((void *)0);
  } while (0);
  do {
    Curl_cfree(data->info.effective_url);
    (data->info.effective_url) = ((void *)0);
  } while (0);
  if (Curl_share_easy_unlink(data))
    do {
    } while (0);
  Curl_hash_destroy(&data->meta_hash);
  Curl_creds_unlink(&data->state.creds);
  do {
    Curl_cfree(data->state.rangeline);
    (data->state.rangeline) = ((void *)0);
  } while (0);
  do {
    Curl_cfree(data->state.http_host);
    (data->state.http_host) = ((void *)0);
  } while (0);
  do {
    Curl_cfree(data->state.session_id);
    (data->state.session_id) = ((void *)0);
  } while (0);
  do {
    Curl_cfree(data->req.cookiehost);
    (data->req.cookiehost) = ((void *)0);
  } while (0);
  Curl_mime_cleanpart(data->state.formp);
  do {
    Curl_cfree(data->state.formp);
    (data->state.formp) = ((void *)0);
  } while (0);
  Curl_wildcard_dtor(&data->wildcard);
  Curl_freeset(data);
  Curl_headers_cleanup(data);
  Curl_netrc_cleanup(&data->state.netrc);
  Curl_cfree(data->state.envproxy);
  curlx_memzero(data, (sizeof((*data))));
  Curl_cfree(data);
  return CURLE_OK;
}

c_fn void Curl_init_userdefined(struct Curl_easy * data) {
  struct UserDefined * set = &data->set;
  set->out = stdout;
  set->in_set = stdin;
  set->err = stderr;
  Curl_u8_strset_init(&data->set.strings);
  set->fwrite_func = (curl_write_callback)fwrite;
  set->fread_func_set = (curl_read_callback)fread;
  set->is_fread_set = 0;
  set->seek_client = 0;
  set->filesize = -1;
  set->postfieldsize = -1;
  set->maxredirs = 30;
  set->method = HTTPREQ_GET;
  set->rtspreq = 1L;
  set->ftp_use_epsv = 1;
  set->ftp_use_eprt = 1;
  set->ftp_use_pret = 0;
  set->ftp_filemethod = FTPFILE_MULTICWD;
  set->ftp_skip_ip = 1;
  set->dns_cache_timeout_ms = 60000;
  set->ssl_ca_cache_timeout = 24 * 60 * 60;
  set->httpauth = (((unsigned long)1) << 0);
  Curl_ssl_config_init(&data->set.ssl);
  Curl_ssl_config_init(&data->set.proxy_ssl);
  set->proxyport = 0;
  set->proxytype = 0L;
  set->proxyauth = (((unsigned long)1) << 0);
  set->socks5auth = (((unsigned long)1) << 0) | (((unsigned long)1) << 2);
  set->doh_verifyhost = 1;
  set->doh_verifypeer = 1;
  set->new_file_perms = 420;
  set->allowed_protocols = (curl_prot_t)((uint64_t)18446744073709551615UL);
  set->redir_protocols = ((1L << 0) | (1L << 1) | (1L << 2) | (1L << 3));
  Curl_setopt_SSLVERSION(data, CURLOPT_SSLVERSION, 0L);
  Curl_setopt_SSLVERSION(data, CURLOPT_PROXY_SSLVERSION, 0L);
  set->wildcard_enabled = 0;
  set->chunk_bgn = 0;
  set->chunk_end = 0;
  set->fnmatch = 0;
  set->tcp_keepalive = 0;
  set->tcp_keepintvl = 60;
  set->tcp_keepidle = 60;
  set->tcp_keepcnt = 9;
  set->tcp_fastopen = 0;
  set->tcp_nodelay = 1;
  set->ssl_enable_alpn = 1;
  set->expect_100_timeout = 1000L;
  set->sep_headers = 1;
  set->buffer_size = 16384;
  set->upload_buffer_size = 65536;
  set->upload_flags = (1L << 4);
  set->happy_eyeballs_timeout = 200L;
  set->upkeep_interval_ms = 60000L;
  set->maxconnects = 5;
  set->conn_max_idle_ms = 118 * 1000;
  set->conn_max_age_ms = 24 * 3600 * 1000;
  set->http09_allowed = 0;
  set->httpwant = 0L;
  set->quick_exit = 0L;
  set->ws_raw_mode = 0;
  set->ws_no_auto_pong = 0;
}

c_fn static void easy_meta_freeentry(void * p) {
  (void)p;
  do {
  } while (0);
}

c_fn CURLcode Curl_open(struct Curl_easy * * curl) {
  struct Curl_easy * data;
  data = Curl_ccalloc(1, (sizeof(struct Curl_easy)));
  if (!data) {
    do {
    } while (0);
    return CURLE_OUT_OF_MEMORY;
  }
  data->magic = 3235830701U;
  data->state.last_conn_id = -1;
  data->state.last_cpid = (4294967295U);
  data->id = -1;
  data->mid = (4294967295U);
  data->master_mid = (4294967295U);
  data->progress.hide = 1;
  Curl_hash_init(&data->meta_hash, 23, CURL_HASH_TYPE_BYTES, easy_meta_freeentry);
  do {
  } while (0);
  Curl_u8_strset_init(&data->set.strings);
  curlx_dyn_init(&data->state.headerb, (100 * 1024));
  Curl_bufref_init(&data->state.url);
  Curl_bufref_init(&data->state.referer);
  Curl_req_init(&data->req);
  Curl_initinfo(data);
  Curl_llist_init(&data->state.httphdrs, ((void *)0));
  Curl_netrc_init(&data->state.netrc);
  Curl_init_userdefined(data);
  *curl = data;
  return CURLE_OK;
}

c_fn void Curl_conn_free(struct Curl_easy * data, struct connectdata * conn) {
  do {
  } while (0);
  if (conn->scheme && conn->scheme->run->disconnect && !conn->bits.shutdown_handler)
    conn->scheme->run->disconnect(data, conn, 1);
  Curl_cfchain_cleanup(&conn->chain, data);
  Curl_peer_unlink(&conn->http_proxy.peer);
  Curl_peer_unlink(&conn->socks_proxy.peer);
  Curl_creds_unlink(&conn->http_proxy.creds);
  Curl_creds_unlink(&conn->socks_proxy.creds);
  Curl_creds_unlink(&conn->creds);
  Curl_peer_unlink(&conn->creds_origin);
  do {
    Curl_cfree(conn->options);
    (conn->options) = ((void *)0);
  } while (0);
  do {
    Curl_cfree(conn->interface_opts);
    (conn->interface_opts) = ((void *)0);
  } while (0);
  Curl_ssl_conn_config_cleanup(conn);
  do {
    Curl_cfree(conn->destination);
    (conn->destination) = ((void *)0);
  } while (0);
  Curl_hash_destroy(&conn->meta_hash);
  Curl_peer_unlink(&conn->origin);
  Curl_peer_unlink(&conn->via_peer);
  Curl_peer_unlink(&conn->origin2);
  Curl_peer_unlink(&conn->via_peer2);
  Curl_cfree(conn);
}

c_fn static _Bool xfer_may_multiplex(const struct Curl_easy * data, const struct connectdata * conn) {
  if ((conn->scheme->protocol & ((1L << 0) | (1L << 1) | (1L << 30) | ((curl_prot_t)1 << 31))) && (!conn->bits.protoconnstart || !conn->bits.close)) {
    if (Curl_multiplex_wanted(data->multi) && (data->state.http_neg.allowed & ((1 << 1) | (1 << 2))))
      return 1;
  }
  return 0;
}

c_fn static _Bool proxy_info_matches(const struct proxy_info * data, const struct proxy_info * needle) {
  if ((data->proxytype == needle->proxytype) && Curl_peer_same_destination(data->peer, needle->peer) && Curl_creds_same(data->creds, needle->creds)) {
    return 1;
  }
  return 0;
}

c_struct url_conn_match {
  struct connectdata * found;
  struct Curl_easy * data;
  struct connectdata * needle;
  struct curltime now;
  struct ssl_filter_config ssl_config;
  struct ssl_filter_config proxy_ssl_config;
  curl_bit may_multiplex : 1;
  curl_bit want_nego_http : 1;
  curl_bit want_proxy_nego_http : 1;
  curl_bit may_tls : 1;
  curl_bit require_tls : 1;
  curl_bit wait_pipe : 1;
  curl_bit seen_pending_conn : 1;
  curl_bit seen_single_use_conn : 1;
  curl_bit seen_multiplex_conn : 1;
};

c_fn static _Bool url_match_connect_config(struct connectdata * conn, struct url_conn_match * m) {
  if (conn->bits.connect_only || conn->bits.close || conn->bits.no_reuse)
    return 0;
  if (m->data->set.ipver != 0L && m->data->set.ipver != conn->ip_version)
    return 0;
  if (m->needle->localport && ((conn->localport != m->needle->localport) || (conn->localportrange != m->needle->localportrange)))
    return 0;
  if ((m->needle->interface_opts != conn->interface_opts) && (!m->needle->interface_opts || !conn->interface_opts || strcmp(conn->interface_opts, m->needle->interface_opts)))
    return 0;
  if ((m->needle->interface_opts || m->needle->localport) && ((conn->localport != m->needle->localport) || (conn->localportrange != m->needle->localportrange) || (m->needle->interface_opts && (!conn->interface_opts || strcmp(conn->interface_opts, m->needle->interface_opts)))))
    return 0;
  if (!m->needle->via_peer != !conn->via_peer)
    return 0;
  return 1;
}

c_fn static _Bool url_match_fully_connected(struct connectdata * conn, struct url_conn_match * m) {
  if (!Curl_conn_is_connected(conn) || conn->bits.upgrade_in_progress) {
    if (m->may_multiplex) {
      m->seen_pending_conn = 1;
      do {
        if (((m->data) && (m->data)->set.verbose && (!(m->data)->state.feat || ((m->data)->state.feat->log_level >= 1))))
          Curl_infof(m->data, "Connection #%ld is not open enough, cannot reuse", conn->connection_id);
      } while (0);
    }
    return 0;
  }
  return 1;
}

c_fn static _Bool url_match_multi(struct connectdata * conn, struct url_conn_match * m) {
  if ((!!(conn)->attached_xfers)) {
    do {
    } while (0);
    if (conn->attached_multi != m->data->multi)
      return 0;
  }
  return 1;
}

c_fn static _Bool url_match_multiplex_needs(struct connectdata * conn, struct url_conn_match * m) {
  if ((!!(conn)->attached_xfers)) {
    if (!conn->bits.multiplex) {
      m->seen_single_use_conn = 1;
      return 0;
    }
    m->seen_multiplex_conn = 1;
    if (!m->may_multiplex || !url_match_multi(conn, m))
      return 0;
  }
  return 1;
}

c_fn static _Bool url_match_multiplex_limits(struct connectdata * conn, struct url_conn_match * m) {
  if ((!!(conn)->attached_xfers) && m->may_multiplex) {
    do {
    } while (0);
    if (conn->attached_xfers >= Curl_multi_max_concurrent_streams(m->data->multi)) {
      do {
        if (((m->data) && (m->data)->set.verbose && (!(m->data)->state.feat || ((m->data)->state.feat->log_level >= 1))))
          Curl_infof(m->data, "connection #%ld reached MAX_CONCURRENT_STREAMS(%u), skip", conn->connection_id, conn->attached_xfers);
      } while (0);
      return 0;
    }
    if (conn->attached_xfers >= Curl_conn_get_max_concurrent(m->data, conn)) {
      do {
        if (((m->data) && (m->data)->set.verbose && (!(m->data)->state.feat || ((m->data)->state.feat->log_level >= 1))))
          Curl_infof(m->data, "connection #%ldreached MAX_CONCURRENT_STREAMS(%u), skip", conn->connection_id, conn->attached_xfers);
      } while (0);
      return 0;
    }
    do {
      if (((m->data) && (m->data)->set.verbose && (!(m->data)->state.feat || ((m->data)->state.feat->log_level >= 1))))
        Curl_infof(m->data, "Multiplexed connection found");
    } while (0);
  }
  return 1;
}

c_fn static _Bool url_match_ssl_use(struct connectdata * conn, struct url_conn_match * m) {
  if (m->needle->scheme->flags & (1 << 0)) {
    if (!Curl_conn_is_ssl(conn))
      return 0;
  } else
    if (Curl_conn_is_ssl(conn)) {
      if (!(m->needle->scheme->flags & (1 << 15)) || (get_protocol_family(conn->scheme) != m->needle->scheme->protocol))
        return 0;
      if (!Curl_ssl_conn_config_match(m->data, &m->ssl_config, conn, 0))
        return 0;
    } else
      if (m->require_tls)
        return 0;
  return 1;
}

c_fn static _Bool url_match_proxy_use(struct connectdata * conn, struct url_conn_match * m) {
  if (m->needle->bits.origin_is_proxy != conn->bits.origin_is_proxy)
    return 0;
  if (!proxy_info_matches(&m->needle->socks_proxy, &conn->socks_proxy))
    return 0;
  if (!proxy_info_matches(&m->needle->http_proxy, &conn->http_proxy))
    return 0;
  if (m->data->set.socks5_auth_only && !conn->bits.socks5_authenticated && ((conn->socks_proxy.proxytype == 5L) || (conn->socks_proxy.proxytype == 7L))) {
    do {
    } while (0);
    return 0;
  }
  if ((((m->needle->http_proxy.proxytype) == 2L) || ((m->needle->http_proxy.proxytype) == 3L) || ((m->needle->http_proxy.proxytype) == 8L))) {
    if (!Curl_ssl_conn_config_match(m->data, &m->proxy_ssl_config, conn, 1)) {
      do {
      } while (0);
      return 0;
    }
  }
  return 1;
}

c_fn static _Bool url_match_http_multiplex(struct connectdata * conn, struct url_conn_match * m, _Bool * pwait_pipe) {
  if (m->may_multiplex && (m->data->state.http_neg.allowed & ((1 << 1) | (1 << 2))) && (m->needle->scheme->protocol & (1L << 0)) && !conn->httpversion_seen) {
    if (m->data->set.pipewait) {
      do {
        if (((m->data) && (m->data)->set.verbose && (!(m->data)->state.feat || ((m->data)->state.feat->log_level >= 1))))
          Curl_infof(m->data, "Server upgrade does not support multiplex yet, wait");
      } while (0);
      m->found = ((void *)0);
      *pwait_pipe = 1;
      return 1;
    }
    do {
      if (((m->data) && (m->data)->set.verbose && (!(m->data)->state.feat || ((m->data)->state.feat->log_level >= 1))))
        Curl_infof(m->data, "Server upgrade cannot be used");
    } while (0);
    return 0;
  }
  return 1;
}

c_fn static _Bool url_match_http_version(struct connectdata * conn, struct url_conn_match * m) {
  if ((m->needle->scheme->protocol & ((1L << 0) | (1L << 1) | (1L << 30) | ((curl_prot_t)1 << 31)))) {
    switch (Curl_conn_http_version(m->data, conn)) {
    case 30:
      if (!(m->data->state.http_neg.allowed & (1 << 2))) {
        do {
        } while (0);
        return 0;
      }
    break;
    case 20:
      if (!(m->data->state.http_neg.allowed & (1 << 1))) {
        do {
        } while (0);
        return 0;
      }
    break;
    default:
      if (!(m->data->state.http_neg.allowed & (1 << 0))) {
        do {
        } while (0);
        return 0;
      }
    break;
    }
  }
  return 1;
}

c_fn static _Bool url_match_proto_config(struct connectdata * conn, struct url_conn_match * m) {
  if (!url_match_http_version(conn, m))
    return 0;
  else
    if (get_protocol_family(m->needle->scheme) & ((1L << 2) | (1L << 3))) {
      if (!Curl_ftp_conn_matches(m->data, conn))
        return 0;
    }
  return 1;
}

c_fn static _Bool url_match_auth(struct connectdata * conn, struct url_conn_match * m) {
  if (!Curl_creds_same(m->needle->creds, conn->creds)) {
    if (m->needle->creds)
      return 0;
    if (!Curl_creds_same(m->data->state.creds, conn->creds))
      return 0;
  }
  return 1;
}

c_fn static _Bool url_match_destination(struct connectdata * conn, struct url_conn_match * m) {
  if (!Curl_peer_same_destination(m->needle->via_peer, conn->via_peer))
    return 0;
  if (m->needle->origin->scheme != conn->origin->scheme && get_protocol_family(conn->origin->scheme) != m->needle->scheme->protocol)
    return 0;
  return Curl_peer_same_destination(m->needle->origin, conn->origin);
}

c_fn static _Bool url_match_ssl_config(struct connectdata * conn, struct url_conn_match * m) {
  if (((m->needle->scheme->flags & (1 << 0)) || m->may_tls) && !Curl_ssl_conn_config_match(m->data, &m->ssl_config, conn, 0)) {
    do {
    } while (0);
    return 0;
  }
  return 1;
}

c_fn static cpool_match_result url_match_conn(struct connectdata * conn, void * userdata) {
  struct url_conn_match * m = userdata;
  _Bool wait_pipe = 0;
  if (!url_match_connect_config(conn, m))
    return CPOOL_MATCH_CONT;
  if (!url_match_destination(conn, m))
    return CPOOL_MATCH_CONT;
  if (!url_match_fully_connected(conn, m))
    return CPOOL_MATCH_CONT;
  if (!url_match_multiplex_needs(conn, m))
    return CPOOL_MATCH_CONT;
  if (!url_match_ssl_use(conn, m))
    return CPOOL_MATCH_CONT;
  if (!url_match_proxy_use(conn, m))
    return CPOOL_MATCH_CONT;
  if (!url_match_ssl_config(conn, m))
    return CPOOL_MATCH_CONT;
  if (!url_match_http_multiplex(conn, m, &wait_pipe))
    return CPOOL_MATCH_CONT;
  if (!url_match_auth(conn, m))
    return CPOOL_MATCH_CONT;
  if (!url_match_proto_config(conn, m))
    return CPOOL_MATCH_CONT;
  if (!((void)(conn), (void)(m), 1))
    return CPOOL_MATCH_CONT;
  if (!url_match_multiplex_limits(conn, m))
    return CPOOL_MATCH_CONT;
  if (wait_pipe) {
    do {
    } while (0);
    m->wait_pipe = 1;
    return CPOOL_MATCH_FOUND;
  }
  if (m->data->set.conn_max_age_ms > 0) {
    timediff_t age_ms = Curl_cpool_conn_age_ms(m->data, conn, &m->now);
    if (age_ms > m->data->set.conn_max_age_ms) {
      return CPOOL_MATCH_TOO_OLD;
    }
  }
  if (!(!!(conn)->attached_xfers) && !Curl_cpool_conn_seems_healthy(conn, m->data, &m->now)) {
    do {
      if (((m->data) && (m->data)->set.verbose && (!(m->data)->state.feat || ((m->data)->state.feat->log_level >= 1))))
        Curl_infof(m->data, "Connection %ld seems to be dead, terminating", conn->connection_id);
    } while (0);
    return CPOOL_MATCH_CLOSE;
  }
  m->found = conn;
  return CPOOL_MATCH_FOUND;
}

c_fn static _Bool url_match_result(void * userdata) {
  struct url_conn_match * match = userdata;
  if (match->found) {
    Curl_attach_connection(match->data, match->found, 1);
    return 1;
  } else
    if (match->seen_single_use_conn && !match->seen_multiplex_conn) {
      match->wait_pipe = 0;
    } else
      if (match->seen_pending_conn && match->data->set.pipewait) {
        do {
          if (((match->data) && (match->data)->set.verbose && (!(match->data)->state.feat || ((match->data)->state.feat->log_level >= 1))))
            Curl_infof(match->data, "Found pending candidate for reuse and CURLOPT_PIPEWAIT is set");
        } while (0);
        match->wait_pipe = 1;
      }
  return 0;
}

c_fn static _Bool url_attach_existing(struct Curl_easy * data, struct connectdata * needle, struct url_conn_match * m, const struct curltime * pnow) {
  return Curl_cpool_find(data, needle->destination, 1, pnow, url_match_conn, url_match_result, m);
}

c_fn static struct connectdata * allocate_conn(struct Curl_easy * data) {
  struct connectdata * conn = Curl_ccalloc(1, (sizeof(struct connectdata)));
  if (!conn)
    return ((void *)0);
  Curl_cfchain_init(&conn->chain, conn, 1);
  conn->connection_id = -1;
  conn->cpid = (4294967295U);
  conn->attached_xfers = 0;
  conn->connect_start_ms = -1;
  conn->bits.ftp_use_epsv = data->set.ftp_use_epsv;
  conn->bits.ftp_use_eprt = data->set.ftp_use_eprt;
  conn->ip_version = data->set.ipver;
  conn->bits.connect_only = (_Bool)data->set.connect_only;
  conn->transport_wanted = 3;
  if (Curl_u8_strset_get(&(data)->set.strings, (uint8_t)(STRING_INTERFACE_OPT))) {
    conn->interface_opts = Curl_cstrdup(Curl_u8_strset_get(&(data)->set.strings, (uint8_t)(STRING_INTERFACE_OPT)));
    if (!conn->interface_opts)
      goto error;
  }
  conn->localportrange = data->set.localportrange;
  conn->localport = data->set.localport;
  conn->fclosesocket = data->set.fclosesocket;
  conn->closesocket_client = data->set.closesocket_client;
  return conn;
  error:
  Curl_cfree(conn->interface_opts);
  Curl_cfree(conn);
  return ((void *)0);
}

c_fn static CURLcode url_set_conn_scheme(struct Curl_easy * data, struct connectdata * conn) {
  const struct Curl_scheme * scheme = conn->origin->scheme;
  if (scheme->run && (data->set.allowed_protocols & scheme->protocol) && (!data->state.this_is_a_follow || (data->set.redir_protocols & scheme->protocol))) {
    conn->scheme = scheme;
    return CURLE_OK;
  }
  if (scheme->flags & (1 << 17))
    Curl_failf(data, "Protocol \"%s\" is not for transfers", scheme->name);
  else
    Curl_failf(data, "Protocol \"%s\" is disabled%s", scheme->name, data->state.this_is_a_follow ? " (in redirect)" : "");
  return CURLE_UNSUPPORTED_PROTOCOL;
}

c_fn CURLcode Curl_uc_to_curlcode(CURLUcode uc) {
  switch (uc) {
  default:
    return CURLE_URL_MALFORMAT;
  case CURLUE_UNSUPPORTED_SCHEME:
    return CURLE_UNSUPPORTED_PROTOCOL;
  case CURLUE_OUT_OF_MEMORY:
    return CURLE_OUT_OF_MEMORY;
  case CURLUE_USER_NOT_ALLOWED:
    return CURLE_LOGIN_DENIED;
  }
}

c_fn static CURLcode hsts_upgrade(struct Curl_easy * data, CURLU * uh, uint16_t port_override, uint32_t scope_id) {
  if (data->hsts && (data->state.origin->scheme == &Curl_scheme_http) && Curl_hsts_applies(data->hsts, data->state.origin)) {
    char * url;
    CURLUcode uc;
    CURLcode result;
    uc = curl_url_set(uh, CURLUPART_SCHEME, "https", 0);
    if (uc)
      return Curl_uc_to_curlcode(uc);
    Curl_bufref_free(&data->state.url);
    uc = curl_url_get(uh, CURLUPART_URL, &url, 0);
    if (uc)
      return Curl_uc_to_curlcode(uc);
    Curl_bufref_set(&data->state.url, url, 0, curl_free);
    result = Curl_peer_from_url(uh, data, port_override, scope_id, &data->state.origin);
    if (result)
      return result;
    do {
      if (((data) && (data)->set.verbose && (!(data)->state.feat || ((data)->state.feat->log_level >= 1))))
        Curl_infof(data, "Switched from HTTP to HTTPS due to HSTS => %s", url);
    } while (0);
  }
  return CURLE_OK;
}

c_fn static _Bool str_has_ctrl(const char * input) {
  if (input) {
    const unsigned char * str = (const unsigned char *)input;
    while (*str) {
      if (*str < 32)
        return 1;
      str++;
    }
  }
  return 0;
}

c_fn static CURLcode url_set_data_creds_netrc(struct Curl_easy * data, struct Curl_creds * * pcreds) {
  struct Curl_creds * ncreds_out = ((void *)0);
  CURLcode result = CURLE_OK;
  if (data->set.use_netrc) {
    struct Curl_creds * ncreds_in = ((void *)0);
    _Bool scan_netrc = 1;
    NETRCcode ret;
    CURLUcode uc;
    if (*pcreds) {
      switch ((*pcreds)->source) {
      case 2:
        scan_netrc = 0;
      break;
      case 1:
        if (data->set.use_netrc == 2L) {
          ncreds_in = *pcreds;
        } else
          if (!((*pcreds) && (*pcreds)->user[0]) || !((*pcreds) && (*pcreds)->passwd[0])) {
            ncreds_in = *pcreds;
          } else
            scan_netrc = 0;
      break;
      default:
        break;
      }
    }
    if (!scan_netrc)
      goto out;
    ret = Curl_netrc_scan(data, &data->state.netrc, data->state.origin->hostname, ((ncreds_in) ? (ncreds_in)->user : ""), Curl_u8_strset_get(&(data)->set.strings, (uint8_t)(STRING_NETRC_FILE)), &ncreds_out);
    do {
    } while (0);
    if (ret == NETRC_OUT_OF_MEMORY) {
      result = CURLE_OUT_OF_MEMORY;
      goto out;
    } else
      if (ret && ((ret == NETRC_NO_MATCH) || (data->set.use_netrc == 1L))) {
        do {
          if (((data) && (data)->set.verbose && (!(data)->state.feat || ((data)->state.feat->log_level >= 1))))
            Curl_infof(data, "Could not find host %s in the %s file; using defaults", data->state.origin->hostname, (Curl_u8_strset_get(&(data)->set.strings, (uint8_t)(STRING_NETRC_FILE)) ? Curl_u8_strset_get(&(data)->set.strings, (uint8_t)(STRING_NETRC_FILE)) : ".netrc"));
        } while (0);
      } else
        if (ret) {
          const char * m = Curl_netrc_strerror(ret);
          Curl_failf(data, ".netrc error: %s", m);
          result = CURLE_READ_ERROR;
          goto out;
        } else
          if (ncreds_out) {
            if (!(data->state.origin->scheme->flags & (1 << 13)) && (str_has_ctrl(ncreds_out->user) || str_has_ctrl(ncreds_out->passwd))) {
              Curl_failf(data, "control code detected in .netrc credentials");
              result = CURLE_READ_ERROR;
              goto out;
            }
            do {
              if ((((data) && (data)->set.verbose && (!(data)->state.feat || ((data)->state.feat->log_level >= 1))) && (&Curl_trc_feat_multi)->log_level >= 1))
                Curl_trc_multi(data, "netrc: using credentials for %s as %s", data->state.origin->hostname, ncreds_out->user);
            } while (0);
            result = Curl_creds_merge(ncreds_out->user, ncreds_out->passwd, *pcreds, 3, pcreds);
            if (result)
              goto out;
            uc = curl_url_set(data->state.uh, CURLUPART_USER, ((*pcreds) ? (*pcreds)->user : ""), (1 << 7));
            if (!uc)
              uc = curl_url_set(data->state.uh, CURLUPART_PASSWORD, ((*pcreds) ? (*pcreds)->passwd : ""), (1 << 7));
            if (uc)
              result = Curl_uc_to_curlcode(uc);
          } else
            do {
            } while (0);
  }
  Curl_creds_trace(data, data->state.creds, "transfer credentials");
  out:
  Curl_creds_unlink(&ncreds_out);
  return result;
}

c_fn static CURLcode url_set_data_creds(struct Curl_easy * data, CURLU * uh) {
  struct Curl_creds * newcreds = ((void *)0);
  CURLcode result = CURLE_OK;
  if ((Curl_u8_strset_get(&(data)->set.strings, (uint8_t)(STRING_USERNAME)) || Curl_u8_strset_get(&(data)->set.strings, (uint8_t)(STRING_PASSWORD)) || Curl_u8_strset_get(&(data)->set.strings, (uint8_t)(STRING_BEARER)) || Curl_u8_strset_get(&(data)->set.strings, (uint8_t)(STRING_SASL_AUTHZID)) || Curl_u8_strset_get(&(data)->set.strings, (uint8_t)(STRING_SERVICE_NAME))) && Curl_auth_allowed_to_origin(data, data->state.origin)) {
    result = Curl_creds_create(Curl_u8_strset_get(&(data)->set.strings, (uint8_t)(STRING_USERNAME)), Curl_u8_strset_get(&(data)->set.strings, (uint8_t)(STRING_PASSWORD)), Curl_u8_strset_get(&(data)->set.strings, (uint8_t)(STRING_BEARER)), Curl_u8_strset_get(&(data)->set.strings, (uint8_t)(STRING_SASL_AUTHZID)), Curl_u8_strset_get(&(data)->set.strings, (uint8_t)(STRING_SERVICE_NAME)), 2, &newcreds);
    if (result)
      goto out;
    if (newcreds && !(data->state.origin->scheme->flags & (1 << 13)) && (str_has_ctrl(((newcreds) ? (newcreds)->user : "")) || str_has_ctrl(((newcreds) ? (newcreds)->passwd : "")))) {
      Curl_failf(data, "control code detected in credentials");
      result = CURLE_BAD_FUNCTION_ARGUMENT;
      goto out;
    }
  }
  if (!newcreds || !((newcreds) && (newcreds)->user[0])) {
    char * user = ((void *)0);
    char * passwd = ((void *)0);
    char * udecoded = ((void *)0);
    char * pdecoded = ((void *)0);
    CURLUcode uc;
    uc = curl_url_get(uh, CURLUPART_USER, &user, 0);
    if (uc && (uc != CURLUE_NO_USER))
      result = Curl_uc_to_curlcode(uc);
    if (!result) {
      uc = curl_url_get(uh, CURLUPART_PASSWORD, &passwd, 0);
      if (uc && (uc != CURLUE_NO_PASSWORD))
        result = Curl_uc_to_curlcode(uc);
    }
    if (!result && user) {
      result = Curl_urldecode(user, 0, &udecoded, ((void *)0), (data->state.origin->scheme->flags & (1 << 13)) ? REJECT_ZERO : REJECT_CTRL);
    }
    if (!result && passwd) {
      result = Curl_urldecode(passwd, 0, &pdecoded, ((void *)0), (data->state.origin->scheme->flags & (1 << 13)) ? REJECT_ZERO : REJECT_CTRL);
    }
    if (!result)
      result = Curl_creds_merge(udecoded, pdecoded, newcreds, 1, &newcreds);
    Curl_cfree(udecoded);
    Curl_cfree(pdecoded);
    Curl_cfree(passwd);
    Curl_cfree(user);
    if (result) {
      Curl_failf(data, "error extracting credentials from URL");
      goto out;
    }
  }
  result = url_set_data_creds_netrc(data, &newcreds);
  out:
  if (!result && !Curl_creds_equal(data->state.creds, newcreds)) {
    Curl_creds_link(&data->state.creds, newcreds);
  }
  Curl_creds_unlink(&newcreds);
  return result;
}

c_fn static CURLcode url_set_conn_origin_etc(struct Curl_easy * data, struct connectdata * conn) {
  CURLcode result = CURLE_OK;
  Curl_peer_link(&conn->origin, data->state.origin);
  result = url_set_conn_scheme(data, conn);
  if (result)
    goto out;
  if (Curl_u8_strset_get(&(data)->set.strings, (uint8_t)(STRING_OPTIONS))) {
    conn->options = Curl_cstrdup(Curl_u8_strset_get(&(data)->set.strings, (uint8_t)(STRING_OPTIONS)));
    if (!conn->options) {
      result = CURLE_OUT_OF_MEMORY;
      goto out;
    }
  } else
    if (data->state.up.options) {
      conn->options = Curl_cstrdup(data->state.up.options);
      if (!conn->options) {
        result = CURLE_OUT_OF_MEMORY;
        goto out;
      }
    }
  out:
  return result;
}

c_fn static CURLcode setup_range(struct Curl_easy * data) {
  struct UrlState * s = &data->state;
  s->resume_from = data->set.set_resume_from;
  if (s->resume_from || Curl_u8_strset_get(&(data)->set.strings, (uint8_t)(STRING_SET_RANGE))) {
    if (s->rangestringalloc)
      Curl_cfree(s->range);
    if (s->resume_from)
      s->range = curl_maprintf("%ld-", s->resume_from);
    else
      s->range = Curl_cstrdup(Curl_u8_strset_get(&(data)->set.strings, (uint8_t)(STRING_SET_RANGE)));
    if (!s->range)
      return CURLE_OUT_OF_MEMORY;
    s->rangestringalloc = 1;
    s->use_range = 1;
  } else
    s->use_range = 0;
  return CURLE_OK;
}

c_fn static CURLcode setup_connection_internals(struct Curl_easy * data, struct connectdata * conn) {
  struct Curl_peer * peer = ((void *)0);
  if (conn->scheme->run->setup_connection) {
    CURLcode result = conn->scheme->run->setup_connection(data, conn);
    if (result)
      return result;
  }
  peer = Curl_conn_get_destination(conn);
  if (!peer)
    return CURLE_FAILED_INIT;
  if (peer->ipv6)
    if (peer->scopeid)
      conn->destination = curl_maprintf("[%s%%%u]:%u", peer->hostname, peer->scopeid, peer->port);
    else
      conn->destination = curl_maprintf("[%s]:%u", peer->hostname, peer->port);
  else
    conn->destination = curl_maprintf("%s:%u", peer->hostname, peer->port);
  if (!conn->destination)
    return CURLE_OUT_OF_MEMORY;
  Curl_strntolower(conn->destination, conn->destination, strlen(conn->destination));
  if (data->set.scope_id)
    conn->scope_id = data->set.scope_id;
  else {
    peer = Curl_conn_get_first_peer(conn);
    if (!peer)
      return CURLE_FAILED_INIT;
    conn->scope_id = peer->scopeid;
  }
  return CURLE_OK;
}

c_fn CURLcode Curl_parse_login_details(const char * login, const size_t len, char * * userp, char * * passwdp, char * * optionsp) {
  char * ubuf = ((void *)0);
  char * pbuf = ((void *)0);
  const char * psep = ((void *)0);
  const char * osep = ((void *)0);
  size_t ulen;
  size_t plen;
  size_t olen;
  do {
  } while (0);
  do {
  } while (0);
  psep = (const void *)(memchr(login, ':', len));
  if (optionsp)
    osep = (const void *)(memchr(login, ';', len));
  ulen = (psep ? (size_t)(osep && psep > osep ? osep - login : psep - login) : (osep ? (size_t)(osep - login) : len));
  plen = (psep ? (osep && osep > psep ? (size_t)(osep - psep) : (size_t)(login + len - psep)) - 1 : 0);
  olen = (osep ? (psep && psep > osep ? (size_t)(psep - osep) : (size_t)(login + len - osep)) - 1 : 0);
  ubuf = curlx_memdup0(login, ulen);
  if (!ubuf)
    goto error;
  if (psep) {
    pbuf = curlx_memdup0(&psep[1], plen);
    if (!pbuf)
      goto error;
  }
  if (optionsp) {
    char * obuf = ((void *)0);
    if (olen) {
      obuf = curlx_memdup0(&osep[1], olen);
      if (!obuf)
        goto error;
    }
    *optionsp = obuf;
  }
  *userp = ubuf;
  *passwdp = pbuf;
  return CURLE_OK;
  error:
  Curl_cfree(ubuf);
  Curl_cfree(pbuf);
  return CURLE_OUT_OF_MEMORY;
}

c_fn static CURLcode url_set_conn_login(struct Curl_easy * data, struct connectdata * conn) {
  if ((conn->scheme->flags & (1 << 5)) && !conn->creds) {
    Curl_peer_link(&conn->creds_origin, data->state.origin);
    if (data->state.creds)
      Curl_creds_link(&conn->creds, data->state.creds);
    else
      return Curl_creds_create("anonymous", "ftp@example.com", ((void *)0), ((void *)0), ((void *)0), 0, &conn->creds);
  } else
    if (!(conn->scheme->flags & (1 << 7))) {
      Curl_peer_link(&conn->creds_origin, data->state.origin);
      Curl_creds_link(&conn->creds, data->state.creds);
    }
  return CURLE_OK;
}

c_fn static CURLcode parse_connect_to_string(struct Curl_easy * data, const struct Curl_peer * dest, const char * conn_to_line, struct Curl_peer * * pvia_dest) {
  CURLcode result = CURLE_OK;
  const char * ptr = conn_to_line;
  _Bool host_match = 0;
  _Bool port_match = 0;
  *pvia_dest = ((void *)0);
  if (*ptr == ':') {
    host_match = 1;
    ptr++;
  } else {
    size_t hlen = strlen(dest->hostname);
    host_match = curl_strnequal(ptr, dest->hostname, hlen);
    if (!host_match && (dest->user_hostname != dest->hostname)) {
      hlen = strlen(dest->user_hostname);
      host_match = curl_strnequal(ptr, dest->user_hostname, hlen);
    }
    host_match = host_match && ptr[hlen] == ':';
    if (host_match)
      ptr += hlen + 1;
  }
  if (host_match) {
    if (*ptr == ':') {
      port_match = 1;
      ptr++;
    } else {
      const char * ptr_next = (const char *)(strchr(ptr, ':'));
      if (ptr_next) {
        curl_off_t port_to_match;
        if (!curlx_str_number(&ptr, &port_to_match, 65535) && ((uint16_t)port_to_match == dest->port)) {
          port_match = 1;
        }
        ptr = ptr_next + 1;
      }
    }
  }
  if (host_match && port_match && ptr && *ptr)
    result = Curl_peer_from_connect_to(data, dest, ptr, pvia_dest);
  return result;
}

c_fn static CURLcode url_set_conn_peer(struct Curl_easy * data, struct connectdata * conn) {
  CURLcode result = CURLE_OK;
  struct Curl_peer * origin = conn->origin;
  struct Curl_peer * via_peer = ((void *)0);
  struct Curl_frzn_strs * cto_strs = data->set.a.connect_to;
  const char * s;
  size_t i;
  do {
  } while (0);
  Curl_peer_unlink(&conn->via_peer);
  for (i = 0; (i < ((cto_strs) ? (cto_strs)->n : 0)) && !via_peer; ++i) {
    s = ((cto_strs) && ((i) < (cto_strs)->n) ? (cto_strs)->strs[(i)].str : ((void *)0));
    if (!s)
      continue;
    result = parse_connect_to_string(data, origin, s, &via_peer);
    if (result)
      return result;
  }
  if (data->asi && !via_peer && ((conn->scheme->protocol == (1L << 1)) || 0)) {
    enum alpnid srcalpnid = ALPN_none;
    _Bool hit = 0;
    struct altsvc * as = ((void *)0);
    int allowed_alpns = ALPN_none;
    struct http_negotiation * neg = &data->state.http_neg;
    _Bool same_dest = 0;
    do {
    } while (0);
    if (neg->allowed & (1 << 0))
      allowed_alpns |= ALPN_h1;
    allowed_alpns &= (int)data->asi->flags;
    do {
    } while (0);
    if (!hit && (neg->wanted & (1 << 0)) && !neg->only_10) {
      srcalpnid = ALPN_h1;
      hit = Curl_altsvc_lookup(data->asi, origin, ALPN_h1, &as, allowed_alpns, &same_dest);
    }
    if (hit && same_dest) {
      switch (as->dst.alpnid) {
      case ALPN_h1:
        neg->wanted |= (1 << 0);
      neg->preferred = (1 << 0);
      break;
      case ALPN_h2:
        neg->wanted |= (1 << 1);
      neg->preferred = (1 << 1);
      break;
      case ALPN_h3:
        neg->wanted |= (1 << 2);
      neg->preferred = (1 << 2);
      break;
      default:
        break;
      }
    } else
      if (hit) {
        result = Curl_peer_create(data, conn->origin->scheme, as->dst.host, as->dst.port, &via_peer);
        if (result)
          return result;
        do {
          if (((data) && (data)->set.verbose && (!(data)->state.feat || ((data)->state.feat->log_level >= 1))))
            Curl_infof(data, "Alt-svc connecting from [%s]%s:%u to [%s]%s:%u", Curl_alpnid2str(srcalpnid), origin->hostname, origin->port, Curl_alpnid2str(as->dst.alpnid), via_peer->hostname, via_peer->port);
        } while (0);
        conn->bits.altused = 1;
        if (srcalpnid != as->dst.alpnid) {
          switch (as->dst.alpnid) {
          case ALPN_h1:
            neg->wanted = neg->allowed = (1 << 0);
          neg->only_10 = 0;
          break;
          case ALPN_h2:
            neg->wanted = neg->allowed = (1 << 1);
          break;
          case ALPN_h3:
            conn->transport_wanted = 5;
          neg->wanted = neg->allowed = (1 << 2);
          break;
          default:
            break;
          }
        }
      }
  }
  if (via_peer)
    conn->via_peer = via_peer;
  return result;
}

c_fn static void url_conn_reuse_adjust(struct Curl_easy * data, struct connectdata * needle) {
  struct connectdata * conn = data->conn;
  if (needle->creds) {
    Curl_creds_link(&conn->creds, needle->creds);
  }
  Curl_creds_link(&conn->http_proxy.creds, needle->http_proxy.creds);
  Curl_creds_link(&conn->socks_proxy.creds, needle->socks_proxy.creds);
  Curl_peer_link(&conn->origin, needle->origin);
  Curl_peer_link(&conn->via_peer, needle->via_peer);
  Curl_peer_link(&conn->origin2, needle->origin2);
  Curl_peer_link(&conn->via_peer2, needle->via_peer2);
}

c_fn static void conn_meta_freeentry(void * p) {
  (void)p;
  do {
  } while (0);
}

c_fn static CURLcode url_create_needle(struct Curl_easy * data, struct connectdata * * pneedle) {
  struct connectdata * needle = ((void *)0);
  CURLcode result = CURLE_OK;
  _Bool network_scheme = 1;
  needle = allocate_conn(data);
  if (!needle) {
    result = CURLE_OUT_OF_MEMORY;
    goto out;
  }
  Curl_hash_init(&needle->meta_hash, 23, CURL_HASH_TYPE_BYTES, conn_meta_freeentry);
  result = url_set_conn_origin_etc(data, needle);
  if (result)
    goto out;
  do {
  } while (0);
  network_scheme = !(needle->origin->scheme->flags & (1 << 4));
  if (network_scheme && Curl_u8_strset_get(&(data)->set.strings, (uint8_t)(STRING_UNIX_SOCKET_PATH))) {
    result = Curl_peer_uds_create(needle->origin->scheme, Curl_u8_strset_get(&(data)->set.strings, (uint8_t)(STRING_UNIX_SOCKET_PATH)), (_Bool)data->set.abstract_unix_socket, &needle->via_peer);
    if (result)
      goto out;
  }
  if (network_scheme && !needle->via_peer) {
    result = url_set_conn_peer(data, needle);
    if (result)
      goto out;
  }
  if (Curl_peer_equal(needle->origin, needle->via_peer)) {
    Curl_peer_unlink(&needle->via_peer);
  }
  if (network_scheme && (!needle->via_peer || !needle->via_peer->unix_socket)) {
    result = Curl_proxy_init_conn(data, needle);
    if (result)
      goto out;
  }
  result = url_set_conn_login(data, needle);
  if (result)
    goto out;
  result = setup_connection_internals(data, needle);
  if (result)
    goto out;
  if (needle->scheme->flags & (1 << 8)) {
    if (data->set.ssl_enable_alpn)
      needle->bits.tls_enable_alpn = 1;
  }
  if (network_scheme) {
    needle->do_recv = Curl_cf_recv;
    needle->do_send = Curl_cf_send;
    needle->bits.tcp_fastopen = data->set.tcp_fastopen;
    if (Curl_conn_get_first_peer(needle)->unix_socket)
      needle->transport_wanted = 6;
  }
  out:
  if (!result) {
    do {
    } while (0);
    do {
    } while (0);
    *pneedle = needle;
  } else {
    *pneedle = ((void *)0);
    if (needle)
      Curl_conn_free(data, needle);
  }
  return result;
}

c_fn static CURLcode url_set_data_origin_and_creds(struct Curl_easy * data) {
  CURLcode result = CURLE_OK;
  CURLU * uh;
  CURLUcode uc = CURLUE_OK;
  _Bool use_set_uh = (data->set.uh && !data->state.this_is_a_follow);
  uint16_t port_override = data->state.allow_port ? data->set.use_port : 0;
  uint32_t scope_id = 0;
  if (!Curl_bufref_ptr(&data->state.url)) {
    result = CURLE_URL_MALFORMAT;
    goto out;
  }
  up_free(data);
  if (use_set_uh)
    uh = data->state.uh = curl_url_dup(data->set.uh);
  else
    uh = data->state.uh = curl_url();
  if (!uh) {
    result = CURLE_OUT_OF_MEMORY;
    goto out;
  }
  if (!use_set_uh) {
    _Bool prepend_sheme = 0;
    if (curl_strequal("file", Curl_u8_strset_get(&(data)->set.strings, (uint8_t)(STRING_DEFAULT_PROTOCOL))) && !Curl_is_absolute_url(Curl_bufref_ptr(&data->state.url), ((void *)0), 0, 1))
      prepend_sheme = 1;
    else {
      uc = curl_url_set(uh, CURLUPART_URL, Curl_bufref_ptr(&data->state.url), (unsigned int)(1 << 9) | (1 << 3) | (data->set.disallow_username_in_url ? (1 << 5) : 0) | (data->set.path_as_is ? (1 << 4) : 0));
      if (uc) {
        Curl_failf(data, "URL rejected: %s", curl_url_strerror(uc));
        result = Curl_uc_to_curlcode(uc);
        goto out;
      }
      if (Curl_u8_strset_get(&(data)->set.strings, (uint8_t)(STRING_DEFAULT_PROTOCOL))) {
        char * scheme;
        uc = curl_url_get(uh, CURLUPART_SCHEME, &scheme, (1 << 15));
        if (uc == CURLUE_NO_SCHEME)
          prepend_sheme = 1;
        curl_free(scheme);
        if (uc && uc != CURLUE_NO_SCHEME) {
          result = Curl_uc_to_curlcode(uc);
          goto out;
        }
      }
    }
    if (prepend_sheme) {
      char * url = curl_maprintf("%s://%s", Curl_u8_strset_get(&(data)->set.strings, (uint8_t)(STRING_DEFAULT_PROTOCOL)), Curl_bufref_ptr(&data->state.url));
      if (!url) {
        result = CURLE_OUT_OF_MEMORY;
        goto out;
      }
      uc = curl_url_set(uh, CURLUPART_URL, url, (unsigned int)(1 << 9) | (1 << 3) | (data->set.disallow_username_in_url ? (1 << 5) : 0) | (data->set.path_as_is ? (1 << 4) : 0));
      curl_free(url);
      if (uc) {
        Curl_failf(data, "URL rejected: %s", curl_url_strerror(uc));
        result = Curl_uc_to_curlcode(uc);
        goto out;
      }
    }
    {
      char * newurl;
      uc = curl_url_get(uh, CURLUPART_URL, &newurl, (1 << 14));
      if (uc) {
        result = Curl_uc_to_curlcode(uc);
        goto out;
      }
      if (prepend_sheme)
        do {
          if (((data) && (data)->set.verbose && (!(data)->state.feat || ((data)->state.feat->log_level >= 1))))
            Curl_infof(data, "Applied default protocol '%s'", Curl_u8_strset_get(&(data)->set.strings, (uint8_t)(STRING_DEFAULT_PROTOCOL)));
        } while (0);
      Curl_bufref_set(&data->state.url, newurl, 0, curl_free);
    }
  }
  scope_id = data->set.scope_id;
  result = Curl_peer_from_url(uh, data, port_override, scope_id, &data->state.origin);
  if (result)
    goto out;
  result = hsts_upgrade(data, uh, port_override, scope_id);
  if (result)
    goto out;
  if (!data->state.initial_origin)
    Curl_peer_link(&data->state.initial_origin, data->state.origin);
  uc = curl_url_get(uh, CURLUPART_PATH, &data->state.up.path, (1 << 7));
  if (uc) {
    result = Curl_uc_to_curlcode(uc);
    goto out;
  }
  uc = curl_url_get(uh, CURLUPART_QUERY, &data->state.up.query, (1 << 14));
  if (uc && (uc != CURLUE_NO_QUERY)) {
    result = CURLE_OUT_OF_MEMORY;
    goto out;
  }
  uc = curl_url_get(uh, CURLUPART_OPTIONS, &data->state.up.options, (1 << 6));
  if (uc && (uc != CURLUE_NO_OPTIONS)) {
    result = Curl_uc_to_curlcode(uc);
    goto out;
  }
  result = url_set_data_creds(data, uh);
  if (result)
    goto out;
  out:
  return result;
}

c_fn static CURLcode url_match_init(struct Curl_easy * data, struct connectdata * needle, struct url_conn_match * m) {
  memset(m, 0, (sizeof((*m))));
  m->data = data;
  m->needle = needle;
  m->now = *Curl_pgrs_now(data);
  m->may_multiplex = xfer_may_multiplex(data, needle);
  m->require_tls = data->set.use_ssl >= 2L;
  m->may_tls = data->set.use_ssl > 0L;
  return Curl_ssl_filter_config_tmp_init(data, needle->origin, &m->ssl_config, &m->proxy_ssl_config);
}

c_fn static void url_match_destroy(struct url_conn_match * m) {
  Curl_ssl_config_cleanup(&m->ssl_config);
  Curl_ssl_config_cleanup(&m->proxy_ssl_config);
}

c_fn static CURLcode url_find_or_create_conn(struct Curl_easy * data, const struct curltime * pnow) {
  struct connectdata * needle = ((void *)0);
  struct url_conn_match match;
  _Bool match_initialized = 0;
  CURLcode result;
  result = url_create_needle(data, &needle);
  if (result)
    goto out;
  do {
  } while (0);
  result = url_match_init(data, needle, &match);
  if (result)
    goto out;
  match_initialized = 1;
  if (needle->scheme->flags & (1 << 4)) {
    _Bool done;
    do {
    } while (0);
    data->info.conn_scheme = needle->scheme->name;
    data->info.conn_protocol = needle->scheme->protocol & 1073741823;
    result = needle->scheme->run->connect_it(data, &done);
    if (result)
      goto out;
    result = Curl_cpool_add(data, needle, 0, 0, pnow);
    Curl_attach_connection(data, needle, 1);
    needle = ((void *)0);
    if (!result) {
      result = setup_range(data);
      if (!result) {
        Curl_xfer_setup_nop(data);
        result = Curl_init_transfer(data, data->conn);
      }
    }
    if (result) {
      do {
      } while (0);
      (void)data->conn->scheme->run->done(data, result, 0);
    }
    goto out;
  }
  if ((!data->set.reuse_fresh || data->state.followlocation) && !data->set.connect_only) {
    if (url_attach_existing(data, needle, &match, pnow)) {
      struct connectdata * conn = data->conn;
      _Bool tls_upgraded = (!(needle->origin->scheme->flags & (1 << 0)) && Curl_conn_is_ssl(conn));
      do {
      } while (0);
      conn->bits.reuse = 1;
      url_conn_reuse_adjust(data, needle);
      do {
        if (((data) && (data)->set.verbose && (!(data)->state.feat || ((data)->state.feat->log_level >= 1))))
          Curl_infof(data, "Reusing existing %s: connection%s with %s %s", conn->origin->scheme->name, tls_upgraded ? " (upgraded to SSL)" : "", (conn->socks_proxy.peer || conn->http_proxy.peer) ? "proxy" : "host", conn->socks_proxy.peer ? conn->socks_proxy.peer->user_hostname : conn->http_proxy.peer ? conn->http_proxy.peer->user_hostname : conn->origin->hostname);
      } while (0);
    }
  }
  if (!data->conn) {
    if (match.wait_pipe) {
      do {
        if (((data) && (data)->set.verbose && (!(data)->state.feat || ((data)->state.feat->log_level >= 1))))
          Curl_infof(data, "Waiting on connection to negotiate possible multiplexing.");
      } while (0);
      result = CURLE_NO_CONNECTION_AVAILABLE;
      goto out;
    }
    result = Curl_cpool_add(data, needle, data->multi->max_total_connections, data->multi->max_host_connections, pnow);
    if (result)
      goto out;
    Curl_attach_connection(data, needle, 1);
    needle = ((void *)0);
    result = Curl_ssl_conn_config_clone(&match.ssl_config, &match.proxy_ssl_config, data->conn);
    if (result) {
      do {
      } while (0);
      goto out;
    }
  }
  result = Curl_init_transfer(data, data->conn);
  if (result)
    goto out;
  result = setup_range(data);
  if (result)
    goto out;
  data->info.conn_scheme = data->conn->scheme->name;
  data->info.conn_protocol = data->conn->scheme->protocol & 1073741823;
  data->info.used_proxy = (data->conn->socks_proxy.peer || data->conn->http_proxy.peer);
  result = Curl_conn_ev_data_setup(data);
  out:
  if (match_initialized)
    url_match_destroy(&match);
  if (needle)
    Curl_conn_free(data, needle);
  do {
  } while (0);
  return result;
}

c_fn CURLcode Curl_connect(struct Curl_easy * data, _Bool * pconnected) {
  CURLcode result;
  struct connectdata * conn = ((void *)0);
  const struct curltime * pnow = ((void *)0);
  *pconnected = 0;
  Curl_req_hard_reset(&data->req, data);
  result = url_set_data_origin_and_creds(data);
  if (result)
    goto out;
  if (!data->state.origin) {
    do {
    } while (0);
    result = CURLE_FAILED_INIT;
    goto out;
  }
  pnow = Curl_pgrs_now(data);
  Curl_pgrsTimeWas(data, TIMER_POSTQUEUE, *pnow);
  result = url_find_or_create_conn(data, pnow);
  conn = data->conn;
  if (result)
    goto out;
  if (!data->conn) {
    do {
    } while (0);
    result = CURLE_FAILED_INIT;
    goto out;
  }
  if (conn->bits.reuse) {
    if (conn->attached_xfers > 1)
      *pconnected = 1;
  } else
    if (conn->scheme->flags & (1 << 4)) {
      Curl_pgrsTime(data, TIMER_NAMELOOKUP);
      *pconnected = 1;
    } else {
      result = Curl_conn_setup(data, conn, &conn->chain, (-1));
      if (!result)
        result = Curl_headers_init(data);
      do {
        if ((((data) && (data)->set.verbose && (!(data)->state.feat || ((data)->state.feat->log_level >= 1))) && (&Curl_trc_feat_multi)->log_level >= 1))
          Curl_trc_multi(data, "Curl_conn_setup() -> %d", (int)result);
      } while (0);
    }
  out:
  if (result == CURLE_NO_CONNECTION_AVAILABLE)
    do {
    } while (0);
  if (result && conn) {
    Curl_detach_connection(data);
    if (!conn->bits.reuse && !(!!(conn)->attached_xfers))
      Curl_conn_close(data, conn, 1);
  }
  return result;
}

c_fn CURLcode Curl_init_transfer(struct Curl_easy * data, struct connectdata * conn) {
  CURLcode result;
  if (conn) {
    conn->bits.do_more = 0;
    if (data->state.wildcardmatch && !(conn->scheme->flags & (1 << 12)))
      data->state.wildcardmatch = 0;
  }
  data->state.done = 0;
  data->req.no_body = data->set.opt_no_body;
  if (data->req.no_body)
    data->state.httpreq = HTTPREQ_HEAD;
  result = Curl_req_start(&data->req, data);
  if (!result) {
    Curl_pgrsReset(data);
  }
  return result;
}

c_fn CURLcode Curl_conn_meta_set(struct connectdata * conn, const char * key, void * meta_data, Curl_meta_dtor * meta_dtor) {
  if (!Curl_hash_add2(&conn->meta_hash, key, strlen(key) + 1, meta_data, meta_dtor)) {
    meta_dtor(key, strlen(key) + 1, meta_data);
    return CURLE_OUT_OF_MEMORY;
  }
  return CURLE_OK;
}

c_fn void Curl_conn_meta_remove(struct connectdata * conn, const char * key) {
  Curl_hash_delete(&conn->meta_hash, key, strlen(key) + 1);
}

c_fn void * Curl_conn_meta_get(struct connectdata * conn, const char * key) {
  return Curl_hash_pick(&conn->meta_hash, key, strlen(key) + 1);
}

c_fn struct Curl_easy * Curl_get_admin(struct Curl_easy * data) {
  struct Curl_easy * admin;
  if (!data->mid)
    admin = data;
  else
    if (data->multi)
      admin = data->multi->admin;
    else
      if (data->multi_easy)
        admin = data->multi_easy->admin;
      else {
        do {
        } while (0);
        admin = data;
      }
  if (admin != data) {
    admin->set.conn_max_idle_ms = data->set.conn_max_idle_ms;
    admin->set.conn_max_age_ms = data->set.conn_max_age_ms;
    admin->set.upkeep_interval_ms = data->set.upkeep_interval_ms;
    admin->set.timeout = data->set.timeout;
    admin->set.server_response_timeout = data->set.server_response_timeout;
    admin->set.no_signal = data->set.no_signal;
  }
  return admin;
}

c_fn CURLcode Curl_1st_fatal(CURLcode r1, CURLcode r2) {
  if (r1 && (r1 != CURLE_AGAIN))
    return r1;
  if (r2 && (r2 != CURLE_AGAIN))
    return r2;
  return r1;
}

c_tu_end sourceTU

end Curl.Lib.Url
