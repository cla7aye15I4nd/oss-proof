import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace Curl.Lib.Easyoptions

open C99

c_tu_begin sourceTU "lib/easyoptions.c"

c_typedef enum { CURLOPT_WRITEDATA = ((10000) + (1)), CURLOPT_URL = ((10000) + (2)), CURLOPT_PORT = ((0) + (3)), CURLOPT_PROXY = ((10000) + (4)), CURLOPT_USERPWD = ((10000) + (5)), CURLOPT_PROXYUSERPWD = ((10000) + (6)), CURLOPT_RANGE = ((10000) + (7)), CURLOPT_READDATA = ((10000) + (9)), CURLOPT_ERRORBUFFER = ((10000) + (10)), CURLOPT_WRITEFUNCTION = ((20000) + (11)), CURLOPT_READFUNCTION = ((20000) + (12)), CURLOPT_TIMEOUT = ((0) + (13)), CURLOPT_INFILESIZE = ((0) + (14)), CURLOPT_POSTFIELDS = ((10000) + (15)), CURLOPT_REFERER = ((10000) + (16)), CURLOPT_FTPPORT = ((10000) + (17)), CURLOPT_USERAGENT = ((10000) + (18)), CURLOPT_LOW_SPEED_LIMIT = ((0) + (19)), CURLOPT_LOW_SPEED_TIME = ((0) + (20)), CURLOPT_RESUME_FROM = ((0) + (21)), CURLOPT_COOKIE = ((10000) + (22)), CURLOPT_HTTPHEADER = ((10000) + (23)), CURLOPT_HTTPPOST = ((10000) + (24)), CURLOPT_SSLCERT = ((10000) + (25)), CURLOPT_KEYPASSWD = ((10000) + (26)), CURLOPT_CRLF = ((0) + (27)), CURLOPT_QUOTE = ((10000) + (28)), CURLOPT_HEADERDATA = ((10000) + (29)), CURLOPT_COOKIEFILE = ((10000) + (31)), CURLOPT_SSLVERSION = ((0) + (32)), CURLOPT_TIMECONDITION = ((0) + (33)), CURLOPT_TIMEVALUE = ((0) + (34)), CURLOPT_CUSTOMREQUEST = ((10000) + (36)), CURLOPT_STDERR = ((10000) + (37)), CURLOPT_POSTQUOTE = ((10000) + (39)), CURLOPT_VERBOSE = ((0) + (41)), CURLOPT_HEADER = ((0) + (42)), CURLOPT_NOPROGRESS = ((0) + (43)), CURLOPT_NOBODY = ((0) + (44)), CURLOPT_FAILONERROR = ((0) + (45)), CURLOPT_UPLOAD = ((0) + (46)), CURLOPT_POST = ((0) + (47)), CURLOPT_DIRLISTONLY = ((0) + (48)), CURLOPT_APPEND = ((0) + (50)), CURLOPT_NETRC = ((0) + (51)), CURLOPT_FOLLOWLOCATION = ((0) + (52)), CURLOPT_TRANSFERTEXT = ((0) + (53)), CURLOPT_PUT = ((0) + (54)), CURLOPT_PROGRESSFUNCTION = ((20000) + (56)), CURLOPT_XFERINFODATA = ((10000) + (57)), CURLOPT_AUTOREFERER = ((0) + (58)), CURLOPT_PROXYPORT = ((0) + (59)), CURLOPT_POSTFIELDSIZE = ((0) + (60)), CURLOPT_HTTPPROXYTUNNEL = ((0) + (61)), CURLOPT_INTERFACE = ((10000) + (62)), CURLOPT_KRBLEVEL = ((10000) + (63)), CURLOPT_SSL_VERIFYPEER = ((0) + (64)), CURLOPT_CAINFO = ((10000) + (65)), CURLOPT_MAXREDIRS = ((0) + (68)), CURLOPT_FILETIME = ((0) + (69)), CURLOPT_TELNETOPTIONS = ((10000) + (70)), CURLOPT_MAXCONNECTS = ((0) + (71)), CURLOPT_FRESH_CONNECT = ((0) + (74)), CURLOPT_FORBID_REUSE = ((0) + (75)), CURLOPT_RANDOM_FILE = ((10000) + (76)), CURLOPT_EGDSOCKET = ((10000) + (77)), CURLOPT_CONNECTTIMEOUT = ((0) + (78)), CURLOPT_HEADERFUNCTION = ((20000) + (79)), CURLOPT_HTTPGET = ((0) + (80)), CURLOPT_SSL_VERIFYHOST = ((0) + (81)), CURLOPT_COOKIEJAR = ((10000) + (82)), CURLOPT_SSL_CIPHER_LIST = ((10000) + (83)), CURLOPT_HTTP_VERSION = ((0) + (84)), CURLOPT_FTP_USE_EPSV = ((0) + (85)), CURLOPT_SSLCERTTYPE = ((10000) + (86)), CURLOPT_SSLKEY = ((10000) + (87)), CURLOPT_SSLKEYTYPE = ((10000) + (88)), CURLOPT_SSLENGINE = ((10000) + (89)), CURLOPT_SSLENGINE_DEFAULT = ((0) + (90)), CURLOPT_DNS_USE_GLOBAL_CACHE = ((0) + (91)), CURLOPT_DNS_CACHE_TIMEOUT = ((0) + (92)), CURLOPT_PREQUOTE = ((10000) + (93)), CURLOPT_DEBUGFUNCTION = ((20000) + (94)), CURLOPT_DEBUGDATA = ((10000) + (95)), CURLOPT_COOKIESESSION = ((0) + (96)), CURLOPT_CAPATH = ((10000) + (97)), CURLOPT_BUFFERSIZE = ((0) + (98)), CURLOPT_NOSIGNAL = ((0) + (99)), CURLOPT_SHARE = ((10000) + (100)), CURLOPT_PROXYTYPE = ((0) + (101)), CURLOPT_ACCEPT_ENCODING = ((10000) + (102)), CURLOPT_PRIVATE = ((10000) + (103)), CURLOPT_HTTP200ALIASES = ((10000) + (104)), CURLOPT_UNRESTRICTED_AUTH = ((0) + (105)), CURLOPT_FTP_USE_EPRT = ((0) + (106)), CURLOPT_HTTPAUTH = ((0) + (107)), CURLOPT_SSL_CTX_FUNCTION = ((20000) + (108)), CURLOPT_SSL_CTX_DATA = ((10000) + (109)), CURLOPT_FTP_CREATE_MISSING_DIRS = ((0) + (110)), CURLOPT_PROXYAUTH = ((0) + (111)), CURLOPT_SERVER_RESPONSE_TIMEOUT = ((0) + (112)), CURLOPT_IPRESOLVE = ((0) + (113)), CURLOPT_MAXFILESIZE = ((0) + (114)), CURLOPT_INFILESIZE_LARGE = ((30000) + (115)), CURLOPT_RESUME_FROM_LARGE = ((30000) + (116)), CURLOPT_MAXFILESIZE_LARGE = ((30000) + (117)), CURLOPT_NETRC_FILE = ((10000) + (118)), CURLOPT_USE_SSL = ((0) + (119)), CURLOPT_POSTFIELDSIZE_LARGE = ((30000) + (120)), CURLOPT_TCP_NODELAY = ((0) + (121)), CURLOPT_FTPSSLAUTH = ((0) + (129)), CURLOPT_IOCTLFUNCTION = ((20000) + (130)), CURLOPT_IOCTLDATA = ((10000) + (131)), CURLOPT_FTP_ACCOUNT = ((10000) + (134)), CURLOPT_COOKIELIST = ((10000) + (135)), CURLOPT_IGNORE_CONTENT_LENGTH = ((0) + (136)), CURLOPT_FTP_SKIP_PASV_IP = ((0) + (137)), CURLOPT_FTP_FILEMETHOD = ((0) + (138)), CURLOPT_LOCALPORT = ((0) + (139)), CURLOPT_LOCALPORTRANGE = ((0) + (140)), CURLOPT_CONNECT_ONLY = ((0) + (141)), CURLOPT_CONV_FROM_NETWORK_FUNCTION = ((20000) + (142)), CURLOPT_CONV_TO_NETWORK_FUNCTION = ((20000) + (143)), CURLOPT_CONV_FROM_UTF8_FUNCTION = ((20000) + (144)), CURLOPT_MAX_SEND_SPEED_LARGE = ((30000) + (145)), CURLOPT_MAX_RECV_SPEED_LARGE = ((30000) + (146)), CURLOPT_FTP_ALTERNATIVE_TO_USER = ((10000) + (147)), CURLOPT_SOCKOPTFUNCTION = ((20000) + (148)), CURLOPT_SOCKOPTDATA = ((10000) + (149)), CURLOPT_SSL_SESSIONID_CACHE = ((0) + (150)), CURLOPT_SSH_AUTH_TYPES = ((0) + (151)), CURLOPT_SSH_PUBLIC_KEYFILE = ((10000) + (152)), CURLOPT_SSH_PRIVATE_KEYFILE = ((10000) + (153)), CURLOPT_FTP_SSL_CCC = ((0) + (154)), CURLOPT_TIMEOUT_MS = ((0) + (155)), CURLOPT_CONNECTTIMEOUT_MS = ((0) + (156)), CURLOPT_HTTP_TRANSFER_DECODING = ((0) + (157)), CURLOPT_HTTP_CONTENT_DECODING = ((0) + (158)), CURLOPT_NEW_FILE_PERMS = ((0) + (159)), CURLOPT_NEW_DIRECTORY_PERMS = ((0) + (160)), CURLOPT_POSTREDIR = ((0) + (161)), CURLOPT_SSH_HOST_PUBLIC_KEY_MD5 = ((10000) + (162)), CURLOPT_OPENSOCKETFUNCTION = ((20000) + (163)), CURLOPT_OPENSOCKETDATA = ((10000) + (164)), CURLOPT_COPYPOSTFIELDS = ((10000) + (165)), CURLOPT_PROXY_TRANSFER_MODE = ((0) + (166)), CURLOPT_SEEKFUNCTION = ((20000) + (167)), CURLOPT_SEEKDATA = ((10000) + (168)), CURLOPT_CRLFILE = ((10000) + (169)), CURLOPT_ISSUERCERT = ((10000) + (170)), CURLOPT_ADDRESS_SCOPE = ((0) + (171)), CURLOPT_CERTINFO = ((0) + (172)), CURLOPT_USERNAME = ((10000) + (173)), CURLOPT_PASSWORD = ((10000) + (174)), CURLOPT_PROXYUSERNAME = ((10000) + (175)), CURLOPT_PROXYPASSWORD = ((10000) + (176)), CURLOPT_NOPROXY = ((10000) + (177)), CURLOPT_TFTP_BLKSIZE = ((0) + (178)), CURLOPT_SOCKS5_GSSAPI_SERVICE = ((10000) + (179)), CURLOPT_SOCKS5_GSSAPI_NEC = ((0) + (180)), CURLOPT_PROTOCOLS = ((0) + (181)), CURLOPT_REDIR_PROTOCOLS = ((0) + (182)), CURLOPT_SSH_KNOWNHOSTS = ((10000) + (183)), CURLOPT_SSH_KEYFUNCTION = ((20000) + (184)), CURLOPT_SSH_KEYDATA = ((10000) + (185)), CURLOPT_MAIL_FROM = ((10000) + (186)), CURLOPT_MAIL_RCPT = ((10000) + (187)), CURLOPT_FTP_USE_PRET = ((0) + (188)), CURLOPT_RTSP_REQUEST = ((0) + (189)), CURLOPT_RTSP_SESSION_ID = ((10000) + (190)), CURLOPT_RTSP_STREAM_URI = ((10000) + (191)), CURLOPT_RTSP_TRANSPORT = ((10000) + (192)), CURLOPT_RTSP_CLIENT_CSEQ = ((0) + (193)), CURLOPT_RTSP_SERVER_CSEQ = ((0) + (194)), CURLOPT_INTERLEAVEDATA = ((10000) + (195)), CURLOPT_INTERLEAVEFUNCTION = ((20000) + (196)), CURLOPT_WILDCARDMATCH = ((0) + (197)), CURLOPT_CHUNK_BGN_FUNCTION = ((20000) + (198)), CURLOPT_CHUNK_END_FUNCTION = ((20000) + (199)), CURLOPT_FNMATCH_FUNCTION = ((20000) + (200)), CURLOPT_CHUNK_DATA = ((10000) + (201)), CURLOPT_FNMATCH_DATA = ((10000) + (202)), CURLOPT_RESOLVE = ((10000) + (203)), CURLOPT_TLSAUTH_USERNAME = ((10000) + (204)), CURLOPT_TLSAUTH_PASSWORD = ((10000) + (205)), CURLOPT_TLSAUTH_TYPE = ((10000) + (206)), CURLOPT_TRANSFER_ENCODING = ((0) + (207)), CURLOPT_CLOSESOCKETFUNCTION = ((20000) + (208)), CURLOPT_CLOSESOCKETDATA = ((10000) + (209)), CURLOPT_GSSAPI_DELEGATION = ((0) + (210)), CURLOPT_DNS_SERVERS = ((10000) + (211)), CURLOPT_ACCEPTTIMEOUT_MS = ((0) + (212)), CURLOPT_TCP_KEEPALIVE = ((0) + (213)), CURLOPT_TCP_KEEPIDLE = ((0) + (214)), CURLOPT_TCP_KEEPINTVL = ((0) + (215)), CURLOPT_SSL_OPTIONS = ((0) + (216)), CURLOPT_MAIL_AUTH = ((10000) + (217)), CURLOPT_SASL_IR = ((0) + (218)), CURLOPT_XFERINFOFUNCTION = ((20000) + (219)), CURLOPT_XOAUTH2_BEARER = ((10000) + (220)), CURLOPT_DNS_INTERFACE = ((10000) + (221)), CURLOPT_DNS_LOCAL_IP4 = ((10000) + (222)), CURLOPT_DNS_LOCAL_IP6 = ((10000) + (223)), CURLOPT_LOGIN_OPTIONS = ((10000) + (224)), CURLOPT_SSL_ENABLE_NPN = ((0) + (225)), CURLOPT_SSL_ENABLE_ALPN = ((0) + (226)), CURLOPT_EXPECT_100_TIMEOUT_MS = ((0) + (227)), CURLOPT_PROXYHEADER = ((10000) + (228)), CURLOPT_HEADEROPT = ((0) + (229)), CURLOPT_PINNEDPUBLICKEY = ((10000) + (230)), CURLOPT_UNIX_SOCKET_PATH = ((10000) + (231)), CURLOPT_SSL_VERIFYSTATUS = ((0) + (232)), CURLOPT_SSL_FALSESTART = ((0) + (233)), CURLOPT_PATH_AS_IS = ((0) + (234)), CURLOPT_PROXY_SERVICE_NAME = ((10000) + (235)), CURLOPT_SERVICE_NAME = ((10000) + (236)), CURLOPT_PIPEWAIT = ((0) + (237)), CURLOPT_DEFAULT_PROTOCOL = ((10000) + (238)), CURLOPT_STREAM_WEIGHT = ((0) + (239)), CURLOPT_STREAM_DEPENDS = ((10000) + (240)), CURLOPT_STREAM_DEPENDS_E = ((10000) + (241)), CURLOPT_TFTP_NO_OPTIONS = ((0) + (242)), CURLOPT_CONNECT_TO = ((10000) + (243)), CURLOPT_TCP_FASTOPEN = ((0) + (244)), CURLOPT_KEEP_SENDING_ON_ERROR = ((0) + (245)), CURLOPT_PROXY_CAINFO = ((10000) + (246)), CURLOPT_PROXY_CAPATH = ((10000) + (247)), CURLOPT_PROXY_SSL_VERIFYPEER = ((0) + (248)), CURLOPT_PROXY_SSL_VERIFYHOST = ((0) + (249)), CURLOPT_PROXY_SSLVERSION = ((0) + (250)), CURLOPT_PROXY_TLSAUTH_USERNAME = ((10000) + (251)), CURLOPT_PROXY_TLSAUTH_PASSWORD = ((10000) + (252)), CURLOPT_PROXY_TLSAUTH_TYPE = ((10000) + (253)), CURLOPT_PROXY_SSLCERT = ((10000) + (254)), CURLOPT_PROXY_SSLCERTTYPE = ((10000) + (255)), CURLOPT_PROXY_SSLKEY = ((10000) + (256)), CURLOPT_PROXY_SSLKEYTYPE = ((10000) + (257)), CURLOPT_PROXY_KEYPASSWD = ((10000) + (258)), CURLOPT_PROXY_SSL_CIPHER_LIST = ((10000) + (259)), CURLOPT_PROXY_CRLFILE = ((10000) + (260)), CURLOPT_PROXY_SSL_OPTIONS = ((0) + (261)), CURLOPT_PRE_PROXY = ((10000) + (262)), CURLOPT_PROXY_PINNEDPUBLICKEY = ((10000) + (263)), CURLOPT_ABSTRACT_UNIX_SOCKET = ((10000) + (264)), CURLOPT_SUPPRESS_CONNECT_HEADERS = ((0) + (265)), CURLOPT_REQUEST_TARGET = ((10000) + (266)), CURLOPT_SOCKS5_AUTH = ((0) + (267)), CURLOPT_SSH_COMPRESSION = ((0) + (268)), CURLOPT_MIMEPOST = ((10000) + (269)), CURLOPT_TIMEVALUE_LARGE = ((30000) + (270)), CURLOPT_HAPPY_EYEBALLS_TIMEOUT_MS = ((0) + (271)), CURLOPT_RESOLVER_START_FUNCTION = ((20000) + (272)), CURLOPT_RESOLVER_START_DATA = ((10000) + (273)), CURLOPT_HAPROXYPROTOCOL = ((0) + (274)), CURLOPT_DNS_SHUFFLE_ADDRESSES = ((0) + (275)), CURLOPT_TLS13_CIPHERS = ((10000) + (276)), CURLOPT_PROXY_TLS13_CIPHERS = ((10000) + (277)), CURLOPT_DISALLOW_USERNAME_IN_URL = ((0) + (278)), CURLOPT_DOH_URL = ((10000) + (279)), CURLOPT_UPLOAD_BUFFERSIZE = ((0) + (280)), CURLOPT_UPKEEP_INTERVAL_MS = ((0) + (281)), CURLOPT_CURLU = ((10000) + (282)), CURLOPT_TRAILERFUNCTION = ((20000) + (283)), CURLOPT_TRAILERDATA = ((10000) + (284)), CURLOPT_HTTP09_ALLOWED = ((0) + (285)), CURLOPT_ALTSVC_CTRL = ((0) + (286)), CURLOPT_ALTSVC = ((10000) + (287)), CURLOPT_MAXAGE_CONN = ((0) + (288)), CURLOPT_SASL_AUTHZID = ((10000) + (289)), CURLOPT_MAIL_RCPT_ALLOWFAILS = ((0) + (290)), CURLOPT_SSLCERT_BLOB = ((40000) + (291)), CURLOPT_SSLKEY_BLOB = ((40000) + (292)), CURLOPT_PROXY_SSLCERT_BLOB = ((40000) + (293)), CURLOPT_PROXY_SSLKEY_BLOB = ((40000) + (294)), CURLOPT_ISSUERCERT_BLOB = ((40000) + (295)), CURLOPT_PROXY_ISSUERCERT = ((10000) + (296)), CURLOPT_PROXY_ISSUERCERT_BLOB = ((40000) + (297)), CURLOPT_SSL_EC_CURVES = ((10000) + (298)), CURLOPT_HSTS_CTRL = ((0) + (299)), CURLOPT_HSTS = ((10000) + (300)), CURLOPT_HSTSREADFUNCTION = ((20000) + (301)), CURLOPT_HSTSREADDATA = ((10000) + (302)), CURLOPT_HSTSWRITEFUNCTION = ((20000) + (303)), CURLOPT_HSTSWRITEDATA = ((10000) + (304)), CURLOPT_AWS_SIGV4 = ((10000) + (305)), CURLOPT_DOH_SSL_VERIFYPEER = ((0) + (306)), CURLOPT_DOH_SSL_VERIFYHOST = ((0) + (307)), CURLOPT_DOH_SSL_VERIFYSTATUS = ((0) + (308)), CURLOPT_CAINFO_BLOB = ((40000) + (309)), CURLOPT_PROXY_CAINFO_BLOB = ((40000) + (310)), CURLOPT_SSH_HOST_PUBLIC_KEY_SHA256 = ((10000) + (311)), CURLOPT_PREREQFUNCTION = ((20000) + (312)), CURLOPT_PREREQDATA = ((10000) + (313)), CURLOPT_MAXLIFETIME_CONN = ((0) + (314)), CURLOPT_MIME_OPTIONS = ((0) + (315)), CURLOPT_SSH_HOSTKEYFUNCTION = ((20000) + (316)), CURLOPT_SSH_HOSTKEYDATA = ((10000) + (317)), CURLOPT_PROTOCOLS_STR = ((10000) + (318)), CURLOPT_REDIR_PROTOCOLS_STR = ((10000) + (319)), CURLOPT_WS_OPTIONS = ((0) + (320)), CURLOPT_CA_CACHE_TIMEOUT = ((0) + (321)), CURLOPT_QUICK_EXIT = ((0) + (322)), CURLOPT_HAPROXY_CLIENT_IP = ((10000) + (323)), CURLOPT_SERVER_RESPONSE_TIMEOUT_MS = ((0) + (324)), CURLOPT_ECH = ((10000) + (325)), CURLOPT_TCP_KEEPCNT = ((0) + (326)), CURLOPT_UPLOAD_FLAGS = ((0) + (327)), CURLOPT_SSL_SIGNATURE_ALGORITHMS = ((10000) + (328)), CURLOPT_HTTPSIG_ALGORITHM = ((0) + (329)), CURLOPT_HTTPSIG_KEY = ((10000) + (330)), CURLOPT_HTTPSIG_KEYID = ((10000) + (331)), CURLOPT_HTTPSIG_HEADERS = ((10000) + (332)), CURLOPT_LASTENTRY } CURLoption;

c_typedef enum { CURLOT_LONG, CURLOT_VALUES, CURLOT_OFF_T, CURLOT_OBJECT, CURLOT_STRING, CURLOT_SLIST, CURLOT_CBPTR, CURLOT_BLOB, CURLOT_FUNCTION } curl_easytype;

c_struct curl_easyoption {
  const char * name;
  CURLoption id;
  curl_easytype type;
  unsigned int flags;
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

c_global extern const struct curl_easyoption Curl_easyopts[];

c_global const struct curl_easyoption Curl_easyopts[328] = {
  { "ABSTRACT_UNIX_SOCKET", CURLOPT_ABSTRACT_UNIX_SOCKET, CURLOT_STRING, 0 }, { "ACCEPTTIMEOUT_MS", CURLOPT_ACCEPTTIMEOUT_MS, CURLOT_LONG, 0 }, { "ACCEPT_ENCODING", CURLOPT_ACCEPT_ENCODING, CURLOT_STRING, 0 }, { "ADDRESS_SCOPE", CURLOPT_ADDRESS_SCOPE, CURLOT_LONG, 0 }, { "ALTSVC", CURLOPT_ALTSVC, CURLOT_STRING, 0 }, { "ALTSVC_CTRL", CURLOPT_ALTSVC_CTRL, CURLOT_LONG, 0 }, { "APPEND", CURLOPT_APPEND, CURLOT_LONG, 0 }, { "AUTOREFERER", CURLOPT_AUTOREFERER, CURLOT_LONG, 0 },
  { "AWS_SIGV4", CURLOPT_AWS_SIGV4, CURLOT_STRING, 0 }, { "BUFFERSIZE", CURLOPT_BUFFERSIZE, CURLOT_LONG, 0 }, { "CAINFO", CURLOPT_CAINFO, CURLOT_STRING, 0 }, { "CAINFO_BLOB", CURLOPT_CAINFO_BLOB, CURLOT_BLOB, 0 }, { "CAPATH", CURLOPT_CAPATH, CURLOT_STRING, 0 }, { "CA_CACHE_TIMEOUT", CURLOPT_CA_CACHE_TIMEOUT, CURLOT_LONG, 0 }, { "CERTINFO", CURLOPT_CERTINFO, CURLOT_LONG, 0 }, { "CHUNK_BGN_FUNCTION", CURLOPT_CHUNK_BGN_FUNCTION, CURLOT_FUNCTION, 0 },
  { "CHUNK_DATA", CURLOPT_CHUNK_DATA, CURLOT_CBPTR, 0 }, { "CHUNK_END_FUNCTION", CURLOPT_CHUNK_END_FUNCTION, CURLOT_FUNCTION, 0 }, { "CLOSESOCKETDATA", CURLOPT_CLOSESOCKETDATA, CURLOT_CBPTR, 0 }, { "CLOSESOCKETFUNCTION", CURLOPT_CLOSESOCKETFUNCTION, CURLOT_FUNCTION, 0 }, { "CONNECTTIMEOUT", CURLOPT_CONNECTTIMEOUT, CURLOT_LONG, 0 }, { "CONNECTTIMEOUT_MS", CURLOPT_CONNECTTIMEOUT_MS, CURLOT_LONG, 0 }, { "CONNECT_ONLY", CURLOPT_CONNECT_ONLY, CURLOT_LONG, 0 }, { "CONNECT_TO", CURLOPT_CONNECT_TO, CURLOT_SLIST, 0 },
  { "CONV_FROM_NETWORK_FUNCTION", CURLOPT_CONV_FROM_NETWORK_FUNCTION, CURLOT_FUNCTION, 0 }, { "CONV_FROM_UTF8_FUNCTION", CURLOPT_CONV_FROM_UTF8_FUNCTION, CURLOT_FUNCTION, 0 }, { "CONV_TO_NETWORK_FUNCTION", CURLOPT_CONV_TO_NETWORK_FUNCTION, CURLOT_FUNCTION, 0 }, { "COOKIE", CURLOPT_COOKIE, CURLOT_STRING, 0 }, { "COOKIEFILE", CURLOPT_COOKIEFILE, CURLOT_STRING, 0 }, { "COOKIEJAR", CURLOPT_COOKIEJAR, CURLOT_STRING, 0 }, { "COOKIELIST", CURLOPT_COOKIELIST, CURLOT_STRING, 0 }, { "COOKIESESSION", CURLOPT_COOKIESESSION, CURLOT_LONG, 0 },
  { "COPYPOSTFIELDS", CURLOPT_COPYPOSTFIELDS, CURLOT_OBJECT, 0 }, { "CRLF", CURLOPT_CRLF, CURLOT_LONG, 0 }, { "CRLFILE", CURLOPT_CRLFILE, CURLOT_STRING, 0 }, { "CURLU", CURLOPT_CURLU, CURLOT_OBJECT, 0 }, { "CUSTOMREQUEST", CURLOPT_CUSTOMREQUEST, CURLOT_STRING, 0 }, { "DEBUGDATA", CURLOPT_DEBUGDATA, CURLOT_CBPTR, 0 }, { "DEBUGFUNCTION", CURLOPT_DEBUGFUNCTION, CURLOT_FUNCTION, 0 }, { "DEFAULT_PROTOCOL", CURLOPT_DEFAULT_PROTOCOL, CURLOT_STRING, 0 },
  { "DIRLISTONLY", CURLOPT_DIRLISTONLY, CURLOT_LONG, 0 }, { "DISALLOW_USERNAME_IN_URL", CURLOPT_DISALLOW_USERNAME_IN_URL, CURLOT_LONG, 0 }, { "DNS_CACHE_TIMEOUT", CURLOPT_DNS_CACHE_TIMEOUT, CURLOT_LONG, 0 }, { "DNS_INTERFACE", CURLOPT_DNS_INTERFACE, CURLOT_STRING, 0 }, { "DNS_LOCAL_IP4", CURLOPT_DNS_LOCAL_IP4, CURLOT_STRING, 0 }, { "DNS_LOCAL_IP6", CURLOPT_DNS_LOCAL_IP6, CURLOT_STRING, 0 }, { "DNS_SERVERS", CURLOPT_DNS_SERVERS, CURLOT_STRING, 0 }, { "DNS_SHUFFLE_ADDRESSES", CURLOPT_DNS_SHUFFLE_ADDRESSES, CURLOT_LONG, 0 },
  { "DNS_USE_GLOBAL_CACHE", CURLOPT_DNS_USE_GLOBAL_CACHE, CURLOT_LONG, 0 }, { "DOH_SSL_VERIFYHOST", CURLOPT_DOH_SSL_VERIFYHOST, CURLOT_LONG, 0 }, { "DOH_SSL_VERIFYPEER", CURLOPT_DOH_SSL_VERIFYPEER, CURLOT_LONG, 0 }, { "DOH_SSL_VERIFYSTATUS", CURLOPT_DOH_SSL_VERIFYSTATUS, CURLOT_LONG, 0 }, { "DOH_URL", CURLOPT_DOH_URL, CURLOT_STRING, 0 }, { "ECH", CURLOPT_ECH, CURLOT_STRING, 0 }, { "EGDSOCKET", CURLOPT_EGDSOCKET, CURLOT_STRING, 0 }, { "ENCODING", CURLOPT_ACCEPT_ENCODING, CURLOT_STRING, (1 << 0) },
  { "ERRORBUFFER", CURLOPT_ERRORBUFFER, CURLOT_OBJECT, 0 }, { "EXPECT_100_TIMEOUT_MS", CURLOPT_EXPECT_100_TIMEOUT_MS, CURLOT_LONG, 0 }, { "FAILONERROR", CURLOPT_FAILONERROR, CURLOT_LONG, 0 }, { "FILE", CURLOPT_WRITEDATA, CURLOT_CBPTR, (1 << 0) }, { "FILETIME", CURLOPT_FILETIME, CURLOT_LONG, 0 }, { "FNMATCH_DATA", CURLOPT_FNMATCH_DATA, CURLOT_CBPTR, 0 }, { "FNMATCH_FUNCTION", CURLOPT_FNMATCH_FUNCTION, CURLOT_FUNCTION, 0 }, { "FOLLOWLOCATION", CURLOPT_FOLLOWLOCATION, CURLOT_LONG, 0 },
  { "FORBID_REUSE", CURLOPT_FORBID_REUSE, CURLOT_LONG, 0 }, { "FRESH_CONNECT", CURLOPT_FRESH_CONNECT, CURLOT_LONG, 0 }, { "FTPAPPEND", CURLOPT_APPEND, CURLOT_LONG, (1 << 0) }, { "FTPLISTONLY", CURLOPT_DIRLISTONLY, CURLOT_LONG, (1 << 0) }, { "FTPPORT", CURLOPT_FTPPORT, CURLOT_STRING, 0 }, { "FTPSSLAUTH", CURLOPT_FTPSSLAUTH, CURLOT_VALUES, 0 }, { "FTP_ACCOUNT", CURLOPT_FTP_ACCOUNT, CURLOT_STRING, 0 }, { "FTP_ALTERNATIVE_TO_USER", CURLOPT_FTP_ALTERNATIVE_TO_USER, CURLOT_STRING, 0 },
  { "FTP_CREATE_MISSING_DIRS", CURLOPT_FTP_CREATE_MISSING_DIRS, CURLOT_LONG, 0 }, { "FTP_FILEMETHOD", CURLOPT_FTP_FILEMETHOD, CURLOT_VALUES, 0 }, { "FTP_RESPONSE_TIMEOUT", CURLOPT_SERVER_RESPONSE_TIMEOUT, CURLOT_LONG, (1 << 0) }, { "FTP_SKIP_PASV_IP", CURLOPT_FTP_SKIP_PASV_IP, CURLOT_LONG, 0 }, { "FTP_SSL", CURLOPT_USE_SSL, CURLOT_VALUES, (1 << 0) }, { "FTP_SSL_CCC", CURLOPT_FTP_SSL_CCC, CURLOT_LONG, 0 }, { "FTP_USE_EPRT", CURLOPT_FTP_USE_EPRT, CURLOT_LONG, 0 }, { "FTP_USE_EPSV", CURLOPT_FTP_USE_EPSV, CURLOT_LONG, 0 },
  { "FTP_USE_PRET", CURLOPT_FTP_USE_PRET, CURLOT_LONG, 0 }, { "GSSAPI_DELEGATION", CURLOPT_GSSAPI_DELEGATION, CURLOT_VALUES, 0 }, { "HAPPY_EYEBALLS_TIMEOUT_MS", CURLOPT_HAPPY_EYEBALLS_TIMEOUT_MS, CURLOT_LONG, 0 }, { "HAPROXYPROTOCOL", CURLOPT_HAPROXYPROTOCOL, CURLOT_LONG, 0 }, { "HAPROXY_CLIENT_IP", CURLOPT_HAPROXY_CLIENT_IP, CURLOT_STRING, 0 }, { "HEADER", CURLOPT_HEADER, CURLOT_LONG, 0 }, { "HEADERDATA", CURLOPT_HEADERDATA, CURLOT_CBPTR, 0 }, { "HEADERFUNCTION", CURLOPT_HEADERFUNCTION, CURLOT_FUNCTION, 0 },
  { "HEADEROPT", CURLOPT_HEADEROPT, CURLOT_VALUES, 0 }, { "HSTS", CURLOPT_HSTS, CURLOT_STRING, 0 }, { "HSTSREADDATA", CURLOPT_HSTSREADDATA, CURLOT_CBPTR, 0 }, { "HSTSREADFUNCTION", CURLOPT_HSTSREADFUNCTION, CURLOT_FUNCTION, 0 }, { "HSTSWRITEDATA", CURLOPT_HSTSWRITEDATA, CURLOT_CBPTR, 0 }, { "HSTSWRITEFUNCTION", CURLOPT_HSTSWRITEFUNCTION, CURLOT_FUNCTION, 0 }, { "HSTS_CTRL", CURLOPT_HSTS_CTRL, CURLOT_LONG, 0 }, { "HTTP09_ALLOWED", CURLOPT_HTTP09_ALLOWED, CURLOT_LONG, 0 },
  { "HTTP200ALIASES", CURLOPT_HTTP200ALIASES, CURLOT_SLIST, 0 }, { "HTTPAUTH", CURLOPT_HTTPAUTH, CURLOT_VALUES, 0 }, { "HTTPGET", CURLOPT_HTTPGET, CURLOT_LONG, 0 }, { "HTTPHEADER", CURLOPT_HTTPHEADER, CURLOT_SLIST, 0 }, { "HTTPPOST", CURLOPT_HTTPPOST, CURLOT_OBJECT, 0 }, { "HTTPPROXYTUNNEL", CURLOPT_HTTPPROXYTUNNEL, CURLOT_LONG, 0 }, { "HTTPSIG_ALGORITHM", CURLOPT_HTTPSIG_ALGORITHM, CURLOT_VALUES, 0 }, { "HTTPSIG_HEADERS", CURLOPT_HTTPSIG_HEADERS, CURLOT_STRING, 0 },
  { "HTTPSIG_KEY", CURLOPT_HTTPSIG_KEY, CURLOT_STRING, 0 }, { "HTTPSIG_KEYID", CURLOPT_HTTPSIG_KEYID, CURLOT_STRING, 0 }, { "HTTP_CONTENT_DECODING", CURLOPT_HTTP_CONTENT_DECODING, CURLOT_LONG, 0 }, { "HTTP_TRANSFER_DECODING", CURLOPT_HTTP_TRANSFER_DECODING, CURLOT_LONG, 0 }, { "HTTP_VERSION", CURLOPT_HTTP_VERSION, CURLOT_VALUES, 0 }, { "IGNORE_CONTENT_LENGTH", CURLOPT_IGNORE_CONTENT_LENGTH, CURLOT_LONG, 0 }, { "INFILE", CURLOPT_READDATA, CURLOT_CBPTR, (1 << 0) }, { "INFILESIZE", CURLOPT_INFILESIZE, CURLOT_LONG, 0 },
  { "INFILESIZE_LARGE", CURLOPT_INFILESIZE_LARGE, CURLOT_OFF_T, 0 }, { "INTERFACE", CURLOPT_INTERFACE, CURLOT_STRING, 0 }, { "INTERLEAVEDATA", CURLOPT_INTERLEAVEDATA, CURLOT_CBPTR, 0 }, { "INTERLEAVEFUNCTION", CURLOPT_INTERLEAVEFUNCTION, CURLOT_FUNCTION, 0 }, { "IOCTLDATA", CURLOPT_IOCTLDATA, CURLOT_CBPTR, 0 }, { "IOCTLFUNCTION", CURLOPT_IOCTLFUNCTION, CURLOT_FUNCTION, 0 }, { "IPRESOLVE", CURLOPT_IPRESOLVE, CURLOT_VALUES, 0 }, { "ISSUERCERT", CURLOPT_ISSUERCERT, CURLOT_STRING, 0 },
  { "ISSUERCERT_BLOB", CURLOPT_ISSUERCERT_BLOB, CURLOT_BLOB, 0 }, { "KEEP_SENDING_ON_ERROR", CURLOPT_KEEP_SENDING_ON_ERROR, CURLOT_LONG, 0 }, { "KEYPASSWD", CURLOPT_KEYPASSWD, CURLOT_STRING, 0 }, { "KRB4LEVEL", CURLOPT_KRBLEVEL, CURLOT_STRING, (1 << 0) }, { "KRBLEVEL", CURLOPT_KRBLEVEL, CURLOT_STRING, 0 }, { "LOCALPORT", CURLOPT_LOCALPORT, CURLOT_LONG, 0 }, { "LOCALPORTRANGE", CURLOPT_LOCALPORTRANGE, CURLOT_LONG, 0 }, { "LOGIN_OPTIONS", CURLOPT_LOGIN_OPTIONS, CURLOT_STRING, 0 },
  { "LOW_SPEED_LIMIT", CURLOPT_LOW_SPEED_LIMIT, CURLOT_LONG, 0 }, { "LOW_SPEED_TIME", CURLOPT_LOW_SPEED_TIME, CURLOT_LONG, 0 }, { "MAIL_AUTH", CURLOPT_MAIL_AUTH, CURLOT_STRING, 0 }, { "MAIL_FROM", CURLOPT_MAIL_FROM, CURLOT_STRING, 0 }, { "MAIL_RCPT", CURLOPT_MAIL_RCPT, CURLOT_SLIST, 0 }, { "MAIL_RCPT_ALLLOWFAILS", CURLOPT_MAIL_RCPT_ALLOWFAILS, CURLOT_LONG, (1 << 0) }, { "MAIL_RCPT_ALLOWFAILS", CURLOPT_MAIL_RCPT_ALLOWFAILS, CURLOT_LONG, 0 }, { "MAXAGE_CONN", CURLOPT_MAXAGE_CONN, CURLOT_LONG, 0 },
  { "MAXCONNECTS", CURLOPT_MAXCONNECTS, CURLOT_LONG, 0 }, { "MAXFILESIZE", CURLOPT_MAXFILESIZE, CURLOT_LONG, 0 }, { "MAXFILESIZE_LARGE", CURLOPT_MAXFILESIZE_LARGE, CURLOT_OFF_T, 0 }, { "MAXLIFETIME_CONN", CURLOPT_MAXLIFETIME_CONN, CURLOT_LONG, 0 }, { "MAXREDIRS", CURLOPT_MAXREDIRS, CURLOT_LONG, 0 }, { "MAX_RECV_SPEED_LARGE", CURLOPT_MAX_RECV_SPEED_LARGE, CURLOT_OFF_T, 0 }, { "MAX_SEND_SPEED_LARGE", CURLOPT_MAX_SEND_SPEED_LARGE, CURLOT_OFF_T, 0 }, { "MIMEPOST", CURLOPT_MIMEPOST, CURLOT_OBJECT, 0 },
  { "MIME_OPTIONS", CURLOPT_MIME_OPTIONS, CURLOT_LONG, 0 }, { "NETRC", CURLOPT_NETRC, CURLOT_VALUES, 0 }, { "NETRC_FILE", CURLOPT_NETRC_FILE, CURLOT_STRING, 0 }, { "NEW_DIRECTORY_PERMS", CURLOPT_NEW_DIRECTORY_PERMS, CURLOT_LONG, 0 }, { "NEW_FILE_PERMS", CURLOPT_NEW_FILE_PERMS, CURLOT_LONG, 0 }, { "NOBODY", CURLOPT_NOBODY, CURLOT_LONG, 0 }, { "NOPROGRESS", CURLOPT_NOPROGRESS, CURLOT_LONG, 0 }, { "NOPROXY", CURLOPT_NOPROXY, CURLOT_STRING, 0 },
  { "NOSIGNAL", CURLOPT_NOSIGNAL, CURLOT_LONG, 0 }, { "OPENSOCKETDATA", CURLOPT_OPENSOCKETDATA, CURLOT_CBPTR, 0 }, { "OPENSOCKETFUNCTION", CURLOPT_OPENSOCKETFUNCTION, CURLOT_FUNCTION, 0 }, { "PASSWORD", CURLOPT_PASSWORD, CURLOT_STRING, 0 }, { "PATH_AS_IS", CURLOPT_PATH_AS_IS, CURLOT_LONG, 0 }, { "PINNEDPUBLICKEY", CURLOPT_PINNEDPUBLICKEY, CURLOT_STRING, 0 }, { "PIPEWAIT", CURLOPT_PIPEWAIT, CURLOT_LONG, 0 }, { "PORT", CURLOPT_PORT, CURLOT_LONG, 0 },
  { "POST", CURLOPT_POST, CURLOT_LONG, 0 }, { "POST301", CURLOPT_POSTREDIR, CURLOT_VALUES, (1 << 0) }, { "POSTFIELDS", CURLOPT_POSTFIELDS, CURLOT_OBJECT, 0 }, { "POSTFIELDSIZE", CURLOPT_POSTFIELDSIZE, CURLOT_LONG, 0 }, { "POSTFIELDSIZE_LARGE", CURLOPT_POSTFIELDSIZE_LARGE, CURLOT_OFF_T, 0 }, { "POSTQUOTE", CURLOPT_POSTQUOTE, CURLOT_SLIST, 0 }, { "POSTREDIR", CURLOPT_POSTREDIR, CURLOT_VALUES, 0 }, { "PREQUOTE", CURLOPT_PREQUOTE, CURLOT_SLIST, 0 },
  { "PREREQDATA", CURLOPT_PREREQDATA, CURLOT_CBPTR, 0 }, { "PREREQFUNCTION", CURLOPT_PREREQFUNCTION, CURLOT_FUNCTION, 0 }, { "PRE_PROXY", CURLOPT_PRE_PROXY, CURLOT_STRING, 0 }, { "PRIVATE", CURLOPT_PRIVATE, CURLOT_OBJECT, 0 }, { "PROGRESSDATA", CURLOPT_XFERINFODATA, CURLOT_CBPTR, (1 << 0) }, { "PROGRESSFUNCTION", CURLOPT_PROGRESSFUNCTION, CURLOT_FUNCTION, 0 }, { "PROTOCOLS", CURLOPT_PROTOCOLS, CURLOT_LONG, 0 }, { "PROTOCOLS_STR", CURLOPT_PROTOCOLS_STR, CURLOT_STRING, 0 },
  { "PROXY", CURLOPT_PROXY, CURLOT_STRING, 0 }, { "PROXYAUTH", CURLOPT_PROXYAUTH, CURLOT_VALUES, 0 }, { "PROXYHEADER", CURLOPT_PROXYHEADER, CURLOT_SLIST, 0 }, { "PROXYPASSWORD", CURLOPT_PROXYPASSWORD, CURLOT_STRING, 0 }, { "PROXYPORT", CURLOPT_PROXYPORT, CURLOT_LONG, 0 }, { "PROXYTYPE", CURLOPT_PROXYTYPE, CURLOT_VALUES, 0 }, { "PROXYUSERNAME", CURLOPT_PROXYUSERNAME, CURLOT_STRING, 0 }, { "PROXYUSERPWD", CURLOPT_PROXYUSERPWD, CURLOT_STRING, 0 },
  { "PROXY_CAINFO", CURLOPT_PROXY_CAINFO, CURLOT_STRING, 0 }, { "PROXY_CAINFO_BLOB", CURLOPT_PROXY_CAINFO_BLOB, CURLOT_BLOB, 0 }, { "PROXY_CAPATH", CURLOPT_PROXY_CAPATH, CURLOT_STRING, 0 }, { "PROXY_CRLFILE", CURLOPT_PROXY_CRLFILE, CURLOT_STRING, 0 }, { "PROXY_ISSUERCERT", CURLOPT_PROXY_ISSUERCERT, CURLOT_STRING, 0 }, { "PROXY_ISSUERCERT_BLOB", CURLOPT_PROXY_ISSUERCERT_BLOB, CURLOT_BLOB, 0 }, { "PROXY_KEYPASSWD", CURLOPT_PROXY_KEYPASSWD, CURLOT_STRING, 0 }, { "PROXY_PINNEDPUBLICKEY", CURLOPT_PROXY_PINNEDPUBLICKEY, CURLOT_STRING, 0 },
  { "PROXY_SERVICE_NAME", CURLOPT_PROXY_SERVICE_NAME, CURLOT_STRING, 0 }, { "PROXY_SSLCERT", CURLOPT_PROXY_SSLCERT, CURLOT_STRING, 0 }, { "PROXY_SSLCERTTYPE", CURLOPT_PROXY_SSLCERTTYPE, CURLOT_STRING, 0 }, { "PROXY_SSLCERT_BLOB", CURLOPT_PROXY_SSLCERT_BLOB, CURLOT_BLOB, 0 }, { "PROXY_SSLKEY", CURLOPT_PROXY_SSLKEY, CURLOT_STRING, 0 }, { "PROXY_SSLKEYTYPE", CURLOPT_PROXY_SSLKEYTYPE, CURLOT_STRING, 0 }, { "PROXY_SSLKEY_BLOB", CURLOPT_PROXY_SSLKEY_BLOB, CURLOT_BLOB, 0 }, { "PROXY_SSLVERSION", CURLOPT_PROXY_SSLVERSION, CURLOT_VALUES, 0 },
  { "PROXY_SSL_CIPHER_LIST", CURLOPT_PROXY_SSL_CIPHER_LIST, CURLOT_STRING, 0 }, { "PROXY_SSL_OPTIONS", CURLOPT_PROXY_SSL_OPTIONS, CURLOT_LONG, 0 }, { "PROXY_SSL_VERIFYHOST", CURLOPT_PROXY_SSL_VERIFYHOST, CURLOT_LONG, 0 }, { "PROXY_SSL_VERIFYPEER", CURLOPT_PROXY_SSL_VERIFYPEER, CURLOT_LONG, 0 }, { "PROXY_TLS13_CIPHERS", CURLOPT_PROXY_TLS13_CIPHERS, CURLOT_STRING, 0 }, { "PROXY_TLSAUTH_PASSWORD", CURLOPT_PROXY_TLSAUTH_PASSWORD, CURLOT_STRING, 0 }, { "PROXY_TLSAUTH_TYPE", CURLOPT_PROXY_TLSAUTH_TYPE, CURLOT_STRING, 0 }, { "PROXY_TLSAUTH_USERNAME", CURLOPT_PROXY_TLSAUTH_USERNAME, CURLOT_STRING, 0 },
  { "PROXY_TRANSFER_MODE", CURLOPT_PROXY_TRANSFER_MODE, CURLOT_LONG, 0 }, { "PUT", CURLOPT_PUT, CURLOT_LONG, 0 }, { "QUICK_EXIT", CURLOPT_QUICK_EXIT, CURLOT_LONG, 0 }, { "QUOTE", CURLOPT_QUOTE, CURLOT_SLIST, 0 }, { "RANDOM_FILE", CURLOPT_RANDOM_FILE, CURLOT_STRING, 0 }, { "RANGE", CURLOPT_RANGE, CURLOT_STRING, 0 }, { "READDATA", CURLOPT_READDATA, CURLOT_CBPTR, 0 }, { "READFUNCTION", CURLOPT_READFUNCTION, CURLOT_FUNCTION, 0 },
  { "REDIR_PROTOCOLS", CURLOPT_REDIR_PROTOCOLS, CURLOT_LONG, 0 }, { "REDIR_PROTOCOLS_STR", CURLOPT_REDIR_PROTOCOLS_STR, CURLOT_STRING, 0 }, { "REFERER", CURLOPT_REFERER, CURLOT_STRING, 0 }, { "REQUEST_TARGET", CURLOPT_REQUEST_TARGET, CURLOT_STRING, 0 }, { "RESOLVE", CURLOPT_RESOLVE, CURLOT_SLIST, 0 }, { "RESOLVER_START_DATA", CURLOPT_RESOLVER_START_DATA, CURLOT_CBPTR, 0 }, { "RESOLVER_START_FUNCTION", CURLOPT_RESOLVER_START_FUNCTION, CURLOT_FUNCTION, 0 }, { "RESUME_FROM", CURLOPT_RESUME_FROM, CURLOT_LONG, 0 },
  { "RESUME_FROM_LARGE", CURLOPT_RESUME_FROM_LARGE, CURLOT_OFF_T, 0 }, { "RTSPHEADER", CURLOPT_HTTPHEADER, CURLOT_SLIST, (1 << 0) }, { "RTSP_CLIENT_CSEQ", CURLOPT_RTSP_CLIENT_CSEQ, CURLOT_LONG, 0 }, { "RTSP_REQUEST", CURLOPT_RTSP_REQUEST, CURLOT_VALUES, 0 }, { "RTSP_SERVER_CSEQ", CURLOPT_RTSP_SERVER_CSEQ, CURLOT_LONG, 0 }, { "RTSP_SESSION_ID", CURLOPT_RTSP_SESSION_ID, CURLOT_STRING, 0 }, { "RTSP_STREAM_URI", CURLOPT_RTSP_STREAM_URI, CURLOT_STRING, 0 }, { "RTSP_TRANSPORT", CURLOPT_RTSP_TRANSPORT, CURLOT_STRING, 0 },
  { "SASL_AUTHZID", CURLOPT_SASL_AUTHZID, CURLOT_STRING, 0 }, { "SASL_IR", CURLOPT_SASL_IR, CURLOT_LONG, 0 }, { "SEEKDATA", CURLOPT_SEEKDATA, CURLOT_CBPTR, 0 }, { "SEEKFUNCTION", CURLOPT_SEEKFUNCTION, CURLOT_FUNCTION, 0 }, { "SERVER_RESPONSE_TIMEOUT", CURLOPT_SERVER_RESPONSE_TIMEOUT, CURLOT_LONG, 0 }, { "SERVER_RESPONSE_TIMEOUT_MS", CURLOPT_SERVER_RESPONSE_TIMEOUT_MS, CURLOT_LONG, 0 }, { "SERVICE_NAME", CURLOPT_SERVICE_NAME, CURLOT_STRING, 0 }, { "SHARE", CURLOPT_SHARE, CURLOT_OBJECT, 0 },
  { "SOCKOPTDATA", CURLOPT_SOCKOPTDATA, CURLOT_CBPTR, 0 }, { "SOCKOPTFUNCTION", CURLOPT_SOCKOPTFUNCTION, CURLOT_FUNCTION, 0 }, { "SOCKS5_AUTH", CURLOPT_SOCKS5_AUTH, CURLOT_LONG, 0 }, { "SOCKS5_GSSAPI_NEC", CURLOPT_SOCKS5_GSSAPI_NEC, CURLOT_LONG, 0 }, { "SOCKS5_GSSAPI_SERVICE", CURLOPT_SOCKS5_GSSAPI_SERVICE, CURLOT_STRING, 0 }, { "SSH_AUTH_TYPES", CURLOPT_SSH_AUTH_TYPES, CURLOT_VALUES, 0 }, { "SSH_COMPRESSION", CURLOPT_SSH_COMPRESSION, CURLOT_LONG, 0 }, { "SSH_HOSTKEYDATA", CURLOPT_SSH_HOSTKEYDATA, CURLOT_CBPTR, 0 },
  { "SSH_HOSTKEYFUNCTION", CURLOPT_SSH_HOSTKEYFUNCTION, CURLOT_FUNCTION, 0 }, { "SSH_HOST_PUBLIC_KEY_MD5", CURLOPT_SSH_HOST_PUBLIC_KEY_MD5, CURLOT_STRING, 0 }, { "SSH_HOST_PUBLIC_KEY_SHA256", CURLOPT_SSH_HOST_PUBLIC_KEY_SHA256, CURLOT_STRING, 0 }, { "SSH_KEYDATA", CURLOPT_SSH_KEYDATA, CURLOT_CBPTR, 0 }, { "SSH_KEYFUNCTION", CURLOPT_SSH_KEYFUNCTION, CURLOT_FUNCTION, 0 }, { "SSH_KNOWNHOSTS", CURLOPT_SSH_KNOWNHOSTS, CURLOT_STRING, 0 }, { "SSH_PRIVATE_KEYFILE", CURLOPT_SSH_PRIVATE_KEYFILE, CURLOT_STRING, 0 }, { "SSH_PUBLIC_KEYFILE", CURLOPT_SSH_PUBLIC_KEYFILE, CURLOT_STRING, 0 },
  { "SSLCERT", CURLOPT_SSLCERT, CURLOT_STRING, 0 }, { "SSLCERTPASSWD", CURLOPT_KEYPASSWD, CURLOT_STRING, (1 << 0) }, { "SSLCERTTYPE", CURLOPT_SSLCERTTYPE, CURLOT_STRING, 0 }, { "SSLCERT_BLOB", CURLOPT_SSLCERT_BLOB, CURLOT_BLOB, 0 }, { "SSLENGINE", CURLOPT_SSLENGINE, CURLOT_STRING, 0 }, { "SSLENGINE_DEFAULT", CURLOPT_SSLENGINE_DEFAULT, CURLOT_LONG, 0 }, { "SSLKEY", CURLOPT_SSLKEY, CURLOT_STRING, 0 }, { "SSLKEYPASSWD", CURLOPT_KEYPASSWD, CURLOT_STRING, (1 << 0) },
  { "SSLKEYTYPE", CURLOPT_SSLKEYTYPE, CURLOT_STRING, 0 }, { "SSLKEY_BLOB", CURLOPT_SSLKEY_BLOB, CURLOT_BLOB, 0 }, { "SSLVERSION", CURLOPT_SSLVERSION, CURLOT_VALUES, 0 }, { "SSL_CIPHER_LIST", CURLOPT_SSL_CIPHER_LIST, CURLOT_STRING, 0 }, { "SSL_CTX_DATA", CURLOPT_SSL_CTX_DATA, CURLOT_CBPTR, 0 }, { "SSL_CTX_FUNCTION", CURLOPT_SSL_CTX_FUNCTION, CURLOT_FUNCTION, 0 }, { "SSL_EC_CURVES", CURLOPT_SSL_EC_CURVES, CURLOT_STRING, 0 }, { "SSL_ENABLE_ALPN", CURLOPT_SSL_ENABLE_ALPN, CURLOT_LONG, 0 },
  { "SSL_ENABLE_NPN", CURLOPT_SSL_ENABLE_NPN, CURLOT_LONG, 0 }, { "SSL_FALSESTART", CURLOPT_SSL_FALSESTART, CURLOT_LONG, 0 }, { "SSL_OPTIONS", CURLOPT_SSL_OPTIONS, CURLOT_VALUES, 0 }, { "SSL_SESSIONID_CACHE", CURLOPT_SSL_SESSIONID_CACHE, CURLOT_LONG, 0 }, { "SSL_SIGNATURE_ALGORITHMS", CURLOPT_SSL_SIGNATURE_ALGORITHMS, CURLOT_STRING, 0 }, { "SSL_VERIFYHOST", CURLOPT_SSL_VERIFYHOST, CURLOT_LONG, 0 }, { "SSL_VERIFYPEER", CURLOPT_SSL_VERIFYPEER, CURLOT_LONG, 0 }, { "SSL_VERIFYSTATUS", CURLOPT_SSL_VERIFYSTATUS, CURLOT_LONG, 0 },
  { "STDERR", CURLOPT_STDERR, CURLOT_OBJECT, 0 }, { "STREAM_DEPENDS", CURLOPT_STREAM_DEPENDS, CURLOT_OBJECT, 0 }, { "STREAM_DEPENDS_E", CURLOPT_STREAM_DEPENDS_E, CURLOT_OBJECT, 0 }, { "STREAM_WEIGHT", CURLOPT_STREAM_WEIGHT, CURLOT_LONG, 0 }, { "SUPPRESS_CONNECT_HEADERS", CURLOPT_SUPPRESS_CONNECT_HEADERS, CURLOT_LONG, 0 }, { "TCP_FASTOPEN", CURLOPT_TCP_FASTOPEN, CURLOT_LONG, 0 }, { "TCP_KEEPALIVE", CURLOPT_TCP_KEEPALIVE, CURLOT_LONG, 0 }, { "TCP_KEEPCNT", CURLOPT_TCP_KEEPCNT, CURLOT_LONG, 0 },
  { "TCP_KEEPIDLE", CURLOPT_TCP_KEEPIDLE, CURLOT_LONG, 0 }, { "TCP_KEEPINTVL", CURLOPT_TCP_KEEPINTVL, CURLOT_LONG, 0 }, { "TCP_NODELAY", CURLOPT_TCP_NODELAY, CURLOT_LONG, 0 }, { "TELNETOPTIONS", CURLOPT_TELNETOPTIONS, CURLOT_SLIST, 0 }, { "TFTP_BLKSIZE", CURLOPT_TFTP_BLKSIZE, CURLOT_LONG, 0 }, { "TFTP_NO_OPTIONS", CURLOPT_TFTP_NO_OPTIONS, CURLOT_LONG, 0 }, { "TIMECONDITION", CURLOPT_TIMECONDITION, CURLOT_VALUES, 0 }, { "TIMEOUT", CURLOPT_TIMEOUT, CURLOT_LONG, 0 },
  { "TIMEOUT_MS", CURLOPT_TIMEOUT_MS, CURLOT_LONG, 0 }, { "TIMEVALUE", CURLOPT_TIMEVALUE, CURLOT_LONG, 0 }, { "TIMEVALUE_LARGE", CURLOPT_TIMEVALUE_LARGE, CURLOT_OFF_T, 0 }, { "TLS13_CIPHERS", CURLOPT_TLS13_CIPHERS, CURLOT_STRING, 0 }, { "TLSAUTH_PASSWORD", CURLOPT_TLSAUTH_PASSWORD, CURLOT_STRING, 0 }, { "TLSAUTH_TYPE", CURLOPT_TLSAUTH_TYPE, CURLOT_STRING, 0 }, { "TLSAUTH_USERNAME", CURLOPT_TLSAUTH_USERNAME, CURLOT_STRING, 0 }, { "TRAILERDATA", CURLOPT_TRAILERDATA, CURLOT_CBPTR, 0 },
  { "TRAILERFUNCTION", CURLOPT_TRAILERFUNCTION, CURLOT_FUNCTION, 0 }, { "TRANSFERTEXT", CURLOPT_TRANSFERTEXT, CURLOT_LONG, 0 }, { "TRANSFER_ENCODING", CURLOPT_TRANSFER_ENCODING, CURLOT_LONG, 0 }, { "UNIX_SOCKET_PATH", CURLOPT_UNIX_SOCKET_PATH, CURLOT_STRING, 0 }, { "UNRESTRICTED_AUTH", CURLOPT_UNRESTRICTED_AUTH, CURLOT_LONG, 0 }, { "UPKEEP_INTERVAL_MS", CURLOPT_UPKEEP_INTERVAL_MS, CURLOT_LONG, 0 }, { "UPLOAD", CURLOPT_UPLOAD, CURLOT_LONG, 0 }, { "UPLOAD_BUFFERSIZE", CURLOPT_UPLOAD_BUFFERSIZE, CURLOT_LONG, 0 },
  { "UPLOAD_FLAGS", CURLOPT_UPLOAD_FLAGS, CURLOT_LONG, 0 }, { "URL", CURLOPT_URL, CURLOT_STRING, 0 }, { "USERAGENT", CURLOPT_USERAGENT, CURLOT_STRING, 0 }, { "USERNAME", CURLOPT_USERNAME, CURLOT_STRING, 0 }, { "USERPWD", CURLOPT_USERPWD, CURLOT_STRING, 0 }, { "USE_SSL", CURLOPT_USE_SSL, CURLOT_VALUES, 0 }, { "VERBOSE", CURLOPT_VERBOSE, CURLOT_LONG, 0 }, { "WILDCARDMATCH", CURLOPT_WILDCARDMATCH, CURLOT_LONG, 0 },
  { "WRITEDATA", CURLOPT_WRITEDATA, CURLOT_CBPTR, 0 }, { "WRITEFUNCTION", CURLOPT_WRITEFUNCTION, CURLOT_FUNCTION, 0 }, { "WRITEHEADER", CURLOPT_HEADERDATA, CURLOT_CBPTR, (1 << 0) }, { "WS_OPTIONS", CURLOPT_WS_OPTIONS, CURLOT_LONG, 0 }, { "XFERINFODATA", CURLOPT_XFERINFODATA, CURLOT_CBPTR, 0 }, { "XFERINFOFUNCTION", CURLOPT_XFERINFOFUNCTION, CURLOT_FUNCTION, 0 }, { "XOAUTH2_BEARER", CURLOPT_XOAUTH2_BEARER, CURLOT_STRING, 0 }, { ((void *)0), CURLOPT_LASTENTRY, CURLOT_LONG, 0 }
};

c_tu_end sourceTU

end Curl.Lib.Easyoptions
