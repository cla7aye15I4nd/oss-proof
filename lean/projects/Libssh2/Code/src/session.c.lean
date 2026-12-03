import C99.DSL
import Libssh2.Contract

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace Libssh2.Session

open C99 Machine C99.Spec Libssh2.Spec

abbrev OptSessRd (tags : TypeEnv) (m : Mem) (p : Val) : Prop :=
  OptStructObj tags m "_LIBSSH2_SESSION" p
abbrev OptSessRW (tags : TypeEnv) (owned : BlockSet) (m : Mem) (p : Val) : Prop :=
  OptStructRW tags owned m "_LIBSSH2_SESSION" p
abbrev SessObjRW (tags : TypeEnv) (owned : BlockSet) (m : Mem) (p : Val) : Prop :=
  StructObjRW tags owned m "_LIBSSH2_SESSION" p
abbrev OptSessObjRW (tags : TypeEnv) (owned : BlockSet) (m : Mem) (p : Val) : Prop :=
  OptStructObjRW tags owned m "_LIBSSH2_SESSION" p
abbrev SessBlockDirPost (tags : TypeEnv) (m : Mem) (p : Val) (r : Int32) : Prop :=
  OptFieldVal tags m "_LIBSSH2_SESSION" ["socket_block_directions"] (.int .i32 0) p (.int .i32 r.toBitVec)
abbrev SessGetBlockPost (tags : TypeEnv) (m : Mem) (p : Val) (r : Int32) : Prop :=
  OptFieldVal tags m "_LIBSSH2_SESSION" ["api_block_mode"] (.int .i32 0) p (.int .i32 r.toBitVec)
abbrev SessGetTimeoutPost (tags : TypeEnv) (m : Mem) (p : Val) (r : Int64) : Prop :=
  OptFieldVal tags m "_LIBSSH2_SESSION" ["api_timeout_ms"] (.int .i64 0) p (.int .i64 r.toBitVec)
abbrev SessLastErrnoPost (tags : TypeEnv) (m : Mem) (p : Val) (r : Int32) : Prop :=
  OptFieldVal tags m "_LIBSSH2_SESSION" ["err_code"] (.int .i32 (BitVec.ofInt 32 (-39))) p (.int .i32 r.toBitVec)
abbrev SessGetReadTimeoutPost (tags : TypeEnv) (m : Mem) (p : Val) (r : Int64) : Prop :=
  (p = .null ∧ r = 0) ∨ (p ≠ .null ∧ ∃ v : BitVec 64,
    readPath? tags m p "_LIBSSH2_SESSION" ["packet_read_timeout"] = some (.int .i64 v) ∧
    r.toBitVec = BitVec.ofInt 64 (v.toInt.tdiv 1000000))
abbrev SessBannerPost (tags : TypeEnv) (m : Mem) (p r : Val) : Prop :=
  OptFieldVal tags m "_LIBSSH2_SESSION" ["remote", "banner"] .null p r
abbrev SessSetTimeoutPost (tags : TypeEnv) (m : Mem) (p : Val) (t : Int64) : Prop :=
  p = .null ∨ readPath? tags m p "_LIBSSH2_SESSION" ["api_timeout_ms"] = some (.int .i64 t.toBitVec)
abbrev SessFlagPost (tags : TypeEnv) (m : Mem) (p : Val) (fl val r : Int32) : Prop :=
  (p = .null ∧ r.toInt = -39) ∨
  (p ≠ .null ∧
    ((fl.toInt = 1 ∧ r = 0 ∧ readPath? tags m p "_LIBSSH2_SESSION" ["flag", "sigpipe"] = some (.int .i32 val.toBitVec)) ∨
     (fl.toInt = 2 ∧ r = 0 ∧ readPath? tags m p "_LIBSSH2_SESSION" ["flag", "compress"] = some (.int .i32 val.toBitVec)) ∨
     (fl.toInt = 3 ∧ r = 0 ∧ readPath? tags m p "_LIBSSH2_SESSION" ["flag", "quote_paths"] = some (.int .i32 val.toBitVec)) ∨
     (fl.toInt ≠ 1 ∧ fl.toInt ≠ 2 ∧ fl.toInt ≠ 3 ∧ r.toInt = -34)))
abbrev SessSetBlockIntPost (tags : TypeEnv) (m m' : Mem) (p : Val) (bl r : Int32) : Prop :=
  readPath? tags m p "_LIBSSH2_SESSION" ["api_block_mode"] = some (.int .i32 r.toBitVec) ∧
  readPath? tags m' p "_LIBSSH2_SESSION" ["api_block_mode"] = some (.int .i32 bl.toBitVec)
abbrev SessSetBlockPost (tags : TypeEnv) (m' : Mem) (p : Val) (bl : Int32) : Prop :=
  p = .null ∨ readPath? tags m' p "_LIBSSH2_SESSION" ["api_block_mode"] = some (.int .i32 bl.toBitVec)

c_spec_lib C99.Spec
c_spec_pred opt_sess_rd [tags, m] := Libssh2.Session.OptSessRd
c_spec_pred opt_sess_rw [tags, owned, m] := Libssh2.Session.OptSessRW
c_spec_pred sess_obj_rw [tags, owned, m] := Libssh2.Session.SessObjRW
c_spec_pred opt_sess_obj_rw [tags, owned, m] := Libssh2.Session.OptSessObjRW
c_spec_pred sess_block_dir_post [tags, m'] := Libssh2.Session.SessBlockDirPost
c_spec_pred sess_get_block_post [tags, m'] := Libssh2.Session.SessGetBlockPost
c_spec_pred sess_get_timeout_post [tags, m'] := Libssh2.Session.SessGetTimeoutPost
c_spec_pred sess_last_errno_post [tags, m'] := Libssh2.Session.SessLastErrnoPost
c_spec_pred sess_get_read_timeout_post [tags, m'] := Libssh2.Session.SessGetReadTimeoutPost
c_spec_pred sess_abstract_post [tags, m'] := Libssh2.Spec.OptAbstractPost
c_spec_pred sess_banner_post [tags, m'] := Libssh2.Session.SessBannerPost
c_spec_pred sess_set_timeout_post [tags, m'] := Libssh2.Session.SessSetTimeoutPost
c_spec_pred sess_flag_post [tags, m'] := Libssh2.Session.SessFlagPost
c_spec_pred sess_set_block_int_post [tags, m, m'] := Libssh2.Session.SessSetBlockIntPost
c_spec_pred sess_set_block_post [tags, m'] := Libssh2.Session.SessSetBlockPost

c_tu_begin sourceTU "src/session.c"


c_typedef unsigned long size_t;

c_typedef unsigned char __uint8_t;

c_typedef unsigned int __uint32_t;

c_typedef long __time_t;

c_typedef long __ssize_t;

c_typedef __ssize_t ssize_t;

c_pp "extern void * memcpy(void *restrict, const void *restrict, size_t) __attribute__((nothrow, nonnull(1, 2)));"
c_proto extern void * memcpy(void * __dest, const void * __src, size_t __n);

c_pp "extern void * memset(void *, int, size_t) __attribute__((nothrow, nonnull(1)));"
c_proto extern void * memset(void * __s, int __c, size_t __n);

c_pp "extern int strncmp(const char *, const char *, size_t) __attribute__((nothrow, pure, nonnull(1, 2)));"
c_proto extern int strncmp(const char * __s1, const char * __s2, size_t __n);

c_pp "extern unsigned long strlen(const char *) __attribute__((nothrow, pure, nonnull(1)));"
c_proto extern unsigned long strlen(const char * __s);

c_typedef __time_t time_t;

c_typedef unsigned long nfds_t;

c_struct pollfd {
  int fd;
  short events;
  short revents;
};

c_proto extern int poll(struct pollfd * __fds, nfds_t __nfds, int __timeout);

c_struct iovec {
  void * iov_base;
  size_t iov_len;
};

c_enum {
  MSG_OOB = 1,
  MSG_PEEK = 2,
  MSG_DONTROUTE = 4,
  MSG_CTRUNC = 8,
  MSG_PROXY = 16,
  MSG_TRUNC = 32,
  MSG_DONTWAIT = 64,
  MSG_EOR = 128,
  MSG_WAITALL = 256,
  MSG_FIN = 512,
  MSG_SYN = 1024,
  MSG_CONFIRM = 2048,
  MSG_RST = 4096,
  MSG_ERRQUEUE = 8192,
  MSG_NOSIGNAL = 16384,
  MSG_MORE = 32768,
  MSG_WAITFORONE = 65536,
  MSG_BATCH = 262144,
  MSG_SOCK_DEVMEM = 33554432,
  MSG_ZEROCOPY = 67108864,
  MSG_FASTOPEN = 536870912,
  MSG_CMSG_CLOEXEC = 1073741824
};

c_typedef __uint8_t uint8_t;

c_typedef __uint32_t uint32_t;

c_typedef unsigned long uintptr_t;

c_typedef long long libssh2_int64_t;

c_typedef int libssh2_socket_t;

c_pp "#pragma clang diagnostic push"
c_pp "#pragma clang diagnostic ignored \"-Wreserved-identifier\""
c_struct _LIBSSH2_USERAUTH_KBDINT_PROMPT {
  unsigned char * text;
  size_t length;
  unsigned char echo;
};

c_pp "#pragma clang diagnostic pop"
c_pp "#pragma clang diagnostic push"
c_pp "#pragma clang diagnostic ignored \"-Wreserved-identifier\""
c_typedef struct _LIBSSH2_USERAUTH_KBDINT_PROMPT LIBSSH2_USERAUTH_KBDINT_PROMPT;

c_pp "#pragma clang diagnostic pop"
c_pp "#pragma clang diagnostic push"
c_pp "#pragma clang diagnostic ignored \"-Wreserved-identifier\""
c_struct _LIBSSH2_USERAUTH_KBDINT_RESPONSE {
  char * text;
  unsigned int length;
};

c_pp "#pragma clang diagnostic pop"
c_pp "#pragma clang diagnostic push"
c_pp "#pragma clang diagnostic ignored \"-Wreserved-identifier\""
c_typedef struct _LIBSSH2_USERAUTH_KBDINT_RESPONSE LIBSSH2_USERAUTH_KBDINT_RESPONSE;

c_pp "#pragma clang diagnostic pop"
c_pp "#pragma clang diagnostic push"
c_pp "#pragma clang diagnostic ignored \"-Wreserved-identifier\""
c_fwd struct _LIBSSH2_SESSION;

c_pp "#pragma clang diagnostic pop"
c_pp "#pragma clang diagnostic push"
c_pp "#pragma clang diagnostic ignored \"-Wreserved-identifier\""
c_typedef struct _LIBSSH2_SESSION LIBSSH2_SESSION;

c_pp "#pragma clang diagnostic pop"
c_pp "#pragma clang diagnostic push"
c_pp "#pragma clang diagnostic ignored \"-Wreserved-identifier\""
c_fwd struct _LIBSSH2_CHANNEL;

c_pp "#pragma clang diagnostic pop"
c_pp "#pragma clang diagnostic push"
c_pp "#pragma clang diagnostic ignored \"-Wreserved-identifier\""
c_typedef struct _LIBSSH2_CHANNEL LIBSSH2_CHANNEL;

c_pp "#pragma clang diagnostic pop"
c_pp "#pragma clang diagnostic push"
c_pp "#pragma clang diagnostic ignored \"-Wreserved-identifier\""
c_fwd struct _LIBSSH2_LISTENER;

c_pp "#pragma clang diagnostic pop"
c_pp "#pragma clang diagnostic push"
c_pp "#pragma clang diagnostic ignored \"-Wreserved-identifier\""
c_typedef struct _LIBSSH2_LISTENER LIBSSH2_LISTENER;

c_pp "#pragma clang diagnostic pop"
c_pp "#pragma clang diagnostic push"
c_pp "#pragma clang diagnostic ignored \"-Wreserved-identifier\""
c_struct _LIBSSH2_POLLFD {
  unsigned char type;
  union {
    libssh2_socket_t socket;
    LIBSSH2_CHANNEL * channel;
    LIBSSH2_LISTENER * listener;
  } fd;
  unsigned long events;
  unsigned long revents;
};

c_pp "#pragma clang diagnostic pop"
c_pp "#pragma clang diagnostic push"
c_pp "#pragma clang diagnostic ignored \"-Wreserved-identifier\""
c_typedef struct _LIBSSH2_POLLFD LIBSSH2_POLLFD;

c_pp "#pragma clang diagnostic pop"
c_proto LIBSSH2_SESSION * libssh2_session_init_ex(void * (*my_alloc)(size_t, void * *), void (*my_free)(void *, void * *), void * (*my_realloc)(void *, size_t, void * *), void * abstract);

c_proto void * * libssh2_session_abstract(LIBSSH2_SESSION * session);

c_typedef_fn void libssh2_cb_generic(void);

c_proto libssh2_cb_generic * libssh2_session_callback_set2(LIBSSH2_SESSION * session, int cbtype, libssh2_cb_generic * callback);

c_proto void * libssh2_session_callback_set(LIBSSH2_SESSION * session, int cbtype, void * callback);

c_proto int libssh2_session_banner_set(LIBSSH2_SESSION * session, const char * banner);

c_proto int libssh2_banner_set(LIBSSH2_SESSION * session, const char * banner);

c_proto int libssh2_session_startup(LIBSSH2_SESSION * session, int sock);

c_proto int libssh2_session_handshake(LIBSSH2_SESSION * session, libssh2_socket_t sock);

c_proto int libssh2_session_disconnect_ex(LIBSSH2_SESSION * session, int reason, const char * description, const char * lang);

c_proto int libssh2_session_free(LIBSSH2_SESSION * session);

c_proto const char * libssh2_session_methods(LIBSSH2_SESSION * session, int method_type);

c_proto int libssh2_session_last_error(LIBSSH2_SESSION * session, char * * errmsg, int * errmsg_len, int want_buf);

c_proto int libssh2_session_last_errno(LIBSSH2_SESSION * session);

c_proto int libssh2_session_set_last_error(LIBSSH2_SESSION * session, int errcode, const char * errmsg);

c_proto int libssh2_session_block_directions(LIBSSH2_SESSION * session);

c_proto int libssh2_session_flag(LIBSSH2_SESSION * session, int flag, int value);

c_proto const char * libssh2_session_banner_get(LIBSSH2_SESSION * session);

c_proto int libssh2_poll(LIBSSH2_POLLFD * fds, unsigned int nfds, long timeout_ms);

c_proto int libssh2_poll_channel_read(LIBSSH2_CHANNEL * channel, int extended);

c_proto void libssh2_session_set_blocking(LIBSSH2_SESSION * session, int blocking);

c_proto int libssh2_session_get_blocking(LIBSSH2_SESSION * session);

c_proto void libssh2_session_set_timeout(LIBSSH2_SESSION * session, long timeout_ms);

c_proto long libssh2_session_get_timeout(LIBSSH2_SESSION * session);

c_proto void libssh2_session_set_read_timeout(LIBSSH2_SESSION * session, long timeout_s);

c_proto long libssh2_session_get_read_timeout(LIBSSH2_SESSION * session);

c_proto int libssh2_keepalive_send(LIBSSH2_SESSION * session, int * seconds_to_next);

c_pp "#pragma clang diagnostic push"
c_pp "#pragma clang diagnostic ignored \"-Wreserved-identifier\""
c_fwd struct _LIBSSH2_PUBLICKEY;

c_pp "#pragma clang diagnostic pop"
c_pp "#pragma clang diagnostic push"
c_pp "#pragma clang diagnostic ignored \"-Wreserved-identifier\""
c_typedef struct _LIBSSH2_PUBLICKEY LIBSSH2_PUBLICKEY;

c_pp "#pragma clang diagnostic pop"
c_pp "#pragma clang diagnostic push"
c_pp "#pragma clang diagnostic ignored \"-Wreserved-identifier\""
c_struct _libssh2_publickey_attribute {
  const char * name;
  unsigned long name_len;
  const char * value;
  unsigned long value_len;
  char mandatory;
};

c_pp "#pragma clang diagnostic pop"
c_pp "#pragma clang diagnostic push"
c_pp "#pragma clang diagnostic ignored \"-Wreserved-identifier\""
c_typedef struct _libssh2_publickey_attribute libssh2_publickey_attribute;

c_pp "#pragma clang diagnostic pop"
c_pp "#pragma clang diagnostic push"
c_pp "#pragma clang diagnostic ignored \"-Wreserved-identifier\""
c_struct _libssh2_publickey_list {
  unsigned char * packet;
  const unsigned char * name;
  unsigned long name_len;
  const unsigned char * blob;
  unsigned long blob_len;
  unsigned long num_attrs;
  libssh2_publickey_attribute * attrs;
};

c_pp "#pragma clang diagnostic pop"
c_pp "#pragma clang diagnostic push"
c_pp "#pragma clang diagnostic ignored \"-Wreserved-identifier\""
c_typedef struct _libssh2_publickey_list libssh2_publickey_list;

c_pp "#pragma clang diagnostic pop"
c_pp "#pragma clang diagnostic push"
c_pp "#pragma clang diagnostic ignored \"-Wreserved-identifier\""
c_fwd struct _LIBSSH2_SFTP;

c_pp "#pragma clang diagnostic pop"
c_pp "#pragma clang diagnostic push"
c_pp "#pragma clang diagnostic ignored \"-Wreserved-identifier\""
c_typedef struct _LIBSSH2_SFTP LIBSSH2_SFTP;

c_pp "#pragma clang diagnostic pop"
c_pp "extern int * __errno_location(void) __attribute__((nothrow, const));"
c_proto extern int * __errno_location(void);

c_fwd struct list_node;

c_struct list_head {
  struct list_node * last;
  struct list_node * first;
};

c_struct list_node {
  struct list_node * next;
  struct list_node * prev;
  struct list_head * head;
};

c_struct string_buf {
  unsigned char * data;
  unsigned char * dataptr;
  size_t len;
};

c_proto int ssh2_err_flags(LIBSSH2_SESSION * session, int errcode, const char * errmsg, int errflags);

c_proto int ssh2_err(LIBSSH2_SESSION * session, int errcode, const char * errmsg);

c_proto void * ssh2_list_first(struct list_head * head);

c_proto void * ssh2_list_next(struct list_node * node);

c_proto void ssh2_list_remove(struct list_node * entry);

c_proto uint32_t ssh2_ntohu32(const unsigned char * buf);

c_proto void ssh2_htonu32(unsigned char * buf, uint32_t value);

c_proto void ssh2_store_u32(unsigned char * * buf, uint32_t value);

c_proto int ssh2_store_str(unsigned char * * buf, const void * str, size_t len);

c_proto int ssh2_match_string(struct string_buf * buf, const char * match);

c_pp "extern void * malloc(size_t) __attribute__((nothrow, malloc));"
c_proto extern void * malloc(size_t __size);

c_pp "extern void * calloc(size_t, size_t) __attribute__((nothrow, malloc));"
c_proto extern void * calloc(size_t __nmemb, size_t __size);

c_pp "extern void * realloc(void *, size_t) __attribute__((nothrow));"
c_proto extern void * realloc(void * __ptr, size_t __size);

c_pp "extern void free(void *) __attribute__((nothrow));"
c_proto extern void free(void * __ptr);

c_fwd struct bignum_st;

c_typedef struct bignum_st BIGNUM;

c_fwd struct bignum_ctx;

c_typedef struct bignum_ctx BN_CTX;

c_fwd struct evp_cipher_st;

c_typedef struct evp_cipher_st EVP_CIPHER;

c_fwd struct evp_pkey_st;

c_typedef struct evp_pkey_st EVP_PKEY;

c_typedef enum { ssh2_NB_state_idle = 0, ssh2_NB_state_allocated, ssh2_NB_state_created, ssh2_NB_state_sent, ssh2_NB_state_sent1, ssh2_NB_state_sent2, ssh2_NB_state_sent3, ssh2_NB_state_sent4, ssh2_NB_state_sent5, ssh2_NB_state_sent6, ssh2_NB_state_sent7, ssh2_NB_state_jump1, ssh2_NB_state_jump2, ssh2_NB_state_jump3, ssh2_NB_state_jump4, ssh2_NB_state_jump5, ssh2_NB_state_error_closing, ssh2_NB_state_end, ssh2_NB_state_jumpauthagent } ssh2_NB_states;

c_proto libssh2_int64_t ssh2_now(void);

c_struct packet_require_state {
  ssh2_NB_states state;
  libssh2_int64_t start;
};

c_struct packet_requirev_state {
  libssh2_int64_t start;
};

c_struct kmdhgGPshakex_state {
  ssh2_NB_states state;
  unsigned char * e_packet;
  unsigned char * s_packet;
  unsigned char * tmp;
  unsigned char h_sig_comp[64];
  unsigned char c;
  size_t e_packet_len;
  size_t s_packet_len;
  size_t tmp_len;
  BN_CTX * ctx;
  BIGNUM * x;
  BIGNUM * e;
  BIGNUM * f;
  BIGNUM * k;
  unsigned char * f_value;
  unsigned char * k_value;
  unsigned char * h_sig;
  size_t f_value_len;
  size_t k_value_len;
  size_t h_sig_len;
  struct packet_require_state req_state;
  ssh2_NB_states burn_state;
};

c_struct key_exchange_state_low {
  ssh2_NB_states state;
  struct packet_require_state req_state;
  struct kmdhgGPshakex_state exchange_state;
  BIGNUM * p;
  BIGNUM * g;
  unsigned char request[1670];
  unsigned char * data;
  size_t request_len;
  size_t data_len;
  EVP_PKEY * private_key;
  unsigned char * public_key_oct;
  size_t public_key_oct_len;
  unsigned char * curve25519_public_key;
  unsigned char * curve25519_private_key;
  unsigned char * mlkem_public_key;
  size_t mlkem_public_key_len;
  unsigned char * mlkem_private_key;
  size_t mlkem_private_key_len;
};

c_struct key_exchange_state {
  ssh2_NB_states state;
  struct packet_require_state req_state;
  struct key_exchange_state_low key_state_low;
  unsigned char * data;
  size_t data_len;
  unsigned char * oldlocal;
  size_t oldlocal_len;
};

c_struct packet_queue_listener_state {
  ssh2_NB_states state;
  unsigned char packet[38];
  unsigned char * host;
  unsigned char * shost;
  uint32_t sender_channel;
  uint32_t initial_window_size;
  uint32_t packet_size;
  uint32_t port;
  uint32_t sport;
  uint32_t host_len;
  uint32_t shost_len;
  LIBSSH2_CHANNEL * channel;
};

c_struct packet_x11_open_state {
  ssh2_NB_states state;
  unsigned char packet[40];
  unsigned char * shost;
  uint32_t sender_channel;
  uint32_t initial_window_size;
  uint32_t packet_size;
  uint32_t sport;
  uint32_t shost_len;
  LIBSSH2_CHANNEL * channel;
};

c_struct packet_authagent_state {
  ssh2_NB_states state;
  unsigned char packet[39];
  uint32_t sender_channel;
  uint32_t initial_window_size;
  uint32_t packet_size;
  LIBSSH2_CHANNEL * channel;
};

c_struct packet {
  struct list_node node;
  unsigned char * data;
  size_t data_len;
  size_t data_head;
};

c_struct channel_data {
  uint32_t id;
  uint32_t window_size_initial;
  uint32_t window_size;
  uint32_t packet_size;
  char close;
  char eof;
  char extended_data_ignore_mode;
};

c_pp "#pragma clang diagnostic push"
c_pp "#pragma clang diagnostic ignored \"-Wreserved-identifier\""
c_struct _LIBSSH2_CHANNEL {
  struct list_node node;
  unsigned char * channel_type;
  size_t channel_type_len;
  int exit_status;
  int exit_status_received;
  char * exit_signal;
  struct channel_data local;
  struct channel_data remote;
  uint32_t adjust_queue;
  size_t read_avail;
  LIBSSH2_SESSION * session;
  void * abstract;
  void (*close_cb)(LIBSSH2_SESSION *, void * *, LIBSSH2_CHANNEL *, void * *);
  ssh2_NB_states setenv_state;
  unsigned char * setenv_packet;
  size_t setenv_packet_len;
  unsigned char setenv_local_channel[4];
  struct packet_requirev_state setenv_packet_requirev_state;
  ssh2_NB_states reqPTY_state;
  unsigned char reqPTY_packet[297];
  size_t reqPTY_packet_len;
  unsigned char reqPTY_local_channel[4];
  struct packet_requirev_state reqPTY_packet_requirev_state;
  ssh2_NB_states reqX11_state;
  unsigned char * reqX11_packet;
  size_t reqX11_packet_len;
  unsigned char reqX11_local_channel[4];
  struct packet_requirev_state reqX11_packet_requirev_state;
  ssh2_NB_states process_state;
  unsigned char * process_packet;
  size_t process_packet_len;
  unsigned char process_local_channel[4];
  struct packet_requirev_state process_packet_requirev_state;
  ssh2_NB_states flush_state;
  size_t flush_refund_bytes;
  size_t flush_flush_bytes;
  ssh2_NB_states adjust_state;
  unsigned char adjust_adjust[9];
  ssh2_NB_states read_state;
  uint32_t read_local_id;
  ssh2_NB_states write_state;
  unsigned char write_packet[13];
  size_t write_packet_len;
  size_t write_bufwrite;
  ssh2_NB_states close_state;
  unsigned char close_packet[5];
  ssh2_NB_states wait_eof_state;
  ssh2_NB_states wait_closed_state;
  ssh2_NB_states free_state;
  ssh2_NB_states extData2_state;
  ssh2_NB_states req_auth_agent_try_state;
  ssh2_NB_states req_auth_agent_state;
  unsigned char req_auth_agent_packet[36];
  size_t req_auth_agent_packet_len;
  unsigned char req_auth_agent_local_channel[4];
  struct packet_requirev_state req_auth_agent_requirev_state;
  ssh2_NB_states sendsignal_state;
  unsigned char * sendsignal_packet;
  size_t sendsignal_packet_len;
};

c_pp "#pragma clang diagnostic pop"
c_pp "#pragma clang diagnostic push"
c_pp "#pragma clang diagnostic ignored \"-Wreserved-identifier\""
c_struct _LIBSSH2_LISTENER {
  struct list_node node;
  LIBSSH2_SESSION * session;
  char * host;
  int port;
  struct list_head queue;
  int queue_size;
  int queue_maxsize;
  ssh2_NB_states chanFwdCncl_state;
  unsigned char * chanFwdCncl_data;
  size_t chanFwdCncl_data_len;
};

c_pp "#pragma clang diagnostic pop"
c_fwd struct comp_method;

c_fwd struct crypt_method;

c_fwd struct mac_method;

c_struct endpoint_data {
  char * banner;
  unsigned char * kexinit;
  size_t kexinit_len;
  const struct crypt_method * crypt;
  void * crypt_abstract;
  const struct mac_method * mac;
  uint32_t seqno;
  void * mac_abstract;
  const struct comp_method * comp;
  void * comp_abstract;
  char * crypt_prefs;
  char * mac_prefs;
  char * comp_prefs;
  char * lang_prefs;
};

c_struct transportpacket {
  unsigned char buf[35000];
  unsigned char init[5];
  size_t writeidx;
  size_t readidx;
  uint32_t packet_length;
  uint8_t padding_length;
  size_t data_num;
  size_t total_num;
  unsigned char * payload;
  unsigned char * wptr;
  unsigned char outbuf[35000];
  ssize_t ototal_num;
  const unsigned char * odata;
  size_t olen;
  size_t osent;
};

c_pp "#pragma clang diagnostic push"
c_pp "#pragma clang diagnostic ignored \"-Wreserved-identifier\""
c_struct _LIBSSH2_PUBLICKEY {
  LIBSSH2_CHANNEL * channel;
  uint32_t version;
  ssh2_NB_states receive_state;
  unsigned char * receive_packet;
  size_t receive_packet_len;
  ssh2_NB_states add_state;
  unsigned char * add_packet;
  unsigned char * add_s;
  ssh2_NB_states remove_state;
  unsigned char * remove_packet;
  unsigned char * remove_s;
  ssh2_NB_states listFetch_state;
  unsigned char * listFetch_s;
  unsigned char listFetch_buffer[12];
  unsigned char * listFetch_data;
  size_t listFetch_data_len;
  libssh2_publickey_list * listFetch_list;
  unsigned long listFetch_keys;
  unsigned long listFetch_max_keys;
};

c_pp "#pragma clang diagnostic pop"
c_struct flags {
  int sigpipe;
  int compress;
  int quote_paths;
};

c_fwd struct hostkey_method;

c_fwd struct kex_method;

c_struct _LIBSSH2_SESSION {
  void * abstract;
  void * (*alloc)(size_t, void * *);
  void * (*realloc)(void *, size_t, void * *);
  void (*free)(void *, void * *);
  void (*ssh_msg_ignore)(LIBSSH2_SESSION *, const char *, int, void * *);
  void (*ssh_msg_debug)(LIBSSH2_SESSION *, int, const char *, int, const char *, int, void * *);
  void (*ssh_msg_disconnect)(LIBSSH2_SESSION *, int, const char *, int, const char *, int, void * *);
  int (*macerror)(LIBSSH2_SESSION *, const char *, int, void * *);
  void (*x11)(LIBSSH2_SESSION *, LIBSSH2_CHANNEL *, const char *, int, void * *);
  void (*authagent)(LIBSSH2_SESSION *, LIBSSH2_CHANNEL *, void * *);
  void (*addLocalIdentities)(LIBSSH2_SESSION *, void *, const char *, void * *);
  int (*agentSignCallback)(LIBSSH2_SESSION *, unsigned char *, unsigned int, const unsigned char *, unsigned int, unsigned char * *, unsigned int *, const char *, void * *);
  ssize_t (*send_cb)(libssh2_socket_t, const void *, size_t, int, void * *);
  ssize_t (*recv_cb)(libssh2_socket_t, void *, size_t, int, void * *);
  char * kex_prefs;
  char * hostkey_prefs;
  int state;
  struct flags flag;
  const struct kex_method * kex;
  unsigned int burn_optimistic_kexinit;
  unsigned char * session_id;
  uint32_t session_id_len;
  int api_block_mode;
  long api_timeout_ms;
  const struct hostkey_method * hostkey;
  void * server_hostkey_abstract;
  unsigned char * server_hostkey;
  uint32_t server_hostkey_len;
  unsigned char server_hostkey_sha1[20];
  int server_hostkey_sha1_valid;
  unsigned char server_hostkey_sha256[32];
  int server_hostkey_sha256_valid;
  char * server_sign_algorithms;
  char * sign_algo_prefs;
  int kex_strict;
  struct endpoint_data remote;
  struct endpoint_data local;
  struct list_head packets;
  struct list_head channels;
  uint32_t next_channel;
  struct list_head listeners;
  libssh2_socket_t socket_fd;
  int socket_state;
  int socket_block_directions;
  int socket_prev_blockstate;
  const char * err_msg;
  int err_code;
  int err_flags;
  struct transportpacket packet;
  ssh2_NB_states banner_TxRx_state;
  char banner_TxRx_banner[8192];
  ssize_t banner_TxRx_total_send;
  ssh2_NB_states kexinit_state;
  unsigned char * kexinit_data;
  size_t kexinit_data_len;
  ssh2_NB_states startup_state;
  unsigned char * startup_data;
  size_t startup_data_len;
  unsigned char startup_service[17];
  size_t startup_service_length;
  struct packet_require_state startup_req_state;
  struct key_exchange_state startup_key_state;
  ssh2_NB_states free_state;
  ssh2_NB_states disconnect_state;
  unsigned char disconnect_data[269];
  size_t disconnect_data_len;
  ssh2_NB_states readPack_state;
  int readPack_encrypted;
  ssh2_NB_states userauth_list_state;
  unsigned char * userauth_list_data;
  size_t userauth_list_data_len;
  char * userauth_banner;
  struct packet_requirev_state userauth_list_packet_requirev_state;
  ssh2_NB_states userauth_pswd_state;
  unsigned char * userauth_pswd_data;
  unsigned char userauth_pswd_data0;
  size_t userauth_pswd_data_len;
  char * userauth_pswd_newpw;
  int userauth_pswd_newpw_len;
  struct packet_requirev_state userauth_pswd_packet_requirev_state;
  ssh2_NB_states userauth_host_state;
  unsigned char * userauth_host_data;
  size_t userauth_host_data_len;
  unsigned char * userauth_host_packet;
  size_t userauth_host_packet_len;
  char * userauth_host_method;
  unsigned char * userauth_host_s;
  struct packet_requirev_state userauth_host_packet_requirev_state;
  ssh2_NB_states userauth_pblc_state;
  unsigned char * userauth_pblc_data;
  size_t userauth_pblc_data_len;
  unsigned char * userauth_pblc_packet;
  size_t userauth_pblc_packet_len;
  char * userauth_pblc_method;
  unsigned char * userauth_pblc_s;
  unsigned char * userauth_pblc_b;
  struct packet_requirev_state userauth_pblc_packet_requirev_state;
  ssh2_NB_states userauth_kybd_state;
  unsigned char * userauth_kybd_data;
  size_t userauth_kybd_data_len;
  unsigned char * userauth_kybd_packet;
  size_t userauth_kybd_packet_len;
  size_t userauth_kybd_auth_name_len;
  unsigned char * userauth_kybd_auth_name;
  size_t userauth_kybd_auth_instruction_len;
  unsigned char * userauth_kybd_auth_instruction;
  unsigned int userauth_kybd_num_prompts;
  int userauth_kybd_auth_failure;
  LIBSSH2_USERAUTH_KBDINT_PROMPT * userauth_kybd_prompts;
  LIBSSH2_USERAUTH_KBDINT_RESPONSE * userauth_kybd_responses;
  struct packet_requirev_state userauth_kybd_packet_requirev_state;
  ssh2_NB_states open_state;
  struct packet_requirev_state open_packet_requirev_state;
  LIBSSH2_CHANNEL * open_channel;
  unsigned char * open_packet;
  size_t open_packet_len;
  unsigned char * open_data;
  size_t open_data_len;
  uint32_t open_local_channel;
  ssh2_NB_states direct_state;
  unsigned char * direct_message;
  size_t direct_host_len;
  size_t direct_shost_len;
  size_t direct_message_len;
  ssh2_NB_states fwdLstn_state;
  unsigned char * fwdLstn_packet;
  uint32_t fwdLstn_host_len;
  uint32_t fwdLstn_packet_len;
  struct packet_requirev_state fwdLstn_packet_requirev_state;
  ssh2_NB_states pkeyInit_state;
  LIBSSH2_PUBLICKEY * pkeyInit_pkey;
  LIBSSH2_CHANNEL * pkeyInit_channel;
  unsigned char * pkeyInit_data;
  size_t pkeyInit_data_len;
  unsigned char pkeyInit_buffer[19];
  size_t pkeyInit_buffer_sent;
  ssh2_NB_states packAdd_state;
  LIBSSH2_CHANNEL * packAdd_channelp;
  struct packet_queue_listener_state packAdd_Qlstn_state;
  struct packet_x11_open_state packAdd_x11open_state;
  struct packet_authagent_state packAdd_authagent_state;
  ssh2_NB_states fullpacket_state;
  int fullpacket_macstate;
  size_t fullpacket_payload_len;
  int fullpacket_packet_type;
  uint32_t fullpacket_required_type;
  ssh2_NB_states sftpInit_state;
  LIBSSH2_SFTP * sftpInit_sftp;
  LIBSSH2_CHANNEL * sftpInit_channel;
  unsigned char sftpInit_buffer[9];
  size_t sftpInit_sent;
  ssh2_NB_states scpRecv_state;
  char * scpRecv_command;
  size_t scpRecv_command_len;
  unsigned char scpRecv_response[256];
  size_t scpRecv_response_len;
  long scpRecv_mode;
  libssh2_int64_t scpRecv_size;
  time_t scpRecv_mtime;
  time_t scpRecv_atime;
  LIBSSH2_CHANNEL * scpRecv_channel;
  ssh2_NB_states scpSend_state;
  char * scpSend_command;
  size_t scpSend_command_len;
  unsigned char scpSend_response[256];
  size_t scpSend_response_len;
  LIBSSH2_CHANNEL * scpSend_channel;
  libssh2_int64_t keepalive_interval;
  int keepalive_want_reply;
  libssh2_int64_t keepalive_last_sent;
  libssh2_int64_t packet_read_timeout;
};

c_struct kex_method {
  const char * name;
  int (*exchange_keys)(LIBSSH2_SESSION *, struct key_exchange_state_low *);
  void (*cleanup)(LIBSSH2_SESSION *, struct key_exchange_state_low *);
  long flags;
};

c_struct hostkey_method {
  const char * name;
  size_t hash_len;
  int (*init)(LIBSSH2_SESSION *, const unsigned char *, size_t, void * *);
  int (*initPEM)(LIBSSH2_SESSION *, const char *, const char *, size_t, const char *, void * *);
  int (*sig_verify)(LIBSSH2_SESSION *, const unsigned char *, size_t, const unsigned char *, size_t, void * *);
  int (*signv)(LIBSSH2_SESSION *, unsigned char * *, size_t *, int, const struct iovec *, void * *);
  int (*encrypt)(LIBSSH2_SESSION *, unsigned char * *, size_t *, const unsigned char *, size_t, void * *);
  int (*dtor)(LIBSSH2_SESSION *, void * *);
};

c_struct crypt_method {
  const char * name;
  const char * pem_annotation;
  int blocksize;
  int iv_len;
  int secret_len;
  int auth_len;
  long flags;
  int (*init)(LIBSSH2_SESSION *, const struct crypt_method *, unsigned char *, int *, unsigned char *, int *, int, int, void * *);
  int (*get_len)(LIBSSH2_SESSION *, unsigned int, unsigned char *, size_t, unsigned int *, void * *);
  int (*crypt)(LIBSSH2_SESSION *, unsigned int, unsigned char *, size_t, void * *, int);
  int (*dtor)(LIBSSH2_SESSION *, void * *);
  const EVP_CIPHER * (*algo)(void);
};

c_struct comp_method {
  const char * name;
  int compress;
  int use_in_auth;
  int (*init)(LIBSSH2_SESSION *, int, void * *);
  int (*comp)(LIBSSH2_SESSION *, unsigned char *, size_t *, const unsigned char *, size_t, void * *);
  int (*decomp)(LIBSSH2_SESSION *, unsigned char * *, size_t *, size_t, const unsigned char *, size_t, void * *);
  int (*dtor)(LIBSSH2_SESSION *, int, void * *);
};

c_proto ssize_t ssh2_recv(libssh2_socket_t socket, void * buffer, size_t length, int flags, void * * abstract);

c_proto ssize_t ssh2_send(libssh2_socket_t socket, const void * buffer, size_t length, int flags, void * * abstract);

c_proto int ssh2_kex_exchange(LIBSSH2_SESSION * session, int reexchange, struct key_exchange_state * key_state);

c_proto void ssh2_init_if_needed(void);

c_proto extern int fcntl(int __fd, int __cmd, ...);

c_proto int ssh2_packet_require(LIBSSH2_SESSION * session, unsigned char packet_type, unsigned char * * data, size_t * data_len, int match_ofs, const unsigned char * match_buf, size_t match_len, struct packet_require_state * state);

c_proto int ssh2_transport_send(LIBSSH2_SESSION * session, const unsigned char * data, size_t data_len, const unsigned char * data2, size_t data2_len);

c_proto int ssh2_transport_read(LIBSSH2_SESSION * session);

c_proto int ssh2_wait_socket(LIBSSH2_SESSION * session, libssh2_int64_t start_time);

c_proto int ssh2_session_set_blocking(LIBSSH2_SESSION * session, int blocking);

c_proto int ssh2_channel_free(LIBSSH2_CHANNEL * channel);

c_proto int ssh2_channel_forward_cancel(LIBSSH2_LISTENER * listener);

c_struct mac_method {
  const char * name;
  int mac_len;
  int key_len;
  int (*init)(LIBSSH2_SESSION *, unsigned char *, int *, void * *);
  int (*hash)(LIBSSH2_SESSION *, unsigned char *, uint32_t, const unsigned char *, size_t, const unsigned char *, size_t, void * *);
  int (*dtor)(LIBSSH2_SESSION *, void * *);
  int etm;
};

c_struct sftp_zombie_requests {
  struct list_node node;
  uint32_t request_id;
};

c_struct sftp_packet {
  struct list_node node;
  uint32_t request_id;
  unsigned char * data;
  size_t data_len;
};

c_pp "#pragma clang diagnostic push"
c_pp "#pragma clang diagnostic ignored \"-Wreserved-identifier\""
c_struct _LIBSSH2_SFTP {
  LIBSSH2_CHANNEL * channel;
  uint32_t request_id;
  uint32_t version;
  uint32_t posix_rename_version;
  struct list_head packets;
  struct list_head zombie_requests;
  struct list_head sftp_handles;
  uint32_t last_errno;
  unsigned char packet_header[9];
  size_t packet_header_len;
  unsigned char * partial_packet;
  uint32_t partial_len;
  size_t partial_received;
  libssh2_int64_t requirev_start;
  ssh2_NB_states open_state;
  unsigned char * open_packet;
  uint32_t open_packet_len;
  size_t open_packet_sent;
  uint32_t open_request_id;
  ssh2_NB_states read_state;
  ssh2_NB_states packet_state;
  ssh2_NB_states write_state;
  ssh2_NB_states fsync_state;
  unsigned char * fsync_packet;
  uint32_t fsync_request_id;
  ssh2_NB_states readdir_state;
  unsigned char * readdir_packet;
  uint32_t readdir_request_id;
  ssh2_NB_states fstat_state;
  unsigned char * fstat_packet;
  uint32_t fstat_request_id;
  ssh2_NB_states unlink_state;
  unsigned char * unlink_packet;
  uint32_t unlink_request_id;
  ssh2_NB_states rename_state;
  unsigned char * rename_packet;
  unsigned char * rename_s;
  uint32_t rename_request_id;
  ssh2_NB_states posix_rename_state;
  unsigned char * posix_rename_packet;
  uint32_t posix_rename_request_id;
  ssh2_NB_states fstatvfs_state;
  unsigned char * fstatvfs_packet;
  uint32_t fstatvfs_request_id;
  ssh2_NB_states statvfs_state;
  unsigned char * statvfs_packet;
  uint32_t statvfs_request_id;
  ssh2_NB_states mkdir_state;
  unsigned char * mkdir_packet;
  uint32_t mkdir_request_id;
  ssh2_NB_states rmdir_state;
  unsigned char * rmdir_packet;
  uint32_t rmdir_request_id;
  ssh2_NB_states stat_state;
  unsigned char * stat_packet;
  uint32_t stat_request_id;
  ssh2_NB_states symlink_state;
  unsigned char * symlink_packet;
  uint32_t symlink_request_id;
};
c_pp "#pragma clang diagnostic pop"

c_fn static void * ssh2_default_alloc(size_t count, void * * abstract) {
  (void)abstract;
  return malloc(count);
}

c_fn static void ssh2_default_free(void * ptr, void * * abstract) {
  (void)abstract;
  free(ptr);
}

c_fn static void * ssh2_default_realloc(void * ptr, size_t count, void * * abstract) {
  (void)abstract;
  return realloc(ptr, count);
}

c_fn static int session_banner_receive(LIBSSH2_SESSION * session) {
  ssize_t ret;
  size_t banner_len;
  if (session->banner_TxRx_state == ssh2_NB_state_idle) {
    banner_len = 0;
    session->banner_TxRx_state = ssh2_NB_state_created;
  } else
    banner_len = session->banner_TxRx_total_send;
  while (banner_len < (sizeof((session->banner_TxRx_banner))) && (banner_len == 0 || session->banner_TxRx_banner[banner_len - 1] != '\x0a')) {
    char c = '\x00';
    session->socket_block_directions &= ~1;
    ret = (session)->recv_cb((session)->socket_fd, &c, 1, ((session)->flag.sigpipe ? 0 : MSG_NOSIGNAL), &(session)->abstract);
    if (ret < 0) {
      if (session->api_block_mode || (ret != -11))
        do {
        } while (0);
    } else
      do {
      } while (0);
    if (ret < 0) {
      if (ret == -11) {
        session->socket_block_directions = 1;
        session->banner_TxRx_total_send = banner_len;
        return (-37);
      }
      session->banner_TxRx_state = ssh2_NB_state_idle;
      session->banner_TxRx_total_send = 0;
      return (-43);
    }
    if (ret == 0) {
      session->socket_state = (-1);
      return (-13);
    }
    if ((c == '\x0d' || c == '\x0a') && banner_len == 0)
      continue;
    if (c == '\x00') {
      session->banner_TxRx_state = ssh2_NB_state_idle;
      session->banner_TxRx_total_send = 0;
      return (-2);
    }
    session->banner_TxRx_banner[banner_len++] = c;
  }
  while (banner_len && (session->banner_TxRx_banner[banner_len - 1] == '\x0a' || session->banner_TxRx_banner[banner_len - 1] == '\x0d'))
    banner_len.-;
  session->banner_TxRx_state = ssh2_NB_state_idle;
  session->banner_TxRx_total_send = 0;
  if (!banner_len)
    return (-2);
  if (session->remote.banner)
    (session)->free(session->remote.banner, &(session)->abstract);
  session->remote.banner = (session)->alloc(banner_len + 1, &(session)->abstract);
  if (!session->remote.banner)
    return ssh2_err(session, (-6), "Error allocating space for remote banner");
  memcpy(session->remote.banner, session->banner_TxRx_banner, banner_len);
  session->remote.banner[banner_len] = '\x00';
  do {
  } while (0);
  return 0;
}

c_fn static int session_banner_send(LIBSSH2_SESSION * session) {
  const char * banner = "SSH-2.0-libssh2_1.11.2_DEV\x0d\x0a";
  size_t banner_len = (sizeof(("SSH-2.0-libssh2_1.11.2_DEV\x0d\x0a"))) - 1;
  ssize_t ret;
  if (session->banner_TxRx_state == ssh2_NB_state_idle) {
    if (session->local.banner) {
      banner_len = strlen(session->local.banner);
      banner = session->local.banner;
    }
    session->banner_TxRx_state = ssh2_NB_state_created;
  }
  if (session->banner_TxRx_state == ssh2_NB_state_created) {
    if (session->local.banner) {
      banner_len = strlen(session->local.banner);
      banner = session->local.banner;
    }
  }
  if (session->banner_TxRx_total_send < 0 || (size_t)session->banner_TxRx_total_send >= banner_len) {
    session->banner_TxRx_state = ssh2_NB_state_idle;
    session->banner_TxRx_total_send = 0;
    return 0;
  }
  session->socket_block_directions &= ~2;
  ret = (session)->send_cb((session)->socket_fd, banner + session->banner_TxRx_total_send, banner_len - session->banner_TxRx_total_send, ((session)->flag.sigpipe ? 0 : MSG_NOSIGNAL), &(session)->abstract);
  if (ret < 0)
    do {
    } while (0);
  else
    do {
    } while (0);
  if (ret != (ssize_t)(banner_len - session->banner_TxRx_total_send)) {
    if (ret >= 0 || ret == -11) {
      session->socket_block_directions = 2;
      if (ret > 0)
        session->banner_TxRx_total_send += ret;
      return (-37);
    }
    session->banner_TxRx_state = ssh2_NB_state_idle;
    session->banner_TxRx_total_send = 0;
    return (-43);
  }
  session->banner_TxRx_state = ssh2_NB_state_idle;
  session->banner_TxRx_total_send = 0;
  return 0;
}

c_fn static int session_nonblock(libssh2_socket_t sockfd, int nonblock) {
  int flags = fcntl(sockfd, 3, 0);
  if (nonblock)
    return fcntl(sockfd, 4, flags | 2048);
  else
    return fcntl(sockfd, 4, flags & (~2048));
}

c_fn static int session_get_socket_nonblocking(libssh2_socket_t sockfd) {
  int flags = fcntl(sockfd, 3, 0);
  if (flags == -1)
    return 1;
  return (flags & 2048);
}

c_fn int libssh2_session_banner_set(LIBSSH2_SESSION * session, const char * banner) {
  size_t banner_len;
  if (!session || session->startup_state != ssh2_NB_state_idle)
    return (-39);
  banner_len = banner ? strlen(banner) : 0;
  if (banner_len > (4 * 1024 * 1024))
    return (-41);
  if (session->local.banner)
    do {
      (session)->free(session->local.banner, &(session)->abstract);
      (session->local.banner) = ((void *)0);
    } while (0);
  if (!banner || !banner_len)
    return 0;
  session->local.banner = (session)->alloc(banner_len + 3, &(session)->abstract);
  if (!session->local.banner)
    return ssh2_err(session, (-6), "Unable to allocate memory for local banner");
  memcpy(session->local.banner, banner, banner_len);
  session->local.banner[banner_len] = '\x00';
  do {
  } while (0);
  session->local.banner[banner_len++] = '\x0d';
  session->local.banner[banner_len++] = '\x0a';
  session->local.banner[banner_len] = '\x00';
  return 0;
}

c_fn int libssh2_banner_set(LIBSSH2_SESSION * session, const char * banner) {
  return libssh2_session_banner_set(session, banner);
}

c_fn LIBSSH2_SESSION * libssh2_session_init_ex(void * (*my_alloc)(size_t, void * *), void (*my_free)(void *, void * *), void * (*my_realloc)(void *, size_t, void * *), void * abstract) {
  void * (*local_alloc)(size_t, void * *) = ssh2_default_alloc;
  void (*local_free)(void *, void * *) = ssh2_default_free;
  void * (*local_realloc)(void *, size_t, void * *) = ssh2_default_realloc;
  LIBSSH2_SESSION * session;
  if (my_alloc)
    local_alloc = my_alloc;
  if (my_free)
    local_free = my_free;
  if (my_realloc)
    local_realloc = my_realloc;
  session = local_alloc((sizeof(LIBSSH2_SESSION)), &abstract);
  if (session) {
    memset(session, 0, (sizeof(LIBSSH2_SESSION)));
    session->alloc = local_alloc;
    session->free = local_free;
    session->realloc = local_realloc;
    session->send_cb = ssh2_send;
    session->recv_cb = ssh2_recv;
    session->abstract = abstract;
    session->api_timeout_ms = 0;
    session->api_block_mode = 1;
    session->state = 1;
    session->fullpacket_required_type = 0;
    session->packet_read_timeout = ((libssh2_int64_t)(60) * 1000000);
    session->flag.quote_paths = 1;
    session->kex = ((void *)0);
    do {
    } while (0);
    ssh2_init_if_needed();
  }
  return session;
}

c_fn libssh2_cb_generic * libssh2_session_callback_set2(LIBSSH2_SESSION * session, int cbtype, libssh2_cb_generic * callback) {
  libssh2_cb_generic * oldcb;
  if (!session)
    return ((void *)0);
  switch (cbtype) {
  case 0:
    oldcb = (libssh2_cb_generic *)session->ssh_msg_ignore;
  session->ssh_msg_ignore = (void (*)(LIBSSH2_SESSION *, const char *, int, void **))callback;
  return oldcb;
  case 1:
    oldcb = (libssh2_cb_generic *)session->ssh_msg_debug;
  session->ssh_msg_debug = (void (*)(LIBSSH2_SESSION *, int, const char *, int, const char *, int, void **))callback;
  return oldcb;
  case 2:
    oldcb = (libssh2_cb_generic *)session->ssh_msg_disconnect;
  session->ssh_msg_disconnect = (void (*)(LIBSSH2_SESSION *, int, const char *, int, const char *, int, void **))callback;
  return oldcb;
  case 3:
    oldcb = (libssh2_cb_generic *)session->macerror;
  session->macerror = (int (*)(LIBSSH2_SESSION *, const char *, int, void **))callback;
  return oldcb;
  case 4:
    oldcb = (libssh2_cb_generic *)session->x11;
  session->x11 = (void (*)(LIBSSH2_SESSION *, LIBSSH2_CHANNEL *, const char *, int, void **))callback;
  return oldcb;
  case 5:
    oldcb = (libssh2_cb_generic *)session->send_cb;
  session->send_cb = (ssize_t (*)(libssh2_socket_t, const void *, size_t, int, void **))callback;
  return oldcb;
  case 6:
    oldcb = (libssh2_cb_generic *)session->recv_cb;
  session->recv_cb = (ssize_t (*)(libssh2_socket_t, void *, size_t, int, void **))callback;
  return oldcb;
  case 7:
    oldcb = (libssh2_cb_generic *)session->authagent;
  session->authagent = (void (*)(LIBSSH2_SESSION *, LIBSSH2_CHANNEL *, void **))callback;
  return oldcb;
  case 8:
    oldcb = (libssh2_cb_generic *)session->addLocalIdentities;
  session->addLocalIdentities = (void (*)(LIBSSH2_SESSION *, void *, const char *, void **))callback;
  return oldcb;
  case 9:
    oldcb = (libssh2_cb_generic *)session->agentSignCallback;
  session->agentSignCallback = (int (*)(LIBSSH2_SESSION *, unsigned char *, unsigned int, const unsigned char *, unsigned int, unsigned char **, unsigned int *, const char *, void **))callback;
  return oldcb;
  }
  do {
  } while (0);
  return ((void *)0);
}

c_fn void * libssh2_session_callback_set(LIBSSH2_SESSION * session, int cbtype, void * callback) {
  return (void *)libssh2_session_callback_set2(session, cbtype, (libssh2_cb_generic *)callback);
}

c_fn int ssh2_wait_socket(LIBSSH2_SESSION * session, libssh2_int64_t start_time) {
  int rc;
  int seconds_to_next;
  int dir;
  int has_timeout;
  libssh2_int64_t time_to_next = 0;
  libssh2_int64_t elapsed_time;
  libssh2_int64_t api_timeout = session->api_timeout_ms <= 0 ? 0 : (((libssh2_int64_t)session->api_timeout_ms > (9223372036854775807L) / 1000) ? (9223372036854775807L) : ((libssh2_int64_t)(session->api_timeout_ms) * 1000));
  session->err_code = 0;
  rc = libssh2_keepalive_send(session, &seconds_to_next);
  if (rc)
    return rc;
  time_to_next = ((libssh2_int64_t)(seconds_to_next) * 1000000);
  dir = libssh2_session_block_directions(session);
  if (!dir) {
    do {
    } while (0);
    time_to_next = ((libssh2_int64_t)(1000) * 1000);
  }
  if (api_timeout > 0 && (seconds_to_next == 0 || time_to_next > api_timeout)) {
    libssh2_int64_t now = ssh2_now();
    elapsed_time = now > start_time ? (now - start_time) : 0;
    if (elapsed_time > api_timeout)
      return ssh2_err(session, (-9), "API timeout expired");
    time_to_next = api_timeout - elapsed_time;
    has_timeout = 1;
  } else
    if (time_to_next > 0)
      has_timeout = 1;
    else
      has_timeout = 0;
  {
    libssh2_int64_t time_to_next_ms = ((time_to_next) / 1000);
    struct pollfd sockets[1];
    sockets[0].fd = session->socket_fd;
    sockets[0].events = 0;
    sockets[0].revents = 0;
    if (dir & 1)
      sockets[0].events |= 1;
    if (dir & 2)
      sockets[0].events |= 4;
    rc = poll(sockets, 1, has_timeout ? (int)((time_to_next_ms) < (2147483647) ? (time_to_next_ms) : (2147483647)) : -1);
  }
  if (rc == 0)
    return ssh2_err(session, (-9), "Timed out waiting on socket");
  if (rc < 0) {
    if ((*__errno_location()) == 4)
      return 0;
    return ssh2_err(session, (-9), "Error waiting on socket");
  }
  return 0;
}

c_fn static int session_startup(LIBSSH2_SESSION * session, libssh2_socket_t sock) {
  int rc;
  if (!session)
    return (-39);
  if (session->startup_state == ssh2_NB_state_idle) {
    do {
    } while (0);
    if ((-1) == sock)
      return ssh2_err(session, (-45), "Bad socket provided");
    session->socket_fd = sock;
    session->socket_prev_blockstate = !session_get_socket_nonblocking(session->socket_fd);
    if (session->socket_prev_blockstate) {
      rc = session_nonblock(session->socket_fd, 1);
      if (rc)
        return ssh2_err(session, rc, "Failed changing socket's blocking state to non-blocking");
    }
    session->startup_state = ssh2_NB_state_created;
  }
  if (session->startup_state == ssh2_NB_state_created) {
    rc = session_banner_send(session);
    if (rc == (-37))
      return rc;
    else
      if (rc)
        return ssh2_err(session, rc, "Failed sending banner");
    session->startup_state = ssh2_NB_state_sent;
    session->banner_TxRx_state = ssh2_NB_state_idle;
  }
  if (session->startup_state == ssh2_NB_state_sent) {
    do {
      rc = session_banner_receive(session);
      if (rc == (-37))
        return rc;
      else
        if (rc)
          return ssh2_err(session, rc, "Failed getting banner");
    } while (strncmp("SSH-", session->remote.banner, 4));
    session->startup_state = ssh2_NB_state_sent1;
  }
  if (session->startup_state == ssh2_NB_state_sent1) {
    rc = ssh2_kex_exchange(session, 0, &session->startup_key_state);
    if (rc == (-37))
      return rc;
    else
      if (rc)
        return ssh2_err(session, rc, "Unable to exchange encryption keys");
    session->startup_state = ssh2_NB_state_sent2;
  }
  if (session->startup_state == ssh2_NB_state_sent2) {
    do {
    } while (0);
    session->startup_service[0] = 5;
    ssh2_htonu32(session->startup_service + 1, (sizeof(("ssh-userauth"))) - 1);
    memcpy(session->startup_service + 5, "ssh-userauth", (sizeof(("ssh-userauth"))) - 1);
    session->startup_state = ssh2_NB_state_sent3;
  }
  if (session->startup_state == ssh2_NB_state_sent3) {
    rc = ssh2_transport_send(session, session->startup_service, (sizeof(("ssh-userauth"))) + 5 - 1, ((void *)0), 0);
    if (rc == (-37))
      return rc;
    else
      if (rc)
        return ssh2_err(session, rc, "Unable to ask for ssh-userauth service");
    session->startup_state = ssh2_NB_state_sent4;
  }
  if (session->startup_state == ssh2_NB_state_sent4) {
    struct string_buf buf;
    rc = ssh2_packet_require(session, 6, &session->startup_data, &session->startup_data_len, 0, ((void *)0), 0, &session->startup_req_state);
    if (rc)
      return ssh2_err(session, rc, "Failed to get response to ssh-userauth request");
    buf.data = session->startup_data;
    buf.dataptr = buf.data;
    buf.len = session->startup_data_len;
    buf.dataptr++;
    if (ssh2_match_string(&buf, "ssh-userauth")) {
      do {
        (session)->free(session->startup_data, &(session)->abstract);
        (session->startup_data) = ((void *)0);
      } while (0);
      return ssh2_err(session, (-14), "Invalid response received from server");
    }
    session->startup_service_length = ((sizeof(("ssh-userauth"))) - 1);
    do {
      (session)->free(session->startup_data, &(session)->abstract);
      (session->startup_data) = ((void *)0);
    } while (0);
    session->startup_state = ssh2_NB_state_idle;
    return 0;
  }
  return (-34);
}

c_fn int libssh2_session_handshake(LIBSSH2_SESSION * session, libssh2_socket_t sock) {
  int rc;
  if (!session)
    return (-39);
  do {
    libssh2_int64_t entry_time = ssh2_now();
    do {
      (rc) = (session_startup(session, sock));
      if (((rc) != (-37)) || !(session) || !(session)->api_block_mode)
        break;
      (rc) = ssh2_wait_socket(session, entry_time);
    } while (!(rc));
  } while (0);
  return rc;
}

c_fn int libssh2_session_startup(LIBSSH2_SESSION * session, int sock) {
  return libssh2_session_handshake(session, (libssh2_socket_t)sock);
}

c_fn static int session_free(LIBSSH2_SESSION * session) {
  int rc;
  struct packet * pkg;
  LIBSSH2_CHANNEL * ch;
  LIBSSH2_LISTENER * l;
  unsigned int i;
  int packets_left = 0;
  if (session->free_state == ssh2_NB_state_idle) {
    do {
    } while (0);
    session->free_state = ssh2_NB_state_created;
  }
  if (session->free_state == ssh2_NB_state_created) {
    while ((ch = ssh2_list_first(&session->channels)) != ((void *)0)) {
      rc = ssh2_channel_free(ch);
      if (rc == (-37))
        return rc;
    }
    session->free_state = ssh2_NB_state_sent;
  }
  if (session->free_state == ssh2_NB_state_sent) {
    while ((l = ssh2_list_first(&session->listeners)) != ((void *)0)) {
      rc = ssh2_channel_forward_cancel(l);
      if (rc == (-37))
        return rc;
    }
    session->free_state = ssh2_NB_state_sent1;
  }
  if (session->kex && session->kex->cleanup)
    session->kex->cleanup(session, &session->startup_key_state.key_state_low);
  if (session->hostkey && session->hostkey->dtor)
    session->hostkey->dtor(session, &session->server_hostkey_abstract);
  if (session->local.crypt && session->local.crypt->dtor)
    session->local.crypt->dtor(session, &session->local.crypt_abstract);
  if (session->local.comp && session->local.comp->dtor)
    session->local.comp->dtor(session, 1, &session->local.comp_abstract);
  if (session->local.mac && session->local.mac->dtor)
    session->local.mac->dtor(session, &session->local.mac_abstract);
  if (session->remote.crypt && session->remote.crypt->dtor)
    session->remote.crypt->dtor(session, &session->remote.crypt_abstract);
  if (session->remote.comp && session->remote.comp->dtor)
    session->remote.comp->dtor(session, 0, &session->remote.comp_abstract);
  if (session->remote.mac && session->remote.mac->dtor)
    session->remote.mac->dtor(session, &session->remote.mac_abstract);
  if (session->session_id)
    (session)->free(session->session_id, &(session)->abstract);
  if (session->remote.banner)
    (session)->free(session->remote.banner, &(session)->abstract);
  if (session->local.banner)
    (session)->free(session->local.banner, &(session)->abstract);
  if (session->kex_prefs)
    (session)->free(session->kex_prefs, &(session)->abstract);
  if (session->hostkey_prefs)
    (session)->free(session->hostkey_prefs, &(session)->abstract);
  if (session->local.kexinit)
    (session)->free(session->local.kexinit, &(session)->abstract);
  if (session->local.crypt_prefs)
    (session)->free(session->local.crypt_prefs, &(session)->abstract);
  if (session->local.mac_prefs)
    (session)->free(session->local.mac_prefs, &(session)->abstract);
  if (session->local.comp_prefs)
    (session)->free(session->local.comp_prefs, &(session)->abstract);
  if (session->local.lang_prefs)
    (session)->free(session->local.lang_prefs, &(session)->abstract);
  if (session->remote.kexinit)
    (session)->free(session->remote.kexinit, &(session)->abstract);
  if (session->remote.crypt_prefs)
    (session)->free(session->remote.crypt_prefs, &(session)->abstract);
  if (session->remote.mac_prefs)
    (session)->free(session->remote.mac_prefs, &(session)->abstract);
  if (session->remote.comp_prefs)
    (session)->free(session->remote.comp_prefs, &(session)->abstract);
  if (session->remote.lang_prefs)
    (session)->free(session->remote.lang_prefs, &(session)->abstract);
  if (session->server_sign_algorithms)
    (session)->free(session->server_sign_algorithms, &(session)->abstract);
  if (session->sign_algo_prefs)
    (session)->free(session->sign_algo_prefs, &(session)->abstract);
  if (session->kexinit_data)
    (session)->free(session->kexinit_data, &(session)->abstract);
  if (session->startup_data)
    (session)->free(session->startup_data, &(session)->abstract);
  if (session->userauth_list_data)
    (session)->free(session->userauth_list_data, &(session)->abstract);
  if (session->userauth_banner)
    (session)->free(session->userauth_banner, &(session)->abstract);
  if (session->userauth_pswd_data)
    (session)->free(session->userauth_pswd_data, &(session)->abstract);
  if (session->userauth_pswd_newpw)
    (session)->free(session->userauth_pswd_newpw, &(session)->abstract);
  if (session->userauth_host_packet)
    (session)->free(session->userauth_host_packet, &(session)->abstract);
  if (session->userauth_host_method)
    (session)->free(session->userauth_host_method, &(session)->abstract);
  if (session->userauth_host_data)
    (session)->free(session->userauth_host_data, &(session)->abstract);
  if (session->userauth_pblc_data)
    (session)->free(session->userauth_pblc_data, &(session)->abstract);
  if (session->userauth_pblc_packet)
    (session)->free(session->userauth_pblc_packet, &(session)->abstract);
  if (session->userauth_pblc_method)
    (session)->free(session->userauth_pblc_method, &(session)->abstract);
  if (session->userauth_kybd_data)
    (session)->free(session->userauth_kybd_data, &(session)->abstract);
  if (session->userauth_kybd_packet)
    (session)->free(session->userauth_kybd_packet, &(session)->abstract);
  if (session->userauth_kybd_auth_name)
    (session)->free(session->userauth_kybd_auth_name, &(session)->abstract);
  if (session->userauth_kybd_auth_instruction)
    (session)->free(session->userauth_kybd_auth_instruction, &(session)->abstract);
  if (session->userauth_kybd_prompts) {
    for (i = 0; i < session->userauth_kybd_num_prompts; i++)
      if (session->userauth_kybd_prompts[i].text)
        (session)->free(session->userauth_kybd_prompts[i].text, &(session)->abstract);
    (session)->free(session->userauth_kybd_prompts, &(session)->abstract);
  }
  if (session->userauth_kybd_responses) {
    for (i = 0; i < session->userauth_kybd_num_prompts; i++)
      if (session->userauth_kybd_responses[i].text)
        (session)->free(session->userauth_kybd_responses[i].text, &(session)->abstract);
    (session)->free(session->userauth_kybd_responses, &(session)->abstract);
  }
  if (session->open_packet)
    (session)->free(session->open_packet, &(session)->abstract);
  if (session->open_data)
    (session)->free(session->open_data, &(session)->abstract);
  if (session->direct_message)
    (session)->free(session->direct_message, &(session)->abstract);
  if (session->fwdLstn_packet)
    (session)->free(session->fwdLstn_packet, &(session)->abstract);
  if (session->pkeyInit_data)
    (session)->free(session->pkeyInit_data, &(session)->abstract);
  if (session->pkeyInit_pkey) {
    if (session->pkeyInit_pkey->receive_packet)
      (session)->free(session->pkeyInit_pkey->receive_packet, &(session)->abstract);
    (session)->free(session->pkeyInit_pkey, &(session)->abstract);
  }
  if (session->scpRecv_command)
    (session)->free(session->scpRecv_command, &(session)->abstract);
  if (session->scpSend_command)
    (session)->free(session->scpSend_command, &(session)->abstract);
  if (session->sftpInit_sftp) {
    struct sftp_packet * spkg;
    struct sftp_zombie_requests * szombie;
    if (session->sftpInit_sftp->partial_packet)
      (session)->free(session->sftpInit_sftp->partial_packet, &(session)->abstract);
    while ((spkg = ssh2_list_first(&session->sftpInit_sftp->packets)) != ((void *)0)) {
      ssh2_list_remove(&spkg->node);
      (session)->free(spkg->data, &(session)->abstract);
      (session)->free(spkg, &(session)->abstract);
    }
    while ((szombie = ssh2_list_first(&session->sftpInit_sftp->zombie_requests)) != ((void *)0)) {
      ssh2_list_remove(&szombie->node);
      (session)->free(szombie, &(session)->abstract);
    }
    (session)->free(session->sftpInit_sftp, &(session)->abstract);
  }
  if (session->packAdd_Qlstn_state.channel) {
    if (session->packAdd_Qlstn_state.channel->channel_type)
      (session)->free(session->packAdd_Qlstn_state.channel->channel_type, &(session)->abstract);
    (session)->free(session->packAdd_Qlstn_state.channel, &(session)->abstract);
  }
  if (session->packAdd_x11open_state.channel) {
    if (session->packAdd_x11open_state.channel->channel_type)
      (session)->free(session->packAdd_x11open_state.channel->channel_type, &(session)->abstract);
    (session)->free(session->packAdd_x11open_state.channel, &(session)->abstract);
  }
  if (session->packAdd_x11open_state.shost)
    (session)->free(session->packAdd_x11open_state.shost, &(session)->abstract);
  if (session->packAdd_authagent_state.channel) {
    if (session->packAdd_authagent_state.channel->channel_type)
      (session)->free(session->packAdd_authagent_state.channel->channel_type, &(session)->abstract);
    (session)->free(session->packAdd_authagent_state.channel, &(session)->abstract);
  }
  if (session->packet.payload)
    do {
      (session)->free(session->packet.payload, &(session)->abstract);
      (session->packet.payload) = ((void *)0);
    } while (0);
  while ((pkg = ssh2_list_first(&session->packets)) != ((void *)0)) {
    packets_left++;
    do {
    } while (0);
    ssh2_list_remove(&pkg->node);
    (session)->free(pkg->data, &(session)->abstract);
    (session)->free(pkg, &(session)->abstract);
  }
  (void)packets_left;
  do {
  } while (0);
  if (session->socket_prev_blockstate) {
    rc = session_nonblock(session->socket_fd, 0);
    if (rc)
      do {
      } while (0);
  }
  if (session->server_hostkey)
    (session)->free(session->server_hostkey, &(session)->abstract);
  if (session->err_msg && ((session->err_flags & 1) != 0))
    (session)->free(((void *)(uintptr_t)(const void *)(session->err_msg)), &(session)->abstract);
  (session)->free(session, &(session)->abstract);
  return 0;
}

c_fn int libssh2_session_free(LIBSSH2_SESSION * session) {
  int rc;
  if (!session)
    return (-39);
  do {
    libssh2_int64_t entry_time = ssh2_now();
    do {
      (rc) = (session_free(session));
      if (((rc) != (-37)) || !(session) || !(session)->api_block_mode)
        break;
      (rc) = ssh2_wait_socket(session, entry_time);
    } while (!(rc));
  } while (0);
  return rc;
}

c_fn static int session_disconnect(LIBSSH2_SESSION * session, int reason, const char * description, const char * lang) {
  unsigned char * s;
  size_t descr_len = 0;
  size_t lang_len = 0;
  int rc;
  if (session->disconnect_state == ssh2_NB_state_idle) {
    do {
    } while (0);
    if (description)
      descr_len = strlen(description);
    if (descr_len > 256)
      return ssh2_err(session, (-34), "too long description");
    if (lang)
      lang_len = strlen(lang);
    if (lang_len > 256)
      return ssh2_err(session, (-34), "too long language string");
    session->disconnect_data_len = descr_len + 13;
    s = session->disconnect_data;
    *(s++) = 1;
    ssh2_store_u32(&s, reason);
    ssh2_store_str(&s, description, descr_len);
    ssh2_store_u32(&s, (uint32_t)lang_len);
    session->disconnect_state = ssh2_NB_state_created;
  }
  rc = ssh2_transport_send(session, session->disconnect_data, session->disconnect_data_len, (const unsigned char *)lang, lang_len);
  if (rc == (-37))
    return rc;
  session->disconnect_state = ssh2_NB_state_idle;
  return 0;
}

c_fn int libssh2_session_disconnect_ex(LIBSSH2_SESSION * session, int reason, const char * description, const char * lang) {
  int rc;
  if (!session)
    return (-39);
  session->state &= ~1;
  session->state &= ~2;
  do {
    libssh2_int64_t entry_time = ssh2_now();
    do {
      (rc) = (session_disconnect(session, reason, description, lang));
      if (((rc) != (-37)) || !(session) || !(session)->api_block_mode)
        break;
      (rc) = ssh2_wait_socket(session, entry_time);
    } while (!(rc));
  } while (0);
  return rc;
}

c_fn const char * libssh2_session_methods(LIBSSH2_SESSION * session, int method_type) {
  const struct kex_method * method = ((void *)0);
  if (!session)
    return ((void *)0);
  switch (method_type) {
  case 0:
    method = session->kex;
  break;
  case 1:
    method = (const struct kex_method *)session->hostkey;
  break;
  case 2:
    method = (const struct kex_method *)session->local.crypt;
  break;
  case 3:
    method = (const struct kex_method *)session->remote.crypt;
  break;
  case 4:
    method = (const struct kex_method *)session->local.mac;
  break;
  case 5:
    method = (const struct kex_method *)session->remote.mac;
  break;
  case 6:
    method = (const struct kex_method *)session->local.comp;
  break;
  case 7:
    method = (const struct kex_method *)session->remote.comp;
  break;
  case 8:
    return "";
  case 9:
    return "";
  default:
    ssh2_err(session, (-34), "Invalid parameter specified for method_type");
  return ((void *)0);
  }
  if (!method) {
    ssh2_err(session, (-17), "No method negotiated");
    return ((void *)0);
  }
  return method->name;
}

c_fn void * * libssh2_session_abstract(LIBSSH2_SESSION * session)
  requires opt_sess_rw(session);
  ensures sess_abstract_post(session, ret);
{
  if (!session)
    return ((void *)0);
  return &session->abstract;
}

c_fn int libssh2_session_last_error(LIBSSH2_SESSION * session, char * * errmsg, int * errmsg_len, int want_buf) {
  size_t msglen = 0;
  if (!session)
    return (-39);
  if (!session->err_code) {
    if (errmsg) {
      if (want_buf) {
        *errmsg = (session)->alloc(1, &(session)->abstract);
        if (*errmsg)
          **errmsg = 0;
      } else
        *errmsg = (char *)((void *)(uintptr_t)(const void *)(""));
    }
    if (errmsg_len)
      *errmsg_len = 0;
    return 0;
  }
  if (errmsg) {
    const char * error = session->err_msg ? session->err_msg : "";
    msglen = strlen(error);
    if (want_buf) {
      *errmsg = (session)->alloc(msglen + 1, &(session)->abstract);
      if (*errmsg) {
        memcpy(*errmsg, error, msglen);
        (*errmsg)[msglen] = '\x00';
      }
    } else
      *errmsg = (char *)((void *)(uintptr_t)(const void *)(error));
  }
  if (errmsg_len)
    *errmsg_len = (int)msglen;
  return session->err_code;
}

c_fn int libssh2_session_last_errno(LIBSSH2_SESSION * session)
  requires opt_sess_rd(session);
  ensures sess_last_errno_post(session, ret);
{
  if (!session)
    return (-39);
  return session->err_code;
}

c_fn int libssh2_session_set_last_error(LIBSSH2_SESSION * session, int errcode, const char * errmsg) {
  return ssh2_err_flags(session, errcode, errmsg, 1);
}

c_fn int libssh2_session_flag(LIBSSH2_SESSION * session, int flag, int value)
  requires opt_sess_rw(session);
  modifies session;
  ensures sess_flag_post(session, flag, value, ret);
{
  if (!session)
    return (-39);
  switch (flag) {
  case 1:
    session->flag.sigpipe = value;
  break;
  case 2:
    session->flag.compress = value;
  break;
  case 3:
    session->flag.quote_paths = value;
  break;
  default:
    return (-34);
  }
  return 0;
}

c_fn int ssh2_session_set_blocking(LIBSSH2_SESSION * session, int blocking)
  requires sess_obj_rw(session);
  modifies session;
  ensures sess_set_block_int_post(session, blocking, ret);
{
  int bl = session->api_block_mode;
  do {
  } while (0);
  session->api_block_mode = blocking;
  return bl;
}

c_fn void libssh2_session_set_blocking(LIBSSH2_SESSION * session, int blocking)
  requires opt_sess_obj_rw(session);
  modifies session;
  ensures sess_set_block_post(session, blocking);
{
  if (!session)
    return;
  (void)ssh2_session_set_blocking(session, blocking);
}

c_fn int libssh2_session_get_blocking(LIBSSH2_SESSION * session)
  requires opt_sess_rd(session);
  ensures sess_get_block_post(session, ret);
{
  if (!session)
    return 0;
  return session->api_block_mode;
}

c_fn void libssh2_session_set_timeout(LIBSSH2_SESSION * session, long timeout_ms)
  requires opt_sess_rw(session);
  modifies session;
  ensures sess_set_timeout_post(session, timeout_ms);
{
  if (!session)
    return;
  session->api_timeout_ms = timeout_ms;
}

c_fn long libssh2_session_get_timeout(LIBSSH2_SESSION * session)
  requires opt_sess_rd(session);
  ensures sess_get_timeout_post(session, ret);
{
  if (!session)
    return 0;
  return session->api_timeout_ms;
}

c_fn void libssh2_session_set_read_timeout(LIBSSH2_SESSION * session, long timeout_s) {
  if (!session)
    return;
  if (timeout_s <= 0)
    timeout_s = 60;
  if ((libssh2_int64_t)timeout_s > (9223372036854775807L) / 1000000)
    session->packet_read_timeout = (9223372036854775807L);
  else
    session->packet_read_timeout = ((libssh2_int64_t)(timeout_s) * 1000000);
}

c_fn long libssh2_session_get_read_timeout(LIBSSH2_SESSION * session)
  requires opt_sess_rd(session);
  ensures sess_get_read_timeout_post(session, ret);
{
  if (!session)
    return 0;
  return (long)((session->packet_read_timeout) / 1000000);
}

c_fn int libssh2_poll_channel_read(LIBSSH2_CHANNEL * channel, int extended) {
  LIBSSH2_SESSION * session;
  struct packet * packet;
  if (!channel)
    return (-39);
  session = channel->session;
  packet = ssh2_list_first(&session->packets);
  while (packet) {
    if (packet->data_len < 5)
      return ssh2_err(session, (-38), "Packet too small");
    if (channel->local.id == ssh2_ntohu32(packet->data + 1)) {
      if (extended == 1 && (packet->data[0] == 95 || packet->data[0] == 94)) {
        return 1;
      } else
        if (extended == 0 && packet->data[0] == 94) {
          return 1;
        }
    }
    packet = ssh2_list_next(&packet->node);
  }
  return 0;
}

c_fn static inline int session_poll_channel_write(LIBSSH2_CHANNEL * channel) {
  return channel->local.window_size ? 1 : 0;
}

c_fn static inline int session_poll_listener_queued(LIBSSH2_LISTENER * listener) {
  return ssh2_list_first(&listener->queue) ? 1 : 0;
}

c_fn int libssh2_poll(LIBSSH2_POLLFD * fds, unsigned int nfds, long timeout_ms) {
  libssh2_int64_t timeout_remaining;
  unsigned int i;
  unsigned int active_fds;
  LIBSSH2_SESSION * session = ((void *)0);
  struct pollfd sockets_stack[256];
  struct pollfd * sockets_heap = ((void *)0);
  struct pollfd * sockets;
  if (nfds > 256) {
    sockets = sockets_heap = calloc(nfds, (sizeof(struct pollfd)));
    if (!sockets)
      return -1;
  } else
    sockets = sockets_stack;
  for (i = 0; i < nfds; i++) {
    fds[i].revents = 0;
    switch (fds[i].type) {
    case 1:
      sockets[i].fd = fds[i].fd.socket;
    sockets[i].events = (short)fds[i].events;
    sockets[i].revents = 0;
    break;
    case 2:
      sockets[i].fd = fds[i].fd.channel->session->socket_fd;
    sockets[i].events = 1;
    sockets[i].revents = 0;
    if (!session)
      session = fds[i].fd.channel->session;
    break;
    case 3:
      sockets[i].fd = fds[i].fd.listener->session->socket_fd;
    sockets[i].events = 1;
    sockets[i].revents = 0;
    if (!session)
      session = fds[i].fd.listener->session;
    break;
    default:
      if (sockets_heap)
        free(sockets_heap);
    if (session)
      ssh2_err(session, (-35), "Invalid descriptor passed to libssh2_poll()");
    return -1;
    }
  }
  if (timeout_ms < 0)
    timeout_remaining = ((libssh2_int64_t)(-1) * 1000);
  else
    if ((libssh2_int64_t)timeout_ms > (9223372036854775807L) / 1000)
      timeout_remaining = (9223372036854775807L);
    else
      timeout_remaining = ((libssh2_int64_t)(timeout_ms) * 1000);
  do {
    int sysret;
    active_fds = 0;
    for (i = 0; i < nfds; i++) {
      if (fds[i].events != fds[i].revents) {
        switch (fds[i].type) {
        case 2:
          if ((fds[i].events & 1) && ((fds[i].revents & 1) == 0)) {
            fds[i].revents |= libssh2_poll_channel_read(fds[i].fd.channel, 0) ? 1 : 0;
          }
        if ((fds[i].events & 2) && ((fds[i].revents & 2) == 0)) {
          fds[i].revents |= libssh2_poll_channel_read(fds[i].fd.channel, 1) ? 2 : 0;
        }
        if ((fds[i].events & 4) && ((fds[i].revents & 4) == 0)) {
          fds[i].revents |= session_poll_channel_write(fds[i].fd.channel) ? 4 : 0;
        }
        if (fds[i].fd.channel->remote.close || fds[i].fd.channel->local.close) {
          fds[i].revents |= 128;
        }
        if (fds[i].fd.channel->session->socket_state == (-1)) {
          fds[i].revents |= 128 | 16;
        }
        break;
        case 3:
          if ((fds[i].events & 1) && ((fds[i].revents & 1) == 0)) {
            fds[i].revents |= session_poll_listener_queued(fds[i].fd.listener) ? 1 : 0;
          }
        if (fds[i].fd.listener->session->socket_state == (-1)) {
          fds[i].revents |= 128 | 16;
        }
        break;
        }
      }
      if (fds[i].revents)
        active_fds++;
    }
    if (active_fds) {
      timeout_remaining = 0;
    }
    {
      libssh2_int64_t timeout_remaining_ms = ((timeout_remaining) / 1000);
      libssh2_int64_t start_time = ssh2_now();
      libssh2_int64_t now;
      sysret = poll(sockets, nfds, (int)((timeout_remaining_ms) < (2147483647) ? (timeout_remaining_ms) : (2147483647)));
      now = ssh2_now();
      timeout_remaining -= now > start_time ? (now - start_time) : 0;
    }
    if (sysret > 0) {
      for (i = 0; i < nfds; i++) {
        switch (fds[i].type) {
        case 1:
          fds[i].revents = sockets[i].revents;
        sockets[i].revents = 0;
        if (fds[i].revents)
          active_fds++;
        break;
        case 2:
          if (sockets[i].events & 1) {
            while (ssh2_transport_read(fds[i].fd.channel->session) > 0)
              ;
          }
        if (sockets[i].revents & 16) {
          fds[i].revents |= 128 | 16;
        }
        sockets[i].revents = 0;
        break;
        case 3:
          if (sockets[i].events & 1) {
            while (ssh2_transport_read(fds[i].fd.listener->session) > 0)
              ;
          }
        if (sockets[i].revents & 16) {
          fds[i].revents |= 128 | 16;
        }
        sockets[i].revents = 0;
        break;
        }
      }
    }
  } while (timeout_remaining > 0 && !active_fds);
  if (sockets_heap)
    free(sockets_heap);
  return active_fds;
}

c_fn int libssh2_session_block_directions(LIBSSH2_SESSION * session)
  requires opt_sess_rd(session);
  ensures sess_block_dir_post(session, ret);
{
  if (!session)
    return 0;
  return session->socket_block_directions;
}

c_fn const char * libssh2_session_banner_get(LIBSSH2_SESSION * session)
  requires opt_sess_rd(session);
  ensures sess_banner_post(session, ret);
{
  if (!session)
    return ((void *)0);
  if (!session->remote.banner)
    return ((void *)0);
  return session->remote.banner;
}

c_tu_end sourceTU

end Libssh2.Session
