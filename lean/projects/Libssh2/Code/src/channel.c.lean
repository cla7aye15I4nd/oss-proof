import C99.DSL
import Libssh2.Contract

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace Libssh2.Channel

open C99 Machine C99.Spec Libssh2.Spec

abbrev OptChanRd (tags : TypeEnv) (m : Mem) (p : Val) : Prop :=
  OptStructObj tags m "_LIBSSH2_CHANNEL" p
abbrev ChanExitStatusPost (tags : TypeEnv) (m : Mem) (p : Val) (r : Int32) : Prop :=
  OptFieldVal tags m "_LIBSSH2_CHANNEL" ["exit_status"] (.int .i32 0) p (.int .i32 r.toBitVec)
abbrev ChanHasExitPost (tags : TypeEnv) (m : Mem) (p : Val) (r : Int32) : Prop :=
  OptFieldVal tags m "_LIBSSH2_CHANNEL" ["exit_status_received"] (.int .i32 0) p (.int .i32 r.toBitVec)
abbrev ChanWinWritePost (tags : TypeEnv) (m m' : Mem) (ch out : Val) (r : UInt64) : Prop :=
  (ch = .null ∧ r = 0) ∨
  (ch ≠ .null ∧
    (∃ w : BitVec 32, readPath? tags m ch "_LIBSSH2_CHANNEL" ["local", "window_size"] = some (.int .u32 w) ∧
      r.toNat = w.toNat) ∧
    (out = .null ∨ ∃ wi : BitVec 32,
      readPath? tags m ch "_LIBSSH2_CHANNEL" ["local", "window_size_initial"] = some (.int .u32 wi) ∧
      readU64? m' out = some wi.toNat))

c_spec_lib C99.Spec
c_spec_pred opt_chan_rd [tags, m] := Libssh2.Channel.OptChanRd
c_spec_pred opt_chan_win_pre [tags, owned, m] := Libssh2.Spec.OptChanWinPre
c_spec_pred chan_exit_status_post [tags, m'] := Libssh2.Channel.ChanExitStatusPost
c_spec_pred chan_has_exit_post [tags, m'] := Libssh2.Channel.ChanHasExitPost
c_spec_pred chan_win_write_post [tags, m, m'] := Libssh2.Channel.ChanWinWritePost

c_tu_begin sourceTU "src/channel.c"


c_typedef unsigned long size_t;

c_typedef unsigned char __uint8_t;

c_typedef unsigned int __uint32_t;

c_typedef long __time_t;

c_typedef long __ssize_t;

c_typedef __ssize_t ssize_t;

c_pp "extern int snprintf(char *restrict, size_t, const char *restrict, ...) __attribute__((nothrow));"
c_proto extern int snprintf(char * __s, size_t __maxlen, const char * __format, ...);

c_pp "extern void * memcpy(void *restrict, const void *restrict, size_t) __attribute__((nothrow, nonnull(1, 2)));"
c_proto extern void * memcpy(void * __dest, const void * __src, size_t __n);

c_pp "extern void * memset(void *, int, size_t) __attribute__((nothrow, nonnull(1)));"
c_proto extern void * memset(void * __s, int __c, size_t __n);

c_pp "extern unsigned long strlen(const char *) __attribute__((nothrow, pure, nonnull(1)));"
c_proto extern unsigned long strlen(const char * __s);

c_typedef __time_t time_t;

c_struct iovec {
  void * iov_base;
  size_t iov_len;
};

c_typedef __uint8_t uint8_t;

c_typedef __uint32_t uint32_t;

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
c_proto int libssh2_session_last_errno(LIBSSH2_SESSION * session);

c_proto LIBSSH2_CHANNEL * libssh2_channel_open_ex(LIBSSH2_SESSION * session, const char * channel_type, unsigned int channel_type_len, unsigned int window_size, unsigned int packet_size, const char * message, unsigned int message_len);

c_proto LIBSSH2_CHANNEL * libssh2_channel_direct_tcpip_ex(LIBSSH2_SESSION * session, const char * host, int port, const char * shost, int sport);

c_proto LIBSSH2_CHANNEL * libssh2_channel_direct_streamlocal_ex(LIBSSH2_SESSION * session, const char * socket_path, const char * shost, int sport);

c_proto LIBSSH2_LISTENER * libssh2_channel_forward_listen_ex(LIBSSH2_SESSION * session, const char * host, int port, int * bound_port, int queue_maxsize);

c_proto int libssh2_channel_forward_cancel(LIBSSH2_LISTENER * listener);

c_proto LIBSSH2_CHANNEL * libssh2_channel_forward_accept(LIBSSH2_LISTENER * listener);

c_proto int libssh2_channel_setenv_ex(LIBSSH2_CHANNEL * channel, const char * varname, unsigned int varname_len, const char * value, unsigned int value_len);

c_proto int libssh2_channel_request_auth_agent(LIBSSH2_CHANNEL * channel);

c_proto int libssh2_channel_request_pty_ex(LIBSSH2_CHANNEL * channel, const char * term, unsigned int term_len, const char * modes, unsigned int modes_len, int width, int height, int width_px, int height_px);

c_proto int libssh2_channel_request_pty_size_ex(LIBSSH2_CHANNEL * channel, int width, int height, int width_px, int height_px);

c_proto int libssh2_channel_x11_req_ex(LIBSSH2_CHANNEL * channel, int single_connection, const char * auth_proto, const char * auth_cookie, int screen_number);

c_proto int libssh2_channel_signal_ex(LIBSSH2_CHANNEL * channel, const char * signame, size_t signame_len);

c_proto int libssh2_channel_process_startup(LIBSSH2_CHANNEL * channel, const char * request, unsigned int request_len, const char * message, unsigned int message_len);

c_proto ssize_t libssh2_channel_read_ex(LIBSSH2_CHANNEL * channel, int stream_id, char * buf, size_t buflen);

c_proto unsigned long libssh2_channel_window_read_ex(LIBSSH2_CHANNEL * channel, unsigned long * read_avail, unsigned long * window_size_initial);

c_proto unsigned long libssh2_channel_receive_window_adjust(LIBSSH2_CHANNEL * channel, unsigned long adjustment, unsigned char force);

c_proto int libssh2_channel_receive_window_adjust2(LIBSSH2_CHANNEL * channel, unsigned long adjustment, unsigned char force, unsigned int * storewindow);

c_proto ssize_t libssh2_channel_write_ex(LIBSSH2_CHANNEL * channel, int stream_id, const char * buf, size_t buflen);

c_proto unsigned long libssh2_channel_window_write_ex(LIBSSH2_CHANNEL * channel, unsigned long * window_size_initial);

c_proto void libssh2_channel_set_blocking(LIBSSH2_CHANNEL * channel, int blocking);

c_proto void libssh2_channel_handle_extended_data(LIBSSH2_CHANNEL * channel, int ignore_mode);

c_proto int libssh2_channel_handle_extended_data2(LIBSSH2_CHANNEL * channel, int ignore_mode);

c_proto int libssh2_channel_flush_ex(LIBSSH2_CHANNEL * channel, int streamid);

c_proto int libssh2_channel_get_exit_status(LIBSSH2_CHANNEL * channel);

c_proto int libssh2_channel_has_exit_status(LIBSSH2_CHANNEL * channel);

c_proto int libssh2_channel_get_exit_signal(LIBSSH2_CHANNEL * channel, char * * exitsignal, size_t * exitsignal_len, char * * errmsg, size_t * errmsg_len, char * * langtag, size_t * langtag_len);

c_proto int libssh2_channel_send_eof(LIBSSH2_CHANNEL * channel);

c_proto int libssh2_channel_eof(LIBSSH2_CHANNEL * channel);

c_proto int libssh2_channel_wait_eof(LIBSSH2_CHANNEL * channel);

c_proto int libssh2_channel_close(LIBSSH2_CHANNEL * channel);

c_proto int libssh2_channel_wait_closed(LIBSSH2_CHANNEL * channel);

c_proto int libssh2_channel_free(LIBSSH2_CHANNEL * channel);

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

c_proto int ssh2_err(LIBSSH2_SESSION * session, int errcode, const char * errmsg);

c_proto void ssh2_list_add(struct list_head * head, struct list_node * entry);

c_proto void * ssh2_list_first(struct list_head * head);

c_proto void * ssh2_list_next(struct list_node * node);

c_proto void ssh2_list_remove(struct list_node * entry);

c_proto uint32_t ssh2_ntohu32(const unsigned char * buf);

c_proto void ssh2_htonu32(unsigned char * buf, uint32_t value);

c_proto void ssh2_store_u32(unsigned char * * buf, uint32_t value);

c_proto int ssh2_store_str(unsigned char * * buf, const void * str, size_t len);

c_proto void * ssh2_calloc(LIBSSH2_SESSION * session, size_t size);

c_fwd struct bignum_st;

c_typedef struct bignum_st BIGNUM;

c_fwd struct bignum_ctx;

c_typedef struct bignum_ctx BN_CTX;

c_fwd struct evp_cipher_st;

c_typedef struct evp_cipher_st EVP_CIPHER;

c_fwd struct evp_pkey_st;

c_typedef struct evp_pkey_st EVP_PKEY;

c_proto int ssh2_random(unsigned char * buf, size_t len);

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

c_proto int ssh2_channel_receive_window_adjust(LIBSSH2_CHANNEL * channel, uint32_t adjustment, unsigned char force, unsigned int * store);

c_proto int ssh2_channel_flush(LIBSSH2_CHANNEL * channel, int streamid);

c_proto int ssh2_channel_free(LIBSSH2_CHANNEL * channel);

c_proto int ssh2_channel_extended_data(LIBSSH2_CHANNEL * channel, int ignore_mode);

c_proto ssize_t ssh2_channel_write(LIBSSH2_CHANNEL * channel, int stream_id, const unsigned char * buf, size_t buflen);

c_proto LIBSSH2_CHANNEL * ssh2_channel_open(LIBSSH2_SESSION * session, const char * channel_type, uint32_t channel_type_len, uint32_t window_size, uint32_t packet_size, const unsigned char * message, size_t message_len);

c_proto int ssh2_channel_process_startup(LIBSSH2_CHANNEL * channel, const char * request, size_t request_len, const char * message, size_t message_len);

c_proto ssize_t ssh2_channel_read(LIBSSH2_CHANNEL * channel, int stream_id, char * buf, size_t buflen);

c_proto uint32_t ssh2_channel_nextid(LIBSSH2_SESSION * session);

c_proto LIBSSH2_CHANNEL * ssh2_channel_locate(LIBSSH2_SESSION * session, uint32_t channel_id);

c_proto size_t ssh2_channel_packet_data_len(LIBSSH2_CHANNEL * channel, int stream_id);

c_proto int ssh2_channel_close(LIBSSH2_CHANNEL * channel);

c_proto int ssh2_channel_forward_cancel(LIBSSH2_LISTENER * listener);

c_proto int ssh2_packet_ask(LIBSSH2_SESSION * session, unsigned char packet_type, unsigned char * * data, size_t * data_len, int match_ofs, const unsigned char * match_buf, size_t match_len);

c_proto int ssh2_packet_requirev(LIBSSH2_SESSION * session, const unsigned char * packet_types, unsigned char * * data, size_t * data_len, int match_ofs, const unsigned char * match_buf, size_t match_len, struct packet_requirev_state * state);

c_proto int ssh2_transport_send(LIBSSH2_SESSION * session, const unsigned char * data, size_t data_len, const unsigned char * data2, size_t data2_len);

c_proto int ssh2_transport_read(LIBSSH2_SESSION * session);

c_proto int ssh2_wait_socket(LIBSSH2_SESSION * session, libssh2_int64_t start_time);

c_proto int ssh2_session_set_blocking(LIBSSH2_SESSION * session, int blocking);

c_fn uint32_t ssh2_channel_nextid(LIBSSH2_SESSION * session) {
  uint32_t id = session->next_channel;
  LIBSSH2_CHANNEL * channel;
  channel = ssh2_list_first(&session->channels);
  while (channel) {
    if (channel->local.id > id)
      id = channel->local.id;
    channel = ssh2_list_next(&channel->node);
  }
  session->next_channel = id + 1;
  do {
  } while (0);
  return id;
}

c_fn LIBSSH2_CHANNEL * ssh2_channel_locate(LIBSSH2_SESSION * session, uint32_t channel_id) {
  LIBSSH2_CHANNEL * channel;
  LIBSSH2_LISTENER * l;
  for (channel = ssh2_list_first(&session->channels); channel; channel = ssh2_list_next(&channel->node)) {
    if (channel->local.id == channel_id)
      return channel;
  }
  for (l = ssh2_list_first(&session->listeners); l; l = ssh2_list_next(&l->node)) {
    for (channel = ssh2_list_first(&l->queue); channel; channel = ssh2_list_next(&channel->node)) {
      if (channel->local.id == channel_id)
        return channel;
    }
  }
  return ((void *)0);
}

c_fn LIBSSH2_CHANNEL * ssh2_channel_open(LIBSSH2_SESSION * session, const char * channel_type, uint32_t channel_type_len, uint32_t window_size, uint32_t packet_size, const unsigned char * message, size_t message_len) {
  static const unsigned char reply_codes[3] = { 91, 92, 0 };
  unsigned char * s;
  int rc;
  if (session->open_state == ssh2_NB_state_idle) {
    session->open_channel = ((void *)0);
    session->open_packet = ((void *)0);
    session->open_data = ((void *)0);
    session->open_packet_len = channel_type_len + 17;
    session->open_local_channel = ssh2_channel_nextid(session);
    memset(&session->open_packet_requirev_state, 0, (sizeof((session->open_packet_requirev_state))));
    do {
    } while (0);
    session->open_channel = ssh2_calloc(session, (sizeof(LIBSSH2_CHANNEL)));
    if (!session->open_channel) {
      ssh2_err(session, (-6), "Unable to allocate space for channel data");
      return ((void *)0);
    }
    session->open_channel->channel_type_len = channel_type_len;
    session->open_channel->channel_type = (session)->alloc(channel_type_len, &(session)->abstract);
    if (!session->open_channel->channel_type) {
      ssh2_err(session, (-6), "Failed allocating memory for channel type name");
      do {
        (session)->free(session->open_channel, &(session)->abstract);
        (session->open_channel) = ((void *)0);
      } while (0);
      return ((void *)0);
    }
    memcpy(session->open_channel->channel_type, channel_type, channel_type_len);
    session->open_channel->local.id = session->open_local_channel;
    session->open_channel->remote.window_size = window_size;
    session->open_channel->remote.window_size_initial = window_size;
    session->open_channel->remote.packet_size = packet_size;
    session->open_channel->session = session;
    ssh2_list_add(&session->channels, &session->open_channel->node);
    s = session->open_packet = (session)->alloc(session->open_packet_len, &(session)->abstract);
    if (!session->open_packet) {
      ssh2_err(session, (-6), "Unable to allocate temporary space for packet");
      goto channel_error;
    }
    *(s++) = 90;
    ssh2_store_str(&s, channel_type, channel_type_len);
    ssh2_store_u32(&s, session->open_local_channel);
    ssh2_store_u32(&s, window_size);
    ssh2_store_u32(&s, packet_size);
    session->open_state = ssh2_NB_state_created;
  }
  if (session->open_state == ssh2_NB_state_created) {
    rc = ssh2_transport_send(session, session->open_packet, session->open_packet_len, message, message_len);
    if (rc == (-37)) {
      ssh2_err(session, rc, "Would block sending channel-open request");
      return ((void *)0);
    } else
      if (rc) {
        ssh2_err(session, rc, "Unable to send channel-open request");
        goto channel_error;
      }
    session->open_state = ssh2_NB_state_sent;
  }
  if (session->open_state == ssh2_NB_state_sent) {
    rc = ssh2_packet_requirev(session, reply_codes, &session->open_data, &session->open_data_len, 1, session->open_packet + 5 + channel_type_len, 4, &session->open_packet_requirev_state);
    if (rc == (-37)) {
      ssh2_err(session, (-37), "Would block");
      return ((void *)0);
    } else
      if (rc) {
        ssh2_err(session, rc, "Unexpected error");
        goto channel_error;
      }
    if (session->open_data_len < 1) {
      ssh2_err(session, (-14), "Unexpected packet size");
      goto channel_error;
    }
    if (session->open_data[0] == 91) {
      if (session->open_data_len < 17) {
        ssh2_err(session, (-14), "Unexpected packet size");
        goto channel_error;
      }
      packet_size = ssh2_ntohu32(session->open_data + 13);
      if (!packet_size) {
        ssh2_err(session, (-21), "Invalid packet size received from server");
        goto channel_error;
      }
      session->open_channel->remote.id = ssh2_ntohu32(session->open_data + 5);
      session->open_channel->local.window_size = ssh2_ntohu32(session->open_data + 9);
      session->open_channel->local.window_size_initial = ssh2_ntohu32(session->open_data + 9);
      session->open_channel->local.packet_size = packet_size;
      do {
      } while (0);
      do {
        (session)->free(session->open_packet, &(session)->abstract);
        (session->open_packet) = ((void *)0);
      } while (0);
      do {
        (session)->free(session->open_data, &(session)->abstract);
        (session->open_data) = ((void *)0);
      } while (0);
      session->open_state = ssh2_NB_state_idle;
      return session->open_channel;
    }
    if (session->open_data[0] == 92) {
      unsigned int reason_code;
      if (session->open_data_len < 9) {
        ssh2_err(session, (-14), "Unexpected packet size");
        goto channel_error;
      }
      reason_code = ssh2_ntohu32(session->open_data + 5);
      switch (reason_code) {
      case 1:
        ssh2_err(session, (-21), "Channel open failure (administratively prohibited)");
      break;
      case 2:
        ssh2_err(session, (-21), "Channel open failure (connect failed)");
      break;
      case 3:
        ssh2_err(session, (-21), "Channel open failure (unknown channel type)");
      break;
      case 4:
        ssh2_err(session, (-21), "Channel open failure (resource shortage)");
      break;
      default:
        ssh2_err(session, (-21), "Channel open failure");
      }
    }
  }
  channel_error:
  if (session->open_data)
    do {
      (session)->free(session->open_data, &(session)->abstract);
      (session->open_data) = ((void *)0);
    } while (0);
  if (session->open_packet)
    do {
      (session)->free(session->open_packet, &(session)->abstract);
      (session->open_packet) = ((void *)0);
    } while (0);
  if (session->open_channel) {
    unsigned char channel_id[4];
    (session)->free(session->open_channel->channel_type, &(session)->abstract);
    ssh2_list_remove(&session->open_channel->node);
    ssh2_htonu32(channel_id, session->open_channel->local.id);
    while (ssh2_packet_ask(session, 94, &session->open_data, &session->open_data_len, 1, channel_id, 4) >= 0 || ssh2_packet_ask(session, 95, &session->open_data, &session->open_data_len, 1, channel_id, 4) >= 0) {
      do {
        (session)->free(session->open_data, &(session)->abstract);
        (session->open_data) = ((void *)0);
      } while (0);
    }
    do {
      (session)->free(session->open_channel, &(session)->abstract);
      (session->open_channel) = ((void *)0);
    } while (0);
  }
  session->open_state = ssh2_NB_state_idle;
  return ((void *)0);
}

c_fn LIBSSH2_CHANNEL * libssh2_channel_open_ex(LIBSSH2_SESSION * session, const char * channel_type, unsigned int channel_type_len, unsigned int window_size, unsigned int packet_size, const char * message, unsigned int message_len) {
  LIBSSH2_CHANNEL * ptr;
  if (!session)
    return ((void *)0);
  do {
    libssh2_int64_t entry_time = ssh2_now();
    int rc;
    do {
      (ptr) = (ssh2_channel_open(session, channel_type, channel_type_len, window_size, packet_size, (const unsigned char *)message, message_len));
      if (!(session) || !(session)->api_block_mode || (ptr) || libssh2_session_last_errno(session) != (-37))
        break;
      (rc) = ssh2_wait_socket(session, entry_time);
    } while (!(rc));
  } while (0);
  return ptr;
}

c_fn static LIBSSH2_CHANNEL * channel_direct_tcpip(LIBSSH2_SESSION * session, const char * host, int port, const char * shost, int sport) {
  LIBSSH2_CHANNEL * channel;
  unsigned char * s;
  if (session->direct_state == ssh2_NB_state_idle) {
    session->direct_host_len = strlen(host);
    session->direct_shost_len = strlen(shost);
    session->direct_message_len = session->direct_host_len + session->direct_shost_len + 16;
    do {
    } while (0);
    s = session->direct_message = (session)->alloc(session->direct_message_len, &(session)->abstract);
    if (!session->direct_message) {
      ssh2_err(session, (-6), "Unable to allocate memory for direct-tcpip connection");
      return ((void *)0);
    }
    ssh2_store_str(&s, host, session->direct_host_len);
    ssh2_store_u32(&s, port);
    ssh2_store_str(&s, shost, session->direct_shost_len);
    ssh2_store_u32(&s, sport);
  }
  channel = ssh2_channel_open(session, "direct-tcpip", (sizeof(("direct-tcpip"))) - 1, (2 * 1024 * 1024), 32768, session->direct_message, session->direct_message_len);
  if (!channel && libssh2_session_last_errno(session) == (-37)) {
    session->direct_state = ssh2_NB_state_created;
    return ((void *)0);
  }
  session->direct_state = ssh2_NB_state_idle;
  do {
    (session)->free(session->direct_message, &(session)->abstract);
    (session->direct_message) = ((void *)0);
  } while (0);
  return channel;
}

c_fn LIBSSH2_CHANNEL * libssh2_channel_direct_tcpip_ex(LIBSSH2_SESSION * session, const char * host, int port, const char * shost, int sport) {
  LIBSSH2_CHANNEL * ptr;
  if (!session)
    return ((void *)0);
  do {
    libssh2_int64_t entry_time = ssh2_now();
    int rc;
    do {
      (ptr) = (channel_direct_tcpip(session, host, port, shost, sport));
      if (!(session) || !(session)->api_block_mode || (ptr) || libssh2_session_last_errno(session) != (-37))
        break;
      (rc) = ssh2_wait_socket(session, entry_time);
    } while (!(rc));
  } while (0);
  return ptr;
}

c_fn static LIBSSH2_CHANNEL * channel_direct_streamlocal(LIBSSH2_SESSION * session, const char * socket_path, const char * shost, int sport) {
  LIBSSH2_CHANNEL * channel;
  unsigned char * s;
  if (session->direct_state == ssh2_NB_state_idle) {
    session->direct_host_len = strlen(socket_path);
    session->direct_shost_len = strlen(shost);
    session->direct_message_len = session->direct_host_len + session->direct_shost_len + 12;
    do {
    } while (0);
    s = session->direct_message = (session)->alloc(session->direct_message_len, &(session)->abstract);
    if (!session->direct_message) {
      ssh2_err(session, (-6), "Unable to allocate memory for direct-streamlocal connection");
      return ((void *)0);
    }
    ssh2_store_str(&s, socket_path, session->direct_host_len);
    ssh2_store_str(&s, shost, session->direct_shost_len);
    ssh2_store_u32(&s, sport);
  }
  channel = ssh2_channel_open(session, "direct-streamlocal@openssh.com", (sizeof(("direct-streamlocal@openssh.com"))) - 1, (2 * 1024 * 1024), 32768, session->direct_message, session->direct_message_len);
  if (!channel && libssh2_session_last_errno(session) == (-37)) {
    session->direct_state = ssh2_NB_state_created;
    return ((void *)0);
  }
  session->direct_state = ssh2_NB_state_idle;
  do {
    (session)->free(session->direct_message, &(session)->abstract);
    (session->direct_message) = ((void *)0);
  } while (0);
  return channel;
}

c_fn LIBSSH2_CHANNEL * libssh2_channel_direct_streamlocal_ex(LIBSSH2_SESSION * session, const char * socket_path, const char * shost, int sport) {
  LIBSSH2_CHANNEL * ptr;
  if (!session)
    return ((void *)0);
  do {
    libssh2_int64_t entry_time = ssh2_now();
    int rc;
    do {
      (ptr) = (channel_direct_streamlocal(session, socket_path, shost, sport));
      if (!(session) || !(session)->api_block_mode || (ptr) || libssh2_session_last_errno(session) != (-37))
        break;
      (rc) = ssh2_wait_socket(session, entry_time);
    } while (!(rc));
  } while (0);
  return ptr;
}

c_fn static LIBSSH2_LISTENER * channel_forward_listen(LIBSSH2_SESSION * session, const char * host, int port, int * bound_port, int queue_maxsize) {
  static const unsigned char reply_codes[3] = { 81, 82, 0 };
  unsigned char * s;
  int rc;
  if (!host)
    host = "0.0.0.0";
  if (session->fwdLstn_state == ssh2_NB_state_idle) {
    session->fwdLstn_host_len = (uint32_t)strlen(host);
    session->fwdLstn_packet_len = session->fwdLstn_host_len + (uint32_t)((sizeof(("tcpip-forward"))) - 1) + 14;
    memset(&session->fwdLstn_packet_requirev_state, 0, (sizeof((session->fwdLstn_packet_requirev_state))));
    do {
    } while (0);
    s = session->fwdLstn_packet = (session)->alloc(session->fwdLstn_packet_len, &(session)->abstract);
    if (!session->fwdLstn_packet) {
      ssh2_err(session, (-6), "Unable to allocate memory for tcpip-forward packet");
      return ((void *)0);
    }
    *(s++) = 80;
    ssh2_store_str(&s, "tcpip-forward", (sizeof(("tcpip-forward"))) - 1);
    *(s++) = 1;
    ssh2_store_str(&s, host, session->fwdLstn_host_len);
    ssh2_store_u32(&s, port);
    session->fwdLstn_state = ssh2_NB_state_created;
  }
  if (session->fwdLstn_state == ssh2_NB_state_created) {
    rc = ssh2_transport_send(session, session->fwdLstn_packet, session->fwdLstn_packet_len, ((void *)0), 0);
    if (rc == (-37)) {
      ssh2_err(session, (-37), "Would block sending global-request packet for forward listen request");
      return ((void *)0);
    } else
      if (rc) {
        ssh2_err(session, (-7), "Unable to send global-request packet for forward listen request");
        do {
          (session)->free(session->fwdLstn_packet, &(session)->abstract);
          (session->fwdLstn_packet) = ((void *)0);
        } while (0);
        session->fwdLstn_state = ssh2_NB_state_idle;
        return ((void *)0);
      }
    do {
      (session)->free(session->fwdLstn_packet, &(session)->abstract);
      (session->fwdLstn_packet) = ((void *)0);
    } while (0);
    session->fwdLstn_state = ssh2_NB_state_sent;
  }
  if (session->fwdLstn_state == ssh2_NB_state_sent) {
    unsigned char * data;
    size_t data_len;
    rc = ssh2_packet_requirev(session, reply_codes, &data, &data_len, 0, ((void *)0), 0, &session->fwdLstn_packet_requirev_state);
    if (rc == (-37)) {
      ssh2_err(session, (-37), "Would block");
      return ((void *)0);
    } else
      if (rc || data_len < 1) {
        ssh2_err(session, (-14), "Unknown");
        session->fwdLstn_state = ssh2_NB_state_idle;
        return ((void *)0);
      }
    if (data[0] == 81) {
      LIBSSH2_LISTENER * listener;
      listener = ssh2_calloc(session, (sizeof(LIBSSH2_LISTENER)));
      if (!listener)
        ssh2_err(session, (-6), "Unable to allocate memory for listener queue");
      else {
        listener->host = (session)->alloc(session->fwdLstn_host_len + 1, &(session)->abstract);
        if (!listener->host) {
          ssh2_err(session, (-6), "Unable to allocate memory for listener queue");
          do {
            (session)->free(listener, &(session)->abstract);
            (listener) = ((void *)0);
          } while (0);
        } else {
          listener->session = session;
          memcpy(listener->host, host, session->fwdLstn_host_len);
          listener->host[session->fwdLstn_host_len] = '\x00';
          if (data_len >= 5 && !port) {
            listener->port = ssh2_ntohu32(data + 1);
            do {
            } while (0);
          } else
            listener->port = port;
          listener->queue_size = 0;
          listener->queue_maxsize = queue_maxsize;
          ssh2_list_add(&session->listeners, &listener->node);
          if (bound_port)
            *bound_port = listener->port;
        }
      }
      (session)->free(data, &(session)->abstract);
      session->fwdLstn_state = ssh2_NB_state_idle;
      return listener;
    } else
      if (data[0] == 82) {
        (session)->free(data, &(session)->abstract);
        ssh2_err(session, (-32), "Unable to complete request for forward-listen");
        session->fwdLstn_state = ssh2_NB_state_idle;
        return ((void *)0);
      }
  }
  session->fwdLstn_state = ssh2_NB_state_idle;
  return ((void *)0);
}

c_fn LIBSSH2_LISTENER * libssh2_channel_forward_listen_ex(LIBSSH2_SESSION * session, const char * host, int port, int * bound_port, int queue_maxsize) {
  LIBSSH2_LISTENER * ptr;
  if (!session)
    return ((void *)0);
  do {
    libssh2_int64_t entry_time = ssh2_now();
    int rc;
    do {
      (ptr) = (channel_forward_listen(session, host, port, bound_port, queue_maxsize));
      if (!(session) || !(session)->api_block_mode || (ptr) || libssh2_session_last_errno(session) != (-37))
        break;
      (rc) = ssh2_wait_socket(session, entry_time);
    } while (!(rc));
  } while (0);
  return ptr;
}

c_fn int ssh2_channel_forward_cancel(LIBSSH2_LISTENER * listener) {
  LIBSSH2_SESSION * session = listener->session;
  LIBSSH2_CHANNEL * queued;
  unsigned char * packet;
  unsigned char * s;
  size_t host_len = strlen(listener->host);
  size_t packet_len = host_len + 14 + (sizeof(("cancel-tcpip-forward"))) - 1;
  int rc;
  int retcode = 0;
  if (listener->chanFwdCncl_state == ssh2_NB_state_idle) {
    do {
    } while (0);
    s = packet = (session)->alloc(packet_len, &(session)->abstract);
    if (!packet) {
      ssh2_err(session, (-6), "Unable to allocate memory for cancel-tcpip-forward packet");
      return (-6);
    }
    *(s++) = 80;
    ssh2_store_str(&s, "cancel-tcpip-forward", (sizeof(("cancel-tcpip-forward"))) - 1);
    *(s++) = 0;
    ssh2_store_str(&s, listener->host, host_len);
    ssh2_store_u32(&s, listener->port);
    listener->chanFwdCncl_state = ssh2_NB_state_created;
  } else
    packet = listener->chanFwdCncl_data;
  if (listener->chanFwdCncl_state == ssh2_NB_state_created) {
    rc = ssh2_transport_send(session, packet, packet_len, ((void *)0), 0);
    if (rc == (-37)) {
      ssh2_err(session, rc, "Would block sending forward request");
      listener->chanFwdCncl_data = packet;
      return rc;
    } else
      if (rc) {
        ssh2_err(session, (-7), "Unable to send global-request packet for forward listen request");
        listener->chanFwdCncl_state = ssh2_NB_state_sent;
        retcode = (-7);
      }
    (session)->free(packet, &(session)->abstract);
    listener->chanFwdCncl_state = ssh2_NB_state_sent;
  }
  queued = ssh2_list_first(&listener->queue);
  while (queued) {
    LIBSSH2_CHANNEL * next = ssh2_list_next(&queued->node);
    rc = ssh2_channel_free(queued);
    if (rc == (-37))
      return rc;
    queued = next;
  }
  (session)->free(listener->host, &(session)->abstract);
  ssh2_list_remove(&listener->node);
  (session)->free(listener, &(session)->abstract);
  return retcode;
}

c_fn int libssh2_channel_forward_cancel(LIBSSH2_LISTENER * listener) {
  int rc;
  if (!listener)
    return (-39);
  do {
    libssh2_int64_t entry_time = ssh2_now();
    do {
      (rc) = (ssh2_channel_forward_cancel(listener));
      if (((rc) != (-37)) || !(listener->session) || !(listener->session)->api_block_mode)
        break;
      (rc) = ssh2_wait_socket(listener->session, entry_time);
    } while (!(rc));
  } while (0);
  return rc;
}

c_fn static LIBSSH2_CHANNEL * channel_forward_accept(LIBSSH2_LISTENER * listener) {
  int rc;
  do {
    rc = ssh2_transport_read(listener->session);
  } while (rc > 0);
  if (ssh2_list_first(&listener->queue)) {
    LIBSSH2_CHANNEL * channel = ssh2_list_first(&listener->queue);
    ssh2_list_remove(&channel->node);
    listener->queue_size.-;
    ssh2_list_add(&channel->session->channels, &channel->node);
    return channel;
  }
  if (rc == (-37))
    ssh2_err(listener->session, (-37), "Would block waiting for packet");
  else
    ssh2_err(listener->session, (-23), "Channel not found");
  return ((void *)0);
}

c_fn LIBSSH2_CHANNEL * libssh2_channel_forward_accept(LIBSSH2_LISTENER * listener) {
  LIBSSH2_CHANNEL * ptr;
  if (!listener)
    return ((void *)0);
  do {
    libssh2_int64_t entry_time = ssh2_now();
    int rc;
    do {
      (ptr) = (channel_forward_accept(listener));
      if (!(listener->session) || !(listener->session)->api_block_mode || (ptr) || libssh2_session_last_errno(listener->session) != (-37))
        break;
      (rc) = ssh2_wait_socket(listener->session, entry_time);
    } while (!(rc));
  } while (0);
  return ptr;
}

c_fn static int channel_setenv(LIBSSH2_CHANNEL * channel, const char * varname, unsigned int varname_len, const char * value, unsigned int value_len) {
  static const unsigned char reply_codes[3] = { 99, 100, 0 };
  LIBSSH2_SESSION * session = channel->session;
  unsigned char * s;
  unsigned char * data;
  size_t data_len;
  int rc;
  if (channel->setenv_state == ssh2_NB_state_idle) {
    if (varname_len > (4294967295U) - 21 || value_len > (4294967295U) - 21 - varname_len)
      return ssh2_err(session, (-41), "Environment variable name or value too large");
    channel->setenv_packet_len = varname_len + value_len + 21;
    memset(&channel->setenv_packet_requirev_state, 0, (sizeof((channel->setenv_packet_requirev_state))));
    do {
    } while (0);
    s = channel->setenv_packet = (session)->alloc(channel->setenv_packet_len, &(session)->abstract);
    if (!channel->setenv_packet)
      return ssh2_err(session, (-6), "Unable to allocate memory for setenv packet");
    *(s++) = 98;
    ssh2_store_u32(&s, channel->remote.id);
    ssh2_store_str(&s, "env", (sizeof(("env"))) - 1);
    *(s++) = 1;
    ssh2_store_str(&s, varname, varname_len);
    ssh2_store_str(&s, value, value_len);
    channel->setenv_state = ssh2_NB_state_created;
  }
  if (channel->setenv_state == ssh2_NB_state_created) {
    rc = ssh2_transport_send(session, channel->setenv_packet, channel->setenv_packet_len, ((void *)0), 0);
    if (rc == (-37)) {
      ssh2_err(session, rc, "Would block sending setenv request");
      return rc;
    } else
      if (rc) {
        do {
          (session)->free(channel->setenv_packet, &(session)->abstract);
          (channel->setenv_packet) = ((void *)0);
        } while (0);
        channel->setenv_state = ssh2_NB_state_idle;
        return ssh2_err(session, (-7), "Unable to send channel-request packet for setenv request");
      }
    do {
      (session)->free(channel->setenv_packet, &(session)->abstract);
      (channel->setenv_packet) = ((void *)0);
    } while (0);
    ssh2_htonu32(channel->setenv_local_channel, channel->local.id);
    channel->setenv_state = ssh2_NB_state_sent;
  }
  if (channel->setenv_state == ssh2_NB_state_sent) {
    rc = ssh2_packet_requirev(session, reply_codes, &data, &data_len, 1, channel->setenv_local_channel, 4, &channel->setenv_packet_requirev_state);
    if (rc == (-37))
      return rc;
    if (rc) {
      channel->setenv_state = ssh2_NB_state_idle;
      return ssh2_err(session, rc, "Failed getting response for channel-setenv");
    } else
      if (data_len < 1) {
        channel->setenv_state = ssh2_NB_state_idle;
        return ssh2_err(session, (-14), "Unexpected packet size");
      }
    if (data[0] == 99) {
      (session)->free(data, &(session)->abstract);
      channel->setenv_state = ssh2_NB_state_idle;
      return 0;
    }
    (session)->free(data, &(session)->abstract);
  }
  channel->setenv_state = ssh2_NB_state_idle;
  return ssh2_err(session, (-22), "Unable to complete request for channel-setenv");
}

c_fn int libssh2_channel_setenv_ex(LIBSSH2_CHANNEL * channel, const char * varname, unsigned int varname_len, const char * value, unsigned int value_len) {
  int rc;
  if (!channel)
    return (-39);
  do {
    libssh2_int64_t entry_time = ssh2_now();
    do {
      (rc) = (channel_setenv(channel, varname, varname_len, value, value_len));
      if (((rc) != (-37)) || !(channel->session) || !(channel->session)->api_block_mode)
        break;
      (rc) = ssh2_wait_socket(channel->session, entry_time);
    } while (!(rc));
  } while (0);
  return rc;
}

c_fn static int channel_request_pty(LIBSSH2_CHANNEL * channel, const char * term, unsigned int term_len, const char * modes, unsigned int modes_len, int width, int height, int width_px, int height_px) {
  static const unsigned char reply_codes[3] = { 99, 100, 0 };
  LIBSSH2_SESSION * session = channel->session;
  unsigned char * s;
  int rc;
  if (channel->reqPTY_state == ssh2_NB_state_idle) {
    if (term_len > 256 || modes_len > 256 - term_len)
      return ssh2_err(session, (-34), "term + mode lengths too large");
    channel->reqPTY_packet_len = term_len + modes_len + 41;
    memset(&channel->reqPTY_packet_requirev_state, 0, (sizeof((channel->reqPTY_packet_requirev_state))));
    do {
    } while (0);
    s = channel->reqPTY_packet;
    *(s++) = 98;
    ssh2_store_u32(&s, channel->remote.id);
    ssh2_store_str(&s, "pty-req", (sizeof(("pty-req"))) - 1);
    *(s++) = 1;
    ssh2_store_str(&s, term, term_len);
    ssh2_store_u32(&s, width);
    ssh2_store_u32(&s, height);
    ssh2_store_u32(&s, width_px);
    ssh2_store_u32(&s, height_px);
    ssh2_store_str(&s, modes, modes_len);
    channel->reqPTY_state = ssh2_NB_state_created;
  }
  if (channel->reqPTY_state == ssh2_NB_state_created) {
    rc = ssh2_transport_send(session, channel->reqPTY_packet, channel->reqPTY_packet_len, ((void *)0), 0);
    if (rc == (-37)) {
      ssh2_err(session, rc, "Would block sending pty request");
      return rc;
    } else
      if (rc) {
        channel->reqPTY_state = ssh2_NB_state_idle;
        return ssh2_err(session, rc, "Unable to send pty-request packet");
      }
    ssh2_htonu32(channel->reqPTY_local_channel, channel->local.id);
    channel->reqPTY_state = ssh2_NB_state_sent;
  }
  if (channel->reqPTY_state == ssh2_NB_state_sent) {
    unsigned char * data;
    size_t data_len;
    unsigned char code;
    rc = ssh2_packet_requirev(session, reply_codes, &data, &data_len, 1, channel->reqPTY_local_channel, 4, &channel->reqPTY_packet_requirev_state);
    if (rc == (-37))
      return rc;
    else
      if (rc || data_len < 1) {
        channel->reqPTY_state = ssh2_NB_state_idle;
        return ssh2_err(session, (-14), "Failed to require the PTY packet");
      }
    code = data[0];
    (session)->free(data, &(session)->abstract);
    channel->reqPTY_state = ssh2_NB_state_idle;
    if (code == 99)
      return 0;
  }
  return ssh2_err(session, (-22), "Unable to complete request for channel request-pty");
}

c_fn static int channel_request_auth_agent(LIBSSH2_CHANNEL * channel, const char * request_str, int request_str_len) {
  static const unsigned char reply_codes[3] = { 99, 100, 0 };
  LIBSSH2_SESSION * session = channel->session;
  unsigned char * s;
  int rc;
  if (channel->req_auth_agent_state == ssh2_NB_state_idle) {
    if (request_str_len > 26)
      return ssh2_err(session, (-34), "request_str length too large");
    channel->req_auth_agent_packet_len = 10 + request_str_len;
    memset(&channel->req_auth_agent_requirev_state, 0, (sizeof((channel->req_auth_agent_requirev_state))));
    do {
    } while (0);
    s = channel->req_auth_agent_packet;
    *(s++) = 98;
    ssh2_store_u32(&s, channel->remote.id);
    ssh2_store_str(&s, request_str, request_str_len);
    *(s++) = 1;
    channel->req_auth_agent_state = ssh2_NB_state_created;
  }
  if (channel->req_auth_agent_state == ssh2_NB_state_created) {
    rc = ssh2_transport_send(session, channel->req_auth_agent_packet, channel->req_auth_agent_packet_len, ((void *)0), 0);
    if (rc == (-37)) {
      ssh2_err(session, rc, "Would block sending auth-agent request");
      return rc;
    } else
      if (rc) {
        channel->req_auth_agent_state = ssh2_NB_state_idle;
        return ssh2_err(session, rc, "Unable to send auth-agent request");
      }
    ssh2_htonu32(channel->req_auth_agent_local_channel, channel->local.id);
    channel->req_auth_agent_state = ssh2_NB_state_sent;
  }
  if (channel->req_auth_agent_state == ssh2_NB_state_sent) {
    unsigned char * data;
    size_t data_len;
    unsigned char code;
    rc = ssh2_packet_requirev(session, reply_codes, &data, &data_len, 1, channel->req_auth_agent_local_channel, 4, &channel->req_auth_agent_requirev_state);
    if (rc == (-37))
      return rc;
    else
      if (rc) {
        channel->req_auth_agent_state = ssh2_NB_state_idle;
        return ssh2_err(session, (-14), "Failed to request auth-agent");
      }
    code = data[0];
    (session)->free(data, &(session)->abstract);
    channel->req_auth_agent_state = ssh2_NB_state_idle;
    if (code == 99)
      return 0;
  }
  return ssh2_err(session, (-22), "Unable to complete request for auth-agent");
}

c_fn int libssh2_channel_request_auth_agent(LIBSSH2_CHANNEL * channel) {
  int rc;
  if (!channel)
    return (-39);
  rc = (-23);
  if (channel->req_auth_agent_try_state == ssh2_NB_state_idle) {
    do {
      libssh2_int64_t entry_time = ssh2_now();
      do {
        (rc) = (channel_request_auth_agent(channel, "auth-agent-req@openssh.com", 26));
        if (((rc) != (-37)) || !(channel->session) || !(channel->session)->api_block_mode)
          break;
        (rc) = ssh2_wait_socket(channel->session, entry_time);
      } while (!(rc));
    } while (0);
    if (rc != 0 && rc != (-37))
      channel->req_auth_agent_try_state = ssh2_NB_state_sent;
  }
  if (channel->req_auth_agent_try_state == ssh2_NB_state_sent) {
    do {
      libssh2_int64_t entry_time = ssh2_now();
      do {
        (rc) = (channel_request_auth_agent(channel, "auth-agent-req", 14));
        if (((rc) != (-37)) || !(channel->session) || !(channel->session)->api_block_mode)
          break;
        (rc) = ssh2_wait_socket(channel->session, entry_time);
      } while (!(rc));
    } while (0);
    if (rc != 0 && rc != (-37))
      channel->req_auth_agent_try_state = ssh2_NB_state_sent1;
  }
  if (rc == 0)
    channel->req_auth_agent_try_state = ssh2_NB_state_idle;
  return rc;
}

c_fn int libssh2_channel_request_pty_ex(LIBSSH2_CHANNEL * channel, const char * term, unsigned int term_len, const char * modes, unsigned int modes_len, int width, int height, int width_px, int height_px) {
  int rc;
  if (!channel)
    return (-39);
  do {
    libssh2_int64_t entry_time = ssh2_now();
    do {
      (rc) = (channel_request_pty(channel, term, term_len, modes, modes_len, width, height, width_px, height_px));
      if (((rc) != (-37)) || !(channel->session) || !(channel->session)->api_block_mode)
        break;
      (rc) = ssh2_wait_socket(channel->session, entry_time);
    } while (!(rc));
  } while (0);
  return rc;
}

c_fn static int channel_request_pty_size(LIBSSH2_CHANNEL * channel, int width, int height, int width_px, int height_px) {
  LIBSSH2_SESSION * session = channel->session;
  unsigned char * s;
  int rc;
  int retcode = (-14);
  if (channel->reqPTY_state == ssh2_NB_state_idle) {
    channel->reqPTY_packet_len = 39;
    memset(&channel->reqPTY_packet_requirev_state, 0, (sizeof((channel->reqPTY_packet_requirev_state))));
    do {
    } while (0);
    s = channel->reqPTY_packet;
    *(s++) = 98;
    ssh2_store_u32(&s, channel->remote.id);
    ssh2_store_str(&s, "window-change", (sizeof(("window-change"))) - 1);
    *(s++) = 0;
    ssh2_store_u32(&s, width);
    ssh2_store_u32(&s, height);
    ssh2_store_u32(&s, width_px);
    ssh2_store_u32(&s, height_px);
    channel->reqPTY_state = ssh2_NB_state_created;
  }
  if (channel->reqPTY_state == ssh2_NB_state_created) {
    rc = ssh2_transport_send(session, channel->reqPTY_packet, channel->reqPTY_packet_len, ((void *)0), 0);
    if (rc == (-37)) {
      ssh2_err(session, rc, "Would block sending window-change request");
      return rc;
    } else
      if (rc) {
        channel->reqPTY_state = ssh2_NB_state_idle;
        return ssh2_err(session, rc, "Unable to send window-change packet");
      }
    ssh2_htonu32(channel->reqPTY_local_channel, channel->local.id);
    retcode = 0;
  }
  channel->reqPTY_state = ssh2_NB_state_idle;
  return retcode;
}

c_fn int libssh2_channel_request_pty_size_ex(LIBSSH2_CHANNEL * channel, int width, int height, int width_px, int height_px) {
  int rc;
  if (!channel)
    return (-39);
  do {
    libssh2_int64_t entry_time = ssh2_now();
    do {
      (rc) = (channel_request_pty_size(channel, width, height, width_px, height_px));
      if (((rc) != (-37)) || !(channel->session) || !(channel->session)->api_block_mode)
        break;
      (rc) = ssh2_wait_socket(channel->session, entry_time);
    } while (!(rc));
  } while (0);
  return rc;
}

c_fn static int channel_x11_req(LIBSSH2_CHANNEL * channel, int single_connection, const char * auth_proto, const char * auth_cookie, int screen_number) {
  static const unsigned char reply_codes[3] = { 99, 100, 0 };
  LIBSSH2_SESSION * session = channel->session;
  unsigned char * s;
  size_t proto_len = auth_proto ? strlen(auth_proto) : ((sizeof(("MIT-MAGIC-COOKIE-1"))) - 1);
  size_t cookie_len = auth_cookie ? strlen(auth_cookie) : 32;
  int rc;
  if (channel->reqX11_state == ssh2_NB_state_idle) {
    channel->reqX11_packet_len = proto_len + cookie_len + 30;
    memset(&channel->reqX11_packet_requirev_state, 0, (sizeof((channel->reqX11_packet_requirev_state))));
    do {
    } while (0);
    s = channel->reqX11_packet = (session)->alloc(channel->reqX11_packet_len, &(session)->abstract);
    if (!channel->reqX11_packet)
      return ssh2_err(session, (-6), "Unable to allocate memory for x11-req");
    *(s++) = 98;
    ssh2_store_u32(&s, channel->remote.id);
    ssh2_store_str(&s, "x11-req", (sizeof(("x11-req"))) - 1);
    *(s++) = 1;
    *(s++) = single_connection ? 1 : 0;
    ssh2_store_str(&s, auth_proto ? auth_proto : "MIT-MAGIC-COOKIE-1", proto_len);
    ssh2_store_u32(&s, (uint32_t)cookie_len);
    if (auth_cookie) {
      memcpy(s, auth_cookie, cookie_len);
    } else {
      int i;
      unsigned char buffer[16];
      if (ssh2_random(buffer, 32 / 2))
        return ssh2_err(session, (-49), "Unable to get random bytes for x11-req cookie");
      for (i = 0; i < (32 / 2); i++)
        snprintf((char *)&s[i * 2], 3, "%02X", buffer[i]);
    }
    s += cookie_len;
    ssh2_store_u32(&s, screen_number);
    channel->reqX11_state = ssh2_NB_state_created;
  }
  if (channel->reqX11_state == ssh2_NB_state_created) {
    rc = ssh2_transport_send(session, channel->reqX11_packet, channel->reqX11_packet_len, ((void *)0), 0);
    if (rc == (-37)) {
      ssh2_err(session, rc, "Would block sending X11-req packet");
      return rc;
    }
    if (rc) {
      do {
        (session)->free(channel->reqX11_packet, &(session)->abstract);
        (channel->reqX11_packet) = ((void *)0);
      } while (0);
      channel->reqX11_state = ssh2_NB_state_idle;
      return ssh2_err(session, rc, "Unable to send x11-req packet");
    }
    do {
      (session)->free(channel->reqX11_packet, &(session)->abstract);
      (channel->reqX11_packet) = ((void *)0);
    } while (0);
    ssh2_htonu32(channel->reqX11_local_channel, channel->local.id);
    channel->reqX11_state = ssh2_NB_state_sent;
  }
  if (channel->reqX11_state == ssh2_NB_state_sent) {
    size_t data_len;
    unsigned char * data;
    unsigned char code;
    rc = ssh2_packet_requirev(session, reply_codes, &data, &data_len, 1, channel->reqX11_local_channel, 4, &channel->reqX11_packet_requirev_state);
    if (rc == (-37))
      return rc;
    else
      if (rc || data_len < 1) {
        channel->reqX11_state = ssh2_NB_state_idle;
        return ssh2_err(session, rc, "waiting for x11-req response packet");
      }
    code = data[0];
    (session)->free(data, &(session)->abstract);
    channel->reqX11_state = ssh2_NB_state_idle;
    if (code == 99)
      return 0;
  }
  return ssh2_err(session, (-22), "Unable to complete request for channel x11-req");
}

c_fn int libssh2_channel_x11_req_ex(LIBSSH2_CHANNEL * channel, int single_connection, const char * auth_proto, const char * auth_cookie, int screen_number) {
  int rc;
  if (!channel)
    return (-39);
  do {
    libssh2_int64_t entry_time = ssh2_now();
    do {
      (rc) = (channel_x11_req(channel, single_connection, auth_proto, auth_cookie, screen_number));
      if (((rc) != (-37)) || !(channel->session) || !(channel->session)->api_block_mode)
        break;
      (rc) = ssh2_wait_socket(channel->session, entry_time);
    } while (!(rc));
  } while (0);
  return rc;
}

c_fn int ssh2_channel_process_startup(LIBSSH2_CHANNEL * channel, const char * request, size_t request_len, const char * message, size_t message_len) {
  static const unsigned char reply_codes[3] = { 99, 100, 0 };
  LIBSSH2_SESSION * session = channel->session;
  unsigned char * s;
  int rc;
  if (channel->process_state == ssh2_NB_state_end)
    return ssh2_err(session, (-39), "Channel can not be reused");
  if (channel->process_state == ssh2_NB_state_idle) {
    channel->process_packet_len = request_len + 10;
    memset(&channel->process_packet_requirev_state, 0, (sizeof((channel->process_packet_requirev_state))));
    if (message)
      channel->process_packet_len += 4;
    do {
    } while (0);
    s = channel->process_packet = (session)->alloc(channel->process_packet_len, &(session)->abstract);
    if (!channel->process_packet)
      return ssh2_err(session, (-6), "Unable to allocate memory for channel-process request");
    *(s++) = 98;
    ssh2_store_u32(&s, channel->remote.id);
    ssh2_store_str(&s, request, request_len);
    *(s++) = 1;
    if (message)
      ssh2_store_u32(&s, (uint32_t)message_len);
    channel->process_state = ssh2_NB_state_created;
  }
  if (channel->process_state == ssh2_NB_state_created) {
    rc = ssh2_transport_send(session, channel->process_packet, channel->process_packet_len, (const unsigned char *)message, message_len);
    if (rc == (-37)) {
      ssh2_err(session, rc, "Would block sending channel request");
      return rc;
    } else
      if (rc) {
        do {
          (session)->free(channel->process_packet, &(session)->abstract);
          (channel->process_packet) = ((void *)0);
        } while (0);
        channel->process_state = ssh2_NB_state_end;
        return ssh2_err(session, rc, "Unable to send channel request");
      }
    do {
      (session)->free(channel->process_packet, &(session)->abstract);
      (channel->process_packet) = ((void *)0);
    } while (0);
    ssh2_htonu32(channel->process_local_channel, channel->local.id);
    channel->process_state = ssh2_NB_state_sent;
  }
  if (channel->process_state == ssh2_NB_state_sent) {
    unsigned char * data;
    size_t data_len;
    unsigned char code;
    rc = ssh2_packet_requirev(session, reply_codes, &data, &data_len, 1, channel->process_local_channel, 4, &channel->process_packet_requirev_state);
    if (rc == (-37))
      return rc;
    else
      if (rc || data_len < 1) {
        channel->process_state = ssh2_NB_state_end;
        return ssh2_err(session, rc, "Failed waiting for channel success");
      }
    code = data[0];
    (session)->free(data, &(session)->abstract);
    channel->process_state = ssh2_NB_state_end;
    if (code == 99)
      return 0;
  }
  return ssh2_err(session, (-22), "Unable to complete request for channel-process-startup");
}

c_fn int libssh2_channel_process_startup(LIBSSH2_CHANNEL * channel, const char * request, unsigned int request_len, const char * message, unsigned int message_len) {
  int rc;
  if (!channel)
    return (-39);
  do {
    libssh2_int64_t entry_time = ssh2_now();
    do {
      (rc) = (ssh2_channel_process_startup(channel, request, request_len, message, message_len));
      if (((rc) != (-37)) || !(channel->session) || !(channel->session)->api_block_mode)
        break;
      (rc) = ssh2_wait_socket(channel->session, entry_time);
    } while (!(rc));
  } while (0);
  return rc;
}

c_fn void libssh2_channel_set_blocking(LIBSSH2_CHANNEL * channel, int blocking) {
  if (channel)
    (void)ssh2_session_set_blocking(channel->session, blocking);
}

c_fn int ssh2_channel_flush(LIBSSH2_CHANNEL * channel, int streamid) {
  if (channel->flush_state == ssh2_NB_state_idle) {
    struct packet * packet = ssh2_list_first(&channel->session->packets);
    channel->flush_refund_bytes = 0;
    channel->flush_flush_bytes = 0;
    while (packet) {
      unsigned char packet_type;
      struct packet * next = ssh2_list_next(&packet->node);
      if (packet->data_len < 1) {
        packet = next;
        do {
        } while (0);
        continue;
      }
      packet_type = packet->data[0];
      if ((packet_type == 94 || packet_type == 95) && (packet->data_len >= 5 && ssh2_ntohu32(packet->data + 1) == channel->local.id)) {
        int packet_stream_id;
        if (packet_type == 94)
          packet_stream_id = 0;
        else
          if (packet->data_len >= 9)
            packet_stream_id = ssh2_ntohu32(packet->data + 5);
          else {
            channel->flush_state = ssh2_NB_state_idle;
            return ssh2_err(channel->session, (-14), "Unexpected packet length");
          }
        if (streamid == (-2) || (packet_type == 95 && (streamid == (-1) || streamid == packet_stream_id)) || (packet_type == 94 && streamid == 0)) {
          size_t bytes_to_flush = packet->data_len - packet->data_head;
          do {
          } while (0);
          channel->flush_refund_bytes += bytes_to_flush;
          channel->flush_flush_bytes += bytes_to_flush;
          (channel->session)->free(packet->data, &(channel->session)->abstract);
          ssh2_list_remove(&packet->node);
          (channel->session)->free(packet, &(channel->session)->abstract);
        }
      }
      packet = next;
    }
    channel->read_avail -= channel->flush_flush_bytes;
    channel->remote.window_size -= (uint32_t)channel->flush_flush_bytes;
    channel->flush_state = ssh2_NB_state_created;
  }
  if (channel->flush_refund_bytes) {
    int rc = ssh2_channel_receive_window_adjust(channel, (uint32_t)channel->flush_refund_bytes, 1, ((void *)0));
    if (rc == (-37))
      return rc;
  }
  channel->flush_state = ssh2_NB_state_idle;
  return (int)channel->flush_flush_bytes;
}

c_fn int libssh2_channel_flush_ex(LIBSSH2_CHANNEL * channel, int streamid) {
  int rc;
  if (!channel)
    return (-39);
  do {
    libssh2_int64_t entry_time = ssh2_now();
    do {
      (rc) = (ssh2_channel_flush(channel, streamid));
      if (((rc) != (-37)) || !(channel->session) || !(channel->session)->api_block_mode)
        break;
      (rc) = ssh2_wait_socket(channel->session, entry_time);
    } while (!(rc));
  } while (0);
  return rc;
}

c_fn int libssh2_channel_get_exit_status(LIBSSH2_CHANNEL * channel)
  requires opt_chan_rd(channel);
  ensures chan_exit_status_post(channel, ret);
{
  if (!channel)
    return 0;
  return channel->exit_status;
}

c_fn int libssh2_channel_has_exit_status(LIBSSH2_CHANNEL * channel)
  requires opt_chan_rd(channel);
  ensures chan_has_exit_post(channel, ret);
{
  if (!channel)
    return 0;
  return channel->exit_status_received;
}

c_fn int libssh2_channel_get_exit_signal(LIBSSH2_CHANNEL * channel, char * * exitsignal, size_t * exitsignal_len, char * * errmsg, size_t * errmsg_len, char * * langtag, size_t * langtag_len) {
  size_t namelen = 0;
  if (channel) {
    LIBSSH2_SESSION * session = channel->session;
    if (channel->exit_signal) {
      namelen = strlen(channel->exit_signal);
      if (exitsignal) {
        *exitsignal = (session)->alloc(namelen + 1, &(session)->abstract);
        if (!*exitsignal) {
          return ssh2_err(session, (-6), "Unable to allocate memory for signal name");
        }
        memcpy(*exitsignal, channel->exit_signal, namelen);
        (*exitsignal)[namelen] = '\x00';
      }
      if (exitsignal_len)
        *exitsignal_len = namelen;
    } else {
      if (exitsignal)
        *exitsignal = ((void *)0);
      if (exitsignal_len)
        *exitsignal_len = 0;
    }
    if (errmsg)
      *errmsg = ((void *)0);
    if (errmsg_len)
      *errmsg_len = 0;
    if (langtag)
      *langtag = ((void *)0);
    if (langtag_len)
      *langtag_len = 0;
  }
  return 0;
}

c_fn int ssh2_channel_receive_window_adjust(LIBSSH2_CHANNEL * channel, uint32_t adjustment, unsigned char force, unsigned int * store) {
  int rc;
  if (store)
    *store = channel->remote.window_size;
  if (channel->adjust_state == ssh2_NB_state_idle) {
    if (!force && (adjustment + channel->adjust_queue < 1024)) {
      do {
      } while (0);
      channel->adjust_queue += adjustment;
      return 0;
    }
    if (!adjustment && !channel->adjust_queue)
      return 0;
    adjustment += channel->adjust_queue;
    channel->adjust_queue = 0;
    channel->adjust_adjust[0] = 93;
    ssh2_htonu32(&channel->adjust_adjust[1], channel->remote.id);
    ssh2_htonu32(&channel->adjust_adjust[5], adjustment);
    do {
    } while (0);
    channel->adjust_state = ssh2_NB_state_created;
  }
  rc = ssh2_transport_send(channel->session, channel->adjust_adjust, 9, ((void *)0), 0);
  if (rc == (-37)) {
    ssh2_err(channel->session, rc, "Would block sending window adjust");
    return rc;
  } else
    if (rc) {
      channel->adjust_queue = adjustment;
      return ssh2_err(channel->session, (-7), "Unable to send transfer-window adjustment packet, deferring");
    } else {
      if (adjustment > (4294967295U) - channel->remote.window_size)
        return ssh2_err(channel->session, (-14), "Window adjust out of bounds");
      else
        channel->remote.window_size += adjustment;
    }
  channel->adjust_state = ssh2_NB_state_idle;
  return 0;
}

c_fn unsigned long libssh2_channel_receive_window_adjust(LIBSSH2_CHANNEL * channel, unsigned long adjustment, unsigned char force) {
  unsigned int window;
  int rc;
  if (!channel)
    return (unsigned long)(-39);
  do {
    libssh2_int64_t entry_time = ssh2_now();
    do {
      (rc) = (ssh2_channel_receive_window_adjust(channel, (uint32_t)adjustment, force, &window));
      if (((rc) != (-37)) || !(channel->session) || !(channel->session)->api_block_mode)
        break;
      (rc) = ssh2_wait_socket(channel->session, entry_time);
    } while (!(rc));
  } while (0);
  return rc ? (unsigned long)rc : window;
}

c_fn int libssh2_channel_receive_window_adjust2(LIBSSH2_CHANNEL * channel, unsigned long adjustment, unsigned char force, unsigned int * storewindow) {
  int rc;
  if (!channel)
    return (-39);
  do {
    libssh2_int64_t entry_time = ssh2_now();
    do {
      (rc) = (ssh2_channel_receive_window_adjust(channel, (uint32_t)adjustment, force, storewindow));
      if (((rc) != (-37)) || !(channel->session) || !(channel->session)->api_block_mode)
        break;
      (rc) = ssh2_wait_socket(channel->session, entry_time);
    } while (!(rc));
  } while (0);
  return rc;
}

c_fn int ssh2_channel_extended_data(LIBSSH2_CHANNEL * channel, int ignore_mode) {
  if (channel->extData2_state == ssh2_NB_state_idle) {
    do {
    } while (0);
    channel->remote.extended_data_ignore_mode = (char)ignore_mode;
    channel->extData2_state = ssh2_NB_state_created;
  }
  if (channel->extData2_state == ssh2_NB_state_created) {
    if (ignore_mode == 1) {
      int rc = ssh2_channel_flush(channel, (-1));
      if ((-37) == rc)
        return rc;
    }
  }
  channel->extData2_state = ssh2_NB_state_idle;
  return 0;
}

c_fn int libssh2_channel_handle_extended_data2(LIBSSH2_CHANNEL * channel, int ignore_mode) {
  int rc;
  if (!channel)
    return (-39);
  do {
    libssh2_int64_t entry_time = ssh2_now();
    do {
      (rc) = (ssh2_channel_extended_data(channel, ignore_mode));
      if (((rc) != (-37)) || !(channel->session) || !(channel->session)->api_block_mode)
        break;
      (rc) = ssh2_wait_socket(channel->session, entry_time);
    } while (!(rc));
  } while (0);
  return rc;
}

c_fn void libssh2_channel_handle_extended_data(LIBSSH2_CHANNEL * channel, int ignore_mode) {
  (void)libssh2_channel_handle_extended_data2(channel, ignore_mode);
}

c_fn ssize_t ssh2_channel_read(LIBSSH2_CHANNEL * channel, int stream_id, char * buf, size_t buflen) {
  LIBSSH2_SESSION * session = channel->session;
  int rc;
  size_t bytes_read = 0;
  size_t bytes_want;
  int unlink_packet;
  struct packet * read_packet;
  struct packet * read_next;
  do {
  } while (0);
  if (channel->read_state == ssh2_NB_state_jump1 || (channel->remote.window_size < channel->remote.window_size_initial / 4 * 3 + buflen)) {
    uint32_t adjustment = (uint32_t)(channel->remote.window_size_initial + buflen - channel->remote.window_size);
    if (adjustment < 1024)
      adjustment = 1024;
    channel->read_state = ssh2_NB_state_jump1;
    rc = ssh2_channel_receive_window_adjust(channel, adjustment, 0, ((void *)0));
    if (rc)
      return rc;
    channel->read_state = ssh2_NB_state_idle;
  }
  do {
    rc = ssh2_transport_read(session);
  } while (rc > 0);
  if (rc < 0 && rc != (-37))
    return ssh2_err(session, rc, "transport read");
  read_packet = ssh2_list_first(&session->packets);
  while (read_packet && bytes_read < buflen) {
    struct packet * readpkt = read_packet;
    read_next = ssh2_list_next(&readpkt->node);
    if (readpkt->data_len < 5) {
      read_packet = read_next;
      if (readpkt->data_len != 1 || readpkt->data[0] != 82)
        do {
        } while (0);
      continue;
    }
    channel->read_local_id = ssh2_ntohu32(readpkt->data + 1);
    if ((stream_id && readpkt->data[0] == 95 && channel->local.id == channel->read_local_id && readpkt->data_len >= 9 && stream_id == (int)ssh2_ntohu32(readpkt->data + 5)) || (!stream_id && readpkt->data[0] == 94 && channel->local.id == channel->read_local_id) || (!stream_id && readpkt->data[0] == 95 && channel->local.id == channel->read_local_id && channel->remote.extended_data_ignore_mode == 2)) {
      bytes_want = buflen - bytes_read;
      unlink_packet = 0;
      if (bytes_want >= (readpkt->data_len - readpkt->data_head)) {
        bytes_want = readpkt->data_len - readpkt->data_head;
        unlink_packet = 1;
      }
      do {
      } while (0);
      memcpy(&buf[bytes_read], &readpkt->data[readpkt->data_head], bytes_want);
      readpkt->data_head += bytes_want;
      bytes_read += bytes_want;
      if (unlink_packet) {
        ssh2_list_remove(&readpkt->node);
        (session)->free(readpkt->data, &(session)->abstract);
        (session)->free(readpkt, &(session)->abstract);
      }
    }
    read_packet = read_next;
  }
  if (!bytes_read) {
    if (channel->remote.eof || channel->remote.close)
      return 0;
    else
      if (rc != (-37))
        return 0;
    return ssh2_err(session, rc, "would block");
  }
  channel->read_avail -= bytes_read;
  channel->remote.window_size -= (uint32_t)bytes_read;
  return bytes_read;
}

c_fn ssize_t libssh2_channel_read_ex(LIBSSH2_CHANNEL * channel, int stream_id, char * buf, size_t buflen) {
  ssize_t rc;
  unsigned long recv_window;
  if (!channel)
    return (-39);
  recv_window = libssh2_channel_window_read_ex(channel, ((void *)0), ((void *)0));
  if (buflen > recv_window) {
    do {
      libssh2_int64_t entry_time = ssh2_now();
      do {
        (rc) = (ssh2_channel_receive_window_adjust(channel, (uint32_t)buflen, 1, ((void *)0)));
        if (((rc) != (-37)) || !(channel->session) || !(channel->session)->api_block_mode)
          break;
        (rc) = ssh2_wait_socket(channel->session, entry_time);
      } while (!(rc));
    } while (0);
  }
  do {
    libssh2_int64_t entry_time = ssh2_now();
    do {
      (rc) = (ssh2_channel_read(channel, stream_id, buf, buflen));
      if (((rc) != (-37)) || !(channel->session) || !(channel->session)->api_block_mode)
        break;
      (rc) = ssh2_wait_socket(channel->session, entry_time);
    } while (!(rc));
  } while (0);
  return rc;
}

c_fn size_t ssh2_channel_packet_data_len(LIBSSH2_CHANNEL * channel, int stream_id) {
  LIBSSH2_SESSION * session = channel->session;
  struct packet * read_packet;
  struct packet * next_packet;
  uint32_t read_local_id;
  read_packet = ssh2_list_first(&session->packets);
  if (!read_packet)
    return 0;
  while (read_packet) {
    next_packet = ssh2_list_next(&read_packet->node);
    if (read_packet->data_len < 5) {
      read_packet = next_packet;
      do {
      } while (0);
      continue;
    }
    read_local_id = ssh2_ntohu32(read_packet->data + 1);
    if ((stream_id && read_packet->data[0] == 95 && channel->local.id == read_local_id && read_packet->data_len >= 9 && stream_id == (int)ssh2_ntohu32(read_packet->data + 5)) || (!stream_id && read_packet->data[0] == 94 && channel->local.id == read_local_id) || (!stream_id && read_packet->data[0] == 95 && channel->local.id == read_local_id && channel->remote.extended_data_ignore_mode == 2))
      return read_packet->data_len - read_packet->data_head;
    read_packet = next_packet;
  }
  return 0;
}

c_fn ssize_t ssh2_channel_write(LIBSSH2_CHANNEL * channel, int stream_id, const unsigned char * buf, size_t buflen) {
  int rc = 0;
  LIBSSH2_SESSION * session = channel->session;
  ssize_t wrote = 0;
  if (buflen > 32700)
    buflen = 32700;
  if (channel->write_state == ssh2_NB_state_idle) {
    unsigned char * s = channel->write_packet;
    do {
    } while (0);
    if (channel->local.close)
      return ssh2_err(channel->session, (-26), "We have already closed this channel");
    else
      if (channel->local.eof)
        return ssh2_err(channel->session, (-27), "EOF has already been received, data might be ignored");
    do
      rc = ssh2_transport_read(session);
    while (rc > 0);
    if (rc < 0 && rc != (-37))
      return ssh2_err(channel->session, rc, "Failure while draining incoming flow");
    if (channel->local.window_size <= 0) {
      session->socket_block_directions = 1;
      return rc == (-37) ? rc : 0;
    }
    channel->write_bufwrite = buflen;
    *(s++) = stream_id ? 95 : 94;
    ssh2_store_u32(&s, channel->remote.id);
    if (stream_id)
      ssh2_store_u32(&s, stream_id);
    if (channel->write_bufwrite > channel->local.window_size) {
      do {
      } while (0);
      channel->write_bufwrite = channel->local.window_size;
    }
    if (channel->write_bufwrite > channel->local.packet_size) {
      do {
      } while (0);
      channel->write_bufwrite = channel->local.packet_size;
    }
    ssh2_store_u32(&s, (uint32_t)channel->write_bufwrite);
    channel->write_packet_len = s - channel->write_packet;
    do {
    } while (0);
    channel->write_state = ssh2_NB_state_created;
  }
  if (channel->write_state == ssh2_NB_state_created) {
    rc = ssh2_transport_send(session, channel->write_packet, channel->write_packet_len, buf, channel->write_bufwrite);
    if (rc == (-37))
      return ssh2_err(session, rc, "Unable to send channel data");
    else
      if (rc) {
        channel->write_state = ssh2_NB_state_idle;
        return ssh2_err(session, rc, "Unable to send channel data");
      }
    channel->local.window_size -= (uint32_t)channel->write_bufwrite;
    wrote += channel->write_bufwrite;
    channel->write_state = ssh2_NB_state_idle;
    return wrote;
  }
  return (-34);
}

c_fn ssize_t libssh2_channel_write_ex(LIBSSH2_CHANNEL * channel, int stream_id, const char * buf, size_t buflen) {
  ssize_t rc;
  if (!channel)
    return (-39);
  do {
    libssh2_int64_t entry_time = ssh2_now();
    do {
      (rc) = (ssh2_channel_write(channel, stream_id, (const unsigned char *)buf, buflen));
      if (((rc) != (-37)) || !(channel->session) || !(channel->session)->api_block_mode)
        break;
      (rc) = ssh2_wait_socket(channel->session, entry_time);
    } while (!(rc));
  } while (0);
  return rc;
}

c_fn static int channel_send_eof(LIBSSH2_CHANNEL * channel) {
  LIBSSH2_SESSION * session = channel->session;
  unsigned char packet[5];
  int rc;
  do {
  } while (0);
  packet[0] = 96;
  ssh2_htonu32(packet + 1, channel->remote.id);
  rc = ssh2_transport_send(session, packet, 5, ((void *)0), 0);
  if (rc == (-37)) {
    ssh2_err(session, rc, "Would block sending EOF");
    return rc;
  } else
    if (rc)
      return ssh2_err(session, (-7), "Unable to send EOF on channel");
  channel->local.eof = 1;
  return 0;
}

c_fn int libssh2_channel_send_eof(LIBSSH2_CHANNEL * channel) {
  int rc;
  if (!channel)
    return (-39);
  do {
    libssh2_int64_t entry_time = ssh2_now();
    do {
      (rc) = (channel_send_eof(channel));
      if (((rc) != (-37)) || !(channel->session) || !(channel->session)->api_block_mode)
        break;
      (rc) = ssh2_wait_socket(channel->session, entry_time);
    } while (!(rc));
  } while (0);
  return rc;
}

c_fn int libssh2_channel_eof(LIBSSH2_CHANNEL * channel) {
  LIBSSH2_SESSION * session;
  struct packet * packet;
  struct packet * next_packet;
  if (!channel)
    return (-39);
  session = channel->session;
  packet = ssh2_list_first(&session->packets);
  while (packet) {
    next_packet = ssh2_list_next(&packet->node);
    if (packet->data_len < 1) {
      packet = next_packet;
      do {
      } while (0);
      continue;
    }
    if ((packet->data[0] == 94 || packet->data[0] == 95) && (packet->data_len >= 5 && channel->local.id == ssh2_ntohu32(packet->data + 1))) {
      return 0;
    }
    packet = next_packet;
  }
  return channel->remote.eof;
}

c_fn static int channel_wait_eof(LIBSSH2_CHANNEL * channel) {
  LIBSSH2_SESSION * session = channel->session;
  int rc;
  if (channel->wait_eof_state == ssh2_NB_state_idle) {
    do {
    } while (0);
    channel->wait_eof_state = ssh2_NB_state_created;
  }
  do {
    if (channel->remote.eof)
      break;
    if (channel->remote.window_size == channel->read_avail && session->api_block_mode)
      return ssh2_err(session, (-47), "Receiving channel window has been exhausted");
    rc = ssh2_transport_read(session);
    if (rc == (-37))
      return rc;
    else
      if (rc < 0) {
        channel->wait_eof_state = ssh2_NB_state_idle;
        return ssh2_err(session, rc, "ssh2_transport_read() bailed out");
      }
  } while (1);
  channel->wait_eof_state = ssh2_NB_state_idle;
  return 0;
}

c_fn int libssh2_channel_wait_eof(LIBSSH2_CHANNEL * channel) {
  int rc;
  if (!channel)
    return (-39);
  do {
    libssh2_int64_t entry_time = ssh2_now();
    do {
      (rc) = (channel_wait_eof(channel));
      if (((rc) != (-37)) || !(channel->session) || !(channel->session)->api_block_mode)
        break;
      (rc) = ssh2_wait_socket(channel->session, entry_time);
    } while (!(rc));
  } while (0);
  return rc;
}

c_fn int ssh2_channel_close(LIBSSH2_CHANNEL * channel) {
  LIBSSH2_SESSION * session = channel->session;
  int rc = 0;
  if (channel->local.close) {
    channel->close_state = ssh2_NB_state_idle;
    return 0;
  }
  if (!channel->local.eof) {
    rc = channel_send_eof(channel);
    if (rc) {
      if (rc == (-37))
        return rc;
      ssh2_err(session, rc, "Unable to send EOF, but closing channel anyway");
    }
  }
  if (channel->close_state == ssh2_NB_state_idle) {
    do {
    } while (0);
    channel->close_packet[0] = 97;
    ssh2_htonu32(channel->close_packet + 1, channel->remote.id);
    channel->close_state = ssh2_NB_state_created;
  }
  if (channel->close_state == ssh2_NB_state_created) {
    rc = ssh2_transport_send(session, channel->close_packet, 5, ((void *)0), 0);
    if (rc == (-37)) {
      ssh2_err(session, rc, "Would block sending close-channel");
      return rc;
    } else
      if (rc) {
        ssh2_err(session, rc, "Unable to send close-channel request, but closing anyway");
      } else
        channel->close_state = ssh2_NB_state_sent;
  }
  if (channel->close_state == ssh2_NB_state_sent) {
    while (!channel->remote.close && !rc && (session->socket_state != (-1)))
      rc = ssh2_transport_read(session);
  }
  if (rc != (-37)) {
    channel->local.close = 1;
    if (channel->close_cb)
      (channel)->close_cb(session, &(session)->abstract, channel, &(channel)->abstract);
    channel->close_state = ssh2_NB_state_idle;
  }
  return rc >= 0 ? 0 : rc;
}

c_fn int libssh2_channel_close(LIBSSH2_CHANNEL * channel) {
  int rc;
  if (!channel)
    return (-39);
  do {
    libssh2_int64_t entry_time = ssh2_now();
    do {
      (rc) = (ssh2_channel_close(channel));
      if (((rc) != (-37)) || !(channel->session) || !(channel->session)->api_block_mode)
        break;
      (rc) = ssh2_wait_socket(channel->session, entry_time);
    } while (!(rc));
  } while (0);
  return rc;
}

c_fn static int channel_wait_closed(LIBSSH2_CHANNEL * channel) {
  LIBSSH2_SESSION * session = channel->session;
  int rc;
  if (!channel->remote.eof)
    return ssh2_err(session, (-34), "libssh2_channel_wait_closed() invoked when channel is not in EOF state");
  if (channel->wait_closed_state == ssh2_NB_state_idle) {
    do {
    } while (0);
    channel->wait_closed_state = ssh2_NB_state_created;
  }
  if (!channel->remote.close) {
    do {
      rc = ssh2_transport_read(session);
      if (channel->remote.close)
        break;
    } while (rc > 0);
    if (rc < 0)
      return rc;
  }
  channel->wait_closed_state = ssh2_NB_state_idle;
  return 0;
}

c_fn int libssh2_channel_wait_closed(LIBSSH2_CHANNEL * channel) {
  int rc;
  if (!channel)
    return (-39);
  do {
    libssh2_int64_t entry_time = ssh2_now();
    do {
      (rc) = (channel_wait_closed(channel));
      if (((rc) != (-37)) || !(channel->session) || !(channel->session)->api_block_mode)
        break;
      (rc) = ssh2_wait_socket(channel->session, entry_time);
    } while (!(rc));
  } while (0);
  return rc;
}

c_fn int ssh2_channel_free(LIBSSH2_CHANNEL * channel) {
  LIBSSH2_SESSION * session = channel->session;
  unsigned char channel_id[4];
  unsigned char * data;
  size_t data_len;
  int rc;
  ((void)(0));
  if (channel->free_state == ssh2_NB_state_idle) {
    do {
    } while (0);
    channel->free_state = ssh2_NB_state_created;
  }
  if (!channel->local.close && (session->socket_state == 0)) {
    rc = ssh2_channel_close(channel);
    if (rc == (-37))
      return rc;
  }
  channel->free_state = ssh2_NB_state_idle;
  if (channel->exit_signal)
    (session)->free(channel->exit_signal, &(session)->abstract);
  ssh2_htonu32(channel_id, channel->local.id);
  while (ssh2_packet_ask(session, 94, &data, &data_len, 1, channel_id, 4) >= 0 || ssh2_packet_ask(session, 95, &data, &data_len, 1, channel_id, 4) >= 0)
    (session)->free(data, &(session)->abstract);
  if (channel->channel_type)
    (session)->free(channel->channel_type, &(session)->abstract);
  ssh2_list_remove(&channel->node);
  if (channel->setenv_packet)
    (session)->free(channel->setenv_packet, &(session)->abstract);
  if (channel->reqX11_packet)
    (session)->free(channel->reqX11_packet, &(session)->abstract);
  if (channel->process_packet)
    (session)->free(channel->process_packet, &(session)->abstract);
  if (channel->sendsignal_packet)
    (session)->free(channel->sendsignal_packet, &(session)->abstract);
  if (session->open_channel == channel) {
    session->open_channel = ((void *)0);
    session->open_state = ssh2_NB_state_idle;
    if (session->open_packet)
      do {
        (session)->free(session->open_packet, &(session)->abstract);
        (session->open_packet) = ((void *)0);
      } while (0);
    if (session->open_data)
      do {
        (session)->free(session->open_data, &(session)->abstract);
        (session->open_data) = ((void *)0);
      } while (0);
  }
  if (session->pkeyInit_channel == channel) {
    session->pkeyInit_channel = ((void *)0);
    session->pkeyInit_state = ssh2_NB_state_idle;
    if (session->pkeyInit_data)
      do {
        (session)->free(session->pkeyInit_data, &(session)->abstract);
        (session->pkeyInit_data) = ((void *)0);
      } while (0);
    if (session->pkeyInit_pkey) {
      if (session->pkeyInit_pkey->receive_packet)
        do {
          (session)->free(session->pkeyInit_pkey->receive_packet, &(session)->abstract);
          (session->pkeyInit_pkey->receive_packet) = ((void *)0);
        } while (0);
      do {
        (session)->free(session->pkeyInit_pkey, &(session)->abstract);
        (session->pkeyInit_pkey) = ((void *)0);
      } while (0);
    }
  }
  if (session->packAdd_channelp == channel) {
    session->packAdd_channelp = ((void *)0);
    session->packAdd_state = ssh2_NB_state_idle;
  }
  if (session->scpSend_channel == channel) {
    session->scpSend_channel = ((void *)0);
    session->scpSend_state = ssh2_NB_state_idle;
    if (session->scpSend_command)
      do {
        (session)->free(session->scpSend_command, &(session)->abstract);
        (session->scpSend_command) = ((void *)0);
      } while (0);
  }
  if (session->scpRecv_channel == channel) {
    session->scpRecv_channel = ((void *)0);
    session->scpRecv_state = ssh2_NB_state_idle;
    if (session->scpRecv_command)
      do {
        (session)->free(session->scpRecv_command, &(session)->abstract);
        (session->scpRecv_command) = ((void *)0);
      } while (0);
  }
  (session)->free(channel, &(session)->abstract);
  return 0;
}

c_fn int libssh2_channel_free(LIBSSH2_CHANNEL * channel) {
  int rc;
  if (!channel)
    return (-39);
  do {
    libssh2_int64_t entry_time = ssh2_now();
    do {
      (rc) = (ssh2_channel_free(channel));
      if (((rc) != (-37)) || !(channel->session) || !(channel->session)->api_block_mode)
        break;
      (rc) = ssh2_wait_socket(channel->session, entry_time);
    } while (!(rc));
  } while (0);
  return rc;
}

c_fn unsigned long libssh2_channel_window_read_ex(LIBSSH2_CHANNEL * channel, unsigned long * read_avail, unsigned long * window_size_initial) {
  if (!channel)
    return 0;
  if (window_size_initial)
    *window_size_initial = channel->remote.window_size_initial;
  if (read_avail) {
    size_t bytes_queued = 0;
    struct packet * next_packet;
    struct packet * packet = ssh2_list_first(&channel->session->packets);
    while (packet) {
      unsigned char packet_type;
      next_packet = ssh2_list_next(&packet->node);
      if (packet->data_len < 1) {
        packet = next_packet;
        do {
        } while (0);
        continue;
      }
      packet_type = packet->data[0];
      if ((packet_type == 94 || packet_type == 95) && (packet->data_len >= 5 && ssh2_ntohu32(packet->data + 1) == channel->local.id)) {
        bytes_queued += packet->data_len - packet->data_head;
      }
      packet = next_packet;
    }
    *read_avail = (unsigned long)bytes_queued;
  }
  return channel->remote.window_size;
}

c_fn unsigned long libssh2_channel_window_write_ex(LIBSSH2_CHANNEL * channel, unsigned long * window_size_initial)
  requires opt_chan_win_pre(channel, window_size_initial);
  modifies window_size_initial;
  ensures chan_win_write_post(channel, window_size_initial, ret);
{
  if (!channel)
    return 0;
  if (window_size_initial)
    *window_size_initial = channel->local.window_size_initial;
  return channel->local.window_size;
}

c_fn static int channel_signal(LIBSSH2_CHANNEL * channel, const char * signame, size_t signame_len) {
  LIBSSH2_SESSION * session = channel->session;
  int retcode = (-14);
  if (channel->sendsignal_state == ssh2_NB_state_idle) {
    unsigned char * s;
    if (signame_len > (4294967295U) - 20)
      return ssh2_err(session, (-41), "Signal name too large");
    channel->sendsignal_packet_len = 20 + signame_len;
    s = channel->sendsignal_packet = (session)->alloc(channel->sendsignal_packet_len, &(session)->abstract);
    if (!channel->sendsignal_packet)
      return ssh2_err(session, (-6), "Unable to allocate memory for signal request");
    *(s++) = 98;
    ssh2_store_u32(&s, channel->remote.id);
    ssh2_store_str(&s, "signal", (sizeof(("signal"))) - 1);
    *(s++) = 0;
    ssh2_store_str(&s, signame, signame_len);
    channel->sendsignal_state = ssh2_NB_state_created;
  }
  if (channel->sendsignal_state == ssh2_NB_state_created) {
    int rc;
    rc = ssh2_transport_send(session, channel->sendsignal_packet, channel->sendsignal_packet_len, ((void *)0), 0);
    if (rc == (-37)) {
      ssh2_err(session, rc, "Would block sending signal request");
      return rc;
    } else
      if (rc) {
        do {
          (session)->free(channel->sendsignal_packet, &(session)->abstract);
          (channel->sendsignal_packet) = ((void *)0);
        } while (0);
        channel->sendsignal_state = ssh2_NB_state_idle;
        return ssh2_err(session, rc, "Unable to send signal packet");
      }
    do {
      (session)->free(channel->sendsignal_packet, &(session)->abstract);
      (channel->sendsignal_packet) = ((void *)0);
    } while (0);
    retcode = 0;
  }
  channel->sendsignal_state = ssh2_NB_state_idle;
  return retcode;
}

c_fn int libssh2_channel_signal_ex(LIBSSH2_CHANNEL * channel, const char * signame, size_t signame_len) {
  int rc;
  if (!channel)
    return (-39);
  do {
    libssh2_int64_t entry_time = ssh2_now();
    do {
      (rc) = (channel_signal(channel, signame, signame_len));
      if (((rc) != (-37)) || !(channel->session) || !(channel->session)->api_block_mode)
        break;
      (rc) = ssh2_wait_socket(channel->session, entry_time);
    } while (!(rc));
  } while (0);
  return rc;
}

c_tu_end sourceTU

end Libssh2.Channel
