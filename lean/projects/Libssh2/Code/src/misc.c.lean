import C99.DSL
import Libssh2.Contract

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace Libssh2.Misc

open C99 Machine C99.Spec Libssh2.Spec

abbrev ListHeadRd (tags : TypeEnv) (m : Mem) (p : Val) : Prop :=
  StructObj tags m "list_head" p
abbrev ListHeadRW (tags : TypeEnv) (owned : BlockSet) (m : Mem) (p : Val) : Prop :=
  StructRW tags owned m "list_head" p
abbrev ListNodeRd (tags : TypeEnv) (m : Mem) (p : Val) : Prop :=
  StructObj tags m "list_node" p
abbrev ListFirstPost (tags : TypeEnv) (m : Mem) (p r : Val) : Prop :=
  readPath? tags m p "list_head" ["first"] = some r
abbrev ListNextPost (tags : TypeEnv) (m : Mem) (p r : Val) : Prop :=
  readPath? tags m p "list_node" ["next"] = some r
abbrev ListPrevPost (tags : TypeEnv) (m : Mem) (p r : Val) : Prop :=
  readPath? tags m p "list_node" ["prev"] = some r
abbrev ListInitPost (tags : TypeEnv) (m : Mem) (p : Val) : Prop :=
  readPath? tags m p "list_head" ["first"] = some .null ∧
  readPath? tags m p "list_head" ["last"] = some .null
abbrev BufRd4 (m : Mem) (p : Val) : Prop := Readable m p 4
abbrev BufRd8 (m : Mem) (p : Val) : Prop := Readable m p 8
abbrev BufRW4 (owned : BlockSet) (m : Mem) (p : Val) : Prop := Writable m p 4 ∧ DisjointFrom p owned
abbrev Ntohu32Post (m : Mem) (p : Val) (r : UInt32) : Prop := BeBytes m p 4 r.toNat
abbrev Ntohu64Post (m : Mem) (p : Val) (r : UInt64) : Prop := BeBytes m p 8 r.toNat
abbrev Htonu32Post (m' : Mem) (p : Val) (v : UInt32) : Prop := BeBytes m' p 4 v.toNat

c_spec_lib C99.Spec
c_spec_pred list_head_rd [tags, m] := Libssh2.Misc.ListHeadRd
c_spec_pred list_head_rw [tags, owned, m] := Libssh2.Misc.ListHeadRW
c_spec_pred list_node_rd [tags, m] := Libssh2.Misc.ListNodeRd
c_spec_pred list_first_post [tags, m'] := Libssh2.Misc.ListFirstPost
c_spec_pred list_next_post [tags, m'] := Libssh2.Misc.ListNextPost
c_spec_pred list_prev_post [tags, m'] := Libssh2.Misc.ListPrevPost
c_spec_pred list_init_post [tags, m'] := Libssh2.Misc.ListInitPost
c_spec_pred buf_rd4 [m] := Libssh2.Misc.BufRd4
c_spec_pred buf_rd8 [m] := Libssh2.Misc.BufRd8
c_spec_pred buf_rw4 [owned, m] := Libssh2.Misc.BufRW4
c_spec_pred ntohu32_post [m'] := Libssh2.Misc.Ntohu32Post
c_spec_pred ntohu64_post [m'] := Libssh2.Misc.Ntohu64Post
c_spec_pred htonu32_post [m'] := Libssh2.Misc.Htonu32Post

c_tu_begin sourceTU "src/misc.c"


c_typedef unsigned long size_t;

c_typedef unsigned char __uint8_t;

c_typedef unsigned int __uint32_t;

c_typedef long __time_t;

c_typedef int __clockid_t;

c_typedef long __ssize_t;

c_typedef long __syscall_slong_t;

c_typedef __ssize_t ssize_t;

c_pp "extern void * memcpy(void *restrict, const void *restrict, size_t) __attribute__((nothrow, nonnull(1, 2)));"
c_proto extern void * memcpy(void * __dest, const void * __src, size_t __n);

c_pp "extern void * memset(void *, int, size_t) __attribute__((nothrow, nonnull(1)));"
c_proto extern void * memset(void * __s, int __c, size_t __n);

c_pp "extern int strncmp(const char *, const char *, size_t) __attribute__((nothrow, pure, nonnull(1, 2)));"
c_proto extern int strncmp(const char * __s1, const char * __s2, size_t __n);

c_pp "extern unsigned long strlen(const char *) __attribute__((nothrow, pure, nonnull(1)));"
c_proto extern unsigned long strlen(const char * __s);

c_pp "extern void explicit_bzero(void *, size_t) __attribute__((nothrow, nonnull(1)));"
c_proto extern void explicit_bzero(void * __s, size_t __n);

c_typedef __time_t time_t;

c_struct timespec {
  __time_t tv_sec;
  __syscall_slong_t tv_nsec;
};

c_typedef __clockid_t clockid_t;

c_pp "extern time_t time(time_t *) __attribute__((nothrow));"
c_proto extern time_t time(time_t * __timer);

c_pp "extern int clock_gettime(clockid_t, struct timespec *) __attribute__((nothrow, nonnull(2)));"
c_proto extern int clock_gettime(clockid_t __clock_id, struct timespec * __tp);

c_struct iovec {
  void * iov_base;
  size_t iov_len;
};

c_proto extern ssize_t send(int __fd, const void * __buf, size_t __n, int __flags);

c_proto extern ssize_t recv(int __fd, void * __buf, size_t __n, int __flags);

c_typedef __uint8_t uint8_t;

c_typedef __uint32_t uint32_t;

c_typedef unsigned long uintptr_t;

c_typedef unsigned long long libssh2_uint64_t;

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
c_proto void libssh2_free(LIBSSH2_SESSION * session, void * ptr);

c_proto int libssh2_base64_decode(LIBSSH2_SESSION * session, char * * dest, unsigned int * dest_len, const char * src, unsigned int src_len);

c_proto int libssh2_trace(LIBSSH2_SESSION * session, int bitmask);

c_typedef void (*libssh2_trace_handler_func)(LIBSSH2_SESSION *, void *, const char *, size_t);

c_proto int libssh2_trace_sethandler(LIBSSH2_SESSION * session, void * context, libssh2_trace_handler_func callback);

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

c_proto void ssh2_zero_free(LIBSSH2_SESSION * session, void * buf, size_t len);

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

c_proto void ssh2_list_init(struct list_head * head);

c_proto void ssh2_list_add(struct list_head * head, struct list_node * entry);

c_proto void * ssh2_list_first(struct list_head * head);

c_proto void * ssh2_list_next(struct list_node * node);

c_proto void * ssh2_list_prev(struct list_node * node);

c_proto void ssh2_list_remove(struct list_node * entry);

c_proto int ssh2_base64_decode(LIBSSH2_SESSION * session, char * * data, size_t * datalen, const char * src, size_t src_len);

c_proto size_t ssh2_base64_encode(LIBSSH2_SESSION * session, const char * inp, size_t insize, char * * outptr);

c_proto void ssh2_swap_bytes(unsigned char * buf, size_t len);

c_proto uint32_t ssh2_ntohu32(const unsigned char * buf);

c_proto libssh2_uint64_t ssh2_ntohu64(const unsigned char * buf);

c_proto void ssh2_htonu32(unsigned char * buf, uint32_t value);

c_proto void ssh2_store_u32(unsigned char * * buf, uint32_t value);

c_proto void ssh2_store_u64(unsigned char * * buf, libssh2_uint64_t value);

c_proto int ssh2_store_str(unsigned char * * buf, const void * str, size_t len);

c_proto int ssh2_store_hybrid_str(unsigned char * * buf, const void * str_1, size_t len_1, const void * str_2, size_t len_2);

c_proto int ssh2_store_bignum_bytes(unsigned char * * buf, const unsigned char * bytes, size_t len);

c_proto void * ssh2_calloc(LIBSSH2_SESSION * session, size_t size);

c_proto struct string_buf * ssh2_string_buf_new(LIBSSH2_SESSION * session);

c_proto void ssh2_string_buf_free(LIBSSH2_SESSION * session, struct string_buf * buf);

c_proto int ssh2_get_boolean(struct string_buf * buf, unsigned char * out);

c_proto int ssh2_get_byte(struct string_buf * buf, unsigned char * out);

c_proto int ssh2_get_u32(struct string_buf * buf, uint32_t * out);

c_proto int ssh2_get_u64(struct string_buf * buf, libssh2_uint64_t * out);

c_proto int ssh2_match_string(struct string_buf * buf, const char * match);

c_proto int ssh2_get_chars(struct string_buf * buf, char * * outbuf, size_t * outlen);

c_proto int ssh2_get_string(struct string_buf * buf, unsigned char * * outbuf, size_t * outlen);

c_proto int ssh2_copy_string(LIBSSH2_SESSION * session, struct string_buf * buf, unsigned char * * outbuf, size_t * outlen);

c_proto int ssh2_get_bignum_bytes(struct string_buf * buf, unsigned char * * outbuf, size_t * outlen);

c_proto int ssh2_check_length(struct string_buf * buf, size_t requested_len);

c_proto int ssh2_eob(struct string_buf * buf);

c_proto int ssh2_timingsafe_bcmp(const void * b1, const void * b2, size_t n);

c_proto int ssh2_str_number(const char * * linep, libssh2_int64_t * nump, libssh2_int64_t max, int base);

c_fwd struct bignum_st;

c_typedef struct bignum_st BIGNUM;

c_fwd struct bignum_ctx;

c_typedef struct bignum_ctx BN_CTX;

c_fwd struct evp_cipher_st;

c_typedef struct evp_cipher_st EVP_CIPHER;

c_fwd struct evp_md_st;

c_typedef struct evp_md_st EVP_MD;

c_fwd struct evp_md_ctx_st;

c_typedef struct evp_md_ctx_st EVP_MD_CTX;

c_fwd struct evp_pkey_st;

c_typedef struct evp_pkey_st EVP_PKEY;

c_proto int EVP_DigestUpdate(EVP_MD_CTX * ctx, const void * d, size_t cnt);

c_proto int ssh2_hash_init(EVP_MD_CTX * * ctx, const EVP_MD * alg);

c_proto int ssh2_hash_final(EVP_MD_CTX * * ctx, void * digest, size_t digest_len);

c_proto int ssh2_hash(const EVP_MD * alg, const void * input, size_t input_len, void * digest, size_t digest_len);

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

c_fn int ssh2_err_flags(LIBSSH2_SESSION * session, int errcode, const char * errmsg, int errflags) {
  if (!session) {
    do {
    } while (0);
    return errcode;
  }
  if (session->err_flags & 1)
    (session)->free(((void *)(uintptr_t)(const void *)(session->err_msg)), &(session)->abstract);
  session->err_code = errcode;
  session->err_flags = 0;
  if (errmsg && (errflags & 1) != 0) {
    size_t len = strlen(errmsg);
    char * copy = (session)->alloc(len + 1, &(session)->abstract);
    if (copy) {
      memcpy(copy, errmsg, len + 1);
      session->err_flags = 1;
      session->err_msg = copy;
    } else
      session->err_msg = "former error forgotten (OOM)";
  } else
    session->err_msg = errmsg;
  return errcode;
}

c_fn int ssh2_err(LIBSSH2_SESSION * session, int errcode, const char * errmsg) {
  return ssh2_err_flags(session, errcode, errmsg, 0);
}

c_fn ssize_t ssh2_recv(libssh2_socket_t socket, void * buffer, size_t length, int flags, void * * abstract) {
  ssize_t rc;
  (void)abstract;
  rc = recv(socket, buffer, length, flags);
  if (rc < 0) {
    int sockerr = (*__errno_location());
    if (sockerr == 4)
      return -11;
    if (sockerr == 2)
      return -11;
    if (sockerr == 11)
      return -11;
    return -sockerr;
  }
  return rc;
}

c_fn ssize_t ssh2_send(libssh2_socket_t socket, const void * buffer, size_t length, int flags, void * * abstract) {
  ssize_t rc;
  (void)abstract;
  rc = send(socket, buffer, length, flags);
  if (rc < 0) {
    int sockerr = (*__errno_location());
    if (sockerr == 4)
      return -11;
    if (sockerr == 11)
      return -11;
    return -sockerr;
  }
  return rc;
}

c_fn void ssh2_swap_bytes(unsigned char * buf, size_t len) {
  if (buf && len >= 2) {
    unsigned char * start = buf;
    unsigned char * end = buf + len - 1;
    while (start < end) {
      unsigned char tmp = *end;
      *end = *start;
      *start = tmp;
      start++;
      end.-;
    }
  }
}

c_fn uint32_t ssh2_ntohu32(const unsigned char * buf)
  requires buf_rd4(buf);
  ensures ntohu32_post(buf, ret);
{
  return ((uint32_t)buf[0] << 24) | ((uint32_t)buf[1] << 16) | ((uint32_t)buf[2] << 8) | ((uint32_t)buf[3]);
}

c_fn libssh2_uint64_t ssh2_ntohu64(const unsigned char * buf)
  requires buf_rd8(buf);
  ensures ntohu64_post(buf, ret);
{
  return ((libssh2_uint64_t)buf[0] << 56) | ((libssh2_uint64_t)buf[1] << 48) | ((libssh2_uint64_t)buf[2] << 40) | ((libssh2_uint64_t)buf[3] << 32) | ((libssh2_uint64_t)buf[4] << 24) | ((libssh2_uint64_t)buf[5] << 16) | ((libssh2_uint64_t)buf[6] << 8) | ((libssh2_uint64_t)buf[7]);
}

c_fn void ssh2_htonu32(unsigned char * buf, uint32_t value)
  requires buf_rw4(buf);
  modifies buf;
  ensures htonu32_post(buf, value);
{
  buf[0] = (unsigned char)((value >> 24) & 255);
  buf[1] = (unsigned char)((value >> 16) & 255);
  buf[2] = (unsigned char)((value >> 8) & 255);
  buf[3] = (unsigned char)(value & 255);
}

c_fn void ssh2_store_u32(unsigned char * * buf, uint32_t value) {
  ssh2_htonu32(*buf, value);
  *buf += (sizeof(uint32_t));
}

c_fn void ssh2_store_u64(unsigned char * * buf, libssh2_uint64_t value) {
  unsigned char * ptr = *buf;
  ptr[0] = (unsigned char)((value >> 56) & 255);
  ptr[1] = (unsigned char)((value >> 48) & 255);
  ptr[2] = (unsigned char)((value >> 40) & 255);
  ptr[3] = (unsigned char)((value >> 32) & 255);
  ptr[4] = (unsigned char)((value >> 24) & 255);
  ptr[5] = (unsigned char)((value >> 16) & 255);
  ptr[6] = (unsigned char)((value >> 8) & 255);
  ptr[7] = (unsigned char)(value & 255);
  *buf += (sizeof(libssh2_uint64_t));
}

c_fn int ssh2_store_str(unsigned char * * buf, const void * str, size_t len) {
  uint32_t len_stored = (uint32_t)len;
  ssh2_store_u32(buf, len_stored);
  if (len_stored) {
    memcpy(*buf, str, len_stored);
    *buf += len_stored;
  }
  ((void)(0));
  return len_stored == len;
}

c_fn int ssh2_store_hybrid_str(unsigned char * * buf, const void * str_1, size_t len_1, const void * str_2, size_t len_2) {
  uint32_t len_stored;
  if (len_2 > (4294967295U) || len_1 > (4294967295U) - len_2)
    return 0;
  len_stored = (uint32_t)len_1 + (uint32_t)len_2;
  ssh2_store_u32(buf, len_stored);
  if (len_1) {
    memcpy(*buf, str_1, len_1);
    *buf += len_1;
  }
  if (len_2) {
    memcpy(*buf, str_2, len_2);
    *buf += len_2;
  }
  ((void)(0));
  return len_stored == len_1 + len_2;
}

c_fn int ssh2_store_bignum_bytes(unsigned char * * buf, const unsigned char * bytes, size_t len) {
  uint32_t len_stored;
  uint32_t extraByte;
  const unsigned char * p;
  for (p = bytes; len > 0 && *p == 0; .-len, ++p)
    ;
  extraByte = (len > 0 && (p[0] & 128) != 0);
  len_stored = (uint32_t)len;
  if (extraByte && len_stored == (4294967295U))
    len_stored.-;
  ssh2_store_u32(buf, len_stored + extraByte);
  if (extraByte) {
    (*buf)[0] = 0;
    *buf += 1;
  }
  if (len_stored) {
    memcpy(*buf, p, len_stored);
    *buf += len_stored;
  }
  ((void)(0));
  return len_stored == len;
}

c_fn int ssh2_hash(const EVP_MD * alg, const void * input, size_t input_len, void * digest, size_t digest_len) {
  EVP_MD_CTX * ctx;
  int success = ssh2_hash_init(&ctx, alg);
  if (success) {
    success &= EVP_DigestUpdate(*(&ctx), input, input_len);
    success &= ssh2_hash_final(&ctx, digest, digest_len);
  }
  return success;
}

c_global static const short ssh2_base64_reverse_table[256] = {
  -1, -1, -1, -1, -1, -1, -1, -1,
  -1, -1, -1, -1, -1, -1, -1, -1,
  -1, -1, -1, -1, -1, -1, -1, -1,
  -1, -1, -1, -1, -1, -1, -1, -1,
  -1, -1, -1, -1, -1, -1, -1, -1,
  -1, -1, -1, 62, -1, -1, -1, 63,
  52, 53, 54, 55, 56, 57, 58, 59,
  60, 61, -1, -1, -1, -1, -1, -1,
  -1, 0, 1, 2, 3, 4, 5, 6,
  7, 8, 9, 10, 11, 12, 13, 14,
  15, 16, 17, 18, 19, 20, 21, 22,
  23, 24, 25, -1, -1, -1, -1, -1,
  -1, 26, 27, 28, 29, 30, 31, 32,
  33, 34, 35, 36, 37, 38, 39, 40,
  41, 42, 43, 44, 45, 46, 47, 48,
  49, 50, 51, -1, -1, -1, -1, -1,
  -1, -1, -1, -1, -1, -1, -1, -1,
  -1, -1, -1, -1, -1, -1, -1, -1,
  -1, -1, -1, -1, -1, -1, -1, -1,
  -1, -1, -1, -1, -1, -1, -1, -1,
  -1, -1, -1, -1, -1, -1, -1, -1,
  -1, -1, -1, -1, -1, -1, -1, -1,
  -1, -1, -1, -1, -1, -1, -1, -1,
  -1, -1, -1, -1, -1, -1, -1, -1,
  -1, -1, -1, -1, -1, -1, -1, -1,
  -1, -1, -1, -1, -1, -1, -1, -1,
  -1, -1, -1, -1, -1, -1, -1, -1,
  -1, -1, -1, -1, -1, -1, -1, -1,
  -1, -1, -1, -1, -1, -1, -1, -1,
  -1, -1, -1, -1, -1, -1, -1, -1,
  -1, -1, -1, -1, -1, -1, -1, -1,
  -1, -1, -1, -1, -1, -1, -1, -1
};

c_fn int libssh2_base64_decode(LIBSSH2_SESSION * session, char * * dest, unsigned int * dest_len, const char * src, unsigned int src_len) {
  int rc;
  size_t dlen;
  rc = ssh2_base64_decode(session, dest, &dlen, src, src_len);
  if (dest_len)
    *dest_len = (unsigned int)dlen;
  return rc;
}

c_fn int ssh2_base64_decode(LIBSSH2_SESSION * session, char * * data, size_t * datalen, const char * src, size_t src_len) {
  unsigned char * d;
  const char * s;
  short v;
  size_t i = 0;
  size_t len = 0;
  *datalen = 0;
  *data = (session)->alloc(src_len, &(session)->abstract);
  d = (unsigned char *)*data;
  if (!d)
    return ssh2_err(session, (-6), "Unable to allocate memory for base64 decoding");
  for (s = src; s < (src + src_len); s++) {
    v = ssh2_base64_reverse_table[(unsigned char)*s];
    if (v < 0)
      continue;
    switch (i % 4) {
    case 0:
      d[len] = (unsigned char)(v << 2);
    break;
    case 1:
      d[len++] |= (unsigned char)(v >> 4);
    d[len] = (unsigned char)(v << 4);
    break;
    case 2:
      d[len++] |= (unsigned char)(v >> 2);
    d[len] = (unsigned char)(v << 6);
    break;
    case 3:
      d[len++] |= (unsigned char)v;
    break;
    }
    i++;
  }
  if ((i % 4) == 1) {
    do {
      (session)->free(*data, &(session)->abstract);
      (*data) = ((void *)0);
    } while (0);
    return ssh2_err(session, (-34), "Invalid base64");
  }
  *datalen = len;
  return 0;
}

c_global static const char table64[65] = "ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/";

c_fn size_t ssh2_base64_encode(LIBSSH2_SESSION * session, const char * inp, size_t insize, char * * outptr) {
  unsigned char ibuf[3];
  unsigned char obuf[4];
  int i;
  int inputparts;
  char * output;
  char * base64data;
  const char * indata = inp;
  *outptr = ((void *)0);
  if (insize == 0)
    return 0;
  if (insize > ((18446744073709551615UL) - 4) / 4)
    return 0;
  base64data = output = (session)->alloc(insize * 4 / 3 + 4, &(session)->abstract);
  if (!output)
    return 0;
  while (insize > 0) {
    for (i = inputparts = 0; i < 3; i++) {
      if (insize > 0) {
        inputparts++;
        ibuf[i] = *indata;
        indata++;
        insize.-;
      } else
        ibuf[i] = 0;
    }
    obuf[0] = (unsigned char)((ibuf[0] & 252) >> 2);
    obuf[1] = (unsigned char)(((ibuf[0] & 3) << 4) | ((ibuf[1] & 240) >> 4));
    obuf[2] = (unsigned char)(((ibuf[1] & 15) << 2) | ((ibuf[2] & 192) >> 6));
    obuf[3] = (unsigned char)(ibuf[2] & 63);
    switch (inputparts) {
    case 1:
      output[0] = table64[obuf[0]];
    output[1] = table64[obuf[1]];
    output[2] = '=';
    output[3] = '=';
    break;
    case 2:
      output[0] = table64[obuf[0]];
    output[1] = table64[obuf[1]];
    output[2] = table64[obuf[2]];
    output[3] = '=';
    break;
    default:
      output[0] = table64[obuf[0]];
    output[1] = table64[obuf[1]];
    output[2] = table64[obuf[2]];
    output[3] = table64[obuf[3]];
    break;
    }
    output += 4;
  }
  *output = 0;
  *outptr = base64data;
  return strlen(base64data);
}

c_fn void libssh2_free(LIBSSH2_SESSION * session, void * ptr) {
  (session)->free(ptr, &(session)->abstract);
}

c_fn int libssh2_trace(LIBSSH2_SESSION * session, int bitmask)
  requires true;
  ensures ret == 0;
{
  (void)session;
  (void)bitmask;
  return 0;
}

c_fn int libssh2_trace_sethandler(LIBSSH2_SESSION * session, void * context, libssh2_trace_handler_func callback)
  requires true;
  ensures ret == 0;
{
  (void)session;
  (void)context;
  (void)callback;
  return 0;
}

c_fn void ssh2_list_init(struct list_head * head)
  requires list_head_rw(head);
  modifies head;
  ensures list_init_post(head);
{
  head->first = head->last = ((void *)0);
}

c_fn void ssh2_list_add(struct list_head * head, struct list_node * entry) {
  entry->head = head;
  entry->next = ((void *)0);
  entry->prev = head->last;
  head->last = entry;
  if (entry->prev)
    entry->prev->next = entry;
  else
    head->first = entry;
}

c_fn void * ssh2_list_first(struct list_head * head)
  requires list_head_rd(head);
  ensures list_first_post(head, ret);
{
  return head->first;
}

c_fn void * ssh2_list_next(struct list_node * node)
  requires list_node_rd(node);
  ensures list_next_post(node, ret);
{
  return node->next;
}

c_fn void * ssh2_list_prev(struct list_node * node)
  requires list_node_rd(node);
  ensures list_prev_post(node, ret);
{
  return node->prev;
}

c_fn void ssh2_list_remove(struct list_node * entry) {
  if (entry->prev)
    entry->prev->next = entry->next;
  else
    entry->head->first = entry->next;
  if (entry->next)
    entry->next->prev = entry->prev;
  else
    entry->head->last = entry->prev;
}

c_fn libssh2_int64_t ssh2_now(void) {
  struct timespec ts;
  if (!clock_gettime(4, &ts))
    return (libssh2_int64_t)ts.tv_sec * 1000000 + (libssh2_int64_t)ts.tv_nsec / 1000;
  {
    libssh2_int64_t us = (libssh2_int64_t)time(((void *)0)) * 1000000;
    return us ? us : 1;
  }
}

c_fn void * ssh2_calloc(LIBSSH2_SESSION * session, size_t size) {
  void * p = (session)->alloc(size, &(session)->abstract);
  if (p)
    memset(p, 0, size);
  return p;
}

c_fn void ssh2_zero_free(LIBSSH2_SESSION * session, void * buf, size_t len) {
  if (!buf)
    return;
  if (len)
    explicit_bzero(buf, len);
  (session)->free(buf, &(session)->abstract);
}

c_fn struct string_buf * ssh2_string_buf_new(LIBSSH2_SESSION * session) {
  struct string_buf * ret;
  ret = ssh2_calloc(session, (sizeof((*ret))));
  if (!ret)
    return ((void *)0);
  return ret;
}

c_fn void ssh2_string_buf_free(LIBSSH2_SESSION * session, struct string_buf * buf) {
  if (!buf)
    return;
  if (buf->data)
    (session)->free(buf->data, &(session)->abstract);
  (session)->free(buf, &(session)->abstract);
}

c_fn int ssh2_get_byte(struct string_buf * buf, unsigned char * out) {
  if (!ssh2_check_length(buf, 1))
    return -1;
  *out = buf->dataptr[0];
  buf->dataptr += 1;
  return 0;
}

c_fn int ssh2_get_boolean(struct string_buf * buf, unsigned char * out) {
  if (!ssh2_check_length(buf, 1))
    return -1;
  *out = buf->dataptr[0] == 0 ? 0 : 1;
  buf->dataptr += 1;
  return 0;
}

c_fn int ssh2_get_u32(struct string_buf * buf, uint32_t * out) {
  if (!ssh2_check_length(buf, 4))
    return -1;
  *out = ssh2_ntohu32(buf->dataptr);
  buf->dataptr += 4;
  return 0;
}

c_fn int ssh2_get_u64(struct string_buf * buf, libssh2_uint64_t * out) {
  if (!ssh2_check_length(buf, 8))
    return -1;
  *out = ssh2_ntohu64(buf->dataptr);
  buf->dataptr += 8;
  return 0;
}

c_fn int ssh2_match_string(struct string_buf * buf, const char * match) {
  char * out;
  size_t len = 0;
  size_t match_len;
  if (ssh2_get_chars(buf, &out, &len))
    return -1;
  match_len = strlen(match);
  if (len != match_len || strncmp(out, match, match_len))
    return -1;
  return 0;
}

c_fn int ssh2_get_string(struct string_buf * buf, unsigned char * * outbuf, size_t * outlen) {
  uint32_t data_len;
  if (!buf || ssh2_get_u32(buf, &data_len) != 0)
    return -1;
  if (!ssh2_check_length(buf, data_len))
    return -1;
  *outbuf = buf->dataptr;
  buf->dataptr += data_len;
  if (outlen)
    *outlen = (size_t)data_len;
  return 0;
}

c_fn int ssh2_get_chars(struct string_buf * buf, char * * outbuf, size_t * outlen) {
  uint32_t data_len;
  if (!buf || ssh2_get_u32(buf, &data_len) != 0)
    return -1;
  if (!ssh2_check_length(buf, data_len))
    return -1;
  *outbuf = (char *)buf->dataptr;
  buf->dataptr += data_len;
  if (outlen)
    *outlen = (size_t)data_len;
  return 0;
}

c_fn int ssh2_copy_string(LIBSSH2_SESSION * session, struct string_buf * buf, unsigned char * * outbuf, size_t * outlen) {
  size_t str_len;
  unsigned char * str;
  if (ssh2_get_string(buf, &str, &str_len))
    return -1;
  if (str_len) {
    if (str_len >= (18446744073709551615UL)) {
      *outbuf = ((void *)0);
      return -1;
    }
    *outbuf = (session)->alloc(str_len + 1, &(session)->abstract);
    if (*outbuf) {
      memcpy(*outbuf, str, str_len);
      (*outbuf)[str_len] = '\x00';
    } else
      return -1;
  } else
    *outbuf = ((void *)0);
  if (outlen)
    *outlen = str_len;
  return 0;
}

c_fn int ssh2_get_bignum_bytes(struct string_buf * buf, unsigned char * * outbuf, size_t * outlen) {
  uint32_t data_len;
  uint32_t bn_len;
  unsigned char * bnptr;
  if (ssh2_get_u32(buf, &data_len))
    return -1;
  if (!ssh2_check_length(buf, data_len))
    return -1;
  bn_len = data_len;
  bnptr = buf->dataptr;
  while (bn_len > 0 && *bnptr == 0) {
    bn_len.-;
    bnptr++;
  }
  *outbuf = bnptr;
  buf->dataptr += data_len;
  if (outlen)
    *outlen = (size_t)bn_len;
  return 0;
}

c_fn int ssh2_check_length(struct string_buf * buf, size_t requested_len) {
  unsigned char * endp = &buf->data[buf->len];
  size_t left = endp - buf->dataptr;
  return requested_len <= left && left <= buf->len;
}

c_fn int ssh2_eob(struct string_buf * buf) {
  unsigned char * endp = &buf->data[buf->len];
  return buf->dataptr >= endp;
}

c_fn int ssh2_timingsafe_bcmp(const void * b1, const void * b2, size_t n) {
  const unsigned char * p1 = b1;
  const unsigned char * p2 = b2;
  int ret = 0;
  for (; n > 0; n.-)
    ret |= *p1++ ^ *p2++;
  return ret != 0;
}

c_fn int ssh2_str_number(const char * * linep, libssh2_int64_t * nump, libssh2_int64_t max, int base) {
  libssh2_int64_t num = 0;
  const char * p;
  int m = (base == 10) ? '9' : '7';
  ((void)(0));
  ((void)(0));
  ((void)(0));
  *nump = 0;
  p = *linep;
  if (!(((*p) >= '0') && ((*p) <= (m))))
    return -1;
  if (max < base) {
    do {
      int n = *p++ - '0';
      num = (num * base) + n;
      if (num > max)
        return -2;
    } while ((((*p) >= '0') && ((*p) <= (m))));
  } else {
    do {
      int n = *p++ - '0';
      if (num > ((max - n) / base))
        return -2;
      num = (num * base) + n;
    } while ((((*p) >= '0') && ((*p) <= (m))));
  }
  *nump = num;
  *linep = p;
  return 0;
}

c_tu_end sourceTU

end Libssh2.Misc
