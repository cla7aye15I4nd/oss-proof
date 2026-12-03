import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace Libssh2.Kex

open C99

c_tu_begin sourceTU "src/kex.c"


c_typedef unsigned long size_t;

c_typedef unsigned char __uint8_t;

c_typedef unsigned int __uint32_t;

c_typedef long __time_t;

c_typedef long __ssize_t;

c_typedef __ssize_t ssize_t;

c_pp "extern void * memcpy(void *restrict, const void *restrict, size_t) __attribute__((nothrow, nonnull(1, 2)));"
c_proto extern void * memcpy(void * __dest, const void * __src, size_t __n);

c_pp "extern void * memmove(void *, const void *, size_t) __attribute__((nothrow, nonnull(1, 2)));"
c_proto extern void * memmove(void * __dest, const void * __src, size_t __n);

c_pp "extern void * memset(void *, int, size_t) __attribute__((nothrow, nonnull(1)));"
c_proto extern void * memset(void * __s, int __c, size_t __n);

c_pp "extern void * memchr(const void *, int, size_t) __attribute__((nothrow, pure, nonnull(1)));"
c_proto extern void * memchr(const void * __s, int __c, size_t __n);

c_pp "extern int strcmp(const char *, const char *) __attribute__((nothrow, pure, nonnull(1, 2)));"
c_proto extern int strcmp(const char * __s1, const char * __s2);

c_pp "extern int strncmp(const char *, const char *, size_t) __attribute__((nothrow, pure, nonnull(1, 2)));"
c_proto extern int strncmp(const char * __s1, const char * __s2, size_t __n);

c_pp "extern char * strchr(const char *, int) __attribute__((nothrow, pure, nonnull(1)));"
c_proto extern char * strchr(const char * __s, int __c);

c_pp "extern unsigned long strlen(const char *) __attribute__((nothrow, pure, nonnull(1)));"
c_proto extern unsigned long strlen(const char * __s);

c_typedef __time_t time_t;

c_struct iovec {
  void * iov_base;
  size_t iov_len;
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
c_proto int libssh2_session_supported_algs(LIBSSH2_SESSION * session, int method_type, const char * * * algs);

c_proto int libssh2_session_method_pref(LIBSSH2_SESSION * session, int method_type, const char * prefs);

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

c_proto int ssh2_err(LIBSSH2_SESSION * session, int errcode, const char * errmsg);

c_proto void ssh2_htonu32(unsigned char * buf, uint32_t value);

c_proto int ssh2_store_str(unsigned char * * buf, const void * str, size_t len);

c_proto int ssh2_get_chars(struct string_buf * buf, char * * outbuf, size_t * outlen);

c_proto int ssh2_get_string(struct string_buf * buf, unsigned char * * outbuf, size_t * outlen);

c_proto int ssh2_copy_string(LIBSSH2_SESSION * session, struct string_buf * buf, unsigned char * * outbuf, size_t * outlen);

c_proto int ssh2_get_bignum_bytes(struct string_buf * buf, unsigned char * * outbuf, size_t * outlen);

c_proto int ssh2_check_length(struct string_buf * buf, size_t requested_len);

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

c_proto BN_CTX * BN_CTX_new(void);

c_proto void BN_CTX_free(BN_CTX * c);

c_proto int BN_num_bits(const BIGNUM * a);

c_proto BIGNUM * BN_new(void);

c_proto void BN_clear_free(BIGNUM * a);

c_proto int BN_bn2bin(const BIGNUM * a, unsigned char * to);

c_proto int BN_set_word(BIGNUM * a, unsigned long w);

c_proto int EVP_DigestUpdate(EVP_MD_CTX * ctx, const void * d, size_t cnt);

c_proto const EVP_MD * EVP_sha1(void);

c_proto const EVP_MD * EVP_sha256(void);

c_proto const EVP_MD * EVP_sha384(void);

c_proto const EVP_MD * EVP_sha512(void);

c_proto void EVP_PKEY_free(EVP_PKEY * pkey);

c_typedef enum { SSH2_EC_CURVE_NISTP256 = 415, SSH2_EC_CURVE_NISTP384 = 715, SSH2_EC_CURVE_NISTP521 = 716 } ssh2_curve_type;

c_proto int ssh2_random(unsigned char * buf, size_t len);

c_proto int ssh2_hash_init(EVP_MD_CTX * * ctx, const EVP_MD * alg);

c_proto int ssh2_hash_final(EVP_MD_CTX * * ctx, void * digest, size_t digest_len);

c_proto int ssh2_hash(const EVP_MD * alg, const void * input, size_t input_len, void * digest, size_t digest_len);

c_proto int ssh2_ecdh_gen_k(BIGNUM * * k, LIBSSH2_SESSION * session, EVP_PKEY * private_key, const unsigned char * server_public_key, size_t server_public_key_len);

c_proto int ssh2_ecdsa_create_key(EVP_PKEY * * ec_ctx, LIBSSH2_SESSION * session, unsigned char * * out_public_key_octal, size_t * out_public_key_octal_len, ssh2_curve_type curve);

c_proto int ssh2_curve25519_gen_k(BIGNUM * * k, uint8_t * private_key, uint8_t * server_public_key);

c_proto int ssh2_curve25519_new(LIBSSH2_SESSION * session, uint8_t * * out_public_key, uint8_t * * out_private_key);

c_proto int ssh2_bn_from_bin(BIGNUM * * bn, const unsigned char * bin, size_t len);

c_proto void ssh2_dh_init(BIGNUM * * dhctx);

c_proto int ssh2_dh_key_pair(BIGNUM * * dhctx, BIGNUM * pub, const BIGNUM * g, const BIGNUM * p, int group_order, BN_CTX * bnctx);

c_proto int ssh2_dh_secret(BIGNUM * * dhctx, BIGNUM * secret, const BIGNUM * f, const BIGNUM * p, BN_CTX * bnctx);

c_proto void ssh2_dh_dtor(BIGNUM * * dhctx);

c_typedef enum { ssh2_NB_state_idle = 0, ssh2_NB_state_allocated, ssh2_NB_state_created, ssh2_NB_state_sent, ssh2_NB_state_sent1, ssh2_NB_state_sent2, ssh2_NB_state_sent3, ssh2_NB_state_sent4, ssh2_NB_state_sent5, ssh2_NB_state_sent6, ssh2_NB_state_sent7, ssh2_NB_state_jump1, ssh2_NB_state_jump2, ssh2_NB_state_jump3, ssh2_NB_state_jump4, ssh2_NB_state_jump5, ssh2_NB_state_error_closing, ssh2_NB_state_end, ssh2_NB_state_jumpauthagent } ssh2_NB_states;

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

c_proto int ssh2_kex_exchange(LIBSSH2_SESSION * session, int reexchange, struct key_exchange_state * key_state);

c_proto const char * ssh2_kex_agree_instr(const char * haystack, size_t haystack_len, const char * needle, size_t needle_len);

c_proto const struct crypt_method * * ssh2_crypt_methods(void);

c_proto const struct hostkey_method * * ssh2_hostkey_methods(void);

c_proto int ssh2_packet_require(LIBSSH2_SESSION * session, unsigned char packet_type, unsigned char * * data, size_t * data_len, int match_ofs, const unsigned char * match_buf, size_t match_len, struct packet_require_state * state);

c_proto int ssh2_packet_burn(LIBSSH2_SESSION * session, ssh2_NB_states * state);

c_proto int ssh2_transport_send(LIBSSH2_SESSION * session, const unsigned char * data, size_t data_len, const unsigned char * data2, size_t data2_len);

c_proto const struct comp_method * * ssh2_comp_methods(LIBSSH2_SESSION * session);

c_struct mac_method {
  const char * name;
  int mac_len;
  int key_len;
  int (*init)(LIBSSH2_SESSION *, unsigned char *, int *, void * *);
  int (*hash)(LIBSSH2_SESSION *, unsigned char *, uint32_t, const unsigned char *, size_t, const unsigned char *, size_t, void * *);
  int (*dtor)(LIBSSH2_SESSION *, void * *);
  int etm;
};

c_proto const struct mac_method * * ssh2_mac_methods(void);

c_proto const struct mac_method * ssh2_mac_override(const struct crypt_method * crypt);

c_fn static void kex_value_hash(const EVP_MD * hash_alg, size_t digest_len, LIBSSH2_SESSION * session, struct kmdhgGPshakex_state * exchange_state, unsigned char * * data, size_t data_len, const void * version) {
  if (!digest_len || digest_len > 64) {
    *data = ((void *)0);
    return;
  }
  if (!*data)
    *data = (session)->alloc(data_len + digest_len, &(session)->abstract);
  if (*data) {
    size_t len = 0;
    while (len < data_len) {
      EVP_MD_CTX * ctx;
      int hok = ssh2_hash_init(&ctx, hash_alg);
      if (hok) {
        hok &= EVP_DigestUpdate(*(&ctx), exchange_state->k_value, exchange_state->k_value_len);
        hok &= EVP_DigestUpdate(*(&ctx), exchange_state->h_sig_comp, digest_len);
        if (len)
          hok &= EVP_DigestUpdate(*(&ctx), *data, len);
        else {
          hok &= EVP_DigestUpdate(*(&ctx), version, 1);
          hok &= EVP_DigestUpdate(*(&ctx), session->session_id, session->session_id_len);
        }
        hok &= ssh2_hash_final(&ctx, *data + len, digest_len);
      }
      if (!hok) {
        do {
          (session)->free(*data, &(session)->abstract);
          (*data) = ((void *)0);
        } while (0);
        return;
      }
      len += digest_len;
    }
  }
}

c_fn static int kex_proc_hostkey(LIBSSH2_SESSION * session, struct string_buf * buf, const struct kmdhgGPshakex_state * exchange_state, unsigned char * data, size_t data_len) {
  size_t host_key_len;
  if (data) {
    if (data_len < 5)
      return ssh2_err(session, (-14), "Unexpected packet length");
    buf->data = data;
    buf->len = data_len;
  } else {
    if (exchange_state->s_packet_len < 5)
      return ssh2_err(session, (-14), "Unexpected packet length");
    buf->data = exchange_state->s_packet;
    buf->len = exchange_state->s_packet_len;
  }
  buf->dataptr = buf->data;
  buf->dataptr++;
  if (session->server_hostkey) {
    do {
      (session)->free(session->server_hostkey, &(session)->abstract);
      (session->server_hostkey) = ((void *)0);
    } while (0);
    session->server_hostkey_len = 0;
  }
  if (ssh2_copy_string(session, buf, &session->server_hostkey, &host_key_len))
    return ssh2_err(session, (-6), "Could not copy host key");
  session->server_hostkey_len = (uint32_t)host_key_len;
  session->server_hostkey_sha1_valid = ssh2_hash(EVP_sha1(), session->server_hostkey, session->server_hostkey_len, session->server_hostkey_sha1, (sizeof((session->server_hostkey_sha1))));
  session->server_hostkey_sha256_valid = ssh2_hash(EVP_sha256(), session->server_hostkey, session->server_hostkey_len, session->server_hostkey_sha256, (sizeof((session->server_hostkey_sha256))));
  if (!session->hostkey)
    return ssh2_err(session, (-14), "host key is NULL");
  if (session->hostkey->init(session, session->server_hostkey, session->server_hostkey_len, &session->server_hostkey_abstract))
    return ssh2_err(session, (-10), "Unable to initialize host key importer");
  return 0;
}

c_fn static int kex_finish(LIBSSH2_SESSION * session, struct kmdhgGPshakex_state * exchange_state, const EVP_MD * hash_alg, size_t digest_len) {
  int rc;
  rc = ssh2_packet_require(session, 21, &exchange_state->tmp, &exchange_state->tmp_len, 0, ((void *)0), 0, &exchange_state->req_state);
  if (rc == (-37))
    return rc;
  if (rc)
    return ssh2_err(session, rc, "Timed out waiting for NEWKEYS");
  do {
  } while (0);
  (session)->free(exchange_state->tmp, &(session)->abstract);
  if (!session->session_id) {
    session->session_id = (session)->alloc(digest_len, &(session)->abstract);
    if (!session->session_id)
      return ssh2_err(session, (-6), "Unable to allocate buffer for SHA digest");
    memcpy(session->session_id, exchange_state->h_sig_comp, digest_len);
    session->session_id_len = (uint32_t)digest_len;
    do {
    } while (0);
  }
  session->state &= ~4;
  if (session->local.crypt->dtor)
    session->local.crypt->dtor(session, &session->local.crypt_abstract);
  if (session->local.crypt->init) {
    unsigned char * iv = ((void *)0);
    unsigned char * secret = ((void *)0);
    int free_iv = 0;
    int free_secret = 0;
    kex_value_hash(hash_alg, digest_len, session, exchange_state, &iv, session->local.crypt->iv_len, "A");
    if (!iv)
      return ssh2_err(session, (-5), "Unable to generate IV for key exchange");
    kex_value_hash(hash_alg, digest_len, session, exchange_state, &secret, session->local.crypt->secret_len, "C");
    if (!secret) {
      (session)->free(iv, &(session)->abstract);
      return ssh2_err(session, (-5), "Unable to derive secret for key exchange");
    }
    if (session->local.crypt->init(session, session->local.crypt, iv, &free_iv, secret, &free_secret, 1, 0, &session->local.crypt_abstract)) {
      (session)->free(iv, &(session)->abstract);
      (session)->free(secret, &(session)->abstract);
      return ssh2_err(session, (-5), "Unable to initialize local encryption context");
    }
    if (free_iv)
      ssh2_zero_free(session, iv, session->local.crypt->iv_len);
    if (free_secret)
      ssh2_zero_free(session, secret, session->local.crypt->secret_len);
  }
  do {
  } while (0);
  if (session->remote.crypt->dtor)
    session->remote.crypt->dtor(session, &session->remote.crypt_abstract);
  if (session->remote.crypt->init) {
    unsigned char * iv = ((void *)0);
    unsigned char * secret = ((void *)0);
    int free_iv = 0;
    int free_secret = 0;
    kex_value_hash(hash_alg, digest_len, session, exchange_state, &iv, session->remote.crypt->iv_len, "B");
    if (!iv)
      return ssh2_err(session, (-5), "Failed to derive remote IV during key exchange");
    kex_value_hash(hash_alg, digest_len, session, exchange_state, &secret, session->remote.crypt->secret_len, "D");
    if (!secret) {
      (session)->free(iv, &(session)->abstract);
      return ssh2_err(session, (-5), "Failed to derive remote encryption secret during key exchange");
    }
    if (session->remote.crypt->init(session, session->remote.crypt, iv, &free_iv, secret, &free_secret, 0, 0, &session->remote.crypt_abstract)) {
      (session)->free(iv, &(session)->abstract);
      (session)->free(secret, &(session)->abstract);
      return ssh2_err(session, (-5), "Failed to initialize remote encryption context");
    }
    if (free_iv)
      ssh2_zero_free(session, iv, session->remote.crypt->iv_len);
    if (free_secret)
      ssh2_zero_free(session, secret, session->remote.crypt->secret_len);
  }
  do {
  } while (0);
  if (session->local.mac->dtor)
    session->local.mac->dtor(session, &session->local.mac_abstract);
  if (session->local.mac->init) {
    unsigned char * key = ((void *)0);
    int free_key = 0;
    kex_value_hash(hash_alg, digest_len, session, exchange_state, &key, session->local.mac->key_len, "E");
    if (!key)
      return ssh2_err(session, (-5), "Unable to derive client-to-server MAC key");
    session->local.mac->init(session, key, &free_key, &session->local.mac_abstract);
    if (free_key)
      ssh2_zero_free(session, key, session->local.mac->key_len);
  }
  do {
  } while (0);
  if (session->remote.mac->dtor)
    session->remote.mac->dtor(session, &session->remote.mac_abstract);
  if (session->remote.mac->init) {
    unsigned char * key = ((void *)0);
    int free_key = 0;
    kex_value_hash(hash_alg, digest_len, session, exchange_state, &key, session->remote.mac->key_len, "F");
    if (!key)
      return ssh2_err(session, (-5), "Unable to derive server-to-client MAC key");
    session->remote.mac->init(session, key, &free_key, &session->remote.mac_abstract);
    if (free_key)
      ssh2_zero_free(session, key, session->remote.mac->key_len);
  }
  do {
  } while (0);
  if (session->local.comp && session->local.comp->dtor)
    session->local.comp->dtor(session, 1, &session->local.comp_abstract);
  if (session->local.comp && session->local.comp->init && session->local.comp->init(session, 1, &session->local.comp_abstract))
    return (-5);
  do {
  } while (0);
  if (session->remote.comp && session->remote.comp->dtor)
    session->remote.comp->dtor(session, 0, &session->remote.comp_abstract);
  if (session->remote.comp && session->remote.comp->init && session->remote.comp->init(session, 0, &session->remote.comp_abstract))
    return (-5);
  do {
  } while (0);
  session->state |= 4;
  return 0;
}

c_fn static void kex_diffie_hellman_state_cleanup(LIBSSH2_SESSION * session, struct kmdhgGPshakex_state * exchange_state) {
  ssh2_dh_dtor(&exchange_state->x);
  BN_clear_free(exchange_state->e);
  exchange_state->e = ((void *)0);
  BN_clear_free(exchange_state->f);
  exchange_state->f = ((void *)0);
  BN_clear_free(exchange_state->k);
  exchange_state->k = ((void *)0);
  BN_CTX_free(exchange_state->ctx);
  exchange_state->ctx = ((void *)0);
  if (exchange_state->e_packet)
    do {
      (session)->free(exchange_state->e_packet, &(session)->abstract);
      (exchange_state->e_packet) = ((void *)0);
    } while (0);
  if (exchange_state->s_packet)
    do {
      (session)->free(exchange_state->s_packet, &(session)->abstract);
      (exchange_state->s_packet) = ((void *)0);
    } while (0);
  if (exchange_state->k_value) {
    ssh2_zero_free(session, exchange_state->k_value, exchange_state->k_value_len);
    exchange_state->k_value = ((void *)0);
  }
  exchange_state->state = ssh2_NB_state_idle;
}

c_fn static void kex_diffie_hellman_cleanup(LIBSSH2_SESSION * session, struct key_exchange_state_low * key_state) {
  if (key_state->state != ssh2_NB_state_idle) {
    BN_clear_free(key_state->p);
    key_state->p = ((void *)0);
    BN_clear_free(key_state->g);
    key_state->g = ((void *)0);
    if (key_state->data)
      do {
        (session)->free(key_state->data, &(session)->abstract);
        (key_state->data) = ((void *)0);
      } while (0);
    key_state->state = ssh2_NB_state_idle;
  }
  if (key_state->exchange_state.state != ssh2_NB_state_idle)
    kex_diffie_hellman_state_cleanup(session, &key_state->exchange_state);
}

c_fn static int kex_diffie_hellman_sha(LIBSSH2_SESSION * session, BIGNUM * g, BIGNUM * p, int group_order, const EVP_MD * hash_alg, size_t digest_len, unsigned char packet_type_init, unsigned char packet_type_reply, unsigned char * midhash, size_t midhash_len, struct kmdhgGPshakex_state * exchange_state) {
  int ret = 0;
  int rc;
  if (exchange_state->state == ssh2_NB_state_idle) {
    exchange_state->e_packet = ((void *)0);
    exchange_state->s_packet = ((void *)0);
    exchange_state->k_value = ((void *)0);
    exchange_state->ctx = BN_CTX_new();
    ssh2_dh_init(&exchange_state->x);
    exchange_state->e = BN_new();
    exchange_state->f = ((void *)0);
    exchange_state->k = BN_new();
    memset(&exchange_state->req_state, 0, (sizeof((exchange_state->req_state))));
    if (((size_t)BN_num_bits(p)) > 16384) {
      ret = ssh2_err(session, (-34), "DH modulus value is too large");
      goto clean_exit;
    }
    rc = ssh2_dh_key_pair(&exchange_state->x, exchange_state->e, g, p, group_order, exchange_state->ctx);
    if (rc) {
      ret = ssh2_err(session, (-5), "DH key pair generation failed");
      goto clean_exit;
    }
    exchange_state->e_packet_len = ((size_t)((BN_num_bits(exchange_state->e) + 7) / 8)) + 6;
    if (((size_t)BN_num_bits(exchange_state->e)) % 8)
      exchange_state->e_packet_len.-;
    exchange_state->e_packet = (session)->alloc(exchange_state->e_packet_len, &(session)->abstract);
    if (!exchange_state->e_packet) {
      ret = ssh2_err(session, (-6), "Out of memory error");
      goto clean_exit;
    }
    exchange_state->e_packet[0] = packet_type_init;
    ssh2_htonu32(exchange_state->e_packet + 1, (uint32_t)(exchange_state->e_packet_len - 5));
    if (((size_t)BN_num_bits(exchange_state->e)) % 8) {
      if ((BN_bn2bin(exchange_state->e, exchange_state->e_packet + 5) <= 0)) {
        ret = ssh2_err(session, (-41), "Cannot write exchange_state->e");
        goto clean_exit;
      }
    } else {
      exchange_state->e_packet[5] = 0;
      if ((BN_bn2bin(exchange_state->e, exchange_state->e_packet + 6) <= 0)) {
        ret = ssh2_err(session, (-41), "Cannot write exchange_state->e");
        goto clean_exit;
      }
    }
    do {
    } while (0);
    exchange_state->state = ssh2_NB_state_created;
  }
  if (exchange_state->state == ssh2_NB_state_created) {
    rc = ssh2_transport_send(session, exchange_state->e_packet, exchange_state->e_packet_len, ((void *)0), 0);
    if (rc == (-37))
      return rc;
    else
      if (rc) {
        ret = ssh2_err(session, rc, "Unable to send KEX init message");
        goto clean_exit;
      }
    exchange_state->state = ssh2_NB_state_sent;
  }
  if (exchange_state->state == ssh2_NB_state_sent) {
    if (session->burn_optimistic_kexinit) {
      int burn_type;
      do {
      } while (0);
      burn_type = ssh2_packet_burn(session, &exchange_state->burn_state);
      if (burn_type == (-37))
        return burn_type;
      else
        if (burn_type <= 0) {
          ret = burn_type;
          goto clean_exit;
        }
      session->burn_optimistic_kexinit = 0;
      do {
      } while (0);
    }
    exchange_state->state = ssh2_NB_state_sent1;
  }
  if (exchange_state->state == ssh2_NB_state_sent1) {
    struct string_buf buf;
    EVP_MD_CTX * ctx;
    int err;
    int hok;
    rc = ssh2_packet_require(session, packet_type_reply, &exchange_state->s_packet, &exchange_state->s_packet_len, 0, ((void *)0), 0, &exchange_state->req_state);
    if (rc == (-37))
      return rc;
    if (rc) {
      ret = ssh2_err(session, (-9), "Timed out waiting for KEX reply");
      goto clean_exit;
    }
    ret = kex_proc_hostkey(session, &buf, exchange_state, ((void *)0), 0);
    if (ret)
      goto clean_exit;
    if (ssh2_get_string(&buf, &exchange_state->f_value, &exchange_state->f_value_len)) {
      ret = ssh2_err(session, (-10), "Unable to get DH-SHA f value");
      goto clean_exit;
    }
    if (ssh2_bn_from_bin(&exchange_state->f, exchange_state->f_value, exchange_state->f_value_len)) {
      ret = ssh2_err(session, (-10), "Invalid DH-SHA f value");
      goto clean_exit;
    }
    if (ssh2_get_string(&buf, &exchange_state->h_sig, &exchange_state->h_sig_len)) {
      ret = ssh2_err(session, (-10), "Unable to get DH-SHA h sig");
      goto clean_exit;
    }
    if (ssh2_dh_secret(&exchange_state->x, exchange_state->k, exchange_state->f, p, exchange_state->ctx)) {
      ret = ssh2_err(session, (-10), "Invalid DH secret parameters");
      goto clean_exit;
    }
    exchange_state->k_value_len = ((size_t)((BN_num_bits(exchange_state->k) + 7) / 8)) + 5;
    if (((size_t)BN_num_bits(exchange_state->k)) % 8)
      exchange_state->k_value_len.-;
    exchange_state->k_value = (session)->alloc(exchange_state->k_value_len, &(session)->abstract);
    if (!exchange_state->k_value) {
      ret = ssh2_err(session, (-6), "Unable to allocate buffer for DH-SHA K");
      goto clean_exit;
    }
    ssh2_htonu32(exchange_state->k_value, (uint32_t)(exchange_state->k_value_len - 4));
    if (((size_t)BN_num_bits(exchange_state->k)) % 8) {
      if ((BN_bn2bin(exchange_state->k, exchange_state->k_value + 4) <= 0)) {
        ret = ssh2_err(session, (-41), "Cannot write exchange_state->k");
        goto clean_exit;
      }
    } else {
      exchange_state->k_value[4] = 0;
      if ((BN_bn2bin(exchange_state->k, exchange_state->k_value + 5) <= 0)) {
        ret = ssh2_err(session, (-41), "Cannot write exchange_state->k");
        goto clean_exit;
      }
    }
    hok = ssh2_hash_init(&ctx, hash_alg);
    if (!hok) {
      ret = ssh2_err(session, (-53), "Unable to initialize hash context DH-SHA");
      goto clean_exit;
    }
    if (session->local.banner) {
      ssh2_htonu32(exchange_state->h_sig_comp, (uint32_t)(strlen(session->local.banner) - 2));
      hok &= EVP_DigestUpdate(*(&ctx), exchange_state->h_sig_comp, 4);
      hok &= EVP_DigestUpdate(*(&ctx), session->local.banner, strlen(session->local.banner) - 2);
    } else {
      ssh2_htonu32(exchange_state->h_sig_comp, (sizeof(("SSH-2.0-libssh2_1.11.2_DEV"))) - 1);
      hok &= EVP_DigestUpdate(*(&ctx), exchange_state->h_sig_comp, 4);
      hok &= EVP_DigestUpdate(*(&ctx), "SSH-2.0-libssh2_1.11.2_DEV", (sizeof(("SSH-2.0-libssh2_1.11.2_DEV"))) - 1);
    }
    ssh2_htonu32(exchange_state->h_sig_comp, (uint32_t)strlen(session->remote.banner));
    hok &= EVP_DigestUpdate(*(&ctx), exchange_state->h_sig_comp, 4);
    hok &= EVP_DigestUpdate(*(&ctx), session->remote.banner, strlen(session->remote.banner));
    ssh2_htonu32(exchange_state->h_sig_comp, (uint32_t)session->local.kexinit_len);
    hok &= EVP_DigestUpdate(*(&ctx), exchange_state->h_sig_comp, 4);
    hok &= EVP_DigestUpdate(*(&ctx), session->local.kexinit, session->local.kexinit_len);
    ssh2_htonu32(exchange_state->h_sig_comp, (uint32_t)session->remote.kexinit_len);
    hok &= EVP_DigestUpdate(*(&ctx), exchange_state->h_sig_comp, 4);
    hok &= EVP_DigestUpdate(*(&ctx), session->remote.kexinit, session->remote.kexinit_len);
    ssh2_htonu32(exchange_state->h_sig_comp, session->server_hostkey_len);
    hok &= EVP_DigestUpdate(*(&ctx), exchange_state->h_sig_comp, 4);
    hok &= EVP_DigestUpdate(*(&ctx), session->server_hostkey, session->server_hostkey_len);
    if (packet_type_init == 32) {
      ssh2_htonu32(exchange_state->h_sig_comp, 2048);
      ssh2_htonu32(exchange_state->h_sig_comp + 4, 4096);
      ssh2_htonu32(exchange_state->h_sig_comp + 8, 8192);
      hok &= EVP_DigestUpdate(*(&ctx), exchange_state->h_sig_comp, 12);
    }
    if (midhash)
      hok &= EVP_DigestUpdate(*(&ctx), midhash, midhash_len);
    hok &= EVP_DigestUpdate(*(&ctx), exchange_state->e_packet + 1, exchange_state->e_packet_len - 1);
    ssh2_htonu32(exchange_state->h_sig_comp, (uint32_t)exchange_state->f_value_len);
    hok &= EVP_DigestUpdate(*(&ctx), exchange_state->h_sig_comp, 4);
    hok &= EVP_DigestUpdate(*(&ctx), exchange_state->f_value, exchange_state->f_value_len);
    hok &= EVP_DigestUpdate(*(&ctx), exchange_state->k_value, exchange_state->k_value_len);
    hok &= ssh2_hash_final(&ctx, exchange_state->h_sig_comp, (sizeof((exchange_state->h_sig_comp))));
    if (!hok) {
      ret = ssh2_err(session, (-54), "Failed to calculate hash DH-SHA");
      goto clean_exit;
    }
    err = session->hostkey->sig_verify(session, exchange_state->h_sig, exchange_state->h_sig_len, exchange_state->h_sig_comp, digest_len, &session->server_hostkey_abstract);
    if (err) {
      do {
      } while (0);
      ret = ssh2_err(session, (-11), "Unable to verify host key signature DH-SHA");
      goto clean_exit;
    }
    do {
    } while (0);
    exchange_state->c = 21;
    exchange_state->state = ssh2_NB_state_sent2;
  }
  if (exchange_state->state == ssh2_NB_state_sent2) {
    rc = ssh2_transport_send(session, &exchange_state->c, 1, ((void *)0), 0);
    if (rc == (-37))
      return rc;
    else
      if (rc) {
        ret = ssh2_err(session, rc, "Unable to send NEWKEYS message DH-SHA");
        goto clean_exit;
      }
    exchange_state->state = ssh2_NB_state_sent3;
  }
  if (exchange_state->state == ssh2_NB_state_sent3) {
    ret = kex_finish(session, exchange_state, hash_alg, digest_len);
    if (ret == (-37))
      return ret;
  }
  clean_exit:
  kex_diffie_hellman_state_cleanup(session, exchange_state);
  return ret;
}

c_typedef int (*diffie_hellman_hash_func_t)(LIBSSH2_SESSION *, BIGNUM *, BIGNUM *, int, const EVP_MD *, size_t, unsigned char, unsigned char, unsigned char *, size_t, struct kmdhgGPshakex_state *);

c_fn static int kex_method_diffie_hellman_group14_key_exchange(LIBSSH2_SESSION * session, struct key_exchange_state_low * key_state, const EVP_MD * hash_alg, size_t digest_len, diffie_hellman_hash_func_t hashfunc) {
  static const unsigned char p_value[256] = {
    255, 255, 255, 255, 255, 255, 255, 255,
    201, 15, 218, 162, 33, 104, 194, 52,
    196, 198, 98, 139, 128, 220, 28, 209,
    41, 2, 78, 8, 138, 103, 204, 116,
    2, 11, 190, 166, 59, 19, 155, 34,
    81, 74, 8, 121, 142, 52, 4, 221,
    239, 149, 25, 179, 205, 58, 67, 27,
    48, 43, 10, 109, 242, 95, 20, 55,
    79, 225, 53, 109, 109, 81, 194, 69,
    228, 133, 181, 118, 98, 94, 126, 198,
    244, 76, 66, 233, 166, 55, 237, 107,
    11, 255, 92, 182, 244, 6, 183, 237,
    238, 56, 107, 251, 90, 137, 159, 165,
    174, 159, 36, 17, 124, 75, 31, 230,
    73, 40, 102, 81, 236, 228, 91, 61,
    194, 0, 124, 184, 161, 99, 191, 5,
    152, 218, 72, 54, 28, 85, 211, 154,
    105, 22, 63, 168, 253, 36, 207, 95,
    131, 101, 93, 35, 220, 163, 173, 150,
    28, 98, 243, 86, 32, 133, 82, 187,
    158, 213, 41, 7, 112, 150, 150, 109,
    103, 12, 53, 78, 74, 188, 152, 4,
    241, 116, 108, 8, 202, 24, 33, 124,
    50, 144, 94, 70, 46, 54, 206, 59,
    227, 158, 119, 44, 24, 14, 134, 3,
    155, 39, 131, 162, 236, 7, 162, 143,
    181, 197, 93, 240, 111, 76, 82, 201,
    222, 43, 203, 246, 149, 88, 23, 24,
    57, 149, 73, 124, 234, 149, 106, 229,
    21, 210, 38, 24, 152, 250, 5, 16,
    21, 114, 142, 90, 138, 172, 170, 104,
    255, 255, 255, 255, 255, 255, 255, 255
  };
  int ret;
  if (key_state->state == ssh2_NB_state_idle) {
    key_state->p = ((void *)0);
    key_state->g = BN_new();
    if (!key_state->g || !BN_set_word(key_state->g, 2)) {
      ret = ssh2_err(session, (-6), "Failed to allocate key state g.");
      goto clean_exit;
    } else
      if (ssh2_bn_from_bin(&key_state->p, p_value, 256)) {
        ret = ssh2_err(session, (-6), "Failed to allocate key state p.");
        goto clean_exit;
      }
    do {
    } while (0);
    key_state->state = ssh2_NB_state_created;
  }
  ret = hashfunc(session, key_state->g, key_state->p, 256, hash_alg, digest_len, 30, 31, ((void *)0), 0, &key_state->exchange_state);
  if (ret == (-37))
    return ret;
  clean_exit:
  kex_diffie_hellman_cleanup(session, key_state);
  return ret;
}

c_fn static int kex_method_diffie_hellman_group14_sha256_key_exchange(LIBSSH2_SESSION * session, struct key_exchange_state_low * key_state) {
  return kex_method_diffie_hellman_group14_key_exchange(session, key_state, EVP_sha256(), 32, kex_diffie_hellman_sha);
}

c_fn static int kex_method_diffie_hellman_group16_sha512_key_exchange(LIBSSH2_SESSION * session, struct key_exchange_state_low * key_state) {
  static const unsigned char p_value[512] = {
    255, 255, 255, 255, 255, 255, 255, 255,
    201, 15, 218, 162, 33, 104, 194, 52,
    196, 198, 98, 139, 128, 220, 28, 209,
    41, 2, 78, 8, 138, 103, 204, 116,
    2, 11, 190, 166, 59, 19, 155, 34,
    81, 74, 8, 121, 142, 52, 4, 221,
    239, 149, 25, 179, 205, 58, 67, 27,
    48, 43, 10, 109, 242, 95, 20, 55,
    79, 225, 53, 109, 109, 81, 194, 69,
    228, 133, 181, 118, 98, 94, 126, 198,
    244, 76, 66, 233, 166, 55, 237, 107,
    11, 255, 92, 182, 244, 6, 183, 237,
    238, 56, 107, 251, 90, 137, 159, 165,
    174, 159, 36, 17, 124, 75, 31, 230,
    73, 40, 102, 81, 236, 228, 91, 61,
    194, 0, 124, 184, 161, 99, 191, 5,
    152, 218, 72, 54, 28, 85, 211, 154,
    105, 22, 63, 168, 253, 36, 207, 95,
    131, 101, 93, 35, 220, 163, 173, 150,
    28, 98, 243, 86, 32, 133, 82, 187,
    158, 213, 41, 7, 112, 150, 150, 109,
    103, 12, 53, 78, 74, 188, 152, 4,
    241, 116, 108, 8, 202, 24, 33, 124,
    50, 144, 94, 70, 46, 54, 206, 59,
    227, 158, 119, 44, 24, 14, 134, 3,
    155, 39, 131, 162, 236, 7, 162, 143,
    181, 197, 93, 240, 111, 76, 82, 201,
    222, 43, 203, 246, 149, 88, 23, 24,
    57, 149, 73, 124, 234, 149, 106, 229,
    21, 210, 38, 24, 152, 250, 5, 16,
    21, 114, 142, 90, 138, 170, 196, 45,
    173, 51, 23, 13, 4, 80, 122, 51,
    168, 85, 33, 171, 223, 28, 186, 100,
    236, 251, 133, 4, 88, 219, 239, 10,
    138, 234, 113, 87, 93, 6, 12, 125,
    179, 151, 15, 133, 166, 225, 228, 199,
    171, 245, 174, 140, 219, 9, 51, 215,
    30, 140, 148, 224, 74, 37, 97, 157,
    206, 227, 210, 38, 26, 210, 238, 107,
    241, 47, 250, 6, 217, 138, 8, 100,
    216, 118, 2, 115, 62, 200, 106, 100,
    82, 31, 43, 24, 23, 123, 32, 12,
    187, 225, 23, 87, 122, 97, 93, 108,
    119, 9, 136, 192, 186, 217, 70, 226,
    8, 226, 79, 160, 116, 229, 171, 49,
    67, 219, 91, 252, 224, 253, 16, 142,
    75, 130, 209, 32, 169, 33, 8, 1,
    26, 114, 60, 18, 167, 135, 230, 215,
    136, 113, 154, 16, 189, 186, 91, 38,
    153, 195, 39, 24, 106, 244, 226, 60,
    26, 148, 104, 52, 182, 21, 11, 218,
    37, 131, 233, 202, 42, 212, 76, 232,
    219, 187, 194, 219, 4, 222, 142, 249,
    46, 142, 252, 20, 31, 190, 202, 166,
    40, 124, 89, 71, 78, 107, 192, 93,
    153, 178, 150, 79, 160, 144, 195, 162,
    35, 59, 161, 134, 81, 91, 231, 237,
    31, 97, 41, 112, 206, 226, 215, 175,
    184, 27, 221, 118, 33, 112, 72, 28,
    208, 6, 145, 39, 213, 176, 90, 169,
    147, 180, 234, 152, 141, 143, 221, 193,
    134, 255, 183, 220, 144, 166, 192, 143,
    77, 244, 53, 201, 52, 6, 49, 153,
    255, 255, 255, 255, 255, 255, 255, 255
  };
  int ret;
  if (key_state->state == ssh2_NB_state_idle) {
    key_state->p = ((void *)0);
    key_state->g = BN_new();
    if (!key_state->g || !BN_set_word(key_state->g, 2)) {
      ret = ssh2_err(session, (-6), "Failed to allocate key state g.");
      goto clean_exit;
    }
    if (ssh2_bn_from_bin(&key_state->p, p_value, 512)) {
      ret = ssh2_err(session, (-6), "Failed to allocate key state p.");
      goto clean_exit;
    }
    do {
    } while (0);
    key_state->state = ssh2_NB_state_created;
  }
  ret = kex_diffie_hellman_sha(session, key_state->g, key_state->p, 512, EVP_sha512(), 64, 30, 31, ((void *)0), 0, &key_state->exchange_state);
  if (ret == (-37))
    return ret;
  clean_exit:
  kex_diffie_hellman_cleanup(session, key_state);
  return ret;
}

c_fn static int kex_method_diffie_hellman_group18_sha512_key_exchange(LIBSSH2_SESSION * session, struct key_exchange_state_low * key_state) {
  static const unsigned char p_value[1024] = {
    255, 255, 255, 255, 255, 255, 255, 255,
    201, 15, 218, 162, 33, 104, 194, 52,
    196, 198, 98, 139, 128, 220, 28, 209,
    41, 2, 78, 8, 138, 103, 204, 116,
    2, 11, 190, 166, 59, 19, 155, 34,
    81, 74, 8, 121, 142, 52, 4, 221,
    239, 149, 25, 179, 205, 58, 67, 27,
    48, 43, 10, 109, 242, 95, 20, 55,
    79, 225, 53, 109, 109, 81, 194, 69,
    228, 133, 181, 118, 98, 94, 126, 198,
    244, 76, 66, 233, 166, 55, 237, 107,
    11, 255, 92, 182, 244, 6, 183, 237,
    238, 56, 107, 251, 90, 137, 159, 165,
    174, 159, 36, 17, 124, 75, 31, 230,
    73, 40, 102, 81, 236, 228, 91, 61,
    194, 0, 124, 184, 161, 99, 191, 5,
    152, 218, 72, 54, 28, 85, 211, 154,
    105, 22, 63, 168, 253, 36, 207, 95,
    131, 101, 93, 35, 220, 163, 173, 150,
    28, 98, 243, 86, 32, 133, 82, 187,
    158, 213, 41, 7, 112, 150, 150, 109,
    103, 12, 53, 78, 74, 188, 152, 4,
    241, 116, 108, 8, 202, 24, 33, 124,
    50, 144, 94, 70, 46, 54, 206, 59,
    227, 158, 119, 44, 24, 14, 134, 3,
    155, 39, 131, 162, 236, 7, 162, 143,
    181, 197, 93, 240, 111, 76, 82, 201,
    222, 43, 203, 246, 149, 88, 23, 24,
    57, 149, 73, 124, 234, 149, 106, 229,
    21, 210, 38, 24, 152, 250, 5, 16,
    21, 114, 142, 90, 138, 170, 196, 45,
    173, 51, 23, 13, 4, 80, 122, 51,
    168, 85, 33, 171, 223, 28, 186, 100,
    236, 251, 133, 4, 88, 219, 239, 10,
    138, 234, 113, 87, 93, 6, 12, 125,
    179, 151, 15, 133, 166, 225, 228, 199,
    171, 245, 174, 140, 219, 9, 51, 215,
    30, 140, 148, 224, 74, 37, 97, 157,
    206, 227, 210, 38, 26, 210, 238, 107,
    241, 47, 250, 6, 217, 138, 8, 100,
    216, 118, 2, 115, 62, 200, 106, 100,
    82, 31, 43, 24, 23, 123, 32, 12,
    187, 225, 23, 87, 122, 97, 93, 108,
    119, 9, 136, 192, 186, 217, 70, 226,
    8, 226, 79, 160, 116, 229, 171, 49,
    67, 219, 91, 252, 224, 253, 16, 142,
    75, 130, 209, 32, 169, 33, 8, 1,
    26, 114, 60, 18, 167, 135, 230, 215,
    136, 113, 154, 16, 189, 186, 91, 38,
    153, 195, 39, 24, 106, 244, 226, 60,
    26, 148, 104, 52, 182, 21, 11, 218,
    37, 131, 233, 202, 42, 212, 76, 232,
    219, 187, 194, 219, 4, 222, 142, 249,
    46, 142, 252, 20, 31, 190, 202, 166,
    40, 124, 89, 71, 78, 107, 192, 93,
    153, 178, 150, 79, 160, 144, 195, 162,
    35, 59, 161, 134, 81, 91, 231, 237,
    31, 97, 41, 112, 206, 226, 215, 175,
    184, 27, 221, 118, 33, 112, 72, 28,
    208, 6, 145, 39, 213, 176, 90, 169,
    147, 180, 234, 152, 141, 143, 221, 193,
    134, 255, 183, 220, 144, 166, 192, 143,
    77, 244, 53, 201, 52, 2, 132, 146,
    54, 195, 250, 180, 210, 124, 112, 38,
    193, 212, 220, 178, 96, 38, 70, 222,
    201, 117, 30, 118, 61, 186, 55, 189,
    248, 255, 148, 6, 173, 158, 83, 14,
    229, 219, 56, 47, 65, 48, 1, 174,
    176, 106, 83, 237, 144, 39, 216, 49,
    23, 151, 39, 176, 134, 90, 137, 24,
    218, 62, 219, 235, 207, 155, 20, 237,
    68, 206, 108, 186, 206, 212, 187, 27,
    219, 127, 20, 71, 230, 204, 37, 75,
    51, 32, 81, 81, 43, 215, 175, 66,
    111, 184, 244, 1, 55, 140, 210, 191,
    89, 131, 202, 1, 198, 75, 146, 236,
    240, 50, 234, 21, 209, 114, 29, 3,
    244, 130, 215, 206, 110, 116, 254, 246,
    213, 94, 112, 47, 70, 152, 12, 130,
    181, 168, 64, 49, 144, 11, 28, 158,
    89, 231, 201, 127, 190, 199, 232, 243,
    35, 169, 122, 126, 54, 204, 136, 190,
    15, 29, 69, 183, 255, 88, 90, 197,
    75, 212, 7, 178, 43, 65, 84, 170,
    204, 143, 109, 126, 191, 72, 225, 216,
    20, 204, 94, 210, 15, 128, 55, 224,
    167, 151, 21, 238, 242, 155, 227, 40,
    6, 161, 213, 139, 183, 197, 218, 118,
    245, 80, 170, 61, 138, 31, 191, 240,
    235, 25, 204, 177, 163, 19, 213, 92,
    218, 86, 201, 236, 46, 242, 150, 50,
    56, 127, 232, 215, 110, 60, 4, 104,
    4, 62, 143, 102, 63, 72, 96, 238,
    18, 191, 45, 91, 11, 116, 116, 214,
    230, 148, 249, 30, 109, 190, 17, 89,
    116, 163, 146, 111, 18, 254, 229, 228,
    56, 119, 124, 182, 169, 50, 223, 140,
    216, 190, 196, 208, 115, 185, 49, 186,
    59, 200, 50, 182, 141, 157, 211, 0,
    116, 31, 167, 191, 138, 252, 71, 237,
    37, 118, 246, 147, 107, 164, 36, 102,
    58, 171, 99, 156, 90, 228, 245, 104,
    52, 35, 180, 116, 43, 241, 201, 120,
    35, 143, 22, 203, 227, 157, 101, 45,
    227, 253, 184, 190, 252, 132, 138, 217,
    34, 34, 46, 4, 164, 3, 124, 7,
    19, 235, 87, 168, 26, 35, 240, 199,
    52, 115, 252, 100, 108, 234, 48, 107,
    75, 203, 200, 134, 47, 131, 133, 221,
    250, 157, 75, 127, 162, 192, 135, 232,
    121, 104, 51, 3, 237, 91, 221, 58,
    6, 43, 60, 245, 179, 162, 120, 166,
    109, 42, 19, 248, 63, 68, 248, 45,
    223, 49, 14, 224, 116, 171, 106, 54,
    69, 151, 232, 153, 160, 37, 93, 193,
    100, 243, 28, 197, 8, 70, 133, 29,
    249, 171, 72, 25, 93, 237, 126, 161,
    177, 213, 16, 189, 126, 231, 77, 115,
    250, 243, 107, 195, 30, 207, 162, 104,
    53, 144, 70, 244, 235, 135, 159, 146,
    64, 9, 67, 139, 72, 28, 108, 215,
    136, 154, 0, 46, 213, 238, 56, 43,
    201, 25, 13, 166, 252, 2, 110, 71,
    149, 88, 228, 71, 86, 119, 233, 170,
    158, 48, 80, 226, 118, 86, 148, 223,
    200, 31, 86, 232, 128, 185, 110, 113,
    96, 201, 128, 221, 152, 237, 211, 223,
    255, 255, 255, 255, 255, 255, 255, 255
  };
  int ret;
  if (key_state->state == ssh2_NB_state_idle) {
    key_state->p = ((void *)0);
    key_state->g = BN_new();
    if (!key_state->g || !BN_set_word(key_state->g, 2)) {
      ret = ssh2_err(session, (-6), "Failed to allocate key state g.");
      goto clean_exit;
    } else
      if (ssh2_bn_from_bin(&key_state->p, p_value, 1024)) {
        ret = ssh2_err(session, (-6), "Failed to allocate key state p.");
        goto clean_exit;
      }
    do {
    } while (0);
    key_state->state = ssh2_NB_state_created;
  }
  ret = kex_diffie_hellman_sha(session, key_state->g, key_state->p, 1024, EVP_sha512(), 64, 30, 31, ((void *)0), 0, &key_state->exchange_state);
  if (ret == (-37))
    return ret;
  clean_exit:
  kex_diffie_hellman_cleanup(session, key_state);
  return ret;
}

c_fn static int kex_method_diffie_hellman_group_exchange_sha256_key_exchange(LIBSSH2_SESSION * session, struct key_exchange_state_low * key_state) {
  int ret = 0;
  int rc;
  if (key_state->state == ssh2_NB_state_idle) {
    key_state->p = ((void *)0);
    key_state->g = ((void *)0);
    key_state->request[0] = 34;
    ssh2_htonu32(key_state->request + 1, 2048);
    ssh2_htonu32(key_state->request + 5, 4096);
    ssh2_htonu32(key_state->request + 9, 8192);
    key_state->request_len = 13;
    do {
    } while (0);
    key_state->state = ssh2_NB_state_created;
  }
  if (key_state->state == ssh2_NB_state_created) {
    rc = ssh2_transport_send(session, key_state->request, key_state->request_len, ((void *)0), 0);
    if (rc == (-37))
      return rc;
    else
      if (rc) {
        ret = ssh2_err(session, rc, "Unable to send Group Exchange Request SHA256");
        goto dh_gex_clean_exit;
      }
    key_state->state = ssh2_NB_state_sent;
  }
  if (key_state->state == ssh2_NB_state_sent) {
    rc = ssh2_packet_require(session, 31, &key_state->data, &key_state->data_len, 0, ((void *)0), 0, &key_state->req_state);
    if (rc == (-37))
      return rc;
    else
      if (rc) {
        ret = ssh2_err(session, rc, "Timeout waiting for GEX_GROUP reply SHA256");
        goto dh_gex_clean_exit;
      }
    key_state->state = ssh2_NB_state_sent1;
  }
  if (key_state->state == ssh2_NB_state_sent1) {
    unsigned char * p;
    unsigned char * g;
    size_t p_len;
    size_t g_len;
    struct string_buf buf;
    size_t bits;
    if (key_state->data_len < 9) {
      ret = ssh2_err(session, (-14), "Unexpected key length DH-SHA256");
      goto dh_gex_clean_exit;
    }
    buf.data = key_state->data;
    buf.dataptr = buf.data;
    buf.len = key_state->data_len;
    buf.dataptr++;
    if (ssh2_get_bignum_bytes(&buf, &p, &p_len)) {
      ret = ssh2_err(session, (-14), "Unexpected value DH-SHA256 p");
      goto dh_gex_clean_exit;
    }
    if (ssh2_get_bignum_bytes(&buf, &g, &g_len)) {
      ret = ssh2_err(session, (-14), "Unexpected value DH-SHA256 g");
      goto dh_gex_clean_exit;
    }
    if (ssh2_bn_from_bin(&key_state->p, p, p_len)) {
      ret = ssh2_err(session, (-14), "Invalid DH-SHA256 p");
      goto dh_gex_clean_exit;
    }
    bits = ((size_t)BN_num_bits(key_state->p));
    if (bits < 2048 || bits > 8192) {
      ret = ssh2_err(session, (-14), "DH-SHA256 p out of range");
      goto dh_gex_clean_exit;
    }
    if (ssh2_bn_from_bin(&key_state->g, g, g_len)) {
      ret = ssh2_err(session, (-14), "Invalid DH-SHA256 g");
      goto dh_gex_clean_exit;
    }
    ret = kex_diffie_hellman_sha(session, key_state->g, key_state->p, (int)p_len, EVP_sha256(), 32, 32, 33, key_state->data + 1, key_state->data_len - 1, &key_state->exchange_state);
    if (ret == (-37))
      return ret;
  }
  dh_gex_clean_exit:
  kex_diffie_hellman_cleanup(session, key_state);
  return ret;
}

c_fn static int kex_method_ec_sha_hash_create_verify(LIBSSH2_SESSION * session, struct kmdhgGPshakex_state * exchange_state, unsigned char * public_key, size_t public_key_len, unsigned char * public_pq_key, size_t public_pq_key_len, unsigned char * server_public_key, size_t server_public_key_len, const EVP_MD * hash_alg, size_t digest_len, const char * signerr) {
  EVP_MD_CTX * ctx;
  int err;
  int hok;
  hok = ssh2_hash_init(&ctx, hash_alg);
  if (!hok)
    return ssh2_err(session, (-53), "Unable to initialize hash context EC/ED");
  if (session->local.banner) {
    ssh2_htonu32(exchange_state->h_sig_comp, (uint32_t)(strlen(session->local.banner) - 2));
    hok &= EVP_DigestUpdate(*(&ctx), exchange_state->h_sig_comp, 4);
    hok &= EVP_DigestUpdate(*(&ctx), session->local.banner, strlen(session->local.banner) - 2);
  } else {
    ssh2_htonu32(exchange_state->h_sig_comp, (sizeof(("SSH-2.0-libssh2_1.11.2_DEV"))) - 1);
    hok &= EVP_DigestUpdate(*(&ctx), exchange_state->h_sig_comp, 4);
    hok &= EVP_DigestUpdate(*(&ctx), "SSH-2.0-libssh2_1.11.2_DEV", (sizeof(("SSH-2.0-libssh2_1.11.2_DEV"))) - 1);
  }
  ssh2_htonu32(exchange_state->h_sig_comp, (uint32_t)strlen(session->remote.banner));
  hok &= EVP_DigestUpdate(*(&ctx), exchange_state->h_sig_comp, 4);
  hok &= EVP_DigestUpdate(*(&ctx), session->remote.banner, strlen(session->remote.banner));
  ssh2_htonu32(exchange_state->h_sig_comp, (uint32_t)session->local.kexinit_len);
  hok &= EVP_DigestUpdate(*(&ctx), exchange_state->h_sig_comp, 4);
  hok &= EVP_DigestUpdate(*(&ctx), session->local.kexinit, session->local.kexinit_len);
  ssh2_htonu32(exchange_state->h_sig_comp, (uint32_t)session->remote.kexinit_len);
  hok &= EVP_DigestUpdate(*(&ctx), exchange_state->h_sig_comp, 4);
  hok &= EVP_DigestUpdate(*(&ctx), session->remote.kexinit, session->remote.kexinit_len);
  ssh2_htonu32(exchange_state->h_sig_comp, session->server_hostkey_len);
  hok &= EVP_DigestUpdate(*(&ctx), exchange_state->h_sig_comp, 4);
  hok &= EVP_DigestUpdate(*(&ctx), session->server_hostkey, session->server_hostkey_len);
  ssh2_htonu32(exchange_state->h_sig_comp, (uint32_t)(public_pq_key_len + public_key_len));
  hok &= EVP_DigestUpdate(*(&ctx), exchange_state->h_sig_comp, 4);
  if (public_pq_key && public_pq_key_len)
    hok &= EVP_DigestUpdate(*(&ctx), public_pq_key, public_pq_key_len);
  hok &= EVP_DigestUpdate(*(&ctx), public_key, public_key_len);
  ssh2_htonu32(exchange_state->h_sig_comp, (uint32_t)server_public_key_len);
  hok &= EVP_DigestUpdate(*(&ctx), exchange_state->h_sig_comp, 4);
  hok &= EVP_DigestUpdate(*(&ctx), server_public_key, server_public_key_len);
  hok &= EVP_DigestUpdate(*(&ctx), exchange_state->k_value, exchange_state->k_value_len);
  hok &= ssh2_hash_final(&ctx, exchange_state->h_sig_comp, (sizeof((exchange_state->h_sig_comp))));
  if (!hok)
    return ssh2_err(session, (-54), "Failed to calculate hash EC/ED");
  err = session->hostkey->sig_verify(session, exchange_state->h_sig, exchange_state->h_sig_len, exchange_state->h_sig_comp, digest_len, &session->server_hostkey_abstract);
  if (err) {
    do {
    } while (0);
    return ssh2_err(session, (-11), signerr);
  }
  return 0;
}

c_fn static void kex_ecdh_exchange_state_cleanup(LIBSSH2_SESSION * session, struct kmdhgGPshakex_state * exchange_state) {
  BN_clear_free(exchange_state->k);
  exchange_state->k = ((void *)0);
  if (exchange_state->k_value) {
    ssh2_zero_free(session, exchange_state->k_value, exchange_state->k_value_len);
    exchange_state->k_value = ((void *)0);
  }
  exchange_state->state = ssh2_NB_state_idle;
}

c_fn static void kex_method_ecdh_cleanup(LIBSSH2_SESSION * session, struct key_exchange_state_low * key_state) {
  if (key_state->public_key_oct)
    do {
      (session)->free(key_state->public_key_oct, &(session)->abstract);
      (key_state->public_key_oct) = ((void *)0);
    } while (0);
  if (key_state->private_key) {
    (EVP_PKEY_free(key_state->private_key), (void)(session));
    key_state->private_key = ((void *)0);
  }
  if (key_state->data)
    do {
      (session)->free(key_state->data, &(session)->abstract);
      (key_state->data) = ((void *)0);
    } while (0);
  key_state->state = ssh2_NB_state_idle;
  if (key_state->exchange_state.state != ssh2_NB_state_idle)
    kex_ecdh_exchange_state_cleanup(session, &key_state->exchange_state);
}

c_fn static int kex_ecdh_sha2_nistp(LIBSSH2_SESSION * session, ssh2_curve_type curve, unsigned char * data, size_t data_len, unsigned char * public_key, size_t public_key_len, EVP_PKEY * private_key, struct kmdhgGPshakex_state * exchange_state) {
  int ret = 0;
  int rc;
  const EVP_MD * hash_alg;
  size_t digest_len = 0;
  if (curve == SSH2_EC_CURVE_NISTP256) {
    hash_alg = EVP_sha256();
    digest_len = 32;
  } else
    if (curve == SSH2_EC_CURVE_NISTP384) {
      hash_alg = EVP_sha384();
      digest_len = 48;
    } else
      if (curve == SSH2_EC_CURVE_NISTP521) {
        hash_alg = EVP_sha512();
        digest_len = 64;
      } else {
        ret = ssh2_err(session, (-5), "Unexpected ecdh-sha2-nistp curve type");
        goto clean_exit;
      }
  if (exchange_state->state == ssh2_NB_state_idle) {
    exchange_state->k = BN_new();
    exchange_state->state = ssh2_NB_state_created;
  }
  if (exchange_state->state == ssh2_NB_state_created) {
    unsigned char * server_public_key;
    size_t server_public_key_len;
    struct string_buf buf;
    if (!data) {
      ret = ssh2_err(session, (-14), "Missing host key data");
      goto clean_exit;
    }
    ret = kex_proc_hostkey(session, &buf, exchange_state, data, data_len);
    if (ret)
      goto clean_exit;
    if (ssh2_get_string(&buf, &server_public_key, &server_public_key_len)) {
      ret = ssh2_err(session, (-14), "Unexpected ECDH server public key");
      goto clean_exit;
    }
    if (ssh2_get_string(&buf, &exchange_state->h_sig, &exchange_state->h_sig_len)) {
      ret = ssh2_err(session, (-10), "Unexpected ECDH server sig length");
      goto clean_exit;
    }
    rc = ssh2_ecdh_gen_k(&exchange_state->k, session, private_key, server_public_key, server_public_key_len);
    if (rc) {
      ret = ssh2_err(session, (-5), "Unable to create ECDH shared secret");
      goto clean_exit;
    }
    exchange_state->k_value_len = ((size_t)((BN_num_bits(exchange_state->k) + 7) / 8)) + 5;
    if (((size_t)BN_num_bits(exchange_state->k)) % 8)
      exchange_state->k_value_len.-;
    exchange_state->k_value = (session)->alloc(exchange_state->k_value_len, &(session)->abstract);
    if (!exchange_state->k_value) {
      ret = ssh2_err(session, (-6), "Unable to allocate buffer for ECDH K");
      goto clean_exit;
    }
    ssh2_htonu32(exchange_state->k_value, (uint32_t)(exchange_state->k_value_len - 4));
    if (((size_t)BN_num_bits(exchange_state->k)) % 8) {
      if ((BN_bn2bin(exchange_state->k, exchange_state->k_value + 4) <= 0)) {
        ret = ssh2_err(session, (-41), "Cannot write exchange_state->k");
        goto clean_exit;
      }
    } else {
      exchange_state->k_value[4] = 0;
      if ((BN_bn2bin(exchange_state->k, exchange_state->k_value + 5) <= 0)) {
        ret = ssh2_err(session, (-41), "Cannot write exchange_state->k");
        goto clean_exit;
      }
    }
    ret = kex_method_ec_sha_hash_create_verify(session, exchange_state, public_key, public_key_len, ((void *)0), 0, server_public_key, server_public_key_len, hash_alg, digest_len, "Unable to verify host key signature ECDH");
    if (ret)
      goto clean_exit;
    exchange_state->c = 21;
    exchange_state->state = ssh2_NB_state_sent;
  }
  if (exchange_state->state == ssh2_NB_state_sent) {
    rc = ssh2_transport_send(session, &exchange_state->c, 1, ((void *)0), 0);
    if (rc == (-37))
      return rc;
    else
      if (rc) {
        ret = ssh2_err(session, rc, "Unable to send NEWKEYS message ECDH");
        goto clean_exit;
      }
    exchange_state->state = ssh2_NB_state_sent2;
  }
  if (exchange_state->state == ssh2_NB_state_sent2) {
    ret = kex_finish(session, exchange_state, hash_alg, digest_len);
    if (ret == (-37))
      return ret;
  }
  clean_exit:
  kex_ecdh_exchange_state_cleanup(session, exchange_state);
  return ret;
}

c_fn static int kex_session_curve_type(const char * name, ssh2_curve_type * out_curve) {
  ssh2_curve_type curve;
  if (!name)
    return -1;
  if (!strcmp(name, "mlkem768nistp256-sha256") || !strcmp(name, "ecdh-sha2-nistp256"))
    curve = SSH2_EC_CURVE_NISTP256;
  else
    if (!strcmp(name, "mlkem1024nistp384-sha384") || !strcmp(name, "ecdh-sha2-nistp384"))
      curve = SSH2_EC_CURVE_NISTP384;
    else
      if (!strcmp(name, "ecdh-sha2-nistp521"))
        curve = SSH2_EC_CURVE_NISTP521;
      else
        return -1;
  if (out_curve)
    *out_curve = curve;
  return 0;
}

c_fn static int kex_method_ecdh_key_exchange(LIBSSH2_SESSION * session, struct key_exchange_state_low * key_state) {
  int ret = 0;
  int rc = 0;
  unsigned char * s;
  ssh2_curve_type curve;
  if (key_state->state == ssh2_NB_state_idle) {
    key_state->public_key_oct = ((void *)0);
    key_state->state = ssh2_NB_state_created;
  }
  if (key_state->state == ssh2_NB_state_created) {
    rc = kex_session_curve_type(session->kex->name, &curve);
    if (rc) {
      ret = ssh2_err(session, -1, "Unrecognized KEX nistp curve type");
      goto ecdh_clean_exit;
    }
    rc = ssh2_ecdsa_create_key(&key_state->private_key, session, &key_state->public_key_oct, &key_state->public_key_oct_len, curve);
    if (rc) {
      ret = ssh2_err(session, rc, "Unable to create private key");
      goto ecdh_clean_exit;
    }
    key_state->request[0] = 30;
    s = key_state->request + 1;
    ssh2_store_str(&s, key_state->public_key_oct, key_state->public_key_oct_len);
    key_state->request_len = key_state->public_key_oct_len + 5;
    do {
    } while (0);
    key_state->state = ssh2_NB_state_sent;
  }
  if (key_state->state == ssh2_NB_state_sent) {
    rc = ssh2_transport_send(session, key_state->request, key_state->request_len, ((void *)0), 0);
    if (rc == (-37))
      return rc;
    else
      if (rc) {
        ret = ssh2_err(session, rc, "Unable to send ECDH_INIT");
        goto ecdh_clean_exit;
      }
    key_state->state = ssh2_NB_state_sent1;
  }
  if (key_state->state == ssh2_NB_state_sent1) {
    rc = ssh2_packet_require(session, 31, &key_state->data, &key_state->data_len, 0, ((void *)0), 0, &key_state->req_state);
    if (rc == (-37))
      return rc;
    else
      if (rc) {
        ret = ssh2_err(session, rc, "Timeout waiting for ECDH_REPLY reply");
        goto ecdh_clean_exit;
      }
    key_state->state = ssh2_NB_state_sent2;
  }
  if (key_state->state == ssh2_NB_state_sent2) {
    rc = kex_session_curve_type(session->kex->name, &curve);
    if (rc) {
      ret = ssh2_err(session, -1, "Unrecognized KEX nistp curve type");
      goto ecdh_clean_exit;
    }
    ret = kex_ecdh_sha2_nistp(session, curve, key_state->data, key_state->data_len, key_state->public_key_oct, key_state->public_key_oct_len, key_state->private_key, &key_state->exchange_state);
    if (ret == (-37))
      return ret;
  }
  ecdh_clean_exit:
  kex_method_ecdh_cleanup(session, key_state);
  return ret;
}

c_fn static void kex_curve25519_exchange_state_cleanup(LIBSSH2_SESSION * session, struct kmdhgGPshakex_state * exchange_state) {
  BN_clear_free(exchange_state->k);
  exchange_state->k = ((void *)0);
  if (exchange_state->k_value) {
    ssh2_zero_free(session, exchange_state->k_value, exchange_state->k_value_len);
    exchange_state->k_value = ((void *)0);
  }
  exchange_state->state = ssh2_NB_state_idle;
}

c_fn static void kex_method_curve25519_cleanup(LIBSSH2_SESSION * session, struct key_exchange_state_low * key_state) {
  ssh2_zero_free(session, key_state->curve25519_public_key, 32);
  key_state->curve25519_public_key = ((void *)0);
  ssh2_zero_free(session, key_state->curve25519_private_key, 32);
  key_state->curve25519_private_key = ((void *)0);
  if (key_state->data)
    do {
      (session)->free(key_state->data, &(session)->abstract);
      (key_state->data) = ((void *)0);
    } while (0);
  key_state->state = ssh2_NB_state_idle;
  if (key_state->exchange_state.state != ssh2_NB_state_idle)
    kex_curve25519_exchange_state_cleanup(session, &key_state->exchange_state);
}

c_fn static int kex_curve25519_sha256(LIBSSH2_SESSION * session, unsigned char * data, size_t data_len, unsigned char * public_key, unsigned char * private_key, struct kmdhgGPshakex_state * exchange_state) {
  int ret = 0;
  int rc;
  if (exchange_state->state == ssh2_NB_state_idle) {
    exchange_state->k = BN_new();
    exchange_state->state = ssh2_NB_state_created;
  }
  if (exchange_state->state == ssh2_NB_state_created) {
    unsigned char * server_public_key;
    size_t server_public_key_len;
    size_t public_key_len = 32;
    struct string_buf buf;
    if (!data) {
      ret = ssh2_err(session, (-14), "Missing host key data");
      goto clean_exit;
    }
    ret = kex_proc_hostkey(session, &buf, exchange_state, data, data_len);
    if (ret)
      goto clean_exit;
    if (ssh2_get_string(&buf, &server_public_key, &server_public_key_len)) {
      ret = ssh2_err(session, (-14), "Unexpected curve25519 server public key");
      goto clean_exit;
    }
    if (server_public_key_len != public_key_len) {
      ret = ssh2_err(session, (-10), "Unexpected curve25519 server public key length");
      goto clean_exit;
    }
    if (ssh2_get_string(&buf, &exchange_state->h_sig, &exchange_state->h_sig_len)) {
      ret = ssh2_err(session, (-10), "Unexpected curve25519 server sig length");
      goto clean_exit;
    }
    rc = ssh2_curve25519_gen_k(&exchange_state->k, private_key, server_public_key);
    if (rc) {
      ret = ssh2_err(session, (-5), "Unable to create curve25519 shared secret");
      goto clean_exit;
    }
    exchange_state->k_value_len = ((size_t)((BN_num_bits(exchange_state->k) + 7) / 8)) + 5;
    if (((size_t)BN_num_bits(exchange_state->k)) % 8)
      exchange_state->k_value_len.-;
    exchange_state->k_value = (session)->alloc(exchange_state->k_value_len, &(session)->abstract);
    if (!exchange_state->k_value) {
      ret = ssh2_err(session, (-6), "Unable to allocate buffer for K");
      goto clean_exit;
    }
    ssh2_htonu32(exchange_state->k_value, (uint32_t)(exchange_state->k_value_len - 4));
    if (((size_t)BN_num_bits(exchange_state->k)) % 8) {
      if ((BN_bn2bin(exchange_state->k, exchange_state->k_value + 4) <= 0)) {
        ret = ssh2_err(session, (-41), "Cannot write exchange_state->k");
        goto clean_exit;
      }
    } else {
      exchange_state->k_value[4] = 0;
      if ((BN_bn2bin(exchange_state->k, exchange_state->k_value + 5) <= 0)) {
        ret = ssh2_err(session, (-41), "Cannot write exchange_state->k");
        goto clean_exit;
      }
    }
    ret = kex_method_ec_sha_hash_create_verify(session, exchange_state, public_key, public_key_len, ((void *)0), 0, server_public_key, server_public_key_len, EVP_sha256(), 32, "Unable to verify host key signature curve25519");
    if (ret)
      goto clean_exit;
    exchange_state->c = 21;
    exchange_state->state = ssh2_NB_state_sent;
  }
  if (exchange_state->state == ssh2_NB_state_sent) {
    rc = ssh2_transport_send(session, &exchange_state->c, 1, ((void *)0), 0);
    if (rc == (-37))
      return rc;
    else
      if (rc) {
        ret = ssh2_err(session, rc, "Unable to send NEWKEYS message curve25519");
        goto clean_exit;
      }
    exchange_state->state = ssh2_NB_state_sent2;
  }
  if (exchange_state->state == ssh2_NB_state_sent2) {
    ret = kex_finish(session, exchange_state, EVP_sha256(), 32);
    if (ret == (-37))
      return ret;
  }
  clean_exit:
  kex_curve25519_exchange_state_cleanup(session, exchange_state);
  return ret;
}

c_fn static int kex_method_curve25519_key_exchange(LIBSSH2_SESSION * session, struct key_exchange_state_low * key_state) {
  int ret = 0;
  int rc = 0;
  if (key_state->state == ssh2_NB_state_idle) {
    key_state->public_key_oct = ((void *)0);
    key_state->state = ssh2_NB_state_created;
  }
  if (key_state->state == ssh2_NB_state_created) {
    unsigned char * s = ((void *)0);
    rc = strcmp(session->kex->name, "curve25519-sha256@libssh.org");
    if (rc)
      rc = strcmp(session->kex->name, "curve25519-sha256");
    if (rc) {
      ret = ssh2_err(session, -1, "Unrecognized KEX curve25519 curve type");
      goto clean_exit;
    }
    rc = ssh2_curve25519_new(session, &key_state->curve25519_public_key, &key_state->curve25519_private_key);
    if (rc) {
      ret = ssh2_err(session, rc, "Unable to create private key");
      goto clean_exit;
    }
    key_state->request[0] = 30;
    s = key_state->request + 1;
    ssh2_store_str(&s, key_state->curve25519_public_key, 32);
    key_state->request_len = 32 + 5;
    do {
    } while (0);
    key_state->state = ssh2_NB_state_sent;
  }
  if (key_state->state == ssh2_NB_state_sent) {
    rc = ssh2_transport_send(session, key_state->request, key_state->request_len, ((void *)0), 0);
    if (rc == (-37))
      return rc;
    else
      if (rc) {
        ret = ssh2_err(session, rc, "Unable to send ECDH_INIT");
        goto clean_exit;
      }
    key_state->state = ssh2_NB_state_sent1;
  }
  if (key_state->state == ssh2_NB_state_sent1) {
    rc = ssh2_packet_require(session, 31, &key_state->data, &key_state->data_len, 0, ((void *)0), 0, &key_state->req_state);
    if (rc == (-37))
      return rc;
    else
      if (rc) {
        ret = ssh2_err(session, rc, "Timeout waiting for ECDH_REPLY reply");
        goto clean_exit;
      }
    key_state->state = ssh2_NB_state_sent2;
  }
  if (key_state->state == ssh2_NB_state_sent2) {
    ret = kex_curve25519_sha256(session, key_state->data, key_state->data_len, key_state->curve25519_public_key, key_state->curve25519_private_key, &key_state->exchange_state);
    if (ret == (-37))
      return ret;
  }
  clean_exit:
  kex_method_curve25519_cleanup(session, key_state);
  return ret;
}

c_global static const struct kex_method kex_method_diffie_hellman_group14_sha256 = { "diffie-hellman-group14-sha256", kex_method_diffie_hellman_group14_sha256_key_exchange, kex_diffie_hellman_cleanup, 2 };

c_global static const struct kex_method kex_method_diffie_hellman_group16_sha512 = { "diffie-hellman-group16-sha512", kex_method_diffie_hellman_group16_sha512_key_exchange, kex_diffie_hellman_cleanup, 2 };

c_global static const struct kex_method kex_method_diffie_hellman_group18_sha512 = { "diffie-hellman-group18-sha512", kex_method_diffie_hellman_group18_sha512_key_exchange, kex_diffie_hellman_cleanup, 2 };

c_global static const struct kex_method kex_method_diffie_hellman_group_exchange_sha256 = { "diffie-hellman-group-exchange-sha256", kex_method_diffie_hellman_group_exchange_sha256_key_exchange, kex_diffie_hellman_cleanup, 2 };

c_global static const struct kex_method kex_method_ecdh_sha2_nistp256 = { "ecdh-sha2-nistp256", kex_method_ecdh_key_exchange, kex_method_ecdh_cleanup, 2 };

c_global static const struct kex_method kex_method_ecdh_sha2_nistp384 = { "ecdh-sha2-nistp384", kex_method_ecdh_key_exchange, kex_method_ecdh_cleanup, 2 };

c_global static const struct kex_method kex_method_ecdh_sha2_nistp521 = { "ecdh-sha2-nistp521", kex_method_ecdh_key_exchange, kex_method_ecdh_cleanup, 2 };

c_global static const struct kex_method kex_method_ssh_curve25519_sha256_libssh = { "curve25519-sha256@libssh.org", kex_method_curve25519_key_exchange, kex_method_curve25519_cleanup, 2 };

c_global static const struct kex_method kex_method_ssh_curve25519_sha256 = { "curve25519-sha256", kex_method_curve25519_key_exchange, kex_method_curve25519_cleanup, 2 };

c_global static const struct kex_method kex_method_extension_negotiation = { "ext-info-c", ((void *)0), ((void *)0), 0 };

c_global static const struct kex_method kex_method_strict_client_extension = { "kex-strict-c-v00@openssh.com", ((void *)0), ((void *)0), 0 };

c_global static const struct kex_method * kex_methods[12] = {
  &kex_method_ssh_curve25519_sha256, &kex_method_ssh_curve25519_sha256_libssh, &kex_method_ecdh_sha2_nistp256, &kex_method_ecdh_sha2_nistp384, &kex_method_ecdh_sha2_nistp521, &kex_method_diffie_hellman_group_exchange_sha256, &kex_method_diffie_hellman_group16_sha512, &kex_method_diffie_hellman_group18_sha512,
  &kex_method_diffie_hellman_group14_sha256, &kex_method_extension_negotiation, &kex_method_strict_client_extension, ((void *)0)
};

c_struct common_method {
  const char * name;
};

c_fn static size_t kex_method_strlen(const struct common_method * * method) {
  size_t len = 0;
  if (!method || !*method)
    return 0;
  while (*method && (*method)->name) {
    len += strlen((*method)->name) + 1;
    method++;
  }
  return len - 1;
}

c_fn static uint32_t kex_method_list(unsigned char * buf, uint32_t list_strlen, const struct common_method * * method) {
  ssh2_htonu32(buf, list_strlen);
  buf += 4;
  if (!method || !*method)
    return 4;
  while (*method && (*method)->name) {
    uint32_t mlen = (uint32_t)strlen((*method)->name);
    memcpy(buf, (*method)->name, mlen);
    buf += mlen;
    *(buf++) = ',';
    method++;
  }
  return list_strlen + 4;
}

c_fn static int kex_init(LIBSSH2_SESSION * session) {
  size_t data_len = 62;
  unsigned char * data;
  unsigned char * s;
  int rc;
  if (session->kexinit_state == ssh2_NB_state_idle) {
    uint32_t kex_len;
    uint32_t hostkey_len;
    uint32_t crypt_cs_len;
    uint32_t crypt_sc_len;
    uint32_t comp_cs_len;
    uint32_t comp_sc_len;
    uint32_t mac_cs_len;
    uint32_t mac_sc_len;
    uint32_t lang_cs_len;
    uint32_t lang_sc_len;
    kex_len = (uint32_t)((session->kex_prefs) ? strlen(session->kex_prefs) : kex_method_strlen((const struct common_method * *)(kex_methods)));
    hostkey_len = (uint32_t)((session->hostkey_prefs) ? strlen(session->hostkey_prefs) : kex_method_strlen((const struct common_method * *)(ssh2_hostkey_methods())));
    crypt_cs_len = (uint32_t)((session->local.crypt_prefs) ? strlen(session->local.crypt_prefs) : kex_method_strlen((const struct common_method * *)(ssh2_crypt_methods())));
    crypt_sc_len = (uint32_t)((session->remote.crypt_prefs) ? strlen(session->remote.crypt_prefs) : kex_method_strlen((const struct common_method * *)(ssh2_crypt_methods())));
    mac_cs_len = (uint32_t)((session->local.mac_prefs) ? strlen(session->local.mac_prefs) : kex_method_strlen((const struct common_method * *)(ssh2_mac_methods())));
    mac_sc_len = (uint32_t)((session->remote.mac_prefs) ? strlen(session->remote.mac_prefs) : kex_method_strlen((const struct common_method * *)(ssh2_mac_methods())));
    comp_cs_len = (uint32_t)((session->local.comp_prefs) ? strlen(session->local.comp_prefs) : kex_method_strlen((const struct common_method * *)(ssh2_comp_methods(session))));
    comp_sc_len = (uint32_t)((session->remote.comp_prefs) ? strlen(session->remote.comp_prefs) : kex_method_strlen((const struct common_method * *)(ssh2_comp_methods(session))));
    lang_cs_len = (uint32_t)((session->local.lang_prefs) ? strlen(session->local.lang_prefs) : kex_method_strlen((const struct common_method * *)(((void *)0))));
    lang_sc_len = (uint32_t)((session->remote.lang_prefs) ? strlen(session->remote.lang_prefs) : kex_method_strlen((const struct common_method * *)(((void *)0))));
    data_len += kex_len + hostkey_len + crypt_cs_len + crypt_sc_len + comp_cs_len + comp_sc_len + mac_cs_len + mac_sc_len + lang_cs_len + lang_sc_len;
    s = data = (session)->alloc(data_len, &(session)->abstract);
    if (!data)
      return ssh2_err(session, (-6), "Unable to allocate memory");
    *(s++) = 20;
    if (ssh2_random(s, 16)) {
      (session)->free(data, &(session)->abstract);
      return ssh2_err(session, (-49), "Unable to get random bytes for KEXINIT cookie");
    }
    s += 16;
    do {
      if (session->kex_prefs) {
        ssh2_htonu32(s, kex_len);
        (s) += 4;
        memcpy(s, session->kex_prefs, kex_len);
        (s) += (kex_len);
      } else
        (s) += kex_method_list(s, kex_len, (const struct common_method * *)(kex_methods));
    } while (0);
    do {
      if (session->hostkey_prefs) {
        ssh2_htonu32(s, hostkey_len);
        (s) += 4;
        memcpy(s, session->hostkey_prefs, hostkey_len);
        (s) += (hostkey_len);
      } else
        (s) += kex_method_list(s, hostkey_len, (const struct common_method * *)(ssh2_hostkey_methods()));
    } while (0);
    do {
      if (session->local.crypt_prefs) {
        ssh2_htonu32(s, crypt_cs_len);
        (s) += 4;
        memcpy(s, session->local.crypt_prefs, crypt_cs_len);
        (s) += (crypt_cs_len);
      } else
        (s) += kex_method_list(s, crypt_cs_len, (const struct common_method * *)(ssh2_crypt_methods()));
    } while (0);
    do {
      if (session->remote.crypt_prefs) {
        ssh2_htonu32(s, crypt_sc_len);
        (s) += 4;
        memcpy(s, session->remote.crypt_prefs, crypt_sc_len);
        (s) += (crypt_sc_len);
      } else
        (s) += kex_method_list(s, crypt_sc_len, (const struct common_method * *)(ssh2_crypt_methods()));
    } while (0);
    do {
      if (session->local.mac_prefs) {
        ssh2_htonu32(s, mac_cs_len);
        (s) += 4;
        memcpy(s, session->local.mac_prefs, mac_cs_len);
        (s) += (mac_cs_len);
      } else
        (s) += kex_method_list(s, mac_cs_len, (const struct common_method * *)(ssh2_mac_methods()));
    } while (0);
    do {
      if (session->remote.mac_prefs) {
        ssh2_htonu32(s, mac_sc_len);
        (s) += 4;
        memcpy(s, session->remote.mac_prefs, mac_sc_len);
        (s) += (mac_sc_len);
      } else
        (s) += kex_method_list(s, mac_sc_len, (const struct common_method * *)(ssh2_mac_methods()));
    } while (0);
    do {
      if (session->local.comp_prefs) {
        ssh2_htonu32(s, comp_cs_len);
        (s) += 4;
        memcpy(s, session->local.comp_prefs, comp_cs_len);
        (s) += (comp_cs_len);
      } else
        (s) += kex_method_list(s, comp_cs_len, (const struct common_method * *)(ssh2_comp_methods(session)));
    } while (0);
    do {
      if (session->remote.comp_prefs) {
        ssh2_htonu32(s, comp_sc_len);
        (s) += 4;
        memcpy(s, session->remote.comp_prefs, comp_sc_len);
        (s) += (comp_sc_len);
      } else
        (s) += kex_method_list(s, comp_sc_len, (const struct common_method * *)(ssh2_comp_methods(session)));
    } while (0);
    do {
      if (session->local.lang_prefs) {
        ssh2_htonu32(s, lang_cs_len);
        (s) += 4;
        memcpy(s, session->local.lang_prefs, lang_cs_len);
        (s) += (lang_cs_len);
      } else
        (s) += kex_method_list(s, lang_cs_len, (const struct common_method * *)(((void *)0)));
    } while (0);
    do {
      if (session->remote.lang_prefs) {
        ssh2_htonu32(s, lang_sc_len);
        (s) += 4;
        memcpy(s, session->remote.lang_prefs, lang_sc_len);
        (s) += (lang_sc_len);
      } else
        (s) += kex_method_list(s, lang_sc_len, (const struct common_method * *)(((void *)0)));
    } while (0);
    *(s++) = 0;
    ssh2_htonu32(s, 0);
    session->kexinit_state = ssh2_NB_state_created;
  } else {
    data = session->kexinit_data;
    data_len = session->kexinit_data_len;
    session->kexinit_data = ((void *)0);
    session->kexinit_data_len = 0;
  }
  rc = ssh2_transport_send(session, data, data_len, ((void *)0), 0);
  if (rc == (-37)) {
    session->kexinit_data = data;
    session->kexinit_data_len = data_len;
    return rc;
  } else
    if (rc) {
      (session)->free(data, &(session)->abstract);
      session->kexinit_state = ssh2_NB_state_idle;
      return ssh2_err(session, rc, "Unable to send KEXINIT packet to remote host");
    }
  if (session->local.kexinit)
    (session)->free(session->local.kexinit, &(session)->abstract);
  session->local.kexinit = data;
  session->local.kexinit_len = data_len;
  session->kexinit_state = ssh2_NB_state_idle;
  return 0;
}

c_fn const char * ssh2_kex_agree_instr(const char * haystack, size_t haystack_len, const char * needle, size_t needle_len) {
  const char * s;
  const char * end_haystack;
  size_t left;
  if (!haystack || !needle)
    return ((void *)0);
  if (haystack_len < needle_len || needle_len == 0)
    return ((void *)0);
  s = haystack;
  end_haystack = &haystack[haystack_len];
  left = end_haystack - s;
  if (!strncmp(haystack, needle, needle_len) && (needle_len == haystack_len || haystack[needle_len] == ','))
    return haystack;
  while ((s = memchr(s, ',', left)) != ((void *)0)) {
    left = end_haystack - s;
    if (left >= 1 && left <= haystack_len && left > needle_len) {
      s++;
      left.-;
    } else
      return ((void *)0);
    if (!strncmp(s, needle, needle_len) && (((s - haystack) + needle_len) == haystack_len || s[needle_len] == ','))
      return s;
  }
  return ((void *)0);
}

c_fn static const struct common_method * kex_get_method_by_name(const char * name, size_t name_len, const struct common_method * * methodlist) {
  while (*methodlist) {
    if (strlen((*methodlist)->name) == name_len && !strncmp((*methodlist)->name, name, name_len))
      return *methodlist;
    methodlist++;
  }
  return ((void *)0);
}

c_fn static int kex_agree_hostkey(LIBSSH2_SESSION * session, size_t kex_flags, const char * hostkey, size_t hostkey_len) {
  const struct hostkey_method * * hostkeyp = ssh2_hostkey_methods();
  const char * s;
  if (session->hostkey_prefs) {
    s = session->hostkey_prefs;
    while (s && *s) {
      const char * p = strchr(s, ',');
      size_t method_len = p ? (size_t)(p - s) : strlen(s);
      if (ssh2_kex_agree_instr(hostkey, hostkey_len, s, method_len)) {
        const struct hostkey_method * method = (const struct hostkey_method *)kex_get_method_by_name(s, method_len, (const struct common_method * *)hostkeyp);
        if (!method)
          return -1;
        if (((kex_flags & 1) == 0 || method->encrypt) && ((kex_flags & 2) == 0 || method->sig_verify)) {
          session->hostkey = method;
          return 0;
        }
      }
      s = p ? p + 1 : ((void *)0);
    }
    return -1;
  }
  while (hostkeyp && *hostkeyp && (*hostkeyp)->name) {
    s = ssh2_kex_agree_instr(hostkey, hostkey_len, (*hostkeyp)->name, strlen((*hostkeyp)->name));
    if (s && ((kex_flags & 1) == 0 || (*hostkeyp)->encrypt) && ((kex_flags & 2) == 0 || (*hostkeyp)->sig_verify)) {
      session->hostkey = *hostkeyp;
      return 0;
    }
    hostkeyp++;
  }
  return -1;
}

c_fn static int kex_agree_kex_hostkey(LIBSSH2_SESSION * session, const char * kex, size_t kex_len, const char * hostkey, size_t hostkey_len) {
  static const char strict[29] = "kex-strict-s-v00@openssh.com";
  const struct kex_method * * kexp = kex_methods;
  const char * s;
  if (ssh2_kex_agree_instr(kex, kex_len, strict, (sizeof((strict))) - 1))
    session->kex_strict = 1;
  if (session->kex_prefs) {
    s = session->kex_prefs;
    while (s && *s) {
      const char * q;
      const char * p = strchr(s, ',');
      size_t method_len = p ? (size_t)(p - s) : strlen(s);
      q = ssh2_kex_agree_instr(kex, kex_len, s, method_len);
      if (q) {
        const struct kex_method * method = (const struct kex_method *)kex_get_method_by_name(s, method_len, (const struct common_method * *)kexp);
        if (!method)
          return -1;
        if (method->exchange_keys && kex_agree_hostkey(session, method->flags, hostkey, hostkey_len) == 0) {
          session->kex = method;
          if (session->burn_optimistic_kexinit && kex == q)
            session->burn_optimistic_kexinit = 0;
          return 0;
        }
      }
      s = p ? p + 1 : ((void *)0);
    }
    return -1;
  }
  while (*kexp && (*kexp)->name) {
    s = ssh2_kex_agree_instr(kex, kex_len, (*kexp)->name, strlen((*kexp)->name));
    if (s && kex_agree_hostkey(session, (*kexp)->flags, hostkey, hostkey_len) == 0) {
      session->kex = *kexp;
      if (session->burn_optimistic_kexinit && kex == s)
        session->burn_optimistic_kexinit = 0;
      return 0;
    }
    kexp++;
  }
  return -1;
}

c_fn static int kex_agree_crypt(LIBSSH2_SESSION * session, struct endpoint_data * endpoint, const char * crypt, size_t crypt_len) {
  const struct crypt_method * * cryptp = ssh2_crypt_methods();
  const char * s;
  (void)session;
  if (endpoint->crypt_prefs) {
    s = endpoint->crypt_prefs;
    while (s && *s) {
      const char * p = strchr(s, ',');
      size_t method_len = p ? (size_t)(p - s) : strlen(s);
      if (ssh2_kex_agree_instr(crypt, crypt_len, s, method_len)) {
        const struct crypt_method * method = (const struct crypt_method *)kex_get_method_by_name(s, method_len, (const struct common_method * *)cryptp);
        if (!method)
          return -1;
        endpoint->crypt = method;
        return 0;
      }
      s = p ? p + 1 : ((void *)0);
    }
    return -1;
  }
  while (*cryptp && (*cryptp)->name) {
    s = ssh2_kex_agree_instr(crypt, crypt_len, (*cryptp)->name, strlen((*cryptp)->name));
    if (s) {
      endpoint->crypt = *cryptp;
      return 0;
    }
    cryptp++;
  }
  return -1;
}

c_fn static int kex_agree_mac(LIBSSH2_SESSION * session, struct endpoint_data * endpoint, const char * mac, size_t mac_len) {
  const struct mac_method * * macp = ssh2_mac_methods();
  const struct mac_method * override;
  const char * s;
  (void)session;
  override = ssh2_mac_override(endpoint->crypt);
  if (override) {
    endpoint->mac = override;
    return 0;
  }
  if (endpoint->mac_prefs) {
    s = endpoint->mac_prefs;
    while (s && *s) {
      const char * p = strchr(s, ',');
      size_t method_len = p ? (size_t)(p - s) : strlen(s);
      if (ssh2_kex_agree_instr(mac, mac_len, s, method_len)) {
        const struct mac_method * method = (const struct mac_method *)kex_get_method_by_name(s, method_len, (const struct common_method * *)macp);
        if (!method)
          return -1;
        endpoint->mac = method;
        return 0;
      }
      s = p ? p + 1 : ((void *)0);
    }
    return -1;
  }
  while (*macp && (*macp)->name) {
    s = ssh2_kex_agree_instr(mac, mac_len, (*macp)->name, strlen((*macp)->name));
    if (s) {
      endpoint->mac = *macp;
      return 0;
    }
    macp++;
  }
  return -1;
}

c_fn static int kex_agree_comp(LIBSSH2_SESSION * session, struct endpoint_data * endpoint, const char * comp, size_t comp_len) {
  const struct comp_method * * compp = ssh2_comp_methods(session);
  const char * s;
  (void)session;
  if (endpoint->comp_prefs) {
    s = endpoint->comp_prefs;
    while (s && *s) {
      const char * p = strchr(s, ',');
      size_t method_len = p ? (size_t)(p - s) : strlen(s);
      if (ssh2_kex_agree_instr(comp, comp_len, s, method_len)) {
        const struct comp_method * method = (const struct comp_method *)kex_get_method_by_name(s, method_len, (const struct common_method * *)compp);
        if (!method)
          return -1;
        endpoint->comp = method;
        return 0;
      }
      s = p ? p + 1 : ((void *)0);
    }
    return -1;
  }
  while (*compp && (*compp)->name) {
    s = ssh2_kex_agree_instr(comp, comp_len, (*compp)->name, strlen((*compp)->name));
    if (s) {
      endpoint->comp = *compp;
      return 0;
    }
    compp++;
  }
  return -1;
}

c_fn static int kex_agree_methods(LIBSSH2_SESSION * session, unsigned char * data, size_t data_len) {
  char * kex;
  char * hostkey;
  char * crypt_cs;
  char * crypt_sc;
  char * comp_cs;
  char * comp_sc;
  char * mac_cs;
  char * mac_sc;
  char * tmp;
  size_t kex_len;
  size_t hostkey_len;
  size_t crypt_cs_len;
  size_t crypt_sc_len;
  size_t comp_cs_len;
  size_t comp_sc_len;
  size_t mac_cs_len;
  size_t mac_sc_len;
  struct string_buf buf;
  if (data_len < 17)
    return -1;
  buf.data = data;
  buf.len = data_len;
  buf.dataptr = buf.data;
  buf.dataptr++;
  buf.dataptr += 16;
  if (ssh2_get_chars(&buf, &kex, &kex_len))
    return -1;
  if (ssh2_get_chars(&buf, &hostkey, &hostkey_len))
    return -1;
  if (ssh2_get_chars(&buf, &crypt_cs, &crypt_cs_len))
    return -1;
  if (ssh2_get_chars(&buf, &crypt_sc, &crypt_sc_len))
    return -1;
  if (ssh2_get_chars(&buf, &mac_cs, &mac_cs_len))
    return -1;
  if (ssh2_get_chars(&buf, &mac_sc, &mac_sc_len))
    return -1;
  if (ssh2_get_chars(&buf, &comp_cs, &comp_cs_len))
    return -1;
  if (ssh2_get_chars(&buf, &comp_sc, &comp_sc_len))
    return -1;
  if (ssh2_get_chars(&buf, &tmp, ((void *)0)))
    return -1;
  if (ssh2_get_chars(&buf, &tmp, ((void *)0)))
    return -1;
  if (ssh2_check_length(&buf, 1))
    session->burn_optimistic_kexinit = *(buf.dataptr++);
  else
    return -1;
  if (kex_agree_kex_hostkey(session, kex, kex_len, hostkey, hostkey_len))
    return -1;
  if (kex_agree_crypt(session, &session->local, crypt_cs, crypt_cs_len) || kex_agree_crypt(session, &session->remote, crypt_sc, crypt_sc_len))
    return -1;
  if (kex_agree_mac(session, &session->local, mac_cs, mac_cs_len) || kex_agree_mac(session, &session->remote, mac_sc, mac_sc_len))
    return -1;
  if (kex_agree_comp(session, &session->local, comp_cs, comp_cs_len) || kex_agree_comp(session, &session->remote, comp_sc, comp_sc_len))
    return -1;
  do {
  } while (0);
  do {
  } while (0);
  do {
  } while (0);
  do {
  } while (0);
  do {
  } while (0);
  do {
  } while (0);
  do {
  } while (0);
  do {
  } while (0);
  return 0;
}

c_fn int ssh2_kex_exchange(LIBSSH2_SESSION * session, int reexchange, struct key_exchange_state * key_state) {
  int rc = 0;
  int retcode;
  session->state |= 16;
  if (key_state->state == ssh2_NB_state_idle) {
    session->state |= 2;
    if (reexchange) {
      if (session->kex && session->kex->cleanup)
        session->kex->cleanup(session, &key_state->key_state_low);
      session->kex = ((void *)0);
      if (session->hostkey && session->hostkey->dtor)
        session->hostkey->dtor(session, &session->server_hostkey_abstract);
      session->hostkey = ((void *)0);
    }
    key_state->state = ssh2_NB_state_created;
  }
  if (!session->kex || !session->hostkey) {
    if (key_state->state == ssh2_NB_state_created) {
      key_state->oldlocal = session->local.kexinit;
      key_state->oldlocal_len = session->local.kexinit_len;
      session->local.kexinit = ((void *)0);
      key_state->state = ssh2_NB_state_sent;
    }
    if (key_state->state == ssh2_NB_state_sent) {
      retcode = kex_init(session);
      if (retcode == (-37)) {
        session->state &= ~16;
        return retcode;
      } else
        if (retcode) {
          session->local.kexinit = key_state->oldlocal;
          session->local.kexinit_len = key_state->oldlocal_len;
          key_state->state = ssh2_NB_state_idle;
          session->state &= ~1;
          session->state &= ~16;
          session->state &= ~2;
          return (-5);
        }
      key_state->state = ssh2_NB_state_sent1;
    }
    if (key_state->state == ssh2_NB_state_sent1) {
      retcode = ssh2_packet_require(session, 20, &key_state->data, &key_state->data_len, 0, ((void *)0), 0, &key_state->req_state);
      if (retcode == (-37)) {
        session->state &= ~16;
        return retcode;
      } else
        if (retcode) {
          if (session->local.kexinit)
            (session)->free(session->local.kexinit, &(session)->abstract);
          session->local.kexinit = key_state->oldlocal;
          session->local.kexinit_len = key_state->oldlocal_len;
          key_state->state = ssh2_NB_state_idle;
          session->state &= ~1;
          session->state &= ~16;
          session->state &= ~2;
          return (-5);
        }
      if (session->remote.kexinit)
        (session)->free(session->remote.kexinit, &(session)->abstract);
      session->remote.kexinit = key_state->data;
      session->remote.kexinit_len = key_state->data_len;
      key_state->data = ((void *)0);
      if (kex_agree_methods(session, session->remote.kexinit, session->remote.kexinit_len))
        rc = (-5);
      key_state->state = ssh2_NB_state_sent2;
    }
  } else
    key_state->state = ssh2_NB_state_sent2;
  if (rc == 0 && session->kex && key_state->state == ssh2_NB_state_sent2) {
    if (session->kex->exchange_keys)
      retcode = session->kex->exchange_keys(session, &key_state->key_state_low);
    else
      retcode = (-14);
    if (retcode == (-37)) {
      session->state &= ~16;
      return retcode;
    } else
      if (retcode)
        rc = ssh2_err(session, (-8), "Unrecoverable error exchanging keys");
  }
  if (session->local.kexinit)
    do {
      (session)->free(session->local.kexinit, &(session)->abstract);
      (session->local.kexinit) = ((void *)0);
    } while (0);
  if (session->remote.kexinit)
    do {
      (session)->free(session->remote.kexinit, &(session)->abstract);
      (session->remote.kexinit) = ((void *)0);
    } while (0);
  session->state &= ~1;
  session->state &= ~16;
  session->state &= ~2;
  key_state->state = ssh2_NB_state_idle;
  return rc;
}

c_fn int libssh2_session_method_pref(LIBSSH2_SESSION * session, int method_type, const char * prefs) {
  char * * prefvar;
  char * s;
  char * newprefs;
  char * tmpprefs = ((void *)0);
  size_t prefs_len;
  const struct common_method * * mlist;
  if (!session || !prefs)
    return (-39);
  prefs_len = strlen(prefs);
  switch (method_type) {
  case 0:
    prefvar = &session->kex_prefs;
  mlist = (const struct common_method * *)kex_methods;
  break;
  case 1:
    prefvar = &session->hostkey_prefs;
  mlist = (const struct common_method * *)ssh2_hostkey_methods();
  break;
  case 2:
    prefvar = &session->local.crypt_prefs;
  mlist = (const struct common_method * *)ssh2_crypt_methods();
  break;
  case 3:
    prefvar = &session->remote.crypt_prefs;
  mlist = (const struct common_method * *)ssh2_crypt_methods();
  break;
  case 4:
    prefvar = &session->local.mac_prefs;
  mlist = (const struct common_method * *)ssh2_mac_methods();
  break;
  case 5:
    prefvar = &session->remote.mac_prefs;
  mlist = (const struct common_method * *)ssh2_mac_methods();
  break;
  case 6:
    prefvar = &session->local.comp_prefs;
  mlist = (const struct common_method * *)ssh2_comp_methods(session);
  break;
  case 7:
    prefvar = &session->remote.comp_prefs;
  mlist = (const struct common_method * *)ssh2_comp_methods(session);
  break;
  case 8:
    prefvar = &session->local.lang_prefs;
  mlist = ((void *)0);
  break;
  case 9:
    prefvar = &session->remote.lang_prefs;
  mlist = ((void *)0);
  break;
  case 10:
    prefvar = &session->sign_algo_prefs;
  mlist = ((void *)0);
  break;
  default:
    return ssh2_err(session, (-34), "Invalid parameter specified for method_type");
  }
  s = newprefs = (session)->alloc(prefs_len + 1, &(session)->abstract);
  if (!newprefs) {
    if (tmpprefs)
      (session)->free(tmpprefs, &(session)->abstract);
    return ssh2_err(session, (-6), "Error allocated space for method preferences");
  }
  memcpy(s, prefs, prefs_len + 1);
  while (s && *s && mlist) {
    char * p = strchr(s, ',');
    size_t method_len = p ? (size_t)(p - s) : strlen(s);
    if (!kex_get_method_by_name(s, method_len, mlist)) {
      if (p)
        memmove(s, p + 1, strlen(s) - method_len);
      else {
        if (s > newprefs)
          *(.-s) = '\x00';
        else
          *s = '\x00';
      }
    } else
      s = p ? (p + 1) : ((void *)0);
  }
  if (tmpprefs)
    (session)->free(tmpprefs, &(session)->abstract);
  if (!*newprefs) {
    (session)->free(newprefs, &(session)->abstract);
    return ssh2_err(session, (-33), "The requested method(s) are not currently supported");
  }
  if (method_type == 0) {
    static const char kex_extensions[41] = "ext-info-c,kex-strict-c-v00@openssh.com,";
    size_t kex_extensions_len = (sizeof((kex_extensions))) - 1;
    size_t tmp_len = kex_extensions_len + strlen(newprefs);
    tmpprefs = (session)->alloc(tmp_len + 1, &(session)->abstract);
    if (!tmpprefs) {
      (session)->free(newprefs, &(session)->abstract);
      return ssh2_err(session, (-6), "Error allocated space for kex method preferences");
    }
    memcpy(tmpprefs, kex_extensions, kex_extensions_len);
    memcpy(tmpprefs + kex_extensions_len, newprefs, strlen(newprefs));
    tmpprefs[tmp_len] = '\x00';
    (session)->free(newprefs, &(session)->abstract);
    newprefs = tmpprefs;
  }
  if (*prefvar)
    (session)->free(*prefvar, &(session)->abstract);
  *prefvar = newprefs;
  return 0;
}

c_fn int libssh2_session_supported_algs(LIBSSH2_SESSION * session, int method_type, const char * * * algs) {
  unsigned int i;
  unsigned int j;
  unsigned int ialg;
  const struct common_method * * mlist;
  if (!session)
    return (-39);
  if (!algs)
    return ssh2_err(session, (-39), "algs must not be NULL");
  switch (method_type) {
  case 0:
    mlist = (const struct common_method * *)kex_methods;
  break;
  case 1:
    mlist = (const struct common_method * *)ssh2_hostkey_methods();
  break;
  case 2:
  case 3:
    mlist = (const struct common_method * *)ssh2_crypt_methods();
  break;
  case 4:
  case 5:
    mlist = (const struct common_method * *)ssh2_mac_methods();
  break;
  case 6:
  case 7:
    mlist = (const struct common_method * *)ssh2_comp_methods(session);
  break;
  case 10:
    mlist = ((void *)0);
  break;
  default:
    return ssh2_err(session, (-33), "Unrecognized method type");
  }
  if (!mlist)
    return ssh2_err(session, (-34), "No algorithm found");
  for (i = 0, ialg = 0; mlist[i]; i++) {
    if (mlist[i]->name)
      ialg++;
  }
  if (ialg == 0)
    return ssh2_err(session, (-34), "No algorithm found");
  *algs = (session)->alloc(ialg * (sizeof(const char *)), &(session)->abstract);
  if (!*algs)
    return ssh2_err(session, (-6), "Memory allocation failed");
  for (i = 0, j = 0; mlist[i] && j < ialg; i++) {
    if (!mlist[i]->name)
      continue;
    (*algs)[j++] = mlist[i]->name;
  }
  if (j != ialg) {
    (session)->free(((void *)(uintptr_t)(const void *)(*algs)), &(session)->abstract);
    *algs = ((void *)0);
    return ssh2_err(session, (-39), "Internal error");
  }
  return ialg;
}

c_tu_end sourceTU

end Libssh2.Kex
