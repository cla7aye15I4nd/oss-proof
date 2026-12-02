import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace Libssh2.Hostkey

open C99

c_tu_begin sourceTU "src/hostkey.c"


c_typedef unsigned long size_t;

c_typedef unsigned char __uint8_t;

c_typedef unsigned int __uint32_t;

c_typedef long __time_t;

c_typedef long __ssize_t;

c_typedef __ssize_t ssize_t;

c_pp "extern int memcmp(const void *, const void *, size_t) __attribute__((nothrow, pure, nonnull(1, 2)));"
c_proto extern int memcmp(const void * __s1, const void * __s2, size_t __n);

c_pp "extern int strncmp(const char *, const char *, size_t) __attribute__((nothrow, pure, nonnull(1, 2)));"
c_proto extern int strncmp(const char * __s1, const char * __s2, size_t __n);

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
c_proto const char * libssh2_hostkey_hash(LIBSSH2_SESSION * session, int hash_type);

c_proto const char * libssh2_session_hostkey(LIBSSH2_SESSION * session, size_t * len, int * type);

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

c_struct string_buf {
  unsigned char * data;
  unsigned char * dataptr;
  size_t len;
};

c_proto int ssh2_get_u32(struct string_buf * buf, uint32_t * out);

c_proto int ssh2_match_string(struct string_buf * buf, const char * match);

c_proto int ssh2_get_chars(struct string_buf * buf, char * * outbuf, size_t * outlen);

c_proto int ssh2_get_string(struct string_buf * buf, unsigned char * * outbuf, size_t * outlen);

c_proto int ssh2_eob(struct string_buf * buf);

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

c_proto const EVP_MD * EVP_sha256(void);

c_proto const EVP_MD * EVP_sha384(void);

c_proto const EVP_MD * EVP_sha512(void);

c_proto void EVP_PKEY_free(EVP_PKEY * pkey);

c_typedef enum { SSH2_EC_CURVE_NISTP256 = 415, SSH2_EC_CURVE_NISTP384 = 715, SSH2_EC_CURVE_NISTP521 = 716 } ssh2_curve_type;

c_proto int ssh2_hash_init(EVP_MD_CTX * * ctx, const EVP_MD * alg);

c_proto int ssh2_hash_final(EVP_MD_CTX * * ctx, void * digest, size_t digest_len);

c_proto int ssh2_rsa_new(EVP_PKEY * * rsa, LIBSSH2_SESSION * session, const unsigned char * edata, size_t elen, const unsigned char * ndata, size_t nlen, const unsigned char * ddata, size_t dlen, const unsigned char * pdata, size_t plen, const unsigned char * qdata, size_t qlen, const unsigned char * e1data, size_t e1len, const unsigned char * e2data, size_t e2len, const unsigned char * coeffdata, size_t coefflen);

c_proto int ssh2_rsa_new_priv(EVP_PKEY * * rsa, LIBSSH2_SESSION * session, const char * filename, const char * blob, size_t blob_len, const char * passphrase);

c_proto int ssh2_rsa_sha2_sign(EVP_PKEY * rsa, LIBSSH2_SESSION * session, const unsigned char * hash, size_t hash_len, unsigned char * * signature, size_t * signature_len);

c_proto int ssh2_rsa_sha2_verify(EVP_PKEY * rsa, LIBSSH2_SESSION * session, size_t hash_len, const unsigned char * sig, size_t sig_len, const unsigned char * m, size_t m_len);

c_proto ssh2_curve_type ssh2_ecdsa_get_curve_type(const EVP_PKEY * ec_ctx);

c_proto int ssh2_ecdsa_curve_name_with_octal_new(EVP_PKEY * * ec_ctx, LIBSSH2_SESSION * session, const unsigned char * publickey_encoded, size_t publickey_encoded_len, ssh2_curve_type curve);

c_proto int ssh2_ecdsa_new_priv(EVP_PKEY * * ec_ctx, LIBSSH2_SESSION * session, const char * filename, const char * blob, size_t blob_len, const char * passphrase);

c_proto int ssh2_ecdsa_sign(EVP_PKEY * ec_ctx, LIBSSH2_SESSION * session, const unsigned char * hash, size_t hash_len, unsigned char * * signature, size_t * signature_len);

c_proto int ssh2_ecdsa_verify(EVP_PKEY * ec_ctx, LIBSSH2_SESSION * session, const unsigned char * r, size_t r_len, const unsigned char * s, size_t s_len, const unsigned char * m, size_t m_len);

c_proto int ssh2_ed25519_new_public(EVP_PKEY * * ed_ctx, LIBSSH2_SESSION * session, const unsigned char * raw_pub_key, const size_t key_len);

c_proto int ssh2_ed25519_new_priv(EVP_PKEY * * ed_ctx, LIBSSH2_SESSION * session, const char * filename, const char * blob, size_t blob_len, const char * passphrase);

c_proto int ssh2_ed25519_sign(EVP_PKEY * ed_ctx, LIBSSH2_SESSION * session, uint8_t * * out_sig, size_t * out_sig_len, const uint8_t * message, size_t message_len);

c_proto int ssh2_ed25519_verify(EVP_PKEY * ed_ctx, LIBSSH2_SESSION * session, const uint8_t * s, size_t s_len, const uint8_t * m, size_t m_len);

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

c_proto const struct hostkey_method * * ssh2_hostkey_methods(void);

c_fn static int hostkey_method_ssh_rsa_dtor(LIBSSH2_SESSION * session, void * * abstract) {
  EVP_PKEY * rsa = (EVP_PKEY *)(*abstract);
  if (rsa)
    (EVP_PKEY_free(rsa), (void)(session));
  *abstract = ((void *)0);
  return 0;
}

c_fn static int hostkey_method_ssh_rsa_init(LIBSSH2_SESSION * session, const unsigned char * hostkey_data, size_t hostkey_data_len, void * * abstract) {
  EVP_PKEY * rsa;
  unsigned char * e;
  unsigned char * n;
  unsigned char * type;
  size_t e_len;
  size_t n_len;
  size_t type_len;
  struct string_buf buf;
  if (*abstract) {
    hostkey_method_ssh_rsa_dtor(session, abstract);
    *abstract = ((void *)0);
  }
  if (hostkey_data_len < 19) {
    do {
    } while (0);
    return -1;
  }
  buf.data = ((void *)(uintptr_t)(const void *)(hostkey_data));
  buf.dataptr = buf.data;
  buf.len = hostkey_data_len;
  if (ssh2_get_string(&buf, &type, &type_len))
    return -1;
  if (!((type) && (type_len) == ((sizeof(("ssh-rsa"))) - 1) && !memcmp(type, "ssh-rsa", (sizeof(("ssh-rsa"))) - 1)) && !((type) && (type_len) == ((sizeof(("rsa-sha2-256"))) - 1) && !memcmp(type, "rsa-sha2-256", (sizeof(("rsa-sha2-256"))) - 1)) && !((type) && (type_len) == ((sizeof(("rsa-sha2-512"))) - 1) && !memcmp(type, "rsa-sha2-512", (sizeof(("rsa-sha2-512"))) - 1))) {
    do {
    } while (0);
    return -1;
  }
  if (ssh2_get_string(&buf, &e, &e_len) || ssh2_get_string(&buf, &n, &n_len) || !ssh2_eob(&buf))
    return -1;
  if (ssh2_rsa_new(&rsa, session, e, e_len, n, n_len, ((void *)0), 0, ((void *)0), 0, ((void *)0), 0, ((void *)0), 0, ((void *)0), 0, ((void *)0), 0))
    return -1;
  *abstract = rsa;
  return 0;
}

c_fn static int hostkey_method_ssh_rsa_initPEM(LIBSSH2_SESSION * session, const char * privkeyfile, const char * privkeyblob, size_t privkeyblob_len, const char * passphrase, void * * abstract) {
  EVP_PKEY * rsa;
  if (*abstract) {
    hostkey_method_ssh_rsa_dtor(session, abstract);
    *abstract = ((void *)0);
  }
  if (ssh2_rsa_new_priv(&rsa, session, privkeyfile, privkeyblob, privkeyblob_len, passphrase))
    return -1;
  *abstract = rsa;
  return 0;
}

c_fn static int hostkey_method_ssh_rsa_sha2_256_sig_verify(LIBSSH2_SESSION * session, const unsigned char * sig, size_t sig_len, const unsigned char * m, size_t m_len, void * * abstract) {
  EVP_PKEY * rsa = (EVP_PKEY *)(*abstract);
  if (sig_len <= 20)
    return -1;
  sig += 20;
  sig_len -= 20;
  return ssh2_rsa_sha2_verify(rsa, session, 32, sig, sig_len, m, m_len);
}

c_fn static int hostkey_method_ssh_rsa_sha2_256_signv(LIBSSH2_SESSION * session, unsigned char * * signature, size_t * signature_len, int veccount, const struct iovec * datavec, void * * abstract) {
  EVP_PKEY * rsa = (EVP_PKEY *)(*abstract);
  int i;
  unsigned char hash[32];
  EVP_MD_CTX * ctx;
  if (!ssh2_hash_init(&ctx, EVP_sha256()))
    return -1;
  for (i = 0; i < veccount; i++) {
    if (!EVP_DigestUpdate(*(&ctx), datavec[i].iov_base, datavec[i].iov_len)) {
      (void)ssh2_hash_final(&ctx, hash, (sizeof((hash))));
      return -1;
    }
  }
  if (!ssh2_hash_final(&ctx, hash, (sizeof((hash)))))
    return -1;
  if (ssh2_rsa_sha2_sign(rsa, session, hash, 32, signature, signature_len))
    return -1;
  return 0;
}

c_fn static int hostkey_method_ssh_rsa_sha2_512_sig_verify(LIBSSH2_SESSION * session, const unsigned char * sig, size_t sig_len, const unsigned char * m, size_t m_len, void * * abstract) {
  EVP_PKEY * rsa = (EVP_PKEY *)(*abstract);
  (void)session;
  if (sig_len <= 20)
    return -1;
  sig += 20;
  sig_len -= 20;
  return ssh2_rsa_sha2_verify(rsa, session, 64, sig, sig_len, m, m_len);
}

c_fn static int hostkey_method_ssh_rsa_sha2_512_signv(LIBSSH2_SESSION * session, unsigned char * * signature, size_t * signature_len, int veccount, const struct iovec * datavec, void * * abstract) {
  EVP_PKEY * rsa = (EVP_PKEY *)(*abstract);
  int i;
  unsigned char hash[64];
  EVP_MD_CTX * ctx;
  if (!ssh2_hash_init(&ctx, EVP_sha512()))
    return -1;
  for (i = 0; i < veccount; i++) {
    if (!EVP_DigestUpdate(*(&ctx), datavec[i].iov_base, datavec[i].iov_len)) {
      (void)ssh2_hash_final(&ctx, hash, (sizeof((hash))));
      return -1;
    }
  }
  if (!ssh2_hash_final(&ctx, hash, (sizeof((hash)))))
    return -1;
  if (ssh2_rsa_sha2_sign(rsa, session, hash, 64, signature, signature_len))
    return -1;
  return 0;
}

c_global static const struct hostkey_method hostkey_method_ssh_rsa_sha2_256 = { "rsa-sha2-256", 32, hostkey_method_ssh_rsa_init, hostkey_method_ssh_rsa_initPEM, hostkey_method_ssh_rsa_sha2_256_sig_verify, hostkey_method_ssh_rsa_sha2_256_signv, ((void *)0), hostkey_method_ssh_rsa_dtor };

c_global static const struct hostkey_method hostkey_method_ssh_rsa_sha2_512 = { "rsa-sha2-512", 64, hostkey_method_ssh_rsa_init, hostkey_method_ssh_rsa_initPEM, hostkey_method_ssh_rsa_sha2_512_sig_verify, hostkey_method_ssh_rsa_sha2_512_signv, ((void *)0), hostkey_method_ssh_rsa_dtor };

c_fn static int hostkey_method_ssh_rsa_init_cert(LIBSSH2_SESSION * session, const unsigned char * hostkey_data, size_t hostkey_data_len, void * * abstract) {
  EVP_PKEY * rsa;
  unsigned char * e;
  unsigned char * n;
  unsigned char * nonce;
  size_t e_len;
  size_t n_len;
  size_t nonce_len;
  struct string_buf buf;
  if (*abstract) {
    hostkey_method_ssh_rsa_dtor(session, abstract);
    *abstract = ((void *)0);
  }
  if (hostkey_data_len < 60) {
    do {
    } while (0);
    return -1;
  }
  buf.data = ((void *)(uintptr_t)(const void *)(hostkey_data));
  buf.dataptr = buf.data;
  buf.len = hostkey_data_len;
  if (ssh2_match_string(&buf, "ssh-rsa-cert-v01@openssh.com"))
    return -1;
  if (ssh2_get_string(&buf, &nonce, &nonce_len) || nonce_len < 16)
    return -1;
  if (ssh2_get_string(&buf, &e, &e_len) || ssh2_get_string(&buf, &n, &n_len))
    return -1;
  if (ssh2_rsa_new(&rsa, session, e, e_len, n, n_len, ((void *)0), 0, ((void *)0), 0, ((void *)0), 0, ((void *)0), 0, ((void *)0), 0, ((void *)0), 0))
    return -1;
  *abstract = rsa;
  return 0;
}

c_global static const struct hostkey_method hostkey_method_ssh_rsa_sha2_256_cert = { "rsa-sha2-256-cert-v01@openssh.com", 32, hostkey_method_ssh_rsa_init_cert, hostkey_method_ssh_rsa_initPEM, hostkey_method_ssh_rsa_sha2_256_sig_verify, hostkey_method_ssh_rsa_sha2_256_signv, ((void *)0), hostkey_method_ssh_rsa_dtor };

c_global static const struct hostkey_method hostkey_method_ssh_rsa_sha2_512_cert = { "rsa-sha2-512-cert-v01@openssh.com", 64, hostkey_method_ssh_rsa_init_cert, hostkey_method_ssh_rsa_initPEM, hostkey_method_ssh_rsa_sha2_512_sig_verify, hostkey_method_ssh_rsa_sha2_512_signv, ((void *)0), hostkey_method_ssh_rsa_dtor };

c_fn static int hostkey_method_ssh_ecdsa_dtor(LIBSSH2_SESSION * session, void * * abstract) {
  EVP_PKEY * ec_ctx = (EVP_PKEY *)(*abstract);
  if (ec_ctx)
    (EVP_PKEY_free(ec_ctx), (void)(session));
  *abstract = ((void *)0);
  return 0;
}

c_fn static int hostkey_method_ssh_ecdsa_init(LIBSSH2_SESSION * session, const unsigned char * hostkey_data, size_t hostkey_data_len, void * * abstract) {
  EVP_PKEY * ec_ctx = ((void *)0);
  char * type_str;
  char * domain;
  unsigned char * public_key;
  size_t key_len;
  size_t len;
  ssh2_curve_type curve;
  struct string_buf buf;
  if (abstract && *abstract) {
    hostkey_method_ssh_ecdsa_dtor(session, abstract);
    *abstract = ((void *)0);
  }
  if (hostkey_data_len < 39) {
    do {
    } while (0);
    return -1;
  }
  buf.data = ((void *)(uintptr_t)(const void *)(hostkey_data));
  buf.dataptr = buf.data;
  buf.len = hostkey_data_len;
  if (ssh2_get_chars(&buf, &type_str, &len))
    return -1;
  if (((type_str) && (len) == ((sizeof(("ecdsa-sha2-nistp256"))) - 1) && !memcmp(type_str, "ecdsa-sha2-nistp256", (sizeof(("ecdsa-sha2-nistp256"))) - 1)))
    curve = SSH2_EC_CURVE_NISTP256;
  else
    if (((type_str) && (len) == ((sizeof(("ecdsa-sha2-nistp384"))) - 1) && !memcmp(type_str, "ecdsa-sha2-nistp384", (sizeof(("ecdsa-sha2-nistp384"))) - 1)))
      curve = SSH2_EC_CURVE_NISTP384;
    else
      if (((type_str) && (len) == ((sizeof(("ecdsa-sha2-nistp521"))) - 1) && !memcmp(type_str, "ecdsa-sha2-nistp521", (sizeof(("ecdsa-sha2-nistp521"))) - 1)))
        curve = SSH2_EC_CURVE_NISTP521;
      else
        return -1;
  if (ssh2_get_chars(&buf, &domain, &len))
    return -1;
  if (curve == SSH2_EC_CURVE_NISTP256 && !((domain) && (len) == ((sizeof(("nistp256"))) - 1) && !memcmp(domain, "nistp256", (sizeof(("nistp256"))) - 1)))
    return -1;
  else
    if (curve == SSH2_EC_CURVE_NISTP384 && !((domain) && (len) == ((sizeof(("nistp384"))) - 1) && !memcmp(domain, "nistp384", (sizeof(("nistp384"))) - 1)))
      return -1;
    else
      if (curve == SSH2_EC_CURVE_NISTP521 && !((domain) && (len) == ((sizeof(("nistp521"))) - 1) && !memcmp(domain, "nistp521", (sizeof(("nistp521"))) - 1)))
        return -1;
  if (ssh2_get_string(&buf, &public_key, &key_len))
    return -1;
  if (!ssh2_eob(&buf))
    return -1;
  if (ssh2_ecdsa_curve_name_with_octal_new(&ec_ctx, session, public_key, key_len, curve))
    return -1;
  if (abstract)
    *abstract = ec_ctx;
  return 0;
}

c_fn static int hostkey_method_ssh_ecdsa_initPEM(LIBSSH2_SESSION * session, const char * privkeyfile, const char * privkeyblob, size_t privkeyblob_len, const char * passphrase, void * * abstract) {
  EVP_PKEY * ec_ctx = ((void *)0);
  if (abstract && *abstract) {
    hostkey_method_ssh_ecdsa_dtor(session, abstract);
    *abstract = ((void *)0);
  }
  if (ssh2_ecdsa_new_priv(&ec_ctx, session, privkeyfile, privkeyblob, privkeyblob_len, passphrase))
    return -1;
  if (abstract)
    *abstract = ec_ctx;
  return 0;
}

c_fn static int hostkey_method_ssh_ecdsa_sig_verify(LIBSSH2_SESSION * session, const unsigned char * sig, size_t sig_len, const unsigned char * m, size_t m_len, void * * abstract) {
  unsigned char * r;
  unsigned char * s;
  unsigned char * name;
  size_t r_len;
  size_t s_len;
  size_t name_len;
  uint32_t len;
  struct string_buf buf;
  EVP_PKEY * ec_ctx = (EVP_PKEY *)(*abstract);
  if (sig_len < 35)
    return -1;
  buf.data = ((void *)(uintptr_t)(const void *)(sig));
  buf.dataptr = buf.data;
  buf.len = sig_len;
  if (ssh2_get_string(&buf, &name, &name_len) || name_len != 19)
    return -1;
  if (ssh2_get_u32(&buf, &len) != 0 || len < 8)
    return -1;
  if (ssh2_get_string(&buf, &r, &r_len))
    return -1;
  if (ssh2_get_string(&buf, &s, &s_len))
    return -1;
  return ssh2_ecdsa_verify(ec_ctx, session, r, r_len, s, s_len, m, m_len);
}

c_fn static int hostkey_method_ssh_ecdsa_signv(LIBSSH2_SESSION * session, unsigned char * * signature, size_t * signature_len, int veccount, const struct iovec * datavec, void * * abstract) {
  EVP_PKEY * ec_ctx = (EVP_PKEY *)(*abstract);
  ssh2_curve_type curve = ssh2_ecdsa_get_curve_type(ec_ctx);
  unsigned char hash[64];
  EVP_MD_CTX * ctx;
  const EVP_MD * hash_alg;
  size_t hash_len;
  int i;
  if (curve == SSH2_EC_CURVE_NISTP256) {
    hash_alg = EVP_sha256();
    hash_len = 32;
  } else
    if (curve == SSH2_EC_CURVE_NISTP384) {
      hash_alg = EVP_sha384();
      hash_len = 48;
    } else
      if (curve == SSH2_EC_CURVE_NISTP521) {
        hash_alg = EVP_sha512();
        hash_len = 64;
      } else
        return -1;
  if (!ssh2_hash_init(&ctx, hash_alg))
    return -1;
  for (i = 0; i < veccount; i++)
    if (!EVP_DigestUpdate(*(&ctx), datavec[i].iov_base, datavec[i].iov_len)) {
      (void)ssh2_hash_final(&ctx, hash, (sizeof((hash))));
      return -1;
    }
  if (!ssh2_hash_final(&ctx, hash, (sizeof((hash)))))
    return -1;
  return ssh2_ecdsa_sign(ec_ctx, session, hash, hash_len, signature, signature_len);
}

c_global static const struct hostkey_method hostkey_method_ecdsa_ssh_nistp256 = { "ecdsa-sha2-nistp256", 32, hostkey_method_ssh_ecdsa_init, hostkey_method_ssh_ecdsa_initPEM, hostkey_method_ssh_ecdsa_sig_verify, hostkey_method_ssh_ecdsa_signv, ((void *)0), hostkey_method_ssh_ecdsa_dtor };

c_global static const struct hostkey_method hostkey_method_ecdsa_ssh_nistp384 = { "ecdsa-sha2-nistp384", 48, hostkey_method_ssh_ecdsa_init, hostkey_method_ssh_ecdsa_initPEM, hostkey_method_ssh_ecdsa_sig_verify, hostkey_method_ssh_ecdsa_signv, ((void *)0), hostkey_method_ssh_ecdsa_dtor };

c_global static const struct hostkey_method hostkey_method_ecdsa_ssh_nistp521 = { "ecdsa-sha2-nistp521", 64, hostkey_method_ssh_ecdsa_init, hostkey_method_ssh_ecdsa_initPEM, hostkey_method_ssh_ecdsa_sig_verify, hostkey_method_ssh_ecdsa_signv, ((void *)0), hostkey_method_ssh_ecdsa_dtor };

c_fn static int hostkey_method_ssh_ecdsa_init_cert(LIBSSH2_SESSION * session, const unsigned char * hostkey_data, size_t hostkey_data_len, void * * abstract) {
  EVP_PKEY * ec_ctx = ((void *)0);
  char * domain;
  char * type_str;
  unsigned char * public_key;
  unsigned char * nonce;
  size_t key_len;
  size_t domain_len;
  size_t type_len;
  size_t nonce_len;
  ssh2_curve_type curve;
  struct string_buf buf;
  if (abstract && *abstract) {
    hostkey_method_ssh_ecdsa_dtor(session, abstract);
    *abstract = ((void *)0);
  }
  if (hostkey_data_len < 145) {
    do {
    } while (0);
    return -1;
  }
  buf.data = ((void *)(uintptr_t)(const void *)(hostkey_data));
  buf.dataptr = buf.data;
  buf.len = hostkey_data_len;
  if (ssh2_get_chars(&buf, &type_str, &type_len))
    return -1;
  if (type_len != strlen(session->hostkey->name) || strncmp(type_str, session->hostkey->name, type_len))
    return -1;
  if (((type_str) && (type_len) == ((sizeof(("ecdsa-sha2-nistp256-cert-v01@openssh.com"))) - 1) && !memcmp(type_str, "ecdsa-sha2-nistp256-cert-v01@openssh.com", (sizeof(("ecdsa-sha2-nistp256-cert-v01@openssh.com"))) - 1)))
    curve = SSH2_EC_CURVE_NISTP256;
  else
    if (((type_str) && (type_len) == ((sizeof(("ecdsa-sha2-nistp384-cert-v01@openssh.com"))) - 1) && !memcmp(type_str, "ecdsa-sha2-nistp384-cert-v01@openssh.com", (sizeof(("ecdsa-sha2-nistp384-cert-v01@openssh.com"))) - 1)))
      curve = SSH2_EC_CURVE_NISTP384;
    else
      if (((type_str) && (type_len) == ((sizeof(("ecdsa-sha2-nistp521-cert-v01@openssh.com"))) - 1) && !memcmp(type_str, "ecdsa-sha2-nistp521-cert-v01@openssh.com", (sizeof(("ecdsa-sha2-nistp521-cert-v01@openssh.com"))) - 1)))
        curve = SSH2_EC_CURVE_NISTP521;
      else
        return -1;
  if (ssh2_get_string(&buf, &nonce, &nonce_len) || nonce_len < 16)
    return -1;
  if (ssh2_get_chars(&buf, &domain, &domain_len))
    return -1;
  if ((curve == SSH2_EC_CURVE_NISTP256 && !((domain) && (domain_len) == ((sizeof(("nistp256"))) - 1) && !memcmp(domain, "nistp256", (sizeof(("nistp256"))) - 1))) || (curve == SSH2_EC_CURVE_NISTP384 && !((domain) && (domain_len) == ((sizeof(("nistp384"))) - 1) && !memcmp(domain, "nistp384", (sizeof(("nistp384"))) - 1))) || (curve == SSH2_EC_CURVE_NISTP521 && !((domain) && (domain_len) == ((sizeof(("nistp521"))) - 1) && !memcmp(domain, "nistp521", (sizeof(("nistp521"))) - 1))))
    return -1;
  if (ssh2_get_string(&buf, &public_key, &key_len))
    return -1;
  if (ssh2_ecdsa_curve_name_with_octal_new(&ec_ctx, session, public_key, key_len, curve))
    return -1;
  if (abstract)
    *abstract = ec_ctx;
  return 0;
}

c_global static const struct hostkey_method hostkey_method_ecdsa_ssh_nistp256_cert = { "ecdsa-sha2-nistp256-cert-v01@openssh.com", 32, hostkey_method_ssh_ecdsa_init_cert, hostkey_method_ssh_ecdsa_initPEM, hostkey_method_ssh_ecdsa_sig_verify, hostkey_method_ssh_ecdsa_signv, ((void *)0), hostkey_method_ssh_ecdsa_dtor };

c_global static const struct hostkey_method hostkey_method_ecdsa_ssh_nistp384_cert = { "ecdsa-sha2-nistp384-cert-v01@openssh.com", 48, hostkey_method_ssh_ecdsa_init_cert, hostkey_method_ssh_ecdsa_initPEM, hostkey_method_ssh_ecdsa_sig_verify, hostkey_method_ssh_ecdsa_signv, ((void *)0), hostkey_method_ssh_ecdsa_dtor };

c_global static const struct hostkey_method hostkey_method_ecdsa_ssh_nistp521_cert = { "ecdsa-sha2-nistp521-cert-v01@openssh.com", 64, hostkey_method_ssh_ecdsa_init_cert, hostkey_method_ssh_ecdsa_initPEM, hostkey_method_ssh_ecdsa_sig_verify, hostkey_method_ssh_ecdsa_signv, ((void *)0), hostkey_method_ssh_ecdsa_dtor };

c_fn static int hostkey_method_ssh_ed25519_dtor(LIBSSH2_SESSION * session, void * * abstract) {
  EVP_PKEY * ed_ctx = (EVP_PKEY *)(*abstract);
  if (ed_ctx)
    (EVP_PKEY_free(ed_ctx), (void)(session));
  *abstract = ((void *)0);
  return 0;
}

c_fn static int hostkey_method_ssh_ed25519_init(LIBSSH2_SESSION * session, const unsigned char * hostkey_data, size_t hostkey_data_len, void * * abstract) {
  size_t key_len;
  unsigned char * key;
  EVP_PKEY * ed_ctx = ((void *)0);
  struct string_buf buf;
  if (*abstract) {
    hostkey_method_ssh_ed25519_dtor(session, abstract);
    *abstract = ((void *)0);
  }
  if (hostkey_data_len < 19) {
    do {
    } while (0);
    return -1;
  }
  buf.data = ((void *)(uintptr_t)(const void *)(hostkey_data));
  buf.dataptr = buf.data;
  buf.len = hostkey_data_len;
  if (ssh2_match_string(&buf, "ssh-ed25519"))
    return -1;
  if (ssh2_get_string(&buf, &key, &key_len))
    return -1;
  if (!ssh2_eob(&buf))
    return -1;
  if (ssh2_ed25519_new_public(&ed_ctx, session, key, key_len) != 0)
    return -1;
  *abstract = ed_ctx;
  return 0;
}

c_fn static int hostkey_method_ssh_ed25519_init_cert(LIBSSH2_SESSION * session, const unsigned char * hostkey_data, size_t hostkey_data_len, void * * abstract) {
  size_t key_len;
  size_t nonce_len;
  unsigned char * key;
  EVP_PKEY * ed_ctx = ((void *)0);
  struct string_buf buf;
  unsigned char * nonce;
  if (*abstract) {
    hostkey_method_ssh_ed25519_dtor(session, abstract);
    *abstract = ((void *)0);
  }
  if (hostkey_data_len < 60) {
    do {
    } while (0);
    return -1;
  }
  buf.data = ((void *)(uintptr_t)(const void *)(hostkey_data));
  buf.dataptr = buf.data;
  buf.len = hostkey_data_len;
  if (ssh2_match_string(&buf, "ssh-ed25519-cert-v01@openssh.com"))
    return -1;
  if (ssh2_get_string(&buf, &nonce, &nonce_len) || nonce_len < 16)
    return -1;
  if (ssh2_get_string(&buf, &key, &key_len))
    return -1;
  if (ssh2_ed25519_new_public(&ed_ctx, session, key, key_len) != 0)
    return -1;
  *abstract = ed_ctx;
  return 0;
}

c_fn static int hostkey_method_ssh_ed25519_initPEM(LIBSSH2_SESSION * session, const char * privkeyfile, const char * privkeyblob, size_t privkeyblob_len, const char * passphrase, void * * abstract) {
  EVP_PKEY * ed_ctx = ((void *)0);
  if (*abstract) {
    hostkey_method_ssh_ed25519_dtor(session, abstract);
    *abstract = ((void *)0);
  }
  if (ssh2_ed25519_new_priv(&ed_ctx, session, privkeyfile, privkeyblob, privkeyblob_len, passphrase))
    return -1;
  *abstract = ed_ctx;
  return 0;
}

c_fn static int hostkey_method_ssh_ed25519_sig_verify(LIBSSH2_SESSION * session, const unsigned char * sig, size_t sig_len, const unsigned char * m, size_t m_len, void * * abstract) {
  EVP_PKEY * ed_ctx = (EVP_PKEY *)(*abstract);
  (void)session;
  if (sig_len <= 19)
    return -1;
  sig += 19;
  sig_len -= 19;
  if (sig_len != 64)
    return -1;
  return ssh2_ed25519_verify(ed_ctx, session, sig, sig_len, m, m_len);
}

c_fn static int hostkey_method_ssh_ed25519_signv(LIBSSH2_SESSION * session, unsigned char * * signature, size_t * signature_len, int veccount, const struct iovec * datavec, void * * abstract) {
  EVP_PKEY * ed_ctx = (EVP_PKEY *)(*abstract);
  if (veccount != 1)
    return -1;
  return ssh2_ed25519_sign(ed_ctx, session, signature, signature_len, (const uint8_t *)datavec[0].iov_base, datavec[0].iov_len);
}

c_global static const struct hostkey_method hostkey_method_ssh_ed25519 = { "ssh-ed25519", 32, hostkey_method_ssh_ed25519_init, hostkey_method_ssh_ed25519_initPEM, hostkey_method_ssh_ed25519_sig_verify, hostkey_method_ssh_ed25519_signv, ((void *)0), hostkey_method_ssh_ed25519_dtor };

c_global static const struct hostkey_method hostkey_method_ssh_ed25519_cert = { "ssh-ed25519-cert-v01@openssh.com", 32, hostkey_method_ssh_ed25519_init_cert, hostkey_method_ssh_ed25519_initPEM, hostkey_method_ssh_ed25519_sig_verify, hostkey_method_ssh_ed25519_signv, ((void *)0), hostkey_method_ssh_ed25519_dtor };

c_global static const struct hostkey_method * hostkey_methods[13] = {
  &hostkey_method_ssh_ed25519_cert, &hostkey_method_ecdsa_ssh_nistp256_cert, &hostkey_method_ecdsa_ssh_nistp384_cert, &hostkey_method_ecdsa_ssh_nistp521_cert, &hostkey_method_ssh_rsa_sha2_512_cert, &hostkey_method_ssh_rsa_sha2_256_cert, &hostkey_method_ssh_ed25519, &hostkey_method_ecdsa_ssh_nistp256,
  &hostkey_method_ecdsa_ssh_nistp384, &hostkey_method_ecdsa_ssh_nistp521, &hostkey_method_ssh_rsa_sha2_512, &hostkey_method_ssh_rsa_sha2_256, ((void *)0)
};

c_fn const struct hostkey_method * * ssh2_hostkey_methods(void) {
  return hostkey_methods;
}

c_fn const char * libssh2_hostkey_hash(LIBSSH2_SESSION * session, int hash_type) {
  if (!session)
    return ((void *)0);
  switch (hash_type) {
  case 2:
    return session->server_hostkey_sha1_valid ? (char *)session->server_hostkey_sha1 : ((void *)0);
  case 3:
    return session->server_hostkey_sha256_valid ? (char *)session->server_hostkey_sha256 : ((void *)0);
  default:
    return ((void *)0);
  }
}

c_fn static int hostkey_type(const unsigned char * hostkey, size_t len) {
  static const unsigned char rsa[11] = {
    0, 0, 0, 7, 's', 's', 'h', '-',
    'r', 's', 'a'
  };
  static const unsigned char ecdsa_256[23] = {
    0, 0, 0, 19, 'e', 'c', 'd', 's',
    'a', '-', 's', 'h', 'a', '2', '-', 'n',
    'i', 's', 't', 'p', '2', '5', '6'
  };
  static const unsigned char ecdsa_384[23] = {
    0, 0, 0, 19, 'e', 'c', 'd', 's',
    'a', '-', 's', 'h', 'a', '2', '-', 'n',
    'i', 's', 't', 'p', '3', '8', '4'
  };
  static const unsigned char ecdsa_521[23] = {
    0, 0, 0, 19, 'e', 'c', 'd', 's',
    'a', '-', 's', 'h', 'a', '2', '-', 'n',
    'i', 's', 't', 'p', '5', '2', '1'
  };
  static const unsigned char ed25519[15] = {
    0, 0, 0, 11, 's', 's', 'h', '-',
    'e', 'd', '2', '5', '5', '1', '9'
  };
  if (len < 11)
    return 0;
  if (!memcmp(rsa, hostkey, 11))
    return 1;
  if (len < 15)
    return 0;
  if (!memcmp(ed25519, hostkey, 15))
    return 6;
  if (len < 23)
    return 0;
  if (!memcmp(ecdsa_256, hostkey, 23))
    return 3;
  if (!memcmp(ecdsa_384, hostkey, 23))
    return 4;
  if (!memcmp(ecdsa_521, hostkey, 23))
    return 5;
  return 0;
}

c_fn const char * libssh2_session_hostkey(LIBSSH2_SESSION * session, size_t * len, int * type) {
  if (!session)
    return ((void *)0);
  if (session->server_hostkey_len) {
    if (len)
      *len = session->server_hostkey_len;
    if (type)
      *type = hostkey_type(session->server_hostkey, session->server_hostkey_len);
    return (char *)session->server_hostkey;
  }
  if (len)
    *len = 0;
  if (type)
    *type = 0;
  return ((void *)0);
}

c_tu_end sourceTU

end Libssh2.Hostkey
