import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace Libssh2.Publickey

open C99

c_tu_begin sourceTU "src/publickey.c"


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
c_proto int libssh2_session_last_errno(LIBSSH2_SESSION * session);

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
c_proto LIBSSH2_PUBLICKEY * libssh2_publickey_init(LIBSSH2_SESSION * session);

c_proto int libssh2_publickey_add_ex(LIBSSH2_PUBLICKEY * pkey, const unsigned char * name, unsigned long name_len, const unsigned char * blob, unsigned long blob_len, char overwrite, unsigned long num_attrs, const libssh2_publickey_attribute * attrs);

c_proto int libssh2_publickey_remove_ex(LIBSSH2_PUBLICKEY * pkey, const unsigned char * name, unsigned long name_len, const unsigned char * blob, unsigned long blob_len);

c_proto int libssh2_publickey_list_fetch(LIBSSH2_PUBLICKEY * pkey, unsigned long * num_keys, libssh2_publickey_list * * pkey_list);

c_proto void libssh2_publickey_list_free(LIBSSH2_PUBLICKEY * pkey, libssh2_publickey_list * pkey_list);

c_proto int libssh2_publickey_shutdown(LIBSSH2_PUBLICKEY * pkey);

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

c_proto uint32_t ssh2_ntohu32(const unsigned char * buf);

c_proto void ssh2_htonu32(unsigned char * buf, uint32_t value);

c_proto void * ssh2_calloc(LIBSSH2_SESSION * session, size_t size);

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

c_proto int ssh2_channel_free(LIBSSH2_CHANNEL * channel);

c_proto int ssh2_channel_extended_data(LIBSSH2_CHANNEL * channel, int ignore_mode);

c_proto ssize_t ssh2_channel_write(LIBSSH2_CHANNEL * channel, int stream_id, const unsigned char * buf, size_t buflen);

c_proto LIBSSH2_CHANNEL * ssh2_channel_open(LIBSSH2_SESSION * session, const char * channel_type, uint32_t channel_type_len, uint32_t window_size, uint32_t packet_size, const unsigned char * message, size_t message_len);

c_proto int ssh2_channel_process_startup(LIBSSH2_CHANNEL * channel, const char * request, size_t request_len, const char * message, size_t message_len);

c_proto ssize_t ssh2_channel_read(LIBSSH2_CHANNEL * channel, int stream_id, char * buf, size_t buflen);

c_proto int ssh2_channel_close(LIBSSH2_CHANNEL * channel);

c_proto int ssh2_wait_socket(LIBSSH2_SESSION * session, libssh2_int64_t start_time);

c_struct publickey_code_list {
  const char * name;
  int name_len;
  int code;
};

c_global static const struct publickey_code_list publickey_response_codes[4] = { { "status", (sizeof(("status"))) - 1, 0 }, { "version", (sizeof(("version"))) - 1, 1 }, { "publickey", (sizeof(("publickey"))) - 1, 2 }, { ((void *)0), 0, 0 } };

c_global static const struct publickey_code_list publickey_status_codes[10] = {
  { "success", (sizeof(("success"))) - 1, 0 }, { "access denied", (sizeof(("access denied"))) - 1, 1 }, { "storage exceeded", (sizeof(("storage exceeded"))) - 1, 2 }, { "version not supported", (sizeof(("version not supported"))) - 1, 3 }, { "key not found", (sizeof(("key not found"))) - 1, 4 }, { "key not supported", (sizeof(("key not supported"))) - 1, 5 }, { "key already present", (sizeof(("key already present"))) - 1, 6 }, { "general failure", (sizeof(("general failure"))) - 1, 7 },
  { "request not supported", (sizeof(("request not supported"))) - 1, 8 }, { ((void *)0), 0, 0 }
};

c_fn static void publickey_status_error(const LIBSSH2_PUBLICKEY * pkey, LIBSSH2_SESSION * session, unsigned long status) {
  const char * msg;
  if (status == 6 && pkey && pkey->version == 1)
    status = 7;
  if (status > 8)
    msg = "unknown";
  else
    msg = publickey_status_codes[status].name;
  ssh2_err(session, (-36), msg);
}

c_fn static int publickey_packet_receive(LIBSSH2_PUBLICKEY * pkey, unsigned char * * data, size_t * data_len) {
  LIBSSH2_CHANNEL * channel = pkey->channel;
  LIBSSH2_SESSION * session = channel->session;
  unsigned char buffer[4];
  ssize_t rc;
  *data = ((void *)0);
  *data_len = 0;
  if (pkey->receive_state == ssh2_NB_state_idle) {
    rc = ssh2_channel_read(channel, 0, (char *)buffer, 4);
    if (rc == (-37))
      return (int)rc;
    else
      if (rc != 4)
        return ssh2_err(session, (-36), "Invalid response from publickey subsystem");
    pkey->receive_packet_len = ssh2_ntohu32(buffer);
    if (pkey->receive_packet_len > 40000)
      return ssh2_err(session, (-41), "Too large publickey packet");
    pkey->receive_packet = (session)->alloc(pkey->receive_packet_len, &(session)->abstract);
    if (!pkey->receive_packet)
      return ssh2_err(session, (-6), "Unable to allocate publickey response buffer");
    pkey->receive_state = ssh2_NB_state_sent;
  }
  if (pkey->receive_state == ssh2_NB_state_sent) {
    rc = ssh2_channel_read(channel, 0, (char *)pkey->receive_packet, pkey->receive_packet_len);
    if (rc == (-37))
      return (int)rc;
    else
      if (rc != (ssize_t)pkey->receive_packet_len) {
        do {
          (session)->free(pkey->receive_packet, &(session)->abstract);
          (pkey->receive_packet) = ((void *)0);
        } while (0);
        pkey->receive_state = ssh2_NB_state_idle;
        return ssh2_err(session, (-30), "Timeout waiting for publickey subsystem response packet");
      }
    *data = pkey->receive_packet;
    *data_len = pkey->receive_packet_len;
    pkey->receive_packet = ((void *)0);
    pkey->receive_packet_len = 0;
  }
  pkey->receive_state = ssh2_NB_state_idle;
  return 0;
}

c_fn static int publickey_response_id(unsigned char * * pdata, size_t data_len) {
  size_t response_len;
  unsigned char * data = *pdata;
  const struct publickey_code_list * codes = publickey_response_codes;
  if (data_len < 4)
    return -1;
  response_len = ssh2_ntohu32(data);
  data += 4;
  data_len -= 4;
  if (data_len < response_len)
    return -1;
  while (codes->name) {
    if ((unsigned long)codes->name_len == response_len && !strncmp(codes->name, (const char *)data, response_len)) {
      *pdata = data + response_len;
      return codes->code;
    }
    codes++;
  }
  return -1;
}

c_fn static int publickey_response_success(LIBSSH2_PUBLICKEY * pkey) {
  LIBSSH2_SESSION * session = pkey->channel->session;
  unsigned char * data;
  unsigned char * s;
  size_t data_len;
  int response;
  for (; ; ) {
    int rc = publickey_packet_receive(pkey, &data, &data_len);
    if (rc == (-37))
      return rc;
    else
      if (rc)
        return ssh2_err(session, (-30), "Timeout waiting for response from publickey subsystem");
    if (data_len < 4) {
      (session)->free(data, &(session)->abstract);
      return ssh2_err(session, (-38), "Publickey response too small");
    }
    s = data;
    response = publickey_response_id(&s, data_len);
    switch (response) {
    case 0:
      {
        unsigned long status = 0;
        if (data_len < (size_t)(s - data) + 4) {
          (session)->free(data, &(session)->abstract);
          return ssh2_err(session, (-38), "Publickey response too small");
        }
        status = ssh2_ntohu32(s);
        (session)->free(data, &(session)->abstract);
        if (status == 0)
          return 0;
        publickey_status_error(pkey, session, status);
        goto err_exit;
      }
    default:
      (session)->free(data, &(session)->abstract);
    if (response < 0)
      return ssh2_err(session, (-36), "Invalid publickey subsystem response");
    ssh2_err(session, (-36), "Unexpected publickey subsystem response");
    data = ((void *)0);
    }
  }
  err_exit:
  return -1;
}

c_fn static LIBSSH2_PUBLICKEY * publickey_init(LIBSSH2_SESSION * session) {
  int response;
  int rc;
  if (session->pkeyInit_state == ssh2_NB_state_idle) {
    session->pkeyInit_data = ((void *)0);
    session->pkeyInit_pkey = ((void *)0);
    session->pkeyInit_channel = ((void *)0);
    do {
    } while (0);
    session->pkeyInit_state = ssh2_NB_state_allocated;
  }
  if (session->pkeyInit_state == ssh2_NB_state_allocated) {
    session->pkeyInit_channel = ssh2_channel_open(session, "session", (sizeof(("session"))) - 1, (2 * 1024 * 1024), 32768, ((void *)0), 0);
    if (!session->pkeyInit_channel) {
      if (libssh2_session_last_errno(session) == (-37))
        return ((void *)0);
      ssh2_err(session, (-21), "Unable to startup channel");
      goto err_exit;
    }
    session->pkeyInit_state = ssh2_NB_state_sent;
  }
  if (session->pkeyInit_state == ssh2_NB_state_sent) {
    rc = ssh2_channel_process_startup(session->pkeyInit_channel, "subsystem", (sizeof(("subsystem"))) - 1, "publickey", (sizeof(("publickey"))) - 1);
    if (rc == (-37)) {
      ssh2_err(session, (-37), "Would block starting publickey subsystem");
      return ((void *)0);
    } else
      if (rc) {
        ssh2_err(session, (-21), "Unable to request publickey subsystem");
        goto err_exit;
      }
    session->pkeyInit_state = ssh2_NB_state_sent1;
  }
  if (session->pkeyInit_state == ssh2_NB_state_sent1) {
    unsigned char * s;
    rc = ssh2_channel_extended_data(session->pkeyInit_channel, 1);
    if (rc == (-37)) {
      ssh2_err(session, (-37), "Would block starting publickey subsystem");
      return ((void *)0);
    }
    session->pkeyInit_pkey = ssh2_calloc(session, (sizeof(LIBSSH2_PUBLICKEY)));
    if (!session->pkeyInit_pkey) {
      ssh2_err(session, (-6), "Unable to allocate a new publickey structure");
      goto err_exit;
    }
    session->pkeyInit_pkey->channel = session->pkeyInit_channel;
    session->pkeyInit_pkey->version = 0;
    s = session->pkeyInit_buffer;
    ssh2_htonu32(s, 4 + ((sizeof(("version"))) - 1) + 4);
    s += 4;
    ssh2_htonu32(s, (sizeof(("version"))) - 1);
    s += 4;
    memcpy(s, "version", (sizeof(("version"))) - 1);
    s += (sizeof(("version"))) - 1;
    ssh2_htonu32(s, 2);
    session->pkeyInit_buffer_sent = 0;
    do {
    } while (0);
    session->pkeyInit_state = ssh2_NB_state_sent2;
  }
  if (session->pkeyInit_state == ssh2_NB_state_sent2) {
    ssize_t nwritten;
    nwritten = ssh2_channel_write(session->pkeyInit_channel, 0, session->pkeyInit_buffer, (sizeof((session->pkeyInit_buffer))) - session->pkeyInit_buffer_sent);
    if (nwritten == (-37)) {
      ssh2_err(session, (-37), "Would block sending publickey version packet");
      return ((void *)0);
    } else
      if (nwritten < 0) {
        ssh2_err(session, (int)nwritten, "Unable to send publickey version packet");
        goto err_exit;
      }
    session->pkeyInit_buffer_sent += nwritten;
    if (session->pkeyInit_buffer_sent < (sizeof((session->pkeyInit_buffer)))) {
      ssh2_err(session, (-37), "Need to be called again to complete this");
      return ((void *)0);
    }
    session->pkeyInit_state = ssh2_NB_state_sent3;
  }
  if (session->pkeyInit_state == ssh2_NB_state_sent3) {
    for (; ; ) {
      unsigned char * s;
      rc = publickey_packet_receive(session->pkeyInit_pkey, &session->pkeyInit_data, &session->pkeyInit_data_len);
      if (rc == (-37)) {
        ssh2_err(session, (-37), "Would block waiting for response from publickey subsystem");
        return ((void *)0);
      } else
        if (rc) {
          ssh2_err(session, (-30), "Timeout waiting for response from publickey subsystem");
          goto err_exit;
        }
      s = session->pkeyInit_data;
      response = publickey_response_id(&s, session->pkeyInit_data_len);
      if (response < 0) {
        ssh2_err(session, (-36), "Invalid publickey subsystem response code");
        goto err_exit;
      }
      switch (response) {
      case 0:
        {
          unsigned long status;
          unsigned long descr_len;
          unsigned long lang_len;
          if (session->pkeyInit_data_len < (size_t)(s - session->pkeyInit_data) + 8) {
            ssh2_err(session, (-38), "Public key init data too small");
            goto err_exit;
          }
          status = ssh2_ntohu32(s);
          s += 4;
          descr_len = ssh2_ntohu32(s);
          s += 4;
          if (descr_len > 40000) {
            ssh2_err(session, (-41), "Public key description too large");
            goto err_exit;
          }
          if (session->pkeyInit_data_len < (size_t)(s - session->pkeyInit_data) + descr_len + 4) {
            ssh2_err(session, (-38), "Public key init data too small");
            goto err_exit;
          }
          s += descr_len;
          lang_len = ssh2_ntohu32(s);
          s += 4;
          if (lang_len > 40000) {
            ssh2_err(session, (-41), "Public key language too large");
            goto err_exit;
          }
          if (session->pkeyInit_data_len < (size_t)(s - session->pkeyInit_data) + lang_len) {
            ssh2_err(session, (-38), "Public key init data too small");
            goto err_exit;
          }
          s += lang_len;
          if (session->pkeyInit_data_len < (size_t)(s - session->pkeyInit_data)) {
            ssh2_err(session, (-36), "Malformed publickey subsystem packet");
            goto err_exit;
          }
          publickey_status_error(((void *)0), session, status);
          goto err_exit;
        }
      case 1:
        if (session->pkeyInit_data_len < (size_t)(s - session->pkeyInit_data) + 4) {
          ssh2_err(session, (-38), "Public key version response too small");
          goto err_exit;
        }
      session->pkeyInit_pkey->version = ssh2_ntohu32(s);
      if (session->pkeyInit_pkey->version > 2) {
        do {
        } while (0);
        session->pkeyInit_pkey->version = 2;
      }
      do {
      } while (0);
      {
        LIBSSH2_PUBLICKEY * pkey = session->pkeyInit_pkey;
        do {
          (session)->free(session->pkeyInit_data, &(session)->abstract);
          (session->pkeyInit_data) = ((void *)0);
        } while (0);
        session->pkeyInit_pkey = ((void *)0);
        session->pkeyInit_channel = ((void *)0);
        session->pkeyInit_state = ssh2_NB_state_idle;
        return pkey;
      }
      default:
        ssh2_err(session, (-36), "Unexpected publickey subsystem response, ignoring");
      do {
        (session)->free(session->pkeyInit_data, &(session)->abstract);
        (session->pkeyInit_data) = ((void *)0);
      } while (0);
      }
    }
  }
  err_exit:
  session->pkeyInit_state = ssh2_NB_state_sent4;
  if (session->pkeyInit_channel) {
    rc = ssh2_channel_close(session->pkeyInit_channel);
    if (rc == (-37)) {
      ssh2_err(session, (-37), "Would block closing channel");
      return ((void *)0);
    }
  }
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
  if (session->pkeyInit_data)
    do {
      (session)->free(session->pkeyInit_data, &(session)->abstract);
      (session->pkeyInit_data) = ((void *)0);
    } while (0);
  session->pkeyInit_state = ssh2_NB_state_idle;
  return ((void *)0);
}

c_fn LIBSSH2_PUBLICKEY * libssh2_publickey_init(LIBSSH2_SESSION * session) {
  LIBSSH2_PUBLICKEY * ptr;
  if (!session)
    return ((void *)0);
  do {
    libssh2_int64_t entry_time = ssh2_now();
    int rc;
    do {
      (ptr) = (publickey_init(session));
      if (!(session) || !(session)->api_block_mode || (ptr) || libssh2_session_last_errno(session) != (-37))
        break;
      (rc) = ssh2_wait_socket(session, entry_time);
    } while (!(rc));
  } while (0);
  return ptr;
}

c_fn int libssh2_publickey_add_ex(LIBSSH2_PUBLICKEY * pkey, const unsigned char * name, unsigned long name_len, const unsigned char * blob, unsigned long blob_len, char overwrite, unsigned long num_attrs, const libssh2_publickey_attribute * attrs) {
  LIBSSH2_CHANNEL * channel;
  LIBSSH2_SESSION * session;
  unsigned long i;
  unsigned long packet_len;
  const char * comment = ((void *)0);
  unsigned long comment_len = 0;
  int rc;
  if (!pkey || !name || !blob || (num_attrs && !attrs))
    return (-39);
  if (name_len > 40000 || blob_len > 40000 || num_attrs > 1024)
    return (-41);
  packet_len = 19 + name_len + blob_len;
  channel = pkey->channel;
  session = channel->session;
  if (pkey->add_state == ssh2_NB_state_idle) {
    pkey->add_packet = ((void *)0);
    do {
    } while (0);
    if (pkey->version == 1) {
      for (i = 0; i < num_attrs; i++) {
        if (attrs[i].name_len == ((sizeof(("comment"))) - 1) && attrs[i].name && !strncmp(attrs[i].name, "comment", (sizeof(("comment"))) - 1)) {
          if (!attrs[i].value)
            return (-39);
          if (attrs[i].value_len > 40000)
            return (-41);
          comment = attrs[i].value;
          comment_len = attrs[i].value_len;
          break;
        }
      }
      packet_len += 4 + comment_len;
    } else {
      packet_len += 5;
      for (i = 0; i < num_attrs; i++) {
        if (!attrs[i].name || !attrs[i].value)
          return (-39);
        if (attrs[i].name_len > 40000 || attrs[i].value_len > 40000)
          return (-41);
        packet_len += 9 + attrs[i].name_len + attrs[i].value_len;
      }
    }
    if ((packet_len - 4) > 40000)
      return ssh2_err(session, (-41), "Packet too large");
    pkey->add_packet = (session)->alloc(packet_len, &(session)->abstract);
    if (!pkey->add_packet)
      return ssh2_err(session, (-6), "Unable to allocate memory for publickey 'add' packet");
    pkey->add_s = pkey->add_packet;
    ssh2_htonu32(pkey->add_s, (uint32_t)(packet_len - 4));
    pkey->add_s += 4;
    ssh2_htonu32(pkey->add_s, (sizeof(("add"))) - 1);
    pkey->add_s += 4;
    memcpy(pkey->add_s, "add", (sizeof(("add"))) - 1);
    pkey->add_s += (sizeof(("add"))) - 1;
    if (pkey->version == 1) {
      ssh2_htonu32(pkey->add_s, (uint32_t)comment_len);
      pkey->add_s += 4;
      if (comment) {
        memcpy(pkey->add_s, comment, comment_len);
        pkey->add_s += comment_len;
      }
      ssh2_htonu32(pkey->add_s, (uint32_t)name_len);
      pkey->add_s += 4;
      memcpy(pkey->add_s, name, name_len);
      pkey->add_s += name_len;
      ssh2_htonu32(pkey->add_s, (uint32_t)blob_len);
      pkey->add_s += 4;
      memcpy(pkey->add_s, blob, blob_len);
      pkey->add_s += blob_len;
    } else {
      ssh2_htonu32(pkey->add_s, (uint32_t)name_len);
      pkey->add_s += 4;
      memcpy(pkey->add_s, name, name_len);
      pkey->add_s += name_len;
      ssh2_htonu32(pkey->add_s, (uint32_t)blob_len);
      pkey->add_s += 4;
      memcpy(pkey->add_s, blob, blob_len);
      pkey->add_s += blob_len;
      *(pkey->add_s++) = overwrite ? 1 : 0;
      ssh2_htonu32(pkey->add_s, (uint32_t)num_attrs);
      pkey->add_s += 4;
      for (i = 0; i < num_attrs; i++) {
        ssh2_htonu32(pkey->add_s, (uint32_t)attrs[i].name_len);
        pkey->add_s += 4;
        memcpy(pkey->add_s, attrs[i].name, attrs[i].name_len);
        pkey->add_s += attrs[i].name_len;
        ssh2_htonu32(pkey->add_s, (uint32_t)attrs[i].value_len);
        pkey->add_s += 4;
        memcpy(pkey->add_s, attrs[i].value, attrs[i].value_len);
        pkey->add_s += attrs[i].value_len;
        *(pkey->add_s++) = attrs[i].mandatory ? 1 : 0;
      }
    }
    do {
    } while (0);
    pkey->add_state = ssh2_NB_state_created;
  }
  if (pkey->add_state == ssh2_NB_state_created) {
    ssize_t nwritten;
    nwritten = ssh2_channel_write(channel, 0, pkey->add_packet, (pkey->add_s - pkey->add_packet));
    if (nwritten == (-37))
      return (int)nwritten;
    else
      if ((pkey->add_s - pkey->add_packet) != nwritten) {
        do {
          (session)->free(pkey->add_packet, &(session)->abstract);
          (pkey->add_packet) = ((void *)0);
        } while (0);
        pkey->add_state = ssh2_NB_state_idle;
        return ssh2_err(session, (-7), "Unable to send publickey add packet");
      }
    do {
      (session)->free(pkey->add_packet, &(session)->abstract);
      (pkey->add_packet) = ((void *)0);
    } while (0);
    pkey->add_state = ssh2_NB_state_sent;
  }
  rc = publickey_response_success(pkey);
  if (rc == (-37))
    return rc;
  pkey->add_state = ssh2_NB_state_idle;
  return rc;
}

c_fn int libssh2_publickey_remove_ex(LIBSSH2_PUBLICKEY * pkey, const unsigned char * name, unsigned long name_len, const unsigned char * blob, unsigned long blob_len) {
  LIBSSH2_CHANNEL * channel;
  LIBSSH2_SESSION * session;
  unsigned long packet_len;
  int rc;
  if (!pkey || !name || !blob)
    return (-39);
  if (name_len > 40000 || blob_len > 40000)
    return (-41);
  packet_len = 22 + name_len + blob_len;
  channel = pkey->channel;
  session = channel->session;
  if (pkey->remove_state == ssh2_NB_state_idle) {
    pkey->remove_packet = ((void *)0);
    if ((packet_len - 4) > 40000)
      return ssh2_err(session, (-41), "Packet too large");
    pkey->remove_packet = (session)->alloc(packet_len, &(session)->abstract);
    if (!pkey->remove_packet)
      return ssh2_err(session, (-6), "Unable to allocate memory for publickey 'remove' packet");
    pkey->remove_s = pkey->remove_packet;
    ssh2_htonu32(pkey->remove_s, (uint32_t)(packet_len - 4));
    pkey->remove_s += 4;
    ssh2_htonu32(pkey->remove_s, (sizeof(("remove"))) - 1);
    pkey->remove_s += 4;
    memcpy(pkey->remove_s, "remove", (sizeof(("remove"))) - 1);
    pkey->remove_s += (sizeof(("remove"))) - 1;
    ssh2_htonu32(pkey->remove_s, (uint32_t)name_len);
    pkey->remove_s += 4;
    memcpy(pkey->remove_s, name, name_len);
    pkey->remove_s += name_len;
    ssh2_htonu32(pkey->remove_s, (uint32_t)blob_len);
    pkey->remove_s += 4;
    memcpy(pkey->remove_s, blob, blob_len);
    pkey->remove_s += blob_len;
    do {
    } while (0);
    pkey->remove_state = ssh2_NB_state_created;
  }
  if (pkey->remove_state == ssh2_NB_state_created) {
    ssize_t nwritten;
    nwritten = ssh2_channel_write(channel, 0, pkey->remove_packet, (pkey->remove_s - pkey->remove_packet));
    if (nwritten == (-37))
      return (int)nwritten;
    else
      if ((pkey->remove_s - pkey->remove_packet) != nwritten) {
        do {
          (session)->free(pkey->remove_packet, &(session)->abstract);
          (pkey->remove_packet) = ((void *)0);
        } while (0);
        pkey->remove_state = ssh2_NB_state_idle;
        return ssh2_err(session, (-7), "Unable to send publickey remove packet");
      }
    do {
      (session)->free(pkey->remove_packet, &(session)->abstract);
      (pkey->remove_packet) = ((void *)0);
    } while (0);
    pkey->remove_state = ssh2_NB_state_sent;
  }
  rc = publickey_response_success(pkey);
  if (rc == (-37))
    return rc;
  pkey->remove_state = ssh2_NB_state_idle;
  return rc;
}

c_fn int libssh2_publickey_list_fetch(LIBSSH2_PUBLICKEY * pkey, unsigned long * num_keys, libssh2_publickey_list * * pkey_list) {
  LIBSSH2_CHANNEL * channel;
  LIBSSH2_SESSION * session;
  libssh2_publickey_list * list;
  unsigned long buffer_len = 12;
  unsigned long keys;
  unsigned long max_keys;
  unsigned long i;
  int response;
  int rc;
  if (!pkey)
    return (-39);
  channel = pkey->channel;
  session = channel->session;
  if (pkey->listFetch_state == ssh2_NB_state_idle) {
    pkey->listFetch_data = ((void *)0);
    pkey->listFetch_list = ((void *)0);
    pkey->listFetch_keys = 0;
    pkey->listFetch_max_keys = 0;
    pkey->listFetch_s = pkey->listFetch_buffer;
    ssh2_htonu32(pkey->listFetch_s, (uint32_t)(buffer_len - 4));
    pkey->listFetch_s += 4;
    ssh2_htonu32(pkey->listFetch_s, (sizeof(("list"))) - 1);
    pkey->listFetch_s += 4;
    memcpy(pkey->listFetch_s, "list", (sizeof(("list"))) - 1);
    pkey->listFetch_s += (sizeof(("list"))) - 1;
    do {
    } while (0);
    pkey->listFetch_state = ssh2_NB_state_created;
  }
  list = pkey->listFetch_list;
  keys = pkey->listFetch_keys;
  max_keys = pkey->listFetch_max_keys;
  if (pkey->listFetch_state == ssh2_NB_state_created) {
    ssize_t nwritten;
    nwritten = ssh2_channel_write(channel, 0, pkey->listFetch_buffer, (pkey->listFetch_s - pkey->listFetch_buffer));
    if (nwritten == (-37))
      return (int)nwritten;
    else
      if ((pkey->listFetch_s - pkey->listFetch_buffer) != nwritten) {
        pkey->listFetch_state = ssh2_NB_state_idle;
        return ssh2_err(session, (-7), "Unable to send publickey list packet");
      }
    pkey->listFetch_state = ssh2_NB_state_sent;
  }
  for (; ; ) {
    rc = publickey_packet_receive(pkey, &pkey->listFetch_data, &pkey->listFetch_data_len);
    if (rc == (-37)) {
      pkey->listFetch_list = list;
      pkey->listFetch_keys = keys;
      pkey->listFetch_max_keys = max_keys;
      return rc;
    } else
      if (rc) {
        ssh2_err(session, (-30), "Timeout waiting for response from publickey subsystem");
        goto err_exit;
      }
    pkey->listFetch_s = pkey->listFetch_data;
    response = publickey_response_id(&pkey->listFetch_s, pkey->listFetch_data_len);
    if (response < 0) {
      ssh2_err(session, (-36), "Invalid publickey subsystem response code");
      goto err_exit;
    }
    switch (response) {
    case 0:
      {
        unsigned long status;
        unsigned long descr_len;
        unsigned long lang_len;
        if (pkey->listFetch_data_len < (size_t)(pkey->listFetch_s - pkey->listFetch_data) + 8) {
          ssh2_err(session, (-38), "ListFetch data too short");
          goto err_exit;
        }
        status = ssh2_ntohu32(pkey->listFetch_s);
        pkey->listFetch_s += 4;
        descr_len = ssh2_ntohu32(pkey->listFetch_s);
        pkey->listFetch_s += 4;
        if (descr_len > 40000) {
          ssh2_err(session, (-41), "Public key description too large");
          goto err_exit;
        }
        if (pkey->listFetch_data_len < (size_t)(pkey->listFetch_s - pkey->listFetch_data) + descr_len + 4) {
          ssh2_err(session, (-38), "ListFetch data too short");
          goto err_exit;
        }
        pkey->listFetch_s += descr_len;
        lang_len = ssh2_ntohu32(pkey->listFetch_s);
        pkey->listFetch_s += 4;
        if (lang_len > 40000) {
          ssh2_err(session, (-41), "Public key language too large");
          goto err_exit;
        }
        if (pkey->listFetch_data_len < (size_t)(pkey->listFetch_s - pkey->listFetch_data) + lang_len) {
          ssh2_err(session, (-38), "ListFetch data too short");
          goto err_exit;
        }
        pkey->listFetch_s += lang_len;
        if (pkey->listFetch_data_len < (size_t)(pkey->listFetch_s - pkey->listFetch_data)) {
          ssh2_err(session, (-36), "Malformed publickey subsystem packet");
          goto err_exit;
        }
        if (status == 0) {
          do {
            (session)->free(pkey->listFetch_data, &(session)->abstract);
            (pkey->listFetch_data) = ((void *)0);
          } while (0);
          *pkey_list = list;
          *num_keys = keys;
          pkey->listFetch_list = ((void *)0);
          pkey->listFetch_keys = 0;
          pkey->listFetch_max_keys = 0;
          pkey->listFetch_state = ssh2_NB_state_idle;
          return 0;
        }
        publickey_status_error(pkey, session, status);
        goto err_exit;
      }
    case 2:
      if (keys >= 32768) {
        ssh2_err(session, (-41), "Too many public keys");
        goto err_exit;
      }
    if (keys >= max_keys) {
      libssh2_publickey_list * newlist;
      max_keys += 8;
      newlist = ((list) ? (session)->realloc(list, (max_keys + 1) * (sizeof(libssh2_publickey_list)), &(session)->abstract) : (session)->alloc((max_keys + 1) * (sizeof(libssh2_publickey_list)), &(session)->abstract));
      if (!newlist) {
        ssh2_err(session, (-6), "Unable to allocate memory for publickey list");
        goto err_exit;
      }
      list = newlist;
      memset(&list[keys], 0, (max_keys - keys + 1) * (sizeof((list[keys]))));
    }
    if (pkey->version == 1) {
      unsigned long comment_len;
      if (pkey->listFetch_data_len < (size_t)(pkey->listFetch_s - pkey->listFetch_data) + 4) {
        ssh2_err(session, (-38), "ListFetch data too short");
        goto err_exit;
      }
      comment_len = ssh2_ntohu32(pkey->listFetch_s);
      pkey->listFetch_s += 4;
      if (comment_len) {
        if (comment_len > 40000) {
          ssh2_err(session, (-41), "Public key comment too large");
          goto err_exit;
        }
        if (pkey->listFetch_data_len < (size_t)(pkey->listFetch_s - pkey->listFetch_data) + comment_len) {
          ssh2_err(session, (-38), "ListFetch data too short");
          goto err_exit;
        }
        list[keys].num_attrs = 1;
        list[keys].attrs = (session)->alloc((sizeof(libssh2_publickey_attribute)), &(session)->abstract);
        if (!list[keys].attrs) {
          ssh2_err(session, (-6), "Unable to allocate memory for publickey attributes");
          goto err_exit;
        }
        list[keys].attrs[0].name = "comment";
        list[keys].attrs[0].name_len = (sizeof(("comment"))) - 1;
        list[keys].attrs[0].value = (const char *)pkey->listFetch_s;
        list[keys].attrs[0].value_len = comment_len;
        list[keys].attrs[0].mandatory = 0;
        pkey->listFetch_s += comment_len;
      } else {
        list[keys].num_attrs = 0;
        list[keys].attrs = ((void *)0);
      }
      if (pkey->listFetch_data_len < (size_t)(pkey->listFetch_s - pkey->listFetch_data) + 4) {
        ssh2_err(session, (-38), "ListFetch data too short");
        goto err_exit;
      }
      list[keys].name_len = ssh2_ntohu32(pkey->listFetch_s);
      pkey->listFetch_s += 4;
      if (list[keys].name_len > 40000) {
        ssh2_err(session, (-41), "Public key name too large");
        goto err_exit;
      }
      if (pkey->listFetch_data_len < (size_t)(pkey->listFetch_s - pkey->listFetch_data) + list[keys].name_len) {
        ssh2_err(session, (-38), "ListFetch data too short");
        goto err_exit;
      }
      list[keys].name = pkey->listFetch_s;
      pkey->listFetch_s += list[keys].name_len;
      if (pkey->listFetch_data_len < (size_t)(pkey->listFetch_s - pkey->listFetch_data) + 4) {
        ssh2_err(session, (-38), "ListFetch data too short");
        goto err_exit;
      }
      list[keys].blob_len = ssh2_ntohu32(pkey->listFetch_s);
      pkey->listFetch_s += 4;
      if (list[keys].blob_len > 40000) {
        ssh2_err(session, (-41), "Public key blob too large");
        goto err_exit;
      }
      if (pkey->listFetch_data_len < (size_t)(pkey->listFetch_s - pkey->listFetch_data) + list[keys].blob_len) {
        ssh2_err(session, (-38), "ListFetch data too short");
        goto err_exit;
      }
      list[keys].blob = pkey->listFetch_s;
      pkey->listFetch_s += list[keys].blob_len;
    } else {
      if (pkey->listFetch_data_len < (size_t)(pkey->listFetch_s - pkey->listFetch_data) + 4) {
        ssh2_err(session, (-38), "ListFetch data too short");
        goto err_exit;
      }
      list[keys].name_len = ssh2_ntohu32(pkey->listFetch_s);
      pkey->listFetch_s += 4;
      if (list[keys].name_len > 40000) {
        ssh2_err(session, (-41), "Public key name too large");
        goto err_exit;
      }
      if (pkey->listFetch_data_len < (size_t)(pkey->listFetch_s - pkey->listFetch_data) + list[keys].name_len) {
        ssh2_err(session, (-38), "ListFetch data too short");
        goto err_exit;
      }
      list[keys].name = pkey->listFetch_s;
      pkey->listFetch_s += list[keys].name_len;
      if (pkey->listFetch_data_len < (size_t)(pkey->listFetch_s - pkey->listFetch_data) + 4) {
        ssh2_err(session, (-38), "ListFetch data too short");
        goto err_exit;
      }
      list[keys].blob_len = ssh2_ntohu32(pkey->listFetch_s);
      pkey->listFetch_s += 4;
      if (list[keys].blob_len > 40000) {
        ssh2_err(session, (-41), "Public key blob too large");
        goto err_exit;
      }
      if (pkey->listFetch_data_len < (size_t)(pkey->listFetch_s - pkey->listFetch_data) + list[keys].blob_len) {
        ssh2_err(session, (-38), "ListFetch data too short");
        goto err_exit;
      }
      list[keys].blob = pkey->listFetch_s;
      pkey->listFetch_s += list[keys].blob_len;
      if (pkey->listFetch_data_len < (size_t)(pkey->listFetch_s - pkey->listFetch_data) + 4) {
        ssh2_err(session, (-38), "ListFetch data too short");
        goto err_exit;
      }
      list[keys].num_attrs = ssh2_ntohu32(pkey->listFetch_s);
      pkey->listFetch_s += 4;
      if (list[keys].num_attrs) {
        if (list[keys].num_attrs > 1024) {
          ssh2_err(session, (-41), "Too many publickey attributes");
          goto err_exit;
        }
        list[keys].attrs = (session)->alloc(list[keys].num_attrs * (sizeof(libssh2_publickey_attribute)), &(session)->abstract);
        if (!list[keys].attrs) {
          ssh2_err(session, (-6), "Unable to allocate memory for publickey attributes");
          goto err_exit;
        }
        for (i = 0; i < list[keys].num_attrs; i++) {
          if (pkey->listFetch_data_len < (size_t)(pkey->listFetch_s - pkey->listFetch_data) + 4) {
            ssh2_err(session, (-38), "ListFetch data too short");
            goto err_exit;
          }
          list[keys].attrs[i].name_len = ssh2_ntohu32(pkey->listFetch_s);
          pkey->listFetch_s += 4;
          if (list[keys].attrs[i].name_len > 40000) {
            ssh2_err(session, (-41), "Public key attribute name too large");
            goto err_exit;
          }
          if (pkey->listFetch_data_len < (size_t)(pkey->listFetch_s - pkey->listFetch_data) + list[keys].attrs[i].name_len) {
            ssh2_err(session, (-38), "ListFetch data too short");
            goto err_exit;
          }
          list[keys].attrs[i].name = (char *)pkey->listFetch_s;
          pkey->listFetch_s += list[keys].attrs[i].name_len;
          if (pkey->listFetch_data_len < (size_t)(pkey->listFetch_s - pkey->listFetch_data) + 4) {
            ssh2_err(session, (-38), "ListFetch data too short");
            goto err_exit;
          }
          list[keys].attrs[i].value_len = ssh2_ntohu32(pkey->listFetch_s);
          pkey->listFetch_s += 4;
          if (list[keys].attrs[i].value_len > 40000) {
            ssh2_err(session, (-41), "Public key attribute value too large");
            goto err_exit;
          }
          if (pkey->listFetch_data_len < (size_t)(pkey->listFetch_s - pkey->listFetch_data) + list[keys].attrs[i].value_len) {
            ssh2_err(session, (-38), "ListFetch data too short");
            goto err_exit;
          }
          list[keys].attrs[i].value = (char *)pkey->listFetch_s;
          pkey->listFetch_s += list[keys].attrs[i].value_len;
          list[keys].attrs[i].mandatory = 0;
        }
      } else
        list[keys].attrs = ((void *)0);
    }
    list[keys].packet = pkey->listFetch_data;
    pkey->listFetch_data = ((void *)0);
    keys++;
    break;
    default:
      ssh2_err(session, (-36), "Unexpected publickey subsystem response");
    do {
      (session)->free(pkey->listFetch_data, &(session)->abstract);
      (pkey->listFetch_data) = ((void *)0);
    } while (0);
    }
  }
  err_exit:
  if (pkey->listFetch_data)
    do {
      (session)->free(pkey->listFetch_data, &(session)->abstract);
      (pkey->listFetch_data) = ((void *)0);
    } while (0);
  if (list)
    libssh2_publickey_list_free(pkey, list);
  pkey->listFetch_list = ((void *)0);
  pkey->listFetch_keys = 0;
  pkey->listFetch_max_keys = 0;
  pkey->listFetch_state = ssh2_NB_state_idle;
  return -1;
}

c_fn void libssh2_publickey_list_free(LIBSSH2_PUBLICKEY * pkey, libssh2_publickey_list * pkey_list) {
  LIBSSH2_SESSION * session;
  libssh2_publickey_list * p = pkey_list;
  if (!pkey || !p)
    return;
  session = pkey->channel->session;
  while (p->attrs || p->packet) {
    if (p->attrs)
      (session)->free(p->attrs, &(session)->abstract);
    if (p->packet)
      (session)->free(p->packet, &(session)->abstract);
    p++;
  }
  (session)->free(pkey_list, &(session)->abstract);
}

c_fn int libssh2_publickey_shutdown(LIBSSH2_PUBLICKEY * pkey) {
  LIBSSH2_SESSION * session;
  unsigned long i;
  int rc;
  if (!pkey)
    return (-39);
  session = pkey->channel->session;
  if (pkey->receive_packet)
    do {
      (session)->free(pkey->receive_packet, &(session)->abstract);
      (pkey->receive_packet) = ((void *)0);
    } while (0);
  if (pkey->add_packet)
    do {
      (session)->free(pkey->add_packet, &(session)->abstract);
      (pkey->add_packet) = ((void *)0);
    } while (0);
  if (pkey->remove_packet)
    do {
      (session)->free(pkey->remove_packet, &(session)->abstract);
      (pkey->remove_packet) = ((void *)0);
    } while (0);
  if (pkey->listFetch_data)
    do {
      (session)->free(pkey->listFetch_data, &(session)->abstract);
      (pkey->listFetch_data) = ((void *)0);
    } while (0);
  if (pkey->listFetch_list) {
    for (i = 0; i < pkey->listFetch_keys; i++) {
      if (pkey->listFetch_list[i].attrs)
        (session)->free(pkey->listFetch_list[i].attrs, &(session)->abstract);
      if (pkey->listFetch_list[i].packet)
        (session)->free(pkey->listFetch_list[i].packet, &(session)->abstract);
    }
    do {
      (session)->free(pkey->listFetch_list, &(session)->abstract);
      (pkey->listFetch_list) = ((void *)0);
    } while (0);
    pkey->listFetch_keys = 0;
    pkey->listFetch_max_keys = 0;
  }
  rc = ssh2_channel_free(pkey->channel);
  if (rc == (-37))
    return rc;
  (session)->free(pkey, &(session)->abstract);
  return 0;
}

c_tu_end sourceTU

end Libssh2.Publickey
