import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace Libssh2.Transport

open C99

c_tu_begin sourceTU "src/transport.c"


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

c_typedef __time_t time_t;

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

c_proto uint32_t ssh2_ntohu32(const unsigned char * buf);

c_proto void ssh2_htonu32(unsigned char * buf, uint32_t value);

c_proto void ssh2_store_u32(unsigned char * * buf, uint32_t value);

c_proto int ssh2_timingsafe_bcmp(const void * b1, const void * b2, size_t n);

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

c_proto int ssh2_packet_add(LIBSSH2_SESSION * session, unsigned char * data, size_t datalen, int macstate, uint32_t seq);

c_proto int ssh2_transport_send(LIBSSH2_SESSION * session, const unsigned char * data, size_t data_len, const unsigned char * data2, size_t data2_len);

c_proto int ssh2_transport_read(LIBSSH2_SESSION * session);

c_struct mac_method {
  const char * name;
  int mac_len;
  int key_len;
  int (*init)(LIBSSH2_SESSION *, unsigned char *, int *, void * *);
  int (*hash)(LIBSSH2_SESSION *, unsigned char *, uint32_t, const unsigned char *, size_t, const unsigned char *, size_t, void * *);
  int (*dtor)(LIBSSH2_SESSION *, void * *);
  int etm;
};

c_fn static int transport_decrypt(LIBSSH2_SESSION * session, unsigned char * source, unsigned char * dest, ssize_t len, int firstlast) {
  struct transportpacket * p = &session->packet;
  int blocksize = session->remote.crypt->blocksize;
  if (!((session)->remote.crypt && ((session)->remote.crypt->flags & (2))))
    ((void)(0));
  while (len > 0) {
    ssize_t decryptlen = ((blocksize) < (len) ? (blocksize) : (len));
    int lowerfirstlast = ((firstlast) & 1) ? 1 : (len <= blocksize ? firstlast : 0);
    if (((session)->remote.crypt && ((session)->remote.crypt->flags & (2))) && ((firstlast) & 2) && len < blocksize * 2) {
      decryptlen = len;
      lowerfirstlast = 2;
    }
    if (session->remote.crypt->crypt(session, 0, source, decryptlen, &session->remote.crypt_abstract, lowerfirstlast)) {
      do {
        (session)->free(p->payload, &(session)->abstract);
        (p->payload) = ((void *)0);
      } while (0);
      return (-12);
    }
    memcpy(dest, source, decryptlen);
    len -= decryptlen;
    dest += decryptlen;
    source += decryptlen;
  }
  return 0;
}

c_fn static int transport_fullpacket(LIBSSH2_SESSION * session, int encrypted) {
  unsigned char macbuf[64];
  struct transportpacket * p = &session->packet;
  int rc;
  int compressed;
  const struct mac_method * remote_mac = ((void *)0);
  uint32_t seq = session->remote.seqno;
  memset(macbuf, '\x00', (sizeof((macbuf))));
  if (!encrypted || (!((session)->remote.crypt && ((session)->remote.crypt->flags & (4))) && !((session)->remote.crypt && ((session)->remote.crypt->flags & (1)))))
    remote_mac = session->remote.mac;
  if (session->fullpacket_state == ssh2_NB_state_idle) {
    session->fullpacket_macstate = 0;
    session->fullpacket_payload_len = p->packet_length - 1;
    if (encrypted && remote_mac) {
      int etm = remote_mac->etm;
      size_t mac_len = remote_mac->mac_len;
      if (etm)
        remote_mac->hash(session, macbuf, session->remote.seqno, p->payload, p->total_num - mac_len, ((void *)0), 0, &session->remote.mac_abstract);
      else
        remote_mac->hash(session, macbuf, session->remote.seqno, p->init, 5, p->payload, session->fullpacket_payload_len, &session->remote.mac_abstract);
      if (ssh2_timingsafe_bcmp(macbuf, p->payload + p->total_num - mac_len, mac_len)) {
        do {
        } while (0);
        session->fullpacket_macstate = (-1);
      } else
        if (etm) {
          unsigned char first_block[32];
          ssize_t decrypt_size;
          unsigned char * decrypt_buffer;
          int blocksize = session->remote.crypt->blocksize;
          if (p->total_num < mac_len + 4 + (size_t)blocksize) {
            do {
              (session)->free(p->payload, &(session)->abstract);
              (p->payload) = ((void *)0);
            } while (0);
            return (-12);
          }
          decrypt_size = (ssize_t)(p->total_num - mac_len - 4);
          first_block[0] = 0;
          rc = transport_decrypt(session, p->payload + 4, first_block, blocksize, 1);
          if (rc)
            return rc;
          decrypt_buffer = (session)->alloc(decrypt_size, &(session)->abstract);
          if (!decrypt_buffer) {
            do {
              (session)->free(p->payload, &(session)->abstract);
              (p->payload) = ((void *)0);
            } while (0);
            return (-6);
          }
          p->padding_length = first_block[0];
          if (p->padding_length > p->packet_length - 1) {
            (session)->free(decrypt_buffer, &(session)->abstract);
            do {
              (session)->free(p->payload, &(session)->abstract);
              (p->payload) = ((void *)0);
            } while (0);
            return (-14);
          }
          if (blocksize > 1)
            memcpy(decrypt_buffer, first_block + 1, blocksize - 1);
          if (blocksize < decrypt_size) {
            rc = transport_decrypt(session, p->payload + blocksize + 4, decrypt_buffer + blocksize - 1, decrypt_size - blocksize, 2);
            if (rc) {
              (session)->free(decrypt_buffer, &(session)->abstract);
              return rc;
            }
          }
          (session)->free(p->payload, &(session)->abstract);
          p->payload = decrypt_buffer;
        }
    } else
      if (encrypted && ((session)->remote.crypt && ((session)->remote.crypt->flags & (4))))
        memmove(p->payload, &p->payload[1], p->packet_length - 1);
    session->remote.seqno++;
    session->fullpacket_payload_len -= p->padding_length;
    compressed = session->remote.comp && session->remote.comp->compress && ((session->state & 8) || session->remote.comp->use_in_auth);
    if (compressed && session->remote.comp_abstract) {
      unsigned char * data = ((void *)0);
      size_t data_len = 0;
      rc = session->remote.comp->decomp(session, &data, &data_len, 40000, p->payload, session->fullpacket_payload_len, &session->remote.comp_abstract);
      do {
        (session)->free(p->payload, &(session)->abstract);
        (p->payload) = ((void *)0);
      } while (0);
      if (rc)
        return rc;
      p->payload = data;
      session->fullpacket_payload_len = data_len;
    }
    if (session->fullpacket_payload_len < 1) {
      do {
        (session)->free(p->payload, &(session)->abstract);
        (p->payload) = ((void *)0);
      } while (0);
      return (-14);
    }
    session->fullpacket_packet_type = p->payload[0];
    do {
    } while (0);
    session->fullpacket_state = ssh2_NB_state_created;
  }
  if (session->fullpacket_state == ssh2_NB_state_created) {
    unsigned char * payload = p->payload;
    rc = ssh2_packet_add(session, payload, session->fullpacket_payload_len, session->fullpacket_macstate, seq);
    if (rc == (-37)) {
      if (session->packAdd_state == ssh2_NB_state_idle && p->payload == payload)
        p->payload = ((void *)0);
      return rc;
    }
    if (p->payload == payload)
      p->payload = ((void *)0);
    if (rc) {
      session->fullpacket_state = ssh2_NB_state_idle;
      return rc;
    }
  }
  session->fullpacket_state = ssh2_NB_state_idle;
  if (session->kex_strict && session->fullpacket_packet_type == 21)
    session->remote.seqno = 0;
  return session->fullpacket_packet_type;
}

c_fn int ssh2_transport_read(LIBSSH2_SESSION * session) {
  int rc;
  struct transportpacket * p = &session->packet;
  ssize_t remainpack;
  ssize_t remainbuf;
  ssize_t numbytes;
  ssize_t numdecrypt;
  unsigned char block[32];
  int blocksize;
  int encrypted = 1;
  int firstlast = 1;
  unsigned int auth_len = 0;
  const struct mac_method * remote_mac = ((void *)0);
  block[4] = 0;
  session->socket_block_directions &= ~1;
  if (session->state & 2 && !(session->state & 16)) {
    do {
    } while (0);
    rc = ssh2_kex_exchange(session, 1, &session->startup_key_state);
    if (rc)
      return rc;
  }
  if (session->readPack_state == ssh2_NB_state_jump1) {
    session->readPack_state = ssh2_NB_state_idle;
    encrypted = session->readPack_encrypted;
    goto ssh2_transport_read_point1;
  }
  do {
    int etm;
    if (session->socket_state == (-1))
      return (-13);
    if (session->state & 4)
      blocksize = session->remote.crypt->blocksize;
    else {
      encrypted = 0;
      blocksize = 5;
    }
    if (encrypted) {
      if (((session)->remote.crypt && ((session)->remote.crypt->flags & (4))))
        auth_len = session->remote.crypt->auth_len;
      else
        remote_mac = session->remote.mac;
    }
    etm = encrypted && remote_mac ? remote_mac->etm : 0;
    remainbuf = p->writeidx - p->readidx;
    ((void)(0));
    if (remainbuf < blocksize || (((session)->remote.crypt && ((session)->remote.crypt->flags & (4))) && (ssize_t)p->total_num > remainbuf)) {
      ssize_t nread;
      if (remainbuf) {
        memmove(p->buf, &p->buf[p->readidx], remainbuf);
        p->readidx = 0;
        p->writeidx = remainbuf;
      } else
        p->readidx = p->writeidx = 0;
      nread = (session)->recv_cb((session)->socket_fd, &p->buf[remainbuf], 35000 - remainbuf, ((session)->flag.sigpipe ? 0 : MSG_NOSIGNAL), &(session)->abstract);
      if (nread <= 0) {
        if (nread < 0 && nread == -11) {
          session->socket_block_directions |= 1;
          return (-37);
        }
        do {
        } while (0);
        return (-43);
      }
      do {
      } while (0);
      do {
      } while (0);
      p->writeidx += nread;
      remainbuf = p->writeidx - p->readidx;
    }
    numbytes = remainbuf;
    if (!p->total_num) {
      size_t total_num;
      ssize_t required_size = etm ? 4 : blocksize;
      if (numbytes < required_size) {
        session->socket_block_directions |= 1;
        return (-37);
      }
      if (etm) {
        memcpy(block, &p->buf[p->readidx], 4);
        memcpy(p->init, &p->buf[p->readidx], 4);
      } else
        if (encrypted && session->remote.crypt->get_len) {
          unsigned int len = 0;
          unsigned char * ptr = ((void *)0);
          if (session->remote.crypt->get_len(session, session->remote.seqno, &p->buf[p->readidx], numbytes, &len, &session->remote.crypt_abstract)) {
            p->total_num = 0;
            if (p->payload)
              do {
                (session)->free(p->payload, &(session)->abstract);
                (p->payload) = ((void *)0);
              } while (0);
            return (-12);
          }
          ptr = &block[0];
          ssh2_store_u32(&ptr, len);
          ptr = &p->init[0];
          ssh2_store_u32(&ptr, len);
        } else {
          if (encrypted) {
            rc = transport_decrypt(session, &p->buf[p->readidx], block, blocksize, 1);
            if (rc != 0)
              return rc;
            memcpy(p->init, block, 5);
          } else {
            memcpy(block, &p->buf[p->readidx], blocksize);
          }
          p->readidx += blocksize;
          p->packet_length = ssh2_ntohu32(block);
        }
      if (!encrypted || !((session)->remote.crypt && ((session)->remote.crypt->flags & (4)))) {
        if (p->packet_length < 1)
          return (-12);
        else
          if (p->packet_length > 40000)
            return (-41);
        if (etm) {
          p->padding_length = 0;
          p->packet_length = ssh2_ntohu32(block);
          if (p->packet_length < 1)
            return (-12);
          else
            if (p->packet_length > 40000)
              return (-41);
          total_num = 4 + p->packet_length + remote_mac->mac_len;
        } else {
          p->padding_length = block[4];
          if (p->padding_length > p->packet_length - 1)
            return (-12);
          total_num = p->packet_length - 1 + (encrypted && remote_mac ? remote_mac->mac_len : 0);
        }
      } else {
        total_num = 4;
        p->packet_length = ssh2_ntohu32(block);
        if (p->packet_length < 1)
          return (-12);
        else
          if (p->packet_length > 40000)
            return (-41);
        total_num += p->packet_length + (remote_mac ? remote_mac->mac_len : 0) + auth_len;
        p->padding_length = 0;
      }
      if (total_num > 40000 || total_num == 0)
        return (-41);
      p->payload = (session)->alloc(total_num, &(session)->abstract);
      if (!p->payload)
        return (-6);
      p->total_num = total_num;
      p->wptr = p->payload;
      if (!encrypted || !((session)->remote.crypt && ((session)->remote.crypt->flags & (4)))) {
        if (!etm && blocksize > 5) {
          if (blocksize - 5 <= (int)total_num) {
            memcpy(p->wptr, &block[5], blocksize - 5);
            p->wptr += blocksize - 5;
          } else {
            if (p->payload)
              do {
                (session)->free(p->payload, &(session)->abstract);
                (p->payload) = ((void *)0);
              } while (0);
            p->total_num = 0;
            return (-41);
          }
        }
        p->data_num = p->wptr - p->payload;
        if (!etm)
          numbytes -= blocksize;
      } else {
        p->data_num = 0;
        if (!encrypted)
          numbytes -= 4;
      }
    }
    remainpack = p->total_num - p->data_num;
    if (numbytes > remainpack)
      numbytes = remainpack;
    if (encrypted && ((session)->remote.crypt && ((session)->remote.crypt->flags & (4)))) {
      if (numbytes < remainpack) {
        session->socket_block_directions |= 1;
        return (-37);
      }
      numbytes -= 4;
      p->total_num -= 4;
    }
    if (encrypted && !etm) {
      int skip = (remote_mac ? remote_mac->mac_len : 0) + auth_len;
      if (((session)->remote.crypt && ((session)->remote.crypt->flags & (1))))
        skip = 0;
      if ((p->data_num + numbytes) >= (p->total_num - skip)) {
        numdecrypt = ((0) > ((int)(p->total_num - skip) - (int)p->data_num) ? (0) : ((int)(p->total_num - skip) - (int)p->data_num));
        firstlast = 2;
      } else {
        ssize_t frac;
        numdecrypt = numbytes;
        frac = numdecrypt % blocksize;
        if (frac) {
          numdecrypt -= frac;
          numbytes = 0;
        }
        if (((session)->remote.crypt && ((session)->remote.crypt->flags & (1)))) {
          numdecrypt = ((numdecrypt) < ((int)(p->total_num - skip - blocksize - p->data_num)) ? (numdecrypt) : ((int)(p->total_num - skip - blocksize - p->data_num)));
          numbytes = 0;
        }
        firstlast = 0;
      }
    } else
      numdecrypt = 0;
    ((void)(0));
    if (numdecrypt > 0) {
      if (((session)->remote.crypt && ((session)->remote.crypt->flags & (4)))) {
        if (session->remote.crypt->crypt(session, session->remote.seqno, &p->buf[p->readidx], numdecrypt, &session->remote.crypt_abstract, 0)) {
          if (p->payload)
            do {
              (session)->free(p->payload, &(session)->abstract);
              (p->payload) = ((void *)0);
            } while (0);
          p->total_num = 0;
          return (-12);
        }
        memcpy(p->wptr, &p->buf[p->readidx], numbytes);
        p->readidx += 4;
        numdecrypt += auth_len;
        p->padding_length = p->wptr[0];
        if (p->padding_length > p->packet_length - 1) {
          if (p->payload)
            do {
              (session)->free(p->payload, &(session)->abstract);
              (p->payload) = ((void *)0);
            } while (0);
          p->total_num = 0;
          return (-12);
        }
      } else {
        rc = transport_decrypt(session, &p->buf[p->readidx], p->wptr, numdecrypt, firstlast);
        if (rc != 0) {
          p->total_num = 0;
          return rc;
        }
      }
      p->readidx += numdecrypt;
      p->wptr += numdecrypt;
      p->data_num += numdecrypt;
      numbytes -= numdecrypt;
    }
    if (numbytes > 0) {
      if ((size_t)numbytes <= (p->total_num - (p->wptr - p->payload)))
        memcpy(p->wptr, &p->buf[p->readidx], numbytes);
      else {
        if (p->payload)
          do {
            (session)->free(p->payload, &(session)->abstract);
            (p->payload) = ((void *)0);
          } while (0);
        p->total_num = 0;
        return (-41);
      }
      p->readidx += numbytes;
      p->wptr += numbytes;
      p->data_num += numbytes;
    }
    remainpack = p->total_num - p->data_num;
    if (!remainpack) {
      ssh2_transport_read_point1:
      rc = transport_fullpacket(session, encrypted);
      if (rc == (-37)) {
        if (session->packAdd_state != ssh2_NB_state_idle) {
          session->readPack_encrypted = encrypted;
          session->readPack_state = ssh2_NB_state_jump1;
        }
        return rc;
      }
      if (!p->payload)
        p->total_num = 0;
      return rc;
    }
  } while (1);
  return (-43);
}

c_fn static int transport_send_existing(LIBSSH2_SESSION * session, const unsigned char * data, size_t data_len, ssize_t * ret) {
  ssize_t rc;
  ssize_t length;
  struct transportpacket * p = &session->packet;
  if (!p->olen) {
    *ret = 0;
    return 0;
  }
  if (data != p->odata || data_len != p->olen) {
    do {
    } while (0);
    return (-37);
  }
  *ret = 1;
  length = p->ototal_num - p->osent;
  rc = (session)->send_cb((session)->socket_fd, &p->outbuf[p->osent], length, ((session)->flag.sigpipe ? 0 : MSG_NOSIGNAL), &(session)->abstract);
  if (rc < 0)
    do {
    } while (0);
  else {
    do {
    } while (0);
    do {
    } while (0);
  }
  if (rc == length) {
    p->ototal_num = 0;
    p->olen = 0;
    return 0;
  } else
    if (rc < 0) {
      if (rc != -11)
        return (-7);
      session->socket_block_directions |= 2;
      return (-37);
    }
  p->osent += rc;
  return rc < length ? (-37) : 0;
}

c_fn int ssh2_transport_send(LIBSSH2_SESSION * session, const unsigned char * data, size_t data_len, const unsigned char * data2, size_t data2_len) {
  int blocksize = (session->state & 4) ? session->local.crypt->blocksize : 8;
  ssize_t padding_length;
  size_t packet_length;
  ssize_t total_length;
  struct transportpacket * p = &session->packet;
  int encrypted;
  int compressed;
  int etm;
  ssize_t ret;
  int rc;
  const unsigned char * orgdata = data;
  const struct mac_method * local_mac = ((void *)0);
  unsigned int auth_len = 0;
  size_t orgdata_len = data_len;
  size_t crypt_offset;
  size_t etm_crypt_offset;
  do {
  } while (0);
  if (data2)
    do {
    } while (0);
  rc = transport_send_existing(session, data, data_len, &ret);
  if (rc)
    return rc;
  session->socket_block_directions &= ~2;
  if (ret)
    return rc;
  if (session->state & 2 && !(session->state & 16)) {
    do {
    } while (0);
    rc = ssh2_kex_exchange(session, 1, &session->startup_key_state);
    if (rc)
      return rc;
  }
  encrypted = (session->state & 4) ? 1 : 0;
  if (encrypted && session->local.crypt && ((session)->local.crypt && ((session)->local.crypt->flags & (4))))
    auth_len = session->local.crypt->auth_len;
  else
    local_mac = session->local.mac;
  etm = encrypted && local_mac ? local_mac->etm : 0;
  compressed = session->local.comp && session->local.comp->compress && ((session->state & 8) || session->local.comp->use_in_auth);
  if (encrypted && compressed && session->local.comp_abstract) {
    size_t dest_len = 35000 - 5 - 256;
    size_t dest2_len = dest_len;
    rc = session->local.comp->comp(session, &p->outbuf[5], &dest_len, data, data_len, &session->local.comp_abstract);
    if (rc)
      return rc;
    if (data2 && data2_len) {
      dest2_len -= dest_len;
      rc = session->local.comp->comp(session, &p->outbuf[5 + dest_len], &dest2_len, data2, data2_len, &session->local.comp_abstract);
    } else
      dest2_len = 0;
    if (rc)
      return rc;
    data_len = dest_len + dest2_len;
  } else {
    if ((data_len + data2_len) >= (35000 - 256))
      return (-34);
    memcpy(&p->outbuf[5], data, data_len);
    if (data2 && data2_len)
      memcpy(&p->outbuf[5 + data_len], data2, data2_len);
    data_len += data2_len;
  }
  packet_length = data_len + 1 + 4;
  crypt_offset = (etm || auth_len || (encrypted && ((session)->local.crypt && ((session)->local.crypt->flags & (2))))) ? 4 : 0;
  etm_crypt_offset = etm ? 4 : 0;
  padding_length = blocksize - ((packet_length - crypt_offset) % blocksize);
  if (padding_length < 4)
    padding_length += blocksize;
  packet_length += padding_length;
  total_length = packet_length + (encrypted && local_mac ? local_mac->mac_len : 0);
  total_length += auth_len;
  ssh2_htonu32(p->outbuf, (uint32_t)(packet_length - 4));
  p->outbuf[4] = (unsigned char)padding_length;
  if (ssh2_random(p->outbuf + 5 + data_len, padding_length))
    return ssh2_err(session, (-49), "Unable to get random bytes for packet padding");
  if (encrypted) {
    size_t i;
    if (!etm && local_mac && !((session)->local.crypt && ((session)->local.crypt->flags & (1)))) {
      if (local_mac->hash(session, p->outbuf + packet_length, session->local.seqno, p->outbuf, packet_length, ((void *)0), 0, &session->local.mac_abstract))
        return ssh2_err(session, (-52), "Failed to calculate MAC");
    }
    if (((session)->local.crypt && ((session)->local.crypt->flags & (4)))) {
      if (session->local.crypt->crypt(session, session->local.seqno, p->outbuf, packet_length, &session->local.crypt_abstract, 0))
        return (-44);
    } else {
      for (i = etm_crypt_offset; i < packet_length; i += session->local.crypt->blocksize) {
        unsigned char * ptr = &p->outbuf[i];
        size_t bsize = ((session->local.crypt->blocksize) < ((int)(packet_length - i)) ? (session->local.crypt->blocksize) : ((int)(packet_length - i)));
        int firstlast = i == 0 ? 1 : (!((session)->local.crypt && ((session)->local.crypt->flags & (1))) && (i == packet_length - session->local.crypt->blocksize) ? 2 : 0);
        if (!((session)->local.crypt && ((session)->local.crypt->flags & (1))) && i > packet_length - 2 * bsize) {
          bsize = packet_length - i;
          i += bsize - session->local.crypt->blocksize;
        }
        do {
        } while (0);
        if (session->local.crypt->crypt(session, 0, ptr, bsize, &session->local.crypt_abstract, firstlast))
          return (-44);
      }
      if (((session)->local.crypt && ((session)->local.crypt->flags & (1)))) {
        int authlen = local_mac ? local_mac->mac_len : 0;
        ((void)(0));
        if (session->local.crypt->crypt(session, 0, &p->outbuf[packet_length], authlen, &session->local.crypt_abstract, 2))
          return (-44);
      }
    }
    if (etm && local_mac->hash(session, p->outbuf + packet_length, session->local.seqno, p->outbuf, packet_length, ((void *)0), 0, &session->local.mac_abstract))
      return ssh2_err(session, (-52), "Failed to calculate MAC");
  }
  session->local.seqno++;
  if (session->kex_strict && data[0] == 21)
    session->local.seqno = 0;
  ret = (session)->send_cb((session)->socket_fd, p->outbuf, total_length, ((session)->flag.sigpipe ? 0 : MSG_NOSIGNAL), &(session)->abstract);
  if (ret < 0)
    do {
    } while (0);
  else {
    do {
    } while (0);
    do {
    } while (0);
  }
  if (ret != total_length) {
    if (ret >= 0 || ret == -11) {
      session->socket_block_directions |= 2;
      p->odata = orgdata;
      p->olen = orgdata_len;
      p->osent = ret <= 0 ? 0 : ret;
      p->ototal_num = total_length;
      return (-37);
    }
    return (-7);
  }
  p->odata = ((void *)0);
  p->olen = 0;
  return 0;
}

c_tu_end sourceTU

end Libssh2.Transport
