import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace Libssh2.Packet

open C99

c_tu_begin sourceTU "src/packet.c"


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

c_pp "extern int memcmp(const void *, const void *, size_t) __attribute__((nothrow, pure, nonnull(1, 2)));"
c_proto extern int memcmp(const void * __s1, const void * __s2, size_t __n);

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
c_proto int libssh2_session_disconnect_ex(LIBSSH2_SESSION * session, int reason, const char * description, const char * lang);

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

c_proto int ssh2_get_byte(struct string_buf * buf, unsigned char * out);

c_proto int ssh2_get_u32(struct string_buf * buf, uint32_t * out);

c_proto int ssh2_get_chars(struct string_buf * buf, char * * outbuf, size_t * outlen);

c_proto int ssh2_get_string(struct string_buf * buf, unsigned char * * outbuf, size_t * outlen);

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

c_proto int ssh2_kex_exchange(LIBSSH2_SESSION * session, int reexchange, struct key_exchange_state * key_state);

c_proto const char * ssh2_kex_agree_instr(const char * haystack, size_t haystack_len, const char * needle, size_t needle_len);

c_proto int ssh2_packet_ask(LIBSSH2_SESSION * session, unsigned char packet_type, unsigned char * * data, size_t * data_len, int match_ofs, const unsigned char * match_buf, size_t match_len);

c_proto int ssh2_packet_require(LIBSSH2_SESSION * session, unsigned char packet_type, unsigned char * * data, size_t * data_len, int match_ofs, const unsigned char * match_buf, size_t match_len, struct packet_require_state * state);

c_proto int ssh2_packet_requirev(LIBSSH2_SESSION * session, const unsigned char * packet_types, unsigned char * * data, size_t * data_len, int match_ofs, const unsigned char * match_buf, size_t match_len, struct packet_requirev_state * state);

c_proto int ssh2_packet_burn(LIBSSH2_SESSION * session, ssh2_NB_states * state);

c_proto int ssh2_packet_add(LIBSSH2_SESSION * session, unsigned char * data, size_t datalen, int macstate, uint32_t seq);

c_proto int ssh2_transport_send(LIBSSH2_SESSION * session, const unsigned char * data, size_t data_len, const unsigned char * data2, size_t data2_len);

c_proto int ssh2_transport_read(LIBSSH2_SESSION * session);

c_proto int ssh2_channel_receive_window_adjust(LIBSSH2_CHANNEL * channel, uint32_t adjustment, unsigned char force, unsigned int * store);

c_proto uint32_t ssh2_channel_nextid(LIBSSH2_SESSION * session);

c_proto LIBSSH2_CHANNEL * ssh2_channel_locate(LIBSSH2_SESSION * session, uint32_t channel_id);

c_fn static inline int packet_queue_listener(LIBSSH2_SESSION * session, unsigned char * data, size_t datalen, struct packet_queue_listener_state * listen_state) {
  size_t packet_len = 17 + strlen("Forward not requested");
  unsigned char * p;
  LIBSSH2_LISTENER * listn = ssh2_list_first(&session->listeners);
  uint32_t failure_code = 1;
  int rc;
  if (listen_state->state == ssh2_NB_state_idle) {
    size_t offset = (sizeof(("forwarded-tcpip"))) - 1 + 5;
    size_t temp_len = 0;
    struct string_buf buf;
    buf.data = data;
    buf.dataptr = buf.data;
    buf.len = datalen;
    if (datalen < offset + 12)
      return ssh2_err(session, (-41), "Unexpected packet size");
    buf.dataptr += offset;
    if (ssh2_get_u32(&buf, &listen_state->sender_channel))
      return ssh2_err(session, (-38), "Data too short extracting channel");
    if (ssh2_get_u32(&buf, &listen_state->initial_window_size))
      return ssh2_err(session, (-38), "Data too short extracting window size");
    if (ssh2_get_u32(&buf, &listen_state->packet_size))
      return ssh2_err(session, (-38), "Data too short extracting packet");
    if (ssh2_get_string(&buf, &listen_state->host, &temp_len))
      return ssh2_err(session, (-38), "Data too short extracting host");
    listen_state->host_len = (uint32_t)temp_len;
    if (ssh2_get_u32(&buf, &listen_state->port))
      return ssh2_err(session, (-38), "Data too short extracting port");
    if (ssh2_get_string(&buf, &listen_state->shost, &temp_len))
      return ssh2_err(session, (-38), "Data too short extracting shost");
    listen_state->shost_len = (uint32_t)temp_len;
    if (ssh2_get_u32(&buf, &listen_state->sport))
      return ssh2_err(session, (-38), "Data too short extracting sport");
    do {
    } while (0);
    listen_state->state = ssh2_NB_state_allocated;
  }
  if (listen_state->state != ssh2_NB_state_sent) {
    while (listn) {
      if (listn->port == (int)listen_state->port && strlen(listn->host) == listen_state->host_len && !memcmp(listn->host, listen_state->host, listen_state->host_len)) {
        LIBSSH2_CHANNEL * channel = ((void *)0);
        if (listen_state->state == ssh2_NB_state_allocated) {
          if (listn->queue_maxsize && (listn->queue_maxsize <= listn->queue_size)) {
            failure_code = 4;
            do {
            } while (0);
            listen_state->state = ssh2_NB_state_sent;
            break;
          }
          if (!listen_state->packet_size) {
            do {
            } while (0);
            failure_code = 2;
            listen_state->state = ssh2_NB_state_sent;
            break;
          }
          channel = ssh2_calloc(session, (sizeof(LIBSSH2_CHANNEL)));
          if (!channel) {
            ssh2_err(session, (-6), "Unable to allocate a channel for new connection");
            failure_code = 4;
            listen_state->state = ssh2_NB_state_sent;
            break;
          }
          listen_state->channel = channel;
          channel->session = session;
          channel->channel_type_len = (sizeof(("forwarded-tcpip"))) - 1;
          channel->channel_type = (session)->alloc(channel->channel_type_len + 1, &(session)->abstract);
          if (!channel->channel_type) {
            ssh2_err(session, (-6), "Unable to allocate a channel for new connection");
            (session)->free(channel, &(session)->abstract);
            listen_state->channel = ((void *)0);
            failure_code = 4;
            listen_state->state = ssh2_NB_state_sent;
            break;
          }
          memcpy(channel->channel_type, "forwarded-tcpip", channel->channel_type_len + 1);
          channel->remote.id = listen_state->sender_channel;
          channel->remote.window_size_initial = (2 * 1024 * 1024);
          channel->remote.window_size = (2 * 1024 * 1024);
          channel->remote.packet_size = 32768;
          channel->local.id = ssh2_channel_nextid(session);
          channel->local.window_size_initial = listen_state->initial_window_size;
          channel->local.window_size = listen_state->initial_window_size;
          channel->local.packet_size = listen_state->packet_size;
          do {
          } while (0);
          p = listen_state->packet;
          *(p++) = 91;
          ssh2_store_u32(&p, channel->remote.id);
          ssh2_store_u32(&p, channel->local.id);
          ssh2_store_u32(&p, channel->remote.window_size_initial);
          ssh2_store_u32(&p, channel->remote.packet_size);
          listen_state->state = ssh2_NB_state_created;
        }
        if (listen_state->state == ssh2_NB_state_created) {
          rc = ssh2_transport_send(session, listen_state->packet, 17, ((void *)0), 0);
          if (rc == (-37))
            return rc;
          else
            if (rc) {
              if (listen_state->channel) {
                if (listen_state->channel->channel_type)
                  do {
                    (session)->free(listen_state->channel->channel_type, &(session)->abstract);
                    (listen_state->channel->channel_type) = ((void *)0);
                  } while (0);
                do {
                  (session)->free(listen_state->channel, &(session)->abstract);
                  (listen_state->channel) = ((void *)0);
                } while (0);
              }
              listen_state->state = ssh2_NB_state_idle;
              return ssh2_err(session, rc, "Unable to send channel open confirmation");
            }
          if (listen_state->channel) {
            ssh2_list_add(&listn->queue, &listen_state->channel->node);
            listn->queue_size++;
            listen_state->channel = ((void *)0);
          }
          listen_state->state = ssh2_NB_state_idle;
          return 0;
        }
      }
      listn = ssh2_list_next(&listn->node);
    }
    listen_state->state = ssh2_NB_state_sent;
  }
  p = listen_state->packet;
  *(p++) = 92;
  ssh2_store_u32(&p, listen_state->sender_channel);
  ssh2_store_u32(&p, failure_code);
  ssh2_store_str(&p, "Forward not requested", strlen("Forward not requested"));
  ssh2_htonu32(p, 0);
  rc = ssh2_transport_send(session, listen_state->packet, packet_len, ((void *)0), 0);
  if (rc == (-37))
    return rc;
  else
    if (rc) {
      listen_state->state = ssh2_NB_state_idle;
      return ssh2_err(session, rc, "Unable to send open failure");
    }
  listen_state->state = ssh2_NB_state_idle;
  return 0;
}

c_fn static inline int packet_x11_open(LIBSSH2_SESSION * session, unsigned char * data, size_t datalen, struct packet_x11_open_state * x11open_state) {
  uint32_t failure_code = 2;
  size_t packet_len = 17 + strlen("X11 Forward Unavailable");
  unsigned char * p;
  LIBSSH2_CHANNEL * channel = x11open_state->channel;
  int rc;
  if (x11open_state->state == ssh2_NB_state_idle) {
    size_t offset = (sizeof(("x11"))) - 1 + 5;
    size_t temp_len = 0;
    unsigned char * temp_buf = ((void *)0);
    struct string_buf buf;
    buf.data = data;
    buf.dataptr = buf.data;
    buf.len = datalen;
    if (datalen < offset + 12) {
      ssh2_err(session, (-34), "unexpected data length");
      failure_code = 2;
      goto x11_exit;
    }
    buf.dataptr += offset;
    if (ssh2_get_u32(&buf, &x11open_state->sender_channel)) {
      ssh2_err(session, (-34), "unexpected sender channel size");
      failure_code = 2;
      goto x11_exit;
    }
    if (ssh2_get_u32(&buf, &x11open_state->initial_window_size)) {
      ssh2_err(session, (-34), "unexpected window size");
      failure_code = 2;
      goto x11_exit;
    }
    if (ssh2_get_u32(&buf, &x11open_state->packet_size)) {
      ssh2_err(session, (-34), "unexpected packet size");
      failure_code = 2;
      goto x11_exit;
    }
    if (ssh2_get_string(&buf, &temp_buf, &temp_len)) {
      ssh2_err(session, (-34), "unexpected host size");
      failure_code = 2;
      goto x11_exit;
    }
    x11open_state->shost_len = (uint32_t)temp_len;
    x11open_state->shost = (session)->alloc(x11open_state->shost_len + 1, &(session)->abstract);
    if (!x11open_state->shost) {
      ssh2_err(session, (-6), "Unable to allocate memory for shost");
      failure_code = 2;
      goto x11_exit;
    }
    memcpy(x11open_state->shost, temp_buf, x11open_state->shost_len);
    x11open_state->shost[x11open_state->shost_len] = '\x00';
    if (ssh2_get_u32(&buf, &x11open_state->sport)) {
      ssh2_err(session, (-34), "unexpected port size");
      failure_code = 2;
      goto x11_exit;
    }
    do {
    } while (0);
    x11open_state->state = ssh2_NB_state_allocated;
  }
  if (session->x11) {
    if (x11open_state->state == ssh2_NB_state_allocated) {
      if (!x11open_state->packet_size) {
        do {
        } while (0);
        failure_code = 2;
        goto x11_exit;
      }
      channel = ssh2_calloc(session, (sizeof(LIBSSH2_CHANNEL)));
      x11open_state->channel = channel;
      if (!channel) {
        ssh2_err(session, (-6), "allocate a channel for new connection");
        failure_code = 4;
        goto x11_exit;
      }
      channel->session = session;
      channel->channel_type_len = (sizeof(("x11"))) - 1;
      channel->channel_type = (session)->alloc(channel->channel_type_len + 1, &(session)->abstract);
      if (!channel->channel_type) {
        ssh2_err(session, (-6), "allocate a channel for new connection");
        (session)->free(channel, &(session)->abstract);
        x11open_state->channel = ((void *)0);
        failure_code = 4;
        goto x11_exit;
      }
      memcpy(channel->channel_type, "x11", channel->channel_type_len + 1);
      channel->remote.id = x11open_state->sender_channel;
      channel->remote.window_size_initial = (2 * 1024 * 1024);
      channel->remote.window_size = (2 * 1024 * 1024);
      channel->remote.packet_size = 32768;
      channel->local.id = ssh2_channel_nextid(session);
      channel->local.window_size_initial = x11open_state->initial_window_size;
      channel->local.window_size = x11open_state->initial_window_size;
      channel->local.packet_size = x11open_state->packet_size;
      do {
      } while (0);
      p = x11open_state->packet;
      *(p++) = 91;
      ssh2_store_u32(&p, channel->remote.id);
      ssh2_store_u32(&p, channel->local.id);
      ssh2_store_u32(&p, channel->remote.window_size_initial);
      ssh2_store_u32(&p, channel->remote.packet_size);
      x11open_state->state = ssh2_NB_state_created;
    }
    if (x11open_state->state == ssh2_NB_state_created) {
      rc = ssh2_transport_send(session, x11open_state->packet, 17, ((void *)0), 0);
      if (rc == (-37))
        return rc;
      else
        if (rc) {
          if (x11open_state->channel) {
            if (x11open_state->channel->channel_type)
              do {
                (session)->free(x11open_state->channel->channel_type, &(session)->abstract);
                (x11open_state->channel->channel_type) = ((void *)0);
              } while (0);
            do {
              (session)->free(x11open_state->channel, &(session)->abstract);
              (x11open_state->channel) = ((void *)0);
            } while (0);
          }
          do {
            (session)->free(x11open_state->shost, &(session)->abstract);
            (x11open_state->shost) = ((void *)0);
          } while (0);
          x11open_state->state = ssh2_NB_state_idle;
          return ssh2_err(session, (-7), "Unable to send channel open confirmation");
        }
      {
        unsigned char * shost = x11open_state->shost;
        int sport = x11open_state->sport;
        ssh2_list_add(&session->channels, &channel->node);
        x11open_state->channel = ((void *)0);
        x11open_state->shost = ((void *)0);
        session->packet.payload = ((void *)0);
        session->packet.total_num = 0;
        session->fullpacket_state = ssh2_NB_state_idle;
        session->packAdd_state = ssh2_NB_state_idle;
        x11open_state->state = ssh2_NB_state_idle;
        (channel)->session->x11((channel)->session, channel, (char *)shost, sport, &(channel)->session->abstract);
        if (shost)
          (session)->free(shost, &(session)->abstract);
        return 0;
      }
    }
  } else
    failure_code = 4;
  x11_exit:
  do {
    (session)->free(x11open_state->shost, &(session)->abstract);
    (x11open_state->shost) = ((void *)0);
  } while (0);
  p = x11open_state->packet;
  *(p++) = 92;
  ssh2_store_u32(&p, x11open_state->sender_channel);
  ssh2_store_u32(&p, failure_code);
  ssh2_store_str(&p, "X11 Forward Unavailable", strlen("X11 Forward Unavailable"));
  ssh2_htonu32(p, 0);
  rc = ssh2_transport_send(session, x11open_state->packet, packet_len, ((void *)0), 0);
  if (rc == (-37))
    return rc;
  else
    if (rc) {
      x11open_state->state = ssh2_NB_state_idle;
      return ssh2_err(session, rc, "Unable to send open failure");
    }
  x11open_state->state = ssh2_NB_state_idle;
  return 0;
}

c_fn static inline int packet_authagent_open(LIBSSH2_SESSION * session, unsigned char * data, size_t datalen, struct packet_authagent_state * authagent_state) {
  uint32_t failure_code = 2;
  size_t packet_len = 17 + strlen("Auth Agent unavailable");
  unsigned char * p;
  LIBSSH2_CHANNEL * channel = authagent_state->channel;
  int rc;
  struct string_buf buf;
  size_t offset = (sizeof(("auth-agent@openssh.com"))) - 1 + 5;
  buf.data = data;
  buf.dataptr = buf.data;
  buf.len = datalen;
  if (datalen < offset + 12)
    return ssh2_err(session, (-41), "Unexpected packet size");
  buf.dataptr += offset;
  if (authagent_state->state == ssh2_NB_state_idle) {
    if (ssh2_get_u32(&buf, &authagent_state->sender_channel))
      return ssh2_err(session, (-38), "Data too short extracting channel");
    if (ssh2_get_u32(&buf, &authagent_state->initial_window_size))
      return ssh2_err(session, (-38), "Data too short extracting window size");
    if (ssh2_get_u32(&buf, &authagent_state->packet_size))
      return ssh2_err(session, (-38), "Data too short extracting packet");
    do {
    } while (0);
    authagent_state->state = ssh2_NB_state_allocated;
  }
  if (session->authagent) {
    if (authagent_state->state == ssh2_NB_state_allocated) {
      if (!authagent_state->packet_size) {
        do {
        } while (0);
        failure_code = 2;
        goto authagent_exit;
      }
      channel = ssh2_calloc(session, (sizeof(LIBSSH2_CHANNEL)));
      authagent_state->channel = channel;
      if (!channel) {
        ssh2_err(session, (-6), "allocate a channel for new connection");
        failure_code = 4;
        goto authagent_exit;
      }
      channel->session = session;
      channel->channel_type_len = (sizeof(("auth agent"))) - 1;
      channel->channel_type = (session)->alloc(channel->channel_type_len + 1, &(session)->abstract);
      if (!channel->channel_type) {
        ssh2_err(session, (-6), "allocate a channel for new connection");
        (session)->free(channel, &(session)->abstract);
        authagent_state->channel = ((void *)0);
        failure_code = 4;
        goto authagent_exit;
      }
      memcpy(channel->channel_type, "auth agent", channel->channel_type_len + 1);
      channel->remote.id = authagent_state->sender_channel;
      channel->remote.window_size_initial = (2 * 1024 * 1024);
      channel->remote.window_size = (2 * 1024 * 1024);
      channel->remote.packet_size = 32768;
      channel->local.id = ssh2_channel_nextid(session);
      channel->local.window_size_initial = authagent_state->initial_window_size;
      channel->local.window_size = authagent_state->initial_window_size;
      channel->local.packet_size = authagent_state->packet_size;
      do {
      } while (0);
      p = authagent_state->packet;
      *(p++) = 91;
      ssh2_store_u32(&p, channel->remote.id);
      ssh2_store_u32(&p, channel->local.id);
      ssh2_store_u32(&p, channel->remote.window_size_initial);
      ssh2_store_u32(&p, channel->remote.packet_size);
      authagent_state->state = ssh2_NB_state_created;
    }
    if (authagent_state->state == ssh2_NB_state_created) {
      rc = ssh2_transport_send(session, authagent_state->packet, 17, ((void *)0), 0);
      if (rc == (-37))
        return rc;
      else
        if (rc) {
          if (authagent_state->channel) {
            if (authagent_state->channel->channel_type)
              do {
                (session)->free(authagent_state->channel->channel_type, &(session)->abstract);
                (authagent_state->channel->channel_type) = ((void *)0);
              } while (0);
            do {
              (session)->free(authagent_state->channel, &(session)->abstract);
              (authagent_state->channel) = ((void *)0);
            } while (0);
          }
          authagent_state->state = ssh2_NB_state_idle;
          return ssh2_err(session, (-7), "Unable to send channel open confirmation");
        }
      ssh2_list_add(&session->channels, &channel->node);
      authagent_state->channel = ((void *)0);
      session->packet.payload = ((void *)0);
      session->packet.total_num = 0;
      session->fullpacket_state = ssh2_NB_state_idle;
      session->packAdd_state = ssh2_NB_state_idle;
      authagent_state->state = ssh2_NB_state_idle;
      (channel)->session->authagent((channel)->session, channel, &(channel)->session->abstract);
      return 0;
    }
  } else
    failure_code = 4;
  authagent_exit:
  p = authagent_state->packet;
  *(p++) = 92;
  ssh2_store_u32(&p, authagent_state->sender_channel);
  ssh2_store_u32(&p, failure_code);
  ssh2_store_str(&p, "Auth Agent unavailable", strlen("Auth Agent unavailable"));
  ssh2_htonu32(p, 0);
  rc = ssh2_transport_send(session, authagent_state->packet, packet_len, ((void *)0), 0);
  if (rc == (-37))
    return rc;
  else
    if (rc) {
      authagent_state->state = ssh2_NB_state_idle;
      return ssh2_err(session, rc, "Unable to send open failure");
    }
  authagent_state->state = ssh2_NB_state_idle;
  return 0;
}

c_fn int ssh2_packet_add(LIBSSH2_SESSION * session, unsigned char * data, size_t datalen, int macstate, uint32_t seq) {
  int rc = 0;
  char * message = ((void *)0);
  char * language = ((void *)0);
  size_t message_len = 0;
  size_t language_len = 0;
  LIBSSH2_CHANNEL * channelp = ((void *)0);
  size_t data_head = 0;
  unsigned char msg = data[0];
  uint32_t channel = 0;
  uint32_t len = 0;
  unsigned char want_reply = 0;
  switch (session->packAdd_state) {
  case ssh2_NB_state_idle:
    do {
    } while (0);
  if (macstate == (-1) && (!session->macerror || (session)->macerror(session, (char *)data, (int)(datalen), &(session)->abstract))) {
    (session)->free(data, &(session)->abstract);
    return ssh2_err(session, (-4), "Invalid MAC received");
  }
  session->packAdd_state = ssh2_NB_state_allocated;
  break;
  case ssh2_NB_state_jump1:
    goto ssh2_packet_add_jump_point1;
  case ssh2_NB_state_jump2:
    goto ssh2_packet_add_jump_point2;
  case ssh2_NB_state_jump3:
    goto ssh2_packet_add_jump_point3;
  case ssh2_NB_state_jump4:
    goto ssh2_packet_add_jump_point4;
  case ssh2_NB_state_jump5:
    goto ssh2_packet_add_jump_point5;
  case ssh2_NB_state_jumpauthagent:
    goto ssh2_packet_add_jump_authagent;
  default:
    break;
  }
  if (session->state & 1) {
    if (msg == 20) {
      if (!session->kex_strict) {
        if (datalen < 17) {
          (session)->free(data, &(session)->abstract);
          session->packAdd_state = ssh2_NB_state_idle;
          return ssh2_err(session, (-38), "Data too short extracting kex");
        } else {
          static const char strict[29] = "kex-strict-s-v00@openssh.com";
          struct string_buf buf;
          char * algs = ((void *)0);
          size_t algs_len = 0;
          buf.data = data;
          buf.dataptr = buf.data;
          buf.len = datalen;
          buf.dataptr += 17;
          if (ssh2_get_chars(&buf, &algs, &algs_len)) {
            (session)->free(data, &(session)->abstract);
            session->packAdd_state = ssh2_NB_state_idle;
            return ssh2_err(session, (-38), "Algs too short");
          }
          if (algs_len == 0 || ssh2_kex_agree_instr(algs, algs_len, strict, (sizeof((strict))) - 1)) {
            session->kex_strict = 1;
          }
        }
      }
      if (session->kex_strict && seq) {
        (session)->free(data, &(session)->abstract);
        session->socket_state = (-1);
        session->packAdd_state = ssh2_NB_state_idle;
        libssh2_session_disconnect_ex((session), 11, ("strict KEX violation: KEXINIT was not the first packet"), "");
        return ssh2_err(session, (-13), "strict KEX violation: KEXINIT was not the first packet");
      }
    }
    if (session->kex_strict && session->fullpacket_required_type && session->fullpacket_required_type != msg) {
      (session)->free(data, &(session)->abstract);
      session->socket_state = (-1);
      session->packAdd_state = ssh2_NB_state_idle;
      libssh2_session_disconnect_ex((session), 11, ("strict KEX violation: unexpected packet type"), "");
      return ssh2_err(session, (-13), "strict KEX violation: unexpected packet type");
    }
  }
  if (session->packAdd_state == ssh2_NB_state_allocated) {
    switch (msg) {
    case 1:
      if (datalen >= 5) {
        uint32_t reason = 0;
        struct string_buf buf;
        buf.data = data;
        buf.dataptr = buf.data;
        buf.len = datalen;
        buf.dataptr++;
        ssh2_get_u32(&buf, &reason);
        ssh2_get_chars(&buf, &message, &message_len);
        ssh2_get_chars(&buf, &language, &language_len);
        if (session->ssh_msg_disconnect)
          (session)->ssh_msg_disconnect(session, reason, message, (int)(message_len), language, (int)(language_len), &(session)->abstract);
        do {
        } while (0);
      }
    (session)->free(data, &(session)->abstract);
    session->socket_state = (-1);
    session->packAdd_state = ssh2_NB_state_idle;
    return ssh2_err(session, (-13), "socket disconnect");
    case 2:
      if (datalen >= 2) {
        if (session->ssh_msg_ignore)
          (session)->ssh_msg_ignore(session, (char *)data + 1, (int)(datalen - 1), &(session)->abstract);
      } else
        if (session->ssh_msg_ignore) {
          (session)->ssh_msg_ignore(session, "", (int)(0), &(session)->abstract);
        }
    (session)->free(data, &(session)->abstract);
    session->packAdd_state = ssh2_NB_state_idle;
    return 0;
    case 4:
      if (datalen >= 2) {
        int always_display = data[1];
        if (datalen >= 6) {
          struct string_buf buf;
          buf.data = data;
          buf.dataptr = buf.data;
          buf.len = datalen;
          buf.dataptr += 2;
          ssh2_get_chars(&buf, &message, &message_len);
          ssh2_get_chars(&buf, &language, &language_len);
        }
        if (session->ssh_msg_debug)
          (session)->ssh_msg_debug(session, always_display, message, (int)(message_len), language, (int)(language_len), &(session)->abstract);
      }
    do {
    } while (0);
    (session)->free(data, &(session)->abstract);
    session->packAdd_state = ssh2_NB_state_idle;
    return 0;
    case 7:
      if (datalen >= 5) {
        uint32_t nr_extensions = 0;
        struct string_buf buf;
        buf.data = data;
        buf.dataptr = buf.data;
        buf.len = datalen;
        buf.dataptr += 1;
        if (ssh2_get_u32(&buf, &nr_extensions) != 0 || nr_extensions >= 1024)
          rc = ssh2_err(session, (-14), "Invalid extension info received");
        while (rc == 0 && nr_extensions > 0) {
          size_t name_len = 0;
          size_t value_len = 0;
          unsigned char * name = ((void *)0);
          unsigned char * value = ((void *)0);
          nr_extensions -= 1;
          if (ssh2_get_string(&buf, &name, &name_len))
            break;
          if (ssh2_get_string(&buf, &value, &value_len))
            break;
          if (name && value)
            do {
            } while (0);
          if (((name) && (name_len) == ((sizeof(("server-sig-algs"))) - 1) && !memcmp(name, "server-sig-algs", (sizeof(("server-sig-algs"))) - 1))) {
            if (session->server_sign_algorithms)
              (session)->free(session->server_sign_algorithms, &(session)->abstract);
            session->server_sign_algorithms = (session)->alloc(value_len + 1, &(session)->abstract);
            if (value && session->server_sign_algorithms) {
              memcpy(session->server_sign_algorithms, value, value_len);
              session->server_sign_algorithms[value_len] = '\x00';
            } else
              rc = ssh2_err(session, (-6), "memory for server sign algo");
          }
        }
      }
    (session)->free(data, &(session)->abstract);
    session->packAdd_state = ssh2_NB_state_idle;
    return rc;
    case 80:
      if (datalen >= 5) {
        want_reply = 0;
        len = ssh2_ntohu32(data + 1);
        if (len <= ((2147483647 * 2U + 1U) - 6) && datalen >= (6 + len)) {
          want_reply = data[5 + len];
          do {
          } while (0);
        }
        if (want_reply) {
          static const unsigned char packet = 82;
          ssh2_packet_add_jump_point5:
          session->packAdd_state = ssh2_NB_state_jump5;
          rc = ssh2_transport_send(session, &packet, 1, ((void *)0), 0);
          if (rc == (-37))
            return rc;
        }
      }
    (session)->free(data, &(session)->abstract);
    session->packAdd_state = ssh2_NB_state_idle;
    return 0;
    case 95:
      data_head += 4;
    __c_fallthrough;
    case 94:
      data_head += 9;
    if (datalen >= data_head)
      channelp = ssh2_channel_locate(session, ssh2_ntohu32(data + 1));
    if (!channelp) {
      ssh2_err(session, (-23), "Packet received for unknown channel");
      (session)->free(data, &(session)->abstract);
      session->packAdd_state = ssh2_NB_state_idle;
      return 0;
    }
    if (channelp->remote.extended_data_ignore_mode == 1 && msg == 95) {
      do {
      } while (0);
      if (channelp->read_avail + datalen - data_head >= channelp->remote.window_size)
        datalen = channelp->remote.window_size - channelp->read_avail + data_head;
      channelp->remote.window_size -= (uint32_t)(datalen - data_head);
      do {
      } while (0);
      session->packAdd_channelp = channelp;
      ssh2_packet_add_jump_point1:
      session->packAdd_state = ssh2_NB_state_jump1;
      rc = ssh2_channel_receive_window_adjust(session->packAdd_channelp, (uint32_t)(datalen - 13), 1, ((void *)0));
      if (rc == (-37))
        return rc;
      (session)->free(data, &(session)->abstract);
      session->packAdd_state = ssh2_NB_state_idle;
      return 0;
    }
    if (channelp->remote.packet_size < (datalen - data_head)) {
      ssh2_err(session, (-25), "Packet contains more data than we offered to receive, truncating");
      datalen = channelp->remote.packet_size + data_head;
    }
    if (channelp->remote.window_size <= channelp->read_avail) {
      ssh2_err(session, (-24), "The current receive window is full, data ignored");
      (session)->free(data, &(session)->abstract);
      session->packAdd_state = ssh2_NB_state_idle;
      return 0;
    }
    channelp->remote.eof = 0;
    if (channelp->read_avail + datalen - data_head > channelp->remote.window_size) {
      ssh2_err(session, (-24), "Remote sent more data than current window allows, truncating");
      datalen = channelp->remote.window_size - channelp->read_avail + data_head;
    }
    channelp->read_avail += datalen - data_head;
    do {
    } while (0);
    break;
    case 96:
      if (datalen >= 5)
        channelp = ssh2_channel_locate(session, ssh2_ntohu32(data + 1));
    if (!channelp)
      ;
    else {
      do {
      } while (0);
      channelp->remote.eof = 1;
    }
    (session)->free(data, &(session)->abstract);
    session->packAdd_state = ssh2_NB_state_idle;
    return 0;
    case 98:
      if (datalen >= 9) {
        unsigned char * request;
        size_t r_len;
        struct string_buf buf;
        buf.data = data;
        buf.dataptr = buf.data;
        buf.len = datalen;
        buf.dataptr++;
        if (ssh2_get_u32(&buf, &channel)) {
          rc = ssh2_err(session, (-14), "Unexpected channel value.");
          goto clean_exit;
        }
        if (ssh2_get_string(&buf, &request, &r_len)) {
          rc = ssh2_err(session, (-14), "Unexpected request value.");
          goto clean_exit;
        }
        len = (uint32_t)r_len;
        if (ssh2_get_byte(&buf, &want_reply)) {
          rc = ssh2_err(session, (-14), "Unexpected want reply value.");
          goto clean_exit;
        }
        do {
        } while (0);
        if (((request) && (len) == ((sizeof(("exit-status"))) - 1) && !memcmp(request, "exit-status", (sizeof(("exit-status"))) - 1))) {
          if (datalen >= 20)
            channelp = ssh2_channel_locate(session, channel);
          if (channelp) {
            uint32_t status = 0;
            if (ssh2_get_u32(&buf, &status))
              rc = ssh2_err(session, (-14), "exit-signal status error");
            else
              channelp->exit_status_received = 1;
            channelp->exit_status = (int)status;
            do {
            } while (0);
          }
        } else
          if (((request) && (len) == ((sizeof(("exit-signal"))) - 1) && !memcmp(request, "exit-signal", (sizeof(("exit-signal"))) - 1))) {
            if (datalen >= 20)
              channelp = ssh2_channel_locate(session, channel);
            if (channelp) {
              unsigned char * sig_name = ((void *)0);
              size_t sig_len = 0;
              if (ssh2_get_string(&buf, &sig_name, &sig_len))
                rc = ssh2_err(session, (-14), "signal name protocol error");
              if (sig_len > (4294967295U) - 1)
                rc = ssh2_err(session, (-14), "signal name out of bounds");
              else
                if (sig_len > 0) {
                  if (channelp->exit_signal)
                    (session)->free(channelp->exit_signal, &(session)->abstract);
                  channelp->exit_signal = (session)->alloc(sig_len + 1, &(session)->abstract);
                  if (channelp->exit_signal) {
                    memcpy(channelp->exit_signal, sig_name, sig_len);
                    channelp->exit_signal[sig_len] = '\x00';
                    do {
                    } while (0);
                  } else
                    rc = ssh2_err(session, (-6), "exit signal alloc error");
                } else
                  if (channelp->exit_signal)
                    do {
                      (session)->free(channelp->exit_signal, &(session)->abstract);
                      (channelp->exit_signal) = ((void *)0);
                    } while (0);
            }
          }
        if (want_reply) {
          unsigned char packet[5];
          ssh2_packet_add_jump_point4:
          session->packAdd_state = ssh2_NB_state_jump4;
          packet[0] = 100;
          memcpy(&packet[1], data + 1, 4);
          rc = ssh2_transport_send(session, packet, 5, ((void *)0), 0);
          if (rc == (-37))
            return rc;
        }
      }
    clean_exit:
    (session)->free(data, &(session)->abstract);
    session->packAdd_state = ssh2_NB_state_idle;
    return rc;
    case 97:
      if (datalen >= 5)
        channelp = ssh2_channel_locate(session, ssh2_ntohu32(data + 1));
    if (!channelp) {
      (session)->free(data, &(session)->abstract);
      session->packAdd_state = ssh2_NB_state_idle;
      return 0;
    }
    do {
    } while (0);
    channelp->remote.close = 1;
    channelp->remote.eof = 1;
    (session)->free(data, &(session)->abstract);
    session->packAdd_state = ssh2_NB_state_idle;
    return 0;
    case 90:
      if (datalen < 17)
        ;
      else
        if (datalen >= ((sizeof(("forwarded-tcpip"))) - 1 + 5) && ssh2_ntohu32(data + 1) == (sizeof(("forwarded-tcpip"))) - 1 && !memcmp(data + 5, "forwarded-tcpip", (sizeof(("forwarded-tcpip"))) - 1)) {
          memset(&session->packAdd_Qlstn_state, 0, (sizeof((session->packAdd_Qlstn_state))));
          ssh2_packet_add_jump_point2:
          session->packAdd_state = ssh2_NB_state_jump2;
          rc = packet_queue_listener(session, data, datalen, &session->packAdd_Qlstn_state);
        } else
          if (datalen >= ((sizeof(("x11"))) - 1 + 5) && ssh2_ntohu32(data + 1) == (sizeof(("x11"))) - 1 && !memcmp(data + 5, "x11", (sizeof(("x11"))) - 1)) {
            memset(&session->packAdd_x11open_state, 0, (sizeof((session->packAdd_x11open_state))));
            ssh2_packet_add_jump_point3:
            session->packAdd_state = ssh2_NB_state_jump3;
            rc = packet_x11_open(session, data, datalen, &session->packAdd_x11open_state);
          } else
            if (datalen >= ((sizeof(("auth-agent@openssh.com"))) - 1 + 5) && ssh2_ntohu32(data + 1) == (sizeof(("auth-agent@openssh.com"))) - 1 && !memcmp(data + 5, "auth-agent@openssh.com", (sizeof(("auth-agent@openssh.com"))) - 1)) {
              memset(&session->packAdd_authagent_state, 0, (sizeof((session->packAdd_authagent_state))));
              ssh2_packet_add_jump_authagent:
              session->packAdd_state = ssh2_NB_state_jumpauthagent;
              rc = packet_authagent_open(session, data, datalen, &session->packAdd_authagent_state);
            }
    if (rc == (-37))
      return rc;
    (session)->free(data, &(session)->abstract);
    session->packAdd_state = ssh2_NB_state_idle;
    return rc;
    case 93:
      if (datalen < 9)
        ;
      else {
        uint32_t bytestoadd = ssh2_ntohu32(data + 5);
        channelp = ssh2_channel_locate(session, ssh2_ntohu32(data + 1));
        if (channelp) {
          if (bytestoadd > (4294967295U) - channelp->local.window_size)
            rc = ssh2_err(session, (-14), "Window adjust out of bounds");
          else {
            channelp->local.window_size += bytestoadd;
            do {
            } while (0);
          }
        }
      }
    (session)->free(data, &(session)->abstract);
    session->packAdd_state = ssh2_NB_state_idle;
    return rc;
    default:
      break;
    }
    session->packAdd_state = ssh2_NB_state_sent;
  }
  if (session->packAdd_state == ssh2_NB_state_sent) {
    struct packet * packetp = (session)->alloc((sizeof(struct packet)), &(session)->abstract);
    if (!packetp) {
      do {
      } while (0);
      (session)->free(data, &(session)->abstract);
      session->packAdd_state = ssh2_NB_state_idle;
      return (-6);
    }
    packetp->data = data;
    packetp->data_len = datalen;
    packetp->data_head = data_head;
    ssh2_list_add(&session->packets, &packetp->node);
    session->packAdd_state = ssh2_NB_state_sent1;
  }
  if ((msg == 20 && !(session->state & 2)) || session->packAdd_state == ssh2_NB_state_sent2) {
    if (session->packAdd_state == ssh2_NB_state_sent1) {
      do {
      } while (0);
      session->packAdd_state = ssh2_NB_state_sent2;
    }
    session->readPack_state = ssh2_NB_state_idle;
    session->packet.total_num = 0;
    session->packAdd_state = ssh2_NB_state_idle;
    session->fullpacket_state = ssh2_NB_state_idle;
    memset(&session->startup_key_state, 0, (sizeof((session->startup_key_state))));
    rc = ssh2_kex_exchange(session, 1, &session->startup_key_state);
    if (rc == (-37))
      return rc;
  }
  session->packAdd_state = ssh2_NB_state_idle;
  return 0;
}

c_fn int ssh2_packet_ask(LIBSSH2_SESSION * session, unsigned char packet_type, unsigned char * * data, size_t * data_len, int match_ofs, const unsigned char * match_buf, size_t match_len) {
  struct packet * packet = ssh2_list_first(&session->packets);
  do {
  } while (0);
  while (packet) {
    if (packet->data[0] == packet_type && packet->data_len >= (match_ofs + match_len) && (!match_buf || !memcmp(packet->data + match_ofs, match_buf, match_len))) {
      *data = packet->data;
      *data_len = packet->data_len;
      ssh2_list_remove(&packet->node);
      (session)->free(packet, &(session)->abstract);
      return 0;
    } else
      if (session->kex_strict && (session->state & 1)) {
        libssh2_session_disconnect_ex((session), 11, ("strict KEX violation: unexpected packet type"), "");
        return ssh2_err(session, (-13), "strict KEX violation: unexpected packet type");
      }
    packet = ssh2_list_next(&packet->node);
  }
  return -1;
}

c_fn static int packet_askv(LIBSSH2_SESSION * session, const unsigned char * packet_types, unsigned char * * data, size_t * data_len, int match_ofs, const unsigned char * match_buf, size_t match_len) {
  size_t i;
  size_t packet_types_len = strlen((const char *)packet_types);
  for (i = 0; i < packet_types_len; i++) {
    if (ssh2_packet_ask(session, packet_types[i], data, data_len, match_ofs, match_buf, match_len) == 0)
      return 0;
  }
  return -1;
}

c_fn int ssh2_packet_require(LIBSSH2_SESSION * session, unsigned char packet_type, unsigned char * * data, size_t * data_len, int match_ofs, const unsigned char * match_buf, size_t match_len, struct packet_require_state * state) {
  if (state->start == 0) {
    if (ssh2_packet_ask(session, packet_type, data, data_len, match_ofs, match_buf, match_len) == 0)
      return 0;
    state->start = ssh2_now();
  }
  while (session->socket_state == 0) {
    int ret;
    session->fullpacket_required_type = packet_type;
    ret = ssh2_transport_read(session);
    session->fullpacket_required_type = 0;
    if (ret == (-37))
      return ret;
    else
      if (ret < 0) {
        state->start = 0;
        return ret;
      } else
        if (ret == packet_type) {
          ret = ssh2_packet_ask(session, packet_type, data, data_len, match_ofs, match_buf, match_len);
          state->start = 0;
          return ret;
        } else
          if (ret == 0) {
            libssh2_int64_t left = session->packet_read_timeout - (ssh2_now() - state->start);
            if (left <= 0) {
              state->start = 0;
              return (-9);
            }
            return -1;
          }
  }
  return (-13);
}

c_fn int ssh2_packet_burn(LIBSSH2_SESSION * session, ssh2_NB_states * state) {
  unsigned char * data;
  size_t data_len;
  unsigned char i;
  unsigned char all_packets[255];
  int ret;
  if (*state == ssh2_NB_state_idle) {
    for (i = 1; i < 255; i++)
      all_packets[i - 1] = i;
    all_packets[254] = 0;
    if (packet_askv(session, all_packets, &data, &data_len, 0, ((void *)0), 0) == 0) {
      i = data[0];
      (session)->free(data, &(session)->abstract);
      return i;
    }
    do {
    } while (0);
    *state = ssh2_NB_state_created;
  }
  while (session->socket_state == 0) {
    ret = ssh2_transport_read(session);
    if (ret == (-37))
      return ret;
    else
      if (ret < 0) {
        *state = ssh2_NB_state_idle;
        return ret;
      } else
        if (ret == 0)
          continue;
    if (ssh2_packet_ask(session, (unsigned char)ret, &data, &data_len, 0, ((void *)0), 0) == 0) {
      (session)->free(data, &(session)->abstract);
      *state = ssh2_NB_state_idle;
      return ret;
    }
  }
  return (-13);
}

c_fn int ssh2_packet_requirev(LIBSSH2_SESSION * session, const unsigned char * packet_types, unsigned char * * data, size_t * data_len, int match_ofs, const unsigned char * match_buf, size_t match_len, struct packet_requirev_state * state) {
  if (packet_askv(session, packet_types, data, data_len, match_ofs, match_buf, match_len) == 0) {
    state->start = 0;
    return 0;
  }
  if (state->start == 0)
    state->start = ssh2_now();
  while (session->socket_state != (-1)) {
    int ret = ssh2_transport_read(session);
    if (ret < 0 && ret != (-37)) {
      state->start = 0;
      return ret;
    }
    if (ret <= 0) {
      libssh2_int64_t left = session->packet_read_timeout - (ssh2_now() - state->start);
      if (left <= 0) {
        state->start = 0;
        return (-9);
      } else
        if (ret == (-37))
          return ret;
    }
    if (strchr((const char *)packet_types, ret)) {
      ret = packet_askv(session, packet_types, data, data_len, match_ofs, match_buf, match_len);
      state->start = 0;
      return ret;
    }
  }
  state->start = 0;
  return (-13);
}

c_tu_end sourceTU

end Libssh2.Packet
