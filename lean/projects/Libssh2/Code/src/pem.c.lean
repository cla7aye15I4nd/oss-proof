import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace Libssh2.Pem

open C99

c_tu_begin sourceTU "src/pem.c"


c_typedef unsigned long size_t;

c_typedef unsigned char __uint8_t;

c_typedef unsigned int __uint32_t;

c_typedef unsigned long __uint64_t;

c_typedef long __off_t;

c_typedef long __off64_t;

c_typedef long __time_t;

c_typedef long __ssize_t;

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

c_typedef __ssize_t ssize_t;

c_pp "extern int fclose(FILE *) __attribute__((nonnull(1)));"
c_proto extern int fclose(FILE * __stream);

c_pp "extern FILE * fopen(const char *restrict, const char *restrict) __attribute__((malloc));"
c_proto extern FILE * fopen(const char * __filename, const char * __modes);

c_pp "extern unsigned long fread(void *restrict, size_t, size_t, FILE *restrict) __attribute__((nonnull(4)));"
c_proto extern unsigned long fread(void * __ptr, size_t __size, size_t __n, FILE * __stream);

c_pp "extern int fseek(FILE *, long, int) __attribute__((nonnull(1)));"
c_proto extern int fseek(FILE * __stream, long __off, int __whence);

c_pp "extern long ftell(FILE *) __attribute__((nonnull(1)));"
c_proto extern long ftell(FILE * __stream);

c_pp "extern void * memcpy(void *restrict, const void *restrict, size_t) __attribute__((nothrow, nonnull(1, 2)));"
c_proto extern void * memcpy(void * __dest, const void * __src, size_t __n);

c_pp "extern int memcmp(const void *, const void *, size_t) __attribute__((nothrow, pure, nonnull(1, 2)));"
c_proto extern int memcmp(const void * __s1, const void * __s2, size_t __n);

c_pp "extern int strcmp(const char *, const char *) __attribute__((nothrow, pure, nonnull(1, 2)));"
c_proto extern int strcmp(const char * __s1, const char * __s2);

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

c_proto int ssh2_base64_decode(LIBSSH2_SESSION * session, char * * data, size_t * datalen, const char * src, size_t src_len);

c_proto void * ssh2_calloc(LIBSSH2_SESSION * session, size_t size);

c_proto struct string_buf * ssh2_string_buf_new(LIBSSH2_SESSION * session);

c_proto void ssh2_string_buf_free(LIBSSH2_SESSION * session, struct string_buf * buf);

c_proto int ssh2_get_u32(struct string_buf * buf, uint32_t * out);

c_proto int ssh2_get_chars(struct string_buf * buf, char * * outbuf, size_t * outlen);

c_proto int ssh2_get_string(struct string_buf * buf, unsigned char * * outbuf, size_t * outlen);

c_proto int ssh2_check_length(struct string_buf * buf, size_t requested_len);

c_fwd struct bignum_st;

c_typedef struct bignum_st BIGNUM;

c_fwd struct bignum_ctx;

c_typedef struct bignum_ctx BN_CTX;

c_fwd struct evp_cipher_st;

c_typedef struct evp_cipher_st EVP_CIPHER;

c_fwd struct evp_pkey_st;

c_typedef struct evp_pkey_st EVP_PKEY;

c_typedef enum { SSH2_EC_CURVE_NISTP256 = 415, SSH2_EC_CURVE_NISTP384 = 715, SSH2_EC_CURVE_NISTP521 = 716 } ssh2_curve_type;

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

c_proto const struct crypt_method * * ssh2_crypt_methods(void);

c_proto int ssh2_bcrypt_pbkdf(const char * pass, size_t passlen, const uint8_t * salt, size_t saltlen, uint8_t * key, size_t keylen, unsigned int rounds);

c_proto int ssh2_file_to_blob(LIBSSH2_SESSION * session, const char * filename, char * * blob, size_t * blob_len);

c_proto int ssh2_pem_parse(LIBSSH2_SESSION * session, const char * headerbegin, const char * headerend, const char * filename, const char * blob, size_t blob_len, const char * passphrase, unsigned char * * data, size_t * datalen, size_t * blob_offset);

c_proto int ssh2_openssh_pem_parse(LIBSSH2_SESSION * session, const char * filename, const char * blob, size_t blob_len, const char * passphrase, struct string_buf * * decrypted_buf);

c_proto int ssh2_pem_decode_sequence(unsigned char * * data, size_t * datalen);

c_proto int ssh2_pem_decode_integer(unsigned char * * data, size_t * datalen, unsigned char * * i, unsigned int * ilen);

c_proto int ssh2_pem_ecdsa_curve_type_from_name(const char * name, size_t name_len, ssh2_curve_type * out_curve);

c_fn static int pem_readline(char * line, size_t line_size, const char * blob, size_t blob_len, size_t * blob_offset) {
  size_t off;
  size_t len;
  off = *blob_offset;
  for (len = 0; off + len < blob_len && len < line_size - 1; len++) {
    if (blob[off + len] == '\x0a' || blob[off + len] == '\x0d')
      break;
  }
  if (len) {
    memcpy(line, blob + off, len);
    *blob_offset += len;
  }
  line[len] = '\x00';
  if (*blob_offset < blob_len && blob[*blob_offset] == '\x0d')
    *blob_offset += 1;
  if (*blob_offset < blob_len && blob[*blob_offset] == '\x0a')
    *blob_offset += 1;
  return *blob_offset > off ? 0 : -1;
}

c_fn static unsigned char pem_hex_decode(char digit) {
  return (unsigned char)((digit >= 'A') ? (10 + (digit - 'A')) : (digit - '0'));
}

c_fn int ssh2_file_to_blob(LIBSSH2_SESSION * session, const char * filename, char * * blob, size_t * blob_len) {
  int ret = -1;
  long file_size;
  char * filedata = ((void *)0);
  size_t filedata_len = 0;
  FILE * fp = ((void *)0);
  *blob = ((void *)0);
  *blob_len = 0;
  fp = fopen(filename, "rb");
  if (!fp) {
    ret = ssh2_err(session, (-16), "Unable to open file for PEM parsing");
    goto out;
  }
  if (fseek(fp, 0L, 2)) {
    ret = ssh2_err(session, (-16), "Bad seek to file end in PEM parsing");
    goto out;
  }
  file_size = ftell(fp);
  if (file_size < 0) {
    ret = ssh2_err(session, (-16), "Error determining size in PEM parsing");
    goto out;
  }
  if (file_size == 0) {
    ret = ssh2_err(session, (-16), "Zero-length file in PEM parsing");
    goto out;
  }
  if (file_size > (1024 * 1024)) {
    ret = ssh2_err(session, (-41), "Input too large in PEM parsing");
    goto out;
  }
  if (fseek(fp, 0L, 0)) {
    ret = ssh2_err(session, (-16), "Bad seek to 0 in PEM parsing");
    goto out;
  }
  filedata_len = (size_t)file_size;
  filedata = (session)->alloc(filedata_len + 1, &(session)->abstract);
  if (!filedata) {
    ret = ssh2_err(session, (-6), "Unable to allocate memory for PEM parsing");
    goto out;
  }
  if (fread(filedata, 1, filedata_len, fp) != filedata_len) {
    ret = ssh2_err(session, (-16), "Bad read in PEM parsing");
    goto out;
  }
  filedata[filedata_len] = '\x00';
  ret = 0;
  out:
  if (!ret) {
    *blob = filedata;
    *blob_len = filedata_len;
  } else
    ssh2_zero_free(session, filedata, filedata_len + 1);
  if (fp)
    fclose(fp);
  return ret;
}

c_fn int ssh2_pem_parse(LIBSSH2_SESSION * session, const char * headerbegin, const char * headerend, const char * filename, const char * blob, size_t blob_len, const char * passphrase, unsigned char * * data, size_t * datalen, size_t * blob_offset) {
  static const char crypt_annotation[23] = "Proc-Type: 4,ENCRYPTED";
  char line[128];
  unsigned char iv[128];
  char * b64data = ((void *)0);
  size_t b64datalen = 0;
  size_t off = 0;
  int ret = -1;
  const struct crypt_method * method = ((void *)0);
  char * filedata = ((void *)0);
  size_t filedata_len = 0;
  *data = ((void *)0);
  *datalen = 0;
  if (filename) {
    ret = ssh2_file_to_blob(session, filename, &filedata, &filedata_len);
    if (ret)
      goto out;
    blob = filedata;
    blob_len = filedata_len;
  }
  do {
    *line = '\x00';
    if (pem_readline(line, (sizeof((line))), blob, blob_len, &off))
      goto out;
  } while (strcmp(line, headerbegin));
  if (pem_readline(line, (sizeof((line))), blob, blob_len, &off))
    goto out;
  if (passphrase && strlen(line) == (sizeof((crypt_annotation))) - 1 && !memcmp(line, crypt_annotation, (sizeof((crypt_annotation))) - 1)) {
    const struct crypt_method * * all_methods;
    const struct crypt_method * cur_method;
    int i;
    if (pem_readline(line, (sizeof((line))), blob, blob_len, &off))
      goto out;
    all_methods = ssh2_crypt_methods();
    while ((cur_method = *all_methods++) != ((void *)0)) {
      if (*cur_method->pem_annotation && !memcmp(line, cur_method->pem_annotation, strlen(cur_method->pem_annotation))) {
        method = cur_method;
        memcpy(iv, line + strlen(method->pem_annotation) + 1, 2 * method->iv_len);
      }
    }
    if (!method) {
      ret = ssh2_err(session, (-51), "Unable to decrypt PEM, unsupported algorithm");
      goto out;
    }
    for (i = 0; i < method->iv_len; ++i) {
      iv[i] = (unsigned char)(pem_hex_decode(iv[2 * i]) << 4);
      iv[i] |= pem_hex_decode(iv[2 * i + 1]);
    }
    if (pem_readline(line, (sizeof((line))), blob, blob_len, &off))
      goto out;
  }
  do {
    if (*line) {
      char * tmp;
      size_t linelen;
      linelen = strlen(line);
      tmp = ((b64data) ? (session)->realloc(b64data, b64datalen + linelen, &(session)->abstract) : (session)->alloc(b64datalen + linelen, &(session)->abstract));
      if (!tmp) {
        ret = ssh2_err(session, (-6), "Unable to allocate memory for PEM parsing");
        goto out;
      }
      memcpy(tmp + b64datalen, line, linelen);
      b64data = tmp;
      b64datalen += linelen;
    }
    *line = '\x00';
    if (pem_readline(line, (sizeof((line))), blob, blob_len, &off))
      goto out;
  } while (strcmp(line, headerend));
  if (!b64data)
    goto out;
  if (ssh2_base64_decode(session, (char * *)data, datalen, b64data, b64datalen))
    goto out;
  if (!*datalen)
    goto out;
  if (method) {
    ret = ssh2_err(session, (-51), "Unable to decrypt PEM, MD5 not enabled");
    goto out;
  }
  ret = 0;
  out:
  if (ret && *data) {
    ssh2_zero_free(session, *data, *datalen);
    *data = ((void *)0);
    *datalen = 0;
  }
  ssh2_zero_free(session, filedata, filedata_len + 1);
  ssh2_zero_free(session, b64data, b64datalen);
  if (blob_offset)
    *blob_offset = off;
  return ret;
}

c_fn static int pem_parse_data_openssh(LIBSSH2_SESSION * session, const char * passphrase, const char * b64data, size_t b64datalen, struct string_buf * * decrypted_buf) {
  const struct crypt_method * method = ((void *)0);
  struct string_buf decoded;
  struct string_buf decrypted;
  struct string_buf kdf_buf;
  char * ciphername = ((void *)0);
  char * kdfname = ((void *)0);
  unsigned char * kdf = ((void *)0);
  unsigned char * buf = ((void *)0);
  unsigned char * salt = ((void *)0);
  uint32_t nkeys;
  uint32_t check1;
  uint32_t check2;
  uint32_t rounds = 0;
  unsigned char * key = ((void *)0);
  unsigned char * key_part = ((void *)0);
  unsigned char * iv_part = ((void *)0);
  char * f = ((void *)0);
  size_t f_len = 0;
  int ret = 0;
  int keylen = 0;
  int ivlen = 0;
  int total_len = 0;
  size_t ciphername_len = 0;
  size_t kdfname_len = 0;
  size_t kdf_len = 0;
  size_t tmp_len = 0;
  size_t salt_len = 0;
  if (decrypted_buf)
    *decrypted_buf = ((void *)0);
  if (ssh2_base64_decode(session, &f, &f_len, b64data, b64datalen)) {
    ret = -1;
    goto out;
  }
  decoded.data = (unsigned char *)f;
  decoded.dataptr = decoded.data;
  decoded.len = f_len;
  if (decoded.len < (sizeof(("openssh-key-v1")))) {
    ret = ssh2_err(session, (-14), "key too short");
    goto out;
  }
  if (memcmp(decoded.dataptr, "openssh-key-v1", (sizeof(("openssh-key-v1"))))) {
    ret = ssh2_err(session, (-14), "key auth magic mismatch");
    goto out;
  }
  decoded.dataptr += (sizeof(("openssh-key-v1")));
  if (ssh2_get_chars(&decoded, &ciphername, &ciphername_len) || ciphername_len == 0) {
    ret = ssh2_err(session, (-14), "ciphername is missing");
    goto out;
  }
  if (ssh2_get_chars(&decoded, &kdfname, &kdfname_len) || kdfname_len == 0) {
    ret = ssh2_err(session, (-14), "kdfname is missing");
    goto out;
  }
  if (ssh2_get_string(&decoded, &kdf, &kdf_len)) {
    ret = ssh2_err(session, (-14), "KDF is missing");
    goto out;
  } else {
    kdf_buf.data = kdf;
    kdf_buf.dataptr = kdf_buf.data;
    kdf_buf.len = kdf_len;
  }
  if ((!passphrase || strlen(passphrase) == 0) && !((ciphername) && (ciphername_len) == ((sizeof(("none"))) - 1) && !memcmp(ciphername, "none", (sizeof(("none"))) - 1))) {
    ret = (-48);
    goto out;
  }
  if (!((kdfname) && (kdfname_len) == ((sizeof(("none"))) - 1) && !memcmp(kdfname, "none", (sizeof(("none"))) - 1)) && !((kdfname) && (kdfname_len) == ((sizeof(("bcrypt"))) - 1) && !memcmp(kdfname, "bcrypt", (sizeof(("bcrypt"))) - 1))) {
    ret = ssh2_err(session, (-14), "unrecognized KDF algorithm");
    goto out;
  }
  if (((kdfname) && (kdfname_len) == ((sizeof(("none"))) - 1) && !memcmp(kdfname, "none", (sizeof(("none"))) - 1)) && !((ciphername) && (ciphername_len) == ((sizeof(("none"))) - 1) && !memcmp(ciphername, "none", (sizeof(("none"))) - 1))) {
    ret = ssh2_err(session, (-14), "invalid format");
    goto out;
  }
  if (ssh2_get_u32(&decoded, &nkeys) != 0 || nkeys != 1) {
    ret = ssh2_err(session, (-14), "Multiple keys are unsupported");
    goto out;
  }
  if (ssh2_get_string(&decoded, &buf, &tmp_len) || tmp_len == 0) {
    ret = ssh2_err(session, (-14), "Invalid private key; expect embedded public key");
    goto out;
  }
  if (ssh2_get_string(&decoded, &buf, &tmp_len) || tmp_len == 0) {
    ret = ssh2_err(session, (-14), "Private key data not found");
    goto out;
  }
  decrypted.data = decrypted.dataptr = buf;
  decrypted.len = tmp_len;
  if (ciphername && !((ciphername) && (ciphername_len) == ((sizeof(("none"))) - 1) && !memcmp(ciphername, "none", (sizeof(("none"))) - 1))) {
    const struct crypt_method * * all_methods;
    const struct crypt_method * cur_method;
    all_methods = ssh2_crypt_methods();
    while ((cur_method = *all_methods++) != ((void *)0)) {
      if (*cur_method->name) {
        size_t want_len = strlen(cur_method->name);
        if (ciphername_len == want_len && !memcmp(ciphername, cur_method->name, want_len))
          method = cur_method;
      }
    }
    if (!method) {
      ret = ssh2_err(session, (-14), "No supported cipher found");
      goto out;
    }
  }
  if (method) {
    int free_iv = 0;
    int free_secret = 0;
    int len_decrypted = 0;
    int blocksize;
    void * abstract = ((void *)0);
    keylen = method->secret_len;
    ivlen = method->iv_len;
    total_len = keylen + ivlen;
    key = ssh2_calloc(session, total_len);
    if (!key) {
      ret = ssh2_err(session, (-14), "Could not alloc key");
      goto out;
    }
    if (((kdfname) && (kdfname_len) == ((sizeof(("bcrypt"))) - 1) && !memcmp(kdfname, "bcrypt", (sizeof(("bcrypt"))) - 1)) && passphrase) {
      if (ssh2_get_string(&kdf_buf, &salt, &salt_len) || ssh2_get_u32(&kdf_buf, &rounds) != 0) {
        ret = ssh2_err(session, (-14), "KDF contains unexpected values");
        goto out;
      }
      if (rounds > (1 << 20)) {
        ret = ssh2_err(session, (-14), "Too many KDF rounds");
        goto out;
      }
      if (ssh2_bcrypt_pbkdf(passphrase, strlen(passphrase), salt, salt_len, key, keylen + ivlen, rounds) < 0) {
        ret = ssh2_err(session, (-12), "invalid format");
        goto out;
      }
    } else {
      ret = ssh2_err(session, (-48), "bcrypt-encrypted without passphrase");
      goto out;
    }
    blocksize = method->blocksize;
    key_part = ssh2_calloc(session, keylen);
    if (!key_part) {
      ret = ssh2_err(session, (-14), "Could not alloc key part");
      goto out;
    }
    if (ivlen) {
      iv_part = ssh2_calloc(session, ivlen);
      if (!iv_part) {
        ret = ssh2_err(session, (-14), "Could not alloc IV part");
        goto out;
      }
    }
    memcpy(key_part, key, keylen);
    if (iv_part)
      memcpy(iv_part, key + keylen, ivlen);
    if (method->init(session, method, iv_part, &free_iv, key_part, &free_secret, 0, 1, &abstract)) {
      ret = (-12);
      goto out;
    }
    if ((decrypted.len % blocksize) != 0) {
      method->dtor(session, &abstract);
      ret = (-12);
      goto out;
    }
    if (method->flags & 4) {
      if (!ssh2_check_length(&decoded, method->auth_len)) {
        ret = ssh2_err(session, (-14), "OpenSSH key full packet auth tag missing");
        method->dtor(session, &abstract);
        goto out;
      }
      if (method->crypt(session, 0, decrypted.data, decrypted.len, &abstract, 0)) {
        ret = ssh2_err(session, (-12), "OpenSSH key full packet decrypt failed");
        method->dtor(session, &abstract);
        goto out;
      }
    } else {
      while ((size_t)len_decrypted <= decrypted.len - blocksize) {
        if (method->crypt(session, 0, decrypted.data + len_decrypted, blocksize, &abstract, 0)) {
          ret = ssh2_err(session, (-12), "OpenSSH key decrypt failed");
          method->dtor(session, &abstract);
          goto out;
        }
        len_decrypted += blocksize;
      }
      if (!strcmp(method->name, "aes256-gcm@openssh.com") || !strcmp(method->name, "aes128-gcm@openssh.com")) {
        if (!ssh2_check_length(&decoded, 16)) {
          ret = ssh2_err(session, (-14), "GCM auth tag missing");
          method->dtor(session, &abstract);
          goto out;
        }
        if (method->crypt(session, 0, decoded.dataptr, 16, &abstract, 2)) {
          ret = ssh2_err(session, (-12), "GCM auth tag invalid");
          method->dtor(session, &abstract);
          goto out;
        }
        decoded.dataptr += 16;
      }
    }
    method->dtor(session, &abstract);
  }
  if (ssh2_get_u32(&decrypted, &check1) != 0 || ssh2_get_u32(&decrypted, &check2) != 0 || check1 != check2) {
    ssh2_err(session, (-14), "Private key unpack failed (correct password?)");
    ret = (-48);
    goto out;
  }
  if (decrypted_buf) {
    struct string_buf * out_buf = ssh2_string_buf_new(session);
    if (!out_buf) {
      ret = ssh2_err(session, (-6), "Unable to allocate memory for decrypted struct");
      goto out;
    }
    out_buf->data = ssh2_calloc(session, decrypted.len + 1);
    if (!out_buf->data) {
      ret = ssh2_err(session, (-6), "Unable to allocate memory for decrypted struct");
      ssh2_string_buf_free(session, out_buf);
      goto out;
    }
    memcpy(out_buf->data, decrypted.data, decrypted.len);
    out_buf->dataptr = out_buf->data + (decrypted.dataptr - decrypted.data);
    out_buf->len = decrypted.len;
    *decrypted_buf = out_buf;
  }
  out:
  ssh2_zero_free(session, key, total_len);
  ssh2_zero_free(session, key_part, keylen);
  ssh2_zero_free(session, iv_part, ivlen);
  ssh2_zero_free(session, f, f_len);
  return ret;
}

c_fn int ssh2_openssh_pem_parse(LIBSSH2_SESSION * session, const char * filename, const char * blob, size_t blob_len, const char * passphrase, struct string_buf * * decrypted_buf) {
  char line[128];
  char * b64data = ((void *)0);
  size_t b64datalen = 0;
  size_t off = 0;
  char * filedata = ((void *)0);
  size_t filedata_len = 0;
  int ret;
  if (decrypted_buf)
    *decrypted_buf = ((void *)0);
  if (!filename && (!blob || !blob_len))
    return ssh2_err(session, (-14), "Error parsing PEM: filename/blob missing");
  if (filename) {
    ret = ssh2_file_to_blob(session, filename, &filedata, &filedata_len);
    if (ret)
      goto out;
    blob = filedata;
    blob_len = filedata_len;
  }
  do {
    *line = '\x00';
    if (off >= blob_len) {
      ret = ssh2_err(session, (-14), "Error parsing PEM: OpenSSH header not found");
      goto out;
    }
    if (pem_readline(line, (sizeof((line))), blob, blob_len, &off)) {
      ret = -1;
      goto out;
    }
  } while (strcmp(line, "-----BEGIN OPENSSH PRIVATE KEY-----"));
  *line = '\x00';
  do {
    if (*line) {
      char * tmp;
      size_t linelen;
      linelen = strlen(line);
      tmp = ((b64data) ? (session)->realloc(b64data, b64datalen + linelen, &(session)->abstract) : (session)->alloc(b64datalen + linelen, &(session)->abstract));
      if (!tmp) {
        ret = ssh2_err(session, (-6), "Unable to allocate memory for PEM parsing");
        goto out;
      }
      memcpy(tmp + b64datalen, line, linelen);
      b64data = tmp;
      b64datalen += linelen;
    }
    *line = '\x00';
    if (off >= blob_len) {
      ret = ssh2_err(session, (-14), "Error parsing PEM: offset out of bounds");
      goto out;
    }
    if (pem_readline(line, (sizeof((line))), blob, blob_len, &off)) {
      ret = -1;
      goto out;
    }
  } while (strcmp(line, "-----END OPENSSH PRIVATE KEY-----"));
  if (!b64data) {
    ret = ssh2_err(session, (-14), "Error parsing PEM: base 64 data missing");
    goto out;
  }
  ret = pem_parse_data_openssh(session, passphrase, b64data, b64datalen, decrypted_buf);
  out:
  ssh2_zero_free(session, filedata, filedata_len + 1);
  ssh2_zero_free(session, b64data, b64datalen);
  return ret;
}

c_fn static int pem_read_asn1_length(const unsigned char * data, size_t datalen, size_t * len) {
  unsigned int lenlen;
  int nextpos;
  if (datalen < 1)
    return -1;
  *len = data[0];
  if (*len >= 128) {
    lenlen = *len & 127;
    if (lenlen == 0 || lenlen > 2 || 1 + lenlen > datalen)
      return -1;
    *len = data[1];
    if (lenlen > 1) {
      *len <<= 8;
      if (2 + lenlen > datalen)
        return -1;
      *len |= data[2];
    }
  } else
    lenlen = 0;
  nextpos = 1 + lenlen;
  if (lenlen > 2 || 1 + lenlen + *len > datalen)
    return -1;
  return nextpos;
}

c_fn int ssh2_pem_decode_sequence(unsigned char * * data, size_t * datalen) {
  size_t len;
  int lenlen;
  if (*datalen < 1)
    return -1;
  if ((*data)[0] != '0')
    return -1;
  (*data)++;
  (*datalen).-;
  lenlen = pem_read_asn1_length(*data, *datalen, &len);
  if (lenlen < 0 || lenlen + len != *datalen)
    return -1;
  *data += lenlen;
  *datalen -= lenlen;
  return 0;
}

c_fn int ssh2_pem_decode_integer(unsigned char * * data, size_t * datalen, unsigned char * * i, unsigned int * ilen) {
  size_t len;
  int lenlen;
  if (*datalen < 1)
    return -1;
  if ((*data)[0] != '\x02')
    return -1;
  (*data)++;
  (*datalen).-;
  lenlen = pem_read_asn1_length(*data, *datalen, &len);
  if (lenlen < 0 || lenlen + len > *datalen)
    return -1;
  *data += lenlen;
  *datalen -= lenlen;
  *i = *data;
  *ilen = (unsigned int)len;
  *data += len;
  *datalen -= len;
  return 0;
}

c_fn int ssh2_pem_ecdsa_curve_type_from_name(const char * name, size_t name_len, ssh2_curve_type * out_curve) {
  ssh2_curve_type curve;
  if (((name) && (name_len) == ((sizeof(("ecdsa-sha2-nistp256"))) - 1) && !memcmp(name, "ecdsa-sha2-nistp256", (sizeof(("ecdsa-sha2-nistp256"))) - 1)))
    curve = SSH2_EC_CURVE_NISTP256;
  else
    if (((name) && (name_len) == ((sizeof(("ecdsa-sha2-nistp384"))) - 1) && !memcmp(name, "ecdsa-sha2-nistp384", (sizeof(("ecdsa-sha2-nistp384"))) - 1)))
      curve = SSH2_EC_CURVE_NISTP384;
    else
      if (((name) && (name_len) == ((sizeof(("ecdsa-sha2-nistp521"))) - 1) && !memcmp(name, "ecdsa-sha2-nistp521", (sizeof(("ecdsa-sha2-nistp521"))) - 1)))
        curve = SSH2_EC_CURVE_NISTP521;
      else
        return -1;
  if (out_curve)
    *out_curve = curve;
  return 0;
}

c_tu_end sourceTU

end Libssh2.Pem
