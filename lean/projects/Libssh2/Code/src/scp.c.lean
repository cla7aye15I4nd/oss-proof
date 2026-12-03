import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace Libssh2.Scp

open C99

c_tu_begin sourceTU "src/scp.c"


c_typedef unsigned long size_t;

c_typedef unsigned long uintptr_t;

c_typedef unsigned char __uint8_t;

c_typedef unsigned int __uint32_t;

c_typedef unsigned long __dev_t;

c_typedef unsigned int __uid_t;

c_typedef unsigned int __gid_t;

c_typedef unsigned long __ino_t;

c_typedef unsigned int __mode_t;

c_typedef unsigned long __nlink_t;

c_typedef long __off_t;

c_typedef long __time_t;

c_typedef long __blksize_t;

c_typedef long __blkcnt_t;

c_typedef long __ssize_t;

c_typedef long __syscall_slong_t;

c_typedef __off_t off_t;

c_typedef __ssize_t ssize_t;

c_pp "extern int snprintf(char *restrict, size_t, const char *restrict, ...) __attribute__((nothrow));"
c_proto extern int snprintf(char * __s, size_t __maxlen, const char * __format, ...);

c_pp "extern void * memcpy(void *restrict, const void *restrict, size_t) __attribute__((nothrow, nonnull(1, 2)));"
c_proto extern void * memcpy(void * __dest, const void * __src, size_t __n);

c_pp "extern void * memset(void *, int, size_t) __attribute__((nothrow, nonnull(1)));"
c_proto extern void * memset(void * __s, int __c, size_t __n);

c_pp "extern char * strchr(const char *, int) __attribute__((nothrow, pure, nonnull(1)));"
c_proto extern char * strchr(const char * __s, int __c);

c_pp "extern char * strrchr(const char *, int) __attribute__((nothrow, pure, nonnull(1)));"
c_proto extern char * strrchr(const char * __s, int __c);

c_pp "extern unsigned long strlen(const char *) __attribute__((nothrow, pure, nonnull(1)));"
c_proto extern unsigned long strlen(const char * __s);

c_typedef __time_t time_t;

c_struct timespec {
  __time_t tv_sec;
  __syscall_slong_t tv_nsec;
};

c_struct iovec {
  void * iov_base;
  size_t iov_len;
};

c_typedef __uint8_t uint8_t;

c_typedef __uint32_t uint32_t;

c_struct stat {
  __dev_t st_dev;
  __ino_t st_ino;
  __nlink_t st_nlink;
  __mode_t st_mode;
  __uid_t st_uid;
  __gid_t st_gid;
  int __pad0;
  __dev_t st_rdev;
  __off_t st_size;
  __blksize_t st_blksize;
  __blkcnt_t st_blocks;
  struct timespec st_atim;
  struct timespec st_mtim;
  struct timespec st_ctim;
  __syscall_slong_t __glibc_reserved[3];
};

c_typedef long long libssh2_int64_t;

c_typedef int libssh2_socket_t;

c_typedef struct stat libssh2_struct_stat;

c_typedef off_t libssh2_struct_stat_size;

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

c_proto int libssh2_channel_eof(LIBSSH2_CHANNEL * channel);

c_proto int libssh2_channel_free(LIBSSH2_CHANNEL * channel);

c_proto LIBSSH2_CHANNEL * libssh2_scp_recv(LIBSSH2_SESSION * session, const char * path, struct stat * sb);

c_proto LIBSSH2_CHANNEL * libssh2_scp_recv2(LIBSSH2_SESSION * session, const char * path, libssh2_struct_stat * sb);

c_proto LIBSSH2_CHANNEL * libssh2_scp_send_ex(LIBSSH2_SESSION * session, const char * path, int mode, size_t size, long mtime, long atime);

c_proto LIBSSH2_CHANNEL * libssh2_scp_send64(LIBSSH2_SESSION * session, const char * path, int mode, libssh2_int64_t size, time_t mtime, time_t atime);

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

c_proto int ssh2_str_number(const char * * linep, libssh2_int64_t * nump, libssh2_int64_t max, int base);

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
c_proto int ssh2_scp_parse_c_fields(const char * buf, size_t len, long * mode_out, libssh2_int64_t * size_out);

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

c_proto ssize_t ssh2_channel_write(LIBSSH2_CHANNEL * channel, int stream_id, const unsigned char * buf, size_t buflen);

c_proto LIBSSH2_CHANNEL * ssh2_channel_open(LIBSSH2_SESSION * session, const char * channel_type, uint32_t channel_type_len, uint32_t window_size, uint32_t packet_size, const unsigned char * message, size_t message_len);

c_proto int ssh2_channel_process_startup(LIBSSH2_CHANNEL * channel, const char * request, size_t request_len, const char * message, size_t message_len);

c_proto ssize_t ssh2_channel_read(LIBSSH2_CHANNEL * channel, int stream_id, char * buf, size_t buflen);

c_proto size_t ssh2_channel_packet_data_len(LIBSSH2_CHANNEL * channel, int stream_id);

c_proto int ssh2_wait_socket(LIBSSH2_SESSION * session, libssh2_int64_t start_time);

c_fn int ssh2_scp_parse_c_fields(const char * buf, size_t len, long * mode_out, libssh2_int64_t * size_out) {
  size_t i;
  size_t mode_start;
  size_t mode_len;
  size_t size_start;
  size_t size_len;
  char tmp[32];
  const char * end = ((void *)0);
  libssh2_int64_t num;
  if (!buf || len < 1 || buf[0] != 'C')
    return (-1);
  i = 1;
  mode_start = i;
  while (i < len && buf[i] >= '0' && buf[i] <= '7')
    i++;
  mode_len = i - mode_start;
  if (!mode_len)
    return (i >= len) ? 1 : (-1);
  if (i >= len)
    return 1;
  if (buf[i] != ' ')
    return (-1);
  i++;
  size_start = i;
  while (i < len && buf[i] >= '0' && buf[i] <= '9')
    i++;
  size_len = i - size_start;
  if (!size_len)
    return (i >= len) ? 1 : (-1);
  if (i >= len)
    return 1;
  if (buf[i] != ' ' && buf[i] != '\x0d' && buf[i] != '\x0a')
    return (-1);
  if (mode_len >= (sizeof((tmp))) || size_len >= (sizeof((tmp))))
    return (-1);
  memcpy(tmp, buf + mode_start, mode_len);
  tmp[mode_len] = '\x00';
  end = tmp;
  if (ssh2_str_number(&end, &num, 9223372036854775807L, 8) || *end)
    return (-1);
  *mode_out = (long)num;
  memcpy(tmp, buf + size_start, size_len);
  tmp[size_len] = '\x00';
  end = tmp;
  if (ssh2_str_number(&end, size_out, (9223372036854775807L), 10) || *end)
    return (-1);
  return 0;
}

c_enum { UQSTRING, SQSTRING, QSTRING };

c_fn static size_t scp_shell_quotearg(const char * path, char * buf, size_t bufsize) {
  const char * src;
  char * dst;
  char * endp;
  unsigned int state = UQSTRING;
  endp = &buf[bufsize];
  src = path;
  dst = buf;
  while (*src && dst < endp - 1) {
    switch (*src) {
    case '\x27':
      switch (state) {
      case UQSTRING:
        if (dst + 1 >= endp)
          return 0;
      *dst++ = '"';
      break;
      case QSTRING:
        break;
      case SQSTRING:
        if (dst + 2 >= endp)
          return 0;
      *dst++ = '\x27';
      *dst++ = '"';
      break;
      default:
        break;
      }
    state = QSTRING;
    break;
    case '!':
      switch (state) {
      case UQSTRING:
        if (dst + 1 >= endp)
          return 0;
      *dst++ = '\x5c';
      break;
      case QSTRING:
        if (dst + 2 >= endp)
          return 0;
      *dst++ = '"';
      *dst++ = '\x5c';
      break;
      case SQSTRING:
        if (dst + 2 >= endp)
          return 0;
      *dst++ = '\x27';
      *dst++ = '\x5c';
      break;
      default:
        break;
      }
    state = UQSTRING;
    break;
    default:
      switch (state) {
      case UQSTRING:
        if (dst + 1 >= endp)
          return 0;
      *dst++ = '\x27';
      break;
      case QSTRING:
        if (dst + 2 >= endp)
          return 0;
      *dst++ = '"';
      *dst++ = '\x27';
      break;
      case SQSTRING:
        break;
      default:
        break;
      }
    state = SQSTRING;
    break;
    }
    if (dst + 1 >= endp)
      return 0;
    *dst++ = *src++;
  }
  switch (state) {
  case UQSTRING:
    break;
  case QSTRING:
    if (dst + 1 >= endp)
      return 0;
  *dst++ = '"';
  break;
  case SQSTRING:
    if (dst + 1 >= endp)
      return 0;
  *dst++ = '\x27';
  break;
  default:
    break;
  }
  if (dst + 1 >= endp)
    return 0;
  *dst = '\x00';
  return dst - buf;
}

c_fn static LIBSSH2_CHANNEL * scp_recv(LIBSSH2_SESSION * session, const char * path, libssh2_struct_stat * sb) {
  size_t cmd_len;
  int rc;
  int tmp_err_code;
  const char * tmp_err_msg;
  int tmp_err_flags;
  if (!path) {
    ssh2_err(session, (-34), "Path argument can not be null");
    return ((void *)0);
  }
  if (session->scpRecv_state == ssh2_NB_state_idle) {
    session->scpRecv_mode = 0;
    session->scpRecv_size = 0;
    session->scpRecv_mtime = 0;
    session->scpRecv_atime = 0;
    session->scpRecv_command_len = (3 * strlen(path) + 2) + (sizeof(("scp -f "))) + (sb ? 1 : 0);
    session->scpRecv_command = (session)->alloc(session->scpRecv_command_len, &(session)->abstract);
    if (!session->scpRecv_command) {
      ssh2_err(session, (-6), "Unable to allocate a command buffer for SCP session");
      return ((void *)0);
    }
    snprintf(session->scpRecv_command, session->scpRecv_command_len, "scp -%sf ", sb ? "p" : "");
    cmd_len = strlen(session->scpRecv_command);
    if (!session->flag.quote_paths) {
      size_t path_len;
      path_len = strlen(path);
      memcpy(&session->scpRecv_command[cmd_len], path, path_len);
      cmd_len += path_len;
    } else
      cmd_len += scp_shell_quotearg(path, &session->scpRecv_command[cmd_len], session->scpRecv_command_len - cmd_len);
    session->scpRecv_command_len = cmd_len;
    do {
    } while (0);
    session->scpRecv_state = ssh2_NB_state_created;
  }
  if (session->scpRecv_state == ssh2_NB_state_created) {
    session->scpRecv_channel = ssh2_channel_open(session, "session", (sizeof(("session"))) - 1, (2 * 1024 * 1024), 32768, ((void *)0), 0);
    if (!session->scpRecv_channel) {
      if (libssh2_session_last_errno(session) != (-37)) {
        do {
          (session)->free(session->scpRecv_command, &(session)->abstract);
          (session->scpRecv_command) = ((void *)0);
        } while (0);
        session->scpRecv_state = ssh2_NB_state_idle;
      } else
        ssh2_err(session, (-37), "Would block starting up channel");
      return ((void *)0);
    }
    session->scpRecv_state = ssh2_NB_state_sent;
  }
  if (session->scpRecv_state == ssh2_NB_state_sent) {
    rc = ssh2_channel_process_startup(session->scpRecv_channel, "exec", (sizeof(("exec"))) - 1, session->scpRecv_command, session->scpRecv_command_len);
    if (rc == (-37)) {
      ssh2_err(session, (-37), "Would block requesting SCP startup");
      return ((void *)0);
    } else
      if (rc) {
        do {
          (session)->free(session->scpRecv_command, &(session)->abstract);
          (session->scpRecv_command) = ((void *)0);
        } while (0);
        goto scp_recv_error;
      }
    do {
      (session)->free(session->scpRecv_command, &(session)->abstract);
      (session->scpRecv_command) = ((void *)0);
    } while (0);
    do {
    } while (0);
    session->scpRecv_response[0] = '\x00';
    session->scpRecv_state = ssh2_NB_state_sent1;
  }
  if (session->scpRecv_state == ssh2_NB_state_sent1) {
    rc = (int)ssh2_channel_write(session->scpRecv_channel, 0, session->scpRecv_response, 1);
    if (rc == (-37)) {
      ssh2_err(session, (-37), "Would block sending initial wakeup");
      return ((void *)0);
    } else
      if (rc != 1)
        goto scp_recv_error;
    session->scpRecv_response_len = 0;
    session->scpRecv_state = ssh2_NB_state_sent2;
  }
  if (session->scpRecv_state == ssh2_NB_state_sent2 || session->scpRecv_state == ssh2_NB_state_sent3) {
    while (sb && session->scpRecv_response_len < 256) {
      unsigned char * s;
      unsigned char * p;
      if (session->scpRecv_state == ssh2_NB_state_sent2) {
        const char * end;
        libssh2_int64_t num;
        rc = (int)ssh2_channel_read(session->scpRecv_channel, 0, (char *)session->scpRecv_response + session->scpRecv_response_len, 1);
        if (rc == (-37)) {
          ssh2_err(session, (-37), "Would block waiting for SCP response");
          return ((void *)0);
        } else
          if (rc < 0) {
            ssh2_err(session, rc, "Failed reading SCP response");
            goto scp_recv_error;
          } else
            if (rc == 0)
              goto scp_recv_empty_channel;
        session->scpRecv_response_len++;
        if (session->scpRecv_response[0] != 'T') {
          size_t err_len;
          char * err_msg;
          err_len = ssh2_channel_packet_data_len(session->scpRecv_channel, 0);
          err_msg = (session)->alloc(err_len + 1, &(session)->abstract);
          if (!err_msg) {
            ssh2_err(session, (-6), "Failed to get memory ");
            goto scp_recv_error;
          }
          rc = (int)ssh2_channel_read(session->scpRecv_channel, 0, err_msg, err_len);
          if (rc > 0) {
            err_msg[rc] = '\x00';
            do {
            } while (0);
          }
          (session)->free(err_msg, &(session)->abstract);
          ssh2_err(session, (-28), "Failed to recv file");
          goto scp_recv_error;
        }
        if (session->scpRecv_response_len > 1 && (session->scpRecv_response[session->scpRecv_response_len - 1] < '0' || session->scpRecv_response[session->scpRecv_response_len - 1] > '9') && session->scpRecv_response[session->scpRecv_response_len - 1] != ' ' && session->scpRecv_response[session->scpRecv_response_len - 1] != '\x0d' && session->scpRecv_response[session->scpRecv_response_len - 1] != '\x0a') {
          ssh2_err(session, (-28), "Invalid data in SCP response");
          goto scp_recv_error;
        }
        if (session->scpRecv_response_len < 9 || session->scpRecv_response[session->scpRecv_response_len - 1] != '\x0a') {
          if (session->scpRecv_response_len == 256) {
            ssh2_err(session, (-28), "Unterminated response from SCP server");
            goto scp_recv_error;
          }
          continue;
        }
        while ((session->scpRecv_response[session->scpRecv_response_len - 1] == '\x0d') || (session->scpRecv_response[session->scpRecv_response_len - 1] == '\x0a'))
          session->scpRecv_response_len.-;
        session->scpRecv_response[session->scpRecv_response_len] = '\x00';
        if (session->scpRecv_response_len < 8) {
          ssh2_err(session, (-28), "Invalid response from SCP server, too short");
          goto scp_recv_error;
        }
        s = session->scpRecv_response + 1;
        p = (unsigned char *)strchr((char *)s, ' ');
        if (!p || (p - s) <= 0) {
          ssh2_err(session, (-28), "Invalid response from SCP server, malformed mtime");
          goto scp_recv_error;
        }
        *(p++) = '\x00';
        end = (const char *)s;
        (void)ssh2_str_number(&end, &num, (9223372036854775807L), 10);
        session->scpRecv_mtime = (time_t)num;
        s = (unsigned char *)strchr((char *)p, ' ');
        if (!s || (s - p) <= 0) {
          ssh2_err(session, (-28), "Invalid response from SCP server, malformed mtime.usec");
          goto scp_recv_error;
        }
        s++;
        p = (unsigned char *)strchr((char *)s, ' ');
        if (!p || (p - s) <= 0) {
          ssh2_err(session, (-28), "Invalid response from SCP server, too short or malformed");
          goto scp_recv_error;
        }
        *p = '\x00';
        end = (const char *)s;
        (void)ssh2_str_number(&end, &num, (9223372036854775807L), 10);
        session->scpRecv_atime = (time_t)num;
        session->scpRecv_response[0] = '\x00';
        session->scpRecv_state = ssh2_NB_state_sent3;
      }
      if (session->scpRecv_state == ssh2_NB_state_sent3) {
        rc = (int)ssh2_channel_write(session->scpRecv_channel, 0, session->scpRecv_response, 1);
        if (rc == (-37)) {
          ssh2_err(session, (-37), "Would block waiting to send SCP ACK");
          return ((void *)0);
        } else
          if (rc != 1)
            goto scp_recv_error;
        do {
        } while (0);
        break;
      }
    }
    session->scpRecv_state = ssh2_NB_state_sent4;
  }
  if (session->scpRecv_state == ssh2_NB_state_sent4) {
    session->scpRecv_response_len = 0;
    session->scpRecv_state = ssh2_NB_state_sent5;
  }
  if (session->scpRecv_state == ssh2_NB_state_sent5) {
    while (session->scpRecv_response_len < 256) {
      unsigned char last;
      rc = (int)ssh2_channel_read(session->scpRecv_channel, 0, (char *)session->scpRecv_response + session->scpRecv_response_len, 1);
      if (rc == (-37)) {
        ssh2_err(session, (-37), "Would block waiting for SCP response");
        return ((void *)0);
      } else
        if (rc < 0) {
          ssh2_err(session, rc, "Failed reading SCP response");
          goto scp_recv_error;
        } else
          if (rc == 0)
            goto scp_recv_empty_channel;
      session->scpRecv_response_len++;
      last = session->scpRecv_response[session->scpRecv_response_len - 1];
      if (session->scpRecv_response[0] != 'C') {
        ssh2_err(session, (-28), "Invalid response from SCP server");
        goto scp_recv_error;
      }
      if (session->scpRecv_response_len > 1 && last != '\x0d' && last != '\x0a' && last < 32) {
        ssh2_err(session, (-28), "Invalid data in SCP response");
        goto scp_recv_error;
      }
      if (last == '\x0a') {
        long mode = 0;
        libssh2_int64_t size = 0;
        int prc;
        prc = ssh2_scp_parse_c_fields((const char *)session->scpRecv_response, session->scpRecv_response_len, &mode, &size);
        if (prc != 0) {
          ssh2_err(session, (-28), "Invalid response from SCP server");
          goto scp_recv_error;
        }
        session->scpRecv_mode = mode;
        session->scpRecv_size = size;
        session->scpRecv_response[0] = '\x00';
        session->scpRecv_state = ssh2_NB_state_sent6;
        break;
      }
      if (session->scpRecv_response_len == 256) {
        long mode = 0;
        libssh2_int64_t size = 0;
        int prc;
        prc = ssh2_scp_parse_c_fields((const char *)session->scpRecv_response, session->scpRecv_response_len, &mode, &size);
        if (prc == 0) {
          session->scpRecv_mode = mode;
          session->scpRecv_size = size;
          session->scpRecv_response_len = 0;
          session->scpRecv_state = ssh2_NB_state_jump1;
          break;
        }
        if (prc == (-1))
          ssh2_err(session, (-28), "Invalid response from SCP server");
        else
          ssh2_err(session, (-28), "Unterminated response from SCP server");
        goto scp_recv_error;
      }
    }
  }
  if (session->scpRecv_state == ssh2_NB_state_jump1) {
    for (; ; ) {
      unsigned char discard;
      rc = (int)ssh2_channel_read(session->scpRecv_channel, 0, (char *)&discard, 1);
      if (rc == (-37)) {
        ssh2_err(session, (-37), "Would block draining SCP response name");
        return ((void *)0);
      } else
        if (rc < 0) {
          ssh2_err(session, rc, "Failed draining SCP response");
          goto scp_recv_error;
        } else
          if (rc == 0)
            goto scp_recv_empty_channel;
      if (discard == '\x0a') {
        session->scpRecv_response[0] = '\x00';
        session->scpRecv_state = ssh2_NB_state_sent6;
        break;
      }
      if (discard == '\x0d')
        continue;
      if (discard < 32) {
        ssh2_err(session, (-28), "Invalid data in SCP response");
        goto scp_recv_error;
      }
      session->scpRecv_response_len++;
      if (session->scpRecv_response_len > (64 * 1024)) {
        ssh2_err(session, (-28), "SCP response name too long");
        goto scp_recv_error;
      }
    }
  }
  if (session->scpRecv_state == ssh2_NB_state_sent6) {
    rc = (int)ssh2_channel_write(session->scpRecv_channel, 0, session->scpRecv_response, 1);
    if (rc == (-37)) {
      ssh2_err(session, (-37), "Would block sending SCP ACK");
      return ((void *)0);
    } else
      if (rc != 1)
        goto scp_recv_error;
    do {
    } while (0);
    session->scpRecv_state = ssh2_NB_state_sent7;
  }
  if (sb) {
    memset(sb, 0, (sizeof(libssh2_struct_stat)));
    sb->st_mtim.tv_sec = session->scpRecv_mtime;
    sb->st_atim.tv_sec = session->scpRecv_atime;
    sb->st_size = (libssh2_struct_stat_size)session->scpRecv_size;
    sb->st_mode = (unsigned short)session->scpRecv_mode;
  }
  session->scpRecv_state = ssh2_NB_state_idle;
  return session->scpRecv_channel;
  scp_recv_empty_channel:
  if (libssh2_channel_eof(session->scpRecv_channel))
    ssh2_err(session, (-28), "Unexpected channel close");
  else {
    session->scpRecv_state = ssh2_NB_state_idle;
    return session->scpRecv_channel;
  }
  scp_recv_error:
  tmp_err_code = session->err_code;
  tmp_err_msg = session->err_msg;
  tmp_err_flags = session->err_flags;
  session->err_msg = ((void *)0);
  session->err_flags = 0;
  while (libssh2_channel_free(session->scpRecv_channel) == (-37))
    ;
  if (session->err_msg && ((session->err_flags & 1) != 0))
    (session)->free(((void *)(uintptr_t)(const void *)(session->err_msg)), &(session)->abstract);
  session->err_code = tmp_err_code;
  session->err_msg = tmp_err_msg;
  session->err_flags = tmp_err_flags;
  session->scpRecv_channel = ((void *)0);
  session->scpRecv_state = ssh2_NB_state_idle;
  return ((void *)0);
}

c_fn LIBSSH2_CHANNEL * libssh2_scp_recv(LIBSSH2_SESSION * session, const char * path, struct stat * sb) {
  LIBSSH2_CHANNEL * ptr;
  libssh2_struct_stat sb_intl;
  libssh2_struct_stat * sb_ptr;
  memset(&sb_intl, 0, (sizeof((sb_intl))));
  sb_ptr = sb ? &sb_intl : ((void *)0);
  do {
    libssh2_int64_t entry_time = ssh2_now();
    int rc;
    do {
      (ptr) = (scp_recv(session, path, sb_ptr));
      if (!(session) || !(session)->api_block_mode || (ptr) || libssh2_session_last_errno(session) != (-37))
        break;
      (rc) = ssh2_wait_socket(session, entry_time);
    } while (!(rc));
  } while (0);
  if (sb) {
    memset(sb, 0, (sizeof(struct stat)));
    sb->st_mtim.tv_sec = sb_intl.st_mtim.tv_sec;
    sb->st_atim.tv_sec = sb_intl.st_atim.tv_sec;
    sb->st_size = (off_t)sb_intl.st_size;
    sb->st_mode = sb_intl.st_mode;
  }
  return ptr;
}

c_fn LIBSSH2_CHANNEL * libssh2_scp_recv2(LIBSSH2_SESSION * session, const char * path, libssh2_struct_stat * sb) {
  LIBSSH2_CHANNEL * ptr;
  do {
    libssh2_int64_t entry_time = ssh2_now();
    int rc;
    do {
      (ptr) = (scp_recv(session, path, sb));
      if (!(session) || !(session)->api_block_mode || (ptr) || libssh2_session_last_errno(session) != (-37))
        break;
      (rc) = ssh2_wait_socket(session, entry_time);
    } while (!(rc));
  } while (0);
  return ptr;
}

c_fn static LIBSSH2_CHANNEL * scp_send(LIBSSH2_SESSION * session, const char * path, int mode, libssh2_int64_t size, time_t mtime, time_t atime) {
  size_t cmd_len;
  int rc;
  int tmp_err_code;
  const char * tmp_err_msg;
  int tmp_err_flags;
  if (!path) {
    ssh2_err(session, (-34), "Path argument can not be null");
    return ((void *)0);
  }
  if (session->scpSend_state == ssh2_NB_state_idle) {
    session->scpSend_command_len = (3 * strlen(path) + 2) + (sizeof(("scp -t "))) + ((mtime || atime) ? 1 : 0);
    session->scpSend_command = (session)->alloc(session->scpSend_command_len, &(session)->abstract);
    if (!session->scpSend_command) {
      ssh2_err(session, (-6), "Unable to allocate a command buffer for SCP session");
      return ((void *)0);
    }
    snprintf(session->scpSend_command, session->scpSend_command_len, "scp -%st ", (mtime || atime) ? "p" : "");
    cmd_len = strlen(session->scpSend_command);
    if (!session->flag.quote_paths) {
      size_t path_len;
      path_len = strlen(path);
      memcpy(&session->scpSend_command[cmd_len], path, path_len);
      cmd_len += path_len;
    } else
      cmd_len += scp_shell_quotearg(path, &session->scpSend_command[cmd_len], session->scpSend_command_len - cmd_len);
    session->scpSend_command_len = cmd_len;
    do {
    } while (0);
    session->scpSend_state = ssh2_NB_state_created;
  }
  if (session->scpSend_state == ssh2_NB_state_created) {
    session->scpSend_channel = ssh2_channel_open(session, "session", (sizeof(("session"))) - 1, (2 * 1024 * 1024), 32768, ((void *)0), 0);
    if (!session->scpSend_channel) {
      if (libssh2_session_last_errno(session) != (-37)) {
        do {
          (session)->free(session->scpSend_command, &(session)->abstract);
          (session->scpSend_command) = ((void *)0);
        } while (0);
        session->scpSend_state = ssh2_NB_state_idle;
      } else
        ssh2_err(session, (-37), "Would block starting up channel");
      return ((void *)0);
    }
    session->scpSend_state = ssh2_NB_state_sent;
  }
  if (session->scpSend_state == ssh2_NB_state_sent) {
    rc = ssh2_channel_process_startup(session->scpSend_channel, "exec", (sizeof(("exec"))) - 1, session->scpSend_command, session->scpSend_command_len);
    if (rc == (-37)) {
      ssh2_err(session, (-37), "Would block requesting SCP startup");
      return ((void *)0);
    } else
      if (rc) {
        do {
          (session)->free(session->scpSend_command, &(session)->abstract);
          (session->scpSend_command) = ((void *)0);
        } while (0);
        ssh2_err(session, (-28), "Unknown error while getting error string");
        goto scp_send_error;
      }
    do {
      (session)->free(session->scpSend_command, &(session)->abstract);
      (session->scpSend_command) = ((void *)0);
    } while (0);
    session->scpSend_state = ssh2_NB_state_sent1;
  }
  if (session->scpSend_state == ssh2_NB_state_sent1) {
    rc = (int)ssh2_channel_read(session->scpSend_channel, 0, (char *)session->scpSend_response, 1);
    if (rc == (-37)) {
      ssh2_err(session, (-37), "Would block waiting for response from remote");
      return ((void *)0);
    } else
      if (rc < 0) {
        ssh2_err(session, rc, "SCP failure");
        goto scp_send_error;
      } else
        if (!rc)
          goto scp_send_empty_channel;
        else
          if (session->scpSend_response[0]) {
            ssh2_err(session, (-28), "Invalid ACK response from remote");
            goto scp_send_error;
          }
    if (mtime || atime) {
      session->scpSend_response_len = snprintf((char *)session->scpSend_response, 256, "T%ld 0 %ld 0\x0a", (long)mtime, (long)atime);
      do {
      } while (0);
    }
    session->scpSend_state = ssh2_NB_state_sent2;
  }
  if (mtime || atime) {
    if (session->scpSend_state == ssh2_NB_state_sent2) {
      rc = (int)ssh2_channel_write(session->scpSend_channel, 0, session->scpSend_response, session->scpSend_response_len);
      if (rc == (-37)) {
        ssh2_err(session, (-37), "Would block sending time data for SCP file");
        return ((void *)0);
      } else
        if (rc != (int)session->scpSend_response_len) {
          ssh2_err(session, (-7), "Unable to send time data for SCP file");
          goto scp_send_error;
        }
      session->scpSend_state = ssh2_NB_state_sent3;
    }
    if (session->scpSend_state == ssh2_NB_state_sent3) {
      rc = (int)ssh2_channel_read(session->scpSend_channel, 0, (char *)session->scpSend_response, 1);
      if (rc == (-37)) {
        ssh2_err(session, (-37), "Would block waiting for response");
        return ((void *)0);
      } else
        if (rc < 0) {
          ssh2_err(session, rc, "SCP failure");
          goto scp_send_error;
        } else
          if (!rc)
            goto scp_send_empty_channel;
          else
            if (session->scpSend_response[0]) {
              ssh2_err(session, (-28), "Invalid SCP ACK response");
              goto scp_send_error;
            }
      session->scpSend_state = ssh2_NB_state_sent4;
    }
  } else
    if (session->scpSend_state == ssh2_NB_state_sent2)
      session->scpSend_state = ssh2_NB_state_sent4;
  if (session->scpSend_state == ssh2_NB_state_sent4) {
    int len;
    const char * base = strrchr(path, '/');
    if (base)
      base++;
    else
      base = path;
    len = snprintf((char *)session->scpSend_response, (sizeof((session->scpSend_response))), "C0%o %lld %s\x0a", (unsigned int)mode, size, base);
    if (len < 0 || (size_t)len >= (sizeof((session->scpSend_response)))) {
      ssh2_err(session, (-28), "SCP file path too long for response buffer");
      goto scp_send_error;
    }
    session->scpSend_response_len = (size_t)len;
    do {
    } while (0);
    session->scpSend_state = ssh2_NB_state_sent5;
  }
  if (session->scpSend_state == ssh2_NB_state_sent5) {
    rc = (int)ssh2_channel_write(session->scpSend_channel, 0, session->scpSend_response, session->scpSend_response_len);
    if (rc == (-37)) {
      ssh2_err(session, (-37), "Would block send core file data for SCP file");
      return ((void *)0);
    } else
      if (rc != (int)session->scpSend_response_len) {
        ssh2_err(session, (-7), "Unable to send core file data for SCP file");
        goto scp_send_error;
      }
    session->scpSend_state = ssh2_NB_state_sent6;
  }
  if (session->scpSend_state == ssh2_NB_state_sent6) {
    rc = (int)ssh2_channel_read(session->scpSend_channel, 0, (char *)session->scpSend_response, 1);
    if (rc == (-37)) {
      ssh2_err(session, (-37), "Would block waiting for response");
      return ((void *)0);
    } else
      if (rc < 0) {
        ssh2_err(session, (-28), "Invalid ACK response from remote");
        goto scp_send_error;
      } else
        if (rc == 0)
          goto scp_send_empty_channel;
        else
          if (session->scpSend_response[0]) {
            size_t err_len;
            char * err_msg;
            err_len = ssh2_channel_packet_data_len(session->scpSend_channel, 0);
            err_msg = (session)->alloc(err_len + 1, &(session)->abstract);
            if (!err_msg) {
              ssh2_err(session, (-6), "failed to get memory");
              goto scp_send_error;
            }
            rc = (int)ssh2_channel_read(session->scpSend_channel, 0, err_msg, err_len);
            if (rc > 0) {
              err_msg[rc] = '\x00';
              do {
              } while (0);
            }
            (session)->free(err_msg, &(session)->abstract);
            ssh2_err(session, (-28), "failed to send file");
            goto scp_send_error;
          }
  }
  session->scpSend_state = ssh2_NB_state_idle;
  return session->scpSend_channel;
  scp_send_empty_channel:
  if (libssh2_channel_eof(session->scpSend_channel))
    ssh2_err(session, (-28), "Unexpected channel close");
  else {
    session->scpSend_state = ssh2_NB_state_idle;
    return session->scpSend_channel;
  }
  scp_send_error:
  tmp_err_code = session->err_code;
  tmp_err_msg = session->err_msg;
  tmp_err_flags = session->err_flags;
  session->err_msg = ((void *)0);
  session->err_flags = 0;
  while (libssh2_channel_free(session->scpSend_channel) == (-37))
    ;
  if (session->err_msg && ((session->err_flags & 1) != 0))
    (session)->free(((void *)(uintptr_t)(const void *)(session->err_msg)), &(session)->abstract);
  session->err_code = tmp_err_code;
  session->err_msg = tmp_err_msg;
  session->err_flags = tmp_err_flags;
  session->scpSend_channel = ((void *)0);
  session->scpSend_state = ssh2_NB_state_idle;
  return ((void *)0);
}

c_fn LIBSSH2_CHANNEL * libssh2_scp_send_ex(LIBSSH2_SESSION * session, const char * path, int mode, size_t size, long mtime, long atime) {
  LIBSSH2_CHANNEL * ptr;
  do {
    libssh2_int64_t entry_time = ssh2_now();
    int rc;
    do {
      (ptr) = (scp_send(session, path, mode, size, (time_t)mtime, (time_t)atime));
      if (!(session) || !(session)->api_block_mode || (ptr) || libssh2_session_last_errno(session) != (-37))
        break;
      (rc) = ssh2_wait_socket(session, entry_time);
    } while (!(rc));
  } while (0);
  return ptr;
}

c_fn LIBSSH2_CHANNEL * libssh2_scp_send64(LIBSSH2_SESSION * session, const char * path, int mode, libssh2_int64_t size, time_t mtime, time_t atime) {
  LIBSSH2_CHANNEL * ptr;
  do {
    libssh2_int64_t entry_time = ssh2_now();
    int rc;
    do {
      (ptr) = (scp_send(session, path, mode, size, mtime, atime));
      if (!(session) || !(session)->api_block_mode || (ptr) || libssh2_session_last_errno(session) != (-37))
        break;
      (rc) = ssh2_wait_socket(session, entry_time);
    } while (!(rc));
  } while (0);
  return ptr;
}

c_tu_end sourceTU

end Libssh2.Scp
