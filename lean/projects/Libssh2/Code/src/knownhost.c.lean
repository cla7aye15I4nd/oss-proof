import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace Libssh2.Knownhost

open C99

c_tu_begin sourceTU "src/knownhost.c"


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

c_pp "extern int snprintf(char *restrict, size_t, const char *restrict, ...) __attribute__((nothrow));"
c_proto extern int snprintf(char * __s, size_t __maxlen, const char * __format, ...);

c_pp "extern char * fgets(char *restrict, int, FILE *restrict) __attribute__((nonnull(3)));"
c_proto extern char * fgets(char * __s, int __n, FILE * __stream);

c_pp "extern unsigned long fwrite(const void *restrict, size_t, size_t, FILE *restrict) __attribute__((nonnull(4)));"
c_proto extern unsigned long fwrite(const void * __ptr, size_t __size, size_t __n, FILE * __s);

c_pp "extern void * memcpy(void *restrict, const void *restrict, size_t) __attribute__((nothrow, nonnull(1, 2)));"
c_proto extern void * memcpy(void * __dest, const void * __src, size_t __n);

c_pp "extern void * memmove(void *, const void *, size_t) __attribute__((nothrow, nonnull(1, 2)));"
c_proto extern void * memmove(void * __dest, const void * __src, size_t __n);

c_pp "extern void * memset(void *, int, size_t) __attribute__((nothrow, nonnull(1)));"
c_proto extern void * memset(void * __s, int __c, size_t __n);

c_pp "extern int memcmp(const void *, const void *, size_t) __attribute__((nothrow, pure, nonnull(1, 2)));"
c_proto extern int memcmp(const void * __s1, const void * __s2, size_t __n);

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
c_fwd struct _LIBSSH2_KNOWNHOSTS;

c_pp "#pragma clang diagnostic pop"
c_pp "#pragma clang diagnostic push"
c_pp "#pragma clang diagnostic ignored \"-Wreserved-identifier\""
c_typedef struct _LIBSSH2_KNOWNHOSTS LIBSSH2_KNOWNHOSTS;

c_pp "#pragma clang diagnostic pop"
c_struct libssh2_knownhost {
  unsigned int magic;
  void * node;
  char * name;
  char * key;
  int typemask;
};

c_proto LIBSSH2_KNOWNHOSTS * libssh2_knownhost_init(LIBSSH2_SESSION * session);

c_proto int libssh2_knownhost_add(LIBSSH2_KNOWNHOSTS * hosts, const char * host, const char * salt, const char * key, size_t keylen, int typemask, struct libssh2_knownhost * * store);

c_proto int libssh2_knownhost_addc(LIBSSH2_KNOWNHOSTS * hosts, const char * host, const char * salt, const char * key, size_t keylen, const char * comment, size_t commentlen, int typemask, struct libssh2_knownhost * * store);

c_proto int libssh2_knownhost_check(LIBSSH2_KNOWNHOSTS * hosts, const char * host, const char * key, size_t keylen, int typemask, struct libssh2_knownhost * * store);

c_proto int libssh2_knownhost_checkp(LIBSSH2_KNOWNHOSTS * hosts, const char * host, int port, const char * key, size_t keylen, int typemask, struct libssh2_knownhost * * store);

c_proto int libssh2_knownhost_del(LIBSSH2_KNOWNHOSTS * hosts, struct libssh2_knownhost * entry);

c_proto void libssh2_knownhost_free(LIBSSH2_KNOWNHOSTS * hosts);

c_proto int libssh2_knownhost_readline(LIBSSH2_KNOWNHOSTS * hosts, const char * line, size_t len, int type);

c_proto int libssh2_knownhost_readfile(LIBSSH2_KNOWNHOSTS * hosts, const char * filename, int type);

c_proto int libssh2_knownhost_writeline(LIBSSH2_KNOWNHOSTS * hosts, struct libssh2_knownhost * known, char * buffer, size_t buflen, size_t * outlen, int type);

c_proto int libssh2_knownhost_writefile(LIBSSH2_KNOWNHOSTS * hosts, const char * filename, int type);

c_proto int libssh2_knownhost_get(LIBSSH2_KNOWNHOSTS * hosts, struct libssh2_knownhost * * store, struct libssh2_knownhost * prev);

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

c_proto void ssh2_list_init(struct list_head * head);

c_proto void ssh2_list_add(struct list_head * head, struct list_node * entry);

c_proto void * ssh2_list_first(struct list_head * head);

c_proto void * ssh2_list_next(struct list_node * node);

c_proto void ssh2_list_remove(struct list_node * entry);

c_proto int ssh2_base64_decode(LIBSSH2_SESSION * session, char * * data, size_t * datalen, const char * src, size_t src_len);

c_proto size_t ssh2_base64_encode(LIBSSH2_SESSION * session, const char * inp, size_t insize, char * * outptr);

c_proto void * ssh2_calloc(LIBSSH2_SESSION * session, size_t size);

c_fwd struct bignum_st;

c_typedef struct bignum_st BIGNUM;

c_fwd struct bignum_ctx;

c_typedef struct bignum_ctx BN_CTX;

c_fwd struct evp_cipher_st;

c_typedef struct evp_cipher_st EVP_CIPHER;

c_fwd struct evp_mac_ctx_st;

c_typedef struct evp_mac_ctx_st EVP_MAC_CTX;

c_fwd struct evp_pkey_st;

c_typedef struct evp_pkey_st EVP_PKEY;

c_proto int EVP_MAC_update(EVP_MAC_CTX * ctx, const unsigned char * data, size_t datalen);

c_proto int ssh2_hmac_ctx_init(EVP_MAC_CTX * * ctx);

c_proto int ssh2_hmac_init(EVP_MAC_CTX * * ctx, const char * alg, void * key, size_t key_len);

c_proto int ssh2_hmac_final(EVP_MAC_CTX * * ctx, void * mac, size_t mac_len);

c_proto void ssh2_hmac_cleanup(EVP_MAC_CTX * * ctx);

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

c_struct known_host {
  struct list_node node;
  char * name;
  size_t name_len;
  int port;
  int typemask;
  char * salt;
  size_t salt_len;
  char * key;
  char * key_type_name;
  size_t key_type_len;
  char * comment;
  size_t comment_len;
  struct libssh2_knownhost external;
};

c_struct _LIBSSH2_KNOWNHOSTS {
  LIBSSH2_SESSION * session;
  struct list_head head;
};

c_fn static void knownhost_entry_free(LIBSSH2_SESSION * session, struct known_host * entry) {
  if (entry) {
    if (entry->comment)
      (session)->free(entry->comment, &(session)->abstract);
    if (entry->key_type_name)
      (session)->free(entry->key_type_name, &(session)->abstract);
    if (entry->key)
      (session)->free(entry->key, &(session)->abstract);
    if (entry->salt)
      (session)->free(entry->salt, &(session)->abstract);
    if (entry->name)
      (session)->free(entry->name, &(session)->abstract);
    (session)->free(entry, &(session)->abstract);
  }
}

c_fn LIBSSH2_KNOWNHOSTS * libssh2_knownhost_init(LIBSSH2_SESSION * session) {
  LIBSSH2_KNOWNHOSTS * knh;
  if (!session)
    return ((void *)0);
  knh = (session)->alloc((sizeof(struct _LIBSSH2_KNOWNHOSTS)), &(session)->abstract);
  if (!knh) {
    ssh2_err(session, (-6), "Unable to allocate memory for known-hosts collection");
    return ((void *)0);
  }
  knh->session = session;
  ssh2_list_init(&knh->head);
  return knh;
}

c_fn static struct libssh2_knownhost * knownhost_to_external(struct known_host * node) {
  struct libssh2_knownhost * ext = &node->external;
  ext->magic = 3735931646U;
  ext->node = node;
  ext->name = ((node->typemask & 65535) == 1) ? node->name : ((void *)0);
  ext->key = node->key;
  ext->typemask = node->typemask;
  return ext;
}

c_fn static int knownhost_add(LIBSSH2_KNOWNHOSTS * hosts, const char * host, const char * salt, const char * key_type_name, size_t key_type_len, const char * key, size_t keylen, const char * comment, size_t commentlen, int typemask, struct libssh2_knownhost * * store) {
  struct known_host * entry;
  size_t hostlen;
  int rc;
  char * ptr = ((void *)0);
  size_t ptrlen = 0;
  if (!hosts || !host || !key)
    return (-39);
  if (!keylen)
    return ssh2_err(hosts->session, (-39), "Known-host key length required");
  hostlen = strlen(host);
  if (hostlen > (1024 * 1024) || keylen > (1024 * 1024))
    return (-41);
  if (!(typemask & (15 << 18)))
    return ssh2_err(hosts->session, (-34), "No key type set");
  entry = ssh2_calloc(hosts->session, (sizeof((*entry))));
  if (!entry)
    return ssh2_err(hosts->session, (-6), "Unable to allocate memory for known host entry");
  entry->typemask = typemask;
  switch (entry->typemask & 65535) {
  case 1:
  case 3:
    entry->name = (hosts->session)->alloc(hostlen + 1, &(hosts->session)->abstract);
  if (!entry->name) {
    rc = ssh2_err(hosts->session, (-6), "Unable to allocate memory for hostname");
    goto error;
  }
  memcpy(entry->name, host, hostlen + 1);
  entry->name_len = hostlen;
  break;
  case 2:
    {
      size_t salt_len;
      rc = ssh2_base64_decode(hosts->session, &ptr, &ptrlen, host, hostlen);
      if (rc)
        goto error;
      if (!ptrlen) {
        (hosts->session)->free(ptr, &(hosts->session)->abstract);
        rc = ssh2_err(hosts->session, (-34), "Base64 decoded value is invalid");
        goto error;
      }
      if (!salt) {
        (hosts->session)->free(ptr, &(hosts->session)->abstract);
        rc = ssh2_err(hosts->session, (-34), "Salt is NULL");
        goto error;
      }
      salt_len = strlen(salt);
      if (salt_len > (1024 * 1024)) {
        (hosts->session)->free(ptr, &(hosts->session)->abstract);
        rc = ssh2_err(hosts->session, (-41), "Salt too long");
        goto error;
      }
      entry->name = ptr;
      entry->name_len = ptrlen;
      rc = ssh2_base64_decode(hosts->session, &ptr, &ptrlen, salt, salt_len);
      if (rc)
        goto error;
      if (!ptrlen) {
        (hosts->session)->free(ptr, &(hosts->session)->abstract);
        rc = ssh2_err(hosts->session, (-34), "Base64 decoded value is invalid");
        goto error;
      }
      entry->salt = ptr;
      entry->salt_len = ptrlen;
      break;
    }
  default:
    rc = ssh2_err(hosts->session, (-33), "Unrecognized hostname type");
  goto error;
  }
  if (typemask & (2 << 16)) {
    entry->key = (hosts->session)->alloc(keylen + 1, &(hosts->session)->abstract);
    if (!entry->key) {
      rc = ssh2_err(hosts->session, (-6), "Unable to allocate memory for key");
      goto error;
    }
    memcpy(entry->key, key, keylen);
    entry->key[keylen] = '\x00';
  } else {
    size_t nlen = ssh2_base64_encode(hosts->session, key, keylen, &ptr);
    if (!nlen) {
      rc = ssh2_err(hosts->session, (-6), "Unable to allocate memory for base64-encoded key");
      goto error;
    }
    entry->key = ptr;
  }
  if (key_type_name && (typemask & (15 << 18)) == (15 << 18)) {
    if (key_type_len > (1024 * 1024)) {
      rc = ssh2_err(hosts->session, (-41), "Key type too long");
      goto error;
    }
    entry->key_type_name = (hosts->session)->alloc(key_type_len + 1, &(hosts->session)->abstract);
    if (!entry->key_type_name) {
      rc = ssh2_err(hosts->session, (-6), "Unable to allocate memory for key type");
      goto error;
    }
    memcpy(entry->key_type_name, key_type_name, key_type_len);
    entry->key_type_name[key_type_len] = '\x00';
    entry->key_type_len = key_type_len;
  }
  if (comment) {
    if (commentlen > (1024 * 1024)) {
      rc = ssh2_err(hosts->session, (-41), "Comment too long");
      goto error;
    }
    entry->comment = (hosts->session)->alloc(commentlen + 1, &(hosts->session)->abstract);
    if (!entry->comment) {
      rc = ssh2_err(hosts->session, (-6), "Unable to allocate memory for comment");
      goto error;
    }
    memcpy(entry->comment, comment, commentlen);
    entry->comment[commentlen] = '\x00';
    entry->comment_len = commentlen;
  } else
    entry->comment = ((void *)0);
  ssh2_list_add(&hosts->head, &entry->node);
  if (store)
    *store = knownhost_to_external(entry);
  return 0;
  error:
  knownhost_entry_free(hosts->session, entry);
  return rc;
}

c_fn int libssh2_knownhost_add(LIBSSH2_KNOWNHOSTS * hosts, const char * host, const char * salt, const char * key, size_t keylen, int typemask, struct libssh2_knownhost * * store) {
  return knownhost_add(hosts, host, salt, ((void *)0), 0, key, keylen, ((void *)0), 0, typemask, store);
}

c_fn int libssh2_knownhost_addc(LIBSSH2_KNOWNHOSTS * hosts, const char * host, const char * salt, const char * key, size_t keylen, const char * comment, size_t commentlen, int typemask, struct libssh2_knownhost * * store) {
  return knownhost_add(hosts, host, salt, ((void *)0), 0, key, keylen, comment, commentlen, typemask, store);
}

c_fn static int knownhost_hex_value(char c) {
  if (c >= '0' && c <= '9')
    return c - '0';
  if (c >= 'a' && c <= 'f')
    return c - 'a' + 10;
  if (c >= 'A' && c <= 'F')
    return c - 'A' + 10;
  return -1;
}

c_fn static int knownhost_parse_ipv4(const char * src, const char * end, unsigned char * result) {
  unsigned int value = 0;
  size_t digits = 0;
  size_t count = 0;
  while (src < end) {
    if (*src >= '0' && *src <= '9') {
      if (digits == 3 || (digits && !value))
        return 0;
      value = value * 10 + (unsigned int)(*src - '0');
      if (value > 255)
        return 0;
      digits++;
    } else
      if (*src == '.' && digits && count < 3) {
        result[count++] = (unsigned char)value;
        value = 0;
        digits = 0;
      } else
        return 0;
    src++;
  }
  if (!digits || count != 3)
    return 0;
  result[3] = (unsigned char)value;
  return 1;
}

c_fn static int knownhost_parse_ipv6(const char * src, size_t len, unsigned char * result) {
  unsigned short words[8];
  const char * p = src;
  const char * end = src + len;
  size_t count = 0;
  int compressed = -1;
  size_t i;
  if (!len)
    return 0;
  memset(words, 0, (sizeof((words))));
  if (*p == ':') {
    if (p + 1 >= end || p[1] != ':')
      return 0;
    compressed = 0;
    p += 2;
  }
  while (p < end) {
    const char * part = p;
    unsigned int value = 0;
    size_t digits = 0;
    int hex;
    while (p < end && (hex = knownhost_hex_value(*p)) >= 0) {
      if (digits == 4)
        return 0;
      value = (value << 4) | (unsigned int)hex;
      digits++;
      p++;
    }
    if (p < end && *p == '.') {
      unsigned char ipv4[4];
      if (count > 6 || !knownhost_parse_ipv4(part, end, ipv4))
        return 0;
      words[count++] = (unsigned short)(((unsigned int)ipv4[0] << 8) | ipv4[1]);
      words[count++] = (unsigned short)(((unsigned int)ipv4[2] << 8) | ipv4[3]);
      break;
    }
    if (!digits || count >= 8)
      return 0;
    words[count++] = (unsigned short)value;
    if (p == end)
      break;
    if (*p != ':')
      return 0;
    p++;
    if (p < end && *p == ':') {
      if (compressed >= 0)
        return 0;
      compressed = (int)count;
      p++;
      if (p == end)
        break;
    } else
      if (p == end)
        return 0;
  }
  if (compressed >= 0) {
    size_t position = (size_t)compressed;
    size_t zeros;
    if (count >= 8)
      return 0;
    zeros = 8 - count;
    memmove(&words[position + zeros], &words[position], (count - position) * (sizeof((words[0]))));
    memset(&words[position], 0, zeros * (sizeof((words[0]))));
  } else
    if (count != 8)
      return 0;
  for (i = 0; i < 8; i++) {
    result[i * 2] = (unsigned char)(words[i] >> 8);
    result[i * 2 + 1] = (unsigned char)words[i];
  }
  return 1;
}

c_fn static int knownhost_ipv6_part(const char * host, const char * * address, size_t * address_len, const char * * suffix) {
  if (host[0] == '[') {
    const char * close = strchr(host + 1, ']');
    const char * port;
    if (!close || close == host + 1 || close[1] != ':' || !close[2])
      return 0;
    port = close + 2;
    while (*port) {
      if (*port < '0' || *port > '9')
        return 0;
      port++;
    }
    *address = host + 1;
    *address_len = (size_t)(close - host - 1);
    *suffix = close + 1;
  } else {
    *address = host;
    *address_len = strlen(host);
    *suffix = host + *address_len;
  }
  return 1;
}

c_fn static int knownhost_plain_match(const char * host, const char * known) {
  const char * host_address;
  const char * known_address;
  const char * host_suffix;
  const char * known_suffix;
  size_t host_len;
  size_t known_len;
  unsigned char host_binary[16];
  unsigned char known_binary[16];
  if (!strcmp(host, known))
    return 1;
  if ((host[0] == '[') != (known[0] == '['))
    return 0;
  if (!knownhost_ipv6_part(host, &host_address, &host_len, &host_suffix) || !knownhost_ipv6_part(known, &known_address, &known_len, &known_suffix) || strcmp(host_suffix, known_suffix))
    return 0;
  if (!knownhost_parse_ipv6(host_address, host_len, host_binary) || !knownhost_parse_ipv6(known_address, known_len, known_binary))
    return 0;
  return !memcmp(host_binary, known_binary, (sizeof((host_binary))));
}

c_fn static int knownhost_check(LIBSSH2_KNOWNHOSTS * hosts, const char * hostp, int port, const char * key, size_t keylen, int typemask, struct libssh2_knownhost * * store) {
  struct known_host * node;
  struct known_host * badkey = ((void *)0);
  int type = typemask & 65535;
  char * keyalloc = ((void *)0);
  int rc = 2;
  char hostbuff[270];
  const char * host;
  int numcheck;
  int match = 0;
  if (!hosts)
    return 3;
  if (!hostp || !key) {
    ssh2_err(hosts->session, (-39), "Known-host hostname and key required");
    return 3;
  }
  if (keylen > (1024 * 1024)) {
    ssh2_err(hosts->session, (-41), "Known-host key too long");
    return 3;
  }
  if (type == 2)
    return 1;
  if (port >= 0) {
    int len = snprintf(hostbuff, (sizeof((hostbuff))), "[%s]:%d", hostp, port);
    if (len < 0 || len >= (int)(sizeof((hostbuff)))) {
      ssh2_err(hosts->session, (-38), "Known-host write buffer too small");
      return 3;
    }
    host = hostbuff;
    numcheck = 2;
  } else {
    host = hostp;
    numcheck = 1;
  }
  if (!(typemask & (2 << 16))) {
    size_t nlen = ssh2_base64_encode(hosts->session, key, keylen, &keyalloc);
    if (!nlen) {
      ssh2_err(hosts->session, (-6), "Unable to allocate memory for base64-encoded key");
      return 3;
    }
    key = keyalloc;
  }
  do {
    node = ssh2_list_first(&hosts->head);
    while (node) {
      switch (node->typemask & 65535) {
      case 1:
        if (type == 1)
          match = knownhost_plain_match(host, node->name);
      break;
      case 3:
        if (type == 3)
          match = !strcmp(host, node->name);
      break;
      case 2:
        if (type == 1) {
          unsigned char hash[20];
          EVP_MAC_CTX * ctx;
          if (node->name_len != (sizeof((hash))))
            break;
          if (!ssh2_hmac_ctx_init(&ctx))
            break;
          if (!ssh2_hmac_init(&ctx, "SHA1", node->salt, node->salt_len) || !EVP_MAC_update(*(&ctx), (const unsigned char *)(host), strlen(host)) || !ssh2_hmac_final(&ctx, hash, (sizeof((hash))))) {
            ssh2_hmac_cleanup(&ctx);
            break;
          }
          ssh2_hmac_cleanup(&ctx);
          if (!memcmp(hash, node->name, (sizeof((hash)))))
            match = 1;
        }
      break;
      default:
        break;
      }
      if (match) {
        int host_key_type = typemask & (15 << 18);
        int known_key_type = node->typemask & (15 << 18);
        if (host_key_type != (15 << 18) && (host_key_type == 0 || host_key_type == known_key_type)) {
          if (keylen == strlen(node->key) && !memcmp(key, node->key, keylen)) {
            if (store)
              *store = knownhost_to_external(node);
            badkey = ((void *)0);
            rc = 0;
            break;
          } else {
            if (!badkey)
              badkey = node;
          }
        }
        match = 0;
      }
      node = ssh2_list_next(&node->node);
    }
    host = hostp;
  } while (!match && .-numcheck);
  if (badkey) {
    if (store)
      *store = knownhost_to_external(badkey);
    rc = 1;
  }
  if (keyalloc)
    (hosts->session)->free(keyalloc, &(hosts->session)->abstract);
  return rc;
}

c_fn int libssh2_knownhost_check(LIBSSH2_KNOWNHOSTS * hosts, const char * host, const char * key, size_t keylen, int typemask, struct libssh2_knownhost * * store) {
  return knownhost_check(hosts, host, -1, key, keylen, typemask, store);
}

c_fn int libssh2_knownhost_checkp(LIBSSH2_KNOWNHOSTS * hosts, const char * host, int port, const char * key, size_t keylen, int typemask, struct libssh2_knownhost * * store) {
  return knownhost_check(hosts, host, port, key, keylen, typemask, store);
}

c_fn int libssh2_knownhost_del(LIBSSH2_KNOWNHOSTS * hosts, struct libssh2_knownhost * entry) {
  struct known_host * node;
  if (!hosts)
    return (-39);
  if (!entry || entry->magic != 3735931646U)
    return ssh2_err(hosts->session, (-34), "Invalid host information");
  node = entry->node;
  ssh2_list_remove(&node->node);
  memset(entry, 0, (sizeof((*entry))));
  knownhost_entry_free(hosts->session, node);
  return 0;
}

c_fn void libssh2_knownhost_free(LIBSSH2_KNOWNHOSTS * hosts) {
  struct known_host * node;
  struct known_host * next;
  if (!hosts)
    return;
  for (node = ssh2_list_first(&hosts->head); node; node = next) {
    next = ssh2_list_next(&node->node);
    knownhost_entry_free(hosts->session, node);
  }
  (hosts->session)->free(hosts, &(hosts->session)->abstract);
}

c_fn static int knownhost_line_legacy(LIBSSH2_KNOWNHOSTS * hosts, const char * host, size_t hostlen, const char * key_type_name, size_t key_type_len, const char * key, size_t keylen, int key_type, const char * comment, size_t commentlen) {
  int rc = 0;
  size_t namelen = 0;
  const char * name = host + hostlen;
  if (hostlen < 1)
    return ssh2_err(hosts->session, (-33), "Failed to parse known_hosts line (no hostnames)");
  while (name > host) {
    .-name;
    ++namelen;
    if (name == host || *(name - 1) == ',') {
      char hostbuf[256];
      if (namelen >= (sizeof((hostbuf))) - 1)
        return ssh2_err(hosts->session, (-33), "Failed to parse known_hosts line (unexpected length)");
      memcpy(hostbuf, name, namelen);
      hostbuf[namelen] = '\x00';
      rc = knownhost_add(hosts, hostbuf, ((void *)0), key_type_name, key_type_len, key, keylen, comment, commentlen, key_type | 1 | (2 << 16), ((void *)0));
      if (rc)
        return rc;
      if (name > host) {
        namelen = 0;
        .-name;
      }
    }
  }
  return rc;
}

c_fn static int knownhost_line_hashed(LIBSSH2_KNOWNHOSTS * hosts, const char * host, size_t hostlen, const char * key_type_name, size_t key_type_len, const char * key, size_t keylen, int key_type, const char * comment, size_t commentlen) {
  const char * p;
  char saltbuf[32];
  char hostbuf[256];
  const char * salt = &host[3];
  hostlen -= 3;
  for (p = salt; (size_t)(p - salt) < hostlen && *p && *p != '|'; p++)
    ;
  if ((size_t)(p - salt) < hostlen && *p == '|') {
    const char * hash = ((void *)0);
    size_t saltlen = p - salt;
    if (saltlen >= ((sizeof((saltbuf))) - 1))
      return ssh2_err(hosts->session, (-33), "Failed to parse known_hosts line (unexpectedly long salt)");
    memcpy(saltbuf, salt, saltlen);
    saltbuf[saltlen] = '\x00';
    salt = saltbuf;
    hash = p + 1;
    host = hash;
    hostlen -= saltlen + 1;
    if (hostlen >= (sizeof((hostbuf))) - 1)
      return ssh2_err(hosts->session, (-33), "Failed to parse known_hosts line (unexpected length)");
    memcpy(hostbuf, host, hostlen);
    hostbuf[hostlen] = '\x00';
    return knownhost_add(hosts, hostbuf, salt, key_type_name, key_type_len, key, keylen, comment, commentlen, key_type | 2 | (2 << 16), ((void *)0));
  } else
    return 0;
}

c_fn static int knownhost_line(LIBSSH2_KNOWNHOSTS * hosts, const char * host, size_t hostlen, const char * key, size_t keylen) {
  const char * comment = ((void *)0);
  const char * key_type_name = ((void *)0);
  size_t commentlen = 0;
  size_t key_type_len = 0;
  int key_type;
  if (keylen < 20)
    return ssh2_err(hosts->session, (-33), "Failed to parse known_hosts line (key too short)");
  switch (key[0]) {
  case '0':
  case '1':
  case '2':
  case '3':
  case '4':
  case '5':
  case '6':
  case '7':
  case '8':
  case '9':
    key_type = (1 << 18);
  break;
  default:
    key_type_name = key;
  while (keylen && *key && *key != ' ' && *key != '\x09') {
    key++;
    keylen.-;
  }
  key_type_len = key - key_type_name;
  if (!strncmp(key_type_name, "ssh-ed25519", key_type_len))
    key_type = (7 << 18);
  else
    if (!strncmp(key_type_name, "ecdsa-sha2-nistp256", key_type_len))
      key_type = (4 << 18);
    else
      if (!strncmp(key_type_name, "ecdsa-sha2-nistp384", key_type_len))
        key_type = (5 << 18);
      else
        if (!strncmp(key_type_name, "ecdsa-sha2-nistp521", key_type_len))
          key_type = (6 << 18);
        else
          if (!strncmp(key_type_name, "ssh-rsa", key_type_len))
            key_type = (2 << 18);
          else
            key_type = (15 << 18);
  while (keylen && (*key == ' ' || *key == '\x09')) {
    key++;
    keylen.-;
  }
  comment = key;
  commentlen = keylen;
  while (commentlen && *comment && *comment != ' ' && *comment != '\x09') {
    comment++;
    commentlen.-;
  }
  keylen -= commentlen;
  if (commentlen == 0)
    comment = ((void *)0);
  while (commentlen && *comment && (*comment == ' ' || *comment == '\x09')) {
    comment++;
    commentlen.-;
  }
  break;
  }
  if (!keylen)
    return ssh2_err(hosts->session, (-33), "Failed to parse known_hosts line (no key)");
  if (hostlen < 3 || memcmp(host, "|1|", 3))
    return knownhost_line_legacy(hosts, host, hostlen, key_type_name, key_type_len, key, keylen, key_type, comment, commentlen);
  else
    return knownhost_line_hashed(hosts, host, hostlen, key_type_name, key_type_len, key, keylen, key_type, comment, commentlen);
}

c_fn int libssh2_knownhost_readline(LIBSSH2_KNOWNHOSTS * hosts, const char * line, size_t len, int type) {
  const char * cp;
  const char * hostp;
  const char * keyp;
  size_t hostlen;
  size_t keylen;
  int rc;
  if (!hosts || !line)
    return (-39);
  if (len > (1024 * 1024))
    return (-41);
  if (type != 1)
    return ssh2_err(hosts->session, (-33), "Unsupported type of known-host information store");
  cp = line;
  while (len && (*cp == ' ' || *cp == '\x09')) {
    cp++;
    len.-;
  }
  if (!len || !*cp || *cp == '#' || *cp == '\x0a')
    return 0;
  hostp = cp;
  while (len && *cp && *cp != ' ' && *cp != '\x09') {
    cp++;
    len.-;
  }
  hostlen = cp - hostp;
  while (len && *cp && (*cp == ' ' || *cp == '\x09')) {
    cp++;
    len.-;
  }
  if (!len || !*cp)
    return ssh2_err(hosts->session, (-33), "Failed to parse known_hosts line");
  keyp = cp;
  while (len && *cp && *cp != '\x0a') {
    cp++;
    len.-;
  }
  keylen = cp - keyp;
  rc = knownhost_line(hosts, hostp, hostlen, keyp, keylen);
  if (rc)
    return rc;
  return 0;
}

c_fn int libssh2_knownhost_readfile(LIBSSH2_KNOWNHOSTS * hosts, const char * filename, int type) {
  FILE * fp;
  int num = 0;
  char buf[4092];
  if (!hosts || !filename)
    return (-39);
  if (type != 1)
    return ssh2_err(hosts->session, (-33), "Unsupported type of known-host information store");
  fp = fopen(filename, "r");
  if (fp) {
    while (fgets(buf, (sizeof((buf))), fp)) {
      if (libssh2_knownhost_readline(hosts, buf, strlen(buf), type)) {
        num = ssh2_err(hosts->session, (-46), "Failed to parse known hosts file");
        break;
      }
      num++;
    }
    fclose(fp);
  } else
    return ssh2_err(hosts->session, (-16), "Failed to open file");
  return num;
}

c_fn static int knownhost_writeline(LIBSSH2_KNOWNHOSTS * hosts, struct known_host * node, char * buf, size_t buflen, size_t * outlen, int type) {
  size_t required_size;
  const char * key_type_name;
  size_t key_type_len;
  if (type != 1)
    return ssh2_err(hosts->session, (-33), "Unsupported type of known-host information store");
  switch (node->typemask & (15 << 18)) {
  case (1 << 18):
    key_type_name = ((void *)0);
  key_type_len = 0;
  break;
  case (2 << 18):
    key_type_name = "ssh-rsa";
  key_type_len = 7;
  break;
  case (4 << 18):
    key_type_name = "ecdsa-sha2-nistp256";
  key_type_len = 19;
  break;
  case (5 << 18):
    key_type_name = "ecdsa-sha2-nistp384";
  key_type_len = 19;
  break;
  case (6 << 18):
    key_type_name = "ecdsa-sha2-nistp521";
  key_type_len = 19;
  break;
  case (7 << 18):
    key_type_name = "ssh-ed25519";
  key_type_len = 11;
  break;
  case (15 << 18):
    key_type_name = node->key_type_name;
  if (key_type_name) {
    key_type_len = node->key_type_len;
    break;
  }
  __c_fallthrough;
  default:
    return ssh2_err(hosts->session, (-33), "Unsupported type of known-host entry");
  }
  required_size = strlen(node->key);
  if (key_type_len)
    required_size += key_type_len + 1;
  if (node->comment)
    required_size += node->comment_len + 1;
  if ((node->typemask & 65535) == 2) {
    char * namealloc;
    size_t name_base64_len;
    char * saltalloc;
    size_t salt_base64_len;
    name_base64_len = ssh2_base64_encode(hosts->session, node->name, node->name_len, &namealloc);
    if (!name_base64_len)
      return ssh2_err(hosts->session, (-6), "Unable to allocate memory for base64-encoded hostname");
    salt_base64_len = ssh2_base64_encode(hosts->session, node->salt, node->salt_len, &saltalloc);
    if (!salt_base64_len) {
      (hosts->session)->free(namealloc, &(hosts->session)->abstract);
      return ssh2_err(hosts->session, (-6), "Unable to allocate memory for base64-encoded salt");
    }
    required_size += salt_base64_len + name_base64_len + 7;
    if (required_size <= buflen) {
      if (node->comment && key_type_len)
        snprintf(buf, buflen, "|1|%s|%s %s %s %s\x0a", saltalloc, namealloc, key_type_name, node->key, node->comment);
      else
        if (node->comment)
          snprintf(buf, buflen, "|1|%s|%s %s %s\x0a", saltalloc, namealloc, node->key, node->comment);
        else
          if (key_type_len)
            snprintf(buf, buflen, "|1|%s|%s %s %s\x0a", saltalloc, namealloc, key_type_name, node->key);
          else
            snprintf(buf, buflen, "|1|%s|%s %s\x0a", saltalloc, namealloc, node->key);
    }
    (hosts->session)->free(namealloc, &(hosts->session)->abstract);
    (hosts->session)->free(saltalloc, &(hosts->session)->abstract);
  } else {
    required_size += node->name_len + 3;
    if (required_size <= buflen) {
      if (node->comment && key_type_len)
        snprintf(buf, buflen, "%s %s %s %s\x0a", node->name, key_type_name, node->key, node->comment);
      else
        if (node->comment)
          snprintf(buf, buflen, "%s %s %s\x0a", node->name, node->key, node->comment);
        else
          if (key_type_len)
            snprintf(buf, buflen, "%s %s %s\x0a", node->name, key_type_name, node->key);
          else
            snprintf(buf, buflen, "%s %s\x0a", node->name, node->key);
    }
  }
  *outlen = required_size - 1;
  if (required_size <= buflen)
    return 0;
  else
    return ssh2_err(hosts->session, (-38), "Known-host write buffer too small");
}

c_fn int libssh2_knownhost_writeline(LIBSSH2_KNOWNHOSTS * hosts, struct libssh2_knownhost * known, char * buffer, size_t buflen, size_t * outlen, int type) {
  struct known_host * node;
  if (!hosts || !known)
    return (-39);
  if (known->magic != 3735931646U)
    return ssh2_err(hosts->session, (-34), "Invalid host information");
  node = known->node;
  return knownhost_writeline(hosts, node, buffer, buflen, outlen, type);
}

c_fn int libssh2_knownhost_writefile(LIBSSH2_KNOWNHOSTS * hosts, const char * filename, int type) {
  struct known_host * node;
  FILE * fp;
  int rc = 0;
  char buffer[4092];
  if (!hosts || !filename)
    return (-39);
  if (type != 1)
    return ssh2_err(hosts->session, (-33), "Unsupported type of known-host information store");
  fp = fopen(filename, "w");
  if (!fp)
    return ssh2_err(hosts->session, (-16), "Failed to open file");
  for (node = ssh2_list_first(&hosts->head); node; node = ssh2_list_next(&node->node)) {
    size_t wrote = 0;
    size_t nwrote;
    rc = knownhost_writeline(hosts, node, buffer, (sizeof((buffer))), &wrote, type);
    if (rc)
      break;
    nwrote = fwrite(buffer, 1, wrote, fp);
    if (nwrote != wrote) {
      rc = ssh2_err(hosts->session, (-16), "Write failed");
      break;
    }
  }
  fclose(fp);
  return rc;
}

c_fn int libssh2_knownhost_get(LIBSSH2_KNOWNHOSTS * hosts, struct libssh2_knownhost * * store, struct libssh2_knownhost * prev) {
  struct known_host * node;
  if (prev && prev->node) {
    struct known_host * prev_node = prev->node;
    node = ssh2_list_next(&prev_node->node);
  } else {
    if (!hosts)
      return (-39);
    node = ssh2_list_first(&hosts->head);
  }
  if (!node)
    return 1;
  if (!store)
    return (-39);
  *store = knownhost_to_external(node);
  return 0;
}

c_tu_end sourceTU

end Libssh2.Knownhost
