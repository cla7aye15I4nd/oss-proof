import C99.DSL
import Libssh2.Contract

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace Libssh2.Userauth

open C99 Machine C99.Spec Libssh2.Spec

abbrev OptSessRd (tags : TypeEnv) (m : Mem) (p : Val) : Prop :=
  OptStructObj tags m "_LIBSSH2_SESSION" p
abbrev UserauthAuthPost (tags : TypeEnv) (m : Mem) (p : Val) (r : Int32) : Prop :=
  (p = .null ∧ r = 0) ∨
  (p ≠ .null ∧ ∃ v : BitVec 32, readPath? tags m p "_LIBSSH2_SESSION" ["state"] = some (.int .i32 v) ∧
    r = if (v &&& (8 : BitVec 32)) != 0 then 1 else 0)

c_spec_lib C99.Spec
c_spec_pred opt_sess_rd [tags, m] := Libssh2.Userauth.OptSessRd
c_spec_pred userauth_auth_post [tags, m'] := Libssh2.Userauth.UserauthAuthPost

c_tu_begin sourceTU "src/userauth.c"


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

c_pp "extern int feof(FILE *) __attribute__((nothrow, nonnull(1)));"
c_proto extern int feof(FILE * __stream);

c_pp "extern void * memcpy(void *restrict, const void *restrict, size_t) __attribute__((nothrow, nonnull(1, 2)));"
c_proto extern void * memcpy(void * __dest, const void * __src, size_t __n);

c_pp "extern void * memmove(void *, const void *, size_t) __attribute__((nothrow, nonnull(1, 2)));"
c_proto extern void * memmove(void * __dest, const void * __src, size_t __n);

c_pp "extern void * memset(void *, int, size_t) __attribute__((nothrow, nonnull(1)));"
c_proto extern void * memset(void * __s, int __c, size_t __n);

c_pp "extern int memcmp(const void *, const void *, size_t) __attribute__((nothrow, pure, nonnull(1, 2)));"
c_proto extern int memcmp(const void * __s1, const void * __s2, size_t __n);

c_pp "extern void * memchr(const void *, int, size_t) __attribute__((nothrow, pure, nonnull(1)));"
c_proto extern void * memchr(const void * __s, int __c, size_t __n);

c_pp "extern int strcmp(const char *, const char *) __attribute__((nothrow, pure, nonnull(1, 2)));"
c_proto extern int strcmp(const char * __s1, const char * __s2);

c_pp "extern char * strchr(const char *, int) __attribute__((nothrow, pure, nonnull(1)));"
c_proto extern char * strchr(const char * __s, int __c);

c_pp "extern char * strstr(const char *, const char *) __attribute__((nothrow, pure, nonnull(1, 2)));"
c_proto extern char * strstr(const char * __haystack, const char * __needle);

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
c_struct _LIBSSH2_SK_SIG_INFO {
  uint8_t flags;
  uint32_t counter;
  unsigned char * sig_r;
  size_t sig_r_len;
  unsigned char * sig_s;
  size_t sig_s_len;
};

c_pp "#pragma clang diagnostic pop"
c_pp "#pragma clang diagnostic push"
c_pp "#pragma clang diagnostic ignored \"-Wreserved-identifier\""
c_typedef struct _LIBSSH2_SK_SIG_INFO LIBSSH2_SK_SIG_INFO;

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

c_proto const char * libssh2_session_banner_get(LIBSSH2_SESSION * session);

c_proto char * libssh2_userauth_list(LIBSSH2_SESSION * session, const char * username, unsigned int username_len);

c_proto int libssh2_userauth_banner(LIBSSH2_SESSION * session, char * * banner);

c_proto int libssh2_userauth_authenticated(LIBSSH2_SESSION * session);

c_proto int libssh2_userauth_password_ex(LIBSSH2_SESSION * session, const char * username, unsigned int username_len, const char * password, unsigned int password_len, void (*passwd_change_cb)(LIBSSH2_SESSION *, char * *, int *, void * *));

c_proto int libssh2_userauth_publickey_fromfile_ex(LIBSSH2_SESSION * session, const char * username, unsigned int username_len, const char * pubkeyfile, const char * privkeyfile, const char * passphrase);

c_proto int libssh2_userauth_publickey(LIBSSH2_SESSION * session, const char * username, const unsigned char * pubkeydata, size_t pubkeydata_len, int (*sign_callback)(LIBSSH2_SESSION *, unsigned char * *, size_t *, const unsigned char *, size_t, void * *), void * * abstract);

c_proto int libssh2_userauth_hostbased_fromfile_ex(LIBSSH2_SESSION * session, const char * username, unsigned int username_len, const char * pubkeyfile, const char * privkeyfile, const char * passphrase, const char * hostname, unsigned int hostname_len, const char * local_username, unsigned int local_username_len);

c_proto int libssh2_userauth_publickey_frommemory(LIBSSH2_SESSION * session, const char * username, size_t username_len, const char * pubkeyblob, size_t pubkeyblob_len, const char * privkeyblob, size_t privkeyblob_len, const char * passphrase);

c_proto int libssh2_userauth_keyboard_interactive_ex(LIBSSH2_SESSION * session, const char * username, unsigned int username_len, void (*response_callback)(const char *, int, const char *, int, int, const LIBSSH2_USERAUTH_KBDINT_PROMPT *, LIBSSH2_USERAUTH_KBDINT_RESPONSE *, void * *));

c_proto int libssh2_userauth_publickey_sk(LIBSSH2_SESSION * session, const char * username, size_t username_len, const unsigned char * publickeydata, size_t publickeydata_len, const char * privkeyblob, size_t privkeyblob_len, const char * passphrase, int (*sign_callback)(LIBSSH2_SESSION *, LIBSSH2_SK_SIG_INFO *, const unsigned char *, size_t, int, uint8_t, const char *, const unsigned char *, size_t, void * *), void * * abstract);

c_pp "#pragma clang diagnostic push"
c_pp "#pragma clang diagnostic ignored \"-Wreserved-identifier\""
c_struct _LIBSSH2_PRIVKEY_SK {
  int algorithm;
  uint8_t flags;
  const char * application;
  const unsigned char * key_handle;
  size_t handle_len;
  int (*sign_callback)(LIBSSH2_SESSION *, LIBSSH2_SK_SIG_INFO *, const unsigned char *, size_t, int, uint8_t, const char *, const unsigned char *, size_t, void * *);
  void * * orig_abstract;
};

c_pp "#pragma clang diagnostic pop"
c_pp "#pragma clang diagnostic push"
c_pp "#pragma clang diagnostic ignored \"-Wreserved-identifier\""
c_typedef struct _LIBSSH2_PRIVKEY_SK LIBSSH2_PRIVKEY_SK;

c_pp "#pragma clang diagnostic pop"
c_proto int libssh2_sign_sk(LIBSSH2_SESSION * session, unsigned char * * sig, size_t * sig_len, const unsigned char * data, size_t data_len, void * * abstract);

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

c_proto int ssh2_base64_decode(LIBSSH2_SESSION * session, char * * data, size_t * datalen, const char * src, size_t src_len);

c_proto uint32_t ssh2_ntohu32(const unsigned char * buf);

c_proto void ssh2_htonu32(unsigned char * buf, uint32_t value);

c_proto void ssh2_store_u32(unsigned char * * buf, uint32_t value);

c_proto int ssh2_store_str(unsigned char * * buf, const void * str, size_t len);

c_proto int ssh2_store_bignum_bytes(unsigned char * * buf, const unsigned char * bytes, size_t len);

c_proto int ssh2_str_number(const char * * linep, libssh2_int64_t * nump, libssh2_int64_t max, int base);

c_fwd struct bignum_st;

c_typedef struct bignum_st BIGNUM;

c_fwd struct bignum_ctx;

c_typedef struct bignum_ctx BN_CTX;

c_fwd struct evp_cipher_st;

c_typedef struct evp_cipher_st EVP_CIPHER;

c_fwd struct evp_pkey_st;

c_typedef struct evp_pkey_st EVP_PKEY;

c_proto int ssh2_pub_privkey(LIBSSH2_SESSION * session, char * * method, unsigned char * * pubkeydata, size_t * pubkeydata_len, const char * privkeyfile, const char * privkeyblob, size_t privkeyblob_len, const char * passphrase);

c_proto int ssh2_sk_pubkey(LIBSSH2_SESSION * session, char * * method, unsigned char * * pubkeydata, size_t * pubkeydata_len, int * algorithm, unsigned char * flags, const char * * application, const unsigned char * * key_handle, size_t * key_handle_len, const char * privkeyfile, const char * privkeyblob, size_t privkeyblob_len, const char * passphrase);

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

c_proto const struct hostkey_method * * ssh2_hostkey_methods(void);

c_enum {
  _ISupper = ((0) < 8 ? ((1 << (0)) << 8) : ((1 << (0)) >> 8)),
  _ISlower = ((1) < 8 ? ((1 << (1)) << 8) : ((1 << (1)) >> 8)),
  _ISalpha = ((2) < 8 ? ((1 << (2)) << 8) : ((1 << (2)) >> 8)),
  _ISdigit = ((3) < 8 ? ((1 << (3)) << 8) : ((1 << (3)) >> 8)),
  _ISxdigit = ((4) < 8 ? ((1 << (4)) << 8) : ((1 << (4)) >> 8)),
  _ISspace = ((5) < 8 ? ((1 << (5)) << 8) : ((1 << (5)) >> 8)),
  _ISprint = ((6) < 8 ? ((1 << (6)) << 8) : ((1 << (6)) >> 8)),
  _ISgraph = ((7) < 8 ? ((1 << (7)) << 8) : ((1 << (7)) >> 8)),
  _ISblank = ((8) < 8 ? ((1 << (8)) << 8) : ((1 << (8)) >> 8)),
  _IScntrl = ((9) < 8 ? ((1 << (9)) << 8) : ((1 << (9)) >> 8)),
  _ISpunct = ((10) < 8 ? ((1 << (10)) << 8) : ((1 << (10)) >> 8)),
  _ISalnum = ((11) < 8 ? ((1 << (11)) << 8) : ((1 << (11)) >> 8))
};

c_pp "extern const unsigned short ** __ctype_b_loc(void) __attribute__((nothrow, const));"
c_proto extern const unsigned short * * __ctype_b_loc(void);

c_proto int ssh2_packet_requirev(LIBSSH2_SESSION * session, const unsigned char * packet_types, unsigned char * * data, size_t * data_len, int match_ofs, const unsigned char * match_buf, size_t match_len, struct packet_requirev_state * state);

c_proto int ssh2_transport_send(LIBSSH2_SESSION * session, const unsigned char * data, size_t data_len, const unsigned char * data2, size_t data2_len);

c_proto int ssh2_wait_socket(LIBSSH2_SESSION * session, libssh2_int64_t start_time);

c_proto int ssh2_userauth_publickey(LIBSSH2_SESSION * session, const char * username, size_t username_len, const unsigned char * pubkeydata, size_t pubkeydata_len, int (*sign_callback)(LIBSSH2_SESSION *, unsigned char * *, size_t *, const unsigned char *, size_t, void * *), void * abstract);

c_proto void ssh2_userauth_plain_method(char * method);

c_proto int userauth_keyboard_interactive_decode_info_request(LIBSSH2_SESSION * session);

c_fn static char * userauth_list(LIBSSH2_SESSION * session, const char * username, unsigned int username_len) {
  unsigned char reply_codes[4] = { 52, 51, 53, 0 };
  unsigned long methods_len;
  unsigned int banner_len;
  unsigned char * s;
  int rc;
  if (session->userauth_list_state == ssh2_NB_state_idle) {
    size_t data_len;
    memset(&session->userauth_list_packet_requirev_state, 0, (sizeof((session->userauth_list_packet_requirev_state))));
    if (username_len > (35000 - 256)) {
      ssh2_err(session, (-41), "Username length out of bounds");
      return ((void *)0);
    }
    if (session->userauth_list_data)
      (session)->free(session->userauth_list_data, &(session)->abstract);
    data_len = username_len + 27;
    session->userauth_list_data_len = 0;
    session->userauth_list_data = s = (session)->alloc(data_len, &(session)->abstract);
    if (!session->userauth_list_data) {
      ssh2_err(session, (-6), "Unable to allocate memory for userauth_list");
      return ((void *)0);
    }
    session->userauth_list_data_len = data_len;
    *(s++) = 50;
    ssh2_store_str(&s, username, username_len);
    ssh2_store_str(&s, "ssh-connection", 14);
    ssh2_store_u32(&s, 4);
    session->userauth_list_state = ssh2_NB_state_created;
  }
  if (session->userauth_list_state == ssh2_NB_state_created) {
    rc = ssh2_transport_send(session, session->userauth_list_data, session->userauth_list_data_len, (const unsigned char *)"none", 4);
    if (rc == (-37)) {
      ssh2_err(session, (-37), "Would block requesting userauth list");
      return ((void *)0);
    }
    do {
      (session)->free(session->userauth_list_data, &(session)->abstract);
      (session->userauth_list_data) = ((void *)0);
    } while (0);
    if (rc) {
      ssh2_err(session, (-7), "Unable to send userauth-none request");
      session->userauth_list_state = ssh2_NB_state_idle;
      return ((void *)0);
    }
    session->userauth_list_state = ssh2_NB_state_sent;
  }
  if (session->userauth_list_state == ssh2_NB_state_sent) {
    rc = ssh2_packet_requirev(session, reply_codes, &session->userauth_list_data, &session->userauth_list_data_len, 0, ((void *)0), 0, &session->userauth_list_packet_requirev_state);
    if (rc == (-37)) {
      ssh2_err(session, (-37), "Would block requesting userauth list");
      return ((void *)0);
    } else
      if (rc || session->userauth_list_data_len < 1) {
        ssh2_err(session, rc, "Failed getting response");
        session->userauth_list_state = ssh2_NB_state_idle;
        return ((void *)0);
      }
    if (session->userauth_list_data[0] == 53) {
      if (session->userauth_list_data_len < 5) {
        do {
          (session)->free(session->userauth_list_data, &(session)->abstract);
          (session->userauth_list_data) = ((void *)0);
        } while (0);
        ssh2_err(session, (-14), "Unexpected packet size");
        return ((void *)0);
      }
      banner_len = ssh2_ntohu32(session->userauth_list_data + 1);
      if (banner_len > session->userauth_list_data_len - 5) {
        do {
          (session)->free(session->userauth_list_data, &(session)->abstract);
          (session->userauth_list_data) = ((void *)0);
        } while (0);
        ssh2_err(session, (-41), "Unexpected userauth banner size");
        return ((void *)0);
      }
      if (session->userauth_banner)
        (session)->free(session->userauth_banner, &(session)->abstract);
      session->userauth_banner = (session)->alloc(banner_len + 1, &(session)->abstract);
      if (!session->userauth_banner) {
        do {
          (session)->free(session->userauth_list_data, &(session)->abstract);
          (session->userauth_list_data) = ((void *)0);
        } while (0);
        ssh2_err(session, (-6), "Unable to allocate memory for userauth banner");
        return ((void *)0);
      }
      memcpy(session->userauth_banner, session->userauth_list_data + 5, banner_len);
      session->userauth_banner[banner_len] = '\x00';
      do {
      } while (0);
      do {
        (session)->free(session->userauth_list_data, &(session)->abstract);
        (session->userauth_list_data) = ((void *)0);
      } while (0);
      reply_codes[2] = 0;
      rc = ssh2_packet_requirev(session, reply_codes, &session->userauth_list_data, &session->userauth_list_data_len, 0, ((void *)0), 0, &session->userauth_list_packet_requirev_state);
      if (rc == (-37)) {
        ssh2_err(session, (-37), "Would block requesting userauth list");
        return ((void *)0);
      } else
        if (rc || session->userauth_list_data_len < 1) {
          ssh2_err(session, rc, "Failed getting response");
          session->userauth_list_state = ssh2_NB_state_idle;
          return ((void *)0);
        }
    }
    if (session->userauth_list_data[0] == 52) {
      ssh2_err(session, 0, "No error");
      do {
        (session)->free(session->userauth_list_data, &(session)->abstract);
        (session->userauth_list_data) = ((void *)0);
      } while (0);
      session->state |= 8;
      session->userauth_list_state = ssh2_NB_state_idle;
      return ((void *)0);
    }
    if (session->userauth_list_data_len < 5) {
      do {
        (session)->free(session->userauth_list_data, &(session)->abstract);
        (session->userauth_list_data) = ((void *)0);
      } while (0);
      ssh2_err(session, (-14), "Unexpected packet size");
      return ((void *)0);
    }
    methods_len = ssh2_ntohu32(session->userauth_list_data + 1);
    if (methods_len >= session->userauth_list_data_len - 5) {
      do {
        (session)->free(session->userauth_list_data, &(session)->abstract);
        (session->userauth_list_data) = ((void *)0);
      } while (0);
      ssh2_err(session, (-41), "Unexpected userauth list size");
      return ((void *)0);
    }
    memmove(session->userauth_list_data, session->userauth_list_data + 5, methods_len);
    session->userauth_list_data[methods_len] = '\x00';
    do {
    } while (0);
  }
  session->userauth_list_state = ssh2_NB_state_idle;
  return (char *)session->userauth_list_data;
}

c_fn char * libssh2_userauth_list(LIBSSH2_SESSION * session, const char * username, unsigned int username_len) {
  char * ptr;
  if (!session)
    return ((void *)0);
  do {
    libssh2_int64_t entry_time = ssh2_now();
    int rc;
    do {
      (ptr) = (userauth_list(session, username, username_len));
      if (!(session) || !(session)->api_block_mode || (ptr) || libssh2_session_last_errno(session) != (-37))
        break;
      (rc) = ssh2_wait_socket(session, entry_time);
    } while (!(rc));
  } while (0);
  return ptr;
}

c_fn int libssh2_userauth_banner(LIBSSH2_SESSION * session, char * * banner) {
  if (!session)
    return (-39);
  if (!session->userauth_banner)
    return ssh2_err(session, (-50), "Missing userauth banner");
  if (banner)
    *banner = session->userauth_banner;
  return 0;
}

c_fn int libssh2_userauth_authenticated(LIBSSH2_SESSION * session)
  requires opt_sess_rd(session);
  ensures userauth_auth_post(session, ret);
{
  if (!session)
    return 0;
  return (session->state & 8) ? 1 : 0;
}

c_fn static int userauth_password(LIBSSH2_SESSION * session, const char * username, unsigned int username_len, const char * password, unsigned int password_len, void (*passwd_change_cb)(LIBSSH2_SESSION *, char * *, int *, void * *)) {
  static const unsigned char reply_codes[4] = { 52, 51, 60, 0 };
  int rc;
  unsigned char * s;
  size_t data_len;
  if (session->userauth_pswd_state == ssh2_NB_state_idle) {
    memset(&session->userauth_pswd_packet_requirev_state, 0, (sizeof((session->userauth_pswd_packet_requirev_state))));
    if (username_len > (35000 - 256))
      return ssh2_err(session, (-41), "Username length out of bounds");
    if (password_len > (35000 - 256))
      return ssh2_err(session, (-41), "Password length out of bounds");
    data_len = username_len + 40;
    session->userauth_pswd_data0 = (unsigned char)~60;
    session->userauth_pswd_data_len = 0;
    session->userauth_pswd_data = s = (session)->alloc(data_len, &(session)->abstract);
    if (!session->userauth_pswd_data)
      return ssh2_err(session, (-6), "Unable to allocate memory for userauth-password request");
    session->userauth_pswd_data_len = data_len;
    *(s++) = 50;
    ssh2_store_str(&s, username, username_len);
    ssh2_store_str(&s, "ssh-connection", (sizeof(("ssh-connection"))) - 1);
    ssh2_store_str(&s, "password", (sizeof(("password"))) - 1);
    *s++ = '\x00';
    ssh2_store_u32(&s, password_len);
    do {
    } while (0);
    session->userauth_pswd_state = ssh2_NB_state_created;
  }
  if (session->userauth_pswd_state == ssh2_NB_state_created) {
    rc = ssh2_transport_send(session, session->userauth_pswd_data, session->userauth_pswd_data_len, (const unsigned char *)password, password_len);
    if (rc == (-37))
      return ssh2_err(session, (-37), "Would block writing password request");
    do {
      (session)->free(session->userauth_pswd_data, &(session)->abstract);
      (session->userauth_pswd_data) = ((void *)0);
    } while (0);
    if (rc) {
      session->userauth_pswd_state = ssh2_NB_state_idle;
      return ssh2_err(session, (-7), "Unable to send userauth-password request");
    }
    session->userauth_pswd_state = ssh2_NB_state_sent;
  }
  password_response:
  if (session->userauth_pswd_state == ssh2_NB_state_sent || session->userauth_pswd_state == ssh2_NB_state_sent1 || session->userauth_pswd_state == ssh2_NB_state_sent2) {
    if (session->userauth_pswd_state == ssh2_NB_state_sent) {
      rc = ssh2_packet_requirev(session, reply_codes, &session->userauth_pswd_data, &session->userauth_pswd_data_len, 0, ((void *)0), 0, &session->userauth_pswd_packet_requirev_state);
      if (rc) {
        if (rc != (-37))
          session->userauth_pswd_state = ssh2_NB_state_idle;
        return ssh2_err(session, rc, "Waiting for password response");
      } else
        if (session->userauth_pswd_data_len < 1) {
          session->userauth_pswd_state = ssh2_NB_state_idle;
          return ssh2_err(session, (-14), "Unexpected packet size");
        }
      if (session->userauth_pswd_data[0] == 52) {
        do {
        } while (0);
        do {
          (session)->free(session->userauth_pswd_data, &(session)->abstract);
          (session->userauth_pswd_data) = ((void *)0);
        } while (0);
        session->state |= 8;
        session->userauth_pswd_state = ssh2_NB_state_idle;
        return 0;
      } else
        if (session->userauth_pswd_data[0] == 51) {
          do {
          } while (0);
          do {
            (session)->free(session->userauth_pswd_data, &(session)->abstract);
            (session->userauth_pswd_data) = ((void *)0);
          } while (0);
          session->userauth_pswd_state = ssh2_NB_state_idle;
          return ssh2_err(session, (-18), "Authentication failed (username/password)");
        }
      session->userauth_pswd_newpw = ((void *)0);
      session->userauth_pswd_newpw_len = 0;
      session->userauth_pswd_state = ssh2_NB_state_sent1;
    }
    if (session->userauth_pswd_data_len < 1) {
      session->userauth_pswd_state = ssh2_NB_state_idle;
      return ssh2_err(session, (-14), "Unexpected packet size");
    }
    if ((session->userauth_pswd_data && session->userauth_pswd_data[0] == 60) || session->userauth_pswd_data0 == 60) {
      session->userauth_pswd_data0 = 60;
      if (session->userauth_pswd_state == ssh2_NB_state_sent1 || session->userauth_pswd_state == ssh2_NB_state_sent2) {
        if (session->userauth_pswd_state == ssh2_NB_state_sent1) {
          do {
          } while (0);
          do {
            (session)->free(session->userauth_pswd_data, &(session)->abstract);
            (session->userauth_pswd_data) = ((void *)0);
          } while (0);
        }
        if (passwd_change_cb) {
          if (session->userauth_pswd_state == ssh2_NB_state_sent1) {
            passwd_change_cb(session, &session->userauth_pswd_newpw, &session->userauth_pswd_newpw_len, &session->abstract);
            if (!session->userauth_pswd_newpw) {
              session->userauth_pswd_state = ssh2_NB_state_idle;
              session->userauth_pswd_data_len = 0;
              return ssh2_err(session, (-15), "Password expired, and callback failed");
            }
            session->userauth_pswd_data_len = 0;
            if (username_len > (35000 - 256) || password_len > (35000 - 256)) {
              session->userauth_pswd_state = ssh2_NB_state_idle;
              do {
                (session)->free(session->userauth_pswd_newpw, &(session)->abstract);
                (session->userauth_pswd_newpw) = ((void *)0);
              } while (0);
              return ssh2_err(session, (-41), "Username or password too large");
            }
            data_len = username_len + password_len + 44;
            session->userauth_pswd_data_len = 0;
            session->userauth_pswd_data = s = (session)->alloc(data_len, &(session)->abstract);
            if (!session->userauth_pswd_data) {
              session->userauth_pswd_state = ssh2_NB_state_idle;
              do {
                (session)->free(session->userauth_pswd_newpw, &(session)->abstract);
                (session->userauth_pswd_newpw) = ((void *)0);
              } while (0);
              return ssh2_err(session, (-6), "Unable to allocate memory for userauth password change request");
            }
            session->userauth_pswd_data_len = data_len;
            *(s++) = 50;
            ssh2_store_str(&s, username, username_len);
            ssh2_store_str(&s, "ssh-connection", (sizeof(("ssh-connection"))) - 1);
            ssh2_store_str(&s, "password", (sizeof(("password"))) - 1);
            *s++ = 1;
            ssh2_store_str(&s, password, password_len);
            ssh2_store_u32(&s, session->userauth_pswd_newpw_len);
            session->userauth_pswd_state = ssh2_NB_state_sent2;
          }
          if (session->userauth_pswd_state == ssh2_NB_state_sent2) {
            rc = ssh2_transport_send(session, session->userauth_pswd_data, session->userauth_pswd_data_len, (const unsigned char *)session->userauth_pswd_newpw, session->userauth_pswd_newpw_len);
            if (rc == (-37))
              return ssh2_err(session, (-37), "Would block waiting");
            do {
              (session)->free(session->userauth_pswd_data, &(session)->abstract);
              (session->userauth_pswd_data) = ((void *)0);
            } while (0);
            session->userauth_pswd_data_len = 0;
            do {
              (session)->free(session->userauth_pswd_newpw, &(session)->abstract);
              (session->userauth_pswd_newpw) = ((void *)0);
            } while (0);
            if (rc) {
              session->userauth_pswd_state = ssh2_NB_state_idle;
              return ssh2_err(session, (-7), "Unable to send userauth password-change request");
            }
            session->userauth_pswd_state = ssh2_NB_state_sent;
            goto password_response;
          }
        }
      } else {
        session->userauth_pswd_state = ssh2_NB_state_idle;
        return ssh2_err(session, (-15), "Password Expired, and no callback specified");
      }
    }
  }
  do {
    (session)->free(session->userauth_pswd_data, &(session)->abstract);
    (session->userauth_pswd_data) = ((void *)0);
  } while (0);
  session->userauth_pswd_state = ssh2_NB_state_idle;
  return ssh2_err(session, (-18), "Authentication failed");
}

c_fn int libssh2_userauth_password_ex(LIBSSH2_SESSION * session, const char * username, unsigned int username_len, const char * password, unsigned int password_len, void (*passwd_change_cb)(LIBSSH2_SESSION *, char * *, int *, void * *)) {
  int rc;
  if (!session)
    return (-39);
  do {
    libssh2_int64_t entry_time = ssh2_now();
    do {
      (rc) = (userauth_password(session, username, username_len, password, password_len, passwd_change_cb));
      if (((rc) != (-37)) || !(session) || !(session)->api_block_mode)
        break;
      (rc) = ssh2_wait_socket(session, entry_time);
    } while (!(rc));
  } while (0);
  return rc;
}

c_fn static int userauth_read_pubkey(LIBSSH2_SESSION * session, char * * method, unsigned char * * pubkeydata, size_t * pubkeydata_len, const char * pubkeyfile, const char * pubkeyblob, size_t pubkeyblob_len) {
  char * pubkey = ((void *)0);
  char * sp1;
  char * sp2;
  char * tmp;
  size_t pubkey_len;
  size_t method_len;
  size_t sp_len;
  size_t tmp_len;
  if (pubkeyfile) {
    FILE * fd;
    char c;
    pubkey_len = 0;
    do {
    } while (0);
    fd = fopen(pubkeyfile, "rb");
    if (!fd)
      return ssh2_err(session, (-16), "Unable to open public key file");
    while (!feof(fd) && fread(&c, 1, 1, fd) == 1 && c != '\x0d' && c != '\x0a')
      pubkey_len++;
    fseek(fd, 0L, 0);
    if (pubkey_len <= 1) {
      fclose(fd);
      return ssh2_err(session, (-16), "Invalid data in public key file");
    }
    pubkey = (session)->alloc(pubkey_len, &(session)->abstract);
    if (!pubkey) {
      fclose(fd);
      return ssh2_err(session, (-6), "Unable to allocate memory for public key data");
    }
    if (fread(pubkey, 1, pubkey_len, fd) != pubkey_len) {
      (session)->free(pubkey, &(session)->abstract);
      fclose(fd);
      return ssh2_err(session, (-16), "Unable to read public key from file");
    }
    fclose(fd);
  } else {
    if (!pubkeyblob || pubkeyblob_len <= 1)
      return ssh2_err(session, (-16), "Invalid/missing data in public key blob");
    pubkey_len = pubkeyblob_len;
    pubkey = (session)->alloc(pubkey_len, &(session)->abstract);
    if (!pubkey)
      return ssh2_err(session, (-6), "Unable to allocate memory for public key data");
    memcpy(pubkey, pubkeyblob, pubkey_len);
  }
  while (pubkey_len && ((*__ctype_b_loc())[(int)(((unsigned char)pubkey[pubkey_len - 1]))] & (unsigned short)_ISspace))
    pubkey_len.-;
  if (!pubkey_len) {
    (session)->free(pubkey, &(session)->abstract);
    return ssh2_err(session, (-16), "Missing public key data");
  }
  sp1 = memchr(pubkey, ' ', pubkey_len);
  if (!sp1) {
    (session)->free(pubkey, &(session)->abstract);
    return ssh2_err(session, (-16), "Invalid public key data");
  }
  sp1++;
  sp_len = sp1 > pubkey ? (sp1 - pubkey) : 0;
  sp2 = memchr(sp1, ' ', pubkey_len - sp_len);
  if (!sp2)
    sp2 = pubkey + pubkey_len;
  if (ssh2_base64_decode(session, &tmp, &tmp_len, sp1, sp2 - sp1)) {
    (session)->free(pubkey, &(session)->abstract);
    return ssh2_err(session, (-16), "Invalid key data, not base64 encoded");
  }
  if (!tmp_len) {
    (session)->free(pubkey, &(session)->abstract);
    (session)->free(tmp, &(session)->abstract);
    return ssh2_err(session, (-16), "Invalid key data, zero-length content");
  }
  *method = pubkey;
  method_len = sp1 - pubkey - 1;
  (*method)[method_len] = '\x00';
  if (method_len != strlen(*method)) {
    *method = ((void *)0);
    (session)->free(pubkey, &(session)->abstract);
    (session)->free(tmp, &(session)->abstract);
    return ssh2_err(session, (-16), "Invalid key data, method contains null byte");
  }
  *pubkeydata = (unsigned char *)tmp;
  *pubkeydata_len = tmp_len;
  return 0;
}

c_fn static int userauth_read_privkey(LIBSSH2_SESSION * session, const struct hostkey_method * * hostkey_method, void * * hostkey_abstract, const char * method, const char * privkeyfile, const char * privkeyblob, size_t privkeyblob_len, const char * passphrase) {
  const struct hostkey_method * * hostkey_methods_avail = ssh2_hostkey_methods();
  *hostkey_method = ((void *)0);
  *hostkey_abstract = ((void *)0);
  if (privkeyfile)
    do {
    } while (0);
  else
    if (!privkeyblob || !privkeyblob_len)
      return ssh2_err(session, (-16), "Missing private key blob");
  while (*hostkey_methods_avail && (*hostkey_methods_avail)->name) {
    if ((*hostkey_methods_avail)->initPEM && !strcmp((*hostkey_methods_avail)->name, method)) {
      *hostkey_method = *hostkey_methods_avail;
      break;
    }
    hostkey_methods_avail++;
  }
  if (!*hostkey_method)
    return ssh2_err(session, (-17), "No handler for specified private key");
  if ((*hostkey_method)->initPEM(session, privkeyfile, privkeyblob, privkeyblob_len, passphrase, hostkey_abstract))
    return ssh2_err(session, (-16), privkeyfile ? "Unable to initialize private key from file" : "Unable to initialize private key from memory");
  return 0;
}

c_struct privkey_info {
  const char * filename;
  const char * data;
  size_t data_len;
  const char * passphrase;
};

c_fn static int userauth_sign(LIBSSH2_SESSION * session, unsigned char * * sig, size_t * sig_len, const unsigned char * data, size_t data_len, void * * abstract) {
  struct privkey_info * pk_info = (struct privkey_info *)(*abstract);
  const struct hostkey_method * privkeyobj;
  void * hostkey_abstract;
  struct iovec datavec;
  int rc;
  rc = userauth_read_privkey(session, &privkeyobj, &hostkey_abstract, session->userauth_pblc_method, pk_info->filename, pk_info->data, pk_info->data_len, pk_info->passphrase);
  if (rc)
    return rc;
  if (!privkeyobj)
    return -1;
  do {
  } while (0);
  datavec.iov_base = ((void *)(uintptr_t)(const void *)(data));
  datavec.iov_len = data_len;
  if (privkeyobj->signv(session, sig, sig_len, 1, &datavec, &hostkey_abstract)) {
    if (privkeyobj->dtor)
      privkeyobj->dtor(session, &hostkey_abstract);
    return -1;
  }
  if (privkeyobj->dtor)
    privkeyobj->dtor(session, &hostkey_abstract);
  return 0;
}

c_fn int libssh2_sign_sk(LIBSSH2_SESSION * session, unsigned char * * sig, size_t * sig_len, const unsigned char * data, size_t data_len, void * * abstract) {
  int rc = (-12);
  LIBSSH2_PRIVKEY_SK * sk_info;
  LIBSSH2_SK_SIG_INFO sig_info = { 0, 0, 0, 0, 0, 0 };
  if (!session || !abstract || !*abstract)
    return (-39);
  sk_info = (LIBSSH2_PRIVKEY_SK *)(*abstract);
  if (!sk_info->handle_len)
    return (-12);
  rc = sk_info->sign_callback(session, &sig_info, data, data_len, sk_info->algorithm, sk_info->flags, sk_info->application, sk_info->key_handle, sk_info->handle_len, sk_info->orig_abstract);
  if (rc == 0 && sig_info.sig_r_len > 0 && sig_info.sig_r) {
    unsigned char * p = ((void *)0);
    if (sig_info.sig_s_len > 0 && sig_info.sig_s) {
      *sig_len = 4 + 5 + sig_info.sig_r_len + 5 + sig_info.sig_s_len + 5;
      *sig = (session)->alloc(*sig_len, &(session)->abstract);
      if (*sig) {
        unsigned char * x = *sig;
        p = *sig;
        ssh2_store_u32(&p, 0);
        if (ssh2_store_bignum_bytes(&p, sig_info.sig_r, sig_info.sig_r_len) && ssh2_store_bignum_bytes(&p, sig_info.sig_s, sig_info.sig_s_len)) {
          *sig_len = p - *sig;
          ssh2_store_u32(&x, (uint32_t)(*sig_len - 4));
        } else {
          do {
          } while (0);
          rc = (-55);
          do {
            (session)->free(*sig, &(session)->abstract);
            (*sig) = ((void *)0);
          } while (0);
          *sig_len = 0;
          p = ((void *)0);
        }
      } else {
        do {
        } while (0);
        rc = (-6);
      }
    } else {
      *sig_len = 4 + sig_info.sig_r_len + 1 + 4;
      *sig = (session)->alloc(*sig_len, &(session)->abstract);
      if (*sig) {
        p = *sig;
        ssh2_store_str(&p, sig_info.sig_r, sig_info.sig_r_len);
      } else {
        do {
        } while (0);
        rc = (-6);
      }
    }
    if (p) {
      *p = sig_info.flags;
      ++p;
      ssh2_store_u32(&p, sig_info.counter);
      *sig_len = p - *sig;
    }
    (session)->free(sig_info.sig_r, &(session)->abstract);
    if (sig_info.sig_s)
      (session)->free(sig_info.sig_s, &(session)->abstract);
  } else {
    do {
    } while (0);
    *sig_len = 0;
  }
  return rc;
}

c_fn static int userauth_hostbased_fromfile(LIBSSH2_SESSION * session, const char * username, size_t username_len, const char * pubkeyfile, const char * privkeyfile, const char * passphrase, const char * hostname, size_t hostname_len, const char * local_username, size_t local_username_len) {
  int rc;
  if (session->userauth_host_state == ssh2_NB_state_idle) {
    const struct hostkey_method * privkeyobj;
    unsigned char * pubkeydata = ((void *)0);
    unsigned char * sig = ((void *)0);
    size_t pubkeydata_len = 0;
    size_t sig_len = 0;
    size_t host_method_len;
    void * abstract;
    unsigned char buf[5];
    struct iovec datavec[4];
    memset(&session->userauth_host_packet_requirev_state, 0, (sizeof((session->userauth_host_packet_requirev_state))));
    if (pubkeyfile)
      rc = userauth_read_pubkey(session, &session->userauth_host_method, &pubkeydata, &pubkeydata_len, pubkeyfile, ((void *)0), 0);
    else
      rc = ssh2_pub_privkey(session, &session->userauth_host_method, &pubkeydata, &pubkeydata_len, privkeyfile, ((void *)0), 0, passphrase);
    if (rc)
      return rc;
    host_method_len = strlen(session->userauth_host_method);
    if (username_len > (35000 - 256) || host_method_len > (35000 - 256) || hostname_len > (35000 - 256) || local_username_len > (35000 - 256) || pubkeydata_len > (35000 - 256)) {
      do {
        (session)->free(session->userauth_host_method, &(session)->abstract);
        (session->userauth_host_method) = ((void *)0);
      } while (0);
      (session)->free(pubkeydata, &(session)->abstract);
      return ssh2_err(session, (-41), "Input parameter length too large");
    }
    session->userauth_host_packet_len = username_len + host_method_len + hostname_len + local_username_len + pubkeydata_len + 52;
    session->userauth_host_s = session->userauth_host_packet = (session)->alloc(4 + session->userauth_host_packet_len + 4 + host_method_len + 4 + pubkeydata_len, &(session)->abstract);
    if (!session->userauth_host_packet) {
      do {
        (session)->free(session->userauth_host_method, &(session)->abstract);
        (session->userauth_host_method) = ((void *)0);
      } while (0);
      (session)->free(pubkeydata, &(session)->abstract);
      return ssh2_err(session, (-6), "Out of memory");
    }
    *(session->userauth_host_s++) = 50;
    ssh2_store_str(&session->userauth_host_s, username, username_len);
    ssh2_store_str(&session->userauth_host_s, "ssh-connection", 14);
    ssh2_store_str(&session->userauth_host_s, "hostbased", 9);
    ssh2_store_str(&session->userauth_host_s, session->userauth_host_method, host_method_len);
    ssh2_store_str(&session->userauth_host_s, pubkeydata, pubkeydata_len);
    (session)->free(pubkeydata, &(session)->abstract);
    ssh2_store_str(&session->userauth_host_s, hostname, hostname_len);
    ssh2_store_str(&session->userauth_host_s, local_username, local_username_len);
    rc = userauth_read_privkey(session, &privkeyobj, &abstract, session->userauth_host_method, privkeyfile, ((void *)0), 0, passphrase);
    if (rc) {
      do {
        (session)->free(session->userauth_host_method, &(session)->abstract);
        (session->userauth_host_method) = ((void *)0);
      } while (0);
      do {
        (session)->free(session->userauth_host_packet, &(session)->abstract);
        (session->userauth_host_packet) = ((void *)0);
      } while (0);
      return rc;
    }
    ssh2_htonu32(buf, session->session_id_len);
    do {
    } while (0);
    datavec[0].iov_base = (void *)buf;
    datavec[0].iov_len = 4;
    datavec[1].iov_base = (void *)session->session_id;
    datavec[1].iov_len = session->session_id_len;
    datavec[2].iov_base = (void *)session->userauth_host_packet;
    datavec[2].iov_len = session->userauth_host_packet_len;
    if (privkeyobj && privkeyobj->signv && privkeyobj->signv(session, &sig, &sig_len, 3, datavec, &abstract)) {
      do {
        (session)->free(session->userauth_host_method, &(session)->abstract);
        (session->userauth_host_method) = ((void *)0);
      } while (0);
      do {
        (session)->free(session->userauth_host_packet, &(session)->abstract);
        (session->userauth_host_packet) = ((void *)0);
      } while (0);
      if (privkeyobj->dtor)
        privkeyobj->dtor(session, &abstract);
      return -1;
    }
    if (privkeyobj && privkeyobj->dtor)
      privkeyobj->dtor(session, &abstract);
    if (sig_len > pubkeydata_len) {
      unsigned char * newpacket;
      newpacket = ((session->userauth_host_packet) ? (session)->realloc(session->userauth_host_packet, 4 + session->userauth_host_packet_len + 4 + host_method_len + 4 + sig_len, &(session)->abstract) : (session)->alloc(4 + session->userauth_host_packet_len + 4 + host_method_len + 4 + sig_len, &(session)->abstract));
      if (!newpacket) {
        (session)->free(sig, &(session)->abstract);
        do {
          (session)->free(session->userauth_host_packet, &(session)->abstract);
          (session->userauth_host_packet) = ((void *)0);
        } while (0);
        do {
          (session)->free(session->userauth_host_method, &(session)->abstract);
          (session->userauth_host_method) = ((void *)0);
        } while (0);
        return ssh2_err(session, (-6), "Failed allocating additional space for userauth-hostbased packet");
      }
      session->userauth_host_packet = newpacket;
    }
    session->userauth_host_s = session->userauth_host_packet + session->userauth_host_packet_len;
    ssh2_store_u32(&session->userauth_host_s, (uint32_t)(4 + host_method_len + 4 + sig_len));
    ssh2_store_str(&session->userauth_host_s, session->userauth_host_method, host_method_len);
    do {
      (session)->free(session->userauth_host_method, &(session)->abstract);
      (session->userauth_host_method) = ((void *)0);
    } while (0);
    ssh2_store_str(&session->userauth_host_s, sig, sig_len);
    (session)->free(sig, &(session)->abstract);
    do {
    } while (0);
    session->userauth_host_state = ssh2_NB_state_created;
  }
  if (session->userauth_host_state == ssh2_NB_state_created) {
    rc = ssh2_transport_send(session, session->userauth_host_packet, session->userauth_host_s - session->userauth_host_packet, ((void *)0), 0);
    if (rc == (-37))
      return ssh2_err(session, (-37), "Would block");
    else
      if (rc) {
        do {
          (session)->free(session->userauth_host_packet, &(session)->abstract);
          (session->userauth_host_packet) = ((void *)0);
        } while (0);
        session->userauth_host_state = ssh2_NB_state_idle;
        return ssh2_err(session, (-7), "Unable to send userauth-hostbased request");
      }
    do {
      (session)->free(session->userauth_host_packet, &(session)->abstract);
      (session->userauth_host_packet) = ((void *)0);
    } while (0);
    session->userauth_host_state = ssh2_NB_state_sent;
  }
  if (session->userauth_host_state == ssh2_NB_state_sent) {
    static const unsigned char reply_codes[3] = { 52, 51, 0 };
    size_t data_len;
    rc = ssh2_packet_requirev(session, reply_codes, &session->userauth_host_data, &data_len, 0, ((void *)0), 0, &session->userauth_host_packet_requirev_state);
    if (rc == (-37))
      return ssh2_err(session, (-37), "Would block");
    session->userauth_host_state = ssh2_NB_state_idle;
    if (rc || data_len < 1)
      return ssh2_err(session, (-19), "Auth failed");
    if (session->userauth_host_data[0] == 52) {
      do {
      } while (0);
      do {
        (session)->free(session->userauth_host_data, &(session)->abstract);
        (session->userauth_host_data) = ((void *)0);
      } while (0);
      session->state |= 8;
      return 0;
    }
  }
  do {
    (session)->free(session->userauth_host_data, &(session)->abstract);
    (session->userauth_host_data) = ((void *)0);
  } while (0);
  return ssh2_err(session, (-19), "Invalid signature for supplied public key, or bad username/public key combination");
}

c_fn int libssh2_userauth_hostbased_fromfile_ex(LIBSSH2_SESSION * session, const char * username, unsigned int username_len, const char * pubkeyfile, const char * privkeyfile, const char * passphrase, const char * hostname, unsigned int hostname_len, const char * local_username, unsigned int local_username_len) {
  int rc;
  if (!session)
    return (-39);
  do {
    libssh2_int64_t entry_time = ssh2_now();
    do {
      (rc) = (userauth_hostbased_fromfile(session, username, username_len, pubkeyfile, privkeyfile, passphrase, hostname, hostname_len, local_username, local_username_len));
      if (((rc) != (-37)) || !(session) || !(session)->api_block_mode)
        break;
      (rc) = ssh2_wait_socket(session, entry_time);
    } while (!(rc));
  } while (0);
  return rc;
}

c_fn void ssh2_userauth_plain_method(char * method) {
  if (!strcmp("ssh-rsa-cert-v01@openssh.com", method))
    method[(sizeof(("ssh-rsa"))) - 1] = '\x00';
  else
    if (!strcmp("rsa-sha2-256-cert-v01@openssh.com", method) || !strcmp("rsa-sha2-512-cert-v01@openssh.com", method))
      method[(sizeof(("rsa-sha2-256"))) - 1] = '\x00';
    else
      if (!strcmp("ecdsa-sha2-nistp256-cert-v01@openssh.com", method) || !strcmp("ecdsa-sha2-nistp384-cert-v01@openssh.com", method) || !strcmp("ecdsa-sha2-nistp521-cert-v01@openssh.com", method))
        method[(sizeof(("ecdsa-sha2-nistp256"))) - 1] = '\x00';
      else
        if (!strcmp("ssh-ed25519-cert-v01@openssh.com", method))
          method[(sizeof(("ssh-ed25519"))) - 1] = '\x00';
        else
          if (!strcmp("sk-ecdsa-sha2-nistp256-cert-v01@openssh.com", method)) {
            static const char new_method[35] = "sk-ecdsa-sha2-nistp256@openssh.com";
            memcpy(method, new_method, (sizeof((new_method))));
          } else
            if (!strcmp("sk-ssh-ed25519-cert-v01@openssh.com", method)) {
              static const char new_method[27] = "sk-ssh-ed25519@openssh.com";
              memcpy(method, new_method, (sizeof((new_method))));
            }
}

c_fn static int userauth_is_version_less_than_78(const char * version) {
  const char * major_end = ((void *)0);
  const char * minor_end = ((void *)0);
  libssh2_int64_t major = 0;
  libssh2_int64_t minor = 0;
  if (!version)
    return 0;
  major_end = version;
  if (ssh2_str_number(&major_end, &major, 99, 10) || *major_end != '.')
    return 0;
  minor_end = major_end + 1;
  if (ssh2_str_number(&minor_end, &minor, 99, 10) || minor_end == major_end + 1)
    return 0;
  if ((major >= 1 && major <= 6) || (major == 7 && minor >= 0 && minor <= 7))
    return 1;
  return 0;
}

c_fn static const char * userauth_supported_key_sign_algs(const char * method) {
  if (!strcmp(method, "ssh-rsa") || !strcmp(method, "ssh-rsa-cert-v01@openssh.com")) {
    return "rsa-sha2-512,rsa-sha2-256";
  }
  return ((void *)0);
}

c_fn static int userauth_key_sign_algs(LIBSSH2_SESSION * session, char * * method) {
  static const char suffix[22] = "-cert-v01@openssh.com";
  static const char rsa_method[29] = "ssh-rsa-cert-v01@openssh.com";
  static const char remote_ver_pre[9] = "OpenSSH_";
  const char * s = ((void *)0);
  const char * a = ((void *)0);
  const char * match = ((void *)0);
  const char * p = ((void *)0);
  const char * f = ((void *)0);
  char * i = ((void *)0);
  size_t p_len = 0;
  size_t f_len = 0;
  int rc = 0;
  size_t match_len = 0;
  char * filtered_algs = ((void *)0);
  const char * remote_banner = ((void *)0);
  const char * supported_algs = userauth_supported_key_sign_algs(*method);
  if (!supported_algs || !session->server_sign_algorithms)
    return 0;
  remote_banner = libssh2_session_banner_get(session);
  if (remote_banner) {
    const char * remote_ver_start = strstr(remote_banner, remote_ver_pre);
    if (remote_ver_start) {
      const char * remote_ver = remote_ver_start + strlen(remote_ver_pre);
      int SSH_BUG_SIGTYPE = userauth_is_version_less_than_78(remote_ver);
      if (SSH_BUG_SIGTYPE && *method && !strcmp(*method, rsa_method))
        return 0;
    }
  }
  filtered_algs = (session)->alloc(strlen(session->server_sign_algorithms) + 1, &(session)->abstract);
  if (!filtered_algs) {
    rc = ssh2_err(session, (-6), "Unable to allocate filtered algs");
    return rc;
  }
  s = session->server_sign_algorithms;
  i = filtered_algs;
  while (s && *s) {
    p = strchr(s, ',');
    p_len = p ? (size_t)(p - s) : strlen(s);
    a = supported_algs;
    while (a && *a) {
      f = strchr(a, ',');
      f_len = f ? (size_t)(f - a) : strlen(a);
      if (f_len == p_len && !memcmp(a, s, p_len)) {
        if (i != filtered_algs) {
          memcpy(i, ",", 1);
          i += 1;
        }
        memcpy(i, s, p_len);
        i += p_len;
      }
      a = f ? (f + 1) : ((void *)0);
    }
    s = p ? (p + 1) : ((void *)0);
  }
  *i = '\x00';
  s = session->sign_algo_prefs ? session->sign_algo_prefs : supported_algs;
  while (s && *s && !match) {
    p = strchr(s, ',');
    p_len = p ? (size_t)(p - s) : strlen(s);
    a = filtered_algs;
    while (a && *a && !match) {
      f = strchr(a, ',');
      f_len = f ? (size_t)(f - a) : strlen(a);
      if (f_len == p_len && !memcmp(a, s, p_len)) {
        match = s;
        match_len = p_len;
      } else
        a = f ? (f + 1) : ((void *)0);
    }
    s = p ? (p + 1) : ((void *)0);
  }
  if (match) {
    if (*method && !strcmp(*method, rsa_method)) {
      (session)->free(*method, &(session)->abstract);
      *method = (session)->alloc(match_len + (sizeof((suffix))), &(session)->abstract);
      if (*method) {
        memcpy(*method, match, match_len);
        memcpy(*method + match_len, suffix, (sizeof((suffix))));
      }
    } else {
      if (*method)
        (session)->free(*method, &(session)->abstract);
      *method = (session)->alloc(match_len + 1, &(session)->abstract);
      if (*method) {
        memcpy(*method, match, match_len);
        (*method)[match_len] = '\x00';
      }
    }
    if (!*method)
      rc = ssh2_err(session, (-6), "Unable to allocate key method upgrade");
  } else
    rc = ssh2_err(session, (-17), "No signing signature matched");
  (session)->free(filtered_algs, &(session)->abstract);
  return rc;
}

c_fn int ssh2_userauth_publickey(LIBSSH2_SESSION * session, const char * username, size_t username_len, const unsigned char * pubkeydata, size_t pubkeydata_len, int (*sign_callback)(LIBSSH2_SESSION *, unsigned char * *, size_t *, const unsigned char *, size_t, void * *), void * abstract) {
  unsigned char reply_codes[4] = { 52, 51, 60, 0 };
  int rc;
  unsigned char * s;
  int auth_attempts = 0;
  size_t method_len;
  retry_auth:
  auth_attempts++;
  if (session->userauth_pblc_state == ssh2_NB_state_idle) {
    if (pubkeydata_len < 4) {
      if (session->userauth_pblc_method)
        do {
          (session)->free(session->userauth_pblc_method, &(session)->abstract);
          (session->userauth_pblc_method) = ((void *)0);
        } while (0);
      return ssh2_err(session, (-19), "Invalid public key, too short");
    }
    if (username_len > (35000 - 256) || pubkeydata_len > (35000 - 256)) {
      if (session->userauth_pblc_method)
        do {
          (session)->free(session->userauth_pblc_method, &(session)->abstract);
          (session->userauth_pblc_method) = ((void *)0);
        } while (0);
      return ssh2_err(session, (-41), "Username or public key length too large");
    }
    memset(&session->userauth_pblc_packet_requirev_state, 0, (sizeof((session->userauth_pblc_packet_requirev_state))));
    if (!session->userauth_pblc_method) {
      method_len = ssh2_ntohu32(pubkeydata);
      if (method_len == 0 || method_len > (35000 - 256) || method_len > pubkeydata_len - 4)
        return ssh2_err(session, (-41), "Invalid public key");
      session->userauth_pblc_method = (session)->alloc(method_len + 1, &(session)->abstract);
      if (!session->userauth_pblc_method)
        return ssh2_err(session, (-6), "Unable to allocate memory for public key data");
      memcpy(session->userauth_pblc_method, pubkeydata + 4, method_len);
      session->userauth_pblc_method[method_len] = '\x00';
      if (method_len != strlen(session->userauth_pblc_method)) {
        do {
          (session)->free(session->userauth_pblc_method, &(session)->abstract);
          (session->userauth_pblc_method) = ((void *)0);
        } while (0);
        return ssh2_err(session, (-34), "Public key method contains null byte");
      }
    }
    if (auth_attempts == 1) {
      rc = userauth_key_sign_algs(session, &session->userauth_pblc_method);
      if (rc) {
        do {
          (session)->free(session->userauth_pblc_method, &(session)->abstract);
          (session->userauth_pblc_method) = ((void *)0);
        } while (0);
        return rc;
      }
    }
    if (session->userauth_pblc_method && *session->userauth_pblc_method) {
      do {
      } while (0);
      method_len = strlen(session->userauth_pblc_method);
    } else
      method_len = 0;
    session->userauth_pblc_packet_len = username_len + method_len + pubkeydata_len + 45;
    session->userauth_pblc_packet = s = (session)->alloc(4 + session->userauth_pblc_packet_len + 4 + method_len + 4 + pubkeydata_len, &(session)->abstract);
    if (!session->userauth_pblc_packet) {
      do {
        (session)->free(session->userauth_pblc_method, &(session)->abstract);
        (session->userauth_pblc_method) = ((void *)0);
      } while (0);
      return ssh2_err(session, (-6), "Out of memory");
    }
    *s++ = 50;
    ssh2_store_str(&s, username, username_len);
    ssh2_store_str(&s, "ssh-connection", 14);
    ssh2_store_str(&s, "publickey", 9);
    session->userauth_pblc_b = s;
    *s++ = 0;
    ssh2_store_str(&s, session->userauth_pblc_method, method_len);
    ssh2_store_str(&s, pubkeydata, pubkeydata_len);
    do {
    } while (0);
    session->userauth_pblc_state = ssh2_NB_state_created;
  }
  if (session->userauth_pblc_state == ssh2_NB_state_created) {
    rc = ssh2_transport_send(session, session->userauth_pblc_packet, session->userauth_pblc_packet_len, ((void *)0), 0);
    if (rc == (-37))
      return ssh2_err(session, (-37), "Would block");
    else
      if (rc) {
        do {
          (session)->free(session->userauth_pblc_packet, &(session)->abstract);
          (session->userauth_pblc_packet) = ((void *)0);
        } while (0);
        do {
          (session)->free(session->userauth_pblc_method, &(session)->abstract);
          (session->userauth_pblc_method) = ((void *)0);
        } while (0);
        session->userauth_pblc_state = ssh2_NB_state_idle;
        return ssh2_err(session, (-7), "Unable to send userauth-publickey request");
      }
    session->userauth_pblc_state = ssh2_NB_state_sent;
  }
  if (session->userauth_pblc_state == ssh2_NB_state_sent) {
    rc = ssh2_packet_requirev(session, reply_codes, &session->userauth_pblc_data, &session->userauth_pblc_data_len, 0, ((void *)0), 0, &session->userauth_pblc_packet_requirev_state);
    if (rc == (-37))
      return ssh2_err(session, (-37), "Would block");
    else
      if (rc || session->userauth_pblc_data_len < 1) {
        do {
          (session)->free(session->userauth_pblc_packet, &(session)->abstract);
          (session->userauth_pblc_packet) = ((void *)0);
        } while (0);
        do {
          (session)->free(session->userauth_pblc_method, &(session)->abstract);
          (session->userauth_pblc_method) = ((void *)0);
        } while (0);
        session->userauth_pblc_state = ssh2_NB_state_idle;
        return ssh2_err(session, (-19), "Waiting for USERAUTH response");
      }
    if (session->userauth_pblc_data[0] == 52) {
      do {
      } while (0);
      do {
        (session)->free(session->userauth_pblc_data, &(session)->abstract);
        (session->userauth_pblc_data) = ((void *)0);
      } while (0);
      do {
        (session)->free(session->userauth_pblc_packet, &(session)->abstract);
        (session->userauth_pblc_packet) = ((void *)0);
      } while (0);
      do {
        (session)->free(session->userauth_pblc_method, &(session)->abstract);
        (session->userauth_pblc_method) = ((void *)0);
      } while (0);
      session->state |= 8;
      session->userauth_pblc_state = ssh2_NB_state_idle;
      return 0;
    }
    if (session->userauth_pblc_data[0] == 51) {
      do {
        (session)->free(session->userauth_pblc_data, &(session)->abstract);
        (session->userauth_pblc_data) = ((void *)0);
      } while (0);
      do {
        (session)->free(session->userauth_pblc_packet, &(session)->abstract);
        (session->userauth_pblc_packet) = ((void *)0);
      } while (0);
      do {
        (session)->free(session->userauth_pblc_method, &(session)->abstract);
        (session->userauth_pblc_method) = ((void *)0);
      } while (0);
      session->userauth_pblc_state = ssh2_NB_state_idle;
      return ssh2_err(session, (-18), "Username/PublicKey combination invalid");
    }
    do {
      (session)->free(session->userauth_pblc_data, &(session)->abstract);
      (session->userauth_pblc_data) = ((void *)0);
    } while (0);
    *session->userauth_pblc_b = 1;
    session->userauth_pblc_state = ssh2_NB_state_sent1;
  }
  if (session->userauth_pblc_state == ssh2_NB_state_sent1) {
    unsigned char * buf;
    unsigned char * sig = ((void *)0);
    size_t sig_len;
    s = buf = (session)->alloc(4 + session->session_id_len + session->userauth_pblc_packet_len, &(session)->abstract);
    if (!buf) {
      do {
        (session)->free(session->userauth_pblc_method, &(session)->abstract);
        (session->userauth_pblc_method) = ((void *)0);
      } while (0);
      do {
        (session)->free(session->userauth_pblc_packet, &(session)->abstract);
        (session->userauth_pblc_packet) = ((void *)0);
      } while (0);
      session->userauth_pblc_state = ssh2_NB_state_idle;
      return ssh2_err(session, (-6), "Unable to allocate memory for userauth-publickey signed data");
    }
    ssh2_store_str(&s, session->session_id, session->session_id_len);
    memcpy(s, session->userauth_pblc_packet, session->userauth_pblc_packet_len);
    s += session->userauth_pblc_packet_len;
    rc = sign_callback(session, &sig, &sig_len, buf, s - buf, abstract);
    (session)->free(buf, &(session)->abstract);
    if (rc == (-37))
      return ssh2_err(session, (-37), "Would block");
    else
      if (rc == (-51) && auth_attempts == 1) {
        do {
          (session)->free(session->userauth_pblc_method, &(session)->abstract);
          (session->userauth_pblc_method) = ((void *)0);
        } while (0);
        do {
          (session)->free(session->userauth_pblc_packet, &(session)->abstract);
          (session->userauth_pblc_packet) = ((void *)0);
        } while (0);
        session->userauth_pblc_state = ssh2_NB_state_idle;
        goto retry_auth;
      } else
        if (rc) {
          do {
            (session)->free(session->userauth_pblc_method, &(session)->abstract);
            (session->userauth_pblc_method) = ((void *)0);
          } while (0);
          do {
            (session)->free(session->userauth_pblc_packet, &(session)->abstract);
            (session->userauth_pblc_packet) = ((void *)0);
          } while (0);
          session->userauth_pblc_state = ssh2_NB_state_idle;
          return ssh2_err(session, (-19), "Callback returned error");
        }
    if (!sig) {
      do {
        (session)->free(session->userauth_pblc_method, &(session)->abstract);
        (session->userauth_pblc_method) = ((void *)0);
      } while (0);
      do {
        (session)->free(session->userauth_pblc_packet, &(session)->abstract);
        (session->userauth_pblc_packet) = ((void *)0);
      } while (0);
      session->userauth_pblc_state = ssh2_NB_state_idle;
      return ssh2_err(session, (-19), "Callback did not return signature");
    }
    if (sig_len > pubkeydata_len) {
      unsigned char * newpckt;
      newpckt = ((session->userauth_pblc_packet) ? (session)->realloc(session->userauth_pblc_packet, 4 + session->userauth_pblc_packet_len + 4 + strlen(session->userauth_pblc_method) + 4 + sig_len, &(session)->abstract) : (session)->alloc(4 + session->userauth_pblc_packet_len + 4 + strlen(session->userauth_pblc_method) + 4 + sig_len, &(session)->abstract));
      if (!newpckt) {
        (session)->free(sig, &(session)->abstract);
        do {
          (session)->free(session->userauth_pblc_packet, &(session)->abstract);
          (session->userauth_pblc_packet) = ((void *)0);
        } while (0);
        do {
          (session)->free(session->userauth_pblc_method, &(session)->abstract);
          (session->userauth_pblc_method) = ((void *)0);
        } while (0);
        session->userauth_pblc_state = ssh2_NB_state_idle;
        return ssh2_err(session, (-6), "Failed allocating additional space for userauth-publickey packet");
      }
      session->userauth_pblc_packet = newpckt;
    }
    s = session->userauth_pblc_packet + session->userauth_pblc_packet_len;
    session->userauth_pblc_b = ((void *)0);
    ssh2_userauth_plain_method(session->userauth_pblc_method);
    method_len = strlen(session->userauth_pblc_method);
    if (!strcmp(session->userauth_pblc_method, "sk-ecdsa-sha2-nistp256@openssh.com") || !strcmp(session->userauth_pblc_method, "sk-ssh-ed25519@openssh.com")) {
      ssh2_store_u32(&s, (uint32_t)(4 + method_len + sig_len));
      ssh2_store_str(&s, session->userauth_pblc_method, method_len);
      memcpy(s, sig, sig_len);
      s += sig_len;
    } else {
      ssh2_store_u32(&s, (uint32_t)(4 + method_len + 4 + sig_len));
      ssh2_store_str(&s, session->userauth_pblc_method, method_len);
      ssh2_store_str(&s, sig, sig_len);
    }
    do {
      (session)->free(session->userauth_pblc_method, &(session)->abstract);
      (session->userauth_pblc_method) = ((void *)0);
    } while (0);
    (session)->free(sig, &(session)->abstract);
    do {
    } while (0);
    session->userauth_pblc_s = s;
    session->userauth_pblc_state = ssh2_NB_state_sent2;
  }
  if (session->userauth_pblc_state == ssh2_NB_state_sent2) {
    rc = ssh2_transport_send(session, session->userauth_pblc_packet, session->userauth_pblc_s - session->userauth_pblc_packet, ((void *)0), 0);
    if (rc == (-37))
      return ssh2_err(session, (-37), "Would block");
    else
      if (rc) {
        do {
          (session)->free(session->userauth_pblc_packet, &(session)->abstract);
          (session->userauth_pblc_packet) = ((void *)0);
        } while (0);
        session->userauth_pblc_state = ssh2_NB_state_idle;
        return ssh2_err(session, (-7), "Unable to send userauth-publickey request");
      }
    do {
      (session)->free(session->userauth_pblc_packet, &(session)->abstract);
      (session->userauth_pblc_packet) = ((void *)0);
    } while (0);
    session->userauth_pblc_state = ssh2_NB_state_sent3;
  }
  reply_codes[2] = 0;
  rc = ssh2_packet_requirev(session, reply_codes, &session->userauth_pblc_data, &session->userauth_pblc_data_len, 0, ((void *)0), 0, &session->userauth_pblc_packet_requirev_state);
  if (rc == (-37))
    return ssh2_err(session, (-37), "Would block waiting for publickey USERAUTH response");
  else
    if (rc || session->userauth_pblc_data_len < 1) {
      session->userauth_pblc_state = ssh2_NB_state_idle;
      return ssh2_err(session, (-19), "Waiting for publickey USERAUTH response");
    }
  if (session->userauth_pblc_data[0] == 52) {
    do {
    } while (0);
    do {
      (session)->free(session->userauth_pblc_data, &(session)->abstract);
      (session->userauth_pblc_data) = ((void *)0);
    } while (0);
    session->state |= 8;
    session->userauth_pblc_state = ssh2_NB_state_idle;
    return 0;
  }
  do {
    (session)->free(session->userauth_pblc_data, &(session)->abstract);
    (session->userauth_pblc_data) = ((void *)0);
  } while (0);
  session->userauth_pblc_state = ssh2_NB_state_idle;
  return ssh2_err(session, (-19), "Invalid signature for supplied public key, or bad username/public key combination");
}

c_fn static int userauth_publickey(LIBSSH2_SESSION * session, const char * username, size_t username_len, const char * pubkeyfile, const char * pubkeyblob, size_t pubkeyblob_len, const char * privkeyfile, const char * privkeyblob, size_t privkeyblob_len, const char * passphrase) {
  unsigned char * pubkeydata = ((void *)0);
  size_t pubkeydata_len = 0;
  struct privkey_info privkey_info;
  void * abstract = &privkey_info;
  int rc;
  privkey_info.filename = privkeyfile;
  privkey_info.data = privkeyblob;
  privkey_info.data_len = privkeyblob_len;
  privkey_info.passphrase = passphrase;
  if (session->userauth_pblc_state == ssh2_NB_state_idle) {
    if (pubkeyfile || (pubkeyblob && pubkeyblob_len))
      rc = userauth_read_pubkey(session, &session->userauth_pblc_method, &pubkeydata, &pubkeydata_len, pubkeyfile, pubkeyblob, pubkeyblob_len);
    else
      if (privkeyfile || (privkeyblob && privkeyblob_len))
        rc = ssh2_pub_privkey(session, &session->userauth_pblc_method, &pubkeydata, &pubkeydata_len, privkeyfile, privkeyblob, privkeyblob_len, passphrase);
      else
        return ssh2_err(session, (-16), "Invalid data in public and private key.");
    if (rc)
      return rc;
  }
  rc = ssh2_userauth_publickey(session, username, username_len, pubkeydata, pubkeydata_len, userauth_sign, &abstract);
  if (pubkeydata)
    (session)->free(pubkeydata, &(session)->abstract);
  return rc;
}

c_fn int libssh2_userauth_publickey_frommemory(LIBSSH2_SESSION * session, const char * username, size_t username_len, const char * pubkeyblob, size_t pubkeyblob_len, const char * privkeyblob, size_t privkeyblob_len, const char * passphrase) {
  int rc;
  if (!session)
    return (-39);
  if (!passphrase)
    passphrase = "";
  do {
    libssh2_int64_t entry_time = ssh2_now();
    do {
      (rc) = (userauth_publickey(session, username, username_len, ((void *)0), pubkeyblob, pubkeyblob_len, ((void *)0), privkeyblob, privkeyblob_len, passphrase));
      if (((rc) != (-37)) || !(session) || !(session)->api_block_mode)
        break;
      (rc) = ssh2_wait_socket(session, entry_time);
    } while (!(rc));
  } while (0);
  return rc;
}

c_fn int libssh2_userauth_publickey_fromfile_ex(LIBSSH2_SESSION * session, const char * username, unsigned int username_len, const char * pubkeyfile, const char * privkeyfile, const char * passphrase) {
  int rc;
  if (!session)
    return (-39);
  if (!passphrase)
    passphrase = "";
  do {
    libssh2_int64_t entry_time = ssh2_now();
    do {
      (rc) = (userauth_publickey(session, username, username_len, pubkeyfile, ((void *)0), 0, privkeyfile, ((void *)0), 0, passphrase));
      if (((rc) != (-37)) || !(session) || !(session)->api_block_mode)
        break;
      (rc) = ssh2_wait_socket(session, entry_time);
    } while (!(rc));
  } while (0);
  return rc;
}

c_fn int libssh2_userauth_publickey(LIBSSH2_SESSION * session, const char * username, const unsigned char * pubkeydata, size_t pubkeydata_len, int (*sign_callback)(LIBSSH2_SESSION *, unsigned char * *, size_t *, const unsigned char *, size_t, void * *), void * * abstract) {
  int rc;
  if (!session)
    return (-39);
  do {
    libssh2_int64_t entry_time = ssh2_now();
    do {
      (rc) = (ssh2_userauth_publickey(session, username, strlen(username), pubkeydata, pubkeydata_len, sign_callback, abstract));
      if (((rc) != (-37)) || !(session) || !(session)->api_block_mode)
        break;
      (rc) = ssh2_wait_socket(session, entry_time);
    } while (!(rc));
  } while (0);
  return rc;
}

c_fn static int userauth_keyboard_interactive(LIBSSH2_SESSION * session, const char * username, unsigned int username_len, void (*response_callback)(const char *, int, const char *, int, int, const LIBSSH2_USERAUTH_KBDINT_PROMPT *, LIBSSH2_USERAUTH_KBDINT_RESPONSE *, void * *)) {
  static const unsigned char reply_codes[4] = { 52, 51, 60, 0 };
  int rc;
  unsigned char * s;
  unsigned int i;
  size_t packet_len;
  if (session->userauth_kybd_state == ssh2_NB_state_idle) {
    session->userauth_kybd_auth_name = ((void *)0);
    session->userauth_kybd_auth_instruction = ((void *)0);
    session->userauth_kybd_num_prompts = 0;
    session->userauth_kybd_auth_failure = 1;
    session->userauth_kybd_prompts = ((void *)0);
    session->userauth_kybd_responses = ((void *)0);
    memset(&session->userauth_kybd_packet_requirev_state, 0, (sizeof((session->userauth_kybd_packet_requirev_state))));
    if (username_len > (35000 - 256))
      return ssh2_err(session, (-41), "Username too long");
    packet_len = 1 + 4 + username_len + 4 + 14 + 4 + 20 + 4 + 0 + 4 + 0;
    session->userauth_kybd_packet_len = 0;
    session->userauth_kybd_data = s = (session)->alloc(packet_len, &(session)->abstract);
    if (!s)
      return ssh2_err(session, (-6), "Unable to allocate memory for keyboard-interactive authentication");
    session->userauth_kybd_packet_len = packet_len;
    *s++ = 50;
    ssh2_store_str(&s, username, username_len);
    ssh2_store_str(&s, "ssh-connection", (sizeof(("ssh-connection"))) - 1);
    ssh2_store_str(&s, "keyboard-interactive", (sizeof(("keyboard-interactive"))) - 1);
    ssh2_store_u32(&s, 0);
    ssh2_store_u32(&s, 0);
    do {
    } while (0);
    session->userauth_kybd_state = ssh2_NB_state_created;
  }
  if (session->userauth_kybd_state == ssh2_NB_state_created) {
    rc = ssh2_transport_send(session, session->userauth_kybd_data, session->userauth_kybd_packet_len, ((void *)0), 0);
    if (rc == (-37))
      return ssh2_err(session, (-37), "Would block");
    else
      if (rc) {
        do {
          (session)->free(session->userauth_kybd_data, &(session)->abstract);
          (session->userauth_kybd_data) = ((void *)0);
        } while (0);
        session->userauth_kybd_state = ssh2_NB_state_idle;
        return ssh2_err(session, (-7), "Unable to send keyboard-interactive request");
      }
    do {
      (session)->free(session->userauth_kybd_data, &(session)->abstract);
      (session->userauth_kybd_data) = ((void *)0);
    } while (0);
    session->userauth_kybd_state = ssh2_NB_state_sent;
  }
  for (; ; ) {
    if (session->userauth_kybd_state == ssh2_NB_state_sent) {
      rc = ssh2_packet_requirev(session, reply_codes, &session->userauth_kybd_data, &session->userauth_kybd_data_len, 0, ((void *)0), 0, &session->userauth_kybd_packet_requirev_state);
      if (rc == (-37))
        return ssh2_err(session, (-37), "Would block");
      else
        if (rc || session->userauth_kybd_data_len < 1) {
          session->userauth_kybd_state = ssh2_NB_state_idle;
          return ssh2_err(session, (-18), "Waiting for keyboard USERAUTH response");
        }
      if (session->userauth_kybd_data[0] == 52) {
        do {
        } while (0);
        do {
          (session)->free(session->userauth_kybd_data, &(session)->abstract);
          (session->userauth_kybd_data) = ((void *)0);
        } while (0);
        session->state |= 8;
        session->userauth_kybd_state = ssh2_NB_state_idle;
        return 0;
      }
      if (session->userauth_kybd_data[0] == 51) {
        do {
        } while (0);
        do {
          (session)->free(session->userauth_kybd_data, &(session)->abstract);
          (session->userauth_kybd_data) = ((void *)0);
        } while (0);
        session->userauth_kybd_state = ssh2_NB_state_idle;
        return ssh2_err(session, (-18), "Authentication failed (keyboard-interactive)");
      }
      if (userauth_keyboard_interactive_decode_info_request(session) < 0)
        goto cleanup;
      response_callback((const char *)session->userauth_kybd_auth_name, (int)session->userauth_kybd_auth_name_len, (const char *)session->userauth_kybd_auth_instruction, (int)session->userauth_kybd_auth_instruction_len, session->userauth_kybd_num_prompts, session->userauth_kybd_prompts, session->userauth_kybd_responses, &session->abstract);
      do {
      } while (0);
      packet_len = 1 + 4;
      for (i = 0; i < session->userauth_kybd_num_prompts; i++) {
        if (session->userauth_kybd_responses[i].length <= ((18446744073709551615UL) - 4 - packet_len))
          packet_len += 4 + (size_t)session->userauth_kybd_responses[i].length;
        else {
          ssh2_err(session, (-41), "keyboard-interactive response packet too large");
          goto cleanup;
        }
      }
      (session)->free(session->userauth_kybd_data, &(session)->abstract);
      session->userauth_kybd_packet_len = 0;
      session->userauth_kybd_data = s = (session)->alloc(packet_len, &(session)->abstract);
      if (!s) {
        ssh2_err(session, (-6), "Unable to allocate memory for keyboard-interactive response packet");
        goto cleanup;
      }
      session->userauth_kybd_packet_len = packet_len;
      *s = 61;
      s++;
      ssh2_store_u32(&s, session->userauth_kybd_num_prompts);
      for (i = 0; i < session->userauth_kybd_num_prompts; i++)
        ssh2_store_str(&s, session->userauth_kybd_responses[i].text, session->userauth_kybd_responses[i].length);
      session->userauth_kybd_state = ssh2_NB_state_sent1;
    }
    if (session->userauth_kybd_state == ssh2_NB_state_sent1) {
      rc = ssh2_transport_send(session, session->userauth_kybd_data, session->userauth_kybd_packet_len, ((void *)0), 0);
      if (rc == (-37))
        return ssh2_err(session, (-37), "Would block");
      if (rc) {
        ssh2_err(session, (-7), "Unable to send keyboard-interactive response");
        goto cleanup;
      }
      session->userauth_kybd_auth_failure = 0;
    }
    cleanup:
    do {
      (session)->free(session->userauth_kybd_data, &(session)->abstract);
      (session->userauth_kybd_data) = ((void *)0);
    } while (0);
    if (session->userauth_kybd_prompts)
      for (i = 0; i < session->userauth_kybd_num_prompts; i++)
        do {
          (session)->free(session->userauth_kybd_prompts[i].text, &(session)->abstract);
          (session->userauth_kybd_prompts[i].text) = ((void *)0);
        } while (0);
    if (session->userauth_kybd_responses)
      for (i = 0; i < session->userauth_kybd_num_prompts; i++)
        do {
          (session)->free(session->userauth_kybd_responses[i].text, &(session)->abstract);
          (session->userauth_kybd_responses[i].text) = ((void *)0);
        } while (0);
    if (session->userauth_kybd_prompts)
      do {
        (session)->free(session->userauth_kybd_prompts, &(session)->abstract);
        (session->userauth_kybd_prompts) = ((void *)0);
      } while (0);
    if (session->userauth_kybd_responses)
      do {
        (session)->free(session->userauth_kybd_responses, &(session)->abstract);
        (session->userauth_kybd_responses) = ((void *)0);
      } while (0);
    if (session->userauth_kybd_auth_name)
      do {
        (session)->free(session->userauth_kybd_auth_name, &(session)->abstract);
        (session->userauth_kybd_auth_name) = ((void *)0);
      } while (0);
    if (session->userauth_kybd_auth_instruction)
      do {
        (session)->free(session->userauth_kybd_auth_instruction, &(session)->abstract);
        (session->userauth_kybd_auth_instruction) = ((void *)0);
      } while (0);
    if (session->userauth_kybd_auth_failure) {
      session->userauth_kybd_state = ssh2_NB_state_idle;
      return -1;
    }
    session->userauth_kybd_state = ssh2_NB_state_sent;
  }
}

c_fn int libssh2_userauth_keyboard_interactive_ex(LIBSSH2_SESSION * session, const char * username, unsigned int username_len, void (*response_callback)(const char *, int, const char *, int, int, const LIBSSH2_USERAUTH_KBDINT_PROMPT *, LIBSSH2_USERAUTH_KBDINT_RESPONSE *, void * *)) {
  int rc;
  if (!session)
    return (-39);
  do {
    libssh2_int64_t entry_time = ssh2_now();
    do {
      (rc) = (userauth_keyboard_interactive(session, username, username_len, response_callback));
      if (((rc) != (-37)) || !(session) || !(session)->api_block_mode)
        break;
      (rc) = ssh2_wait_socket(session, entry_time);
    } while (!(rc));
  } while (0);
  return rc;
}

c_fn int libssh2_userauth_publickey_sk(LIBSSH2_SESSION * session, const char * username, size_t username_len, const unsigned char * publickeydata, size_t publickeydata_len, const char * privkeyblob, size_t privkeyblob_len, const char * passphrase, int (*sign_callback)(LIBSSH2_SESSION *, LIBSSH2_SK_SIG_INFO *, const unsigned char *, size_t, int, uint8_t, const char *, const unsigned char *, size_t, void * *), void * * abstract) {
  int rc = 0;
  char * tmp_method = ((void *)0);
  unsigned char * tmp_publickeydata = ((void *)0);
  size_t tmp_publickeydata_len = 0;
  unsigned char * pubkeydata = ((void *)0);
  size_t pubkeydata_len = 0;
  LIBSSH2_PRIVKEY_SK sk_info = { 0, 0, 0, 0, 0, 0, 0 };
  void * sign_abstract = &sk_info;
  if (!session)
    return (-39);
  sk_info.sign_callback = sign_callback;
  sk_info.orig_abstract = abstract;
  if (privkeyblob_len && privkeyblob) {
    if (ssh2_sk_pubkey(session, &tmp_method, &tmp_publickeydata, &tmp_publickeydata_len, &sk_info.algorithm, &sk_info.flags, &sk_info.application, &sk_info.key_handle, &sk_info.handle_len, ((void *)0), privkeyblob, privkeyblob_len, passphrase))
      return ssh2_err(session, (-16), "Unable to extract public key from private key.");
    else
      if (publickeydata_len == 0 || !publickeydata) {
        if (session->userauth_pblc_state == ssh2_NB_state_idle) {
          do {
            (session)->free(session->userauth_pblc_method, &(session)->abstract);
            (session->userauth_pblc_method) = ((void *)0);
          } while (0);
          session->userauth_pblc_method = tmp_method;
        } else
          if (tmp_method)
            (session)->free(tmp_method, &(session)->abstract);
        pubkeydata_len = tmp_publickeydata_len;
        pubkeydata = tmp_publickeydata;
      } else {
        if (tmp_method)
          (session)->free(tmp_method, &(session)->abstract);
        if (session->userauth_pblc_state == ssh2_NB_state_idle) {
          do {
            (session)->free(session->userauth_pblc_method, &(session)->abstract);
            (session->userauth_pblc_method) = ((void *)0);
          } while (0);
          rc = userauth_read_pubkey(session, &session->userauth_pblc_method, &pubkeydata, &pubkeydata_len, ((void *)0), (const char *)publickeydata, publickeydata_len);
        } else {
          char * ignored_method = ((void *)0);
          rc = userauth_read_pubkey(session, &ignored_method, &pubkeydata, &pubkeydata_len, ((void *)0), (const char *)publickeydata, publickeydata_len);
          if (ignored_method)
            (session)->free(ignored_method, &(session)->abstract);
        }
      }
  } else
    return ssh2_err(session, (-16), "Invalid data in public and private key.");
  if (rc == 0) {
    rc = ssh2_userauth_publickey(session, username, username_len, pubkeydata, pubkeydata_len, libssh2_sign_sk, &sign_abstract);
    while (rc == (-37))
      rc = ssh2_userauth_publickey(session, username, username_len, pubkeydata, pubkeydata_len, libssh2_sign_sk, &sign_abstract);
  }
  if (pubkeydata && pubkeydata != tmp_publickeydata)
    (session)->free(pubkeydata, &(session)->abstract);
  if (tmp_publickeydata)
    (session)->free(tmp_publickeydata, &(session)->abstract);
  if (sk_info.key_handle)
    (session)->free(((void *)(uintptr_t)(const void *)(sk_info.key_handle)), &(session)->abstract);
  if (sk_info.application)
    (session)->free(((void *)(uintptr_t)(const void *)(sk_info.application)), &(session)->abstract);
  return rc;
}

c_tu_end sourceTU

end Libssh2.Userauth
