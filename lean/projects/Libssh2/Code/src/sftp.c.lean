import C99.DSL
import Libssh2.Contract

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace Libssh2.Sftp

open C99 Machine C99.Spec Libssh2.Spec

abbrev OptSftpRd (tags : TypeEnv) (m : Mem) (p : Val) : Prop :=
  OptStructObj tags m "_LIBSSH2_SFTP" p
abbrev SftpGetChanPost (tags : TypeEnv) (m : Mem) (p r : Val) : Prop :=
  OptFieldVal tags m "_LIBSSH2_SFTP" ["channel"] .null p r
abbrev SftpLastErrPost (tags : TypeEnv) (m : Mem) (p : Val) (r : UInt64) : Prop :=
  (p = .null ∧ r = 0) ∨
  (p ≠ .null ∧ ∃ v : BitVec 32, readPath? tags m p "_LIBSSH2_SFTP" ["last_errno"] = some (.int .u32 v) ∧
    r.toNat = v.toNat)
abbrev SftpTellPost (tags : TypeEnv) (m : Mem) (p : Val) (r : UInt64) : Prop :=
  OptFieldVal tags m "_LIBSSH2_SFTP_HANDLE" ["u", "file", "offset"] (.int .u64 0) p (.int .u64 r.toBitVec)

c_spec_lib C99.Spec
c_spec_pred opt_sftp_rd [tags, m] := Libssh2.Sftp.OptSftpRd
c_spec_pred opt_sftp_file [tags, m] := Libssh2.Spec.OptSftpFile
c_spec_pred sftp_get_chan_post [tags, m'] := Libssh2.Sftp.SftpGetChanPost
c_spec_pred sftp_last_err_post [tags, m'] := Libssh2.Sftp.SftpLastErrPost
c_spec_pred sftp_tell_post [tags, m'] := Libssh2.Sftp.SftpTellPost

c_tu_begin sourceTU "src/sftp.c"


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
c_proto int libssh2_session_last_errno(LIBSSH2_SESSION * session);

c_proto unsigned long libssh2_channel_window_read_ex(LIBSSH2_CHANNEL * channel, unsigned long * read_avail, unsigned long * window_size_initial);

c_proto int libssh2_channel_flush_ex(LIBSSH2_CHANNEL * channel, int streamid);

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
c_pp "#pragma clang diagnostic push"
c_pp "#pragma clang diagnostic ignored \"-Wreserved-identifier\""
c_fwd struct _LIBSSH2_SFTP_HANDLE;

c_pp "#pragma clang diagnostic pop"
c_pp "#pragma clang diagnostic push"
c_pp "#pragma clang diagnostic ignored \"-Wreserved-identifier\""
c_typedef struct _LIBSSH2_SFTP_HANDLE LIBSSH2_SFTP_HANDLE;

c_pp "#pragma clang diagnostic pop"
c_pp "#pragma clang diagnostic push"
c_pp "#pragma clang diagnostic ignored \"-Wreserved-identifier\""
c_fwd struct _LIBSSH2_SFTP_ATTRIBUTES;

c_pp "#pragma clang diagnostic pop"
c_pp "#pragma clang diagnostic push"
c_pp "#pragma clang diagnostic ignored \"-Wreserved-identifier\""
c_typedef struct _LIBSSH2_SFTP_ATTRIBUTES LIBSSH2_SFTP_ATTRIBUTES;

c_pp "#pragma clang diagnostic pop"
c_pp "#pragma clang diagnostic push"
c_pp "#pragma clang diagnostic ignored \"-Wreserved-identifier\""
c_fwd struct _LIBSSH2_SFTP_STATVFS;

c_pp "#pragma clang diagnostic pop"
c_pp "#pragma clang diagnostic push"
c_pp "#pragma clang diagnostic ignored \"-Wreserved-identifier\""
c_typedef struct _LIBSSH2_SFTP_STATVFS LIBSSH2_SFTP_STATVFS;

c_pp "#pragma clang diagnostic pop"
c_pp "#pragma clang diagnostic push"
c_pp "#pragma clang diagnostic ignored \"-Wreserved-identifier\""
c_struct _LIBSSH2_SFTP_ATTRIBUTES {
  unsigned long flags;
  libssh2_uint64_t filesize;
  unsigned long uid;
  unsigned long gid;
  unsigned long permissions;
  unsigned long atime;
  unsigned long mtime;
};

c_pp "#pragma clang diagnostic pop"
c_pp "#pragma clang diagnostic push"
c_pp "#pragma clang diagnostic ignored \"-Wreserved-identifier\""
c_struct _LIBSSH2_SFTP_STATVFS {
  libssh2_uint64_t f_bsize;
  libssh2_uint64_t f_frsize;
  libssh2_uint64_t f_blocks;
  libssh2_uint64_t f_bfree;
  libssh2_uint64_t f_bavail;
  libssh2_uint64_t f_files;
  libssh2_uint64_t f_ffree;
  libssh2_uint64_t f_favail;
  libssh2_uint64_t f_fsid;
  libssh2_uint64_t f_flag;
  libssh2_uint64_t f_namemax;
};

c_pp "#pragma clang diagnostic pop"
c_proto LIBSSH2_SFTP * libssh2_sftp_init(LIBSSH2_SESSION * session);

c_proto int libssh2_sftp_shutdown(LIBSSH2_SFTP * sftp);

c_proto unsigned long libssh2_sftp_last_error(LIBSSH2_SFTP * sftp);

c_proto LIBSSH2_CHANNEL * libssh2_sftp_get_channel(LIBSSH2_SFTP * sftp);

c_proto LIBSSH2_SFTP_HANDLE * libssh2_sftp_open_ex(LIBSSH2_SFTP * sftp, const char * filename, unsigned int filename_len, unsigned long flags, long mode, int open_type);

c_proto LIBSSH2_SFTP_HANDLE * libssh2_sftp_open_ex_r(LIBSSH2_SFTP * sftp, const char * filename, size_t filename_len, unsigned long flags, long mode, int open_type, LIBSSH2_SFTP_ATTRIBUTES * attrs);

c_proto ssize_t libssh2_sftp_read(LIBSSH2_SFTP_HANDLE * handle, char * buffer, size_t buffer_maxlen);

c_proto int libssh2_sftp_readdir_ex(LIBSSH2_SFTP_HANDLE * handle, char * buffer, size_t buffer_maxlen, char * longentry, size_t longentry_maxlen, LIBSSH2_SFTP_ATTRIBUTES * attrs);

c_proto ssize_t libssh2_sftp_write(LIBSSH2_SFTP_HANDLE * handle, const char * buffer, size_t count);

c_proto int libssh2_sftp_fsync(LIBSSH2_SFTP_HANDLE * handle);

c_proto int libssh2_sftp_close_handle(LIBSSH2_SFTP_HANDLE * handle);

c_proto void libssh2_sftp_seek(LIBSSH2_SFTP_HANDLE * handle, size_t offset);

c_proto size_t libssh2_sftp_tell(LIBSSH2_SFTP_HANDLE * handle);

c_proto void libssh2_sftp_seek64(LIBSSH2_SFTP_HANDLE * handle, libssh2_uint64_t offset);

c_proto libssh2_uint64_t libssh2_sftp_tell64(LIBSSH2_SFTP_HANDLE * handle);

c_proto int libssh2_sftp_fstat_ex(LIBSSH2_SFTP_HANDLE * handle, LIBSSH2_SFTP_ATTRIBUTES * attrs, int setstat);

c_proto int libssh2_sftp_rename_ex(LIBSSH2_SFTP * sftp, const char * source_filename, unsigned int source_filename_len, const char * dest_filename, unsigned int dest_filename_len, long flags);

c_proto int libssh2_sftp_posix_rename_ex(LIBSSH2_SFTP * sftp, const char * source_filename, size_t source_filename_len, const char * dest_filename, size_t dest_filename_len);

c_proto int libssh2_sftp_unlink_ex(LIBSSH2_SFTP * sftp, const char * filename, unsigned int filename_len);

c_proto int libssh2_sftp_fstatvfs(LIBSSH2_SFTP_HANDLE * handle, LIBSSH2_SFTP_STATVFS * st);

c_proto int libssh2_sftp_statvfs(LIBSSH2_SFTP * sftp, const char * path, size_t path_len, LIBSSH2_SFTP_STATVFS * st);

c_proto int libssh2_sftp_mkdir_ex(LIBSSH2_SFTP * sftp, const char * path, unsigned int path_len, long mode);

c_proto int libssh2_sftp_rmdir_ex(LIBSSH2_SFTP * sftp, const char * path, unsigned int path_len);

c_proto int libssh2_sftp_stat_ex(LIBSSH2_SFTP * sftp, const char * path, unsigned int path_len, int stat_type, LIBSSH2_SFTP_ATTRIBUTES * attrs);

c_proto int libssh2_sftp_symlink_ex(LIBSSH2_SFTP * sftp, const char * path, unsigned int path_len, char * target, unsigned int target_len, int link_type);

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

c_proto void ssh2_list_init(struct list_head * head);

c_proto void ssh2_list_add(struct list_head * head, struct list_node * entry);

c_proto void * ssh2_list_first(struct list_head * head);

c_proto void * ssh2_list_next(struct list_node * node);

c_proto void ssh2_list_remove(struct list_node * entry);

c_proto uint32_t ssh2_ntohu32(const unsigned char * buf);

c_proto libssh2_uint64_t ssh2_ntohu64(const unsigned char * buf);

c_proto void ssh2_htonu32(unsigned char * buf, uint32_t value);

c_proto void ssh2_store_u32(unsigned char * * buf, uint32_t value);

c_proto void ssh2_store_u64(unsigned char * * buf, libssh2_uint64_t value);

c_proto int ssh2_store_str(unsigned char * * buf, const void * str, size_t len);

c_proto void * ssh2_calloc(LIBSSH2_SESSION * session, size_t size);

c_proto int ssh2_get_byte(struct string_buf * buf, unsigned char * out);

c_proto int ssh2_get_u32(struct string_buf * buf, uint32_t * out);

c_proto int ssh2_get_u64(struct string_buf * buf, libssh2_uint64_t * out);

c_proto int ssh2_get_string(struct string_buf * buf, unsigned char * * outbuf, size_t * outlen);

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

c_proto int ssh2_channel_receive_window_adjust(LIBSSH2_CHANNEL * channel, uint32_t adjustment, unsigned char force, unsigned int * store);

c_proto int ssh2_channel_free(LIBSSH2_CHANNEL * channel);

c_proto int ssh2_channel_extended_data(LIBSSH2_CHANNEL * channel, int ignore_mode);

c_proto ssize_t ssh2_channel_write(LIBSSH2_CHANNEL * channel, int stream_id, const unsigned char * buf, size_t buflen);

c_proto LIBSSH2_CHANNEL * ssh2_channel_open(LIBSSH2_SESSION * session, const char * channel_type, uint32_t channel_type_len, uint32_t window_size, uint32_t packet_size, const unsigned char * message, size_t message_len);

c_proto int ssh2_channel_process_startup(LIBSSH2_CHANNEL * channel, const char * request, size_t request_len, const char * message, size_t message_len);

c_proto ssize_t ssh2_channel_read(LIBSSH2_CHANNEL * channel, int stream_id, char * buf, size_t buflen);

c_proto int ssh2_wait_socket(LIBSSH2_SESSION * session, libssh2_int64_t start_time);

c_struct sftp_pipeline_chunk {
  struct list_node node;
  libssh2_uint64_t offset;
  size_t len;
  size_t sent;
  ssize_t lefttosend;
  uint32_t request_id;
  unsigned char packet[1];
};

c_struct sftp_zombie_requests {
  struct list_node node;
  uint32_t request_id;
};

c_struct sftp_packet {
  struct list_node node;
  uint32_t request_id;
  unsigned char * data;
  size_t data_len;
};

c_fwd struct ssh2_sftp_handle_dir_data;

c_fwd struct ssh2_sftp_handle_file_data;

c_fwd union ssh2_sftp_handle_data;

c_enum { LIBSSH2_SFTP_HANDLE_FILE, LIBSSH2_SFTP_HANDLE_DIR };

c_struct ssh2_sftp_handle_file_data {
  libssh2_uint64_t offset;
  libssh2_uint64_t offset_sent;
  size_t acked;
  unsigned char * data;
  size_t data_len;
  size_t data_left;
  char eof;
};

c_struct ssh2_sftp_handle_dir_data {
  uint32_t names_left;
  void * names_packet;
  char * next_name;
  size_t names_packet_len;
};

c_union ssh2_sftp_handle_data {
  struct ssh2_sftp_handle_file_data file;
  struct ssh2_sftp_handle_dir_data dir;
};

c_struct _LIBSSH2_SFTP_HANDLE {
  struct list_node node;
  LIBSSH2_SFTP * sftp;
  char handle[4092];
  size_t handle_len;
  unsigned int handle_type;
  union ssh2_sftp_handle_data u;
  ssh2_NB_states close_state;
  uint32_t close_request_id;
  unsigned char * close_packet;
  struct list_head packet_list;
};

c_struct _LIBSSH2_SFTP {
  LIBSSH2_CHANNEL * channel;
  uint32_t request_id;
  uint32_t version;
  uint32_t posix_rename_version;
  struct list_head packets;
  struct list_head zombie_requests;
  struct list_head sftp_handles;
  uint32_t last_errno;
  unsigned char packet_header[9];
  size_t packet_header_len;
  unsigned char * partial_packet;
  uint32_t partial_len;
  size_t partial_received;
  libssh2_int64_t requirev_start;
  ssh2_NB_states open_state;
  unsigned char * open_packet;
  uint32_t open_packet_len;
  size_t open_packet_sent;
  uint32_t open_request_id;
  ssh2_NB_states read_state;
  ssh2_NB_states packet_state;
  ssh2_NB_states write_state;
  ssh2_NB_states fsync_state;
  unsigned char * fsync_packet;
  uint32_t fsync_request_id;
  ssh2_NB_states readdir_state;
  unsigned char * readdir_packet;
  uint32_t readdir_request_id;
  ssh2_NB_states fstat_state;
  unsigned char * fstat_packet;
  uint32_t fstat_request_id;
  ssh2_NB_states unlink_state;
  unsigned char * unlink_packet;
  uint32_t unlink_request_id;
  ssh2_NB_states rename_state;
  unsigned char * rename_packet;
  unsigned char * rename_s;
  uint32_t rename_request_id;
  ssh2_NB_states posix_rename_state;
  unsigned char * posix_rename_packet;
  uint32_t posix_rename_request_id;
  ssh2_NB_states fstatvfs_state;
  unsigned char * fstatvfs_packet;
  uint32_t fstatvfs_request_id;
  ssh2_NB_states statvfs_state;
  unsigned char * statvfs_packet;
  uint32_t statvfs_request_id;
  ssh2_NB_states mkdir_state;
  unsigned char * mkdir_packet;
  uint32_t mkdir_request_id;
  ssh2_NB_states rmdir_state;
  unsigned char * rmdir_packet;
  uint32_t rmdir_request_id;
  ssh2_NB_states stat_state;
  unsigned char * stat_packet;
  uint32_t stat_request_id;
  ssh2_NB_states symlink_state;
  unsigned char * symlink_packet;
  uint32_t symlink_request_id;
};

c_fn static struct sftp_zombie_requests * sftp_zombie_request_find(LIBSSH2_SFTP * sftp, uint32_t request_id) {
  struct sftp_zombie_requests * zombie = ssh2_list_first(&sftp->zombie_requests);
  while (zombie) {
    if (zombie->request_id == request_id)
      break;
    else
      zombie = ssh2_list_next(&zombie->node);
  }
  return zombie;
}

c_fn static void sftp_zombie_request_remove(LIBSSH2_SFTP * sftp, uint32_t request_id) {
  LIBSSH2_SESSION * session = sftp->channel->session;
  struct sftp_zombie_requests * zombie = sftp_zombie_request_find(sftp, request_id);
  if (zombie) {
    do {
    } while (0);
    ssh2_list_remove(&zombie->node);
    (session)->free(zombie, &(session)->abstract);
  }
}

c_fn static int sftp_zombie_request_add(LIBSSH2_SFTP * sftp, uint32_t request_id) {
  LIBSSH2_SESSION * session = sftp->channel->session;
  struct sftp_zombie_requests * zombie;
  do {
  } while (0);
  zombie = (sftp->channel->session)->alloc((sizeof(struct sftp_zombie_requests)), &(sftp->channel->session)->abstract);
  if (!zombie)
    return ssh2_err(session, (-6), "malloc fail for zombie request ID");
  else {
    zombie->request_id = request_id;
    ssh2_list_add(&sftp->zombie_requests, &zombie->node);
    return 0;
  }
}

c_fn static int sftp_packet_add(LIBSSH2_SFTP * sftp, unsigned char * data, size_t data_len) {
  LIBSSH2_SESSION * session = sftp->channel->session;
  struct sftp_packet * packet;
  uint32_t request_id;
  if (data_len < 5)
    return (-41);
  do {
  } while (0);
  switch (data[0]) {
  case 1:
  case 2:
  case 3:
  case 4:
  case 5:
  case 6:
  case 7:
  case 8:
  case 9:
  case 10:
  case 11:
  case 12:
  case 13:
  case 14:
  case 15:
  case 16:
  case 17:
  case 18:
  case 19:
  case 20:
  case 101:
  case 102:
  case 103:
  case 104:
  case 105:
  case 200:
  case 201:
    break;
  default:
    sftp->last_errno = 0UL;
  return ssh2_err(session, (-31), "Out of sync with the world");
  }
  request_id = ssh2_ntohu32(&data[1]);
  do {
  } while (0);
  if ((data[0] == 101 || data[0] == 103) && sftp_zombie_request_find(sftp, request_id)) {
    (session)->free(data, &(session)->abstract);
    sftp_zombie_request_remove(sftp, request_id);
    return 0;
  }
  packet = (session)->alloc((sizeof(struct sftp_packet)), &(session)->abstract);
  if (!packet)
    return ssh2_err(session, (-6), "Unable to allocate datablock for SFTP packet");
  packet->data = data;
  packet->data_len = data_len;
  packet->request_id = request_id;
  ssh2_list_add(&sftp->packets, &packet->node);
  return 0;
}

c_fn static int sftp_packet_read(LIBSSH2_SFTP * sftp) {
  LIBSSH2_CHANNEL * channel = sftp->channel;
  LIBSSH2_SESSION * session = channel->session;
  unsigned char * packet = ((void *)0);
  ssize_t rc;
  unsigned long recv_window;
  int packet_type;
  uint32_t request_id;
  do {
  } while (0);
  switch (sftp->packet_state) {
  case ssh2_NB_state_sent:
    sftp->packet_state = ssh2_NB_state_idle;
  packet = sftp->partial_packet;
  goto window_adjust;
  case ssh2_NB_state_sent1:
    sftp->packet_state = ssh2_NB_state_idle;
  packet = sftp->partial_packet;
  do {
  } while (0);
  do {
  } while (0);
  __c_fallthrough;
  default:
    if (!packet) {
      rc = ssh2_channel_read(channel, 0, (char *)&sftp->packet_header[sftp->packet_header_len], (sizeof((sftp->packet_header))) - sftp->packet_header_len);
      if (rc == (-37))
        return (int)rc;
      else
        if (rc < 0)
          return ssh2_err(session, (int)rc, "channel read");
        else
          if (rc == 0) {
            sftp->packet_header_len = 0;
            return ssh2_err(session, (-43), "Unexpected channel EOF while reading SFTP packet header");
          }
      sftp->packet_header_len += rc;
      if (sftp->packet_header_len != (sizeof((sftp->packet_header))))
        return (-37);
      sftp->partial_len = ssh2_ntohu32(sftp->packet_header);
      packet_type = sftp->packet_header[4];
      request_id = ssh2_ntohu32(sftp->packet_header + 5);
      if (sftp->partial_len > (256 * 1024)) {
        if (sftp->readdir_state != ssh2_NB_state_idle && sftp->readdir_request_id == request_id && packet_type == 104) {
          if (sftp->partial_len > (16 * 1024 * 1024)) {
            libssh2_channel_flush_ex((channel), 0);
            sftp->packet_header_len = 0;
            return ssh2_err(session, (-25), "SFTP readdir packet too large");
          }
        } else {
          libssh2_channel_flush_ex((channel), 0);
          sftp->packet_header_len = 0;
          return ssh2_err(session, (-25), "SFTP packet too large");
        }
      }
      if (sftp->partial_len < 5)
        return ssh2_err(session, (-41), "Invalid SFTP packet size");
      do {
      } while (0);
      packet = (session)->alloc(sftp->partial_len, &(session)->abstract);
      if (!packet)
        return ssh2_err(session, (-6), "Unable to allocate SFTP packet");
      sftp->packet_header_len = 0;
      sftp->partial_packet = packet;
      sftp->partial_received = 5;
      memcpy(packet, sftp->packet_header + 4, 5);
      window_adjust:
      recv_window = libssh2_channel_window_read_ex(channel, ((void *)0), ((void *)0));
      if (sftp->partial_len > recv_window) {
        uint32_t adjust = (sftp->partial_len > (4294967295U) / 2) ? (4294967295U) : sftp->partial_len * 2;
        rc = ssh2_channel_receive_window_adjust(channel, adjust, 1, ((void *)0));
        sftp->packet_state = (rc == (-37)) ? ssh2_NB_state_sent : ssh2_NB_state_idle;
        if (rc == (-37))
          return (int)rc;
      }
    }
  while (sftp->partial_len > sftp->partial_received) {
    rc = ssh2_channel_read(channel, 0, (char *)&packet[sftp->partial_received], sftp->partial_len - sftp->partial_received);
    if (rc == (-37)) {
      sftp->packet_state = ssh2_NB_state_sent1;
      return (int)rc;
    } else
      if (rc <= 0) {
        (session)->free(packet, &(session)->abstract);
        sftp->partial_packet = ((void *)0);
        if (rc < 0)
          return ssh2_err(session, (int)rc, "Error waiting for SFTP packet");
        return ssh2_err(session, (-43), "Unexpected channel EOF while reading SFTP packet body");
      }
    sftp->partial_received += rc;
  }
  sftp->partial_packet = ((void *)0);
  packet_type = packet[0];
  rc = sftp_packet_add(sftp, packet, sftp->partial_len);
  if (rc) {
    (session)->free(packet, &(session)->abstract);
    return (int)rc;
  } else
    return packet_type;
  }
}

c_fn static int sftp_packet_ask(LIBSSH2_SFTP * sftp, unsigned char packet_type, uint32_t request_id, unsigned char * * data, size_t * data_len) {
  LIBSSH2_SESSION * session = sftp->channel->session;
  struct sftp_packet * packet = ssh2_list_first(&sftp->packets);
  if (!packet)
    return -1;
  while (packet) {
    if (packet->data[0] == packet_type && (packet_type == 2 || packet->request_id == request_id)) {
      *data = packet->data;
      *data_len = packet->data_len;
      ssh2_list_remove(&packet->node);
      (session)->free(packet, &(session)->abstract);
      return 0;
    }
    packet = ssh2_list_next(&packet->node);
  }
  return -1;
}

c_fn static int sftp_packet_require(LIBSSH2_SFTP * sftp, unsigned char packet_type, uint32_t request_id, unsigned char * * data, size_t * data_len, size_t required_size) {
  LIBSSH2_SESSION * session = sftp->channel->session;
  int rc;
  if (!data || !data_len || required_size == 0)
    return (-39);
  do {
  } while (0);
  if (sftp_packet_ask(sftp, packet_type, request_id, data, data_len) == 0) {
    do {
    } while (0);
    if (*data_len < required_size)
      return (-38);
    return 0;
  }
  while (session->socket_state == 0) {
    rc = sftp_packet_read(sftp);
    if (rc < 0)
      return rc;
    if (!sftp_packet_ask(sftp, packet_type, request_id, data, data_len)) {
      do {
      } while (0);
      if (*data_len < required_size)
        return (-38);
      return 0;
    }
  }
  return (-13);
}

c_fn static int sftp_packet_requirev(LIBSSH2_SFTP * sftp, int num_valid_responses, const unsigned char * valid_responses, uint32_t request_id, unsigned char * * data, size_t * data_len, size_t required_size) {
  int i;
  int rc;
  if (!data || !data_len || required_size == 0)
    return (-39);
  if (sftp->requirev_start == 0)
    sftp->requirev_start = ssh2_now();
  while (sftp->channel->session->socket_state == 0) {
    for (i = 0; i < num_valid_responses; i++) {
      if (sftp_packet_ask(sftp, valid_responses[i], request_id, data, data_len) == 0) {
        sftp->requirev_start = 0;
        if (*data_len < required_size)
          return (-38);
        return 0;
      }
    }
    rc = sftp_packet_read(sftp);
    if (rc < 0 && rc != (-37)) {
      sftp->requirev_start = 0;
      return rc;
    } else
      if (rc <= 0) {
        libssh2_int64_t left = sftp->channel->session->packet_read_timeout - (ssh2_now() - sftp->requirev_start);
        if (left <= 0) {
          sftp->requirev_start = 0;
          return (-9);
        } else
          if (rc == (-37))
            return rc;
      }
  }
  sftp->requirev_start = 0;
  return (-13);
}

c_fn static void sftp_packetlist_flush(LIBSSH2_SFTP_HANDLE * handle) {
  struct sftp_pipeline_chunk * chunk;
  LIBSSH2_SFTP * sftp = handle->sftp;
  LIBSSH2_SESSION * session = sftp->channel->session;
  chunk = ssh2_list_first(&handle->packet_list);
  while (chunk) {
    unsigned char * data;
    size_t data_len;
    int rc;
    struct sftp_pipeline_chunk * next = ssh2_list_next(&chunk->node);
    rc = sftp_packet_ask(sftp, 101, chunk->request_id, &data, &data_len);
    if (rc)
      rc = sftp_packet_ask(sftp, 103, chunk->request_id, &data, &data_len);
    if (!rc)
      (session)->free(data, &(session)->abstract);
    else
      if (chunk->sent)
        sftp_zombie_request_add(sftp, chunk->request_id);
    ssh2_list_remove(&chunk->node);
    (session)->free(chunk, &(session)->abstract);
    chunk = next;
  }
}

c_fn static int sftp_attrsize(unsigned long flags) {
  return 4 + ((flags & 1) ? 8 : 0) + ((flags & 2) ? 8 : 0) + ((flags & 4) ? 4 : 0) + ((flags & 8) ? 8 : 0);
}

c_fn static ssize_t sftp_attr2bin(unsigned char * p, const LIBSSH2_SFTP_ATTRIBUTES * attrs) {
  unsigned char * s = p;
  uint32_t flag_mask = 1 | 2 | 4 | 8;
  if (!attrs) {
    ssh2_htonu32(s, 0);
    return 4;
  }
  ssh2_store_u32(&s, (uint32_t)(attrs->flags & flag_mask));
  if (attrs->flags & 1)
    ssh2_store_u64(&s, attrs->filesize);
  if (attrs->flags & 2) {
    ssh2_store_u32(&s, (uint32_t)attrs->uid);
    ssh2_store_u32(&s, (uint32_t)attrs->gid);
  }
  if (attrs->flags & 4)
    ssh2_store_u32(&s, (uint32_t)attrs->permissions);
  if (attrs->flags & 8) {
    ssh2_store_u32(&s, (uint32_t)attrs->atime);
    ssh2_store_u32(&s, (uint32_t)attrs->mtime);
  }
  return s - p;
}

c_fn static ssize_t sftp_bin2attr(LIBSSH2_SFTP_ATTRIBUTES * attrs, const unsigned char * p, size_t data_len) {
  struct string_buf buf;
  uint32_t flags = 0;
  buf.data = ((void *)(uintptr_t)(const void *)(p));
  buf.dataptr = buf.data;
  buf.len = data_len;
  if (ssh2_get_u32(&buf, &flags))
    return (-38);
  attrs->flags = flags;
  if (attrs->flags & 1) {
    if (ssh2_get_u64(&buf, &attrs->filesize))
      return (-38);
  }
  if (attrs->flags & 2) {
    uint32_t uid = 0;
    uint32_t gid = 0;
    if (ssh2_get_u32(&buf, &uid) || ssh2_get_u32(&buf, &gid))
      return (-38);
    attrs->uid = uid;
    attrs->gid = gid;
  }
  if (attrs->flags & 4) {
    uint32_t permissions;
    if (ssh2_get_u32(&buf, &permissions))
      return (-38);
    attrs->permissions = permissions;
  }
  if (attrs->flags & 8) {
    uint32_t atime;
    uint32_t mtime;
    if (ssh2_get_u32(&buf, &atime) || ssh2_get_u32(&buf, &mtime))
      return (-38);
    attrs->atime = atime;
    attrs->mtime = mtime;
  }
  if (attrs->flags & 2147483648U) {
    uint32_t extended_count;
    uint32_t i;
    size_t etype_len;
    unsigned char * etype;
    size_t edata_len;
    unsigned char * edata;
    if (ssh2_get_u32(&buf, &extended_count))
      return (-38);
    for (i = 0; i < extended_count; ++i) {
      if (ssh2_get_string(&buf, &etype, &etype_len) || ssh2_get_string(&buf, &edata, &edata_len))
        return (-38);
    }
  }
  return buf.dataptr - buf.data;
}

c_proto static void sftp_packet_flush(LIBSSH2_SFTP * sftp);

c_proto void sftp_dtor(LIBSSH2_SESSION * session, void * * session_abstract, LIBSSH2_CHANNEL * channel, void * * channel_abstract);

c_fn void sftp_dtor(LIBSSH2_SESSION * session, void * * session_abstract, LIBSSH2_CHANNEL * channel, void * * channel_abstract) {
  LIBSSH2_SFTP * sftp = (LIBSSH2_SFTP *)(*channel_abstract);
  (void)session_abstract;
  (void)channel;
  if (sftp->partial_packet)
    do {
      (session)->free(sftp->partial_packet, &(session)->abstract);
      (sftp->partial_packet) = ((void *)0);
    } while (0);
  if (sftp->open_packet)
    do {
      (session)->free(sftp->open_packet, &(session)->abstract);
      (sftp->open_packet) = ((void *)0);
    } while (0);
  if (sftp->readdir_packet)
    do {
      (session)->free(sftp->readdir_packet, &(session)->abstract);
      (sftp->readdir_packet) = ((void *)0);
    } while (0);
  if (sftp->fstat_packet)
    do {
      (session)->free(sftp->fstat_packet, &(session)->abstract);
      (sftp->fstat_packet) = ((void *)0);
    } while (0);
  if (sftp->unlink_packet)
    do {
      (session)->free(sftp->unlink_packet, &(session)->abstract);
      (sftp->unlink_packet) = ((void *)0);
    } while (0);
  if (sftp->rename_packet)
    do {
      (session)->free(sftp->rename_packet, &(session)->abstract);
      (sftp->rename_packet) = ((void *)0);
    } while (0);
  if (sftp->posix_rename_packet)
    do {
      (session)->free(sftp->posix_rename_packet, &(session)->abstract);
      (sftp->posix_rename_packet) = ((void *)0);
    } while (0);
  if (sftp->fstatvfs_packet)
    do {
      (session)->free(sftp->fstatvfs_packet, &(session)->abstract);
      (sftp->fstatvfs_packet) = ((void *)0);
    } while (0);
  if (sftp->statvfs_packet)
    do {
      (session)->free(sftp->statvfs_packet, &(session)->abstract);
      (sftp->statvfs_packet) = ((void *)0);
    } while (0);
  if (sftp->mkdir_packet)
    do {
      (session)->free(sftp->mkdir_packet, &(session)->abstract);
      (sftp->mkdir_packet) = ((void *)0);
    } while (0);
  if (sftp->rmdir_packet)
    do {
      (session)->free(sftp->rmdir_packet, &(session)->abstract);
      (sftp->rmdir_packet) = ((void *)0);
    } while (0);
  if (sftp->stat_packet)
    do {
      (session)->free(sftp->stat_packet, &(session)->abstract);
      (sftp->stat_packet) = ((void *)0);
    } while (0);
  if (sftp->symlink_packet)
    do {
      (session)->free(sftp->symlink_packet, &(session)->abstract);
      (sftp->symlink_packet) = ((void *)0);
    } while (0);
  if (sftp->fsync_packet)
    do {
      (session)->free(sftp->fsync_packet, &(session)->abstract);
      (sftp->fsync_packet) = ((void *)0);
    } while (0);
  sftp_packet_flush(sftp);
  (session)->free(sftp, &(session)->abstract);
  *channel_abstract = ((void *)0);
}

c_fn static LIBSSH2_SFTP * sftp_init(LIBSSH2_SESSION * session) {
  unsigned char * data;
  size_t data_len = 0;
  ssize_t rc;
  LIBSSH2_SFTP * sftp_handle;
  struct string_buf buf;
  unsigned char * endp;
  if (session->sftpInit_state == ssh2_NB_state_idle) {
    do {
    } while (0);
    ((void)(0));
    session->sftpInit_sftp = ((void *)0);
    session->sftpInit_state = ssh2_NB_state_created;
  }
  sftp_handle = session->sftpInit_sftp;
  if (session->sftpInit_state == ssh2_NB_state_created) {
    session->sftpInit_channel = ssh2_channel_open(session, "session", (sizeof(("session"))) - 1, (2 * 1024 * 1024), 32768, ((void *)0), 0);
    if (!session->sftpInit_channel) {
      if (libssh2_session_last_errno(session) == (-37))
        ssh2_err(session, (-37), "Would block starting up channel");
      else {
        ssh2_err(session, (-21), "Unable to startup channel");
        session->sftpInit_state = ssh2_NB_state_idle;
      }
      return ((void *)0);
    }
    session->sftpInit_state = ssh2_NB_state_sent;
  }
  if (session->sftpInit_state == ssh2_NB_state_sent) {
    int ret = ssh2_channel_process_startup(session->sftpInit_channel, "subsystem", (sizeof(("subsystem"))) - 1, "sftp", (sizeof(("sftp"))) - 1);
    if (ret == (-37)) {
      ssh2_err(session, (-37), "Would block to request SFTP subsystem");
      return ((void *)0);
    } else
      if (ret) {
        ssh2_err(session, (-21), "Unable to request SFTP subsystem");
        goto sftp_init_error;
      }
    session->sftpInit_state = ssh2_NB_state_sent1;
  }
  if (session->sftpInit_state == ssh2_NB_state_sent1) {
    rc = ssh2_channel_extended_data(session->sftpInit_channel, 1);
    if (rc == (-37)) {
      ssh2_err(session, (-37), "Would block requesting handle extended data");
      return ((void *)0);
    }
    sftp_handle = session->sftpInit_sftp = ssh2_calloc(session, (sizeof(LIBSSH2_SFTP)));
    if (!sftp_handle) {
      ssh2_err(session, (-6), "Unable to allocate a new SFTP structure");
      goto sftp_init_error;
    }
    sftp_handle->channel = session->sftpInit_channel;
    sftp_handle->request_id = 0;
    ssh2_htonu32(session->sftpInit_buffer, 5);
    session->sftpInit_buffer[4] = 1;
    ssh2_htonu32(session->sftpInit_buffer + 5, 3);
    session->sftpInit_sent = 0;
    do {
    } while (0);
    session->sftpInit_state = ssh2_NB_state_sent2;
  }
  if (session->sftpInit_state == ssh2_NB_state_sent2) {
    rc = ssh2_channel_write(session->sftpInit_channel, 0, session->sftpInit_buffer + session->sftpInit_sent, 9 - session->sftpInit_sent);
    if (rc == (-37)) {
      ssh2_err(session, (-37), "Would block sending SSH_FXP_INIT");
      return ((void *)0);
    } else
      if (rc < 0) {
        ssh2_err(session, (-7), "Unable to send SSH_FXP_INIT");
        goto sftp_init_error;
      } else {
        session->sftpInit_sent += rc;
        if (session->sftpInit_sent == 9)
          session->sftpInit_state = ssh2_NB_state_sent3;
      }
  }
  if (session->sftpInit_state == ssh2_NB_state_error_closing) {
    if (session->sftpInit_sftp) {
      if (session->sftpInit_sftp->partial_packet)
        do {
          (session)->free(session->sftpInit_sftp->partial_packet, &(session)->abstract);
          (session->sftpInit_sftp->partial_packet) = ((void *)0);
        } while (0);
      sftp_packet_flush(session->sftpInit_sftp);
    }
    rc = ssh2_channel_free(session->sftpInit_channel);
    if (rc == (-37)) {
      ssh2_err(session, (-37), "Would block closing channel");
      return ((void *)0);
    }
    session->sftpInit_channel = ((void *)0);
    if (session->sftpInit_sftp)
      do {
        (session)->free(session->sftpInit_sftp, &(session)->abstract);
        (session->sftpInit_sftp) = ((void *)0);
      } while (0);
    session->sftpInit_state = ssh2_NB_state_idle;
    return ((void *)0);
  }
  rc = sftp_packet_require(sftp_handle, 2, 0, &data, &data_len, 5);
  if (rc == (-37)) {
    ssh2_err(session, (-37), "Would block receiving SSH_FXP_VERSION");
    return ((void *)0);
  } else
    if (rc == (-38)) {
      if (data_len > 0)
        (session)->free(data, &(session)->abstract);
      ssh2_err(session, (-31), "Invalid SSH_FXP_VERSION response");
      goto sftp_init_error;
    } else
      if (rc) {
        ssh2_err(session, (int)rc, "Timeout waiting for response from SFTP subsystem");
        goto sftp_init_error;
      }
  buf.data = data;
  buf.dataptr = buf.data + 1;
  buf.len = data_len;
  endp = &buf.data[data_len];
  if (ssh2_get_u32(&buf, &sftp_handle->version)) {
    (session)->free(data, &(session)->abstract);
    ssh2_err(session, (-38), "Data too short when extracting version");
    goto sftp_init_error;
  }
  if (sftp_handle->version > 3) {
    do {
    } while (0);
    sftp_handle->version = 3;
  }
  do {
  } while (0);
  while (buf.dataptr < endp) {
    unsigned char * extname;
    unsigned char * extdata;
    size_t extname_len;
    size_t extdata_len;
    uint32_t extversion = 0;
    if (ssh2_get_string(&buf, &extname, &extname_len)) {
      (session)->free(data, &(session)->abstract);
      ssh2_err(session, (-38), "Data too short when extracting extname");
      goto sftp_init_error;
    }
    if (ssh2_get_string(&buf, &extdata, &extdata_len)) {
      (session)->free(data, &(session)->abstract);
      ssh2_err(session, (-38), "Data too short when extracting extdata");
      goto sftp_init_error;
    }
    if (extdata_len > 0) {
      char * extversion_str = (session)->alloc(extdata_len + 1, &(session)->abstract);
      const char * extversion_end;
      libssh2_int64_t num;
      if (!extversion_str) {
        (session)->free(data, &(session)->abstract);
        ssh2_err(session, (-6), "Unable to allocate memory for SSH_FXP_VERSION packet");
        goto sftp_init_error;
      }
      memcpy(extversion_str, extdata, extdata_len);
      extversion_str[extdata_len] = '\x00';
      extversion_end = extversion_str;
      if (!ssh2_str_number(&extversion_end, &num, (4294967295U), 10))
        extversion = (uint32_t)num;
      (session)->free(extversion_str, &(session)->abstract);
    }
    if (extname_len == 24 && !strncmp("posix-rename@openssh.com", (const char *)extname, 24)) {
      sftp_handle->posix_rename_version = extversion;
    }
  }
  (session)->free(data, &(session)->abstract);
  sftp_handle->channel->abstract = sftp_handle;
  sftp_handle->channel->close_cb = sftp_dtor;
  session->sftpInit_state = ssh2_NB_state_idle;
  session->sftpInit_sftp = ((void *)0);
  session->sftpInit_channel = ((void *)0);
  ssh2_list_init(&sftp_handle->sftp_handles);
  return sftp_handle;
  sftp_init_error:
  session->sftpInit_state = ssh2_NB_state_error_closing;
  return ((void *)0);
}

c_fn LIBSSH2_SFTP * libssh2_sftp_init(LIBSSH2_SESSION * session) {
  LIBSSH2_SFTP * ptr;
  if (!session)
    return ((void *)0);
  if (!(session->state & 8)) {
    ssh2_err(session, (-34), "session not authenticated yet");
    return ((void *)0);
  }
  do {
    libssh2_int64_t entry_time = ssh2_now();
    int rc;
    do {
      (ptr) = (sftp_init(session));
      if (!(session) || !(session)->api_block_mode || (ptr) || libssh2_session_last_errno(session) != (-37))
        break;
      (rc) = ssh2_wait_socket(session, entry_time);
    } while (!(rc));
  } while (0);
  return ptr;
}

c_fn static void sftp_packet_flush(LIBSSH2_SFTP * sftp) {
  LIBSSH2_CHANNEL * channel = sftp->channel;
  LIBSSH2_SESSION * session = channel->session;
  struct sftp_packet * packet = ssh2_list_first(&sftp->packets);
  struct sftp_zombie_requests * zombie = ssh2_list_first(&sftp->zombie_requests);
  while (packet) {
    struct sftp_packet * next;
    next = ssh2_list_next(&packet->node);
    ssh2_list_remove(&packet->node);
    (session)->free(packet->data, &(session)->abstract);
    (session)->free(packet, &(session)->abstract);
    packet = next;
  }
  while (zombie) {
    struct sftp_zombie_requests * next = ssh2_list_next(&zombie->node);
    ssh2_list_remove(&zombie->node);
    (session)->free(zombie, &(session)->abstract);
    zombie = next;
  }
}

c_fn static int sftp_shutdown(LIBSSH2_SFTP * sftp) {
  int rc;
  LIBSSH2_SESSION * session = sftp->channel->session;
  if (sftp->partial_packet)
    do {
      (session)->free(sftp->partial_packet, &(session)->abstract);
      (sftp->partial_packet) = ((void *)0);
    } while (0);
  if (sftp->open_packet)
    do {
      (session)->free(sftp->open_packet, &(session)->abstract);
      (sftp->open_packet) = ((void *)0);
    } while (0);
  if (sftp->readdir_packet)
    do {
      (session)->free(sftp->readdir_packet, &(session)->abstract);
      (sftp->readdir_packet) = ((void *)0);
    } while (0);
  if (sftp->fstat_packet)
    do {
      (session)->free(sftp->fstat_packet, &(session)->abstract);
      (sftp->fstat_packet) = ((void *)0);
    } while (0);
  if (sftp->unlink_packet)
    do {
      (session)->free(sftp->unlink_packet, &(session)->abstract);
      (sftp->unlink_packet) = ((void *)0);
    } while (0);
  if (sftp->rename_packet)
    do {
      (session)->free(sftp->rename_packet, &(session)->abstract);
      (sftp->rename_packet) = ((void *)0);
    } while (0);
  if (sftp->posix_rename_packet)
    do {
      (session)->free(sftp->posix_rename_packet, &(session)->abstract);
      (sftp->posix_rename_packet) = ((void *)0);
    } while (0);
  if (sftp->fstatvfs_packet)
    do {
      (session)->free(sftp->fstatvfs_packet, &(session)->abstract);
      (sftp->fstatvfs_packet) = ((void *)0);
    } while (0);
  if (sftp->statvfs_packet)
    do {
      (session)->free(sftp->statvfs_packet, &(session)->abstract);
      (sftp->statvfs_packet) = ((void *)0);
    } while (0);
  if (sftp->mkdir_packet)
    do {
      (session)->free(sftp->mkdir_packet, &(session)->abstract);
      (sftp->mkdir_packet) = ((void *)0);
    } while (0);
  if (sftp->rmdir_packet)
    do {
      (session)->free(sftp->rmdir_packet, &(session)->abstract);
      (sftp->rmdir_packet) = ((void *)0);
    } while (0);
  if (sftp->stat_packet)
    do {
      (session)->free(sftp->stat_packet, &(session)->abstract);
      (sftp->stat_packet) = ((void *)0);
    } while (0);
  if (sftp->symlink_packet)
    do {
      (session)->free(sftp->symlink_packet, &(session)->abstract);
      (sftp->symlink_packet) = ((void *)0);
    } while (0);
  if (sftp->fsync_packet)
    do {
      (session)->free(sftp->fsync_packet, &(session)->abstract);
      (sftp->fsync_packet) = ((void *)0);
    } while (0);
  sftp_packet_flush(sftp);
  rc = ssh2_channel_free(sftp->channel);
  return rc;
}

c_fn int libssh2_sftp_shutdown(LIBSSH2_SFTP * sftp) {
  int rc;
  if (!sftp)
    return (-39);
  do {
    libssh2_int64_t entry_time = ssh2_now();
    do {
      (rc) = (sftp_shutdown(sftp));
      if (((rc) != (-37)) || !(sftp->channel->session) || !(sftp->channel->session)->api_block_mode)
        break;
      (rc) = ssh2_wait_socket(sftp->channel->session, entry_time);
    } while (!(rc));
  } while (0);
  return rc;
}

c_fn static LIBSSH2_SFTP_HANDLE * sftp_open(LIBSSH2_SFTP * sftp, const char * filename, size_t filename_len, uint32_t flags, long mode, int open_type, LIBSSH2_SFTP_ATTRIBUTES * attrs_in) {
  LIBSSH2_CHANNEL * channel = sftp->channel;
  LIBSSH2_SESSION * session = channel->session;
  LIBSSH2_SFTP_HANDLE * fp;
  unsigned char * s;
  ssize_t rc;
  int open_file = open_type == 0 ? 1 : 0;
  if (sftp->open_state == ssh2_NB_state_idle) {
    uint32_t packet_len;
    LIBSSH2_SFTP_ATTRIBUTES attrs = { 4, 0, 0, 0, 0, 0, 0 };
    if (attrs_in)
      memcpy(&attrs, attrs_in, (sizeof(LIBSSH2_SFTP_ATTRIBUTES)));
    packet_len = 13 + (open_file ? (4 + sftp_attrsize(attrs.flags)) : 0);
    if (packet_len + (uint32_t)filename_len < packet_len) {
      ssh2_err(session, (-14), "Input too large sftp_open");
      return ((void *)0);
    }
    packet_len += (uint32_t)filename_len;
    sftp->last_errno = 0UL;
    sftp->open_packet_len = packet_len;
    sftp->open_packet_sent = 0;
    s = sftp->open_packet = (session)->alloc(sftp->open_packet_len, &(session)->abstract);
    if (!sftp->open_packet) {
      ssh2_err(session, (-6), "Unable to allocate memory for FXP_OPEN or FXP_OPENDIR packet");
      return ((void *)0);
    }
    attrs.permissions = mode | (open_file ? 32768 : 16384);
    ssh2_store_u32(&s, sftp->open_packet_len - 4);
    *(s++) = open_file ? 3 : 11;
    sftp->open_request_id = sftp->request_id++;
    ssh2_store_u32(&s, sftp->open_request_id);
    ssh2_store_str(&s, filename, filename_len);
    if (open_file) {
      ssh2_store_u32(&s, flags);
      s += sftp_attr2bin(s, &attrs);
    }
    do {
    } while (0);
    sftp->open_state = ssh2_NB_state_created;
  }
  if (sftp->open_state == ssh2_NB_state_created) {
    rc = ssh2_channel_write(channel, 0, sftp->open_packet + sftp->open_packet_sent, sftp->open_packet_len - sftp->open_packet_sent);
    if (rc == (-37)) {
      ssh2_err(session, (-37), "Would block sending FXP_OPEN or FXP_OPENDIR command");
      return ((void *)0);
    } else
      if (rc < 0) {
        ssh2_err(session, (int)rc, "Unable to send FXP_OPEN*");
        do {
          (session)->free(sftp->open_packet, &(session)->abstract);
          (sftp->open_packet) = ((void *)0);
        } while (0);
        sftp->open_state = ssh2_NB_state_idle;
        return ((void *)0);
      }
    sftp->open_packet_sent += rc;
    if (sftp->open_packet_len == sftp->open_packet_sent) {
      do {
        (session)->free(sftp->open_packet, &(session)->abstract);
        (sftp->open_packet) = ((void *)0);
      } while (0);
      sftp->open_state = ssh2_NB_state_sent;
    }
  }
  if (sftp->open_state == ssh2_NB_state_sent) {
    static const unsigned char fopen_responses[2] = { 102, 101 };
    size_t data_len = 0;
    unsigned char * data;
    rc = sftp_packet_requirev(sftp, 2, fopen_responses, sftp->open_request_id, &data, &data_len, 1);
    if (rc == (-37)) {
      ssh2_err(session, (-37), "Would block waiting for status message");
      return ((void *)0);
    } else
      if (rc == (-38)) {
        if (data_len > 0)
          (session)->free(data, &(session)->abstract);
        ssh2_err(session, (-31), "Response too small");
        return ((void *)0);
      }
    sftp->open_state = ssh2_NB_state_idle;
    if (rc) {
      ssh2_err(session, (int)rc, "Timeout waiting for status message");
      return ((void *)0);
    }
    if (data[0] == 101) {
      int badness = 1;
      if (data_len < 9) {
        ssh2_err(session, (-31), "Too small FXP_STATUS");
        (session)->free(data, &(session)->abstract);
        return ((void *)0);
      }
      sftp->last_errno = ssh2_ntohu32(data + 5);
      if (0UL == sftp->last_errno) {
        do {
        } while (0);
        do {
          (session)->free(data, &(session)->abstract);
          (data) = ((void *)0);
        } while (0);
        rc = sftp_packet_require(sftp, 102, sftp->open_request_id, &data, &data_len, 10);
        if (rc == (-37)) {
          sftp->open_state = ssh2_NB_state_sent;
          return ((void *)0);
        } else
          if (rc == (-38)) {
            if (data_len > 0)
              (session)->free(data, &(session)->abstract);
            ssh2_err(session, (-31), "Too small FXP_HANDLE");
            return ((void *)0);
          } else
            if (!rc)
              badness = 0;
      }
      if (badness) {
        ssh2_err(session, (-31), "Failed opening remote file");
        do {
        } while (0);
        (session)->free(data, &(session)->abstract);
        return ((void *)0);
      }
    }
    if (data_len < 10) {
      ssh2_err(session, (-31), "Too small FXP_HANDLE");
      (session)->free(data, &(session)->abstract);
      return ((void *)0);
    }
    fp = ssh2_calloc(session, (sizeof(LIBSSH2_SFTP_HANDLE)));
    if (!fp) {
      ssh2_err(session, (-6), "Unable to allocate new SFTP handle structure");
      (session)->free(data, &(session)->abstract);
      return ((void *)0);
    }
    fp->handle_type = open_file ? LIBSSH2_SFTP_HANDLE_FILE : LIBSSH2_SFTP_HANDLE_DIR;
    fp->handle_len = ssh2_ntohu32(data + 5);
    if (fp->handle_len > 4092)
      fp->handle_len = 4092;
    if (fp->handle_len > (data_len - 9))
      fp->handle_len = data_len - 9;
    memcpy(fp->handle, data + 9, fp->handle_len);
    (session)->free(data, &(session)->abstract);
    ssh2_list_add(&sftp->sftp_handles, &fp->node);
    fp->sftp = sftp;
    fp->u.file.offset = 0;
    fp->u.file.offset_sent = 0;
    do {
    } while (0);
    return fp;
  }
  return ((void *)0);
}

c_fn LIBSSH2_SFTP_HANDLE * libssh2_sftp_open_ex(LIBSSH2_SFTP * sftp, const char * filename, unsigned int filename_len, unsigned long flags, long mode, int open_type) {
  LIBSSH2_SFTP_HANDLE * hnd;
  if (!sftp)
    return ((void *)0);
  do {
    libssh2_int64_t entry_time = ssh2_now();
    int rc;
    do {
      (hnd) = (sftp_open(sftp, filename, filename_len, (uint32_t)flags, mode, open_type, ((void *)0)));
      if (!(sftp->channel->session) || !(sftp->channel->session)->api_block_mode || (hnd) || libssh2_session_last_errno(sftp->channel->session) != (-37))
        break;
      (rc) = ssh2_wait_socket(sftp->channel->session, entry_time);
    } while (!(rc));
  } while (0);
  return hnd;
}

c_fn LIBSSH2_SFTP_HANDLE * libssh2_sftp_open_ex_r(LIBSSH2_SFTP * sftp, const char * filename, size_t filename_len, unsigned long flags, long mode, int open_type, LIBSSH2_SFTP_ATTRIBUTES * attrs) {
  LIBSSH2_SFTP_HANDLE * hnd;
  if (!sftp)
    return ((void *)0);
  do {
    libssh2_int64_t entry_time = ssh2_now();
    int rc;
    do {
      (hnd) = (sftp_open(sftp, filename, filename_len, (uint32_t)flags, mode, open_type, attrs));
      if (!(sftp->channel->session) || !(sftp->channel->session)->api_block_mode || (hnd) || libssh2_session_last_errno(sftp->channel->session) != (-37))
        break;
      (rc) = ssh2_wait_socket(sftp->channel->session, entry_time);
    } while (!(rc));
  } while (0);
  return hnd;
}

c_fn static ssize_t sftp_read(LIBSSH2_SFTP_HANDLE * handle, char * buffer, size_t buffer_size) {
  LIBSSH2_SFTP * sftp = handle->sftp;
  LIBSSH2_CHANNEL * channel = sftp->channel;
  LIBSSH2_SESSION * session = channel->session;
  size_t count = 0;
  struct sftp_pipeline_chunk * chunk;
  struct sftp_pipeline_chunk * next;
  ssize_t rc;
  struct ssh2_sftp_handle_file_data * filep = &handle->u.file;
  size_t bytes_in_buffer = 0;
  char * sliding_bufferp = buffer;
  switch (sftp->read_state) {
  case ssh2_NB_state_idle:
    sftp->last_errno = 0UL;
  if (filep->data_left) {
    size_t copy = ((buffer_size) < (filep->data_left) ? (buffer_size) : (filep->data_left));
    memcpy(buffer, &filep->data[filep->data_len - filep->data_left], copy);
    filep->data_left -= copy;
    filep->offset += copy;
    if (!filep->data_left)
      do {
        (session)->free(filep->data, &(session)->abstract);
        (filep->data) = ((void *)0);
      } while (0);
    return copy;
  }
  if (filep->eof)
    return 0;
  else {
    size_t already = (size_t)(filep->offset_sent - filep->offset);
    size_t max_read_ahead = buffer_size * 4;
    unsigned long recv_window;
    if (max_read_ahead > (2 * 1024 * 1024) * 4)
      max_read_ahead = (2 * 1024 * 1024) * 4;
    if (max_read_ahead > already)
      count = max_read_ahead - already;
    recv_window = libssh2_channel_window_read_ex(sftp->channel, ((void *)0), ((void *)0));
    if (max_read_ahead > recv_window) {
      rc = ssh2_channel_receive_window_adjust(sftp->channel, (uint32_t)(max_read_ahead * 8), 1, ((void *)0));
      ((void)(0));
      ((void)(0));
      if (rc)
        return rc;
    }
  }
  while (count > 0) {
    unsigned char * s;
    uint32_t packet_len = (uint32_t)(handle->handle_len + 25);
    uint32_t request_id;
    uint32_t size = (uint32_t)count;
    if (size < buffer_size)
      size = (uint32_t)buffer_size;
    if (size > 30000)
      size = 30000;
    chunk = (session)->alloc(packet_len + (sizeof(struct sftp_pipeline_chunk)), &(session)->abstract);
    if (!chunk)
      return ssh2_err(session, (-6), "malloc fail for FXP_READ");
    chunk->offset = filep->offset_sent;
    chunk->len = size;
    chunk->lefttosend = packet_len;
    chunk->sent = 0;
    s = chunk->packet;
    ssh2_store_u32(&s, packet_len - 4);
    *s++ = 5;
    request_id = sftp->request_id++;
    chunk->request_id = request_id;
    ssh2_store_u32(&s, request_id);
    ssh2_store_str(&s, handle->handle, handle->handle_len);
    ssh2_store_u64(&s, filep->offset_sent);
    filep->offset_sent += size;
    ssh2_store_u32(&s, size);
    ssh2_list_add(&handle->packet_list, &chunk->node);
    count -= ((size) < (count) ? (size) : (count));
    do {
    } while (0);
  }
  __c_fallthrough;
  case ssh2_NB_state_sent:
    sftp->read_state = ssh2_NB_state_idle;
  chunk = ssh2_list_first(&handle->packet_list);
  while (chunk) {
    if (chunk->lefttosend) {
      rc = ssh2_channel_write(channel, 0, &chunk->packet[chunk->sent], chunk->lefttosend);
      if (rc < 0) {
        sftp->read_state = ssh2_NB_state_sent;
        return rc;
      }
      chunk->lefttosend -= rc;
      chunk->sent += rc;
      if (chunk->lefttosend) {
        if (chunk != ssh2_list_first(&handle->packet_list))
          break;
        else
          continue;
      }
    }
    chunk = ssh2_list_next(&chunk->node);
  }
  __c_fallthrough;
  case ssh2_NB_state_sent2:
    sftp->read_state = ssh2_NB_state_idle;
  chunk = ssh2_list_first(&handle->packet_list);
  while (chunk) {
    static const unsigned char read_responses[2] = { 103, 101 };
    unsigned char * data;
    size_t data_len = 0;
    uint32_t rc32;
    if (chunk->lefttosend) {
      if (bytes_in_buffer > 0)
        return bytes_in_buffer;
      else
        return ssh2_err(session, (-31), "sftp_read() internal error");
    }
    rc = sftp_packet_requirev(sftp, 2, read_responses, chunk->request_id, &data, &data_len, 9);
    if (rc == (-37) && bytes_in_buffer)
      return bytes_in_buffer;
    if (rc == (-38)) {
      if (data_len > 0)
        (session)->free(data, &(session)->abstract);
      return ssh2_err(session, (-31), "Response too small");
    } else
      if (rc < 0) {
        sftp->read_state = ssh2_NB_state_sent2;
        return rc;
      }
    switch (data[0]) {
    case 101:
      ssh2_list_remove(&chunk->node);
    (session)->free(chunk, &(session)->abstract);
    sftp_packetlist_flush(handle);
    rc32 = ssh2_ntohu32(data + 5);
    (session)->free(data, &(session)->abstract);
    if (rc32 == 1UL) {
      filep->eof = 1;
      return bytes_in_buffer;
    } else {
      sftp->last_errno = rc32;
      return ssh2_err(session, (-31), "SFTP READ error");
    }
    case 103:
      if (chunk->offset != filep->offset) {
        (session)->free(data, &(session)->abstract);
        return ssh2_err(session, (-31), "Read Packet At Unexpected Offset");
      }
    rc32 = ssh2_ntohu32(data + 5);
    if (rc32 > (data_len - 9)) {
      (session)->free(data, &(session)->abstract);
      return ssh2_err(session, (-31), "SFTP Protocol badness");
    }
    if (rc32 > chunk->len) {
      (session)->free(data, &(session)->abstract);
      return ssh2_err(session, (-31), "FXP_READ response too big");
    }
    if (rc32 != chunk->len)
      filep->offset_sent -= (chunk->len - rc32);
    if ((bytes_in_buffer + rc32) > buffer_size) {
      filep->data_left = (bytes_in_buffer + rc32) - buffer_size;
      rc32 = (uint32_t)(buffer_size - bytes_in_buffer);
      filep->data = data;
      filep->data_len = data_len;
    } else
      filep->data_len = 0;
    memcpy(sliding_bufferp, data + 9, rc32);
    filep->offset += rc32;
    bytes_in_buffer += rc32;
    sliding_bufferp += rc32;
    if (filep->data_len == 0)
      (session)->free(data, &(session)->abstract);
    next = ssh2_list_next(&chunk->node);
    ssh2_list_remove(&chunk->node);
    (session)->free(chunk, &(session)->abstract);
    if (bytes_in_buffer < buffer_size)
      chunk = next;
    else
      chunk = ((void *)0);
    break;
    default:
      return ssh2_err(session, (-31), "SFTP Protocol badness: unrecognised read request response");
    }
  }
  if (bytes_in_buffer > 0)
    return bytes_in_buffer;
  break;
  default:
    ((void)(0));
  }
  return ssh2_err(session, (-31), "sftp_read() internal error");
}

c_fn ssize_t libssh2_sftp_read(LIBSSH2_SFTP_HANDLE * handle, char * buffer, size_t buffer_maxlen) {
  ssize_t rc;
  if (!handle)
    return (-39);
  do {
    libssh2_int64_t entry_time = ssh2_now();
    do {
      (rc) = (sftp_read(handle, buffer, buffer_maxlen));
      if (((rc) != (-37)) || !(handle->sftp->channel->session) || !(handle->sftp->channel->session)->api_block_mode)
        break;
      (rc) = ssh2_wait_socket(handle->sftp->channel->session, entry_time);
    } while (!(rc));
  } while (0);
  return rc;
}

c_fn static ssize_t sftp_readdir(LIBSSH2_SFTP_HANDLE * handle, char * buffer, size_t buffer_maxlen, char * longentry, size_t longentry_maxlen, LIBSSH2_SFTP_ATTRIBUTES * attrs) {
  static const unsigned char read_responses[2] = { 104, 101 };
  LIBSSH2_SFTP * sftp = handle->sftp;
  LIBSSH2_CHANNEL * channel = sftp->channel;
  LIBSSH2_SESSION * session = channel->session;
  size_t data_len = 0;
  uint32_t num_names;
  uint32_t packet_len = (uint32_t)(handle->handle_len + 13);
  unsigned char * s;
  unsigned char * data;
  ssize_t retcode;
  if (sftp->readdir_state == ssh2_NB_state_idle) {
    sftp->last_errno = 0UL;
    if (handle->u.dir.names_left) {
      LIBSSH2_SFTP_ATTRIBUTES attrs_dummy;
      size_t real_longentry_len;
      size_t real_filename_len;
      size_t filename_len;
      size_t longentry_len;
      size_t names_packet_len = handle->u.dir.names_packet_len;
      ssize_t attr_len = 0;
      if (names_packet_len >= 4) {
        s = (unsigned char *)handle->u.dir.next_name;
        real_filename_len = ssh2_ntohu32(s);
        s += 4;
        names_packet_len -= 4;
      } else {
        filename_len = (size_t)(-14);
        goto end;
      }
      filename_len = real_filename_len;
      if (filename_len >= buffer_maxlen) {
        filename_len = (size_t)(-14);
        goto end;
      }
      if (buffer_maxlen >= filename_len && names_packet_len >= filename_len) {
        memcpy(buffer, s, filename_len);
        buffer[filename_len] = '\x00';
        s += real_filename_len;
        names_packet_len -= real_filename_len;
      } else {
        filename_len = (size_t)(-14);
        goto end;
      }
      if (names_packet_len >= 4) {
        real_longentry_len = ssh2_ntohu32(s);
        s += 4;
        names_packet_len -= 4;
      } else {
        filename_len = (size_t)(-14);
        goto end;
      }
      if (longentry && longentry_maxlen > 1) {
        longentry_len = real_longentry_len;
        if (longentry_len >= longentry_maxlen || longentry_len > names_packet_len) {
          filename_len = (size_t)(-14);
          goto end;
        }
        memcpy(longentry, s, longentry_len);
        longentry[longentry_len] = '\x00';
      }
      if (real_longentry_len <= names_packet_len) {
        s += real_longentry_len;
        names_packet_len -= real_longentry_len;
      } else {
        filename_len = (size_t)(-14);
        goto end;
      }
      if (attrs)
        memset(attrs, 0, (sizeof(LIBSSH2_SFTP_ATTRIBUTES)));
      attr_len = sftp_bin2attr(attrs ? attrs : &attrs_dummy, s, names_packet_len);
      if (attr_len >= 0) {
        s += attr_len;
        names_packet_len -= attr_len;
      } else {
        filename_len = (size_t)(-14);
        goto end;
      }
      handle->u.dir.next_name = (char *)s;
      handle->u.dir.names_packet_len = names_packet_len;
      if ((.-handle->u.dir.names_left) == 0)
        (session)->free(handle->u.dir.names_packet, &(session)->abstract);
      end:
      if ((ssize_t)filename_len < 0) {
        do {
          (session)->free(handle->u.dir.names_packet, &(session)->abstract);
          (handle->u.dir.names_packet) = ((void *)0);
        } while (0);
        handle->u.dir.names_left = 0;
        handle->u.dir.names_packet_len = 0;
        handle->u.dir.next_name = ((void *)0);
      }
      do {
      } while (0);
      return (ssize_t)filename_len;
    }
    s = sftp->readdir_packet = (session)->alloc(packet_len, &(session)->abstract);
    if (!sftp->readdir_packet)
      return ssh2_err(session, (-6), "Unable to allocate memory for FXP_READDIR packet");
    ssh2_store_u32(&s, packet_len - 4);
    *(s++) = 12;
    sftp->readdir_request_id = sftp->request_id++;
    ssh2_store_u32(&s, sftp->readdir_request_id);
    ssh2_store_str(&s, handle->handle, handle->handle_len);
    sftp->readdir_state = ssh2_NB_state_created;
  }
  if (sftp->readdir_state == ssh2_NB_state_created) {
    do {
    } while (0);
    retcode = ssh2_channel_write(channel, 0, sftp->readdir_packet, packet_len);
    if (retcode == (-37))
      return retcode;
    else
      if ((ssize_t)packet_len != retcode) {
        do {
          (session)->free(sftp->readdir_packet, &(session)->abstract);
          (sftp->readdir_packet) = ((void *)0);
        } while (0);
        sftp->readdir_state = ssh2_NB_state_idle;
        return ssh2_err(session, (-7), "ssh2_channel_write() failed");
      }
    do {
      (session)->free(sftp->readdir_packet, &(session)->abstract);
      (sftp->readdir_packet) = ((void *)0);
    } while (0);
    sftp->readdir_state = ssh2_NB_state_sent;
  }
  retcode = sftp_packet_requirev(sftp, 2, read_responses, sftp->readdir_request_id, &data, &data_len, 9);
  if (retcode == (-37))
    return retcode;
  else
    if (retcode == (-38)) {
      if (data_len > 0)
        (session)->free(data, &(session)->abstract);
      return ssh2_err(session, (-31), "Status message too short");
    } else
      if (retcode) {
        sftp->readdir_state = ssh2_NB_state_idle;
        return ssh2_err(session, (int)retcode, "Timeout waiting for status message");
      }
  if (data[0] == 101) {
    unsigned int rerrno;
    rerrno = ssh2_ntohu32(data + 5);
    (session)->free(data, &(session)->abstract);
    if (rerrno == 1UL) {
      sftp->readdir_state = ssh2_NB_state_idle;
      return 0;
    } else {
      sftp->last_errno = rerrno;
      sftp->readdir_state = ssh2_NB_state_idle;
      return ssh2_err(session, (-31), "SFTP Protocol Error");
    }
  }
  sftp->readdir_state = ssh2_NB_state_idle;
  num_names = ssh2_ntohu32(data + 5);
  do {
  } while (0);
  if (!num_names) {
    (session)->free(data, &(session)->abstract);
    return 0;
  }
  if (data_len < 9 || num_names > (data_len - 9) / 8) {
    (session)->free(data, &(session)->abstract);
    return ssh2_err(session, (-31), "SFTP Protocol Error: invalid readdir name count");
  }
  handle->u.dir.names_left = num_names;
  handle->u.dir.names_packet = data;
  handle->u.dir.next_name = (char *)data + 9;
  handle->u.dir.names_packet_len = data_len - 9;
  return sftp_readdir(handle, buffer, buffer_maxlen, longentry, longentry_maxlen, attrs);
}

c_fn int libssh2_sftp_readdir_ex(LIBSSH2_SFTP_HANDLE * handle, char * buffer, size_t buffer_maxlen, char * longentry, size_t longentry_maxlen, LIBSSH2_SFTP_ATTRIBUTES * attrs) {
  ssize_t rc;
  if (!handle)
    return (-39);
  do {
    libssh2_int64_t entry_time = ssh2_now();
    do {
      (rc) = (sftp_readdir(handle, buffer, buffer_maxlen, longentry, longentry_maxlen, attrs));
      if (((rc) != (-37)) || !(handle->sftp->channel->session) || !(handle->sftp->channel->session)->api_block_mode)
        break;
      (rc) = ssh2_wait_socket(handle->sftp->channel->session, entry_time);
    } while (!(rc));
  } while (0);
  return (int)rc;
}

c_fn static ssize_t sftp_write(LIBSSH2_SFTP_HANDLE * handle, const char * buffer, size_t count) {
  LIBSSH2_SFTP * sftp = handle->sftp;
  LIBSSH2_CHANNEL * channel = sftp->channel;
  LIBSSH2_SESSION * session = channel->session;
  size_t data_len = 0;
  uint32_t retcode;
  uint32_t packet_len;
  unsigned char * s;
  unsigned char * data = ((void *)0);
  ssize_t rc;
  struct sftp_pipeline_chunk * chunk;
  struct sftp_pipeline_chunk * next;
  size_t acked = 0;
  size_t org_count = count;
  size_t already;
  switch (sftp->write_state) {
  default:
  case ssh2_NB_state_idle:
    sftp->last_errno = 0UL;
  already = (size_t)(handle->u.file.offset_sent - handle->u.file.offset) + handle->u.file.acked;
  if (count >= already) {
    buffer += already;
    count -= already;
  } else
    count = 0;
  sftp->write_state = ssh2_NB_state_idle;
  while (count) {
    uint32_t size = (uint32_t)(((30000) < (count) ? (30000) : (count)));
    uint32_t request_id;
    packet_len = (uint32_t)(handle->handle_len + size + 25);
    chunk = (session)->alloc(packet_len + (sizeof(struct sftp_pipeline_chunk)), &(session)->abstract);
    if (!chunk)
      return ssh2_err(session, (-6), "malloc fail for FXP_WRITE");
    chunk->len = size;
    chunk->sent = 0;
    chunk->lefttosend = packet_len;
    s = chunk->packet;
    ssh2_store_u32(&s, packet_len - 4);
    *(s++) = 6;
    request_id = sftp->request_id++;
    chunk->request_id = request_id;
    ssh2_store_u32(&s, request_id);
    ssh2_store_str(&s, handle->handle, handle->handle_len);
    ssh2_store_u64(&s, handle->u.file.offset_sent);
    handle->u.file.offset_sent += size;
    ssh2_store_str(&s, buffer, size);
    ssh2_list_add(&handle->packet_list, &chunk->node);
    buffer += size;
    count -= size;
  }
  chunk = ssh2_list_first(&handle->packet_list);
  while (chunk) {
    if (chunk->lefttosend) {
      rc = ssh2_channel_write(channel, 0, &chunk->packet[chunk->sent], chunk->lefttosend);
      if (rc < 0)
        return rc;
      chunk->lefttosend -= rc;
      chunk->sent += rc;
      if (chunk->lefttosend)
        break;
    }
    chunk = ssh2_list_next(&chunk->node);
  }
  __c_fallthrough;
  case ssh2_NB_state_sent:
    sftp->write_state = ssh2_NB_state_idle;
  chunk = ssh2_list_first(&handle->packet_list);
  while (chunk) {
    if (chunk->lefttosend)
      break;
    else
      if (acked)
        break;
    rc = sftp_packet_require(sftp, 101, chunk->request_id, &data, &data_len, 9);
    if (rc == (-38)) {
      if (data_len > 0)
        (session)->free(data, &(session)->abstract);
      return ssh2_err(session, (-31), "FXP write packet too short");
    } else
      if (rc < 0) {
        if (rc == (-37))
          sftp->write_state = ssh2_NB_state_sent;
        return rc;
      }
    retcode = ssh2_ntohu32(data + 5);
    (session)->free(data, &(session)->abstract);
    sftp->last_errno = retcode;
    if (retcode == 0UL) {
      acked += chunk->len;
      handle->u.file.offset += chunk->len;
      next = ssh2_list_next(&chunk->node);
      ssh2_list_remove(&chunk->node);
      (session)->free(chunk, &(session)->abstract);
      chunk = next;
    } else {
      sftp_packetlist_flush(handle);
      handle->u.file.offset -= handle->u.file.acked;
      handle->u.file.offset_sent = handle->u.file.offset;
      handle->u.file.acked = 0;
      return ssh2_err(session, (-31), "FXP write failed");
    }
  }
  break;
  }
  acked += handle->u.file.acked;
  if (acked) {
    ssize_t ret = ((acked) < (org_count) ? (acked) : (org_count));
    handle->u.file.acked = acked - ret;
    return ret;
  } else
    return 0;
}

c_fn ssize_t libssh2_sftp_write(LIBSSH2_SFTP_HANDLE * handle, const char * buffer, size_t count) {
  ssize_t rc;
  if (!handle)
    return (-39);
  do {
    libssh2_int64_t entry_time = ssh2_now();
    do {
      (rc) = (sftp_write(handle, buffer, count));
      if (((rc) != (-37)) || !(handle->sftp->channel->session) || !(handle->sftp->channel->session)->api_block_mode)
        break;
      (rc) = ssh2_wait_socket(handle->sftp->channel->session, entry_time);
    } while (!(rc));
  } while (0);
  return rc;
}

c_fn static int sftp_fsync(LIBSSH2_SFTP_HANDLE * handle) {
  LIBSSH2_SFTP * sftp = handle->sftp;
  LIBSSH2_CHANNEL * channel = sftp->channel;
  LIBSSH2_SESSION * session = channel->session;
  uint32_t packet_len = (uint32_t)(handle->handle_len + 34);
  size_t data_len = 0;
  unsigned char * packet;
  unsigned char * s;
  unsigned char * data = ((void *)0);
  ssize_t rc;
  uint32_t retcode;
  if (sftp->fsync_state == ssh2_NB_state_idle) {
    sftp->last_errno = 0UL;
    do {
    } while (0);
    s = packet = (session)->alloc(packet_len, &(session)->abstract);
    if (!packet)
      return ssh2_err(session, (-6), "Unable to allocate memory for FXP_EXTENDED packet");
    ssh2_store_u32(&s, packet_len - 4);
    *(s++) = 200;
    sftp->fsync_request_id = sftp->request_id++;
    ssh2_store_u32(&s, sftp->fsync_request_id);
    ssh2_store_str(&s, "fsync@openssh.com", 17);
    ssh2_store_str(&s, handle->handle, handle->handle_len);
    sftp->fsync_state = ssh2_NB_state_created;
  } else
    packet = sftp->fsync_packet;
  if (sftp->fsync_state == ssh2_NB_state_created) {
    rc = ssh2_channel_write(channel, 0, packet, packet_len);
    if (rc == (-37) || (0 <= rc && rc < (ssize_t)packet_len)) {
      sftp->fsync_packet = packet;
      return (-37);
    }
    (session)->free(packet, &(session)->abstract);
    sftp->fsync_packet = ((void *)0);
    if (rc < 0) {
      sftp->fsync_state = ssh2_NB_state_idle;
      return ssh2_err(session, (-7), "ssh2_channel_write() failed");
    }
    sftp->fsync_state = ssh2_NB_state_sent;
  }
  rc = sftp_packet_require(sftp, 101, sftp->fsync_request_id, &data, &data_len, 9);
  if (rc == (-37))
    return (int)rc;
  else
    if (rc == (-38)) {
      if (data_len > 0)
        (session)->free(data, &(session)->abstract);
      return ssh2_err(session, (-31), "SFTP fsync packet too short");
    } else
      if (rc) {
        sftp->fsync_state = ssh2_NB_state_idle;
        return ssh2_err(session, (int)rc, "Error waiting for FXP EXTENDED REPLY");
      }
  sftp->fsync_state = ssh2_NB_state_idle;
  retcode = ssh2_ntohu32(data + 5);
  (session)->free(data, &(session)->abstract);
  if (retcode != 0UL) {
    sftp->last_errno = retcode;
    return ssh2_err(session, (-31), "fsync failed");
  }
  return 0;
}

c_fn int libssh2_sftp_fsync(LIBSSH2_SFTP_HANDLE * handle) {
  int rc;
  if (!handle)
    return (-39);
  do {
    libssh2_int64_t entry_time = ssh2_now();
    do {
      (rc) = (sftp_fsync(handle));
      if (((rc) != (-37)) || !(handle->sftp->channel->session) || !(handle->sftp->channel->session)->api_block_mode)
        break;
      (rc) = ssh2_wait_socket(handle->sftp->channel->session, entry_time);
    } while (!(rc));
  } while (0);
  return rc;
}

c_fn static int sftp_fstat(LIBSSH2_SFTP_HANDLE * handle, LIBSSH2_SFTP_ATTRIBUTES * attrs, int setstat) {
  static const unsigned char fstat_responses[2] = { 105, 101 };
  LIBSSH2_SFTP * sftp = handle->sftp;
  LIBSSH2_CHANNEL * channel = sftp->channel;
  LIBSSH2_SESSION * session = channel->session;
  size_t data_len = 0;
  uint32_t packet_len = (uint32_t)(handle->handle_len + 13 + (setstat ? sftp_attrsize(attrs->flags) : 0));
  unsigned char * s;
  unsigned char * data = ((void *)0);
  ssize_t rc;
  if (sftp->fstat_state == ssh2_NB_state_idle) {
    sftp->last_errno = 0UL;
    do {
    } while (0);
    s = sftp->fstat_packet = (session)->alloc(packet_len, &(session)->abstract);
    if (!sftp->fstat_packet)
      return ssh2_err(session, (-6), "Unable to allocate memory for FSTAT/FSETSTAT packet");
    ssh2_store_u32(&s, packet_len - 4);
    *(s++) = setstat ? 10 : 8;
    sftp->fstat_request_id = sftp->request_id++;
    ssh2_store_u32(&s, sftp->fstat_request_id);
    ssh2_store_str(&s, handle->handle, handle->handle_len);
    if (setstat)
      s += sftp_attr2bin(s, attrs);
    sftp->fstat_state = ssh2_NB_state_created;
  }
  if (sftp->fstat_state == ssh2_NB_state_created) {
    rc = ssh2_channel_write(channel, 0, sftp->fstat_packet, packet_len);
    if (rc == (-37))
      return (int)rc;
    else
      if ((ssize_t)packet_len != rc) {
        do {
          (session)->free(sftp->fstat_packet, &(session)->abstract);
          (sftp->fstat_packet) = ((void *)0);
        } while (0);
        sftp->fstat_state = ssh2_NB_state_idle;
        return ssh2_err(session, (-7), (setstat ? "Unable to send FXP_FSETSTAT" : "Unable to send FXP_FSTAT command"));
      }
    do {
      (session)->free(sftp->fstat_packet, &(session)->abstract);
      (sftp->fstat_packet) = ((void *)0);
    } while (0);
    sftp->fstat_state = ssh2_NB_state_sent;
  }
  rc = sftp_packet_requirev(sftp, 2, fstat_responses, sftp->fstat_request_id, &data, &data_len, 9);
  if (rc == (-37))
    return (int)rc;
  else
    if (rc == (-38)) {
      if (data_len > 0)
        (session)->free(data, &(session)->abstract);
      return ssh2_err(session, (-31), "SFTP fstat packet too short");
    } else
      if (rc) {
        sftp->fstat_state = ssh2_NB_state_idle;
        return ssh2_err(session, (int)rc, "Timeout waiting for status message");
      }
  sftp->fstat_state = ssh2_NB_state_idle;
  if (data[0] == 101) {
    uint32_t retcode;
    retcode = ssh2_ntohu32(data + 5);
    (session)->free(data, &(session)->abstract);
    if (retcode == 0UL) {
      if (!setstat)
        memset(attrs, 0, (sizeof(LIBSSH2_SFTP_ATTRIBUTES)));
      return 0;
    } else {
      sftp->last_errno = retcode;
      return ssh2_err(session, (-31), "SFTP Protocol Error");
    }
  }
  if (sftp_bin2attr(attrs, data + 5, data_len - 5) < 0) {
    (session)->free(data, &(session)->abstract);
    return ssh2_err(session, (-31), "Attributes too short in SFTP fstat");
  }
  (session)->free(data, &(session)->abstract);
  return 0;
}

c_fn int libssh2_sftp_fstat_ex(LIBSSH2_SFTP_HANDLE * handle, LIBSSH2_SFTP_ATTRIBUTES * attrs, int setstat) {
  int rc;
  if (!handle || !attrs)
    return (-39);
  do {
    libssh2_int64_t entry_time = ssh2_now();
    do {
      (rc) = (sftp_fstat(handle, attrs, setstat));
      if (((rc) != (-37)) || !(handle->sftp->channel->session) || !(handle->sftp->channel->session)->api_block_mode)
        break;
      (rc) = ssh2_wait_socket(handle->sftp->channel->session, entry_time);
    } while (!(rc));
  } while (0);
  return rc;
}

c_fn void libssh2_sftp_seek64(LIBSSH2_SFTP_HANDLE * handle, libssh2_uint64_t offset) {
  if (!handle)
    return;
  if (handle->u.file.offset == offset && handle->u.file.offset_sent == offset)
    return;
  handle->u.file.offset = handle->u.file.offset_sent = offset;
  sftp_packetlist_flush(handle);
  if (handle->u.file.data_left) {
    do {
      (handle->sftp->channel->session)->free(handle->u.file.data, &(handle->sftp->channel->session)->abstract);
      (handle->u.file.data) = ((void *)0);
    } while (0);
    handle->u.file.data_left = handle->u.file.data_len = 0;
  }
  handle->u.file.eof = 0;
}

c_fn void libssh2_sftp_seek(LIBSSH2_SFTP_HANDLE * handle, size_t offset) {
  libssh2_sftp_seek64(handle, (libssh2_uint64_t)offset);
}

c_fn size_t libssh2_sftp_tell(LIBSSH2_SFTP_HANDLE * handle)
  requires opt_sftp_file(handle);
  ensures sftp_tell_post(handle, ret);
{
  if (!handle)
    return 0;
  return (size_t)handle->u.file.offset;
}

c_fn libssh2_uint64_t libssh2_sftp_tell64(LIBSSH2_SFTP_HANDLE * handle)
  requires opt_sftp_file(handle);
  ensures sftp_tell_post(handle, ret);
{
  if (!handle)
    return 0;
  return handle->u.file.offset;
}

c_fn static int sftp_close_handle(LIBSSH2_SFTP_HANDLE * handle) {
  LIBSSH2_SFTP * sftp = handle->sftp;
  LIBSSH2_CHANNEL * channel = sftp->channel;
  LIBSSH2_SESSION * session = channel->session;
  size_t data_len = 0;
  uint32_t packet_len = (uint32_t)(handle->handle_len + 13);
  unsigned char * s;
  unsigned char * data = ((void *)0);
  int rc = 0;
  if (handle->close_state == ssh2_NB_state_idle) {
    sftp->last_errno = 0UL;
    do {
    } while (0);
    s = handle->close_packet = (session)->alloc(packet_len, &(session)->abstract);
    if (!handle->close_packet) {
      handle->close_state = ssh2_NB_state_idle;
      rc = ssh2_err(session, (-6), "Unable to allocate memory for FXP_CLOSE packet");
    } else {
      ssh2_store_u32(&s, packet_len - 4);
      *(s++) = 4;
      handle->close_request_id = sftp->request_id++;
      ssh2_store_u32(&s, handle->close_request_id);
      ssh2_store_str(&s, handle->handle, handle->handle_len);
      handle->close_state = ssh2_NB_state_created;
    }
  }
  if (handle->close_state == ssh2_NB_state_created) {
    ssize_t nwritten;
    nwritten = ssh2_channel_write(channel, 0, handle->close_packet, packet_len);
    if (nwritten == (-37))
      return (int)nwritten;
    else
      if ((ssize_t)packet_len != nwritten) {
        do {
          (session)->free(handle->close_packet, &(session)->abstract);
          (handle->close_packet) = ((void *)0);
        } while (0);
        handle->close_state = ssh2_NB_state_idle;
        rc = ssh2_err(session, (-7), "Unable to send FXP_CLOSE command");
      } else
        handle->close_state = ssh2_NB_state_sent;
    do {
      (session)->free(handle->close_packet, &(session)->abstract);
      (handle->close_packet) = ((void *)0);
    } while (0);
  }
  if (handle->close_state == ssh2_NB_state_sent) {
    rc = sftp_packet_require(sftp, 101, handle->close_request_id, &data, &data_len, 9);
    if (rc == (-37))
      return rc;
    else
      if (rc == (-38)) {
        if (data_len > 0)
          (session)->free(data, &(session)->abstract);
        data = ((void *)0);
        ssh2_err(session, (-31), "Packet too short in FXP_CLOSE command");
      } else
        if (rc)
          ssh2_err(session, rc, "Error waiting for status message");
    handle->close_state = ssh2_NB_state_sent1;
  }
  if (!data)
    ((void)(0));
  else {
    uint32_t retcode = ssh2_ntohu32(data + 5);
    (session)->free(data, &(session)->abstract);
    if (retcode != 0UL) {
      sftp->last_errno = retcode;
      handle->close_state = ssh2_NB_state_idle;
      rc = ssh2_err(session, (-31), "SFTP Protocol Error");
    }
  }
  ssh2_list_remove(&handle->node);
  if (handle->handle_type == LIBSSH2_SFTP_HANDLE_DIR) {
    if (handle->u.dir.names_left)
      (session)->free(handle->u.dir.names_packet, &(session)->abstract);
  } else
    if (handle->handle_type == LIBSSH2_SFTP_HANDLE_FILE) {
      if (handle->u.file.data)
        (session)->free(handle->u.file.data, &(session)->abstract);
    }
  sftp_packetlist_flush(handle);
  sftp->read_state = ssh2_NB_state_idle;
  handle->close_state = ssh2_NB_state_idle;
  (session)->free(handle, &(session)->abstract);
  return rc;
}

c_fn int libssh2_sftp_close_handle(LIBSSH2_SFTP_HANDLE * handle) {
  int rc;
  if (!handle)
    return (-39);
  do {
    libssh2_int64_t entry_time = ssh2_now();
    do {
      (rc) = (sftp_close_handle(handle));
      if (((rc) != (-37)) || !(handle->sftp->channel->session) || !(handle->sftp->channel->session)->api_block_mode)
        break;
      (rc) = ssh2_wait_socket(handle->sftp->channel->session, entry_time);
    } while (!(rc));
  } while (0);
  return rc;
}

c_fn static int sftp_unlink(LIBSSH2_SFTP * sftp, const char * filename, size_t filename_len) {
  LIBSSH2_CHANNEL * channel = sftp->channel;
  LIBSSH2_SESSION * session = channel->session;
  size_t data_len = 0;
  uint32_t retcode;
  uint32_t packet_len;
  unsigned char * s;
  unsigned char * data = ((void *)0);
  int rc;
  packet_len = 13;
  if (packet_len + (uint32_t)filename_len < packet_len)
    return ssh2_err(session, (-41), "Input too large sftp_unlink");
  packet_len += (uint32_t)filename_len;
  if (sftp->unlink_state == ssh2_NB_state_idle) {
    sftp->last_errno = 0UL;
    do {
    } while (0);
    s = sftp->unlink_packet = (session)->alloc(packet_len, &(session)->abstract);
    if (!sftp->unlink_packet)
      return ssh2_err(session, (-6), "Unable to allocate memory for FXP_REMOVE packet");
    ssh2_store_u32(&s, packet_len - 4);
    *(s++) = 13;
    sftp->unlink_request_id = sftp->request_id++;
    ssh2_store_u32(&s, sftp->unlink_request_id);
    ssh2_store_str(&s, filename, filename_len);
    sftp->unlink_state = ssh2_NB_state_created;
  }
  if (sftp->unlink_state == ssh2_NB_state_created) {
    ssize_t nwritten;
    nwritten = ssh2_channel_write(channel, 0, sftp->unlink_packet, packet_len);
    if (nwritten == (-37))
      return (int)nwritten;
    else
      if ((ssize_t)packet_len != nwritten) {
        do {
          (session)->free(sftp->unlink_packet, &(session)->abstract);
          (sftp->unlink_packet) = ((void *)0);
        } while (0);
        sftp->unlink_state = ssh2_NB_state_idle;
        return ssh2_err(session, (-7), "Unable to send FXP_REMOVE command");
      }
    do {
      (session)->free(sftp->unlink_packet, &(session)->abstract);
      (sftp->unlink_packet) = ((void *)0);
    } while (0);
    sftp->unlink_state = ssh2_NB_state_sent;
  }
  rc = sftp_packet_require(sftp, 101, sftp->unlink_request_id, &data, &data_len, 9);
  if (rc == (-37))
    return rc;
  else
    if (rc == (-38)) {
      if (data_len > 0)
        (session)->free(data, &(session)->abstract);
      return ssh2_err(session, (-31), "SFTP unlink packet too short");
    } else
      if (rc) {
        sftp->unlink_state = ssh2_NB_state_idle;
        return ssh2_err(session, rc, "Error waiting for FXP STATUS");
      }
  sftp->unlink_state = ssh2_NB_state_idle;
  retcode = ssh2_ntohu32(data + 5);
  (session)->free(data, &(session)->abstract);
  if (retcode == 0UL)
    return 0;
  else {
    sftp->last_errno = retcode;
    return ssh2_err(session, (-31), "SFTP Protocol Error");
  }
}

c_fn int libssh2_sftp_unlink_ex(LIBSSH2_SFTP * sftp, const char * filename, unsigned int filename_len) {
  int rc;
  if (!sftp)
    return (-39);
  do {
    libssh2_int64_t entry_time = ssh2_now();
    do {
      (rc) = (sftp_unlink(sftp, filename, filename_len));
      if (((rc) != (-37)) || !(sftp->channel->session) || !(sftp->channel->session)->api_block_mode)
        break;
      (rc) = ssh2_wait_socket(sftp->channel->session, entry_time);
    } while (!(rc));
  } while (0);
  return rc;
}

c_fn static int sftp_rename(LIBSSH2_SFTP * sftp, const char * source_filename, unsigned int source_filename_len, const char * dest_filename, unsigned int dest_filename_len, long flags) {
  LIBSSH2_CHANNEL * channel = sftp->channel;
  LIBSSH2_SESSION * session = channel->session;
  size_t data_len = 0;
  int retcode;
  uint32_t packet_len;
  unsigned char * data = ((void *)0);
  ssize_t rc;
  packet_len = 17 + (sftp->version >= 5 ? 4 : 0);
  if (packet_len + (uint32_t)source_filename_len < packet_len)
    return ssh2_err(session, (-41), "Input too large sftp_rename");
  packet_len += (uint32_t)source_filename_len;
  if (packet_len + (uint32_t)dest_filename_len < packet_len)
    return ssh2_err(session, (-41), "Input too large (2) sftp_rename");
  packet_len += dest_filename_len;
  if (sftp->rename_state == ssh2_NB_state_idle) {
    sftp->last_errno = 0UL;
    if (sftp->version < 2)
      return ssh2_err(session, (-31), "Server does not support RENAME");
    do {
    } while (0);
    sftp->rename_s = sftp->rename_packet = (session)->alloc(packet_len, &(session)->abstract);
    if (!sftp->rename_packet)
      return ssh2_err(session, (-6), "Unable to allocate memory for FXP_RENAME packet");
    ssh2_store_u32(&sftp->rename_s, packet_len - 4);
    *(sftp->rename_s++) = 18;
    sftp->rename_request_id = sftp->request_id++;
    ssh2_store_u32(&sftp->rename_s, sftp->rename_request_id);
    ssh2_store_str(&sftp->rename_s, source_filename, source_filename_len);
    ssh2_store_str(&sftp->rename_s, dest_filename, dest_filename_len);
    if (sftp->version >= 5)
      ssh2_store_u32(&sftp->rename_s, (uint32_t)flags);
    sftp->rename_state = ssh2_NB_state_created;
  }
  if (sftp->rename_state == ssh2_NB_state_created) {
    rc = ssh2_channel_write(channel, 0, sftp->rename_packet, sftp->rename_s - sftp->rename_packet);
    if (rc == (-37))
      return (int)rc;
    else
      if ((ssize_t)packet_len != rc) {
        do {
          (session)->free(sftp->rename_packet, &(session)->abstract);
          (sftp->rename_packet) = ((void *)0);
        } while (0);
        sftp->rename_state = ssh2_NB_state_idle;
        return ssh2_err(session, (-7), "Unable to send FXP_RENAME command");
      }
    do {
      (session)->free(sftp->rename_packet, &(session)->abstract);
      (sftp->rename_packet) = ((void *)0);
    } while (0);
    sftp->rename_state = ssh2_NB_state_sent;
  }
  rc = sftp_packet_require(sftp, 101, sftp->rename_request_id, &data, &data_len, 9);
  if (rc == (-37))
    return (int)rc;
  else
    if (rc == (-38)) {
      if (data_len > 0)
        (session)->free(data, &(session)->abstract);
      return ssh2_err(session, (-31), "SFTP rename packet too short");
    } else
      if (rc) {
        sftp->rename_state = ssh2_NB_state_idle;
        return ssh2_err(session, (int)rc, "Error waiting for FXP STATUS");
      }
  sftp->rename_state = ssh2_NB_state_idle;
  retcode = ssh2_ntohu32(data + 5);
  (session)->free(data, &(session)->abstract);
  sftp->last_errno = retcode;
  switch (retcode) {
  case 0UL:
    retcode = 0;
  break;
  case 11UL:
    retcode = ssh2_err(session, (-31), "File already exists and SSH_FXP_RENAME_OVERWRITE not specified");
  break;
  case 8UL:
    retcode = ssh2_err(session, (-31), "Operation Not Supported");
  break;
  default:
    retcode = ssh2_err(session, (-31), "SFTP Protocol Error");
  break;
  }
  return retcode;
}

c_fn int libssh2_sftp_rename_ex(LIBSSH2_SFTP * sftp, const char * source_filename, unsigned int source_filename_len, const char * dest_filename, unsigned int dest_filename_len, long flags) {
  int rc;
  if (!sftp)
    return (-39);
  do {
    libssh2_int64_t entry_time = ssh2_now();
    do {
      (rc) = (sftp_rename(sftp, source_filename, source_filename_len, dest_filename, dest_filename_len, flags));
      if (((rc) != (-37)) || !(sftp->channel->session) || !(sftp->channel->session)->api_block_mode)
        break;
      (rc) = ssh2_wait_socket(sftp->channel->session, entry_time);
    } while (!(rc));
  } while (0);
  return rc;
}

c_fn static int sftp_posix_rename(LIBSSH2_SFTP * sftp, const char * source_filename, size_t source_filename_len, const char * dest_filename, size_t dest_filename_len) {
  LIBSSH2_CHANNEL * channel = sftp->channel;
  LIBSSH2_SESSION * session = channel->session;
  uint32_t packet_len;
  size_t data_len = 0;
  unsigned char * packet;
  unsigned char * s;
  unsigned char * data = ((void *)0);
  ssize_t rc;
  uint32_t retcode;
  if (sftp->posix_rename_version != 1) {
    sftp->last_errno = 8UL;
    return ssh2_err(session, (-31), "Server does not support posix-rename@openssh.com");
  }
  packet_len = 45;
  if (packet_len + (uint32_t)source_filename_len < packet_len)
    return ssh2_err(session, (-41), "Input too large posix-rename@openssh.com");
  packet_len += (uint32_t)source_filename_len;
  if (packet_len + (uint32_t)dest_filename_len < packet_len)
    return ssh2_err(session, (-41), "Input too large (2) posix-rename@openssh.com");
  packet_len += (uint32_t)dest_filename_len;
  if (sftp->posix_rename_state == ssh2_NB_state_idle) {
    do {
    } while (0);
    s = packet = (session)->alloc(packet_len, &(session)->abstract);
    if (!packet)
      return ssh2_err(session, (-6), "Unable to allocate memory for FXP_EXTENDED packet");
    ssh2_store_u32(&s, packet_len - 4);
    *(s++) = 200;
    sftp->posix_rename_request_id = sftp->request_id++;
    ssh2_store_u32(&s, sftp->posix_rename_request_id);
    ssh2_store_str(&s, "posix-rename@openssh.com", 24);
    ssh2_store_str(&s, source_filename, source_filename_len);
    ssh2_store_str(&s, dest_filename, dest_filename_len);
    sftp->posix_rename_state = ssh2_NB_state_created;
  } else
    packet = sftp->posix_rename_packet;
  if (sftp->posix_rename_state == ssh2_NB_state_created) {
    rc = ssh2_channel_write(channel, 0, packet, packet_len);
    if (rc == (-37) || (0 <= rc && rc < (ssize_t)packet_len)) {
      sftp->posix_rename_packet = packet;
      return (-37);
    }
    (session)->free(packet, &(session)->abstract);
    sftp->posix_rename_packet = ((void *)0);
    if (rc < 0) {
      sftp->posix_rename_state = ssh2_NB_state_idle;
      return ssh2_err(session, (-7), "ssh2_channel_write() failed");
    }
    sftp->posix_rename_state = ssh2_NB_state_sent;
  }
  rc = sftp_packet_require(sftp, 101, sftp->posix_rename_request_id, &data, &data_len, 9);
  if (rc == (-37))
    return (int)rc;
  else
    if (rc == (-38)) {
      if (data_len > 0)
        (session)->free(data, &(session)->abstract);
      return ssh2_err(session, (-31), "SFTP posix_rename packet too short");
    } else
      if (rc) {
        sftp->posix_rename_state = ssh2_NB_state_idle;
        return ssh2_err(session, (int)rc, "Error waiting for FXP EXTENDED REPLY");
      }
  sftp->posix_rename_state = ssh2_NB_state_idle;
  retcode = ssh2_ntohu32(data + 5);
  (session)->free(data, &(session)->abstract);
  if (retcode != 0UL) {
    sftp->last_errno = retcode;
    return ssh2_err(session, (-31), "posix_rename failed");
  }
  return 0;
}

c_fn int libssh2_sftp_posix_rename_ex(LIBSSH2_SFTP * sftp, const char * source_filename, size_t source_filename_len, const char * dest_filename, size_t dest_filename_len) {
  int rc;
  if (!sftp)
    return (-39);
  do {
    libssh2_int64_t entry_time = ssh2_now();
    do {
      (rc) = (sftp_posix_rename(sftp, source_filename, source_filename_len, dest_filename, dest_filename_len));
      if (((rc) != (-37)) || !(sftp->channel->session) || !(sftp->channel->session)->api_block_mode)
        break;
      (rc) = ssh2_wait_socket(sftp->channel->session, entry_time);
    } while (!(rc));
  } while (0);
  return rc;
}

c_fn static int sftp_fstatvfs(LIBSSH2_SFTP_HANDLE * handle, LIBSSH2_SFTP_STATVFS * st) {
  static const unsigned char responses[2] = { 201, 101 };
  LIBSSH2_SFTP * sftp = handle->sftp;
  LIBSSH2_CHANNEL * channel = sftp->channel;
  LIBSSH2_SESSION * session = channel->session;
  size_t data_len = 0;
  uint32_t packet_len;
  unsigned char * packet;
  unsigned char * s;
  unsigned char * data = ((void *)0);
  ssize_t rc;
  unsigned int flag;
  packet_len = 20 + 17;
  if (packet_len + (uint32_t)handle->handle_len < packet_len)
    return ssh2_err(session, (-41), "Input too large sftp_fstatvfs");
  packet_len += (uint32_t)handle->handle_len;
  if (sftp->fstatvfs_state == ssh2_NB_state_idle) {
    sftp->last_errno = 0UL;
    do {
    } while (0);
    s = packet = (session)->alloc(packet_len, &(session)->abstract);
    if (!packet)
      return ssh2_err(session, (-6), "Unable to allocate memory for FXP_EXTENDED packet");
    ssh2_store_u32(&s, packet_len - 4);
    *(s++) = 200;
    sftp->fstatvfs_request_id = sftp->request_id++;
    ssh2_store_u32(&s, sftp->fstatvfs_request_id);
    ssh2_store_str(&s, "fstatvfs@openssh.com", 20);
    ssh2_store_str(&s, handle->handle, handle->handle_len);
    sftp->fstatvfs_state = ssh2_NB_state_created;
  } else
    packet = sftp->fstatvfs_packet;
  if (sftp->fstatvfs_state == ssh2_NB_state_created) {
    rc = ssh2_channel_write(channel, 0, packet, packet_len);
    if (rc == (-37) || (0 <= rc && rc < (ssize_t)packet_len)) {
      sftp->fstatvfs_packet = packet;
      return (-37);
    }
    (session)->free(packet, &(session)->abstract);
    sftp->fstatvfs_packet = ((void *)0);
    if (rc < 0) {
      sftp->fstatvfs_state = ssh2_NB_state_idle;
      return ssh2_err(session, (-7), "ssh2_channel_write() failed");
    }
    sftp->fstatvfs_state = ssh2_NB_state_sent;
  }
  rc = sftp_packet_requirev(sftp, 2, responses, sftp->fstatvfs_request_id, &data, &data_len, 9);
  if (rc == (-37))
    return (int)rc;
  else
    if (rc == (-38)) {
      if (data_len > 0)
        (session)->free(data, &(session)->abstract);
      return ssh2_err(session, (-31), "SFTP fstatvfs packet too short");
    } else
      if (rc) {
        sftp->fstatvfs_state = ssh2_NB_state_idle;
        return ssh2_err(session, (int)rc, "Error waiting for FXP EXTENDED REPLY");
      }
  if (data[0] == 101) {
    uint32_t retcode = ssh2_ntohu32(data + 5);
    sftp->fstatvfs_state = ssh2_NB_state_idle;
    (session)->free(data, &(session)->abstract);
    sftp->last_errno = retcode;
    return ssh2_err(session, (-31), "SFTP Protocol Error");
  }
  if (data_len < 93) {
    (session)->free(data, &(session)->abstract);
    sftp->fstatvfs_state = ssh2_NB_state_idle;
    return ssh2_err(session, (-31), "SFTP Protocol Error: short response");
  }
  sftp->fstatvfs_state = ssh2_NB_state_idle;
  st->f_bsize = ssh2_ntohu64(data + 5);
  st->f_frsize = ssh2_ntohu64(data + 13);
  st->f_blocks = ssh2_ntohu64(data + 21);
  st->f_bfree = ssh2_ntohu64(data + 29);
  st->f_bavail = ssh2_ntohu64(data + 37);
  st->f_files = ssh2_ntohu64(data + 45);
  st->f_ffree = ssh2_ntohu64(data + 53);
  st->f_favail = ssh2_ntohu64(data + 61);
  st->f_fsid = ssh2_ntohu64(data + 69);
  flag = (unsigned int)ssh2_ntohu64(data + 77);
  st->f_namemax = ssh2_ntohu64(data + 85);
  st->f_flag = (flag & 1) ? 1 : 0;
  st->f_flag |= (flag & 2) ? 2 : 0;
  (session)->free(data, &(session)->abstract);
  return 0;
}

c_fn int libssh2_sftp_fstatvfs(LIBSSH2_SFTP_HANDLE * handle, LIBSSH2_SFTP_STATVFS * st) {
  int rc;
  if (!handle || !st)
    return (-39);
  do {
    libssh2_int64_t entry_time = ssh2_now();
    do {
      (rc) = (sftp_fstatvfs(handle, st));
      if (((rc) != (-37)) || !(handle->sftp->channel->session) || !(handle->sftp->channel->session)->api_block_mode)
        break;
      (rc) = ssh2_wait_socket(handle->sftp->channel->session, entry_time);
    } while (!(rc));
  } while (0);
  return rc;
}

c_fn static int sftp_statvfs(LIBSSH2_SFTP * sftp, const char * path, unsigned int path_len, LIBSSH2_SFTP_STATVFS * st) {
  static const unsigned char responses[2] = { 201, 101 };
  LIBSSH2_CHANNEL * channel = sftp->channel;
  LIBSSH2_SESSION * session = channel->session;
  size_t data_len = 0;
  uint32_t packet_len;
  unsigned char * packet;
  unsigned char * s;
  unsigned char * data = ((void *)0);
  ssize_t rc;
  unsigned int flag;
  packet_len = 19 + 17;
  if (packet_len + (uint32_t)path_len < packet_len)
    return ssh2_err(session, (-41), "Input too large sftp_statvfs");
  packet_len += (uint32_t)path_len;
  if (sftp->statvfs_state == ssh2_NB_state_idle) {
    sftp->last_errno = 0UL;
    do {
    } while (0);
    s = packet = (session)->alloc(packet_len, &(session)->abstract);
    if (!packet)
      return ssh2_err(session, (-6), "Unable to allocate memory for FXP_EXTENDED packet");
    ssh2_store_u32(&s, packet_len - 4);
    *(s++) = 200;
    sftp->statvfs_request_id = sftp->request_id++;
    ssh2_store_u32(&s, sftp->statvfs_request_id);
    ssh2_store_str(&s, "statvfs@openssh.com", 19);
    ssh2_store_str(&s, path, path_len);
    sftp->statvfs_state = ssh2_NB_state_created;
  } else
    packet = sftp->statvfs_packet;
  if (sftp->statvfs_state == ssh2_NB_state_created) {
    rc = ssh2_channel_write(channel, 0, packet, packet_len);
    if (rc == (-37) || (0 <= rc && rc < (ssize_t)packet_len)) {
      sftp->statvfs_packet = packet;
      return (-37);
    }
    (session)->free(packet, &(session)->abstract);
    sftp->statvfs_packet = ((void *)0);
    if (rc < 0) {
      sftp->statvfs_state = ssh2_NB_state_idle;
      return ssh2_err(session, (-7), "ssh2_channel_write() failed");
    }
    sftp->statvfs_state = ssh2_NB_state_sent;
  }
  rc = sftp_packet_requirev(sftp, 2, responses, sftp->statvfs_request_id, &data, &data_len, 9);
  if (rc == (-37))
    return (int)rc;
  else
    if (rc == (-38)) {
      if (data_len > 0)
        (session)->free(data, &(session)->abstract);
      return ssh2_err(session, (-31), "SFTP statvfs packet too short");
    } else
      if (rc) {
        sftp->statvfs_state = ssh2_NB_state_idle;
        return ssh2_err(session, (int)rc, "Error waiting for FXP EXTENDED REPLY");
      }
  if (data[0] == 101) {
    uint32_t retcode = ssh2_ntohu32(data + 5);
    sftp->statvfs_state = ssh2_NB_state_idle;
    (session)->free(data, &(session)->abstract);
    sftp->last_errno = retcode;
    return ssh2_err(session, (-31), "SFTP Protocol Error");
  }
  if (data_len < 93) {
    (session)->free(data, &(session)->abstract);
    sftp->statvfs_state = ssh2_NB_state_idle;
    return ssh2_err(session, (-31), "SFTP Protocol Error: short response");
  }
  sftp->statvfs_state = ssh2_NB_state_idle;
  st->f_bsize = ssh2_ntohu64(data + 5);
  st->f_frsize = ssh2_ntohu64(data + 13);
  st->f_blocks = ssh2_ntohu64(data + 21);
  st->f_bfree = ssh2_ntohu64(data + 29);
  st->f_bavail = ssh2_ntohu64(data + 37);
  st->f_files = ssh2_ntohu64(data + 45);
  st->f_ffree = ssh2_ntohu64(data + 53);
  st->f_favail = ssh2_ntohu64(data + 61);
  st->f_fsid = ssh2_ntohu64(data + 69);
  flag = (unsigned int)ssh2_ntohu64(data + 77);
  st->f_namemax = ssh2_ntohu64(data + 85);
  st->f_flag = (flag & 1) ? 1 : 0;
  st->f_flag |= (flag & 2) ? 2 : 0;
  (session)->free(data, &(session)->abstract);
  return 0;
}

c_fn int libssh2_sftp_statvfs(LIBSSH2_SFTP * sftp, const char * path, size_t path_len, LIBSSH2_SFTP_STATVFS * st) {
  int rc;
  if (!sftp || !st)
    return (-39);
  do {
    libssh2_int64_t entry_time = ssh2_now();
    do {
      (rc) = (sftp_statvfs(sftp, path, (unsigned int)path_len, st));
      if (((rc) != (-37)) || !(sftp->channel->session) || !(sftp->channel->session)->api_block_mode)
        break;
      (rc) = ssh2_wait_socket(sftp->channel->session, entry_time);
    } while (!(rc));
  } while (0);
  return rc;
}

c_fn static int sftp_mkdir(LIBSSH2_SFTP * sftp, const char * path, unsigned int path_len, long mode) {
  LIBSSH2_CHANNEL * channel = sftp->channel;
  LIBSSH2_SESSION * session = channel->session;
  LIBSSH2_SFTP_ATTRIBUTES attrs = { 0, 0, 0, 0, 0, 0, 0 };
  size_t data_len = 0;
  uint32_t retcode;
  uint32_t packet_len;
  unsigned char * packet;
  unsigned char * s;
  unsigned char * data = ((void *)0);
  int rc;
  if (mode != (-1)) {
    attrs.flags = 4;
    attrs.permissions = mode | 16384;
  }
  packet_len = 13 + sftp_attrsize(attrs.flags);
  if (packet_len + (uint32_t)path_len < packet_len)
    return ssh2_err(session, (-41), "Input too large sftp_mkdir");
  packet_len += (uint32_t)path_len;
  if (sftp->mkdir_state == ssh2_NB_state_idle) {
    sftp->last_errno = 0UL;
    do {
    } while (0);
    s = packet = (session)->alloc(packet_len, &(session)->abstract);
    if (!packet)
      return ssh2_err(session, (-6), "Unable to allocate memory for FXP_MKDIR packet");
    ssh2_store_u32(&s, packet_len - 4);
    *(s++) = 14;
    sftp->mkdir_request_id = sftp->request_id++;
    ssh2_store_u32(&s, sftp->mkdir_request_id);
    ssh2_store_str(&s, path, path_len);
    s += sftp_attr2bin(s, &attrs);
    sftp->mkdir_state = ssh2_NB_state_created;
  } else
    packet = sftp->mkdir_packet;
  if (sftp->mkdir_state == ssh2_NB_state_created) {
    ssize_t nwritten;
    nwritten = ssh2_channel_write(channel, 0, packet, packet_len);
    if (nwritten == (-37)) {
      sftp->mkdir_packet = packet;
      return (int)nwritten;
    }
    (session)->free(packet, &(session)->abstract);
    sftp->mkdir_packet = ((void *)0);
    if ((ssize_t)packet_len != nwritten) {
      sftp->mkdir_state = ssh2_NB_state_idle;
      return ssh2_err(session, (-7), "ssh2_channel_write() failed");
    }
    sftp->mkdir_state = ssh2_NB_state_sent;
  }
  rc = sftp_packet_require(sftp, 101, sftp->mkdir_request_id, &data, &data_len, 9);
  if (rc == (-37))
    return rc;
  else
    if (rc == (-38)) {
      if (data_len > 0)
        (session)->free(data, &(session)->abstract);
      return ssh2_err(session, (-31), "SFTP mkdir packet too short");
    } else
      if (rc) {
        sftp->mkdir_state = ssh2_NB_state_idle;
        return ssh2_err(session, rc, "Error waiting for FXP STATUS");
      }
  sftp->mkdir_state = ssh2_NB_state_idle;
  retcode = ssh2_ntohu32(data + 5);
  (session)->free(data, &(session)->abstract);
  if (retcode == 0UL) {
    do {
    } while (0);
    return 0;
  } else {
    sftp->last_errno = retcode;
    return ssh2_err(session, (-31), "SFTP Protocol Error");
  }
}

c_fn int libssh2_sftp_mkdir_ex(LIBSSH2_SFTP * sftp, const char * path, unsigned int path_len, long mode) {
  int rc;
  if (!sftp)
    return (-39);
  do {
    libssh2_int64_t entry_time = ssh2_now();
    do {
      (rc) = (sftp_mkdir(sftp, path, path_len, mode));
      if (((rc) != (-37)) || !(sftp->channel->session) || !(sftp->channel->session)->api_block_mode)
        break;
      (rc) = ssh2_wait_socket(sftp->channel->session, entry_time);
    } while (!(rc));
  } while (0);
  return rc;
}

c_fn static int sftp_rmdir(LIBSSH2_SFTP * sftp, const char * path, unsigned int path_len) {
  LIBSSH2_CHANNEL * channel = sftp->channel;
  LIBSSH2_SESSION * session = channel->session;
  size_t data_len = 0;
  uint32_t retcode;
  uint32_t packet_len = 13;
  unsigned char * s;
  unsigned char * data = ((void *)0);
  int rc;
  if (packet_len + (uint32_t)path_len < packet_len)
    return ssh2_err(session, (-41), "Input too large sftp_rmdir");
  packet_len += (uint32_t)path_len;
  if (sftp->rmdir_state == ssh2_NB_state_idle) {
    sftp->last_errno = 0UL;
    do {
    } while (0);
    s = sftp->rmdir_packet = (session)->alloc(packet_len, &(session)->abstract);
    if (!sftp->rmdir_packet)
      return ssh2_err(session, (-6), "Unable to allocate memory for FXP_RMDIR packet");
    ssh2_store_u32(&s, packet_len - 4);
    *(s++) = 15;
    sftp->rmdir_request_id = sftp->request_id++;
    ssh2_store_u32(&s, sftp->rmdir_request_id);
    ssh2_store_str(&s, path, path_len);
    sftp->rmdir_state = ssh2_NB_state_created;
  }
  if (sftp->rmdir_state == ssh2_NB_state_created) {
    ssize_t nwritten;
    nwritten = ssh2_channel_write(channel, 0, sftp->rmdir_packet, packet_len);
    if (nwritten == (-37))
      return (int)nwritten;
    else
      if ((ssize_t)packet_len != nwritten) {
        do {
          (session)->free(sftp->rmdir_packet, &(session)->abstract);
          (sftp->rmdir_packet) = ((void *)0);
        } while (0);
        sftp->rmdir_state = ssh2_NB_state_idle;
        return ssh2_err(session, (-7), "Unable to send FXP_RMDIR command");
      }
    do {
      (session)->free(sftp->rmdir_packet, &(session)->abstract);
      (sftp->rmdir_packet) = ((void *)0);
    } while (0);
    sftp->rmdir_state = ssh2_NB_state_sent;
  }
  rc = sftp_packet_require(sftp, 101, sftp->rmdir_request_id, &data, &data_len, 9);
  if (rc == (-37))
    return rc;
  else
    if (rc == (-38)) {
      if (data_len > 0)
        (session)->free(data, &(session)->abstract);
      return ssh2_err(session, (-31), "SFTP rmdir packet too short");
    } else
      if (rc) {
        sftp->rmdir_state = ssh2_NB_state_idle;
        return ssh2_err(session, rc, "Error waiting for FXP STATUS");
      }
  sftp->rmdir_state = ssh2_NB_state_idle;
  retcode = ssh2_ntohu32(data + 5);
  (session)->free(data, &(session)->abstract);
  if (retcode == 0UL)
    return 0;
  else {
    sftp->last_errno = retcode;
    return ssh2_err(session, (-31), "SFTP Protocol Error");
  }
}

c_fn int libssh2_sftp_rmdir_ex(LIBSSH2_SFTP * sftp, const char * path, unsigned int path_len) {
  int rc;
  if (!sftp)
    return (-39);
  do {
    libssh2_int64_t entry_time = ssh2_now();
    do {
      (rc) = (sftp_rmdir(sftp, path, path_len));
      if (((rc) != (-37)) || !(sftp->channel->session) || !(sftp->channel->session)->api_block_mode)
        break;
      (rc) = ssh2_wait_socket(sftp->channel->session, entry_time);
    } while (!(rc));
  } while (0);
  return rc;
}

c_fn static int sftp_stat(LIBSSH2_SFTP * sftp, const char * path, unsigned int path_len, int stat_type, LIBSSH2_SFTP_ATTRIBUTES * attrs) {
  static const unsigned char stat_responses[2] = { 105, 101 };
  LIBSSH2_CHANNEL * channel = sftp->channel;
  LIBSSH2_SESSION * session = channel->session;
  size_t data_len = 0;
  uint32_t packet_len = 13 + ((stat_type == 2) ? sftp_attrsize(attrs->flags) : 0);
  unsigned char * s;
  unsigned char * data = ((void *)0);
  int rc;
  if (packet_len + (uint32_t)path_len < packet_len)
    return ssh2_err(session, (-41), "Input too large sftp_stat");
  packet_len += (uint32_t)path_len;
  if (sftp->stat_state == ssh2_NB_state_idle) {
    sftp->last_errno = 0UL;
    do {
    } while (0);
    s = sftp->stat_packet = (session)->alloc(packet_len, &(session)->abstract);
    if (!sftp->stat_packet)
      return ssh2_err(session, (-6), "Unable to allocate memory for FXP_*STAT packet");
    ssh2_store_u32(&s, packet_len - 4);
    switch (stat_type) {
    case 2:
      *(s++) = 9;
    break;
    case 1:
      *(s++) = 7;
    break;
    case 0:
    default:
      *(s++) = 17;
    }
    sftp->stat_request_id = sftp->request_id++;
    ssh2_store_u32(&s, sftp->stat_request_id);
    ssh2_store_str(&s, path, path_len);
    if (stat_type == 2)
      s += sftp_attr2bin(s, attrs);
    sftp->stat_state = ssh2_NB_state_created;
  }
  if (sftp->stat_state == ssh2_NB_state_created) {
    ssize_t nwritten;
    nwritten = ssh2_channel_write(channel, 0, sftp->stat_packet, packet_len);
    if (nwritten == (-37))
      return (int)nwritten;
    else
      if ((ssize_t)packet_len != nwritten) {
        do {
          (session)->free(sftp->stat_packet, &(session)->abstract);
          (sftp->stat_packet) = ((void *)0);
        } while (0);
        sftp->stat_state = ssh2_NB_state_idle;
        return ssh2_err(session, (-7), "Unable to send STAT/LSTAT/SETSTAT command");
      }
    do {
      (session)->free(sftp->stat_packet, &(session)->abstract);
      (sftp->stat_packet) = ((void *)0);
    } while (0);
    sftp->stat_state = ssh2_NB_state_sent;
  }
  rc = sftp_packet_requirev(sftp, 2, stat_responses, sftp->stat_request_id, &data, &data_len, 9);
  if (rc == (-37))
    return rc;
  else
    if (rc == (-38)) {
      if (data_len > 0)
        (session)->free(data, &(session)->abstract);
      return ssh2_err(session, (-31), "SFTP stat packet too short");
    } else
      if (rc) {
        sftp->stat_state = ssh2_NB_state_idle;
        return ssh2_err(session, rc, "Timeout waiting for status message");
      }
  sftp->stat_state = ssh2_NB_state_idle;
  if (data[0] == 101) {
    uint32_t retcode;
    retcode = ssh2_ntohu32(data + 5);
    (session)->free(data, &(session)->abstract);
    if (retcode == 0UL) {
      memset(attrs, 0, (sizeof(LIBSSH2_SFTP_ATTRIBUTES)));
      return 0;
    } else {
      sftp->last_errno = retcode;
      return ssh2_err(session, (-31), "SFTP Protocol Error");
    }
  }
  memset(attrs, 0, (sizeof(LIBSSH2_SFTP_ATTRIBUTES)));
  if (sftp_bin2attr(attrs, data + 5, data_len - 5) < 0) {
    (session)->free(data, &(session)->abstract);
    return ssh2_err(session, (-31), "Attributes too short in SFTP fstat");
  }
  (session)->free(data, &(session)->abstract);
  return 0;
}

c_fn int libssh2_sftp_stat_ex(LIBSSH2_SFTP * sftp, const char * path, unsigned int path_len, int stat_type, LIBSSH2_SFTP_ATTRIBUTES * attrs) {
  int rc;
  if (!sftp)
    return (-39);
  do {
    libssh2_int64_t entry_time = ssh2_now();
    do {
      (rc) = (sftp_stat(sftp, path, path_len, stat_type, attrs));
      if (((rc) != (-37)) || !(sftp->channel->session) || !(sftp->channel->session)->api_block_mode)
        break;
      (rc) = ssh2_wait_socket(sftp->channel->session, entry_time);
    } while (!(rc));
  } while (0);
  return rc;
}

c_fn static int sftp_symlink(LIBSSH2_SFTP * sftp, const char * path, unsigned int path_len, char * target, unsigned int target_len, int link_type) {
  static const unsigned char link_responses[2] = { 104, 101 };
  LIBSSH2_CHANNEL * channel = sftp->channel;
  LIBSSH2_SESSION * session = channel->session;
  size_t data_len = 0;
  size_t lk_len;
  uint32_t packet_len;
  unsigned char * s;
  unsigned char * data = ((void *)0);
  struct string_buf buf;
  int retcode;
  unsigned char packet_type;
  uint32_t tmp_u32;
  unsigned char * lk_target;
  packet_len = 13;
  if (packet_len + (uint32_t)path_len < packet_len)
    return ssh2_err(session, (-41), "Input too large sftp_symlink");
  packet_len += (uint32_t)path_len;
  if (link_type == 0) {
    if ((target_len + 4) < target_len || (packet_len + 4 + target_len) < packet_len)
      return ssh2_err(session, (-41), "Input too large (2) sftp_symlink");
    else
      packet_len += (4 + target_len);
  }
  if (sftp->symlink_state == ssh2_NB_state_idle) {
    sftp->last_errno = 0UL;
    if (sftp->version < 3 && link_type != 2)
      return ssh2_err(session, (-31), "Server does not support SYMLINK or READLINK");
    s = sftp->symlink_packet = (session)->alloc(packet_len, &(session)->abstract);
    if (!sftp->symlink_packet)
      return ssh2_err(session, (-6), "Unable to allocate memory for SYMLINK/READLINK/REALPATH packet");
    do {
    } while (0);
    ssh2_store_u32(&s, packet_len - 4);
    switch (link_type) {
    case 2:
      *(s++) = 16;
    break;
    case 0:
      *(s++) = 20;
    break;
    case 1:
    default:
      *(s++) = 19;
    }
    sftp->symlink_request_id = sftp->request_id++;
    ssh2_store_u32(&s, sftp->symlink_request_id);
    ssh2_store_str(&s, path, path_len);
    if (link_type == 0)
      ssh2_store_str(&s, target, target_len);
    sftp->symlink_state = ssh2_NB_state_created;
  }
  if (sftp->symlink_state == ssh2_NB_state_created) {
    ssize_t rc = ssh2_channel_write(channel, 0, sftp->symlink_packet, packet_len);
    if (rc == (-37))
      return (int)rc;
    else
      if ((ssize_t)packet_len != rc) {
        do {
          (session)->free(sftp->symlink_packet, &(session)->abstract);
          (sftp->symlink_packet) = ((void *)0);
        } while (0);
        sftp->symlink_state = ssh2_NB_state_idle;
        return ssh2_err(session, (-7), "Unable to send SYMLINK/READLINK command");
      }
    do {
      (session)->free(sftp->symlink_packet, &(session)->abstract);
      (sftp->symlink_packet) = ((void *)0);
    } while (0);
    sftp->symlink_state = ssh2_NB_state_sent;
  }
  retcode = sftp_packet_requirev(sftp, 2, link_responses, sftp->symlink_request_id, &data, &data_len, 9);
  if (retcode == (-37))
    return retcode;
  else
    if (retcode == (-38)) {
      if (data_len > 0)
        (session)->free(data, &(session)->abstract);
      return ssh2_err(session, (-31), "SFTP symlink packet too short");
    } else
      if (retcode) {
        sftp->symlink_state = ssh2_NB_state_idle;
        return ssh2_err(session, retcode, "Error waiting for status message");
      }
  sftp->symlink_state = ssh2_NB_state_idle;
  buf.data = ((void *)(uintptr_t)(const void *)(data));
  buf.dataptr = buf.data;
  buf.len = data_len;
  if (ssh2_get_byte(&buf, &packet_type)) {
    (session)->free(data, &(session)->abstract);
    return ssh2_err(session, (-31), "SFTP Protocol Error (type)");
  }
  if (ssh2_get_u32(&buf, &tmp_u32)) {
    (session)->free(data, &(session)->abstract);
    return ssh2_err(session, (-31), "SFTP Protocol Error (id)");
  }
  if (packet_type == 101) {
    if (ssh2_get_u32(&buf, &tmp_u32)) {
      (session)->free(data, &(session)->abstract);
      return ssh2_err(session, (-31), "SFTP Protocol Error (code)");
    }
    retcode = (int)tmp_u32;
    (session)->free(data, &(session)->abstract);
    if (retcode == 0UL)
      return 0;
    else {
      sftp->last_errno = retcode;
      return ssh2_err(session, (-31), "SFTP Protocol Error");
    }
  }
  if (link_type == 0) {
    (session)->free(data, &(session)->abstract);
    return ssh2_err(session, (-31), "SFTP Protocol Error (unexpected SYMLINK reply)");
  }
  if (ssh2_get_u32(&buf, &tmp_u32) || tmp_u32 < 1) {
    (session)->free(data, &(session)->abstract);
    return ssh2_err(session, (-31), "Invalid READLINK/REALPATH response, no name entries");
  }
  if (ssh2_get_string(&buf, &lk_target, &lk_len) == 0) {
    if (lk_len < target_len) {
      memcpy(target, lk_target, lk_len);
      target[lk_len] = '\x00';
      retcode = (int)lk_len;
    } else
      retcode = (-38);
  } else {
    (session)->free(data, &(session)->abstract);
    return ssh2_err(session, (-31), "SFTP Protocol Error (filename)");
  }
  (session)->free(data, &(session)->abstract);
  return retcode;
}

c_fn int libssh2_sftp_symlink_ex(LIBSSH2_SFTP * sftp, const char * path, unsigned int path_len, char * target, unsigned int target_len, int link_type) {
  int rc;
  if (!sftp)
    return (-39);
  do {
    libssh2_int64_t entry_time = ssh2_now();
    do {
      (rc) = (sftp_symlink(sftp, path, path_len, target, target_len, link_type));
      if (((rc) != (-37)) || !(sftp->channel->session) || !(sftp->channel->session)->api_block_mode)
        break;
      (rc) = ssh2_wait_socket(sftp->channel->session, entry_time);
    } while (!(rc));
  } while (0);
  return rc;
}

c_fn unsigned long libssh2_sftp_last_error(LIBSSH2_SFTP * sftp)
  requires opt_sftp_rd(sftp);
  ensures sftp_last_err_post(sftp, ret);
{
  if (!sftp)
    return 0;
  return sftp->last_errno;
}

c_fn LIBSSH2_CHANNEL * libssh2_sftp_get_channel(LIBSSH2_SFTP * sftp)
  requires opt_sftp_rd(sftp);
  ensures sftp_get_chan_post(sftp, ret);
{
  if (!sftp)
    return ((void *)0);
  return sftp->channel;
}

c_tu_end sourceTU

end Libssh2.Sftp
