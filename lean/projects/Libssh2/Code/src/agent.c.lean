import C99.DSL
import Libssh2.Contract

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace Libssh2.Agent

open C99 Machine C99.Spec Libssh2.Spec

abbrev OptAgentRd (tags : TypeEnv) (m : Mem) (p : Val) : Prop :=
  OptStructObj tags m "_LIBSSH2_AGENT" p
abbrev AgentPathPost (tags : TypeEnv) (m : Mem) (p r : Val) : Prop :=
  OptFieldVal tags m "_LIBSSH2_AGENT" ["identity_agent_path"] .null p r

c_spec_lib C99.Spec
c_spec_pred opt_agent_rd [tags, m] := Libssh2.Agent.OptAgentRd
c_spec_pred agent_path_post [tags, m'] := Libssh2.Agent.AgentPathPost

c_tu_begin sourceTU "src/agent.c"


c_typedef unsigned long size_t;

c_typedef unsigned char __uint8_t;

c_typedef unsigned int __uint32_t;

c_typedef long __time_t;

c_typedef long __ssize_t;

c_typedef unsigned int __socklen_t;

c_typedef __ssize_t ssize_t;

c_pp "extern void * memcpy(void *restrict, const void *restrict, size_t) __attribute__((nothrow, nonnull(1, 2)));"
c_proto extern void * memcpy(void * __dest, const void * __src, size_t __n);

c_pp "extern void * memset(void *, int, size_t) __attribute__((nothrow, nonnull(1)));"
c_proto extern void * memset(void * __s, int __c, size_t __n);

c_pp "extern int strcmp(const char *, const char *) __attribute__((nothrow, pure, nonnull(1, 2)));"
c_proto extern int strcmp(const char * __s1, const char * __s2);

c_pp "extern unsigned long strlen(const char *) __attribute__((nothrow, pure, nonnull(1)));"
c_proto extern unsigned long strlen(const char * __s);

c_typedef __time_t time_t;

c_struct iovec {
  void * iov_base;
  size_t iov_len;
};

c_typedef __socklen_t socklen_t;

c_enum __socket_type {
  SOCK_STREAM = 1,
  SOCK_DGRAM = 2,
  SOCK_RAW = 3,
  SOCK_RDM = 4,
  SOCK_SEQPACKET = 5,
  SOCK_DCCP = 6,
  SOCK_PACKET = 10,
  SOCK_CLOEXEC = 524288,
  SOCK_NONBLOCK = 2048
};

c_typedef unsigned short sa_family_t;

c_pp "struct __attribute__((may_alias)) sockaddr;"
c_struct sockaddr {
  sa_family_t sa_family;
  char sa_data[14];
};

c_pp "extern int socket(int, int, int) __attribute__((nothrow));"
c_proto extern int socket(int __domain, int __type, int __protocol);

c_proto extern int connect(int __fd, const struct sockaddr * __addr, socklen_t __len);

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
c_pp "#pragma clang diagnostic push"
c_pp "#pragma clang diagnostic ignored \"-Wreserved-identifier\""
c_fwd struct _LIBSSH2_AGENT;

c_pp "#pragma clang diagnostic pop"
c_pp "#pragma clang diagnostic push"
c_pp "#pragma clang diagnostic ignored \"-Wreserved-identifier\""
c_typedef struct _LIBSSH2_AGENT LIBSSH2_AGENT;

c_pp "#pragma clang diagnostic pop"
c_struct libssh2_agent_publickey {
  unsigned int magic;
  void * node;
  unsigned char * blob;
  size_t blob_len;
  char * comment;
};

c_proto LIBSSH2_AGENT * libssh2_agent_init(LIBSSH2_SESSION * session);

c_proto int libssh2_agent_connect(LIBSSH2_AGENT * agent);

c_proto int libssh2_agent_list_identities(LIBSSH2_AGENT * agent);

c_proto int libssh2_agent_get_identity(LIBSSH2_AGENT * agent, struct libssh2_agent_publickey * * store, struct libssh2_agent_publickey * prev);

c_proto int libssh2_agent_userauth(LIBSSH2_AGENT * agent, const char * username, struct libssh2_agent_publickey * identity);

c_proto int libssh2_agent_sign(LIBSSH2_AGENT * agent, struct libssh2_agent_publickey * identity, unsigned char * * sig, size_t * s_len, const unsigned char * data, size_t d_len, const char * method, unsigned int method_len);

c_proto int libssh2_agent_disconnect(LIBSSH2_AGENT * agent);

c_proto void libssh2_agent_free(LIBSSH2_AGENT * agent);

c_proto void libssh2_agent_set_identity_path(LIBSSH2_AGENT * agent, const char * path);

c_proto const char * libssh2_agent_get_identity_path(LIBSSH2_AGENT * agent);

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
c_proto extern int close(int __fd);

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

c_proto uint32_t ssh2_ntohu32(const unsigned char * buf);

c_proto void ssh2_htonu32(unsigned char * buf, uint32_t value);

c_proto void ssh2_store_u32(unsigned char * * buf, uint32_t value);

c_proto int ssh2_store_str(unsigned char * * buf, const void * str, size_t len);

c_proto void * ssh2_calloc(LIBSSH2_SESSION * session, size_t size);

c_pp "extern char * getenv(const char *) __attribute__((nothrow, nonnull(1)));"
c_proto extern char * getenv(const char * __name);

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

c_pp "struct __attribute__((may_alias)) sockaddr_un;"
c_struct sockaddr_un {
  sa_family_t sun_family;
  char sun_path[108];
};

c_proto int ssh2_userauth_publickey(LIBSSH2_SESSION * session, const char * username, size_t username_len, const unsigned char * pubkeydata, size_t pubkeydata_len, int (*sign_callback)(LIBSSH2_SESSION *, unsigned char * *, size_t *, const unsigned char *, size_t, void * *), void * abstract);

c_proto void ssh2_userauth_plain_method(char * method);

c_proto int ssh2_wait_socket(LIBSSH2_SESSION * session, libssh2_int64_t start_time);

c_typedef enum { agent_NB_state_init = 0, agent_NB_state_request_created, agent_NB_state_request_length_sent, agent_NB_state_request_sent, agent_NB_state_response_length_received, agent_NB_state_response_received } agent_nonblocking_states;

c_struct agent_transaction_ctx {
  unsigned char * request;
  size_t request_len;
  unsigned char * response;
  size_t response_len;
  agent_nonblocking_states state;
  size_t send_recv_total;
};

c_struct agent_publickey {
  struct list_node node;
  struct libssh2_agent_publickey external;
};

c_struct agent_ops {
  int (*connect_it)(LIBSSH2_AGENT *);
  int (*transact)(LIBSSH2_AGENT *, struct agent_transaction_ctx *);
  int (*disconnect)(LIBSSH2_AGENT *);
};

c_struct _LIBSSH2_AGENT {
  LIBSSH2_SESSION * session;
  libssh2_socket_t fd;
  struct agent_ops * ops;
  struct agent_transaction_ctx transctx;
  struct agent_publickey * identity;
  struct list_head head;
  char * identity_agent_path;
};

c_fn static int agent_connect_unix(LIBSSH2_AGENT * agent) {
  const char * path;
  struct sockaddr_un s_un;
  size_t plen;
  path = agent->identity_agent_path;
  if (!path) {
    path = getenv("SSH_AUTH_SOCK");
    if (!path)
      return ssh2_err(agent->session, (-39), "no auth sock variable");
  }
  agent->fd = socket(1, SOCK_STREAM, 0);
  if (agent->fd < 0)
    return ssh2_err(agent->session, (-45), "failed creating socket");
  plen = strlen(path);
  if (plen >= (sizeof((s_un.sun_path)))) {
    close(agent->fd);
    return ssh2_err(agent->session, (-42), "SSH_AUTH_SOCK path too long");
  }
  s_un.sun_family = 1;
  memcpy(s_un.sun_path, path, plen);
  s_un.sun_path[plen] = '\x00';
  if (connect(agent->fd, (struct sockaddr *)&s_un, (sizeof((s_un)))) != 0) {
    close(agent->fd);
    return ssh2_err(agent->session, (-42), "failed connecting with agent");
  }
  return 0;
}

c_fn static ssize_t agent_send_all(ssize_t (*func)(libssh2_socket_t, const void *, size_t, int, void * *), libssh2_socket_t socket, const void * buffer, size_t length, int flags, void * * abstract) {
  do {
    size_t finished = 0;
    while (finished < (length)) {
      ssize_t rc;
      rc = (func)(socket, (char *)(((void *)(uintptr_t)(const void *)(buffer))) + finished, (length) - finished, flags, abstract);
      if (rc < 0)
        return rc;
      else
        if (!rc)
          return (-13);
      finished += rc;
    }
    return finished;
  } while (0);
}

c_fn static ssize_t agent_recv_all(ssize_t (*func)(libssh2_socket_t, void *, size_t, int, void * *), libssh2_socket_t socket, void * buffer, size_t length, int flags, void * * abstract) {
  do {
    size_t finished = 0;
    while (finished < (length)) {
      ssize_t rc;
      rc = (func)(socket, (char *)(buffer) + finished, (length) - finished, flags, abstract);
      if (rc < 0)
        return rc;
      else
        if (!rc)
          return (-13);
      finished += rc;
    }
    return finished;
  } while (0);
}

c_fn static int agent_transact_unix(LIBSSH2_AGENT * agent, struct agent_transaction_ctx * transctx) {
  unsigned char buf[4];
  int rc;
  if (transctx->state == agent_NB_state_request_created) {
    ssh2_htonu32(buf, (uint32_t)transctx->request_len);
    rc = (int)agent_send_all(agent->session->send_cb, agent->fd, buf, (sizeof((buf))), 0, &agent->session->abstract);
    if (rc == -11)
      return (-37);
    else
      if (rc < 0)
        return ssh2_err(agent->session, (-7), "agent send failed");
    transctx->state = agent_NB_state_request_length_sent;
  }
  if (transctx->state == agent_NB_state_request_length_sent) {
    rc = (int)agent_send_all(agent->session->send_cb, agent->fd, transctx->request, transctx->request_len, 0, &agent->session->abstract);
    if (rc == -11)
      return (-37);
    else
      if (rc < 0)
        return ssh2_err(agent->session, (-7), "agent send failed");
    transctx->state = agent_NB_state_request_sent;
  }
  if (transctx->state == agent_NB_state_request_sent) {
    rc = (int)agent_recv_all(agent->session->recv_cb, agent->fd, buf, (sizeof((buf))), 0, &agent->session->abstract);
    if (rc < 0) {
      if (rc == -11)
        return (-37);
      return ssh2_err(agent->session, (-43), "agent recv failed");
    }
    transctx->response_len = ssh2_ntohu32(buf);
    if (transctx->response_len > 8192 - 4) {
      return ssh2_err(agent->session, (-42), "agent response too large");
    }
    transctx->response = (agent->session)->alloc(transctx->response_len, &(agent->session)->abstract);
    if (!transctx->response)
      return ssh2_err(agent->session, (-6), "agent malloc failed");
    transctx->state = agent_NB_state_response_length_received;
  }
  if (transctx->state == agent_NB_state_response_length_received) {
    rc = (int)agent_recv_all(agent->session->recv_cb, agent->fd, transctx->response, transctx->response_len, 0, &agent->session->abstract);
    if (rc < 0) {
      if (rc == -11)
        return (-37);
      return ssh2_err(agent->session, (-43), "agent recv failed");
    }
    transctx->state = agent_NB_state_response_received;
  }
  return 0;
}

c_fn static int agent_disconnect_unix(LIBSSH2_AGENT * agent) {
  if (close(agent->fd) == -1)
    return ssh2_err(agent->session, (-13), "failed closing the agent socket");
  agent->fd = (-1);
  return 0;
}

c_global static struct agent_ops agent_ops_unix = { agent_connect_unix, agent_transact_unix, agent_disconnect_unix };

c_struct c2lean_anon_1 {
  const char * name;
  struct agent_ops * ops;
};

c_global static struct c2lean_anon_1 agent_supported_backends[2] = { { "Unix", &agent_ops_unix }, { ((void *)0), ((void *)0) } };

c_fn static int agent_sign(LIBSSH2_SESSION * session, unsigned char * * sig, size_t * sig_len, const unsigned char * data, size_t data_len, void * * abstract) {
  LIBSSH2_AGENT * agent = (LIBSSH2_AGENT *)(*abstract);
  struct agent_transaction_ctx * transctx = &agent->transctx;
  struct agent_publickey * identity = agent->identity;
  size_t len;
  size_t method_len;
  unsigned char * s;
  int rc;
  char * method_name = ((void *)0);
  uint32_t sign_flags = 0;
  len = 1 + 4 + 4 + 4;
  if (identity->external.blob_len > (4294967295U) - len || data_len > (4294967295U) - len - identity->external.blob_len)
    return ssh2_err(session, (-41), "Agent sign request too large");
  len += identity->external.blob_len + data_len;
  if (!agent->ops)
    return ssh2_err(session, (-39), "agent not connected");
  if (transctx->state == agent_NB_state_init) {
    s = transctx->request = (session)->alloc(len, &(session)->abstract);
    if (!transctx->request)
      return ssh2_err(session, (-6), "out of memory");
    *s++ = 13;
    ssh2_store_str(&s, identity->external.blob, identity->external.blob_len);
    ssh2_store_str(&s, data, data_len);
    if (session->userauth_pblc_method && *session->userauth_pblc_method) {
      if (!strcmp(session->userauth_pblc_method, "rsa-sha2-512"))
        sign_flags = 4;
      else
        if (!strcmp(session->userauth_pblc_method, "rsa-sha2-256"))
          sign_flags = 2;
    }
    ssh2_store_u32(&s, sign_flags);
    transctx->request_len = s - transctx->request;
    transctx->send_recv_total = 0;
    transctx->state = agent_NB_state_request_created;
  }
  if (*transctx->request != 13)
    return ssh2_err(session, (-39), "illegal request");
  rc = agent->ops->transact(agent, transctx);
  if (rc)
    goto error;
  do {
    (session)->free(transctx->request, &(session)->abstract);
    (transctx->request) = ((void *)0);
  } while (0);
  len = transctx->response_len;
  s = transctx->response;
  if (len < 1) {
    rc = (-42);
    goto error;
  }
  if (*s != 14) {
    rc = (-42);
    goto error;
  }
  len.-;
  s++;
  if (len < 4) {
    rc = (-42);
    goto error;
  }
  len -= 4;
  s += 4;
  if (len < 4) {
    rc = (-42);
    goto error;
  }
  method_len = ssh2_ntohu32(s);
  len -= 4;
  s += 4;
  if (len < method_len) {
    rc = (-42);
    goto error;
  }
  method_name = (session)->alloc(method_len + 1, &(session)->abstract);
  if (!method_name) {
    rc = (-6);
    goto error;
  }
  memcpy(method_name, s, method_len);
  method_name[method_len] = '\x00';
  len -= method_len;
  s += method_len;
  ssh2_userauth_plain_method(session->userauth_pblc_method);
  if (method_len != strlen(method_name)) {
    do {
    } while (0);
    rc = (-34);
    goto error;
  }
  if (strcmp(method_name, session->userauth_pblc_method)) {
    do {
    } while (0);
    rc = (-51);
    goto error;
  }
  if (len < 4) {
    rc = (-42);
    goto error;
  }
  *sig_len = ssh2_ntohu32(s);
  len -= 4;
  s += 4;
  if (len < *sig_len) {
    rc = (-42);
    goto error;
  }
  *sig = (session)->alloc(*sig_len, &(session)->abstract);
  if (!*sig) {
    rc = (-6);
    goto error;
  }
  memcpy(*sig, s, *sig_len);
  error:
  if (method_name)
    (session)->free(method_name, &(session)->abstract);
  do {
    (session)->free(transctx->request, &(session)->abstract);
    (transctx->request) = ((void *)0);
  } while (0);
  do {
    (session)->free(transctx->response, &(session)->abstract);
    (transctx->response) = ((void *)0);
  } while (0);
  transctx->state = agent_NB_state_init;
  return ssh2_err(session, rc, "agent sign failure");
}

c_fn static int agent_list_identities(LIBSSH2_AGENT * agent) {
  static const unsigned char c = 11;
  struct agent_transaction_ctx * transctx = &agent->transctx;
  ssize_t len;
  size_t num_identities;
  unsigned char * s;
  int rc;
  if (transctx->state == agent_NB_state_init) {
    transctx->request = ((void *)(uintptr_t)(const void *)(&c));
    transctx->request_len = 1;
    transctx->send_recv_total = 0;
    transctx->state = agent_NB_state_request_created;
  }
  if (*transctx->request != 11)
    return ssh2_err(agent->session, (-39), "illegal agent request");
  if (!agent->ops)
    return ssh2_err(agent->session, (-39), "agent not connected");
  rc = agent->ops->transact(agent, transctx);
  if (rc) {
    do {
      (agent->session)->free(transctx->response, &(agent->session)->abstract);
      (transctx->response) = ((void *)0);
    } while (0);
    return rc;
  }
  transctx->request = ((void *)0);
  len = transctx->response_len;
  s = transctx->response;
  if (len < 1) {
    rc = (-42);
    goto error;
  }
  if (*s != 12) {
    rc = (-42);
    goto error;
  }
  len.-;
  s++;
  if (len < 4) {
    rc = (-42);
    goto error;
  }
  num_identities = ssh2_ntohu32(s);
  len -= 4;
  s += 4;
  if (num_identities > 1024) {
    rc = (-41);
    goto error;
  }
  while (num_identities.-) {
    struct agent_publickey * identity;
    size_t comment_len;
    if (len < 4) {
      rc = (-42);
      goto error;
    }
    identity = (agent->session)->alloc((sizeof((*identity))), &(agent->session)->abstract);
    if (!identity) {
      rc = (-6);
      goto error;
    }
    identity->external.blob_len = ssh2_ntohu32(s);
    len -= 4;
    s += 4;
    if (identity->external.blob_len > (256 * 1024)) {
      rc = (-41);
      (agent->session)->free(identity, &(agent->session)->abstract);
      goto error;
    }
    if ((size_t)len < identity->external.blob_len) {
      rc = (-42);
      (agent->session)->free(identity, &(agent->session)->abstract);
      goto error;
    }
    identity->external.blob = (agent->session)->alloc(identity->external.blob_len, &(agent->session)->abstract);
    if (!identity->external.blob) {
      rc = (-6);
      (agent->session)->free(identity, &(agent->session)->abstract);
      goto error;
    }
    memcpy(identity->external.blob, s, identity->external.blob_len);
    len -= identity->external.blob_len;
    s += identity->external.blob_len;
    if (len < 4) {
      rc = (-42);
      (agent->session)->free(identity->external.blob, &(agent->session)->abstract);
      (agent->session)->free(identity, &(agent->session)->abstract);
      goto error;
    }
    comment_len = ssh2_ntohu32(s);
    len -= 4;
    s += 4;
    if (comment_len > (64 * 1024)) {
      rc = (-41);
      (agent->session)->free(identity->external.blob, &(agent->session)->abstract);
      (agent->session)->free(identity, &(agent->session)->abstract);
      goto error;
    }
    if (comment_len > (size_t)len) {
      rc = (-42);
      (agent->session)->free(identity->external.blob, &(agent->session)->abstract);
      (agent->session)->free(identity, &(agent->session)->abstract);
      goto error;
    }
    len -= comment_len;
    identity->external.comment = (agent->session)->alloc(comment_len + 1, &(agent->session)->abstract);
    if (!identity->external.comment) {
      rc = (-6);
      (agent->session)->free(identity->external.blob, &(agent->session)->abstract);
      (agent->session)->free(identity, &(agent->session)->abstract);
      goto error;
    }
    identity->external.comment[comment_len] = '\x00';
    memcpy(identity->external.comment, s, comment_len);
    s += comment_len;
    ssh2_list_add(&agent->head, &identity->node);
  }
  error:
  do {
    (agent->session)->free(transctx->response, &(agent->session)->abstract);
    (transctx->response) = ((void *)0);
  } while (0);
  return ssh2_err(agent->session, rc, "agent list id failed");
}

c_fn static void agent_free_identities(LIBSSH2_AGENT * agent) {
  struct agent_publickey * node;
  struct agent_publickey * next;
  for (node = ssh2_list_first(&agent->head); node; node = next) {
    next = ssh2_list_next(&node->node);
    (agent->session)->free(node->external.blob, &(agent->session)->abstract);
    (agent->session)->free(node->external.comment, &(agent->session)->abstract);
    (agent->session)->free(node, &(agent->session)->abstract);
  }
  ssh2_list_init(&agent->head);
}

c_fn static struct libssh2_agent_publickey * agent_publickey_to_external(struct agent_publickey * node) {
  struct libssh2_agent_publickey * ext = &node->external;
  ext->magic = 1004469970;
  ext->node = node;
  return ext;
}

c_fn LIBSSH2_AGENT * libssh2_agent_init(LIBSSH2_SESSION * session) {
  LIBSSH2_AGENT * agent;
  agent = ssh2_calloc(session, (sizeof((*agent))));
  if (!agent) {
    ssh2_err(session, (-6), "Unable to allocate space for agent connection");
    return ((void *)0);
  }
  agent->fd = (-1);
  agent->session = session;
  agent->identity_agent_path = ((void *)0);
  ssh2_list_init(&agent->head);
  return agent;
}

c_fn int libssh2_agent_connect(LIBSSH2_AGENT * agent) {
  int i;
  int rc = (-33);
  if (!agent)
    return (-39);
  for (i = 0; agent_supported_backends[i].name; i++) {
    agent->ops = agent_supported_backends[i].ops;
    rc = agent->ops->connect_it(agent);
    if (!rc)
      return 0;
  }
  return rc;
}

c_fn int libssh2_agent_list_identities(LIBSSH2_AGENT * agent) {
  if (!agent)
    return (-39);
  memset(&agent->transctx, 0, (sizeof((agent->transctx))));
  agent_free_identities(agent);
  return agent_list_identities(agent);
}

c_fn int libssh2_agent_get_identity(LIBSSH2_AGENT * agent, struct libssh2_agent_publickey * * store, struct libssh2_agent_publickey * prev) {
  struct agent_publickey * node;
  if (!agent)
    return (-39);
  if (prev && prev->node) {
    struct agent_publickey * prev_node = prev->node;
    node = ssh2_list_next(&prev_node->node);
  } else
    node = ssh2_list_first(&agent->head);
  if (!node)
    return 1;
  *store = agent_publickey_to_external(node);
  return 0;
}

c_fn int libssh2_agent_userauth(LIBSSH2_AGENT * agent, const char * username, struct libssh2_agent_publickey * identity) {
  void * abstract = agent;
  int rc;
  if (!agent)
    return (-39);
  if (agent->session->userauth_pblc_state == ssh2_NB_state_idle) {
    memset(&agent->transctx, 0, (sizeof((agent->transctx))));
    agent->identity = identity->node;
  }
  do {
    libssh2_int64_t entry_time = ssh2_now();
    do {
      (rc) = (ssh2_userauth_publickey(agent->session, username, strlen(username), identity->blob, identity->blob_len, agent_sign, &abstract));
      if (((rc) != (-37)) || !(agent->session) || !(agent->session)->api_block_mode)
        break;
      (rc) = ssh2_wait_socket(agent->session, entry_time);
    } while (!(rc));
  } while (0);
  return rc;
}

c_fn int libssh2_agent_sign(LIBSSH2_AGENT * agent, struct libssh2_agent_publickey * identity, unsigned char * * sig, size_t * s_len, const unsigned char * data, size_t d_len, const char * method, unsigned int method_len) {
  void * abstract = agent;
  int rc;
  uint32_t key_kind_len;
  if (!agent || !identity || !method)
    return (-39);
  if (agent->session->userauth_pblc_state == ssh2_NB_state_idle) {
    memset(&agent->transctx, 0, (sizeof((agent->transctx))));
    agent->identity = identity->node;
  }
  if (identity->blob_len < (sizeof(uint32_t)))
    return (-38);
  key_kind_len = ssh2_ntohu32(identity->blob);
  if (identity->blob_len - (sizeof(uint32_t)) < key_kind_len)
    return (-38);
  if (method_len > 40000)
    return (-41);
  agent->session->userauth_pblc_method = (agent->session)->alloc(method_len + 1, &(agent->session)->abstract);
  if (!agent->session->userauth_pblc_method)
    return (-6);
  memcpy(agent->session->userauth_pblc_method, method, method_len);
  agent->session->userauth_pblc_method[method_len] = '\x00';
  if (method_len != strlen(agent->session->userauth_pblc_method)) {
    rc = ssh2_err(agent->session, (-34), "Identity method contains null byte");
    goto cleanup;
  }
  rc = agent_sign(agent->session, sig, s_len, data, d_len, &abstract);
  cleanup:
  do {
    (agent->session)->free(agent->session->userauth_pblc_method, &(agent->session)->abstract);
    (agent->session->userauth_pblc_method) = ((void *)0);
  } while (0);
  return rc;
}

c_fn int libssh2_agent_disconnect(LIBSSH2_AGENT * agent) {
  if (!agent)
    return (-39);
  if (agent->ops && agent->fd != (-1))
    return agent->ops->disconnect(agent);
  return 0;
}

c_fn void libssh2_agent_free(LIBSSH2_AGENT * agent) {
  if (!agent)
    return;
  if (agent->fd != (-1))
    libssh2_agent_disconnect(agent);
  if (agent->identity_agent_path)
    (agent->session)->free(agent->identity_agent_path, &(agent->session)->abstract);
  if (agent->transctx.request)
    do {
      (agent->session)->free(agent->transctx.request, &(agent->session)->abstract);
      (agent->transctx.request) = ((void *)0);
    } while (0);
  if (agent->transctx.response)
    do {
      (agent->session)->free(agent->transctx.response, &(agent->session)->abstract);
      (agent->transctx.response) = ((void *)0);
    } while (0);
  agent_free_identities(agent);
  (agent->session)->free(agent, &(agent->session)->abstract);
}

c_fn void libssh2_agent_set_identity_path(LIBSSH2_AGENT * agent, const char * path) {
  if (!agent)
    return;
  if (agent->identity_agent_path)
    do {
      (agent->session)->free(agent->identity_agent_path, &(agent->session)->abstract);
      (agent->identity_agent_path) = ((void *)0);
    } while (0);
  if (path) {
    size_t path_len = strlen(path);
    if (path_len < (18446744073709551615UL) - 1) {
      char * path_buf = (agent->session)->alloc(path_len + 1, &(agent->session)->abstract);
      if (path_buf) {
        memcpy(path_buf, path, path_len);
        path_buf[path_len] = '\x00';
        agent->identity_agent_path = path_buf;
      }
    }
  }
}

c_fn const char * libssh2_agent_get_identity_path(LIBSSH2_AGENT * agent)
  requires opt_agent_rd(agent);
  ensures agent_path_post(agent, ret);
{
  if (!agent)
    return ((void *)0);
  return agent->identity_agent_path;
}

c_tu_end sourceTU

end Libssh2.Agent
