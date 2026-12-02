import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.SslRecordMethods.TlsanyMeth

open C99

c_tu_begin sourceTU "ssl/record/methods/tlsany_meth.c"


c_typedef unsigned long size_t;

c_pp "extern int strncmp(const char *, const char *, size_t) __attribute__((nothrow, pure, nonnull(1, 2)));"
c_proto extern int strncmp(const char * __s1, const char * __s2, size_t __n);

c_typedef unsigned char __uint8_t;

c_typedef unsigned short __uint16_t;

c_typedef unsigned int __uint32_t;

c_typedef unsigned long __uint64_t;

c_typedef __uint8_t uint8_t;

c_typedef __uint16_t uint16_t;

c_typedef __uint32_t uint32_t;

c_typedef __uint64_t uint64_t;

c_fwd struct bio_st;

c_typedef struct bio_st BIO;

c_fwd struct buf_mem_st;

c_typedef struct buf_mem_st BUF_MEM;

c_fwd struct evp_cipher_st;

c_typedef struct evp_cipher_st EVP_CIPHER;

c_fwd struct evp_cipher_ctx_st;

c_typedef struct evp_cipher_ctx_st EVP_CIPHER_CTX;

c_fwd struct evp_md_st;

c_typedef struct evp_md_st EVP_MD;

c_fwd struct evp_md_ctx_st;

c_typedef struct evp_md_ctx_st EVP_MD_CTX;

c_fwd struct evp_mac_ctx_st;

c_typedef struct evp_mac_ctx_st EVP_MAC_CTX;

c_fwd struct comp_ctx_st;

c_typedef struct comp_ctx_st COMP_CTX;

c_fwd struct comp_method_st;

c_typedef struct comp_method_st COMP_METHOD;

c_fwd struct ossl_lib_ctx_st;

c_typedef struct ossl_lib_ctx_st OSSL_LIB_CTX;

c_fwd union bio_addr_st;

c_typedef union bio_addr_st BIO_ADDR;

c_struct buf_mem_st {
  size_t length;
  char * data;
  size_t max;
  unsigned long flags;
};

c_proto void ERR_new(void);

c_proto void ERR_set_debug(const char * file, int line, const char * func);

c_proto void ERR_set_error(int lib, int reason, const char * fmt, ...);

c_fwd struct ossl_record_layer_st;

c_typedef struct ossl_record_layer_st OSSL_RECORD_LAYER;

c_struct ossl_record_template_st {
  unsigned char type;
  unsigned int version;
  uint64_t sequence_number;
  uint64_t epoch;
  const unsigned char * buf;
  size_t buflen;
};

c_typedef struct ossl_record_template_st OSSL_RECORD_TEMPLATE;

c_fwd struct wpacket_sub;

c_typedef struct wpacket_sub WPACKET_SUB;

c_struct wpacket_sub {
  WPACKET_SUB * parent;
  size_t packet_len;
  size_t lenbytes;
  size_t pwritten;
  unsigned int flags;
};

c_fwd struct wpacket_st;

c_typedef struct wpacket_st WPACKET;

c_struct wpacket_st {
  BUF_MEM * buf;
  unsigned char * staticbuf;
  size_t curr;
  size_t written;
  size_t maxsize;
  WPACKET_SUB * subs;
  WPACKET_SUB inline_subs[6];
  unsigned int nsubs;
  unsigned int endfirst : 1;
};

c_typedef_fn int OSSL_FUNC_rlayer_skip_early_data_fn(void *);

c_typedef_fn void OSSL_FUNC_rlayer_msg_callback_fn(int, int, int, const void *, size_t, void *);

c_typedef_fn int OSSL_FUNC_rlayer_security_fn(void *, int, int, int, void *);

c_typedef_fn size_t OSSL_FUNC_rlayer_padding_fn(void *, int, size_t);

c_typedef_fn int OSSL_FUNC_rlayer_get_urxe_packet_fn(void *, unsigned char * *, size_t *, void * *);

c_typedef_fn void OSSL_FUNC_rlayer_release_urxe_packet_fn(void *, void *);

c_typedef_fn int OSSL_FUNC_rlayer_block_for_write_fn(void *);

c_typedef unsigned short sa_family_t;

c_pp "struct __attribute__((may_alias)) sockaddr;"
c_struct sockaddr {
  sa_family_t sa_family;
  char sa_data[14];
};

c_typedef uint32_t in_addr_t;

c_struct in_addr {
  in_addr_t s_addr;
};

c_typedef uint16_t in_port_t;

c_struct in6_addr {
  union {
    uint8_t __u6_addr8[16];
    uint16_t __u6_addr16[8];
    uint32_t __u6_addr32[4];
  } __in6_u;
};

c_pp "struct __attribute__((may_alias)) sockaddr_in;"
c_struct sockaddr_in {
  sa_family_t sin_family;
  in_port_t sin_port;
  struct in_addr sin_addr;
  unsigned char sin_zero[8];
};

c_pp "struct __attribute__((may_alias)) sockaddr_in6;"
c_struct sockaddr_in6 {
  sa_family_t sin6_family;
  in_port_t sin6_port;
  uint32_t sin6_flowinfo;
  struct in6_addr sin6_addr;
  uint32_t sin6_scope_id;
};

c_pp "struct __attribute__((may_alias)) sockaddr_un;"
c_struct sockaddr_un {
  sa_family_t sun_family;
  char sun_path[108];
};

c_union bio_addr_st {
  struct sockaddr sa;
  struct sockaddr_in6 s_in6;
  struct sockaddr_in s_in;
  struct sockaddr_un s_un;
};

c_fwd struct pqueue_st;

c_typedef struct pqueue_st pqueue;

c_fwd struct pitem_st;

c_typedef struct pitem_st pitem;

c_struct pqueue_st {
  pitem * items;
  size_t count;
};

c_struct pitem_st {
  unsigned char priority[8];
  void * data;
  pitem * next;
};

c_struct dtls_bitmap_st {
  uint64_t map;
  uint64_t max_seq_num;
};

c_typedef struct dtls_bitmap_st DTLS_BITMAP;

c_struct tls_buffer_st {
  unsigned char * buf;
  size_t default_len;
  size_t len;
  size_t offset;
  size_t left;
  int app_buffer;
  int type;
};

c_typedef struct tls_buffer_st TLS_BUFFER;

c_struct tls_rl_record_st {
  int rec_version;
  int type;
  size_t length;
  size_t orig_len;
  size_t off;
  unsigned char * data;
  unsigned char * input;
  unsigned char * comp;
  uint64_t epoch;
  uint64_t seq_num;
};

c_typedef struct tls_rl_record_st TLS_RL_RECORD;

c_struct record_functions_st {
  int (*set_crypto_state)(OSSL_RECORD_LAYER *, int, unsigned char *, unsigned char *, size_t, unsigned char *, size_t, unsigned char *, size_t, const EVP_CIPHER *, const EVP_CIPHER *, size_t, int, const EVP_MD *, COMP_METHOD *);
  int (*cipher)(OSSL_RECORD_LAYER *, TLS_RL_RECORD *, size_t, int, unsigned char * *, size_t);
  int (*mac)(OSSL_RECORD_LAYER *, TLS_RL_RECORD *, unsigned char *, int);
  int (*set_protocol_version)(OSSL_RECORD_LAYER *, int);
  int (*read_n)(OSSL_RECORD_LAYER *, size_t, size_t, int, int, size_t *);
  int (*get_more_records)(OSSL_RECORD_LAYER *);
  int (*validate_record_header)(OSSL_RECORD_LAYER *, TLS_RL_RECORD *);
  int (*post_process_record)(OSSL_RECORD_LAYER *, TLS_RL_RECORD *);
  size_t (*get_max_records)(OSSL_RECORD_LAYER *, uint8_t, size_t, size_t, size_t *);
  int (*write_records)(OSSL_RECORD_LAYER *, OSSL_RECORD_TEMPLATE *, size_t);
  int (*allocate_write_buffers)(OSSL_RECORD_LAYER *, OSSL_RECORD_TEMPLATE *, size_t, size_t *);
  int (*initialise_write_packets)(OSSL_RECORD_LAYER *, OSSL_RECORD_TEMPLATE *, size_t, OSSL_RECORD_TEMPLATE *, WPACKET *, TLS_BUFFER *, size_t *);
  uint8_t (*get_record_type)(OSSL_RECORD_LAYER *, OSSL_RECORD_TEMPLATE *);
  int (*prepare_record_header)(OSSL_RECORD_LAYER *, WPACKET *, OSSL_RECORD_TEMPLATE *, uint8_t, unsigned char * *);
  int (*add_record_padding)(OSSL_RECORD_LAYER *, OSSL_RECORD_TEMPLATE *, WPACKET *, TLS_RL_RECORD *);
  int (*prepare_for_encryption)(OSSL_RECORD_LAYER *, size_t, WPACKET *, TLS_RL_RECORD *);
  int (*post_encryption_processing)(OSSL_RECORD_LAYER *, size_t, OSSL_RECORD_TEMPLATE *, WPACKET *, TLS_RL_RECORD *);
  int (*prepare_write_bio)(OSSL_RECORD_LAYER *, int);
};

c_struct ossl_record_layer_st {
  OSSL_LIB_CTX * libctx;
  const char * propq;
  int isdtls;
  int version;
  int role;
  int direction;
  int level;
  const EVP_MD * md;
  uint64_t epoch;
  BIO * prev;
  BIO * bio;
  BIO * next;
  uint64_t options;
  uint32_t mode;
  TLS_BUFFER wbuf[33];
  size_t nextwbuf;
  size_t numwpipes;
  TLS_BUFFER rbuf;
  TLS_RL_RECORD rrec[32];
  size_t num_recs;
  size_t curr_rec;
  size_t num_released;
  int rstate;
  unsigned char * packet;
  size_t packet_length;
  uint64_t sequence;
  int alert;
  int read_ahead;
  size_t empty_record_count;
  int need_empty_fragments;
  EVP_CIPHER_CTX * enc_ctx;
  EVP_CIPHER_CTX * sn_enc_ctx;
  EVP_MAC_CTX * mac_ctx;
  size_t eivlen;
  EVP_MD_CTX * md_ctx;
  COMP_CTX * compctx;
  int is_first_handshake;
  unsigned int max_frag_len;
  uint32_t max_early_data;
  size_t early_data_count;
  size_t block_padding;
  size_t hs_padding;
  int use_etm;
  int stream_mac;
  int tlstree;
  unsigned char * iv;
  unsigned char * nonce;
  int allow_plain_alerts;
  unsigned int is_first_record;
  size_t taglen;
  pqueue unprocessed_rcds;
  DTLS_BITMAP bitmap;
  OSSL_RECORD_LAYER * prev_epoch_rl;
  size_t curr_mtu;
  BIO_ADDR peer;
  unsigned int use_urxe : 1;
  int in_init;
  int dtls13_epoch_1_seq;
  int dtls13_epoch_2_seq;
  void * cbarg;
  OSSL_FUNC_rlayer_skip_early_data_fn * skip_early_data;
  OSSL_FUNC_rlayer_msg_callback_fn * msg_callback;
  OSSL_FUNC_rlayer_security_fn * security;
  OSSL_FUNC_rlayer_padding_fn * padding;
  OSSL_FUNC_rlayer_get_urxe_packet_fn * get_urxe_packet;
  OSSL_FUNC_rlayer_release_urxe_packet_fn * release_urxe_packet;
  OSSL_FUNC_rlayer_block_for_write_fn * block_for_write;
  size_t max_pipelines;
  const struct record_functions_st * funcs;
};

c_proto void ossl_rlayer_fatal(OSSL_RECORD_LAYER * rl, int al, int reason, const char * fmt, ...);

c_proto int tls_default_read_n(OSSL_RECORD_LAYER * rl, size_t n, size_t max, int extend, int clearold, size_t * readbytes);

c_proto int tls_get_more_records(OSSL_RECORD_LAYER * rl);

c_proto int dtls_get_more_records(OSSL_RECORD_LAYER * rl);

c_proto int dtls_prepare_record_header(OSSL_RECORD_LAYER * rl, WPACKET * thispkt, OSSL_RECORD_TEMPLATE * templ, uint8_t rectype, unsigned char * * recdata);

c_proto int dtls_post_encryption_processing(OSSL_RECORD_LAYER * rl, size_t mac_size, OSSL_RECORD_TEMPLATE * thistempl, WPACKET * thispkt, TLS_RL_RECORD * thiswr);

c_proto int tls_default_post_process_record(OSSL_RECORD_LAYER * rl, TLS_RL_RECORD * rec);

c_proto size_t tls_get_max_records_default(OSSL_RECORD_LAYER * rl, uint8_t type, size_t len, size_t maxfrag, size_t * preffrag);

c_proto int tls_allocate_write_buffers_default(OSSL_RECORD_LAYER * rl, OSSL_RECORD_TEMPLATE * templates, size_t numtempl, size_t * prefix);

c_proto int tls_initialise_write_packets_default(OSSL_RECORD_LAYER * rl, OSSL_RECORD_TEMPLATE * templates, size_t numtempl, OSSL_RECORD_TEMPLATE * prefixtempl, WPACKET * pkt, TLS_BUFFER * bufs, size_t * wpinited);

c_proto int tls_prepare_record_header_default(OSSL_RECORD_LAYER * rl, WPACKET * thispkt, OSSL_RECORD_TEMPLATE * templ, uint8_t rectype, unsigned char * * recdata);

c_proto int tls_prepare_for_encryption_default(OSSL_RECORD_LAYER * rl, size_t mac_size, WPACKET * thispkt, TLS_RL_RECORD * thiswr);

c_proto int tls_post_encryption_processing_default(OSSL_RECORD_LAYER * rl, size_t mac_size, OSSL_RECORD_TEMPLATE * thistempl, WPACKET * thispkt, TLS_RL_RECORD * thiswr);

c_proto int tls_write_records_default(OSSL_RECORD_LAYER * rl, OSSL_RECORD_TEMPLATE * templates, size_t numtempl);

c_fn static int tls_any_set_crypto_state(OSSL_RECORD_LAYER * rl, int level, unsigned char * snkey, unsigned char * key, size_t keylen, unsigned char * iv, size_t ivlen, unsigned char * mackey, size_t mackeylen, const EVP_CIPHER * snciph, const EVP_CIPHER * ciph, size_t taglen, int mactype, const EVP_MD * md, COMP_METHOD * comp) {
  if (level != 0) {
    (ERR_new(), ERR_set_debug("ssl/record/methods/tlsany_meth.c", 30, __func__), ERR_set_error)((20), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    return -2;
  }
  return 1;
}

c_fn static int tls_any_cipher(OSSL_RECORD_LAYER * rl, TLS_RL_RECORD * recs, size_t n_recs, int sending, unsigned char * * macs, size_t macsize) {
  return 1;
}

c_fn static int tls_validate_record_header(OSSL_RECORD_LAYER * rl, TLS_RL_RECORD * rec) {
  const int version1_3 = rl->isdtls ? 65276 : 772;
  if (rl->version == 65536) {
    if ((rec->rec_version >> 8) != 3) {
      if (rl->is_first_record) {
        unsigned char * p;
        p = rl->packet;
        if ((strncmp((char *)p, "GET ", (sizeof(("GET "))) - 1) == 0) || (strncmp((char *)p, "POST ", (sizeof(("POST "))) - 1) == 0) || (strncmp((char *)p, "HEAD ", (sizeof(("HEAD "))) - 1) == 0) || (strncmp((char *)p, "PATCH", (sizeof(("PATCH"))) - 1) == 0) || (strncmp((char *)p, "OPTIO", (sizeof(("OPTIO"))) - 1) == 0) || (strncmp((char *)p, "DELET", (sizeof(("DELET"))) - 1) == 0) || (strncmp((char *)p, "TRACE", (sizeof(("TRACE"))) - 1) == 0) || (strncmp((char *)p, "PUT ", (sizeof(("PUT "))) - 1) == 0)) {
          (ERR_new(), ERR_set_debug("ssl/record/methods/tlsany_meth.c", 61, __func__), ossl_rlayer_fatal)((rl), (-1), (156), ((void *)0));
          return 0;
        } else
          if (strncmp((char *)p, "CONNE", (sizeof(("CONNE"))) - 1) == 0) {
            (ERR_new(), ERR_set_debug("ssl/record/methods/tlsany_meth.c", 65, __func__), ossl_rlayer_fatal)((rl), (-1), (155), ((void *)0));
            return 0;
          }
        (ERR_new(), ERR_set_debug("ssl/record/methods/tlsany_meth.c", 71, __func__), ossl_rlayer_fatal)((rl), (-1), (267), ((void *)0));
        return 0;
      } else {
        (ERR_new(), ERR_set_debug("ssl/record/methods/tlsany_meth.c", 75, __func__), ossl_rlayer_fatal)((rl), (70), (267), ((void *)0));
        return 0;
      }
    }
  } else
    if (rl->version == version1_3) {
    } else
      if (rec->rec_version != rl->version) {
        if ((rl->version & 65280) == (rec->rec_version & 65280)) {
          if (rec->type == 21) {
            (ERR_new(), ERR_set_debug("ssl/record/methods/tlsany_meth.c", 97, __func__), ossl_rlayer_fatal)((rl), (-1), (267), ((void *)0));
            return 0;
          }
          rl->version = (unsigned short)rec->rec_version;
        }
        (ERR_new(), ERR_set_debug("ssl/record/methods/tlsany_meth.c", 104, __func__), ossl_rlayer_fatal)((rl), (70), (267), ((void *)0));
        return 0;
      }
  if (rec->length > 16384) {
    (ERR_new(), ERR_set_debug("ssl/record/methods/tlsany_meth.c", 114, __func__), ossl_rlayer_fatal)((rl), (22), (146), ((void *)0));
    return 0;
  }
  return 1;
}

c_fn static int tls_any_set_protocol_version(OSSL_RECORD_LAYER * rl, int vers) {
  if (rl->version != 65536 && rl->version != vers)
    return 0;
  rl->version = vers;
  return 1;
}

c_fn static int tls_any_prepare_for_encryption(OSSL_RECORD_LAYER * rl, size_t mac_size, WPACKET * thispkt, TLS_RL_RECORD * thiswr) {
  return 1;
}

c_global const struct record_functions_st tls_any_funcs = {
  tls_any_set_crypto_state, tls_any_cipher, ((void *)0), tls_any_set_protocol_version, tls_default_read_n, tls_get_more_records, tls_validate_record_header, tls_default_post_process_record,
  tls_get_max_records_default, tls_write_records_default, tls_allocate_write_buffers_default, tls_initialise_write_packets_default, ((void *)0), tls_prepare_record_header_default, ((void *)0), tls_any_prepare_for_encryption,
  tls_post_encryption_processing_default, ((void *)0)
};

c_fn static int dtls_any_set_protocol_version(OSSL_RECORD_LAYER * rl, int vers) {
  if (rl->version != 131071 && rl->version != vers)
    return 0;
  rl->version = vers;
  return 1;
}

c_global const struct record_functions_st dtls_any_funcs = {
  tls_any_set_crypto_state, tls_any_cipher, ((void *)0), dtls_any_set_protocol_version, tls_default_read_n, dtls_get_more_records, ((void *)0), ((void *)0),
  ((void *)0), tls_write_records_default, tls_allocate_write_buffers_default, tls_initialise_write_packets_default, ((void *)0), dtls_prepare_record_header, ((void *)0), tls_prepare_for_encryption_default,
  dtls_post_encryption_processing, ((void *)0)
};

c_tu_end sourceTU

end OpenSSL.SslRecordMethods.TlsanyMeth
