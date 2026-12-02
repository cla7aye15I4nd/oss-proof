import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.CryptoLhash.LhStats

open C99

c_tu_begin sourceTU "crypto/lhash/lh_stats.c"

c_typedef unsigned long __uint64_t;

c_typedef long __off_t;

c_typedef long __off64_t;

c_fwd struct _IO_FILE;

c_typedef struct _IO_FILE FILE;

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

c_fwd struct bio_st;

c_typedef struct bio_st BIO;

c_fwd struct bio_method_st;

c_typedef struct bio_method_st BIO_METHOD;

c_proto const BIO_METHOD * BIO_s_file(void);

c_proto BIO * BIO_new(const BIO_METHOD * type);

c_proto int BIO_free(BIO * a);

c_proto long BIO_ctrl(BIO * bp, int cmd, long larg, void * parg);

c_proto int BIO_printf(BIO * bio, const char * format, ...);

c_fwd struct lhash_node_st;

c_typedef struct lhash_node_st OPENSSL_LH_NODE;

c_typedef int (*OPENSSL_LH_COMPFUNC)(const void *, const void *);

c_typedef int (*OPENSSL_LH_COMPFUNCTHUNK)(const void *, const void *, OPENSSL_LH_COMPFUNC);

c_typedef unsigned long (*OPENSSL_LH_HASHFUNC)(const void *);

c_typedef unsigned long (*OPENSSL_LH_HASHFUNCTHUNK)(const void *, OPENSSL_LH_HASHFUNC);

c_typedef void (*OPENSSL_LH_DOALL_FUNC)(void *);

c_typedef void (*OPENSSL_LH_DOALL_FUNC_THUNK)(void *, OPENSSL_LH_DOALL_FUNC);

c_typedef void (*OPENSSL_LH_DOALL_FUNCARG)(void *, void *);

c_typedef void (*OPENSSL_LH_DOALL_FUNCARG_THUNK)(void *, void *, OPENSSL_LH_DOALL_FUNCARG);

c_fwd struct lhash_st;

c_typedef struct lhash_st OPENSSL_LHASH;

c_proto extern void OPENSSL_LH_stats_bio(const OPENSSL_LHASH * lh, BIO * out);

c_proto extern void OPENSSL_LH_node_stats_bio(const OPENSSL_LHASH * lh, BIO * out);

c_proto extern void OPENSSL_LH_node_usage_stats_bio(const OPENSSL_LHASH * lh, BIO * out);

c_struct lhash_node_st {
  void * data;
  struct lhash_node_st * next;
  unsigned long hash;
};

c_struct lhash_st {
  OPENSSL_LH_NODE * * b;
  OPENSSL_LH_COMPFUNC comp;
  OPENSSL_LH_HASHFUNC hash;
  OPENSSL_LH_HASHFUNCTHUNK hashw;
  OPENSSL_LH_COMPFUNCTHUNK compw;
  OPENSSL_LH_DOALL_FUNC_THUNK daw;
  OPENSSL_LH_DOALL_FUNCARG_THUNK daaw;
  unsigned int num_nodes;
  unsigned int num_alloc_nodes;
  unsigned int p;
  unsigned int pmax;
  unsigned long up_load;
  unsigned long down_load;
  unsigned long num_items;
  int error;
};

c_fn void OPENSSL_LH_stats(const OPENSSL_LHASH * lh, FILE * fp) {
  BIO * bp;
  bp = BIO_new(BIO_s_file());
  if (bp == ((void *)0))
    return;
  BIO_ctrl(bp, 106, 0, (char *)(fp));
  OPENSSL_LH_stats_bio(lh, bp);
  BIO_free(bp);
}

c_fn void OPENSSL_LH_node_stats(const OPENSSL_LHASH * lh, FILE * fp) {
  BIO * bp;
  bp = BIO_new(BIO_s_file());
  if (bp == ((void *)0))
    return;
  BIO_ctrl(bp, 106, 0, (char *)(fp));
  OPENSSL_LH_node_stats_bio(lh, bp);
  BIO_free(bp);
}

c_fn void OPENSSL_LH_node_usage_stats(const OPENSSL_LHASH * lh, FILE * fp) {
  BIO * bp;
  bp = BIO_new(BIO_s_file());
  if (bp == ((void *)0))
    return;
  BIO_ctrl(bp, 106, 0, (char *)(fp));
  OPENSSL_LH_node_usage_stats_bio(lh, bp);
  BIO_free(bp);
}

c_fn void OPENSSL_LH_stats_bio(const OPENSSL_LHASH * lh, BIO * out) {
  BIO_printf(out, "num_items             = %lu\x0a", lh->num_items);
  BIO_printf(out, "num_nodes             = %u\x0a", lh->num_nodes);
  BIO_printf(out, "num_alloc_nodes       = %u\x0a", lh->num_alloc_nodes);
  BIO_printf(out, "num_expands           = 0\x0a");
  BIO_printf(out, "num_expand_reallocs   = 0\x0a");
  BIO_printf(out, "num_contracts         = 0\x0a");
  BIO_printf(out, "num_contract_reallocs = 0\x0a");
  BIO_printf(out, "num_hash_calls        = 0\x0a");
  BIO_printf(out, "num_comp_calls        = 0\x0a");
  BIO_printf(out, "num_insert            = 0\x0a");
  BIO_printf(out, "num_replace           = 0\x0a");
  BIO_printf(out, "num_delete            = 0\x0a");
  BIO_printf(out, "num_no_delete         = 0\x0a");
  BIO_printf(out, "num_retrieve          = 0\x0a");
  BIO_printf(out, "num_retrieve_miss     = 0\x0a");
  BIO_printf(out, "num_hash_comps        = 0\x0a");
}

c_fn void OPENSSL_LH_node_stats_bio(const OPENSSL_LHASH * lh, BIO * out) {
  OPENSSL_LH_NODE * n;
  unsigned int i;
  unsigned int num;
  for (i = 0; i < lh->num_nodes; i++) {
    for (n = lh->b[i], num = 0; n != ((void *)0); n = n->next)
      num++;
    BIO_printf(out, "node %6u -> %3u\x0a", i, num);
  }
}

c_fn void OPENSSL_LH_node_usage_stats_bio(const OPENSSL_LHASH * lh, BIO * out) {
  OPENSSL_LH_NODE * n;
  unsigned long num;
  unsigned int i;
  unsigned long total = 0;
  unsigned long n_used = 0;
  for (i = 0; i < lh->num_nodes; i++) {
    for (n = lh->b[i], num = 0; n != ((void *)0); n = n->next)
      num++;
    if (num != 0) {
      n_used++;
      total += num;
    }
  }
  BIO_printf(out, "%lu nodes used out of %u\x0a", n_used, lh->num_nodes);
  BIO_printf(out, "%lu items\x0a", total);
  if (n_used == 0)
    return;
  BIO_printf(out, "load %d.%02d  actual load %d.%02d\x0a", (int)(total / lh->num_nodes), (int)((total % lh->num_nodes) * 100 / lh->num_nodes), (int)(total / n_used), (int)((total % n_used) * 100 / n_used));
}

c_tu_end sourceTU

end OpenSSL.CryptoLhash.LhStats
