-- upstream-unit: zlib-tools contrib/minizip/zip.c
import C99.DSL.Code
import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace Zlib.Code.contrib.minizip.Zip

open C99

c_tu_begin sourceTU "zip.c"


c_typedef unsigned long size_t;

c_typedef long __clock_t;

c_typedef long __time_t;

c_typedef __clock_t clock_t;

c_typedef __time_t time_t;

c_typedef struct {
  unsigned long __val[16];
} __sigset_t;

c_pp "extern void * malloc(size_t) __attribute__((nothrow, malloc));"
c_proto extern void * malloc(size_t __size);

c_pp "extern void * realloc(void *, size_t) __attribute__((nothrow));"
c_proto extern void * realloc(void * __ptr, size_t __size);

c_pp "extern void free(void *) __attribute__((nothrow));"
c_proto extern void free(void * __ptr);

c_pp "extern void * memcpy(void *restrict, const void *restrict, size_t) __attribute__((nothrow, nonnull(1, 2)));"
c_proto extern void * memcpy(void * __dest, const void * __src, size_t __n);

c_pp "extern void * memmove(void *, const void *, size_t) __attribute__((nothrow, nonnull(1, 2)));"
c_proto extern void * memmove(void * __dest, const void * __src, size_t __n);

c_pp "extern void * memset(void *, int, size_t) __attribute__((nothrow, nonnull(1)));"
c_proto extern void * memset(void * __s, int __c, size_t __n);

c_pp "extern void * memchr(const void *, int, size_t) __attribute__((nothrow, pure, nonnull(1)));"
c_proto extern void * memchr(const void * __s, int __c, size_t __n);

c_pp "extern int strcmp(const char *, const char *) __attribute__((nothrow, pure, nonnull(1, 2)));"
c_proto extern int strcmp(const char * __s1, const char * __s2);

c_pp "extern unsigned long strlen(const char *) __attribute__((nothrow, pure, nonnull(1)));"
c_proto extern unsigned long strlen(const char * __s);

c_pp "extern clock_t clock(void) __attribute__((nothrow));"
c_proto extern clock_t clock(void);

c_pp "extern time_t time(time_t *) __attribute__((nothrow));"
c_proto extern time_t time(time_t * __timer);

c_typedef long ptrdiff_t;

c_typedef unsigned char Byte;

c_typedef unsigned int uInt;

c_typedef unsigned long uLong;

c_typedef Byte Bytef;

c_typedef void * voidpf;

c_typedef void * voidp;

c_typedef unsigned int z_crc_t;

c_typedef voidpf (*alloc_func)(voidpf, uInt, uInt);

c_typedef void (*free_func)(voidpf, voidpf);

c_fwd struct internal_state;

c_struct z_stream_s {
  const Bytef * next_in;
  uInt avail_in;
  uLong total_in;
  Bytef * next_out;
  uInt avail_out;
  uLong total_out;
  const char * msg;
  struct internal_state * state;
  alloc_func zalloc;
  free_func zfree;
  voidpf opaque;
  int data_type;
  uLong adler;
  uLong reserved;
};

c_typedef struct z_stream_s z_stream;

c_typedef z_stream * z_streamp;

c_proto extern int deflate(z_streamp strm, int flush);

c_proto extern int deflateEnd(z_streamp strm);

c_proto extern uLong crc32(uLong crc, const Bytef * buf, uInt len);

c_proto extern int deflateInit2_(z_streamp strm, int level, int method, int windowBits, int memLevel, int strategy, const char * version, int stream_size);

c_proto extern const z_crc_t * get_crc_table(void);

c_typedef short i16_t;

c_typedef unsigned int ui32_t;

c_typedef unsigned long ui64_t;

c_typedef ui64_t ZPOS64_T;

c_typedef voidpf (*open_file_func)(voidpf, const char *, int);

c_typedef uLong (*read_file_func)(voidpf, voidpf, void *, uLong);

c_typedef uLong (*write_file_func)(voidpf, voidpf, const void *, uLong);

c_typedef int (*close_file_func)(voidpf, voidpf);

c_typedef int (*testerror_file_func)(voidpf, voidpf);

c_typedef long (*tell_file_func)(voidpf, voidpf);

c_typedef long (*seek_file_func)(voidpf, voidpf, uLong, int);

c_struct zlib_filefunc_def_s {
  open_file_func zopen_file;
  read_file_func zread_file;
  write_file_func zwrite_file;
  tell_file_func ztell_file;
  seek_file_func zseek_file;
  close_file_func zclose_file;
  testerror_file_func zerror_file;
  voidpf opaque;
};

c_typedef struct zlib_filefunc_def_s zlib_filefunc_def;

c_typedef ZPOS64_T (*tell64_file_func)(voidpf, voidpf);

c_typedef long (*seek64_file_func)(voidpf, voidpf, ZPOS64_T, int);

c_typedef voidpf (*open64_file_func)(voidpf, const void *, int);

c_struct zlib_filefunc64_def_s {
  open64_file_func zopen64_file;
  read_file_func zread_file;
  write_file_func zwrite_file;
  tell64_file_func ztell64_file;
  seek64_file_func zseek64_file;
  close_file_func zclose_file;
  testerror_file_func zerror_file;
  voidpf opaque;
};

c_typedef struct zlib_filefunc64_def_s zlib_filefunc64_def;

c_proto void fill_fopen64_filefunc(zlib_filefunc64_def * pzlib_filefunc_def);

c_struct zlib_filefunc64_32_def_s {
  zlib_filefunc64_def zfile_func64;
  open_file_func zopen32_file;
  tell_file_func ztell32_file;
  seek_file_func zseek32_file;
};

c_typedef struct zlib_filefunc64_32_def_s zlib_filefunc64_32_def;

c_proto voidpf call_zopen64(const zlib_filefunc64_32_def * pfilefunc, const void * filename, int mode);

c_proto long call_zseek64(const zlib_filefunc64_32_def * pfilefunc, voidpf filestream, ZPOS64_T offset, int origin);

c_proto ZPOS64_T call_ztell64(const zlib_filefunc64_32_def * pfilefunc, voidpf filestream);

c_proto void fill_zlib_filefunc64_32_def_from_filefunc32(zlib_filefunc64_32_def * p_filefunc64_32, const zlib_filefunc_def * p_filefunc32);

c_typedef voidp zipFile;

c_struct tm_zip_s {
  int tm_sec;
  int tm_min;
  int tm_hour;
  int tm_mday;
  int tm_mon;
  int tm_year;
};

c_typedef struct tm_zip_s tm_zip;

c_typedef struct {
  tm_zip tmz_date;
  uLong dosDate;
  uLong internal_fa;
  uLong external_fa;
} zip_fileinfo;

c_typedef const char * zipcharpc;

c_proto extern zipFile zipOpen3(const void * pathname, int append, zipcharpc * globalcomment, zlib_filefunc64_32_def * pzlib_filefunc64_32_def);

c_proto extern int zipOpenNewFileInZip4_64(zipFile file, const char * filename, const zip_fileinfo * zipfi, const void * extrafield_local, uInt size_extrafield_local, const void * extrafield_global, uInt size_extrafield_global, const char * comment, int method, int level, int raw, int windowBits, int memLevel, int strategy, const char * password, uLong crcForCrypting, uLong versionMadeBy, uLong flagBase, int zip64);

c_proto extern int zipCloseFileInZip(zipFile file);

c_proto extern int zipCloseFileInZipRaw(zipFile file, uLong uncompressed_size, uLong crc32);

c_proto extern int zipCloseFileInZipRaw64(zipFile file, ZPOS64_T uncompressed_size, uLong crc32);

c_global const char zip_copyright[93] = " zip 1.01 Copyright 1998-2004 Gilles Vollant - https://www.winimage.com/zLibDll/minizip.html";

c_struct linkedlist_datablock_internal_s {
  struct linkedlist_datablock_internal_s * next_datablock;
  uLong avail_in_this_block;
  uLong filled_in_this_block;
  uLong unused;
  unsigned char data[4080];
};

c_typedef struct linkedlist_datablock_internal_s linkedlist_datablock_internal;

c_struct linkedlist_data_s {
  linkedlist_datablock_internal * first_block;
  linkedlist_datablock_internal * last_block;
};

c_typedef struct linkedlist_data_s linkedlist_data;

c_typedef char * set_key_t;

c_typedef long __jmp_buf[8];

c_struct __jmp_buf_tag {
  __jmp_buf __jmpbuf;
  int __mask_was_saved;
  __sigset_t __saved_mask;
};

c_typedef struct __jmp_buf_tag jmp_buf[1];

c_pp "extern int _setjmp(struct __jmp_buf_tag *) __attribute__((nothrow));"
c_proto extern int _setjmp(struct __jmp_buf_tag * __env);

c_pp "extern void longjmp(struct __jmp_buf_tag *, int) __attribute__((nothrow, noreturn));"
c_proto extern void longjmp(struct __jmp_buf_tag * __env, int __val);

c_pp "extern void __assert_fail(const char *, const char *, unsigned int, const char *) __attribute__((nothrow, cold, noreturn));"
c_proto extern void __assert_fail(const char * __assertion, const char * __file, unsigned int __line, const char * __function);

c_typedef struct {
  ui64_t state;
  ui64_t inc;
} set_rand_t;

#[unproved]
c_fn static void set_seed(set_rand_t * gen, ui64_t seed, ui64_t seq) {
  gen->inc = (seq << 1) | 1;
  gen->state = (seed + gen->inc) * 6364136223846793005ULL + gen->inc;
}

abbrev «set_seed» := sourceTU_fn_set_seed

#[unproved]
c_fn static void set_uniq(set_rand_t * gen, const void * ptr) {
  set_seed(gen, ((ui64_t)(ptrdiff_t)ptr << 32) ^ ((ui64_t)time(((void *)0)) << 12) ^ clock(), 0);
}

abbrev «set_uniq» := sourceTU_fn_set_uniq

#[unproved]
c_fn static ui32_t set_rand(set_rand_t * gen) {
  ui32_t mix;
  int rot;
  ui64_t state = gen->state;
  gen->state = state * 6364136223846793005ULL + gen->inc;
  mix = (ui32_t)(((state >> 18) ^ state) >> 27);
  rot = state >> 59;
  return (mix >> rot) | (mix << ((-rot) & 31));
}

abbrev «set_rand» := sourceTU_fn_set_rand

c_fwd struct set_node_s;

c_typedef struct set_node_s set_node_t;

c_struct set_node_s {
  set_key_t key;
  i16_t size;
  i16_t fill;
  set_node_t * * right;
};

c_struct set_s {
  set_node_t * head;
  set_node_t * path;
  set_node_t * node;
  i16_t depth;
  ui64_t ran;
  set_rand_t gen;
  jmp_buf env;
};

c_typedef struct set_s set_t;

#[unproved]
c_fn static void * set_alloc(set_t * set, void * ptr, size_t size) {
  void * mem = realloc(ptr, size);
  if (mem == ((void *)0))
    longjmp(set->env, 12);
  return mem;
}

abbrev «set_alloc» := sourceTU_fn_set_alloc

#[unproved]
c_fn static void set_free(set_t * set, void * ptr) {
  (void)set;
  free(ptr);
}

abbrev «set_free» := sourceTU_fn_set_free

#[unproved]
c_fn static void set_grow(set_t * set, set_node_t * node, int want, int fill) {
  int i;
  if (node->size < want) {
    int more = node->size ? node->size : 1;
    while (more < want)
      more <<= 1;
    node->right = set_alloc(set, node->right, (size_t)more * (sizeof(set_node_t *)));
    node->size = (i16_t)more;
  }
  if (fill)
    for (i = node->fill; i < want; i++)
      node->right[i] = set->head;
  node->fill = (i16_t)want;
}

abbrev «set_grow» := sourceTU_fn_set_grow

#[unproved]
c_fn static set_node_t * set_node(set_t * set) {
  set_node_t * node = set_alloc(set, ((void *)0), (sizeof(set_node_t)));
  node->size = 0;
  node->fill = 0;
  node->right = ((void *)0);
  return node;
}

abbrev «set_node» := sourceTU_fn_set_node

#[unproved]
c_fn static void set_sweep(set_t * set) {
  set_node_t * step = set->head->right[0];
  while (step != set->head) {
    set_node_t * next = step->right[0];
    set_free(set, step->key);
    set_free(set, step->right);
    set_free(set, step);
    step = next;
  }
}

abbrev «set_sweep» := sourceTU_fn_set_sweep

#[unproved]
c_fn static void set_start(set_t * set) {
  set->head = set->path = set->node = ((void *)0);
  set->path = set_node(set);
  set->head = set_node(set);
  set_grow(set, set->head, 1, 1);
  *(unsigned char *)&set->head->key = 137;
  set->depth = 0;
  set_uniq(&set->gen, set);
  set->ran = 1;
}

abbrev «set_start» := sourceTU_fn_set_start

#[unproved]
c_fn static int set_ok(set_t * set) {
  return set->head != ((void *)0) && set->head->right != ((void *)0) && *(unsigned char *)&set->head->key == 137;
}

abbrev «set_ok» := sourceTU_fn_set_ok

#[unproved]
c_fn static void set_end(set_t * set) {
  if (set->head != ((void *)0)) {
    if (set->head->right != ((void *)0)) {
      set_sweep(set);
      set_free(set, set->head->right);
    }
    set_free(set, set->head);
    set->head = ((void *)0);
  }
  if (set->path != ((void *)0)) {
    set_free(set, set->path->right);
    set_free(set, set->path);
    set->path = ((void *)0);
  }
  if (set->node != ((void *)0)) {
    set_free(set, set->node->key);
    set_free(set, set->node->right);
    set_free(set, set->node);
    set->node = ((void *)0);
  }
}

abbrev «set_end» := sourceTU_fn_set_end

#[unproved]
c_fn static int set_found(set_t * set, set_key_t key) {
  set_node_t * head;
  set_node_t * here;
  int i;
  ((void)(sizeof(((set_ok(set) && "improper use") ? 1 : 0))), __c_stmt_expr({ if (set_ok(set) && "improper use") { } else __assert_fail("set_ok(set) && \"improper use\"", "contrib/minizip/skipset.h", 314, __PRETTY_FUNCTION__); }));
  head = set->head;
  here = head;
  i = set->depth;
  set_grow(set, set->path, i + 1, 0);
  do {
    while (here->right[i] != head && strcmp(here->right[i]->key, key) < 0)
      here = here->right[i];
    set->path->right[i] = here;
  } while (i.-);
  here = here->right[0];
  return here != head && strcmp(here->key, key) == 0;
}

abbrev «set_found» := sourceTU_fn_set_found

#[unproved]
c_fn static int set_insert(set_t * set, set_key_t key) {
  int level = 0;
  int bit;
  int i;
  ((void)(sizeof(((set_ok(set) && "improper use") ? 1 : 0))), __c_stmt_expr({ if (set_ok(set) && "improper use") { } else __assert_fail("set_ok(set) && \"improper use\"", "contrib/minizip/skipset.h", 338, __PRETTY_FUNCTION__); }));
  if (set_found(set, key))
    return 1;
  for (; ; ) {
    if (set->ran == 1)
      set->ran = set_rand(&set->gen) | (1ULL << 32);
    bit = set->ran & 1;
    set->ran >>= 1;
    if (bit)
      break;
    ((void)(sizeof(((level < 32767 && "Overhead, without any fuss, the stars were going out.") ? 1 : 0))), __c_stmt_expr({ if (level < 32767 && "Overhead, without any fuss, the stars were going out.") { } else __assert_fail("level < 32767 && \"Overhead, without any fuss, the stars were going out.\"", "contrib/minizip/skipset.h", 355, __PRETTY_FUNCTION__); }));
    level++;
  }
  if (level > set->depth) {
    set_grow(set, set->path, level + 1, 1);
    set_grow(set, set->head, level + 1, 1);
    set->depth = (i16_t)level;
  }
  set->node = set_node(set);
  set->node->key = key;
  set_grow(set, set->node, level + 1, 0);
  for (i = 0; i <= level; i++) {
    set->node->right[i] = set->path->right[i]->right[i];
    set->path->right[i]->right[i] = set->node;
  }
  set->node = ((void *)0);
  return 0;
}

abbrev «set_insert» := sourceTU_fn_set_insert

c_typedef struct {
  unsigned char * next;
  size_t left;
  linkedlist_datablock_internal * node;
} block_t;

c_typedef struct {
  z_stream stream;
  int stream_initialised;
  uInt pos_in_buffered_data;
  ZPOS64_T pos_local_header;
  char * central_header;
  uLong size_centralExtra;
  uLong size_centralheader;
  uLong size_centralExtraFree;
  uLong flag;
  int method;
  int raw;
  Byte buffered_data[65536];
  uLong dosDate;
  uLong crc32;
  int encrypt;
  int zip64;
  ZPOS64_T pos_zip64extrainfo;
  ZPOS64_T totalCompressedData;
  ZPOS64_T totalUncompressedData;
  unsigned long keys[3];
  const z_crc_t * pcrc_32_tab;
  unsigned int crypt_header_size;
} curfile64_info;

c_typedef struct {
  zlib_filefunc64_32_def z_filefunc;
  voidpf filestream;
  linkedlist_data central_dir;
  int in_opened_file_inzip;
  curfile64_info ci;
  ZPOS64_T begin_pos;
  ZPOS64_T add_position_when_writing_offset;
  ZPOS64_T number_entry;
  char * globalcomment;
  set_t set;
  block_t block;
} zip64_internal;

#[unproved]
c_fn static int decrypt_byte(unsigned long * pkeys, const z_crc_t * pcrc_32_tab) {
  unsigned int temp;
  (void)pcrc_32_tab;
  temp = ((unsigned int)(*(pkeys + 2)) & 65535) | 2;
  return (int)(((temp * (temp ^ 1)) >> 8) & 255);
}

abbrev «decrypt_byte» := sourceTU_fn_decrypt_byte

#[unproved]
c_fn static int update_keys(unsigned long * pkeys, const z_crc_t * pcrc_32_tab, int c) {
  (*(pkeys + 0)) = ((*(pcrc_32_tab + (((int)((*(pkeys + 0))) ^ (c)) & 255))) ^ (((*(pkeys + 0))) >> 8));
  (*(pkeys + 1)) += (*(pkeys + 0)) & 255;
  (*(pkeys + 1)) = (*(pkeys + 1)) * 134775813L + 1;
  {
    int keyshift = (int)((*(pkeys + 1)) >> 24);
    (*(pkeys + 2)) = ((*(pcrc_32_tab + (((int)((*(pkeys + 2))) ^ (keyshift)) & 255))) ^ (((*(pkeys + 2))) >> 8));
  }
  return c;
}

abbrev «update_keys» := sourceTU_fn_update_keys

#[unproved]
c_fn static void init_keys(const char * passwd, unsigned long * pkeys, const z_crc_t * pcrc_32_tab) {
  *(pkeys + 0) = 305419896L;
  *(pkeys + 1) = 591751049L;
  *(pkeys + 2) = 878082192L;
  while (*passwd != '\x00') {
    update_keys(pkeys, pcrc_32_tab, (int)*passwd);
    passwd++;
  }
}

abbrev «init_keys» := sourceTU_fn_init_keys

#[unproved]
c_fn static unsigned int crypthead(const char * passwd, unsigned char * buf, int bufSize, unsigned long * pkeys, const z_crc_t * pcrc_32_tab, unsigned long crcForCrypting) {
  unsigned int n;
  int t;
  int c;
  unsigned char header[10];
  static int seeded = 0;
  static set_rand_t gen;
  if (bufSize < 12)
    return 0;
  if (!seeded) {
    set_uniq(&gen, &gen);
    seeded = 1;
  }
  init_keys(passwd, pkeys, pcrc_32_tab);
  for (n = 0; n < 12 - 2; n++) {
    c = (int)(set_rand(&gen) >> 24);
    header[n] = (unsigned char)(t = decrypt_byte(pkeys, pcrc_32_tab), update_keys(pkeys, pcrc_32_tab, c), (Byte)t ^ (c));
  }
  init_keys(passwd, pkeys, pcrc_32_tab);
  for (n = 0; n < 12 - 2; n++) {
    buf[n] = (unsigned char)(t = decrypt_byte(pkeys, pcrc_32_tab), update_keys(pkeys, pcrc_32_tab, header[n]), (Byte)t ^ (header[n]));
  }
  buf[n++] = (unsigned char)(t = decrypt_byte(pkeys, pcrc_32_tab), update_keys(pkeys, pcrc_32_tab, (int)(crcForCrypting >> 16) & 255), (Byte)t ^ ((int)(crcForCrypting >> 16) & 255));
  buf[n++] = (unsigned char)(t = decrypt_byte(pkeys, pcrc_32_tab), update_keys(pkeys, pcrc_32_tab, (int)(crcForCrypting >> 24) & 255), (Byte)t ^ ((int)(crcForCrypting >> 24) & 255));
  return n;
}

abbrev «crypthead» := sourceTU_fn_crypthead

#[unproved]
c_fn static linkedlist_datablock_internal * allocate_new_datablock(void) {
  linkedlist_datablock_internal * ldi;
  ldi = (linkedlist_datablock_internal *)(malloc((sizeof(linkedlist_datablock_internal))));
  if (ldi != ((void *)0)) {
    ldi->next_datablock = ((void *)0);
    ldi->filled_in_this_block = 0;
    ldi->avail_in_this_block = (4096 - (4 * 4));
  }
  return ldi;
}

abbrev «allocate_new_datablock» := sourceTU_fn_allocate_new_datablock

#[unproved]
c_fn static void free_datablock(linkedlist_datablock_internal * ldi) {
  while (ldi != ((void *)0)) {
    linkedlist_datablock_internal * ldinext = ldi->next_datablock;
    free(ldi);
    ldi = ldinext;
  }
}

abbrev «free_datablock» := sourceTU_fn_free_datablock

#[unproved]
c_fn static void init_linkedlist(linkedlist_data * ll) {
  ll->first_block = ll->last_block = ((void *)0);
}

abbrev «init_linkedlist» := sourceTU_fn_init_linkedlist

#[unproved]
c_fn static void free_linkedlist(linkedlist_data * ll) {
  free_datablock(ll->first_block);
  ll->first_block = ll->last_block = ((void *)0);
}

abbrev «free_linkedlist» := sourceTU_fn_free_linkedlist

#[unproved]
c_fn static int add_data_in_datablock(linkedlist_data * ll, const void * buf, uLong len) {
  linkedlist_datablock_internal * ldi;
  const unsigned char * from_copy;
  if (ll == ((void *)0))
    return (-104);
  if (ll->last_block == ((void *)0)) {
    ll->first_block = ll->last_block = allocate_new_datablock();
    if (ll->first_block == ((void *)0))
      return (-104);
  }
  ldi = ll->last_block;
  from_copy = (const unsigned char *)buf;
  while (len > 0) {
    uInt copy_this;
    uInt i;
    unsigned char * to_copy;
    if (ldi->avail_in_this_block == 0) {
      ldi->next_datablock = allocate_new_datablock();
      if (ldi->next_datablock == ((void *)0))
        return (-104);
      ldi = ldi->next_datablock;
      ll->last_block = ldi;
    }
    if (ldi->avail_in_this_block < len)
      copy_this = (uInt)ldi->avail_in_this_block;
    else
      copy_this = (uInt)len;
    to_copy = &(ldi->data[ldi->filled_in_this_block]);
    for (i = 0; i < copy_this; i++)
      *(to_copy + i) = *(from_copy + i);
    ldi->filled_in_this_block += copy_this;
    ldi->avail_in_this_block -= copy_this;
    from_copy += copy_this;
    len -= copy_this;
  }
  return (0);
}

abbrev «add_data_in_datablock» := sourceTU_fn_add_data_in_datablock

#[unproved]
c_fn static void block_init(block_t * block, linkedlist_data * list) {
  block->node = list->first_block;
  block->next = block->node->data;
  block->left = block->node->filled_in_this_block;
}

abbrev «block_init» := sourceTU_fn_block_init

#[unproved]
c_fn static void block_stop(block_t * block) {
  block->node = ((void *)0);
  block->left = 0;
  block->next = ((void *)0);
}

abbrev «block_stop» := sourceTU_fn_block_stop

#[unproved]
c_fn static int block_end(block_t * block) {
  linkedlist_datablock_internal * node = block->node;
  if (node == ((void *)0))
    return 1;
  if (block->next < node->data + node->filled_in_this_block)
    return 0;
  while (node->next_datablock != ((void *)0)) {
    if (node->filled_in_this_block != 0)
      return 0;
    node = node->next_datablock;
  }
  return 1;
}

abbrev «block_end» := sourceTU_fn_block_end

#[unproved]
c_fn static int block_get(block_t * block) {
  while (block->left == 0) {
    if (block->node == ((void *)0))
      return -1;
    block->left = block->node->filled_in_this_block - (size_t)(block->next - block->node->data);
    if (block->left != 0)
      break;
    if (block->node->next_datablock == ((void *)0))
      return -1;
    block->node = block->node->next_datablock;
    block->next = block->node->data;
    block->left = block->node->filled_in_this_block;
  }
  block->left.-;
  return *block->next++;
}

abbrev «block_get» := sourceTU_fn_block_get

#[unproved]
c_fn static long block_get2(block_t * block) {
  int low = block_get(block);
  int high = block_get(block);
  return low < 0 || high < 0 ? -1 : low | ((long)high << 8);
}

abbrev «block_get2» := sourceTU_fn_block_get2

#[unproved]
c_fn static size_t block_read(block_t * block, unsigned char * buf, size_t len) {
  size_t need = len;
  size_t take;
  while (need) {
    if (block->left == 0) {
      int got = block_get(block);
      if (got == -1)
        break;
      *buf++ = (unsigned char)got;
      need.-;
      continue;
    }
    take = need > block->left ? block->left : need;
    memcpy(buf, block->next, take);
    block->next += take;
    block->left -= take;
    buf += take;
    need -= take;
  }
  return len - need;
}

abbrev «block_read» := sourceTU_fn_block_read

#[unproved]
c_fn static int block_skip(block_t * block, size_t n) {
  while (n > block->left) {
    n -= block->left;
    block->next += block->left;
    block->left = 0;
    if (block_get(block) == -1)
      return -1;
    n.-;
  }
  block->next += n;
  block->left -= n;
  return 0;
}

abbrev «block_skip» := sourceTU_fn_block_skip

#[unproved]
c_fn static char * block_central_name(block_t * block, set_t * set) {
  unsigned int flen;
  unsigned int xlen;
  unsigned int clen;
  char * name = ((void *)0);
  for (; ; ) {
    if (block_end(block))
      return ((void *)0);
    if (block_get2(block) != ((33639248) & 65535) || block_get2(block) != ((33639248) >> 16))
      break;
    block_skip(block, 24);
    flen = (unsigned int)block_get2(block);
    xlen = (unsigned int)block_get2(block);
    clen = (unsigned int)block_get2(block);
    if (block_skip(block, 12) == -1)
      break;
    name = set_alloc(set, ((void *)0), flen + 1);
    if (block_read(block, (unsigned char *)name, flen) < flen || block_skip(block, xlen + clen) == -1)
      break;
    if (memchr(name, 0, flen) != ((void *)0)) {
      set_free(set, name);
      name = ((void *)0);
      continue;
    }
    name[flen] = 0;
    return name;
  }
  set_free(set, name);
  block_stop(block);
  return ((void *)0);
}

abbrev «block_central_name» := sourceTU_fn_block_central_name

#[unproved]
c_fn extern int zipAlreadyThere(zipFile file, const char * name) {
  size_t len;
  char * copy;
  int found;
  zip64_internal * zip = file;
  if (zip == ((void *)0))
    return (-102);
  if (zip->central_dir.first_block == ((void *)0))
    return 0;
  if (_setjmp(zip->set.env)) {
    set_end(&zip->set);
    return -2;
  }
  if (!set_ok(&zip->set)) {
    set_start(&zip->set);
    block_init(&zip->block, &zip->central_dir);
  }
  for (; ; ) {
    char * there = block_central_name(&zip->block, &zip->set);
    if (there == ((void *)0)) {
      if (zip->block.next == ((void *)0))
        return -1;
      break;
    }
    if (set_insert(&zip->set, there))
      set_free(&zip->set, there);
  }
  len = strlen(name);
  copy = set_alloc(&zip->set, ((void *)0), len + 1);
  memcpy(copy, name, len + 1);
  found = set_found(&zip->set, copy);
  set_free(&zip->set, copy);
  return found;
}

abbrev «zipAlreadyThere» := sourceTU_fn_zipAlreadyThere

#[unproved]
c_fn static int zip64local_putValue(const zlib_filefunc64_32_def * pzlib_filefunc_def, voidpf filestream, ZPOS64_T x, int nbByte) {
  unsigned char buf[8];
  int n;
  for (n = 0; n < nbByte; n++) {
    buf[n] = (unsigned char)(x & 255);
    x >>= 8;
  }
  if (x != 0) {
    for (n = 0; n < nbByte; n++) {
      buf[n] = 255;
    }
  }
  if (((*((*pzlib_filefunc_def).zfile_func64.zwrite_file))((*pzlib_filefunc_def).zfile_func64.opaque, filestream, buf, (uLong)nbByte)) != (uLong)nbByte)
    return ((-1));
  else
    return (0);
}

abbrev «zip64local_putValue» := sourceTU_fn_zip64local_putValue

#[unproved]
c_fn static void zip64local_putValue_inmemory(void * dest, ZPOS64_T x, int nbByte) {
  unsigned char * buf = (unsigned char *)dest;
  int n;
  for (n = 0; n < nbByte; n++) {
    buf[n] = (unsigned char)(x & 255);
    x >>= 8;
  }
  if (x != 0) {
    for (n = 0; n < nbByte; n++) {
      buf[n] = 255;
    }
  }
}

abbrev «zip64local_putValue_inmemory» := sourceTU_fn_zip64local_putValue_inmemory

#[unproved]
c_fn static uLong zip64local_TmzDateToDosDate(const tm_zip * ptm) {
  uLong year = (uLong)ptm->tm_year;
  if (year >= 1980)
    year -= 1980;
  else
    if (year >= 80)
      year -= 80;
  return (uLong)(((uLong)(ptm->tm_mday) + (32 * (uLong)(ptm->tm_mon + 1)) + (512 * year)) << 16) | (((uLong)ptm->tm_sec / 2) + (32 * (uLong)ptm->tm_min) + (2048 * (uLong)ptm->tm_hour));
}

abbrev «zip64local_TmzDateToDosDate» := sourceTU_fn_zip64local_TmzDateToDosDate

#[unproved]
c_fn static int zip64local_getByte(const zlib_filefunc64_32_def * pzlib_filefunc_def, voidpf filestream, int * pi) {
  unsigned char c;
  int err = (int)((*((*pzlib_filefunc_def).zfile_func64.zread_file))((*pzlib_filefunc_def).zfile_func64.opaque, filestream, &c, 1));
  if (err == 1) {
    *pi = (int)c;
    return (0);
  } else {
    if (((*((*pzlib_filefunc_def).zfile_func64.zerror_file))((*pzlib_filefunc_def).zfile_func64.opaque, filestream)))
      return ((-1));
    else
      return (0);
  }
}

abbrev «zip64local_getByte» := sourceTU_fn_zip64local_getByte

#[unproved]
c_fn static int zip64local_getShort(const zlib_filefunc64_32_def * pzlib_filefunc_def, voidpf filestream, uLong * pX) {
  uLong x;
  int i = 0;
  int err;
  err = zip64local_getByte(pzlib_filefunc_def, filestream, &i);
  x = (uLong)i;
  if (err == (0))
    err = zip64local_getByte(pzlib_filefunc_def, filestream, &i);
  x += ((uLong)i) << 8;
  if (err == (0))
    *pX = x;
  else
    *pX = 0;
  return err;
}

abbrev «zip64local_getShort» := sourceTU_fn_zip64local_getShort

#[unproved]
c_fn static int zip64local_getLong(const zlib_filefunc64_32_def * pzlib_filefunc_def, voidpf filestream, uLong * pX) {
  uLong x;
  int i = 0;
  int err;
  err = zip64local_getByte(pzlib_filefunc_def, filestream, &i);
  x = (uLong)i;
  if (err == (0))
    err = zip64local_getByte(pzlib_filefunc_def, filestream, &i);
  x += ((uLong)i) << 8;
  if (err == (0))
    err = zip64local_getByte(pzlib_filefunc_def, filestream, &i);
  x += ((uLong)i) << 16;
  if (err == (0))
    err = zip64local_getByte(pzlib_filefunc_def, filestream, &i);
  x += ((uLong)i) << 24;
  if (err == (0))
    *pX = x;
  else
    *pX = 0;
  return err;
}

abbrev «zip64local_getLong» := sourceTU_fn_zip64local_getLong

#[unproved]
c_fn static int zip64local_getLong64(const zlib_filefunc64_32_def * pzlib_filefunc_def, voidpf filestream, ZPOS64_T * pX) {
  ZPOS64_T x;
  int i = 0;
  int err;
  err = zip64local_getByte(pzlib_filefunc_def, filestream, &i);
  x = (ZPOS64_T)i;
  if (err == (0))
    err = zip64local_getByte(pzlib_filefunc_def, filestream, &i);
  x += ((ZPOS64_T)i) << 8;
  if (err == (0))
    err = zip64local_getByte(pzlib_filefunc_def, filestream, &i);
  x += ((ZPOS64_T)i) << 16;
  if (err == (0))
    err = zip64local_getByte(pzlib_filefunc_def, filestream, &i);
  x += ((ZPOS64_T)i) << 24;
  if (err == (0))
    err = zip64local_getByte(pzlib_filefunc_def, filestream, &i);
  x += ((ZPOS64_T)i) << 32;
  if (err == (0))
    err = zip64local_getByte(pzlib_filefunc_def, filestream, &i);
  x += ((ZPOS64_T)i) << 40;
  if (err == (0))
    err = zip64local_getByte(pzlib_filefunc_def, filestream, &i);
  x += ((ZPOS64_T)i) << 48;
  if (err == (0))
    err = zip64local_getByte(pzlib_filefunc_def, filestream, &i);
  x += ((ZPOS64_T)i) << 56;
  if (err == (0))
    *pX = x;
  else
    *pX = 0;
  return err;
}

abbrev «zip64local_getLong64» := sourceTU_fn_zip64local_getLong64

#[unproved]
c_fn static ZPOS64_T zip64local_SearchCentralDir(const zlib_filefunc64_32_def * pzlib_filefunc_def, voidpf filestream) {
  unsigned char * buf;
  ZPOS64_T uSizeFile;
  ZPOS64_T uBackRead;
  ZPOS64_T uMaxBack = 65535 + 22;
  ZPOS64_T uPosFound = 0;
  if ((call_zseek64((&(*pzlib_filefunc_def)), (filestream), (0), ((2)))) != 0)
    return 0;
  uSizeFile = (call_ztell64((&(*pzlib_filefunc_def)), (filestream)));
  if (uMaxBack > uSizeFile)
    uMaxBack = uSizeFile;
  buf = (unsigned char *)(malloc((1024) + 4));
  if (buf == ((void *)0))
    return 0;
  uBackRead = 4;
  while (uBackRead < uMaxBack) {
    uLong uReadSize;
    ZPOS64_T uReadPos;
    int i;
    if (uBackRead + (1024) > uMaxBack)
      uBackRead = uMaxBack;
    else
      uBackRead += (1024);
    uReadPos = uSizeFile - uBackRead;
    uReadSize = (((1024) + 4) < (uSizeFile - uReadPos)) ? ((1024) + 4) : (uLong)(uSizeFile - uReadPos);
    if ((call_zseek64((&(*pzlib_filefunc_def)), (filestream), (uReadPos), ((0)))) != 0)
      break;
    if (((*((*pzlib_filefunc_def).zfile_func64.zread_file))((*pzlib_filefunc_def).zfile_func64.opaque, filestream, buf, uReadSize)) != uReadSize)
      break;
    for (i = (int)uReadSize - 4; i >= 0; .-i)
      if (((*(buf + i)) == 80) && ((*(buf + i + 1)) == 75) && ((*(buf + i + 2)) == 5) && ((*(buf + i + 3)) == 6)) {
        uPosFound = uReadPos + (unsigned int)i;
        break;
      }
    if (uPosFound != 0)
      break;
  }
  free(buf);
  return uPosFound;
}

abbrev «zip64local_SearchCentralDir» := sourceTU_fn_zip64local_SearchCentralDir

#[unproved]
c_fn static ZPOS64_T zip64local_SearchCentralDir64(const zlib_filefunc64_32_def * pzlib_filefunc_def, voidpf filestream, ZPOS64_T centralDirPos) {
  ZPOS64_T uPosFound;
  uLong uL;
  ZPOS64_T relativeOffset;
  if (centralDirPos < 20)
    return 0;
  uPosFound = centralDirPos - 20;
  if ((call_zseek64((&(*pzlib_filefunc_def)), (filestream), (uPosFound), ((0)))) != 0)
    return 0;
  if (zip64local_getLong(pzlib_filefunc_def, filestream, &uL) != (0) || uL != 117853008)
    return 0;
  if (zip64local_getLong(pzlib_filefunc_def, filestream, &uL) != (0))
    return 0;
  if (uL != 0)
    return 0;
  if (zip64local_getLong64(pzlib_filefunc_def, filestream, &relativeOffset) != (0))
    return 0;
  if (zip64local_getLong(pzlib_filefunc_def, filestream, &uL) != (0))
    return 0;
  if (uL != 1)
    return 0;
  if ((call_zseek64((&(*pzlib_filefunc_def)), (filestream), (relativeOffset), ((0)))) != 0)
    return 0;
  if (zip64local_getLong(pzlib_filefunc_def, filestream, &uL) != (0))
    return 0;
  if (uL != 101075792)
    return 0;
  return relativeOffset;
}

abbrev «zip64local_SearchCentralDir64» := sourceTU_fn_zip64local_SearchCentralDir64

#[unproved]
c_fn static int LoadCentralDirectoryRecord(zip64_internal * pziinit) {
  int err = (0);
  ZPOS64_T byte_before_the_zipfile;
  ZPOS64_T size_central_dir;
  ZPOS64_T offset_central_dir;
  ZPOS64_T central_pos;
  ZPOS64_T central_pos64;
  uLong uL;
  uLong number_disk;
  uLong number_disk_with_CD;
  ZPOS64_T number_entry;
  ZPOS64_T number_entry_CD;
  uLong VersionMadeBy;
  uLong VersionNeeded;
  uLong size_comment;
  int hasZIP64Record = 0;
  central_pos = zip64local_SearchCentralDir(&pziinit->z_filefunc, pziinit->filestream);
  central_pos64 = zip64local_SearchCentralDir64(&pziinit->z_filefunc, pziinit->filestream, central_pos);
  if (central_pos64 > 0) {
    hasZIP64Record = 1;
    central_pos = central_pos64;
  }
  if (hasZIP64Record) {
    ZPOS64_T sizeEndOfCentralDirectory;
    if ((call_zseek64((&(pziinit->z_filefunc)), (pziinit->filestream), (central_pos), ((0)))) != 0)
      err = ((-1));
    if (zip64local_getLong(&pziinit->z_filefunc, pziinit->filestream, &uL) != (0))
      err = ((-1));
    if (zip64local_getLong64(&pziinit->z_filefunc, pziinit->filestream, &sizeEndOfCentralDirectory) != (0))
      err = ((-1));
    if (zip64local_getShort(&pziinit->z_filefunc, pziinit->filestream, &VersionMadeBy) != (0))
      err = ((-1));
    if (zip64local_getShort(&pziinit->z_filefunc, pziinit->filestream, &VersionNeeded) != (0))
      err = ((-1));
    if (zip64local_getLong(&pziinit->z_filefunc, pziinit->filestream, &number_disk) != (0))
      err = ((-1));
    if (zip64local_getLong(&pziinit->z_filefunc, pziinit->filestream, &number_disk_with_CD) != (0))
      err = ((-1));
    if (zip64local_getLong64(&pziinit->z_filefunc, pziinit->filestream, &number_entry) != (0))
      err = ((-1));
    if (zip64local_getLong64(&pziinit->z_filefunc, pziinit->filestream, &number_entry_CD) != (0))
      err = ((-1));
    if ((number_entry_CD != number_entry) || (number_disk_with_CD != 0) || (number_disk != 0))
      err = (-103);
    if (zip64local_getLong64(&pziinit->z_filefunc, pziinit->filestream, &size_central_dir) != (0))
      err = ((-1));
    if (zip64local_getLong64(&pziinit->z_filefunc, pziinit->filestream, &offset_central_dir) != (0))
      err = ((-1));
    size_comment = 0;
  } else {
    if ((call_zseek64((&(pziinit->z_filefunc)), (pziinit->filestream), (central_pos), ((0)))) != 0)
      err = ((-1));
    if (zip64local_getLong(&pziinit->z_filefunc, pziinit->filestream, &uL) != (0))
      err = ((-1));
    if (zip64local_getShort(&pziinit->z_filefunc, pziinit->filestream, &number_disk) != (0))
      err = ((-1));
    if (zip64local_getShort(&pziinit->z_filefunc, pziinit->filestream, &number_disk_with_CD) != (0))
      err = ((-1));
    number_entry = 0;
    if (zip64local_getShort(&pziinit->z_filefunc, pziinit->filestream, &uL) != (0))
      err = ((-1));
    else
      number_entry = uL;
    number_entry_CD = 0;
    if (zip64local_getShort(&pziinit->z_filefunc, pziinit->filestream, &uL) != (0))
      err = ((-1));
    else
      number_entry_CD = uL;
    if ((number_entry_CD != number_entry) || (number_disk_with_CD != 0) || (number_disk != 0))
      err = (-103);
    size_central_dir = 0;
    if (zip64local_getLong(&pziinit->z_filefunc, pziinit->filestream, &uL) != (0))
      err = ((-1));
    else
      size_central_dir = uL;
    offset_central_dir = 0;
    if (zip64local_getLong(&pziinit->z_filefunc, pziinit->filestream, &uL) != (0))
      err = ((-1));
    else
      offset_central_dir = uL;
    if (zip64local_getShort(&pziinit->z_filefunc, pziinit->filestream, &size_comment) != (0))
      err = ((-1));
  }
  if ((central_pos < offset_central_dir + size_central_dir) && (err == (0)))
    err = (-103);
  if (err != (0)) {
    ((*((pziinit->z_filefunc).zfile_func64.zclose_file))((pziinit->z_filefunc).zfile_func64.opaque, pziinit->filestream));
    return ((-1));
  }
  if (size_comment > 0) {
    pziinit->globalcomment = (char *)(malloc(size_comment + 1));
    if (pziinit->globalcomment) {
      size_comment = ((*((pziinit->z_filefunc).zfile_func64.zread_file))((pziinit->z_filefunc).zfile_func64.opaque, pziinit->filestream, pziinit->globalcomment, size_comment));
      pziinit->globalcomment[size_comment] = 0;
    }
  }
  byte_before_the_zipfile = central_pos - (offset_central_dir + size_central_dir);
  pziinit->add_position_when_writing_offset = byte_before_the_zipfile;
  {
    ZPOS64_T size_central_dir_to_read = size_central_dir;
    size_t buf_size = (4096 - (4 * 4));
    void * buf_read = (void *)(malloc(buf_size));
    if (buf_read == ((void *)0))
      err = (-104);
    else
      if ((call_zseek64((&(pziinit->z_filefunc)), (pziinit->filestream), (offset_central_dir + byte_before_the_zipfile), ((0)))) != 0)
        err = ((-1));
    while ((size_central_dir_to_read > 0) && (err == (0))) {
      ZPOS64_T read_this = (4096 - (4 * 4));
      if (read_this > size_central_dir_to_read)
        read_this = size_central_dir_to_read;
      if (((*((pziinit->z_filefunc).zfile_func64.zread_file))((pziinit->z_filefunc).zfile_func64.opaque, pziinit->filestream, buf_read, (uLong)read_this)) != read_this)
        err = ((-1));
      if (err == (0))
        err = add_data_in_datablock(&pziinit->central_dir, buf_read, (uLong)read_this);
      size_central_dir_to_read -= read_this;
    }
    free(buf_read);
  }
  pziinit->begin_pos = byte_before_the_zipfile;
  pziinit->number_entry = number_entry_CD;
  if ((call_zseek64((&(pziinit->z_filefunc)), (pziinit->filestream), (offset_central_dir + byte_before_the_zipfile), ((0)))) != 0)
    err = ((-1));
  if (err != (0)) {
    ((*((pziinit->z_filefunc).zfile_func64.zclose_file))((pziinit->z_filefunc).zfile_func64.opaque, pziinit->filestream));
  }
  return err;
}

abbrev «LoadCentralDirectoryRecord» := sourceTU_fn_LoadCentralDirectoryRecord

#[unproved]
c_fn extern zipFile zipOpen3(const void * pathname, int append, zipcharpc * globalcomment, zlib_filefunc64_32_def * pzlib_filefunc64_32_def) {
  zip64_internal ziinit;
  zip64_internal * zi;
  int err = (0);
  ziinit.z_filefunc.zseek32_file = ((void *)0);
  ziinit.z_filefunc.ztell32_file = ((void *)0);
  if (pzlib_filefunc64_32_def == ((void *)0))
    fill_fopen64_filefunc(&ziinit.z_filefunc.zfile_func64);
  else
    ziinit.z_filefunc = *pzlib_filefunc64_32_def;
  ziinit.filestream = (call_zopen64((&(ziinit.z_filefunc)), (pathname), ((append == (0)) ? ((1) | (2) | (8)) : ((1) | (2) | (4)))));
  if (ziinit.filestream == ((void *)0))
    return ((void *)0);
  if (append == (1))
    (call_zseek64((&(ziinit.z_filefunc)), (ziinit.filestream), (0), (2)));
  ziinit.begin_pos = (call_ztell64((&(ziinit.z_filefunc)), (ziinit.filestream)));
  ziinit.in_opened_file_inzip = 0;
  ziinit.ci.stream_initialised = 0;
  ziinit.number_entry = 0;
  ziinit.add_position_when_writing_offset = 0;
  init_linkedlist(&(ziinit.central_dir));
  memset(&ziinit.set, 0, (sizeof(set_t)));
  zi = (zip64_internal *)(malloc((sizeof(zip64_internal))));
  if (zi == ((void *)0)) {
    ((*((ziinit.z_filefunc).zfile_func64.zclose_file))((ziinit.z_filefunc).zfile_func64.opaque, ziinit.filestream));
    return ((void *)0);
  }
  ziinit.globalcomment = ((void *)0);
  if (append == (2)) {
    err = LoadCentralDirectoryRecord(&ziinit);
  }
  if (err != (0)) {
    free(ziinit.globalcomment);
    free_linkedlist(&(ziinit.central_dir));
    free(zi);
    if (globalcomment)
      *globalcomment = ((void *)0);
    return ((void *)0);
  } else {
    if (globalcomment)
      *globalcomment = ziinit.globalcomment;
    *zi = ziinit;
    return (zipFile)zi;
  }
}

abbrev «zipOpen3» := sourceTU_fn_zipOpen3

#[unproved]
c_fn extern zipFile zipOpen2(const char * pathname, int append, zipcharpc * globalcomment, zlib_filefunc_def * pzlib_filefunc32_def) {
  if (pzlib_filefunc32_def != ((void *)0)) {
    zlib_filefunc64_32_def zlib_filefunc64_32_def_fill;
    fill_zlib_filefunc64_32_def_from_filefunc32(&zlib_filefunc64_32_def_fill, pzlib_filefunc32_def);
    return zipOpen3(pathname, append, globalcomment, &zlib_filefunc64_32_def_fill);
  } else
    return zipOpen3(pathname, append, globalcomment, ((void *)0));
}

abbrev «zipOpen2» := sourceTU_fn_zipOpen2

#[unproved]
c_fn extern zipFile zipOpen2_64(const void * pathname, int append, zipcharpc * globalcomment, zlib_filefunc64_def * pzlib_filefunc_def) {
  if (pzlib_filefunc_def != ((void *)0)) {
    zlib_filefunc64_32_def zlib_filefunc64_32_def_fill;
    zlib_filefunc64_32_def_fill.zfile_func64 = *pzlib_filefunc_def;
    zlib_filefunc64_32_def_fill.zopen32_file = ((void *)0);
    zlib_filefunc64_32_def_fill.ztell32_file = ((void *)0);
    zlib_filefunc64_32_def_fill.zseek32_file = ((void *)0);
    return zipOpen3(pathname, append, globalcomment, &zlib_filefunc64_32_def_fill);
  } else
    return zipOpen3(pathname, append, globalcomment, ((void *)0));
}

abbrev «zipOpen2_64» := sourceTU_fn_zipOpen2_64

#[unproved]
c_fn extern zipFile zipOpen(const char * pathname, int append) {
  return zipOpen3((const void *)pathname, append, ((void *)0), ((void *)0));
}

abbrev «zipOpen» := sourceTU_fn_zipOpen

#[unproved]
c_fn extern zipFile zipOpen64(const void * pathname, int append) {
  return zipOpen3(pathname, append, ((void *)0), ((void *)0));
}

abbrev «zipOpen64» := sourceTU_fn_zipOpen64

#[unproved]
c_fn static int Write_LocalFileHeader(zip64_internal * zi, const char * filename, uInt size_extrafield_local, const void * extrafield_local) {
  int err;
  uInt size_filename = (uInt)strlen(filename);
  uInt size_extrafield = size_extrafield_local;
  err = zip64local_putValue(&zi->z_filefunc, zi->filestream, (uLong)(67324752), 4);
  if (err == (0)) {
    if (zi->ci.zip64)
      err = zip64local_putValue(&zi->z_filefunc, zi->filestream, (uLong)45, 2);
    else
      err = zip64local_putValue(&zi->z_filefunc, zi->filestream, (uLong)20, 2);
  }
  if (err == (0))
    err = zip64local_putValue(&zi->z_filefunc, zi->filestream, (uLong)zi->ci.flag, 2);
  if (err == (0))
    err = zip64local_putValue(&zi->z_filefunc, zi->filestream, (uLong)zi->ci.method, 2);
  if (err == (0))
    err = zip64local_putValue(&zi->z_filefunc, zi->filestream, (uLong)zi->ci.dosDate, 4);
  if (err == (0))
    err = zip64local_putValue(&zi->z_filefunc, zi->filestream, (uLong)0, 4);
  if (err == (0)) {
    if (zi->ci.zip64)
      err = zip64local_putValue(&zi->z_filefunc, zi->filestream, (uLong)4294967295U, 4);
    else
      err = zip64local_putValue(&zi->z_filefunc, zi->filestream, (uLong)0, 4);
  }
  if (err == (0)) {
    if (zi->ci.zip64)
      err = zip64local_putValue(&zi->z_filefunc, zi->filestream, (uLong)4294967295U, 4);
    else
      err = zip64local_putValue(&zi->z_filefunc, zi->filestream, (uLong)0, 4);
  }
  if (err == (0))
    err = zip64local_putValue(&zi->z_filefunc, zi->filestream, (uLong)size_filename, 2);
  if (zi->ci.zip64) {
    size_extrafield += 20;
  }
  if (err == (0))
    err = zip64local_putValue(&zi->z_filefunc, zi->filestream, (uLong)size_extrafield, 2);
  if ((err == (0)) && (size_filename > 0)) {
    if (((*((zi->z_filefunc).zfile_func64.zwrite_file))((zi->z_filefunc).zfile_func64.opaque, zi->filestream, filename, size_filename)) != size_filename)
      err = ((-1));
  }
  if ((err == (0)) && (size_extrafield_local > 0)) {
    if (((*((zi->z_filefunc).zfile_func64.zwrite_file))((zi->z_filefunc).zfile_func64.opaque, zi->filestream, extrafield_local, size_extrafield_local)) != size_extrafield_local)
      err = ((-1));
  }
  if ((err == (0)) && (zi->ci.zip64)) {
    short HeaderID = 1;
    short DataSize = 16;
    ZPOS64_T CompressedSize = 0;
    ZPOS64_T UncompressedSize = 0;
    zi->ci.pos_zip64extrainfo = (call_ztell64((&(zi->z_filefunc)), (zi->filestream)));
    err = zip64local_putValue(&zi->z_filefunc, zi->filestream, (ZPOS64_T)HeaderID, 2);
    err = zip64local_putValue(&zi->z_filefunc, zi->filestream, (ZPOS64_T)DataSize, 2);
    err = zip64local_putValue(&zi->z_filefunc, zi->filestream, (ZPOS64_T)UncompressedSize, 8);
    err = zip64local_putValue(&zi->z_filefunc, zi->filestream, (ZPOS64_T)CompressedSize, 8);
  }
  return err;
}

abbrev «Write_LocalFileHeader» := sourceTU_fn_Write_LocalFileHeader

#[unproved]
c_fn static int utf8len(const unsigned char * str, size_t len) {
  return len == 0 ? -1 : str[0] < 128 ? 1 : str[0] < 192 ? -1 : len < 2 || (str[1] >> 6) != 2 ? -2 : str[0] < 194 ? -2 : str[0] < 224 ? 2 : len < 3 || (str[2] >> 6) != 2 ? -3 : str[0] == 224 && str[1] < 160 ? -3 : str[0] < 240 ? 3 : len < 4 || (str[3] >> 6) != 2 ? -4 : str[0] == 240 && str[1] < 144 ? -4 : str[0] < 244 || (str[0] == 244 && str[1] < 144) ? 4 : -4;
}

abbrev «utf8len» := sourceTU_fn_utf8len

#[unproved]
c_fn static int isutf8(const char * str, size_t len) {
  int utf8 = 0;
  while (len) {
    int code = utf8len((const unsigned char *)str, len);
    if (code < 0)
      return 0;
    if (code > 1)
      utf8 = 1;
    str += code;
    len -= (unsigned int)code;
  }
  return utf8;
}

abbrev «isutf8» := sourceTU_fn_isutf8

#[unproved]
c_fn extern int zipOpenNewFileInZip4_64(zipFile file, const char * filename, const zip_fileinfo * zipfi, const void * extrafield_local, uInt size_extrafield_local, const void * extrafield_global, uInt size_extrafield_global, const char * comment, int method, int level, int raw, int windowBits, int memLevel, int strategy, const char * password, uLong crcForCrypting, uLong versionMadeBy, uLong flagBase, int zip64) {
  zip64_internal * zi;
  uInt size_filename;
  uInt size_comment;
  uInt i;
  int err = (0);
  if (file == ((void *)0))
    return (-102);
  if ((method != 0) && (method != 8))
    return (-102);
  if ((filename != ((void *)0)) && (strlen(filename) > 65535))
    return (-102);
  if ((comment != ((void *)0)) && (strlen(comment) > 65535))
    return (-102);
  if ((size_extrafield_local > (65535U - (zip64 ? 20U : 0U))) || (size_extrafield_global > 65535U))
    return (-102);
  zi = (zip64_internal *)file;
  if (zi->in_opened_file_inzip == 1) {
    err = zipCloseFileInZip(file);
    if (err != (0))
      return err;
  }
  if (filename == ((void *)0))
    filename = "-";
  if (comment == ((void *)0))
    size_comment = 0;
  else
    size_comment = (uInt)strlen(comment);
  size_filename = (uInt)strlen(filename);
  if (zipfi == ((void *)0))
    zi->ci.dosDate = 0;
  else {
    if (zipfi->dosDate != 0)
      zi->ci.dosDate = zipfi->dosDate;
    else
      zi->ci.dosDate = zip64local_TmzDateToDosDate(&zipfi->tmz_date);
  }
  zi->ci.flag = flagBase;
  if ((level == 8) || (level == 9))
    zi->ci.flag |= 2;
  if (level == 2)
    zi->ci.flag |= 4;
  if (level == 1)
    zi->ci.flag |= 6;
  if (password != ((void *)0))
    zi->ci.flag |= 1;
  if (isutf8(filename, size_filename) && (size_comment == 0 || isutf8(comment, size_comment)))
    zi->ci.flag |= (1 << 11);
  zi->ci.crc32 = 0;
  zi->ci.method = method;
  zi->ci.encrypt = 0;
  zi->ci.stream_initialised = 0;
  zi->ci.pos_in_buffered_data = 0;
  zi->ci.raw = raw;
  zi->ci.pos_local_header = (call_ztell64((&(zi->z_filefunc)), (zi->filestream)));
  zi->ci.size_centralheader = (46) + size_filename + size_extrafield_global + size_comment;
  zi->ci.size_centralExtraFree = 32;
  zi->ci.central_header = (char *)(malloc((uInt)zi->ci.size_centralheader + zi->ci.size_centralExtraFree));
  if (zi->ci.central_header == ((void *)0))
    return (-104);
  zi->ci.size_centralExtra = size_extrafield_global;
  zip64local_putValue_inmemory(zi->ci.central_header, (uLong)(33639248), 4);
  zip64local_putValue_inmemory(zi->ci.central_header + 4, (uLong)versionMadeBy, 2);
  zip64local_putValue_inmemory(zi->ci.central_header + 6, (uLong)20, 2);
  zip64local_putValue_inmemory(zi->ci.central_header + 8, (uLong)zi->ci.flag, 2);
  zip64local_putValue_inmemory(zi->ci.central_header + 10, (uLong)zi->ci.method, 2);
  zip64local_putValue_inmemory(zi->ci.central_header + 12, (uLong)zi->ci.dosDate, 4);
  zip64local_putValue_inmemory(zi->ci.central_header + 16, (uLong)0, 4);
  zip64local_putValue_inmemory(zi->ci.central_header + 20, (uLong)0, 4);
  zip64local_putValue_inmemory(zi->ci.central_header + 24, (uLong)0, 4);
  zip64local_putValue_inmemory(zi->ci.central_header + 28, (uLong)size_filename, 2);
  zip64local_putValue_inmemory(zi->ci.central_header + 30, (uLong)size_extrafield_global, 2);
  zip64local_putValue_inmemory(zi->ci.central_header + 32, (uLong)size_comment, 2);
  zip64local_putValue_inmemory(zi->ci.central_header + 34, (uLong)0, 2);
  if (zipfi == ((void *)0))
    zip64local_putValue_inmemory(zi->ci.central_header + 36, (uLong)0, 2);
  else
    zip64local_putValue_inmemory(zi->ci.central_header + 36, (uLong)zipfi->internal_fa, 2);
  if (zipfi == ((void *)0))
    zip64local_putValue_inmemory(zi->ci.central_header + 38, (uLong)0, 4);
  else
    zip64local_putValue_inmemory(zi->ci.central_header + 38, (uLong)zipfi->external_fa, 4);
  if (zi->ci.pos_local_header >= 4294967295U)
    zip64local_putValue_inmemory(zi->ci.central_header + 42, (uLong)4294967295U, 4);
  else
    zip64local_putValue_inmemory(zi->ci.central_header + 42, (uLong)zi->ci.pos_local_header - zi->add_position_when_writing_offset, 4);
  for (i = 0; i < size_filename; i++)
    *(zi->ci.central_header + (46) + i) = *(filename + i);
  for (i = 0; i < size_extrafield_global; i++)
    *(zi->ci.central_header + (46) + size_filename + i) = *(((const char *)extrafield_global) + i);
  for (i = 0; i < size_comment; i++)
    *(zi->ci.central_header + (46) + size_filename + size_extrafield_global + i) = *(comment + i);
  zi->ci.zip64 = zip64;
  zi->ci.totalCompressedData = 0;
  zi->ci.totalUncompressedData = 0;
  zi->ci.pos_zip64extrainfo = 0;
  err = Write_LocalFileHeader(zi, filename, size_extrafield_local, extrafield_local);
  zi->ci.stream.avail_in = (uInt)0;
  zi->ci.stream.avail_out = (uInt)(64 * 1024);
  zi->ci.stream.next_out = zi->ci.buffered_data;
  zi->ci.stream.total_in = 0;
  zi->ci.stream.total_out = 0;
  zi->ci.stream.data_type = 0;
  if ((err == (0)) && (zi->ci.method == 8) && (!zi->ci.raw)) {
    if (zi->ci.method == 8) {
      zi->ci.stream.zalloc = (alloc_func)0;
      zi->ci.stream.zfree = (free_func)0;
      zi->ci.stream.opaque = (voidpf)0;
      if (windowBits > 0)
        windowBits = -windowBits;
      err = deflateInit2_((&zi->ci.stream), (level), (8), (windowBits), (memLevel), (strategy), "1.4.0.1-motley", (int)(sizeof(z_stream)));
      if (err == 0)
        zi->ci.stream_initialised = 8;
    } else
      if (zi->ci.method == 12) {
      }
  }
  zi->ci.crypt_header_size = 0;
  if ((err == 0) && (password != ((void *)0))) {
    unsigned char bufHead[12];
    unsigned int sizeHead;
    zi->ci.encrypt = 1;
    zi->ci.pcrc_32_tab = get_crc_table();
    sizeHead = crypthead(password, bufHead, 12, zi->ci.keys, zi->ci.pcrc_32_tab, crcForCrypting);
    zi->ci.crypt_header_size = sizeHead;
    if (((*((zi->z_filefunc).zfile_func64.zwrite_file))((zi->z_filefunc).zfile_func64.opaque, zi->filestream, bufHead, sizeHead)) != sizeHead)
      err = ((-1));
  }
  if (err == 0)
    zi->in_opened_file_inzip = 1;
  return err;
}

abbrev «zipOpenNewFileInZip4_64» := sourceTU_fn_zipOpenNewFileInZip4_64

#[unproved]
c_fn extern int zipOpenNewFileInZip4(zipFile file, const char * filename, const zip_fileinfo * zipfi, const void * extrafield_local, uInt size_extrafield_local, const void * extrafield_global, uInt size_extrafield_global, const char * comment, int method, int level, int raw, int windowBits, int memLevel, int strategy, const char * password, uLong crcForCrypting, uLong versionMadeBy, uLong flagBase) {
  return zipOpenNewFileInZip4_64(file, filename, zipfi, extrafield_local, size_extrafield_local, extrafield_global, size_extrafield_global, comment, method, level, raw, windowBits, memLevel, strategy, password, crcForCrypting, versionMadeBy, flagBase, 0);
}

abbrev «zipOpenNewFileInZip4» := sourceTU_fn_zipOpenNewFileInZip4

#[unproved]
c_fn extern int zipOpenNewFileInZip3(zipFile file, const char * filename, const zip_fileinfo * zipfi, const void * extrafield_local, uInt size_extrafield_local, const void * extrafield_global, uInt size_extrafield_global, const char * comment, int method, int level, int raw, int windowBits, int memLevel, int strategy, const char * password, uLong crcForCrypting) {
  return zipOpenNewFileInZip4_64(file, filename, zipfi, extrafield_local, size_extrafield_local, extrafield_global, size_extrafield_global, comment, method, level, raw, windowBits, memLevel, strategy, password, crcForCrypting, (0), 0, 0);
}

abbrev «zipOpenNewFileInZip3» := sourceTU_fn_zipOpenNewFileInZip3

#[unproved]
c_fn extern int zipOpenNewFileInZip3_64(zipFile file, const char * filename, const zip_fileinfo * zipfi, const void * extrafield_local, uInt size_extrafield_local, const void * extrafield_global, uInt size_extrafield_global, const char * comment, int method, int level, int raw, int windowBits, int memLevel, int strategy, const char * password, uLong crcForCrypting, int zip64) {
  return zipOpenNewFileInZip4_64(file, filename, zipfi, extrafield_local, size_extrafield_local, extrafield_global, size_extrafield_global, comment, method, level, raw, windowBits, memLevel, strategy, password, crcForCrypting, (0), 0, zip64);
}

abbrev «zipOpenNewFileInZip3_64» := sourceTU_fn_zipOpenNewFileInZip3_64

#[unproved]
c_fn extern int zipOpenNewFileInZip2(zipFile file, const char * filename, const zip_fileinfo * zipfi, const void * extrafield_local, uInt size_extrafield_local, const void * extrafield_global, uInt size_extrafield_global, const char * comment, int method, int level, int raw) {
  return zipOpenNewFileInZip4_64(file, filename, zipfi, extrafield_local, size_extrafield_local, extrafield_global, size_extrafield_global, comment, method, level, raw, -15, 8, 0, ((void *)0), 0, (0), 0, 0);
}

abbrev «zipOpenNewFileInZip2» := sourceTU_fn_zipOpenNewFileInZip2

#[unproved]
c_fn extern int zipOpenNewFileInZip2_64(zipFile file, const char * filename, const zip_fileinfo * zipfi, const void * extrafield_local, uInt size_extrafield_local, const void * extrafield_global, uInt size_extrafield_global, const char * comment, int method, int level, int raw, int zip64) {
  return zipOpenNewFileInZip4_64(file, filename, zipfi, extrafield_local, size_extrafield_local, extrafield_global, size_extrafield_global, comment, method, level, raw, -15, 8, 0, ((void *)0), 0, (0), 0, zip64);
}

abbrev «zipOpenNewFileInZip2_64» := sourceTU_fn_zipOpenNewFileInZip2_64

#[unproved]
c_fn extern int zipOpenNewFileInZip64(zipFile file, const char * filename, const zip_fileinfo * zipfi, const void * extrafield_local, uInt size_extrafield_local, const void * extrafield_global, uInt size_extrafield_global, const char * comment, int method, int level, int zip64) {
  return zipOpenNewFileInZip4_64(file, filename, zipfi, extrafield_local, size_extrafield_local, extrafield_global, size_extrafield_global, comment, method, level, 0, -15, 8, 0, ((void *)0), 0, (0), 0, zip64);
}

abbrev «zipOpenNewFileInZip64» := sourceTU_fn_zipOpenNewFileInZip64

#[unproved]
c_fn extern int zipOpenNewFileInZip(zipFile file, const char * filename, const zip_fileinfo * zipfi, const void * extrafield_local, uInt size_extrafield_local, const void * extrafield_global, uInt size_extrafield_global, const char * comment, int method, int level) {
  return zipOpenNewFileInZip4_64(file, filename, zipfi, extrafield_local, size_extrafield_local, extrafield_global, size_extrafield_global, comment, method, level, 0, -15, 8, 0, ((void *)0), 0, (0), 0, 0);
}

abbrev «zipOpenNewFileInZip» := sourceTU_fn_zipOpenNewFileInZip

#[unproved]
c_fn static int zip64FlushWriteBuffer(zip64_internal * zi) {
  int err = (0);
  if (zi->ci.encrypt != 0) {
    uInt i;
    int t;
    for (i = 0; i < zi->ci.pos_in_buffered_data; i++)
      zi->ci.buffered_data[i] = (t = decrypt_byte(zi->ci.keys, zi->ci.pcrc_32_tab), update_keys(zi->ci.keys, zi->ci.pcrc_32_tab, zi->ci.buffered_data[i]), (Byte)t ^ (zi->ci.buffered_data[i]));
  }
  if (((*((zi->z_filefunc).zfile_func64.zwrite_file))((zi->z_filefunc).zfile_func64.opaque, zi->filestream, zi->ci.buffered_data, zi->ci.pos_in_buffered_data)) != zi->ci.pos_in_buffered_data)
    err = ((-1));
  zi->ci.totalCompressedData += zi->ci.pos_in_buffered_data;
  {
    zi->ci.totalUncompressedData += zi->ci.stream.total_in;
    zi->ci.stream.total_in = 0;
  }
  zi->ci.pos_in_buffered_data = 0;
  return err;
}

abbrev «zip64FlushWriteBuffer» := sourceTU_fn_zip64FlushWriteBuffer

#[unproved]
c_fn extern int zipWriteInFileInZip(zipFile file, const void * buf, unsigned int len) {
  zip64_internal * zi;
  int err = (0);
  if (file == ((void *)0))
    return (-102);
  zi = (zip64_internal *)file;
  if (zi->in_opened_file_inzip == 0)
    return (-102);
  zi->ci.crc32 = crc32(zi->ci.crc32, buf, (uInt)len);
  {
    zi->ci.stream.next_in = buf;
    zi->ci.stream.avail_in = len;
    while ((err == (0)) && (zi->ci.stream.avail_in > 0)) {
      if (zi->ci.stream.avail_out == 0) {
        if (zip64FlushWriteBuffer(zi) == ((-1)))
          err = ((-1));
        zi->ci.stream.avail_out = (uInt)(64 * 1024);
        zi->ci.stream.next_out = zi->ci.buffered_data;
      }
      if (err != (0))
        break;
      if ((zi->ci.method == 8) && (!zi->ci.raw)) {
        uLong uTotalOutBefore = zi->ci.stream.total_out;
        err = deflate(&zi->ci.stream, 0);
        zi->ci.pos_in_buffered_data += (uInt)(zi->ci.stream.total_out - uTotalOutBefore);
      } else {
        uInt copy_this;
        uInt i;
        if (zi->ci.stream.avail_in < zi->ci.stream.avail_out)
          copy_this = zi->ci.stream.avail_in;
        else
          copy_this = zi->ci.stream.avail_out;
        for (i = 0; i < copy_this; i++)
          *(((char *)zi->ci.stream.next_out) + i) = *(((const char *)zi->ci.stream.next_in) + i);
        {
          zi->ci.stream.avail_in -= copy_this;
          zi->ci.stream.avail_out -= copy_this;
          zi->ci.stream.next_in += copy_this;
          zi->ci.stream.next_out += copy_this;
          zi->ci.stream.total_in += copy_this;
          zi->ci.stream.total_out += copy_this;
          zi->ci.pos_in_buffered_data += copy_this;
        }
      }
    }
  }
  return err;
}

abbrev «zipWriteInFileInZip» := sourceTU_fn_zipWriteInFileInZip

#[unproved]
c_fn extern int zipCloseFileInZipRaw(zipFile file, uLong uncompressed_size, uLong crc32) {
  return zipCloseFileInZipRaw64(file, uncompressed_size, crc32);
}

abbrev «zipCloseFileInZipRaw» := sourceTU_fn_zipCloseFileInZipRaw

#[unproved]
c_fn extern int zipCloseFileInZipRaw64(zipFile file, ZPOS64_T uncompressed_size, uLong crc32) {
  zip64_internal * zi;
  ZPOS64_T compressed_size;
  uLong invalidValue = 4294967295U;
  unsigned int datasize = 0;
  int err = (0);
  if (file == ((void *)0))
    return (-102);
  zi = (zip64_internal *)file;
  if (zi->in_opened_file_inzip == 0)
    return (-102);
  zi->ci.stream.avail_in = 0;
  if ((zi->ci.method == 8) && (!zi->ci.raw)) {
    while (err == (0)) {
      uLong uTotalOutBefore;
      if (zi->ci.stream.avail_out == 0) {
        if (zip64FlushWriteBuffer(zi) == ((-1)))
          err = ((-1));
        zi->ci.stream.avail_out = (uInt)(64 * 1024);
        zi->ci.stream.next_out = zi->ci.buffered_data;
      }
      uTotalOutBefore = zi->ci.stream.total_out;
      err = deflate(&zi->ci.stream, 4);
      zi->ci.pos_in_buffered_data += (uInt)(zi->ci.stream.total_out - uTotalOutBefore);
    }
  } else
    if ((zi->ci.method == 12) && (!zi->ci.raw)) {
    }
  if (err == 1)
    err = (0);
  if ((zi->ci.pos_in_buffered_data > 0) && (err == (0))) {
    if (zip64FlushWriteBuffer(zi) == ((-1)))
      err = ((-1));
  }
  if ((zi->ci.method == 8) && (!zi->ci.raw)) {
    int tmp_err = deflateEnd(&zi->ci.stream);
    if (err == (0))
      err = tmp_err;
    zi->ci.stream_initialised = 0;
  }
  if (!zi->ci.raw) {
    crc32 = (uLong)zi->ci.crc32;
    uncompressed_size = zi->ci.totalUncompressedData;
  }
  compressed_size = zi->ci.totalCompressedData;
  compressed_size += zi->ci.crypt_header_size;
  if (compressed_size >= 4294967295U || uncompressed_size >= 4294967295U || zi->ci.pos_local_header >= 4294967295U) {
    zip64local_putValue_inmemory(zi->ci.central_header + 4, (uLong)45, 2);
    zip64local_putValue_inmemory(zi->ci.central_header + 6, (uLong)45, 2);
  }
  zip64local_putValue_inmemory(zi->ci.central_header + 16, crc32, 4);
  if (compressed_size >= 4294967295U)
    zip64local_putValue_inmemory(zi->ci.central_header + 20, invalidValue, 4);
  else
    zip64local_putValue_inmemory(zi->ci.central_header + 20, compressed_size, 4);
  if (zi->ci.stream.data_type == 1)
    zip64local_putValue_inmemory(zi->ci.central_header + 36, (uLong)1, 2);
  if (uncompressed_size >= 4294967295U)
    zip64local_putValue_inmemory(zi->ci.central_header + 24, invalidValue, 4);
  else
    zip64local_putValue_inmemory(zi->ci.central_header + 24, uncompressed_size, 4);
  if (uncompressed_size >= 4294967295U)
    datasize += 8;
  if (compressed_size >= 4294967295U)
    datasize += 8;
  if (zi->ci.pos_local_header >= 4294967295U)
    datasize += 8;
  if (datasize > 0) {
    char * p = ((void *)0);
    uLong size_comment;
    if (zi->ci.size_centralExtra + datasize + 4 > 65535) {
      free(zi->ci.central_header);
      zi->ci.central_header = ((void *)0);
      zi->in_opened_file_inzip = 0;
      return (-103);
    }
    size_comment = (unsigned char)zi->ci.central_header[32] | ((uLong)(unsigned char)zi->ci.central_header[33] << 8);
    p = zi->ci.central_header + zi->ci.size_centralheader - size_comment;
    memmove(p + datasize + 4, p, size_comment);
    zip64local_putValue_inmemory(p, 1, 2);
    p += 2;
    zip64local_putValue_inmemory(p, datasize, 2);
    p += 2;
    if (uncompressed_size >= 4294967295U) {
      zip64local_putValue_inmemory(p, uncompressed_size, 8);
      p += 8;
    }
    if (compressed_size >= 4294967295U) {
      zip64local_putValue_inmemory(p, compressed_size, 8);
      p += 8;
    }
    if (zi->ci.pos_local_header >= 4294967295U) {
      zip64local_putValue_inmemory(p, zi->ci.pos_local_header, 8);
      p += 8;
    }
    zi->ci.size_centralExtraFree -= datasize + 4;
    zi->ci.size_centralheader += datasize + 4;
    zi->ci.size_centralExtra += datasize + 4;
    zip64local_putValue_inmemory(zi->ci.central_header + 30, (uLong)zi->ci.size_centralExtra, 2);
  }
  if (err == (0))
    err = add_data_in_datablock(&zi->central_dir, zi->ci.central_header, (uLong)zi->ci.size_centralheader);
  free(zi->ci.central_header);
  if (err == (0)) {
    ZPOS64_T cur_pos_inzip = (call_ztell64((&(zi->z_filefunc)), (zi->filestream)));
    if ((call_zseek64((&(zi->z_filefunc)), (zi->filestream), (zi->ci.pos_local_header + 14), ((0)))) != 0)
      err = ((-1));
    if (err == (0))
      err = zip64local_putValue(&zi->z_filefunc, zi->filestream, crc32, 4);
    if (uncompressed_size >= 4294967295U || compressed_size >= 4294967295U) {
      if (zi->ci.pos_zip64extrainfo > 0) {
        if ((call_zseek64((&(zi->z_filefunc)), (zi->filestream), (zi->ci.pos_zip64extrainfo + 4), ((0)))) != 0)
          err = ((-1));
        if (err == (0))
          err = zip64local_putValue(&zi->z_filefunc, zi->filestream, uncompressed_size, 8);
        if (err == (0))
          err = zip64local_putValue(&zi->z_filefunc, zi->filestream, compressed_size, 8);
      } else
        err = (-103);
    } else {
      if (err == (0))
        err = zip64local_putValue(&zi->z_filefunc, zi->filestream, compressed_size, 4);
      if (err == (0))
        err = zip64local_putValue(&zi->z_filefunc, zi->filestream, uncompressed_size, 4);
    }
    if ((call_zseek64((&(zi->z_filefunc)), (zi->filestream), (cur_pos_inzip), ((0)))) != 0)
      err = ((-1));
  }
  zi->number_entry++;
  zi->in_opened_file_inzip = 0;
  return err;
}

abbrev «zipCloseFileInZipRaw64» := sourceTU_fn_zipCloseFileInZipRaw64

#[unproved]
c_fn extern int zipCloseFileInZip(zipFile file) {
  return zipCloseFileInZipRaw(file, 0, 0);
}

abbrev «zipCloseFileInZip» := sourceTU_fn_zipCloseFileInZip

#[unproved]
c_fn static int Write_Zip64EndOfCentralDirectoryLocator(zip64_internal * zi, ZPOS64_T zip64eocd_pos_inzip) {
  int err = (0);
  ZPOS64_T pos = zip64eocd_pos_inzip - zi->add_position_when_writing_offset;
  err = zip64local_putValue(&zi->z_filefunc, zi->filestream, (uLong)(117853008), 4);
  if (err == (0))
    err = zip64local_putValue(&zi->z_filefunc, zi->filestream, (uLong)0, 4);
  if (err == (0))
    err = zip64local_putValue(&zi->z_filefunc, zi->filestream, pos, 8);
  if (err == (0))
    err = zip64local_putValue(&zi->z_filefunc, zi->filestream, (uLong)1, 4);
  return err;
}

abbrev «Write_Zip64EndOfCentralDirectoryLocator» := sourceTU_fn_Write_Zip64EndOfCentralDirectoryLocator

#[unproved]
c_fn static int Write_Zip64EndOfCentralDirectoryRecord(zip64_internal * zi, uLong size_centraldir, ZPOS64_T centraldir_pos_inzip) {
  int err = (0);
  uLong Zip64DataSize = 44;
  err = zip64local_putValue(&zi->z_filefunc, zi->filestream, (uLong)(101075792), 4);
  if (err == (0))
    err = zip64local_putValue(&zi->z_filefunc, zi->filestream, (ZPOS64_T)Zip64DataSize, 8);
  if (err == (0))
    err = zip64local_putValue(&zi->z_filefunc, zi->filestream, (uLong)45, 2);
  if (err == (0))
    err = zip64local_putValue(&zi->z_filefunc, zi->filestream, (uLong)45, 2);
  if (err == (0))
    err = zip64local_putValue(&zi->z_filefunc, zi->filestream, (uLong)0, 4);
  if (err == (0))
    err = zip64local_putValue(&zi->z_filefunc, zi->filestream, (uLong)0, 4);
  if (err == (0))
    err = zip64local_putValue(&zi->z_filefunc, zi->filestream, zi->number_entry, 8);
  if (err == (0))
    err = zip64local_putValue(&zi->z_filefunc, zi->filestream, zi->number_entry, 8);
  if (err == (0))
    err = zip64local_putValue(&zi->z_filefunc, zi->filestream, (ZPOS64_T)size_centraldir, 8);
  if (err == (0)) {
    ZPOS64_T pos = centraldir_pos_inzip - zi->add_position_when_writing_offset;
    err = zip64local_putValue(&zi->z_filefunc, zi->filestream, (ZPOS64_T)pos, 8);
  }
  return err;
}

abbrev «Write_Zip64EndOfCentralDirectoryRecord» := sourceTU_fn_Write_Zip64EndOfCentralDirectoryRecord

#[unproved]
c_fn static int Write_EndOfCentralDirectoryRecord(zip64_internal * zi, uLong size_centraldir, ZPOS64_T centraldir_pos_inzip) {
  int err = (0);
  err = zip64local_putValue(&zi->z_filefunc, zi->filestream, (uLong)(101010256), 4);
  if (err == (0))
    err = zip64local_putValue(&zi->z_filefunc, zi->filestream, (uLong)0, 2);
  if (err == (0))
    err = zip64local_putValue(&zi->z_filefunc, zi->filestream, (uLong)0, 2);
  if (err == (0)) {
    {
      if (zi->number_entry >= 65535)
        err = zip64local_putValue(&zi->z_filefunc, zi->filestream, (uLong)65535, 2);
      else
        err = zip64local_putValue(&zi->z_filefunc, zi->filestream, (uLong)zi->number_entry, 2);
    }
  }
  if (err == (0)) {
    if (zi->number_entry >= 65535)
      err = zip64local_putValue(&zi->z_filefunc, zi->filestream, (uLong)65535, 2);
    else
      err = zip64local_putValue(&zi->z_filefunc, zi->filestream, (uLong)zi->number_entry, 2);
  }
  if (err == (0))
    err = zip64local_putValue(&zi->z_filefunc, zi->filestream, (uLong)size_centraldir, 4);
  if (err == (0)) {
    ZPOS64_T pos = centraldir_pos_inzip - zi->add_position_when_writing_offset;
    if (pos >= 4294967295U) {
      err = zip64local_putValue(&zi->z_filefunc, zi->filestream, (uLong)4294967295U, 4);
    } else
      err = zip64local_putValue(&zi->z_filefunc, zi->filestream, (uLong)(centraldir_pos_inzip - zi->add_position_when_writing_offset), 4);
  }
  return err;
}

abbrev «Write_EndOfCentralDirectoryRecord» := sourceTU_fn_Write_EndOfCentralDirectoryRecord

#[unproved]
c_fn static int Write_GlobalComment(zip64_internal * zi, const char * global_comment) {
  int err = (0);
  uInt size_global_comment = 0;
  if (global_comment != ((void *)0))
    size_global_comment = (uInt)strlen(global_comment);
  err = zip64local_putValue(&zi->z_filefunc, zi->filestream, (uLong)size_global_comment, 2);
  if (err == (0) && size_global_comment > 0) {
    if (((*((zi->z_filefunc).zfile_func64.zwrite_file))((zi->z_filefunc).zfile_func64.opaque, zi->filestream, global_comment, size_global_comment)) != size_global_comment)
      err = ((-1));
  }
  return err;
}

abbrev «Write_GlobalComment» := sourceTU_fn_Write_GlobalComment

#[unproved]
c_fn extern int zipClose(zipFile file, const char * global_comment) {
  zip64_internal * zi;
  int err = 0;
  uLong size_centraldir = 0;
  ZPOS64_T centraldir_pos_inzip;
  ZPOS64_T pos;
  if (file == ((void *)0))
    return (-102);
  zi = (zip64_internal *)file;
  if (zi->in_opened_file_inzip == 1) {
    err = zipCloseFileInZip(file);
  }
  if (global_comment == ((void *)0))
    global_comment = zi->globalcomment;
  centraldir_pos_inzip = (call_ztell64((&(zi->z_filefunc)), (zi->filestream)));
  if (err == (0)) {
    linkedlist_datablock_internal * ldi = zi->central_dir.first_block;
    while (ldi != ((void *)0)) {
      if ((err == (0)) && (ldi->filled_in_this_block > 0)) {
        if (((*((zi->z_filefunc).zfile_func64.zwrite_file))((zi->z_filefunc).zfile_func64.opaque, zi->filestream, ldi->data, ldi->filled_in_this_block)) != ldi->filled_in_this_block)
          err = ((-1));
      }
      size_centraldir += ldi->filled_in_this_block;
      ldi = ldi->next_datablock;
    }
  }
  free_linkedlist(&(zi->central_dir));
  set_end(&zi->set);
  pos = centraldir_pos_inzip - zi->add_position_when_writing_offset;
  if (pos >= 4294967295U || zi->number_entry >= 65535) {
    ZPOS64_T Zip64EOCDpos = (call_ztell64((&(zi->z_filefunc)), (zi->filestream)));
    Write_Zip64EndOfCentralDirectoryRecord(zi, size_centraldir, centraldir_pos_inzip);
    Write_Zip64EndOfCentralDirectoryLocator(zi, Zip64EOCDpos);
  }
  if (err == (0))
    err = Write_EndOfCentralDirectoryRecord(zi, size_centraldir, centraldir_pos_inzip);
  if (err == (0))
    err = Write_GlobalComment(zi, global_comment);
  if (((*((zi->z_filefunc).zfile_func64.zclose_file))((zi->z_filefunc).zfile_func64.opaque, zi->filestream)) != 0)
    if (err == (0))
      err = ((-1));
  free(zi->globalcomment);
  free(zi);
  return err;
}

abbrev «zipClose» := sourceTU_fn_zipClose

#[unproved]
c_fn extern int zipRemoveExtraInfoBlock(char * pData, int * dataLen, short sHeader) {
  char * p = pData;
  int size = 0;
  int remaining;
  char * pNewHeader;
  char * pTmp;
  unsigned int header;
  unsigned int dataSize;
  unsigned int remove = (unsigned short)sHeader;
  int retVal = (0);
  if (pData == ((void *)0) || dataLen == ((void *)0) || *dataLen < 4)
    return (-102);
  remaining = *dataLen;
  pNewHeader = (char *)(malloc((unsigned int)*dataLen));
  if (pNewHeader == ((void *)0))
    return (-104);
  pTmp = pNewHeader;
  while (remaining > 0) {
    if (remaining < 4) {
      retVal = (-103);
      break;
    }
    header = (unsigned int)(unsigned char)p[0] | ((unsigned int)(unsigned char)p[1] << 8);
    dataSize = (unsigned int)(unsigned char)p[2] | ((unsigned int)(unsigned char)p[3] << 8);
    if ((int)dataSize > remaining - 4) {
      retVal = (-103);
      break;
    }
    if (header == remove) {
      p += dataSize + 4;
    } else {
      memcpy(pTmp, p, dataSize + 4);
      pTmp += dataSize + 4;
      p += dataSize + 4;
      size += dataSize + 4;
    }
    remaining -= dataSize + 4;
  }
  if (retVal != (0)) {
    free(pNewHeader);
    return retVal;
  }
  if (size < *dataLen) {
    memset(pData, 0, *dataLen);
    if (size > 0)
      memcpy(pData, pNewHeader, size);
    *dataLen = size;
    retVal = (0);
  } else
    retVal = ((-1));
  free(pNewHeader);
  return retVal;
}

abbrev «zipRemoveExtraInfoBlock» := sourceTU_fn_zipRemoveExtraInfoBlock

c_tu_end sourceTU

end Zlib.Code.contrib.minizip.Zip
