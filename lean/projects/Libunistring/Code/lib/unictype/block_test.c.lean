import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace Libunistring.LibUnictype.BlockTest

open C99

c_tu_begin sourceTU "lib/unictype/block_test.c"

c_typedef unsigned int __uint32_t;

c_typedef __uint32_t uint32_t;

c_typedef uint32_t ucs4_t;

c_typedef struct {
  ucs4_t start;
  ucs4_t end;
  const char * name;
} uc_block_t;

c_pp "extern _Bool uc_is_block(ucs4_t, const uc_block_t *) __attribute__((pure));"
c_proto extern _Bool uc_is_block(ucs4_t uc, const uc_block_t * block);

c_fn _Bool uc_is_block(ucs4_t uc, const uc_block_t * block) {
  if (block != ((void *)0))
    return ((ucs4_t){ uc - block->start } <= block->end - block->start);
  else
    return 0;
}

c_tu_end sourceTU

end Libunistring.LibUnictype.BlockTest
