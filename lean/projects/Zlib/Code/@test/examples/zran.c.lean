import C99.DSL
import Zlib.Code.examples.«zran.c»

/-! The `-DTEST` build of examples/zran.c adds a command-line driver to the index API. -/
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

namespace Zlib.Examples.zranTest
open C99

c_tu_begin testMainTU "examples/zran.c"
c_typedef unsigned long size_t;
c_typedef long off_t;
c_typedef long ptrdiff_t;
c_fwd struct _IO_FILE;
c_typedef struct _IO_FILE FILE;
c_global extern FILE * stderr;
c_global extern FILE * stdout;
c_proto int fclose(FILE *);
c_proto FILE * fopen(const char *, const char *);
c_proto int fprintf(FILE *, const char *, ...);
c_proto size_t fwrite(const void *, size_t, size_t, FILE *);
c_proto long long strtoll(const char *, char * *, int);
c_fwd struct deflate_index;
c_proto int deflate_index_build(FILE *, off_t, struct deflate_index * *);
c_proto ptrdiff_t deflate_index_extract(FILE *, struct deflate_index *, off_t, unsigned char *, size_t);
c_proto void deflate_index_free(struct deflate_index *);

c_fn int main(int argc, char * * argv) {
  if (argc < 2 || argc > 3) {
    fprintf(stderr, "usage: zran file.raw [offset]\x0a");
    return 1;
  }
  FILE * in = fopen(argv[1], "rb");
  if (in == ((void *)0)) {
    fprintf(stderr, "zran: could not open %s for reading\x0a", argv[1]);
    return 1;
  }
  off_t offset = -1;
  if (argc == 3) {
    char * end;
    offset = strtoll(argv[2], &end, 10);
    if (*end || offset < 0) {
      fprintf(stderr, "zran: %s is not a valid offset\x0a", argv[2]);
      return 1;
    }
  }
  struct deflate_index * index = ((void *)0);
  int len = deflate_index_build(in, 1048576L, &index);
  if (len < 0) {
    fclose(in);
    switch (len) {
    case (-4):
      fprintf(stderr, "zran: out of memory\x0a");
    break;
    case (-5):
      fprintf(stderr, "zran: %s ended prematurely\x0a", argv[1]);
    break;
    case (-3):
      fprintf(stderr, "zran: compressed data error in %s\x0a", argv[1]);
    break;
    case (-1):
      fprintf(stderr, "zran: read error on %s\x0a", argv[1]);
    break;
    default:
      fprintf(stderr, "zran: error %d while building index\x0a", len);
    }
    return 1;
  }
  fprintf(stderr, "zran: built index with %d access points\x0a", len);
  unsigned char buf[16384];
  if (offset == -1)
    offset = ((index->length + 1) << 1) / 3;
  ptrdiff_t got = deflate_index_extract(in, index, offset, buf, 16384);
  if (got < 0)
    fprintf(stderr, "zran: extraction failed: %s error\x0a", got == (-4) ? "out of memory" : "input corrupted");
  else {
    fwrite(buf, 1, got, stdout);
    fprintf(stderr, "zran: extracted %td bytes at %lld\x0a", got, (long long)offset);
  }
  deflate_index_free(index);
  fclose(in);
  return 0;
}

c_tu_end testMainTU

/-- The TEST build appends its driver and libc declarations to the already modeled zran TU. -/
def testTU : TU := Id.run do
  let support := testMainTU.items.filter fun
    | .globalDecl _ d => d.name == "stderr" || d.name == "stdout"
    | .fnProto _ _ n _ _ => ["fclose", "fopen", "fprintf", "fwrite", "strtoll"].contains n
    | _ => false
  let base := Zlib.Examples.zran.sourceTU
  return { base with items := base.items ++ support ++ [.fnDef testMainTU_fn_main] }

end Zlib.Examples.zranTest
