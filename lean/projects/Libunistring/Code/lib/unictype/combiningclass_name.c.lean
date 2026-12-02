import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace Libunistring.LibUnictype.CombiningclassName

open C99

c_tu_begin sourceTU "lib/unictype/combiningclass_name.c"

c_pp "extern const char * uc_combining_class_name(int) __attribute__((const));"
c_proto extern const char * uc_combining_class_name(int ccc);

c_pp "extern void abort(void) __attribute__((nothrow, cold, noreturn));"
c_proto extern void abort(void);

c_global static const signed char u_combining_class_index_part1[10] = {
  0, 1, -1, -1, -1, -1, -1, 2,
  3, 4
};

c_global static const signed char u_combining_class_index_part2[41] = {
  5, -1, 6, -1, -1, -1, -1, -1,
  -1, -1, -1, -1, -1, -1, 7, -1,
  8, -1, 9, -1, 10, -1, 11, -1,
  12, -1, 13, -1, 14, -1, 15, -1,
  16, 17, 18, -1, -1, -1, -1, -1,
  19
};

c_global static const char u_combining_class_name[20][5] = {
  "NR", "OV", "NK", "KV", "VR", "ATBL", "ATB", "ATA",
  "ATAR", "BL", "B", "BR", "L", "R", "AL", "A",
  "AR", "DB", "DA", "IS"
};

c_fn const char * uc_combining_class_name(int ccc) {
  if (ccc >= 0) {
    int index;
    if (ccc < 10)
      index = u_combining_class_index_part1[ccc];
    else
      if (ccc >= 200 && ccc < 241)
        index = u_combining_class_index_part2[ccc - 200];
      else
        return ((void *)0);
    if (index >= 0) {
      if (index < (sizeof((u_combining_class_name))) / (sizeof((u_combining_class_name[0]))))
        return u_combining_class_name[index];
      else
        abort();
    }
  }
  return ((void *)0);
}

c_tu_end sourceTU

end Libunistring.LibUnictype.CombiningclassName
