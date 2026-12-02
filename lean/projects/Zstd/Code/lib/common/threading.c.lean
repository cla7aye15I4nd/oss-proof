import C99.DSL

/-! zstd threading support for the Unix build. The Windows wrappers are configuration-specific.
Copyright 2016 Tino Reichardt. See `patches/ZSTD-LICENSE`. -/
namespace Zstd.Threading
open C99

c_tu_begin threadingTU "lib/common/threading.c"
c_global int g_ZSTD_threading_useless_symbol;
c_tu_end threadingTU

end Zstd.Threading
