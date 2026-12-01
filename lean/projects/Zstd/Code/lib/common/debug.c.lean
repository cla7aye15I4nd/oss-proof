import C99.DSL

/-! The zstd release build's trace verbosity. See `patches/ZSTD-LICENSE`. -/
namespace Zstd.Debug
open C99

c_tu_begin debugTU "lib/common/debug.c"
c_global int g_debuglevel = 0;
c_tu_end debugTU

end Zstd.Debug
