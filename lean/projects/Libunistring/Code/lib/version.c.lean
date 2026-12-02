import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace Libunistring.Lib.Version

open C99

c_tu_begin sourceTU "lib/version.c"

c_global extern const int _libunistring_version;

c_global const int _libunistring_version = 66816;

c_tu_end sourceTU

end Libunistring.Lib.Version
