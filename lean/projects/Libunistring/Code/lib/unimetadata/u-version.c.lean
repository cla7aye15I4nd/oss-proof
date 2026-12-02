import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace Libunistring.LibUnimetadata.UVersion

open C99

c_tu_begin sourceTU "lib/unimetadata/u-version.c"

c_global extern const int _libunistring_unicode_version;

c_global const int _libunistring_unicode_version = (18 << 8) | 0;

c_tu_end sourceTU

end Libunistring.LibUnimetadata.UVersion
