import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenLDAP.Liblunicode.Version

open C99

c_tu_begin sourceTU "libraries/liblunicode/version.c"

c_pp "__attribute__((unused))"
c_global static const char copyright[95] = "Copyright 1998-2026 The OpenLDAP Foundation.  All rights reserved.\x0aCOPYING RESTRICTIONS APPLY\x0a";

c_pp "__attribute__((unused))"
c_global static const char __Version[70] = "@(#) $OpenLDAP: liblunicode.a 2.X (Dec  2 2026 04:48:40) $\x0a\x09openldap\x0a";

c_tu_end sourceTU

end OpenLDAP.Liblunicode.Version
