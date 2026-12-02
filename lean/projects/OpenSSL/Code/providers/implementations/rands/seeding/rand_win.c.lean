import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.ProvidersImplementationsRandsSeeding.RandWin

open C99

c_tu_begin sourceTU "providers/implementations/rands/seeding/rand_win.c"

c_typedef signed char int_fast8_t;

c_tu_end sourceTU

end OpenSSL.ProvidersImplementationsRandsSeeding.RandWin
