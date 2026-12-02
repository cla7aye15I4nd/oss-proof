import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.ProvidersImplementationsRands.SeedSrcJitter

open C99

c_tu_begin sourceTU "providers/implementations/rands/seed_src_jitter.c"

c_global static void * dummy = &dummy;

c_tu_end sourceTU

end OpenSSL.ProvidersImplementationsRands.SeedSrcJitter
