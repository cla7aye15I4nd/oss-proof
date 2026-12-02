import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.ProvidersImplementationsRandsSeeding.RandCpuX86

open C99

c_tu_begin sourceTU "providers/implementations/rands/seeding/rand_cpu_x86.c"

c_global static void * dummy = &dummy;

c_tu_end sourceTU

end OpenSSL.ProvidersImplementationsRandsSeeding.RandCpuX86
