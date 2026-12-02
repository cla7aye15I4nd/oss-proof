import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace Ngtcp2.Pcg

open C99

c_tu_begin sourceTU "lib/ngtcp2_pcg.c"

c_typedef unsigned int __uint32_t;

c_typedef unsigned long __uint64_t;

c_typedef __uint32_t uint32_t;

c_typedef __uint64_t uint64_t;

c_struct ngtcp2_pcg32 {
  uint64_t state;
};

c_typedef struct ngtcp2_pcg32 ngtcp2_pcg32;

c_proto void ngtcp2_pcg32_init(ngtcp2_pcg32 * pcg, uint64_t seed);

c_proto uint32_t ngtcp2_pcg32_rand(ngtcp2_pcg32 * pcg);

c_proto uint32_t ngtcp2_pcg32_rand_n(ngtcp2_pcg32 * pcg, uint32_t n);

c_pp "extern void __assert_fail(const char *, const char *, unsigned int, const char *) __attribute__((nothrow, noreturn));"
c_proto extern void __assert_fail(const char * __assertion, const char * __file, unsigned int __line, const char * __function);

c_fn static void pcg_oneseq_64_step_r(ngtcp2_pcg32 * pcg) {
  pcg->state = pcg->state * 6364136223846793005ULL + 1442695040888963407ULL;
}

c_fn void ngtcp2_pcg32_init(ngtcp2_pcg32 * pcg, uint64_t seed) {
  pcg->state = 0;
  pcg_oneseq_64_step_r(pcg);
  pcg->state += seed;
  pcg_oneseq_64_step_r(pcg);
}

c_fn static uint32_t pcg_rotr_32(uint32_t value, unsigned int rot) {
  return (value >> rot) | (value << ((32 - rot) & 31));
}

c_fn static uint32_t pcg_output_xsh_rr_64_32(uint64_t state) {
  return pcg_rotr_32((uint32_t)(((state >> 18U) ^ state) >> 27U), (unsigned int)(state >> 59U));
}

c_fn uint32_t ngtcp2_pcg32_rand(ngtcp2_pcg32 * pcg) {
  uint64_t oldstate = pcg->state;
  pcg_oneseq_64_step_r(pcg);
  return pcg_output_xsh_rr_64_32(oldstate);
}

c_fn uint32_t ngtcp2_pcg32_rand_n(ngtcp2_pcg32 * pcg, uint32_t n) {
  ((void)(sizeof(((n) ? 1 : 0))), __c_stmt_expr({ if (n) { } else __assert_fail("n", __FILE__, 86, __PRETTY_FUNCTION__); }));
  return (uint32_t)(((uint64_t)ngtcp2_pcg32_rand(pcg) * n) >> 32);
}

c_tu_end sourceTU

end Ngtcp2.Pcg
