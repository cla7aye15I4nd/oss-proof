import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace Ngtcp2.Settings

open C99

c_tu_begin sourceTU "lib/ngtcp2_settings.c"


c_typedef unsigned long size_t;

c_typedef unsigned char __uint8_t;

c_typedef unsigned short __uint16_t;

c_typedef unsigned int __uint32_t;

c_typedef unsigned long __uint64_t;

c_typedef __uint8_t uint8_t;

c_typedef __uint16_t uint16_t;

c_typedef __uint32_t uint32_t;

c_typedef __uint64_t uint64_t;

c_typedef uint64_t ngtcp2_tstamp;

c_typedef uint64_t ngtcp2_duration;

c_enum ngtcp2_cc_algo { NGTCP2_CC_ALGO_RENO = 0, NGTCP2_CC_ALGO_CUBIC = 1, NGTCP2_CC_ALGO_BBR = 2 };

c_typedef enum ngtcp2_cc_algo ngtcp2_cc_algo;

c_typedef void (*ngtcp2_printf)(void *, const char *, ...);

c_typedef void (*ngtcp2_log_write)(void *, char *, size_t);

c_struct ngtcp2_rand_ctx {
  void * native_handle;
};

c_typedef struct ngtcp2_rand_ctx ngtcp2_rand_ctx;

c_typedef void (*ngtcp2_qlog_write)(void *, uint32_t, const void *, size_t);

c_enum ngtcp2_token_type { NGTCP2_TOKEN_TYPE_UNKNOWN, NGTCP2_TOKEN_TYPE_RETRY, NGTCP2_TOKEN_TYPE_NEW_TOKEN };

c_typedef enum ngtcp2_token_type ngtcp2_token_type;

c_struct ngtcp2_settings {
  ngtcp2_qlog_write qlog_write;
  ngtcp2_cc_algo cc_algo;
  ngtcp2_tstamp initial_ts;
  ngtcp2_duration initial_rtt;
  ngtcp2_printf log_printf;
  size_t max_tx_udp_payload_size;
  const uint8_t * token;
  size_t tokenlen;
  ngtcp2_token_type token_type;
  ngtcp2_rand_ctx rand_ctx;
  uint64_t max_window;
  uint64_t max_stream_window;
  size_t ack_thresh;
  uint8_t no_tx_udp_payload_size_shaping;
  ngtcp2_duration handshake_timeout;
  const uint32_t * preferred_versions;
  size_t preferred_versionslen;
  const uint32_t * available_versions;
  size_t available_versionslen;
  uint32_t original_version;
  uint8_t no_pmtud;
  uint32_t initial_pkt_num;
  const uint16_t * pmtud_probes;
  size_t pmtud_probeslen;
  uint64_t glitch_ratelim_burst;
  uint64_t glitch_ratelim_rate;
  ngtcp2_log_write log_write;
  size_t write_stream_data_thresh;
};

c_typedef struct ngtcp2_settings ngtcp2_settings;

c_proto void ngtcp2_settings_default_versioned(int settings_version, ngtcp2_settings * settings);

c_proto const ngtcp2_settings * ngtcp2_settings_convert_to_latest(ngtcp2_settings * dest, int settings_version, const ngtcp2_settings * src);

c_proto void ngtcp2_settings_convert_to_old(int settings_version, ngtcp2_settings * dest, const ngtcp2_settings * src);

c_proto size_t ngtcp2_settingslen_version(int settings_version);

c_pp "extern void * memcpy(void *restrict, const void *restrict, size_t) __attribute__((nothrow, nonnull(1, 2)));"
c_proto extern void * memcpy(void * __dest, const void * __src, size_t __n);

c_pp "extern void * memset(void *, int, size_t) __attribute__((nothrow, nonnull(1)));"
c_proto extern void * memset(void * __s, int __c, size_t __n);

c_pp "extern void __assert_fail(const char *, const char *, unsigned int, const char *) __attribute__((nothrow, noreturn));"
c_proto extern void __assert_fail(const char * __assertion, const char * __file, unsigned int __line, const char * __function);

c_pp "void ngtcp2_unreachable_fail(const char *, int, const char *) __attribute__((noreturn));"
c_proto void ngtcp2_unreachable_fail(const char * file, int line, const char * func);

c_fn void ngtcp2_settings_default_versioned(int settings_version, ngtcp2_settings * settings) {
  size_t len = ngtcp2_settingslen_version(settings_version);
  memset(settings, 0, len);
  switch (settings_version) {
  case 5:
  case 4:
  case 3:
    settings->glitch_ratelim_burst = 10000;
  settings->glitch_ratelim_rate = 330;
  case 2:
  case 1:
    settings->cc_algo = NGTCP2_CC_ALGO_CUBIC;
  settings->initial_rtt = (333 * ((ngtcp2_duration)(1000ULL * ((ngtcp2_duration)(1000ULL * ((ngtcp2_duration)1ULL))))));
  settings->ack_thresh = 2;
  settings->max_tx_udp_payload_size = 1500 - 48;
  settings->handshake_timeout = (18446744073709551615UL);
  break;
  }
}

c_fn static void settings_copy(ngtcp2_settings * dest, const ngtcp2_settings * src, int settings_version) {
  ((void)(sizeof(((settings_version != 5) ? 1 : 0))), __c_stmt_expr({ if (settings_version != 5) { } else __assert_fail("settings_version != NGTCP2_SETTINGS_VERSION", __FILE__, 59, __PRETTY_FUNCTION__); }));
  memcpy(dest, src, ngtcp2_settingslen_version(settings_version));
}

c_fn const ngtcp2_settings * ngtcp2_settings_convert_to_latest(ngtcp2_settings * dest, int settings_version, const ngtcp2_settings * src) {
  if (settings_version == 5) {
    return src;
  }
  ngtcp2_settings_default_versioned(5, (dest));
  settings_copy(dest, src, settings_version);
  return dest;
}

c_fn void ngtcp2_settings_convert_to_old(int settings_version, ngtcp2_settings * dest, const ngtcp2_settings * src) {
  ((void)(sizeof(((settings_version != 5) ? 1 : 0))), __c_stmt_expr({ if (settings_version != 5) { } else __assert_fail("settings_version != NGTCP2_SETTINGS_VERSION", __FILE__, 80, __PRETTY_FUNCTION__); }));
  settings_copy(dest, src, settings_version);
}

c_fn size_t ngtcp2_settingslen_version(int settings_version) {
  ngtcp2_settings settings;
  switch (settings_version) {
  case 5:
    return (sizeof((settings)));
  case 4:
    return __builtin_offsetof(ngtcp2_settings, log_write) + (sizeof((settings.log_write)));
  case 3:
    return __builtin_offsetof(ngtcp2_settings, glitch_ratelim_rate) + (sizeof((settings.glitch_ratelim_rate)));
  case 2:
    return __builtin_offsetof(ngtcp2_settings, pmtud_probeslen) + (sizeof((settings.pmtud_probeslen)));
  case 1:
    return __builtin_offsetof(ngtcp2_settings, initial_pkt_num) + (sizeof((settings.initial_pkt_num)));
  default:
    ngtcp2_unreachable_fail("ngtcp2_settings.c", 103, __func__);
  }
}

c_tu_end sourceTU

end Ngtcp2.Settings
