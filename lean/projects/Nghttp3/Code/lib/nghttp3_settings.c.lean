import C99.DSL
import Nghttp3.Contract

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace Nghttp3.Lib.Settings

open C99

c_spec_lib C99.Spec
c_spec_pred settings_default_pre [owned, m] := Nghttp3.Spec.SettingsDefaultPre
c_spec_pred settings_default_post [tags, m'] := Nghttp3.Spec.SettingsDefaultPost

c_tu_begin settingsTU "lib/nghttp3_settings.c"


c_typedef unsigned long size_t;

c_typedef unsigned char __uint8_t;

c_typedef unsigned long __uint64_t;

c_typedef __uint8_t uint8_t;

c_typedef __uint64_t uint64_t;

c_struct nghttp3_vec {
  uint8_t * base;
  size_t len;
};

c_typedef struct nghttp3_vec nghttp3_vec;

c_enum nghttp3_qpack_indexing_strat { NGHTTP3_QPACK_INDEXING_STRAT_NONE, NGHTTP3_QPACK_INDEXING_STRAT_EAGER };

c_typedef enum nghttp3_qpack_indexing_strat nghttp3_qpack_indexing_strat;

c_struct nghttp3_settings {
  uint64_t max_field_section_size;
  size_t qpack_max_dtable_capacity;
  size_t qpack_encoder_max_dtable_capacity;
  size_t qpack_blocked_streams;
  uint8_t enable_connect_protocol;
  uint8_t h3_datagram;
  const nghttp3_vec * origin_list;
  uint64_t glitch_ratelim_burst;
  uint64_t glitch_ratelim_rate;
  nghttp3_qpack_indexing_strat qpack_indexing_strat;
};

c_typedef struct nghttp3_settings nghttp3_settings;

c_proto void nghttp3_settings_default_versioned(int settings_version, nghttp3_settings * settings);

c_proto const nghttp3_settings * nghttp3_settings_convert_to_latest(nghttp3_settings * dest, int settings_version, const nghttp3_settings * src);

c_proto void nghttp3_settings_convert_to_old(int settings_version, nghttp3_settings * dest, const nghttp3_settings * src);

c_proto size_t nghttp3_settingslen_version(int settings_version);

c_pp "extern void * memcpy(void *restrict, const void *restrict, size_t) __attribute__((nothrow, nonnull(1, 2)));"
c_proto extern void * memcpy(void * __dest, const void * __src, size_t __n);

c_pp "extern void * memset(void *, int, size_t) __attribute__((nothrow, nonnull(1)));"
c_proto extern void * memset(void * __s, int __c, size_t __n);

c_pp "extern void __assert_fail(const char *, const char *, unsigned int, const char *) __attribute__((nothrow, noreturn));"
c_proto extern void __assert_fail(const char * __assertion, const char * __file, unsigned int __line, const char * __function);

c_pp "void nghttp3_unreachable_fail(const char *, int, const char *) __attribute__((noreturn));"
c_proto void nghttp3_unreachable_fail(const char * file, int line, const char * func);

c_fn void nghttp3_settings_default_versioned(int settings_version, nghttp3_settings * settings)
  requires settings_default_pre(settings_version, settings);
  modifies settings;
  ensures settings_default_post(settings_version, settings);
{
  size_t len = nghttp3_settingslen_version(settings_version);
  memset(settings, 0, len);
  switch (settings_version) {
  case 4:
  case 3:
    settings->glitch_ratelim_burst = 1000;
  settings->glitch_ratelim_rate = 33;
  case 2:
  case 1:
    settings->max_field_section_size = ((1ULL << 62) - 1);
  settings->qpack_encoder_max_dtable_capacity = 4096;
  break;
  }
}

c_fn static void settings_copy(nghttp3_settings * dest, const nghttp3_settings * src, int settings_version) {
  if (settings_version != 4) { } else { __assert_fail("settings_version != NGHTTP3_SETTINGS_VERSION", __FILE__, 61, __PRETTY_FUNCTION__); }
  memcpy(dest, src, nghttp3_settingslen_version(settings_version));
}

c_fn const nghttp3_settings * nghttp3_settings_convert_to_latest(nghttp3_settings * dest, int settings_version, const nghttp3_settings * src)
  requires settings_version >= 1 && settings_version <= 4;
  requires valid(dest) && disjoint_owned(dest);
  requires lean(∃ b off bs, src = Machine.Val.ptr b off ∧ m.readBytes b off (Nghttp3.Spec.settingsLen settings_version.toInt) = some bs);
  requires lean(Nghttp3.Spec.SeparatedSlices dest 72 src (Nghttp3.Spec.settingsLen settings_version.toInt));
  modifies dest;
  ensures (settings_version == 4 ==> ret == src) && (settings_version != 4 ==> ret == dest && lean(∀ b1 o1 b2 o2 bs, dest = Machine.Val.ptr b1 o1 → src = Machine.Val.ptr b2 o2 → m.readBytes b2 o2 (Nghttp3.Spec.settingsLen settings_version.toInt) = some bs → m'.readBytes b1 o1 (Nghttp3.Spec.settingsLen settings_version.toInt) = some bs));
{
  if (settings_version == 4) {
    return src;
  }
  nghttp3_settings_default_versioned(4, (dest));
  settings_copy(dest, src, settings_version);
  return dest;
}

c_fn void nghttp3_settings_convert_to_old(int settings_version, nghttp3_settings * dest, const nghttp3_settings * src)
  requires settings_version >= 1 && settings_version <= 3;
  requires lean(C99.Spec.Writable m dest (Nghttp3.Spec.settingsLen settings_version.toInt)) && disjoint_owned(dest);
  requires lean(∃ b off bs, src = Machine.Val.ptr b off ∧ m.readBytes b off (Nghttp3.Spec.settingsLen settings_version.toInt) = some bs);
  requires lean(Nghttp3.Spec.SeparatedSlices dest (Nghttp3.Spec.settingsLen settings_version.toInt) src (Nghttp3.Spec.settingsLen settings_version.toInt));
  modifies dest;
  ensures lean(∀ b1 o1 b2 o2 bs, dest = Machine.Val.ptr b1 o1 → src = Machine.Val.ptr b2 o2 → m.readBytes b2 o2 (Nghttp3.Spec.settingsLen settings_version.toInt) = some bs → m'.readBytes b1 o1 (Nghttp3.Spec.settingsLen settings_version.toInt) = some bs);
{
  if (settings_version != 4) { } else { __assert_fail("settings_version != NGHTTP3_SETTINGS_VERSION", __FILE__, 83, __PRETTY_FUNCTION__); }
  settings_copy(dest, src, settings_version);
}

c_fn size_t nghttp3_settingslen_version(int settings_version)
  requires settings_version >= 1 && settings_version <= 4;
  ensures ret == (settings_version == 1 ? 34 : settings_version == 2 ? 48 : settings_version == 3 ? 64 : 72);
{
  nghttp3_settings settings;
  switch (settings_version) {
  case 4:
    return (sizeof((settings)));
  case 3:
    return __builtin_offsetof(nghttp3_settings, glitch_ratelim_rate) + (sizeof((settings.glitch_ratelim_rate)));
  case 2:
    return __builtin_offsetof(nghttp3_settings, origin_list) + (sizeof((settings.origin_list)));
  case 1:
    return __builtin_offsetof(nghttp3_settings, h3_datagram) + (sizeof((settings.h3_datagram)));
  default:
    nghttp3_unreachable_fail("nghttp3_settings.c", 104, __func__);
  }
}

c_tu_end settingsTU

end Nghttp3.Lib.Settings
