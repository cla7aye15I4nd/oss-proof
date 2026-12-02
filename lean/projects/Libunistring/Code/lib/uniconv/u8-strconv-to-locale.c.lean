import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace Libunistring.LibUniconv.U8StrconvToLocale

open C99

c_tu_begin sourceTU "lib/uniconv/u8-strconv-to-locale.c"

c_typedef unsigned char __uint8_t;

c_typedef __uint8_t uint8_t;

c_enum iconv_ilseq_handler { iconveh_error, iconveh_question_mark, iconveh_escape_sequence, iconveh_replacement_character };

c_proto extern const char * locale_charset(void);

c_proto extern char * u8_strconv_to_encoding(const uint8_t * string, const char * tocode, enum iconv_ilseq_handler handler);

c_proto extern char * u8_strconv_to_locale(const uint8_t * string);

c_fn char * u8_strconv_to_locale(const uint8_t * string) {
  const char * encoding = locale_charset();
  return u8_strconv_to_encoding(string, encoding, iconveh_question_mark);
}

c_tu_end sourceTU

end Libunistring.LibUniconv.U8StrconvToLocale
