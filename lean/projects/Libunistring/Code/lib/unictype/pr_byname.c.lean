import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace Libunistring.LibUnictype.PrByname

open C99

c_tu_begin sourceTU "lib/unictype/pr_byname.c"


c_typedef unsigned long size_t;

c_typedef unsigned int __uint32_t;

c_typedef __uint32_t uint32_t;

c_typedef uint32_t ucs4_t;

c_typedef struct {
  _Bool (*test_fn)(ucs4_t);
} uc_property_t;

c_global extern const uc_property_t UC_PROPERTY_WHITE_SPACE;

c_global extern const uc_property_t UC_PROPERTY_ALPHABETIC;

c_global extern const uc_property_t UC_PROPERTY_OTHER_ALPHABETIC;

c_global extern const uc_property_t UC_PROPERTY_NOT_A_CHARACTER;

c_global extern const uc_property_t UC_PROPERTY_DEFAULT_IGNORABLE_CODE_POINT;

c_global extern const uc_property_t UC_PROPERTY_OTHER_DEFAULT_IGNORABLE_CODE_POINT;

c_global extern const uc_property_t UC_PROPERTY_DEPRECATED;

c_global extern const uc_property_t UC_PROPERTY_LOGICAL_ORDER_EXCEPTION;

c_global extern const uc_property_t UC_PROPERTY_VARIATION_SELECTOR;

c_global extern const uc_property_t UC_PROPERTY_PRIVATE_USE;

c_global extern const uc_property_t UC_PROPERTY_UNASSIGNED_CODE_VALUE;

c_global extern const uc_property_t UC_PROPERTY_UPPERCASE;

c_global extern const uc_property_t UC_PROPERTY_OTHER_UPPERCASE;

c_global extern const uc_property_t UC_PROPERTY_LOWERCASE;

c_global extern const uc_property_t UC_PROPERTY_OTHER_LOWERCASE;

c_global extern const uc_property_t UC_PROPERTY_TITLECASE;

c_global extern const uc_property_t UC_PROPERTY_CASED;

c_global extern const uc_property_t UC_PROPERTY_CASE_IGNORABLE;

c_global extern const uc_property_t UC_PROPERTY_CHANGES_WHEN_LOWERCASED;

c_global extern const uc_property_t UC_PROPERTY_CHANGES_WHEN_UPPERCASED;

c_global extern const uc_property_t UC_PROPERTY_CHANGES_WHEN_TITLECASED;

c_global extern const uc_property_t UC_PROPERTY_CHANGES_WHEN_CASEFOLDED;

c_global extern const uc_property_t UC_PROPERTY_CHANGES_WHEN_CASEMAPPED;

c_global extern const uc_property_t UC_PROPERTY_SOFT_DOTTED;

c_global extern const uc_property_t UC_PROPERTY_ID_START;

c_global extern const uc_property_t UC_PROPERTY_OTHER_ID_START;

c_global extern const uc_property_t UC_PROPERTY_ID_CONTINUE;

c_global extern const uc_property_t UC_PROPERTY_OTHER_ID_CONTINUE;

c_global extern const uc_property_t UC_PROPERTY_XID_START;

c_global extern const uc_property_t UC_PROPERTY_XID_CONTINUE;

c_global extern const uc_property_t UC_PROPERTY_ID_COMPAT_MATH_START;

c_global extern const uc_property_t UC_PROPERTY_ID_COMPAT_MATH_CONTINUE;

c_global extern const uc_property_t UC_PROPERTY_PATTERN_WHITE_SPACE;

c_global extern const uc_property_t UC_PROPERTY_PATTERN_SYNTAX;

c_global extern const uc_property_t UC_PROPERTY_JOIN_CONTROL;

c_global extern const uc_property_t UC_PROPERTY_GRAPHEME_BASE;

c_global extern const uc_property_t UC_PROPERTY_GRAPHEME_EXTEND;

c_global extern const uc_property_t UC_PROPERTY_OTHER_GRAPHEME_EXTEND;

c_global extern const uc_property_t UC_PROPERTY_GRAPHEME_LINK;

c_global extern const uc_property_t UC_PROPERTY_MODIFIER_COMBINING_MARK;

c_global extern const uc_property_t UC_PROPERTY_BIDI_CONTROL;

c_global extern const uc_property_t UC_PROPERTY_BIDI_LEFT_TO_RIGHT;

c_global extern const uc_property_t UC_PROPERTY_BIDI_HEBREW_RIGHT_TO_LEFT;

c_global extern const uc_property_t UC_PROPERTY_BIDI_ARABIC_RIGHT_TO_LEFT;

c_global extern const uc_property_t UC_PROPERTY_BIDI_EUROPEAN_DIGIT;

c_global extern const uc_property_t UC_PROPERTY_BIDI_EUR_NUM_SEPARATOR;

c_global extern const uc_property_t UC_PROPERTY_BIDI_EUR_NUM_TERMINATOR;

c_global extern const uc_property_t UC_PROPERTY_BIDI_ARABIC_DIGIT;

c_global extern const uc_property_t UC_PROPERTY_BIDI_COMMON_SEPARATOR;

c_global extern const uc_property_t UC_PROPERTY_BIDI_BLOCK_SEPARATOR;

c_global extern const uc_property_t UC_PROPERTY_BIDI_SEGMENT_SEPARATOR;

c_global extern const uc_property_t UC_PROPERTY_BIDI_WHITESPACE;

c_global extern const uc_property_t UC_PROPERTY_BIDI_NON_SPACING_MARK;

c_global extern const uc_property_t UC_PROPERTY_BIDI_BOUNDARY_NEUTRAL;

c_global extern const uc_property_t UC_PROPERTY_BIDI_PDF;

c_global extern const uc_property_t UC_PROPERTY_BIDI_EMBEDDING_OR_OVERRIDE;

c_global extern const uc_property_t UC_PROPERTY_BIDI_OTHER_NEUTRAL;

c_global extern const uc_property_t UC_PROPERTY_HEX_DIGIT;

c_global extern const uc_property_t UC_PROPERTY_ASCII_HEX_DIGIT;

c_global extern const uc_property_t UC_PROPERTY_IDEOGRAPHIC;

c_global extern const uc_property_t UC_PROPERTY_UNIFIED_IDEOGRAPH;

c_global extern const uc_property_t UC_PROPERTY_RADICAL;

c_global extern const uc_property_t UC_PROPERTY_IDS_UNARY_OPERATOR;

c_global extern const uc_property_t UC_PROPERTY_IDS_BINARY_OPERATOR;

c_global extern const uc_property_t UC_PROPERTY_IDS_TRINARY_OPERATOR;

c_global extern const uc_property_t UC_PROPERTY_ZERO_WIDTH;

c_global extern const uc_property_t UC_PROPERTY_SPACE;

c_global extern const uc_property_t UC_PROPERTY_NON_BREAK;

c_global extern const uc_property_t UC_PROPERTY_ISO_CONTROL;

c_global extern const uc_property_t UC_PROPERTY_FORMAT_CONTROL;

c_global extern const uc_property_t UC_PROPERTY_PREPENDED_CONCATENATION_MARK;

c_global extern const uc_property_t UC_PROPERTY_DASH;

c_global extern const uc_property_t UC_PROPERTY_HYPHEN;

c_global extern const uc_property_t UC_PROPERTY_PUNCTUATION;

c_global extern const uc_property_t UC_PROPERTY_LINE_SEPARATOR;

c_global extern const uc_property_t UC_PROPERTY_PARAGRAPH_SEPARATOR;

c_global extern const uc_property_t UC_PROPERTY_QUOTATION_MARK;

c_global extern const uc_property_t UC_PROPERTY_SENTENCE_TERMINAL;

c_global extern const uc_property_t UC_PROPERTY_TERMINAL_PUNCTUATION;

c_global extern const uc_property_t UC_PROPERTY_CURRENCY_SYMBOL;

c_global extern const uc_property_t UC_PROPERTY_MATH;

c_global extern const uc_property_t UC_PROPERTY_OTHER_MATH;

c_global extern const uc_property_t UC_PROPERTY_PAIRED_PUNCTUATION;

c_global extern const uc_property_t UC_PROPERTY_LEFT_OF_PAIR;

c_global extern const uc_property_t UC_PROPERTY_COMBINING;

c_global extern const uc_property_t UC_PROPERTY_COMPOSITE;

c_global extern const uc_property_t UC_PROPERTY_DECIMAL_DIGIT;

c_global extern const uc_property_t UC_PROPERTY_NUMERIC;

c_global extern const uc_property_t UC_PROPERTY_DIACRITIC;

c_global extern const uc_property_t UC_PROPERTY_EXTENDER;

c_global extern const uc_property_t UC_PROPERTY_IGNORABLE_CONTROL;

c_proto extern uc_property_t uc_property_byname(const char * property_name);

c_pp "extern void abort(void) __attribute__((nothrow, cold, noreturn));"
c_proto extern void abort(void);

c_pp "extern int memcmp(const void *, const void *, size_t) __attribute__((nothrow, pure, nonnull(1, 2)));"
c_proto extern int memcmp(const void * __s1, const void * __s2, size_t __n);

c_pp "extern int strcmp(const char *, const char *) __attribute__((nothrow, pure, nonnull(1, 2)));"
c_proto extern int strcmp(const char * __s1, const char * __s2);

c_pp "extern unsigned long strlen(const char *) __attribute__((nothrow, pure, nonnull(1)));"
c_proto extern unsigned long strlen(const char * __s);

c_pp "inline"
c_fn _Bool libunistring_memeq(const void * __s1, const void * __s2, size_t __n) {
  return !memcmp(__s1, __s2, __n);
}

c_pp "inline"
c_fn _Bool libunistring_streq(const char * __s1, const char * __s2) {
  return !strcmp(__s1, __s2);
}

c_pp "inline const char * libunistring__gl_strnul(const char *) __attribute__((pure, nonnull(1)));"
c_pp "inline"
c_proto const char * libunistring__gl_strnul(const char * string);

c_pp "inline"
c_fn const char * libunistring__gl_strnul(const char * string) {
  return string + strlen(string);
}

c_enum {
  UC_PROPERTY_INDEX_WHITE_SPACE,
  UC_PROPERTY_INDEX_ALPHABETIC,
  UC_PROPERTY_INDEX_OTHER_ALPHABETIC,
  UC_PROPERTY_INDEX_NOT_A_CHARACTER,
  UC_PROPERTY_INDEX_DEFAULT_IGNORABLE_CODE_POINT,
  UC_PROPERTY_INDEX_OTHER_DEFAULT_IGNORABLE_CODE_POINT,
  UC_PROPERTY_INDEX_DEPRECATED,
  UC_PROPERTY_INDEX_LOGICAL_ORDER_EXCEPTION,
  UC_PROPERTY_INDEX_VARIATION_SELECTOR,
  UC_PROPERTY_INDEX_PRIVATE_USE,
  UC_PROPERTY_INDEX_UNASSIGNED_CODE_VALUE,
  UC_PROPERTY_INDEX_UPPERCASE,
  UC_PROPERTY_INDEX_OTHER_UPPERCASE,
  UC_PROPERTY_INDEX_LOWERCASE,
  UC_PROPERTY_INDEX_OTHER_LOWERCASE,
  UC_PROPERTY_INDEX_TITLECASE,
  UC_PROPERTY_INDEX_CASED,
  UC_PROPERTY_INDEX_CASE_IGNORABLE,
  UC_PROPERTY_INDEX_CHANGES_WHEN_LOWERCASED,
  UC_PROPERTY_INDEX_CHANGES_WHEN_UPPERCASED,
  UC_PROPERTY_INDEX_CHANGES_WHEN_TITLECASED,
  UC_PROPERTY_INDEX_CHANGES_WHEN_CASEFOLDED,
  UC_PROPERTY_INDEX_CHANGES_WHEN_CASEMAPPED,
  UC_PROPERTY_INDEX_SOFT_DOTTED,
  UC_PROPERTY_INDEX_ID_START,
  UC_PROPERTY_INDEX_OTHER_ID_START,
  UC_PROPERTY_INDEX_ID_CONTINUE,
  UC_PROPERTY_INDEX_OTHER_ID_CONTINUE,
  UC_PROPERTY_INDEX_XID_START,
  UC_PROPERTY_INDEX_XID_CONTINUE,
  UC_PROPERTY_INDEX_ID_COMPAT_MATH_START,
  UC_PROPERTY_INDEX_ID_COMPAT_MATH_CONTINUE,
  UC_PROPERTY_INDEX_PATTERN_WHITE_SPACE,
  UC_PROPERTY_INDEX_PATTERN_SYNTAX,
  UC_PROPERTY_INDEX_JOIN_CONTROL,
  UC_PROPERTY_INDEX_GRAPHEME_BASE,
  UC_PROPERTY_INDEX_GRAPHEME_EXTEND,
  UC_PROPERTY_INDEX_OTHER_GRAPHEME_EXTEND,
  UC_PROPERTY_INDEX_GRAPHEME_LINK,
  UC_PROPERTY_INDEX_MODIFIER_COMBINING_MARK,
  UC_PROPERTY_INDEX_BIDI_CONTROL,
  UC_PROPERTY_INDEX_BIDI_LEFT_TO_RIGHT,
  UC_PROPERTY_INDEX_BIDI_HEBREW_RIGHT_TO_LEFT,
  UC_PROPERTY_INDEX_BIDI_ARABIC_RIGHT_TO_LEFT,
  UC_PROPERTY_INDEX_BIDI_EUROPEAN_DIGIT,
  UC_PROPERTY_INDEX_BIDI_EUR_NUM_SEPARATOR,
  UC_PROPERTY_INDEX_BIDI_EUR_NUM_TERMINATOR,
  UC_PROPERTY_INDEX_BIDI_ARABIC_DIGIT,
  UC_PROPERTY_INDEX_BIDI_COMMON_SEPARATOR,
  UC_PROPERTY_INDEX_BIDI_BLOCK_SEPARATOR,
  UC_PROPERTY_INDEX_BIDI_SEGMENT_SEPARATOR,
  UC_PROPERTY_INDEX_BIDI_WHITESPACE,
  UC_PROPERTY_INDEX_BIDI_NON_SPACING_MARK,
  UC_PROPERTY_INDEX_BIDI_BOUNDARY_NEUTRAL,
  UC_PROPERTY_INDEX_BIDI_PDF,
  UC_PROPERTY_INDEX_BIDI_EMBEDDING_OR_OVERRIDE,
  UC_PROPERTY_INDEX_BIDI_OTHER_NEUTRAL,
  UC_PROPERTY_INDEX_HEX_DIGIT,
  UC_PROPERTY_INDEX_ASCII_HEX_DIGIT,
  UC_PROPERTY_INDEX_IDEOGRAPHIC,
  UC_PROPERTY_INDEX_UNIFIED_IDEOGRAPH,
  UC_PROPERTY_INDEX_RADICAL,
  UC_PROPERTY_INDEX_IDS_UNARY_OPERATOR,
  UC_PROPERTY_INDEX_IDS_BINARY_OPERATOR,
  UC_PROPERTY_INDEX_IDS_TRINARY_OPERATOR,
  UC_PROPERTY_INDEX_ZERO_WIDTH,
  UC_PROPERTY_INDEX_SPACE,
  UC_PROPERTY_INDEX_NON_BREAK,
  UC_PROPERTY_INDEX_ISO_CONTROL,
  UC_PROPERTY_INDEX_FORMAT_CONTROL,
  UC_PROPERTY_INDEX_PREPENDED_CONCATENATION_MARK,
  UC_PROPERTY_INDEX_DASH,
  UC_PROPERTY_INDEX_HYPHEN,
  UC_PROPERTY_INDEX_PUNCTUATION,
  UC_PROPERTY_INDEX_LINE_SEPARATOR,
  UC_PROPERTY_INDEX_PARAGRAPH_SEPARATOR,
  UC_PROPERTY_INDEX_QUOTATION_MARK,
  UC_PROPERTY_INDEX_SENTENCE_TERMINAL,
  UC_PROPERTY_INDEX_TERMINAL_PUNCTUATION,
  UC_PROPERTY_INDEX_CURRENCY_SYMBOL,
  UC_PROPERTY_INDEX_MATH,
  UC_PROPERTY_INDEX_OTHER_MATH,
  UC_PROPERTY_INDEX_PAIRED_PUNCTUATION,
  UC_PROPERTY_INDEX_LEFT_OF_PAIR,
  UC_PROPERTY_INDEX_COMBINING,
  UC_PROPERTY_INDEX_COMPOSITE,
  UC_PROPERTY_INDEX_DECIMAL_DIGIT,
  UC_PROPERTY_INDEX_NUMERIC,
  UC_PROPERTY_INDEX_DIACRITIC,
  UC_PROPERTY_INDEX_EXTENDER,
  UC_PROPERTY_INDEX_IGNORABLE_CONTROL
};

c_struct named_property {
  int name;
  int property_index;
};

c_fn static inline unsigned int properties_hash(const char * str, size_t len) {
  static const unsigned short asso_values[128] = {
    566, 566, 566, 566, 566, 566, 566, 566,
    566, 566, 566, 566, 566, 566, 566, 566,
    566, 566, 566, 566, 566, 566, 566, 566,
    566, 566, 566, 566, 566, 566, 566, 566,
    566, 566, 566, 566, 566, 566, 566, 566,
    566, 566, 566, 566, 566, 566, 566, 566,
    566, 566, 566, 566, 566, 566, 566, 566,
    566, 566, 566, 566, 566, 566, 566, 566,
    566, 566, 566, 566, 566, 566, 566, 566,
    566, 566, 566, 566, 566, 566, 566, 566,
    566, 566, 566, 566, 566, 566, 566, 566,
    566, 566, 566, 566, 566, 566, 566, 88,
    566, 36, 45, 84, 4, 4, 127, 202,
    118, 4, 76, 102, 6, 164, 63, 4,
    92, 14, 9, 25, 7, 57, 34, 122,
    159, 60, 13, 566, 566, 566, 566, 566
  };
  unsigned int hval = len;
  switch (hval) {
  default:
    hval += asso_values[(unsigned char)str[17]];
  __c_fallthrough;
  case 17:
  case 16:
  case 15:
  case 14:
    hval += asso_values[(unsigned char)str[13]];
  __c_fallthrough;
  case 13:
  case 12:
  case 11:
  case 10:
  case 9:
  case 8:
    hval += asso_values[(unsigned char)str[7]];
  __c_fallthrough;
  case 7:
  case 6:
  case 5:
  case 4:
  case 3:
  case 2:
    hval += asso_values[(unsigned char)str[1]];
  __c_fallthrough;
  case 1:
    hval += asso_values[(unsigned char)str[0]];
  break;
  }
  return hval + asso_values[(unsigned char)str[len - 1]];
}

c_struct properties_stringpool_t {
  char properties_stringpool_str14[3];
  char properties_stringpool_str15[4];
  char properties_stringpool_str16[5];
  char properties_stringpool_str17[4];
  char properties_stringpool_str19[5];
  char properties_stringpool_str22[8];
  char properties_stringpool_str24[6];
  char properties_stringpool_str25[7];
  char properties_stringpool_str27[12];
  char properties_stringpool_str29[11];
  char properties_stringpool_str30[9];
  char properties_stringpool_str31[13];
  char properties_stringpool_str35[3];
  char properties_stringpool_str36[4];
  char properties_stringpool_str37[5];
  char properties_stringpool_str38[6];
  char properties_stringpool_str40[18];
  char properties_stringpool_str43[15];
  char properties_stringpool_str46[18];
  char properties_stringpool_str47[4];
  char properties_stringpool_str48[10];
  char properties_stringpool_str49[10];
  char properties_stringpool_str50[11];
  char properties_stringpool_str51[12];
  char properties_stringpool_str53[12];
  char properties_stringpool_str54[11];
  char properties_stringpool_str55[13];
  char properties_stringpool_str56[22];
  char properties_stringpool_str57[5];
  char properties_stringpool_str58[8];
  char properties_stringpool_str59[16];
  char properties_stringpool_str60[18];
  char properties_stringpool_str62[19];
  char properties_stringpool_str65[11];
  char properties_stringpool_str68[14];
  char properties_stringpool_str69[5];
  char properties_stringpool_str70[6];
  char properties_stringpool_str73[12];
  char properties_stringpool_str76[7];
  char properties_stringpool_str78[15];
  char properties_stringpool_str79[18];
  char properties_stringpool_str80[20];
  char properties_stringpool_str81[18];
  char properties_stringpool_str82[7];
  char properties_stringpool_str83[6];
  char properties_stringpool_str84[17];
  char properties_stringpool_str85[11];
  char properties_stringpool_str86[3];
  char properties_stringpool_str88[24];
  char properties_stringpool_str89[19];
  char properties_stringpool_str91[16];
  char properties_stringpool_str93[26];
  char properties_stringpool_str94[3];
  char properties_stringpool_str95[4];
  char properties_stringpool_str96[5];
  char properties_stringpool_str97[6];
  char properties_stringpool_str98[14];
  char properties_stringpool_str100[17];
  char properties_stringpool_str101[24];
  char properties_stringpool_str103[4];
  char properties_stringpool_str104[12];
  char properties_stringpool_str105[10];
  char properties_stringpool_str106[21];
  char properties_stringpool_str108[10];
  char properties_stringpool_str111[21];
  char properties_stringpool_str113[18];
  char properties_stringpool_str114[19];
  char properties_stringpool_str116[14];
  char properties_stringpool_str118[17];
  char properties_stringpool_str119[13];
  char properties_stringpool_str120[16];
  char properties_stringpool_str123[23];
  char properties_stringpool_str124[17];
  char properties_stringpool_str125[15];
  char properties_stringpool_str126[6];
  char properties_stringpool_str129[6];
  char properties_stringpool_str130[13];
  char properties_stringpool_str134[15];
  char properties_stringpool_str137[20];
  char properties_stringpool_str138[6];
  char properties_stringpool_str139[7];
  char properties_stringpool_str141[14];
  char properties_stringpool_str142[10];
  char properties_stringpool_str143[11];
  char properties_stringpool_str144[9];
  char properties_stringpool_str145[10];
  char properties_stringpool_str147[16];
  char properties_stringpool_str148[35];
  char properties_stringpool_str149[11];
  char properties_stringpool_str151[10];
  char properties_stringpool_str154[14];
  char properties_stringpool_str155[15];
  char properties_stringpool_str156[16];
  char properties_stringpool_str157[7];
  char properties_stringpool_str158[6];
  char properties_stringpool_str159[7];
  char properties_stringpool_str160[20];
  char properties_stringpool_str161[13];
  char properties_stringpool_str162[5];
  char properties_stringpool_str163[6];
  char properties_stringpool_str169[6];
  char properties_stringpool_str170[7];
  char properties_stringpool_str171[16];
  char properties_stringpool_str172[11];
  char properties_stringpool_str173[4];
  char properties_stringpool_str175[11];
  char properties_stringpool_str176[20];
  char properties_stringpool_str177[20];
  char properties_stringpool_str178[19];
  char properties_stringpool_str179[5];
  char properties_stringpool_str180[20];
  char properties_stringpool_str181[21];
  char properties_stringpool_str182[12];
  char properties_stringpool_str183[8];
  char properties_stringpool_str184[18];
  char properties_stringpool_str185[9];
  char properties_stringpool_str186[13];
  char properties_stringpool_str187[10];
  char properties_stringpool_str188[10];
  char properties_stringpool_str189[9];
  char properties_stringpool_str190[14];
  char properties_stringpool_str192[5];
  char properties_stringpool_str195[12];
  char properties_stringpool_str196[16];
  char properties_stringpool_str197[7];
  char properties_stringpool_str198[8];
  char properties_stringpool_str199[21];
  char properties_stringpool_str204[12];
  char properties_stringpool_str205[15];
  char properties_stringpool_str206[16];
  char properties_stringpool_str209[26];
  char properties_stringpool_str210[22];
  char properties_stringpool_str211[8];
  char properties_stringpool_str213[16];
  char properties_stringpool_str214[10];
  char properties_stringpool_str215[4];
  char properties_stringpool_str216[4];
  char properties_stringpool_str217[19];
  char properties_stringpool_str218[26];
  char properties_stringpool_str219[7];
  char properties_stringpool_str220[8];
  char properties_stringpool_str221[7];
  char properties_stringpool_str222[8];
  char properties_stringpool_str223[6];
  char properties_stringpool_str224[7];
  char properties_stringpool_str225[21];
  char properties_stringpool_str226[16];
  char properties_stringpool_str227[15];
  char properties_stringpool_str228[22];
  char properties_stringpool_str230[12];
  char properties_stringpool_str231[13];
  char properties_stringpool_str232[14];
  char properties_stringpool_str237[15];
  char properties_stringpool_str240[14];
  char properties_stringpool_str241[15];
  char properties_stringpool_str242[18];
  char properties_stringpool_str243[17];
  char properties_stringpool_str246[22];
  char properties_stringpool_str247[7];
  char properties_stringpool_str248[22];
  char properties_stringpool_str251[5];
  char properties_stringpool_str252[24];
  char properties_stringpool_str254[19];
  char properties_stringpool_str255[29];
  char properties_stringpool_str264[22];
  char properties_stringpool_str265[19];
  char properties_stringpool_str266[4];
  char properties_stringpool_str267[20];
  char properties_stringpool_str272[18];
  char properties_stringpool_str276[24];
  char properties_stringpool_str279[9];
  char properties_stringpool_str281[20];
  char properties_stringpool_str283[22];
  char properties_stringpool_str284[4];
  char properties_stringpool_str285[6];
  char properties_stringpool_str288[20];
  char properties_stringpool_str290[11];
  char properties_stringpool_str291[6];
  char properties_stringpool_str293[15];
  char properties_stringpool_str294[17];
  char properties_stringpool_str297[16];
  char properties_stringpool_str305[27];
  char properties_stringpool_str311[9];
  char properties_stringpool_str312[21];
  char properties_stringpool_str316[23];
  char properties_stringpool_str317[5];
  char properties_stringpool_str319[7];
  char properties_stringpool_str320[8];
  char properties_stringpool_str322[5];
  char properties_stringpool_str325[14];
  char properties_stringpool_str328[24];
  char properties_stringpool_str329[13];
  char properties_stringpool_str330[14];
  char properties_stringpool_str332[24];
  char properties_stringpool_str337[5];
  char properties_stringpool_str341[21];
  char properties_stringpool_str347[12];
  char properties_stringpool_str352[18];
  char properties_stringpool_str362[10];
  char properties_stringpool_str363[18];
  char properties_stringpool_str374[5];
  char properties_stringpool_str380[22];
  char properties_stringpool_str382[29];
  char properties_stringpool_str383[24];
  char properties_stringpool_str392[22];
  char properties_stringpool_str400[19];
  char properties_stringpool_str403[22];
  char properties_stringpool_str411[20];
  char properties_stringpool_str413[31];
  char properties_stringpool_str414[27];
  char properties_stringpool_str466[22];
  char properties_stringpool_str477[22];
  char properties_stringpool_str498[19];
  char properties_stringpool_str507[22];
  char properties_stringpool_str508[24];
  char properties_stringpool_str527[22];
  char properties_stringpool_str528[24];
  char properties_stringpool_str548[15];
  char properties_stringpool_str565[24];
};

c_global static const struct properties_stringpool_t properties_stringpool_contents = {
  "di", "odi", "ideo", "loe", "idst", "idstart", "lower", "olower",
  "id_continue", "deprecated", "id_start", "decimaldigit", "sd", "ids", "oids", "idcms",
  "other_id_continue", "other_id_start", "idcompatmathstart", "dia", "lowercase", "titlecase", "softdotted", "soft_dotted",
  "iso_control", "isocontrol", "otheridstart", "other_grapheme_extend", "idsb", "radical", "other_lowercase", "sentence_terminal",
  "ids_unary_operator", "leftofpair", "lineseparator", "idsu", "uideo", "bidicontrol", "oupper", "bidiwhitespace",
  "idsbinaryoperator", "ids_binary_operator", "bidieuropeandigit", "oalpha", "alpha", "bidiotherneutral", "idcontinue", "vs",
  "bidiembeddingoroverride", "idstrinaryoperator", "ascii_hex_digit", "defaultignorablecodepoint", "ci", "idc", "oidc", "idcmc",
  "notacharacter", "idsunaryoperator", "bidi_eur_num_terminator", "dep", "joincontrol", "diacritic", "idcompatmathcontinue", "composite",
  "terminal_punctuation", "bidi_arabic_digit", "variation_selector", "decimal_digit", "sentenceterminal", "left_of_pair", "bidiarabicdigit", "bidi_eur_num_separator",
  "other_alphabetic", "otheruppercase", "space", "cased", "bidi_control", "line_separator", "othergraphemeextend", "bidic",
  "bidi_c", "caseignorable", "hex_digit", "alphabetic", "hexdigit", "othermath", "other_uppercase", "other_default_ignorable_code_point",
  "zero_width", "zerowidth", "formatcontrol", "otherlowercase", "bidi_whitespace", "wspace", "patws", "pat_ws",
  "terminalpunctuation", "join_control", "dash", "upper", "joinc", "join_c", "otheridcontinue", "privateuse",
  "ext", "other_math", "bidi_european_digit", "bidiboundaryneutral", "bidiblockseparator", "term", "bidieurnumseparator", "bidi_block_separator",
  "xidcontinue", "bidipdf", "variationselector", "xidstart", "xid_continue", "uppercase", "xid_start", "extender",
  "quotationmark", "xids", "ideographic", "bidilefttoright", "patsyn", "pat_syn", "ids_trinary_operator", "private_use",
  "case_ignorable", "otheralphabetic", "bidi_arabic_right_to_left", "bidihebrewrighttoleft", "numeric", "not_a_character", "non_break", "cwl",
  "cwt", "bidi_left_to_right", "bidi_hebrew_right_to_left", "ogrext", "ogr_ext", "grbase", "gr_base", "grext",
  "gr_ext", "id_compat_math_start", "currency_symbol", "currencysymbol", "bidi_boundary_neutral", "punctuation", "graphemebase", "grapheme_base",
  "graphemeextend", "asciihexdigit", "format_control", "ignorable_control", "ignorablecontrol", "bidiarabicrighttoleft", "hyphen", "unassigned_code_value",
  "xidc", "id_compat_math_continue", "bidi_other_neutral", "default_ignorable_code_point", "logicalorderexception", "paragraphseparator", "cwu", "unassignedcodevalue",
  "pairedpunctuation", "logical_order_exception", "nonbreak", "bidicommonseparator", "bidi_common_separator", "hex", "qmark", "paragraph_separator",
  "whitespace", "omath", "quotation_mark", "unifiedideograph", "grapheme_extend", "prependedconcatenationmark", "bidi_pdf", "bidieurnumterminator",
  "bidi_segment_separator", "ahex", "grlink", "gr_link", "math", "patternsyntax", "changes_when_titlecased", "graphemelink",
  "grapheme_link", "changes_when_lowercased", "cwcf", "bidisegmentseparator", "white_space", "unified_ideograph", "combining", "patternwhitespace",
  "cwcm", "changeswhencasefolded", "prepended_concatenation_mark", "changes_when_uppercased", "changeswhentitlecased", "paired_punctuation", "bidi_non_spacing_mark", "pattern_white_space",
  "otherdefaultignorablecodepoint", "bidi_embedding_or_override", "changeswhencasemapped", "changeswhenuppercased", "bidinonspacingmark", "changeswhenlowercased", "modifier_combining_mark", "modifiercombiningmark",
  "changes_when_casefolded", "pattern_syntax", "changes_when_casemapped"
};

c_global static const struct named_property properties[566] = {
  { -1, 0 }, { -1, 0 }, { -1, 0 }, { -1, 0 }, { -1, 0 }, { -1, 0 }, { -1, 0 }, { -1, 0 },
  { -1, 0 }, { -1, 0 }, { -1, 0 }, { -1, 0 }, { -1, 0 }, { -1, 0 }, { (int)(size_t)&((struct properties_stringpool_t *)0)->properties_stringpool_str14, UC_PROPERTY_INDEX_DEFAULT_IGNORABLE_CODE_POINT }, { (int)(size_t)&((struct properties_stringpool_t *)0)->properties_stringpool_str15, UC_PROPERTY_INDEX_OTHER_DEFAULT_IGNORABLE_CODE_POINT },
  { (int)(size_t)&((struct properties_stringpool_t *)0)->properties_stringpool_str16, UC_PROPERTY_INDEX_IDEOGRAPHIC }, { (int)(size_t)&((struct properties_stringpool_t *)0)->properties_stringpool_str17, UC_PROPERTY_INDEX_LOGICAL_ORDER_EXCEPTION }, { -1, 0 }, { (int)(size_t)&((struct properties_stringpool_t *)0)->properties_stringpool_str19, UC_PROPERTY_INDEX_IDS_TRINARY_OPERATOR }, { -1, 0 }, { -1, 0 }, { (int)(size_t)&((struct properties_stringpool_t *)0)->properties_stringpool_str22, UC_PROPERTY_INDEX_ID_START }, { -1, 0 },
  { (int)(size_t)&((struct properties_stringpool_t *)0)->properties_stringpool_str24, UC_PROPERTY_INDEX_LOWERCASE }, { (int)(size_t)&((struct properties_stringpool_t *)0)->properties_stringpool_str25, UC_PROPERTY_INDEX_OTHER_LOWERCASE }, { -1, 0 }, { (int)(size_t)&((struct properties_stringpool_t *)0)->properties_stringpool_str27, UC_PROPERTY_INDEX_ID_CONTINUE }, { -1, 0 }, { (int)(size_t)&((struct properties_stringpool_t *)0)->properties_stringpool_str29, UC_PROPERTY_INDEX_DEPRECATED }, { (int)(size_t)&((struct properties_stringpool_t *)0)->properties_stringpool_str30, UC_PROPERTY_INDEX_ID_START }, { (int)(size_t)&((struct properties_stringpool_t *)0)->properties_stringpool_str31, UC_PROPERTY_INDEX_DECIMAL_DIGIT },
  { -1, 0 }, { -1, 0 }, { -1, 0 }, { (int)(size_t)&((struct properties_stringpool_t *)0)->properties_stringpool_str35, UC_PROPERTY_INDEX_SOFT_DOTTED }, { (int)(size_t)&((struct properties_stringpool_t *)0)->properties_stringpool_str36, UC_PROPERTY_INDEX_ID_START }, { (int)(size_t)&((struct properties_stringpool_t *)0)->properties_stringpool_str37, UC_PROPERTY_INDEX_OTHER_ID_START }, { (int)(size_t)&((struct properties_stringpool_t *)0)->properties_stringpool_str38, UC_PROPERTY_INDEX_ID_COMPAT_MATH_START }, { -1, 0 },
  { (int)(size_t)&((struct properties_stringpool_t *)0)->properties_stringpool_str40, UC_PROPERTY_INDEX_OTHER_ID_CONTINUE }, { -1, 0 }, { -1, 0 }, { (int)(size_t)&((struct properties_stringpool_t *)0)->properties_stringpool_str43, UC_PROPERTY_INDEX_OTHER_ID_START }, { -1, 0 }, { -1, 0 }, { (int)(size_t)&((struct properties_stringpool_t *)0)->properties_stringpool_str46, UC_PROPERTY_INDEX_ID_COMPAT_MATH_START }, { (int)(size_t)&((struct properties_stringpool_t *)0)->properties_stringpool_str47, UC_PROPERTY_INDEX_DIACRITIC },
  { (int)(size_t)&((struct properties_stringpool_t *)0)->properties_stringpool_str48, UC_PROPERTY_INDEX_LOWERCASE }, { (int)(size_t)&((struct properties_stringpool_t *)0)->properties_stringpool_str49, UC_PROPERTY_INDEX_TITLECASE }, { (int)(size_t)&((struct properties_stringpool_t *)0)->properties_stringpool_str50, UC_PROPERTY_INDEX_SOFT_DOTTED }, { (int)(size_t)&((struct properties_stringpool_t *)0)->properties_stringpool_str51, UC_PROPERTY_INDEX_SOFT_DOTTED }, { -1, 0 }, { (int)(size_t)&((struct properties_stringpool_t *)0)->properties_stringpool_str53, UC_PROPERTY_INDEX_ISO_CONTROL }, { (int)(size_t)&((struct properties_stringpool_t *)0)->properties_stringpool_str54, UC_PROPERTY_INDEX_ISO_CONTROL }, { (int)(size_t)&((struct properties_stringpool_t *)0)->properties_stringpool_str55, UC_PROPERTY_INDEX_OTHER_ID_START },
  { (int)(size_t)&((struct properties_stringpool_t *)0)->properties_stringpool_str56, UC_PROPERTY_INDEX_OTHER_GRAPHEME_EXTEND }, { (int)(size_t)&((struct properties_stringpool_t *)0)->properties_stringpool_str57, UC_PROPERTY_INDEX_IDS_BINARY_OPERATOR }, { (int)(size_t)&((struct properties_stringpool_t *)0)->properties_stringpool_str58, UC_PROPERTY_INDEX_RADICAL }, { (int)(size_t)&((struct properties_stringpool_t *)0)->properties_stringpool_str59, UC_PROPERTY_INDEX_OTHER_LOWERCASE }, { (int)(size_t)&((struct properties_stringpool_t *)0)->properties_stringpool_str60, UC_PROPERTY_INDEX_SENTENCE_TERMINAL }, { -1, 0 }, { (int)(size_t)&((struct properties_stringpool_t *)0)->properties_stringpool_str62, UC_PROPERTY_INDEX_IDS_UNARY_OPERATOR }, { -1, 0 },
  { -1, 0 }, { (int)(size_t)&((struct properties_stringpool_t *)0)->properties_stringpool_str65, UC_PROPERTY_INDEX_LEFT_OF_PAIR }, { -1, 0 }, { -1, 0 }, { (int)(size_t)&((struct properties_stringpool_t *)0)->properties_stringpool_str68, UC_PROPERTY_INDEX_LINE_SEPARATOR }, { (int)(size_t)&((struct properties_stringpool_t *)0)->properties_stringpool_str69, UC_PROPERTY_INDEX_IDS_UNARY_OPERATOR }, { (int)(size_t)&((struct properties_stringpool_t *)0)->properties_stringpool_str70, UC_PROPERTY_INDEX_UNIFIED_IDEOGRAPH }, { -1, 0 },
  { -1, 0 }, { (int)(size_t)&((struct properties_stringpool_t *)0)->properties_stringpool_str73, UC_PROPERTY_INDEX_BIDI_CONTROL }, { -1, 0 }, { -1, 0 }, { (int)(size_t)&((struct properties_stringpool_t *)0)->properties_stringpool_str76, UC_PROPERTY_INDEX_OTHER_UPPERCASE }, { -1, 0 }, { (int)(size_t)&((struct properties_stringpool_t *)0)->properties_stringpool_str78, UC_PROPERTY_INDEX_BIDI_WHITESPACE }, { (int)(size_t)&((struct properties_stringpool_t *)0)->properties_stringpool_str79, UC_PROPERTY_INDEX_IDS_BINARY_OPERATOR },
  { (int)(size_t)&((struct properties_stringpool_t *)0)->properties_stringpool_str80, UC_PROPERTY_INDEX_IDS_BINARY_OPERATOR }, { (int)(size_t)&((struct properties_stringpool_t *)0)->properties_stringpool_str81, UC_PROPERTY_INDEX_BIDI_EUROPEAN_DIGIT }, { (int)(size_t)&((struct properties_stringpool_t *)0)->properties_stringpool_str82, UC_PROPERTY_INDEX_OTHER_ALPHABETIC }, { (int)(size_t)&((struct properties_stringpool_t *)0)->properties_stringpool_str83, UC_PROPERTY_INDEX_ALPHABETIC }, { (int)(size_t)&((struct properties_stringpool_t *)0)->properties_stringpool_str84, UC_PROPERTY_INDEX_BIDI_OTHER_NEUTRAL }, { (int)(size_t)&((struct properties_stringpool_t *)0)->properties_stringpool_str85, UC_PROPERTY_INDEX_ID_CONTINUE }, { (int)(size_t)&((struct properties_stringpool_t *)0)->properties_stringpool_str86, UC_PROPERTY_INDEX_VARIATION_SELECTOR }, { -1, 0 },
  { (int)(size_t)&((struct properties_stringpool_t *)0)->properties_stringpool_str88, UC_PROPERTY_INDEX_BIDI_EMBEDDING_OR_OVERRIDE }, { (int)(size_t)&((struct properties_stringpool_t *)0)->properties_stringpool_str89, UC_PROPERTY_INDEX_IDS_TRINARY_OPERATOR }, { -1, 0 }, { (int)(size_t)&((struct properties_stringpool_t *)0)->properties_stringpool_str91, UC_PROPERTY_INDEX_ASCII_HEX_DIGIT }, { -1, 0 }, { (int)(size_t)&((struct properties_stringpool_t *)0)->properties_stringpool_str93, UC_PROPERTY_INDEX_DEFAULT_IGNORABLE_CODE_POINT }, { (int)(size_t)&((struct properties_stringpool_t *)0)->properties_stringpool_str94, UC_PROPERTY_INDEX_CASE_IGNORABLE }, { (int)(size_t)&((struct properties_stringpool_t *)0)->properties_stringpool_str95, UC_PROPERTY_INDEX_ID_CONTINUE },
  { (int)(size_t)&((struct properties_stringpool_t *)0)->properties_stringpool_str96, UC_PROPERTY_INDEX_OTHER_ID_CONTINUE }, { (int)(size_t)&((struct properties_stringpool_t *)0)->properties_stringpool_str97, UC_PROPERTY_INDEX_ID_COMPAT_MATH_CONTINUE }, { (int)(size_t)&((struct properties_stringpool_t *)0)->properties_stringpool_str98, UC_PROPERTY_INDEX_NOT_A_CHARACTER }, { -1, 0 }, { (int)(size_t)&((struct properties_stringpool_t *)0)->properties_stringpool_str100, UC_PROPERTY_INDEX_IDS_UNARY_OPERATOR }, { (int)(size_t)&((struct properties_stringpool_t *)0)->properties_stringpool_str101, UC_PROPERTY_INDEX_BIDI_EUR_NUM_TERMINATOR }, { -1, 0 }, { (int)(size_t)&((struct properties_stringpool_t *)0)->properties_stringpool_str103, UC_PROPERTY_INDEX_DEPRECATED },
  { (int)(size_t)&((struct properties_stringpool_t *)0)->properties_stringpool_str104, UC_PROPERTY_INDEX_JOIN_CONTROL }, { (int)(size_t)&((struct properties_stringpool_t *)0)->properties_stringpool_str105, UC_PROPERTY_INDEX_DIACRITIC }, { (int)(size_t)&((struct properties_stringpool_t *)0)->properties_stringpool_str106, UC_PROPERTY_INDEX_ID_COMPAT_MATH_CONTINUE }, { -1, 0 }, { (int)(size_t)&((struct properties_stringpool_t *)0)->properties_stringpool_str108, UC_PROPERTY_INDEX_COMPOSITE }, { -1, 0 }, { -1, 0 }, { (int)(size_t)&((struct properties_stringpool_t *)0)->properties_stringpool_str111, UC_PROPERTY_INDEX_TERMINAL_PUNCTUATION },
  { -1, 0 }, { (int)(size_t)&((struct properties_stringpool_t *)0)->properties_stringpool_str113, UC_PROPERTY_INDEX_BIDI_ARABIC_DIGIT }, { (int)(size_t)&((struct properties_stringpool_t *)0)->properties_stringpool_str114, UC_PROPERTY_INDEX_VARIATION_SELECTOR }, { -1, 0 }, { (int)(size_t)&((struct properties_stringpool_t *)0)->properties_stringpool_str116, UC_PROPERTY_INDEX_DECIMAL_DIGIT }, { -1, 0 }, { (int)(size_t)&((struct properties_stringpool_t *)0)->properties_stringpool_str118, UC_PROPERTY_INDEX_SENTENCE_TERMINAL }, { (int)(size_t)&((struct properties_stringpool_t *)0)->properties_stringpool_str119, UC_PROPERTY_INDEX_LEFT_OF_PAIR },
  { (int)(size_t)&((struct properties_stringpool_t *)0)->properties_stringpool_str120, UC_PROPERTY_INDEX_BIDI_ARABIC_DIGIT }, { -1, 0 }, { -1, 0 }, { (int)(size_t)&((struct properties_stringpool_t *)0)->properties_stringpool_str123, UC_PROPERTY_INDEX_BIDI_EUR_NUM_SEPARATOR }, { (int)(size_t)&((struct properties_stringpool_t *)0)->properties_stringpool_str124, UC_PROPERTY_INDEX_OTHER_ALPHABETIC }, { (int)(size_t)&((struct properties_stringpool_t *)0)->properties_stringpool_str125, UC_PROPERTY_INDEX_OTHER_UPPERCASE }, { (int)(size_t)&((struct properties_stringpool_t *)0)->properties_stringpool_str126, UC_PROPERTY_INDEX_SPACE }, { -1, 0 },
  { -1, 0 }, { (int)(size_t)&((struct properties_stringpool_t *)0)->properties_stringpool_str129, UC_PROPERTY_INDEX_CASED }, { (int)(size_t)&((struct properties_stringpool_t *)0)->properties_stringpool_str130, UC_PROPERTY_INDEX_BIDI_CONTROL }, { -1, 0 }, { -1, 0 }, { -1, 0 }, { (int)(size_t)&((struct properties_stringpool_t *)0)->properties_stringpool_str134, UC_PROPERTY_INDEX_LINE_SEPARATOR }, { -1, 0 },
  { -1, 0 }, { (int)(size_t)&((struct properties_stringpool_t *)0)->properties_stringpool_str137, UC_PROPERTY_INDEX_OTHER_GRAPHEME_EXTEND }, { (int)(size_t)&((struct properties_stringpool_t *)0)->properties_stringpool_str138, UC_PROPERTY_INDEX_BIDI_CONTROL }, { (int)(size_t)&((struct properties_stringpool_t *)0)->properties_stringpool_str139, UC_PROPERTY_INDEX_BIDI_CONTROL }, { -1, 0 }, { (int)(size_t)&((struct properties_stringpool_t *)0)->properties_stringpool_str141, UC_PROPERTY_INDEX_CASE_IGNORABLE }, { (int)(size_t)&((struct properties_stringpool_t *)0)->properties_stringpool_str142, UC_PROPERTY_INDEX_HEX_DIGIT }, { (int)(size_t)&((struct properties_stringpool_t *)0)->properties_stringpool_str143, UC_PROPERTY_INDEX_ALPHABETIC },
  { (int)(size_t)&((struct properties_stringpool_t *)0)->properties_stringpool_str144, UC_PROPERTY_INDEX_HEX_DIGIT }, { (int)(size_t)&((struct properties_stringpool_t *)0)->properties_stringpool_str145, UC_PROPERTY_INDEX_OTHER_MATH }, { -1, 0 }, { (int)(size_t)&((struct properties_stringpool_t *)0)->properties_stringpool_str147, UC_PROPERTY_INDEX_OTHER_UPPERCASE }, { (int)(size_t)&((struct properties_stringpool_t *)0)->properties_stringpool_str148, UC_PROPERTY_INDEX_OTHER_DEFAULT_IGNORABLE_CODE_POINT }, { (int)(size_t)&((struct properties_stringpool_t *)0)->properties_stringpool_str149, UC_PROPERTY_INDEX_ZERO_WIDTH }, { -1, 0 }, { (int)(size_t)&((struct properties_stringpool_t *)0)->properties_stringpool_str151, UC_PROPERTY_INDEX_ZERO_WIDTH },
  { -1, 0 }, { -1, 0 }, { (int)(size_t)&((struct properties_stringpool_t *)0)->properties_stringpool_str154, UC_PROPERTY_INDEX_FORMAT_CONTROL }, { (int)(size_t)&((struct properties_stringpool_t *)0)->properties_stringpool_str155, UC_PROPERTY_INDEX_OTHER_LOWERCASE }, { (int)(size_t)&((struct properties_stringpool_t *)0)->properties_stringpool_str156, UC_PROPERTY_INDEX_BIDI_WHITESPACE }, { (int)(size_t)&((struct properties_stringpool_t *)0)->properties_stringpool_str157, UC_PROPERTY_INDEX_WHITE_SPACE }, { (int)(size_t)&((struct properties_stringpool_t *)0)->properties_stringpool_str158, UC_PROPERTY_INDEX_PATTERN_WHITE_SPACE }, { (int)(size_t)&((struct properties_stringpool_t *)0)->properties_stringpool_str159, UC_PROPERTY_INDEX_PATTERN_WHITE_SPACE },
  { (int)(size_t)&((struct properties_stringpool_t *)0)->properties_stringpool_str160, UC_PROPERTY_INDEX_TERMINAL_PUNCTUATION }, { (int)(size_t)&((struct properties_stringpool_t *)0)->properties_stringpool_str161, UC_PROPERTY_INDEX_JOIN_CONTROL }, { (int)(size_t)&((struct properties_stringpool_t *)0)->properties_stringpool_str162, UC_PROPERTY_INDEX_DASH }, { (int)(size_t)&((struct properties_stringpool_t *)0)->properties_stringpool_str163, UC_PROPERTY_INDEX_UPPERCASE }, { -1, 0 }, { -1, 0 }, { -1, 0 }, { -1, 0 },
  { -1, 0 }, { (int)(size_t)&((struct properties_stringpool_t *)0)->properties_stringpool_str169, UC_PROPERTY_INDEX_JOIN_CONTROL }, { (int)(size_t)&((struct properties_stringpool_t *)0)->properties_stringpool_str170, UC_PROPERTY_INDEX_JOIN_CONTROL }, { (int)(size_t)&((struct properties_stringpool_t *)0)->properties_stringpool_str171, UC_PROPERTY_INDEX_OTHER_ID_CONTINUE }, { (int)(size_t)&((struct properties_stringpool_t *)0)->properties_stringpool_str172, UC_PROPERTY_INDEX_PRIVATE_USE }, { (int)(size_t)&((struct properties_stringpool_t *)0)->properties_stringpool_str173, UC_PROPERTY_INDEX_EXTENDER }, { -1, 0 }, { (int)(size_t)&((struct properties_stringpool_t *)0)->properties_stringpool_str175, UC_PROPERTY_INDEX_OTHER_MATH },
  { (int)(size_t)&((struct properties_stringpool_t *)0)->properties_stringpool_str176, UC_PROPERTY_INDEX_BIDI_EUROPEAN_DIGIT }, { (int)(size_t)&((struct properties_stringpool_t *)0)->properties_stringpool_str177, UC_PROPERTY_INDEX_BIDI_BOUNDARY_NEUTRAL }, { (int)(size_t)&((struct properties_stringpool_t *)0)->properties_stringpool_str178, UC_PROPERTY_INDEX_BIDI_BLOCK_SEPARATOR }, { (int)(size_t)&((struct properties_stringpool_t *)0)->properties_stringpool_str179, UC_PROPERTY_INDEX_TERMINAL_PUNCTUATION }, { (int)(size_t)&((struct properties_stringpool_t *)0)->properties_stringpool_str180, UC_PROPERTY_INDEX_BIDI_EUR_NUM_SEPARATOR }, { (int)(size_t)&((struct properties_stringpool_t *)0)->properties_stringpool_str181, UC_PROPERTY_INDEX_BIDI_BLOCK_SEPARATOR }, { (int)(size_t)&((struct properties_stringpool_t *)0)->properties_stringpool_str182, UC_PROPERTY_INDEX_XID_CONTINUE }, { (int)(size_t)&((struct properties_stringpool_t *)0)->properties_stringpool_str183, UC_PROPERTY_INDEX_BIDI_PDF },
  { (int)(size_t)&((struct properties_stringpool_t *)0)->properties_stringpool_str184, UC_PROPERTY_INDEX_VARIATION_SELECTOR }, { (int)(size_t)&((struct properties_stringpool_t *)0)->properties_stringpool_str185, UC_PROPERTY_INDEX_XID_START }, { (int)(size_t)&((struct properties_stringpool_t *)0)->properties_stringpool_str186, UC_PROPERTY_INDEX_XID_CONTINUE }, { (int)(size_t)&((struct properties_stringpool_t *)0)->properties_stringpool_str187, UC_PROPERTY_INDEX_UPPERCASE }, { (int)(size_t)&((struct properties_stringpool_t *)0)->properties_stringpool_str188, UC_PROPERTY_INDEX_XID_START }, { (int)(size_t)&((struct properties_stringpool_t *)0)->properties_stringpool_str189, UC_PROPERTY_INDEX_EXTENDER }, { (int)(size_t)&((struct properties_stringpool_t *)0)->properties_stringpool_str190, UC_PROPERTY_INDEX_QUOTATION_MARK }, { -1, 0 },
  { (int)(size_t)&((struct properties_stringpool_t *)0)->properties_stringpool_str192, UC_PROPERTY_INDEX_XID_START }, { -1, 0 }, { -1, 0 }, { (int)(size_t)&((struct properties_stringpool_t *)0)->properties_stringpool_str195, UC_PROPERTY_INDEX_IDEOGRAPHIC }, { (int)(size_t)&((struct properties_stringpool_t *)0)->properties_stringpool_str196, UC_PROPERTY_INDEX_BIDI_LEFT_TO_RIGHT }, { (int)(size_t)&((struct properties_stringpool_t *)0)->properties_stringpool_str197, UC_PROPERTY_INDEX_PATTERN_SYNTAX }, { (int)(size_t)&((struct properties_stringpool_t *)0)->properties_stringpool_str198, UC_PROPERTY_INDEX_PATTERN_SYNTAX }, { (int)(size_t)&((struct properties_stringpool_t *)0)->properties_stringpool_str199, UC_PROPERTY_INDEX_IDS_TRINARY_OPERATOR },
  { -1, 0 }, { -1, 0 }, { -1, 0 }, { -1, 0 }, { (int)(size_t)&((struct properties_stringpool_t *)0)->properties_stringpool_str204, UC_PROPERTY_INDEX_PRIVATE_USE }, { (int)(size_t)&((struct properties_stringpool_t *)0)->properties_stringpool_str205, UC_PROPERTY_INDEX_CASE_IGNORABLE }, { (int)(size_t)&((struct properties_stringpool_t *)0)->properties_stringpool_str206, UC_PROPERTY_INDEX_OTHER_ALPHABETIC }, { -1, 0 },
  { -1, 0 }, { (int)(size_t)&((struct properties_stringpool_t *)0)->properties_stringpool_str209, UC_PROPERTY_INDEX_BIDI_ARABIC_RIGHT_TO_LEFT }, { (int)(size_t)&((struct properties_stringpool_t *)0)->properties_stringpool_str210, UC_PROPERTY_INDEX_BIDI_HEBREW_RIGHT_TO_LEFT }, { (int)(size_t)&((struct properties_stringpool_t *)0)->properties_stringpool_str211, UC_PROPERTY_INDEX_NUMERIC }, { -1, 0 }, { (int)(size_t)&((struct properties_stringpool_t *)0)->properties_stringpool_str213, UC_PROPERTY_INDEX_NOT_A_CHARACTER }, { (int)(size_t)&((struct properties_stringpool_t *)0)->properties_stringpool_str214, UC_PROPERTY_INDEX_NON_BREAK }, { (int)(size_t)&((struct properties_stringpool_t *)0)->properties_stringpool_str215, UC_PROPERTY_INDEX_CHANGES_WHEN_LOWERCASED },
  { (int)(size_t)&((struct properties_stringpool_t *)0)->properties_stringpool_str216, UC_PROPERTY_INDEX_CHANGES_WHEN_TITLECASED }, { (int)(size_t)&((struct properties_stringpool_t *)0)->properties_stringpool_str217, UC_PROPERTY_INDEX_BIDI_LEFT_TO_RIGHT }, { (int)(size_t)&((struct properties_stringpool_t *)0)->properties_stringpool_str218, UC_PROPERTY_INDEX_BIDI_HEBREW_RIGHT_TO_LEFT }, { (int)(size_t)&((struct properties_stringpool_t *)0)->properties_stringpool_str219, UC_PROPERTY_INDEX_OTHER_GRAPHEME_EXTEND }, { (int)(size_t)&((struct properties_stringpool_t *)0)->properties_stringpool_str220, UC_PROPERTY_INDEX_OTHER_GRAPHEME_EXTEND }, { (int)(size_t)&((struct properties_stringpool_t *)0)->properties_stringpool_str221, UC_PROPERTY_INDEX_GRAPHEME_BASE }, { (int)(size_t)&((struct properties_stringpool_t *)0)->properties_stringpool_str222, UC_PROPERTY_INDEX_GRAPHEME_BASE }, { (int)(size_t)&((struct properties_stringpool_t *)0)->properties_stringpool_str223, UC_PROPERTY_INDEX_GRAPHEME_EXTEND },
  { (int)(size_t)&((struct properties_stringpool_t *)0)->properties_stringpool_str224, UC_PROPERTY_INDEX_GRAPHEME_EXTEND }, { (int)(size_t)&((struct properties_stringpool_t *)0)->properties_stringpool_str225, UC_PROPERTY_INDEX_ID_COMPAT_MATH_START }, { (int)(size_t)&((struct properties_stringpool_t *)0)->properties_stringpool_str226, UC_PROPERTY_INDEX_CURRENCY_SYMBOL }, { (int)(size_t)&((struct properties_stringpool_t *)0)->properties_stringpool_str227, UC_PROPERTY_INDEX_CURRENCY_SYMBOL }, { (int)(size_t)&((struct properties_stringpool_t *)0)->properties_stringpool_str228, UC_PROPERTY_INDEX_BIDI_BOUNDARY_NEUTRAL }, { -1, 0 }, { (int)(size_t)&((struct properties_stringpool_t *)0)->properties_stringpool_str230, UC_PROPERTY_INDEX_PUNCTUATION }, { (int)(size_t)&((struct properties_stringpool_t *)0)->properties_stringpool_str231, UC_PROPERTY_INDEX_GRAPHEME_BASE },
  { (int)(size_t)&((struct properties_stringpool_t *)0)->properties_stringpool_str232, UC_PROPERTY_INDEX_GRAPHEME_BASE }, { -1, 0 }, { -1, 0 }, { -1, 0 }, { -1, 0 }, { (int)(size_t)&((struct properties_stringpool_t *)0)->properties_stringpool_str237, UC_PROPERTY_INDEX_GRAPHEME_EXTEND }, { -1, 0 }, { -1, 0 },
  { (int)(size_t)&((struct properties_stringpool_t *)0)->properties_stringpool_str240, UC_PROPERTY_INDEX_ASCII_HEX_DIGIT }, { (int)(size_t)&((struct properties_stringpool_t *)0)->properties_stringpool_str241, UC_PROPERTY_INDEX_FORMAT_CONTROL }, { (int)(size_t)&((struct properties_stringpool_t *)0)->properties_stringpool_str242, UC_PROPERTY_INDEX_IGNORABLE_CONTROL }, { (int)(size_t)&((struct properties_stringpool_t *)0)->properties_stringpool_str243, UC_PROPERTY_INDEX_IGNORABLE_CONTROL }, { -1, 0 }, { -1, 0 }, { (int)(size_t)&((struct properties_stringpool_t *)0)->properties_stringpool_str246, UC_PROPERTY_INDEX_BIDI_ARABIC_RIGHT_TO_LEFT }, { (int)(size_t)&((struct properties_stringpool_t *)0)->properties_stringpool_str247, UC_PROPERTY_INDEX_HYPHEN },
  { (int)(size_t)&((struct properties_stringpool_t *)0)->properties_stringpool_str248, UC_PROPERTY_INDEX_UNASSIGNED_CODE_VALUE }, { -1, 0 }, { -1, 0 }, { (int)(size_t)&((struct properties_stringpool_t *)0)->properties_stringpool_str251, UC_PROPERTY_INDEX_XID_CONTINUE }, { (int)(size_t)&((struct properties_stringpool_t *)0)->properties_stringpool_str252, UC_PROPERTY_INDEX_ID_COMPAT_MATH_CONTINUE }, { -1, 0 }, { (int)(size_t)&((struct properties_stringpool_t *)0)->properties_stringpool_str254, UC_PROPERTY_INDEX_BIDI_OTHER_NEUTRAL }, { (int)(size_t)&((struct properties_stringpool_t *)0)->properties_stringpool_str255, UC_PROPERTY_INDEX_DEFAULT_IGNORABLE_CODE_POINT },
  { -1, 0 }, { -1, 0 }, { -1, 0 }, { -1, 0 }, { -1, 0 }, { -1, 0 }, { -1, 0 }, { -1, 0 },
  { (int)(size_t)&((struct properties_stringpool_t *)0)->properties_stringpool_str264, UC_PROPERTY_INDEX_LOGICAL_ORDER_EXCEPTION }, { (int)(size_t)&((struct properties_stringpool_t *)0)->properties_stringpool_str265, UC_PROPERTY_INDEX_PARAGRAPH_SEPARATOR }, { (int)(size_t)&((struct properties_stringpool_t *)0)->properties_stringpool_str266, UC_PROPERTY_INDEX_CHANGES_WHEN_UPPERCASED }, { (int)(size_t)&((struct properties_stringpool_t *)0)->properties_stringpool_str267, UC_PROPERTY_INDEX_UNASSIGNED_CODE_VALUE }, { -1, 0 }, { -1, 0 }, { -1, 0 }, { -1, 0 },
  { (int)(size_t)&((struct properties_stringpool_t *)0)->properties_stringpool_str272, UC_PROPERTY_INDEX_PAIRED_PUNCTUATION }, { -1, 0 }, { -1, 0 }, { -1, 0 }, { (int)(size_t)&((struct properties_stringpool_t *)0)->properties_stringpool_str276, UC_PROPERTY_INDEX_LOGICAL_ORDER_EXCEPTION }, { -1, 0 }, { -1, 0 }, { (int)(size_t)&((struct properties_stringpool_t *)0)->properties_stringpool_str279, UC_PROPERTY_INDEX_NON_BREAK },
  { -1, 0 }, { (int)(size_t)&((struct properties_stringpool_t *)0)->properties_stringpool_str281, UC_PROPERTY_INDEX_BIDI_COMMON_SEPARATOR }, { -1, 0 }, { (int)(size_t)&((struct properties_stringpool_t *)0)->properties_stringpool_str283, UC_PROPERTY_INDEX_BIDI_COMMON_SEPARATOR }, { (int)(size_t)&((struct properties_stringpool_t *)0)->properties_stringpool_str284, UC_PROPERTY_INDEX_HEX_DIGIT }, { (int)(size_t)&((struct properties_stringpool_t *)0)->properties_stringpool_str285, UC_PROPERTY_INDEX_QUOTATION_MARK }, { -1, 0 }, { -1, 0 },
  { (int)(size_t)&((struct properties_stringpool_t *)0)->properties_stringpool_str288, UC_PROPERTY_INDEX_PARAGRAPH_SEPARATOR }, { -1, 0 }, { (int)(size_t)&((struct properties_stringpool_t *)0)->properties_stringpool_str290, UC_PROPERTY_INDEX_WHITE_SPACE }, { (int)(size_t)&((struct properties_stringpool_t *)0)->properties_stringpool_str291, UC_PROPERTY_INDEX_OTHER_MATH }, { -1, 0 }, { (int)(size_t)&((struct properties_stringpool_t *)0)->properties_stringpool_str293, UC_PROPERTY_INDEX_QUOTATION_MARK }, { (int)(size_t)&((struct properties_stringpool_t *)0)->properties_stringpool_str294, UC_PROPERTY_INDEX_UNIFIED_IDEOGRAPH }, { -1, 0 },
  { -1, 0 }, { (int)(size_t)&((struct properties_stringpool_t *)0)->properties_stringpool_str297, UC_PROPERTY_INDEX_GRAPHEME_EXTEND }, { -1, 0 }, { -1, 0 }, { -1, 0 }, { -1, 0 }, { -1, 0 }, { -1, 0 },
  { -1, 0 }, { (int)(size_t)&((struct properties_stringpool_t *)0)->properties_stringpool_str305, UC_PROPERTY_INDEX_PREPENDED_CONCATENATION_MARK }, { -1, 0 }, { -1, 0 }, { -1, 0 }, { -1, 0 }, { -1, 0 }, { (int)(size_t)&((struct properties_stringpool_t *)0)->properties_stringpool_str311, UC_PROPERTY_INDEX_BIDI_PDF },
  { (int)(size_t)&((struct properties_stringpool_t *)0)->properties_stringpool_str312, UC_PROPERTY_INDEX_BIDI_EUR_NUM_TERMINATOR }, { -1, 0 }, { -1, 0 }, { -1, 0 }, { (int)(size_t)&((struct properties_stringpool_t *)0)->properties_stringpool_str316, UC_PROPERTY_INDEX_BIDI_SEGMENT_SEPARATOR }, { (int)(size_t)&((struct properties_stringpool_t *)0)->properties_stringpool_str317, UC_PROPERTY_INDEX_ASCII_HEX_DIGIT }, { -1, 0 }, { (int)(size_t)&((struct properties_stringpool_t *)0)->properties_stringpool_str319, UC_PROPERTY_INDEX_GRAPHEME_LINK },
  { (int)(size_t)&((struct properties_stringpool_t *)0)->properties_stringpool_str320, UC_PROPERTY_INDEX_GRAPHEME_LINK }, { -1, 0 }, { (int)(size_t)&((struct properties_stringpool_t *)0)->properties_stringpool_str322, UC_PROPERTY_INDEX_MATH }, { -1, 0 }, { -1, 0 }, { (int)(size_t)&((struct properties_stringpool_t *)0)->properties_stringpool_str325, UC_PROPERTY_INDEX_PATTERN_SYNTAX }, { -1, 0 }, { -1, 0 },
  { (int)(size_t)&((struct properties_stringpool_t *)0)->properties_stringpool_str328, UC_PROPERTY_INDEX_CHANGES_WHEN_TITLECASED }, { (int)(size_t)&((struct properties_stringpool_t *)0)->properties_stringpool_str329, UC_PROPERTY_INDEX_GRAPHEME_LINK }, { (int)(size_t)&((struct properties_stringpool_t *)0)->properties_stringpool_str330, UC_PROPERTY_INDEX_GRAPHEME_LINK }, { -1, 0 }, { (int)(size_t)&((struct properties_stringpool_t *)0)->properties_stringpool_str332, UC_PROPERTY_INDEX_CHANGES_WHEN_LOWERCASED }, { -1, 0 }, { -1, 0 }, { -1, 0 },
  { -1, 0 }, { (int)(size_t)&((struct properties_stringpool_t *)0)->properties_stringpool_str337, UC_PROPERTY_INDEX_CHANGES_WHEN_CASEFOLDED }, { -1, 0 }, { -1, 0 }, { -1, 0 }, { (int)(size_t)&((struct properties_stringpool_t *)0)->properties_stringpool_str341, UC_PROPERTY_INDEX_BIDI_SEGMENT_SEPARATOR }, { -1, 0 }, { -1, 0 },
  { -1, 0 }, { -1, 0 }, { -1, 0 }, { (int)(size_t)&((struct properties_stringpool_t *)0)->properties_stringpool_str347, UC_PROPERTY_INDEX_WHITE_SPACE }, { -1, 0 }, { -1, 0 }, { -1, 0 }, { -1, 0 },
  { (int)(size_t)&((struct properties_stringpool_t *)0)->properties_stringpool_str352, UC_PROPERTY_INDEX_UNIFIED_IDEOGRAPH }, { -1, 0 }, { -1, 0 }, { -1, 0 }, { -1, 0 }, { -1, 0 }, { -1, 0 }, { -1, 0 },
  { -1, 0 }, { -1, 0 }, { (int)(size_t)&((struct properties_stringpool_t *)0)->properties_stringpool_str362, UC_PROPERTY_INDEX_COMBINING }, { (int)(size_t)&((struct properties_stringpool_t *)0)->properties_stringpool_str363, UC_PROPERTY_INDEX_PATTERN_WHITE_SPACE }, { -1, 0 }, { -1, 0 }, { -1, 0 }, { -1, 0 },
  { -1, 0 }, { -1, 0 }, { -1, 0 }, { -1, 0 }, { -1, 0 }, { -1, 0 }, { (int)(size_t)&((struct properties_stringpool_t *)0)->properties_stringpool_str374, UC_PROPERTY_INDEX_CHANGES_WHEN_CASEMAPPED }, { -1, 0 },
  { -1, 0 }, { -1, 0 }, { -1, 0 }, { -1, 0 }, { (int)(size_t)&((struct properties_stringpool_t *)0)->properties_stringpool_str380, UC_PROPERTY_INDEX_CHANGES_WHEN_CASEFOLDED }, { -1, 0 }, { (int)(size_t)&((struct properties_stringpool_t *)0)->properties_stringpool_str382, UC_PROPERTY_INDEX_PREPENDED_CONCATENATION_MARK }, { (int)(size_t)&((struct properties_stringpool_t *)0)->properties_stringpool_str383, UC_PROPERTY_INDEX_CHANGES_WHEN_UPPERCASED },
  { -1, 0 }, { -1, 0 }, { -1, 0 }, { -1, 0 }, { -1, 0 }, { -1, 0 }, { -1, 0 }, { -1, 0 },
  { (int)(size_t)&((struct properties_stringpool_t *)0)->properties_stringpool_str392, UC_PROPERTY_INDEX_CHANGES_WHEN_TITLECASED }, { -1, 0 }, { -1, 0 }, { -1, 0 }, { -1, 0 }, { -1, 0 }, { -1, 0 }, { -1, 0 },
  { (int)(size_t)&((struct properties_stringpool_t *)0)->properties_stringpool_str400, UC_PROPERTY_INDEX_PAIRED_PUNCTUATION }, { -1, 0 }, { -1, 0 }, { (int)(size_t)&((struct properties_stringpool_t *)0)->properties_stringpool_str403, UC_PROPERTY_INDEX_BIDI_NON_SPACING_MARK }, { -1, 0 }, { -1, 0 }, { -1, 0 }, { -1, 0 },
  { -1, 0 }, { -1, 0 }, { -1, 0 }, { (int)(size_t)&((struct properties_stringpool_t *)0)->properties_stringpool_str411, UC_PROPERTY_INDEX_PATTERN_WHITE_SPACE }, { -1, 0 }, { (int)(size_t)&((struct properties_stringpool_t *)0)->properties_stringpool_str413, UC_PROPERTY_INDEX_OTHER_DEFAULT_IGNORABLE_CODE_POINT }, { (int)(size_t)&((struct properties_stringpool_t *)0)->properties_stringpool_str414, UC_PROPERTY_INDEX_BIDI_EMBEDDING_OR_OVERRIDE }, { -1, 0 },
  { -1, 0 }, { -1, 0 }, { -1, 0 }, { -1, 0 }, { -1, 0 }, { -1, 0 }, { -1, 0 }, { -1, 0 },
  { -1, 0 }, { -1, 0 }, { -1, 0 }, { -1, 0 }, { -1, 0 }, { -1, 0 }, { -1, 0 }, { -1, 0 },
  { -1, 0 }, { -1, 0 }, { -1, 0 }, { -1, 0 }, { -1, 0 }, { -1, 0 }, { -1, 0 }, { -1, 0 },
  { -1, 0 }, { -1, 0 }, { -1, 0 }, { -1, 0 }, { -1, 0 }, { -1, 0 }, { -1, 0 }, { -1, 0 },
  { -1, 0 }, { -1, 0 }, { -1, 0 }, { -1, 0 }, { -1, 0 }, { -1, 0 }, { -1, 0 }, { -1, 0 },
  { -1, 0 }, { -1, 0 }, { -1, 0 }, { -1, 0 }, { -1, 0 }, { -1, 0 }, { -1, 0 }, { -1, 0 },
  { -1, 0 }, { -1, 0 }, { (int)(size_t)&((struct properties_stringpool_t *)0)->properties_stringpool_str466, UC_PROPERTY_INDEX_CHANGES_WHEN_CASEMAPPED }, { -1, 0 }, { -1, 0 }, { -1, 0 }, { -1, 0 }, { -1, 0 },
  { -1, 0 }, { -1, 0 }, { -1, 0 }, { -1, 0 }, { -1, 0 }, { (int)(size_t)&((struct properties_stringpool_t *)0)->properties_stringpool_str477, UC_PROPERTY_INDEX_CHANGES_WHEN_UPPERCASED }, { -1, 0 }, { -1, 0 },
  { -1, 0 }, { -1, 0 }, { -1, 0 }, { -1, 0 }, { -1, 0 }, { -1, 0 }, { -1, 0 }, { -1, 0 },
  { -1, 0 }, { -1, 0 }, { -1, 0 }, { -1, 0 }, { -1, 0 }, { -1, 0 }, { -1, 0 }, { -1, 0 },
  { -1, 0 }, { -1, 0 }, { (int)(size_t)&((struct properties_stringpool_t *)0)->properties_stringpool_str498, UC_PROPERTY_INDEX_BIDI_NON_SPACING_MARK }, { -1, 0 }, { -1, 0 }, { -1, 0 }, { -1, 0 }, { -1, 0 },
  { -1, 0 }, { -1, 0 }, { -1, 0 }, { (int)(size_t)&((struct properties_stringpool_t *)0)->properties_stringpool_str507, UC_PROPERTY_INDEX_CHANGES_WHEN_LOWERCASED }, { (int)(size_t)&((struct properties_stringpool_t *)0)->properties_stringpool_str508, UC_PROPERTY_INDEX_MODIFIER_COMBINING_MARK }, { -1, 0 }, { -1, 0 }, { -1, 0 },
  { -1, 0 }, { -1, 0 }, { -1, 0 }, { -1, 0 }, { -1, 0 }, { -1, 0 }, { -1, 0 }, { -1, 0 },
  { -1, 0 }, { -1, 0 }, { -1, 0 }, { -1, 0 }, { -1, 0 }, { -1, 0 }, { -1, 0 }, { (int)(size_t)&((struct properties_stringpool_t *)0)->properties_stringpool_str527, UC_PROPERTY_INDEX_MODIFIER_COMBINING_MARK },
  { (int)(size_t)&((struct properties_stringpool_t *)0)->properties_stringpool_str528, UC_PROPERTY_INDEX_CHANGES_WHEN_CASEFOLDED }, { -1, 0 }, { -1, 0 }, { -1, 0 }, { -1, 0 }, { -1, 0 }, { -1, 0 }, { -1, 0 },
  { -1, 0 }, { -1, 0 }, { -1, 0 }, { -1, 0 }, { -1, 0 }, { -1, 0 }, { -1, 0 }, { -1, 0 },
  { -1, 0 }, { -1, 0 }, { -1, 0 }, { -1, 0 }, { (int)(size_t)&((struct properties_stringpool_t *)0)->properties_stringpool_str548, UC_PROPERTY_INDEX_PATTERN_SYNTAX }, { -1, 0 }, { -1, 0 }, { -1, 0 },
  { -1, 0 }, { -1, 0 }, { -1, 0 }, { -1, 0 }, { -1, 0 }, { -1, 0 }, { -1, 0 }, { -1, 0 },
  { -1, 0 }, { -1, 0 }, { -1, 0 }, { -1, 0 }, { -1, 0 }, { (int)(size_t)&((struct properties_stringpool_t *)0)->properties_stringpool_str565, UC_PROPERTY_INDEX_CHANGES_WHEN_CASEMAPPED }
};

c_fn static const struct named_property * uc_property_lookup(const char * str, size_t len) {
  if (len <= 34 && len >= 2) {
    unsigned int key = properties_hash(str, len);
    if (key <= 565) {
      int o = properties[key].name;
      if (o >= 0) {
        const char * s = o + ((const char *)&properties_stringpool_contents);
        if (*str == *s && !strcmp(str + 1, s + 1))
          return &properties[key];
      }
    }
  }
  return (struct named_property *)0;
}

c_global static const uc_property_t UC_PROPERTY_NONE = { ((void *)0) };

c_fn uc_property_t uc_property_byname(const char * property_name) {
  char buf[35];
  char * bp;
  {
    const char * cp;
    unsigned int count;
    for (cp = property_name, bp = buf, count = 34 + 1; ; cp++, bp++) {
      unsigned char c = (unsigned char)*cp;
      if (c >= 128)
        goto invalid;
      if (c >= 'A' && c <= 'Z')
        c += 'a' - 'A';
      else
        if (c == ' ' || c == '-')
          c = '_';
      *bp = c;
      if (c == '\x00')
        break;
      if (.-count == 0)
        goto invalid;
    }
  }
  const struct named_property * found = uc_property_lookup(buf, bp - buf);
  if (found != ((void *)0))
    switch (found->property_index) {
    case UC_PROPERTY_INDEX_WHITE_SPACE:
      return UC_PROPERTY_WHITE_SPACE;
    case UC_PROPERTY_INDEX_ALPHABETIC:
      return UC_PROPERTY_ALPHABETIC;
    case UC_PROPERTY_INDEX_OTHER_ALPHABETIC:
      return UC_PROPERTY_OTHER_ALPHABETIC;
    case UC_PROPERTY_INDEX_NOT_A_CHARACTER:
      return UC_PROPERTY_NOT_A_CHARACTER;
    case UC_PROPERTY_INDEX_DEFAULT_IGNORABLE_CODE_POINT:
      return UC_PROPERTY_DEFAULT_IGNORABLE_CODE_POINT;
    case UC_PROPERTY_INDEX_OTHER_DEFAULT_IGNORABLE_CODE_POINT:
      return UC_PROPERTY_OTHER_DEFAULT_IGNORABLE_CODE_POINT;
    case UC_PROPERTY_INDEX_DEPRECATED:
      return UC_PROPERTY_DEPRECATED;
    case UC_PROPERTY_INDEX_LOGICAL_ORDER_EXCEPTION:
      return UC_PROPERTY_LOGICAL_ORDER_EXCEPTION;
    case UC_PROPERTY_INDEX_VARIATION_SELECTOR:
      return UC_PROPERTY_VARIATION_SELECTOR;
    case UC_PROPERTY_INDEX_PRIVATE_USE:
      return UC_PROPERTY_PRIVATE_USE;
    case UC_PROPERTY_INDEX_UNASSIGNED_CODE_VALUE:
      return UC_PROPERTY_UNASSIGNED_CODE_VALUE;
    case UC_PROPERTY_INDEX_UPPERCASE:
      return UC_PROPERTY_UPPERCASE;
    case UC_PROPERTY_INDEX_OTHER_UPPERCASE:
      return UC_PROPERTY_OTHER_UPPERCASE;
    case UC_PROPERTY_INDEX_LOWERCASE:
      return UC_PROPERTY_LOWERCASE;
    case UC_PROPERTY_INDEX_OTHER_LOWERCASE:
      return UC_PROPERTY_OTHER_LOWERCASE;
    case UC_PROPERTY_INDEX_TITLECASE:
      return UC_PROPERTY_TITLECASE;
    case UC_PROPERTY_INDEX_CASED:
      return UC_PROPERTY_CASED;
    case UC_PROPERTY_INDEX_CASE_IGNORABLE:
      return UC_PROPERTY_CASE_IGNORABLE;
    case UC_PROPERTY_INDEX_CHANGES_WHEN_LOWERCASED:
      return UC_PROPERTY_CHANGES_WHEN_LOWERCASED;
    case UC_PROPERTY_INDEX_CHANGES_WHEN_UPPERCASED:
      return UC_PROPERTY_CHANGES_WHEN_UPPERCASED;
    case UC_PROPERTY_INDEX_CHANGES_WHEN_TITLECASED:
      return UC_PROPERTY_CHANGES_WHEN_TITLECASED;
    case UC_PROPERTY_INDEX_CHANGES_WHEN_CASEFOLDED:
      return UC_PROPERTY_CHANGES_WHEN_CASEFOLDED;
    case UC_PROPERTY_INDEX_CHANGES_WHEN_CASEMAPPED:
      return UC_PROPERTY_CHANGES_WHEN_CASEMAPPED;
    case UC_PROPERTY_INDEX_SOFT_DOTTED:
      return UC_PROPERTY_SOFT_DOTTED;
    case UC_PROPERTY_INDEX_ID_START:
      return UC_PROPERTY_ID_START;
    case UC_PROPERTY_INDEX_OTHER_ID_START:
      return UC_PROPERTY_OTHER_ID_START;
    case UC_PROPERTY_INDEX_ID_CONTINUE:
      return UC_PROPERTY_ID_CONTINUE;
    case UC_PROPERTY_INDEX_OTHER_ID_CONTINUE:
      return UC_PROPERTY_OTHER_ID_CONTINUE;
    case UC_PROPERTY_INDEX_XID_START:
      return UC_PROPERTY_XID_START;
    case UC_PROPERTY_INDEX_XID_CONTINUE:
      return UC_PROPERTY_XID_CONTINUE;
    case UC_PROPERTY_INDEX_ID_COMPAT_MATH_START:
      return UC_PROPERTY_ID_COMPAT_MATH_START;
    case UC_PROPERTY_INDEX_ID_COMPAT_MATH_CONTINUE:
      return UC_PROPERTY_ID_COMPAT_MATH_CONTINUE;
    case UC_PROPERTY_INDEX_PATTERN_WHITE_SPACE:
      return UC_PROPERTY_PATTERN_WHITE_SPACE;
    case UC_PROPERTY_INDEX_PATTERN_SYNTAX:
      return UC_PROPERTY_PATTERN_SYNTAX;
    case UC_PROPERTY_INDEX_JOIN_CONTROL:
      return UC_PROPERTY_JOIN_CONTROL;
    case UC_PROPERTY_INDEX_GRAPHEME_BASE:
      return UC_PROPERTY_GRAPHEME_BASE;
    case UC_PROPERTY_INDEX_GRAPHEME_EXTEND:
      return UC_PROPERTY_GRAPHEME_EXTEND;
    case UC_PROPERTY_INDEX_OTHER_GRAPHEME_EXTEND:
      return UC_PROPERTY_OTHER_GRAPHEME_EXTEND;
    case UC_PROPERTY_INDEX_GRAPHEME_LINK:
      return UC_PROPERTY_GRAPHEME_LINK;
    case UC_PROPERTY_INDEX_MODIFIER_COMBINING_MARK:
      return UC_PROPERTY_MODIFIER_COMBINING_MARK;
    case UC_PROPERTY_INDEX_BIDI_CONTROL:
      return UC_PROPERTY_BIDI_CONTROL;
    case UC_PROPERTY_INDEX_BIDI_LEFT_TO_RIGHT:
      return UC_PROPERTY_BIDI_LEFT_TO_RIGHT;
    case UC_PROPERTY_INDEX_BIDI_HEBREW_RIGHT_TO_LEFT:
      return UC_PROPERTY_BIDI_HEBREW_RIGHT_TO_LEFT;
    case UC_PROPERTY_INDEX_BIDI_ARABIC_RIGHT_TO_LEFT:
      return UC_PROPERTY_BIDI_ARABIC_RIGHT_TO_LEFT;
    case UC_PROPERTY_INDEX_BIDI_EUROPEAN_DIGIT:
      return UC_PROPERTY_BIDI_EUROPEAN_DIGIT;
    case UC_PROPERTY_INDEX_BIDI_EUR_NUM_SEPARATOR:
      return UC_PROPERTY_BIDI_EUR_NUM_SEPARATOR;
    case UC_PROPERTY_INDEX_BIDI_EUR_NUM_TERMINATOR:
      return UC_PROPERTY_BIDI_EUR_NUM_TERMINATOR;
    case UC_PROPERTY_INDEX_BIDI_ARABIC_DIGIT:
      return UC_PROPERTY_BIDI_ARABIC_DIGIT;
    case UC_PROPERTY_INDEX_BIDI_COMMON_SEPARATOR:
      return UC_PROPERTY_BIDI_COMMON_SEPARATOR;
    case UC_PROPERTY_INDEX_BIDI_BLOCK_SEPARATOR:
      return UC_PROPERTY_BIDI_BLOCK_SEPARATOR;
    case UC_PROPERTY_INDEX_BIDI_SEGMENT_SEPARATOR:
      return UC_PROPERTY_BIDI_SEGMENT_SEPARATOR;
    case UC_PROPERTY_INDEX_BIDI_WHITESPACE:
      return UC_PROPERTY_BIDI_WHITESPACE;
    case UC_PROPERTY_INDEX_BIDI_NON_SPACING_MARK:
      return UC_PROPERTY_BIDI_NON_SPACING_MARK;
    case UC_PROPERTY_INDEX_BIDI_BOUNDARY_NEUTRAL:
      return UC_PROPERTY_BIDI_BOUNDARY_NEUTRAL;
    case UC_PROPERTY_INDEX_BIDI_PDF:
      return UC_PROPERTY_BIDI_PDF;
    case UC_PROPERTY_INDEX_BIDI_EMBEDDING_OR_OVERRIDE:
      return UC_PROPERTY_BIDI_EMBEDDING_OR_OVERRIDE;
    case UC_PROPERTY_INDEX_BIDI_OTHER_NEUTRAL:
      return UC_PROPERTY_BIDI_OTHER_NEUTRAL;
    case UC_PROPERTY_INDEX_HEX_DIGIT:
      return UC_PROPERTY_HEX_DIGIT;
    case UC_PROPERTY_INDEX_ASCII_HEX_DIGIT:
      return UC_PROPERTY_ASCII_HEX_DIGIT;
    case UC_PROPERTY_INDEX_IDEOGRAPHIC:
      return UC_PROPERTY_IDEOGRAPHIC;
    case UC_PROPERTY_INDEX_UNIFIED_IDEOGRAPH:
      return UC_PROPERTY_UNIFIED_IDEOGRAPH;
    case UC_PROPERTY_INDEX_RADICAL:
      return UC_PROPERTY_RADICAL;
    case UC_PROPERTY_INDEX_IDS_UNARY_OPERATOR:
      return UC_PROPERTY_IDS_UNARY_OPERATOR;
    case UC_PROPERTY_INDEX_IDS_BINARY_OPERATOR:
      return UC_PROPERTY_IDS_BINARY_OPERATOR;
    case UC_PROPERTY_INDEX_IDS_TRINARY_OPERATOR:
      return UC_PROPERTY_IDS_TRINARY_OPERATOR;
    case UC_PROPERTY_INDEX_ZERO_WIDTH:
      return UC_PROPERTY_ZERO_WIDTH;
    case UC_PROPERTY_INDEX_SPACE:
      return UC_PROPERTY_SPACE;
    case UC_PROPERTY_INDEX_NON_BREAK:
      return UC_PROPERTY_NON_BREAK;
    case UC_PROPERTY_INDEX_ISO_CONTROL:
      return UC_PROPERTY_ISO_CONTROL;
    case UC_PROPERTY_INDEX_FORMAT_CONTROL:
      return UC_PROPERTY_FORMAT_CONTROL;
    case UC_PROPERTY_INDEX_PREPENDED_CONCATENATION_MARK:
      return UC_PROPERTY_PREPENDED_CONCATENATION_MARK;
    case UC_PROPERTY_INDEX_DASH:
      return UC_PROPERTY_DASH;
    case UC_PROPERTY_INDEX_HYPHEN:
      return UC_PROPERTY_HYPHEN;
    case UC_PROPERTY_INDEX_PUNCTUATION:
      return UC_PROPERTY_PUNCTUATION;
    case UC_PROPERTY_INDEX_LINE_SEPARATOR:
      return UC_PROPERTY_LINE_SEPARATOR;
    case UC_PROPERTY_INDEX_PARAGRAPH_SEPARATOR:
      return UC_PROPERTY_PARAGRAPH_SEPARATOR;
    case UC_PROPERTY_INDEX_QUOTATION_MARK:
      return UC_PROPERTY_QUOTATION_MARK;
    case UC_PROPERTY_INDEX_SENTENCE_TERMINAL:
      return UC_PROPERTY_SENTENCE_TERMINAL;
    case UC_PROPERTY_INDEX_TERMINAL_PUNCTUATION:
      return UC_PROPERTY_TERMINAL_PUNCTUATION;
    case UC_PROPERTY_INDEX_CURRENCY_SYMBOL:
      return UC_PROPERTY_CURRENCY_SYMBOL;
    case UC_PROPERTY_INDEX_MATH:
      return UC_PROPERTY_MATH;
    case UC_PROPERTY_INDEX_OTHER_MATH:
      return UC_PROPERTY_OTHER_MATH;
    case UC_PROPERTY_INDEX_PAIRED_PUNCTUATION:
      return UC_PROPERTY_PAIRED_PUNCTUATION;
    case UC_PROPERTY_INDEX_LEFT_OF_PAIR:
      return UC_PROPERTY_LEFT_OF_PAIR;
    case UC_PROPERTY_INDEX_COMBINING:
      return UC_PROPERTY_COMBINING;
    case UC_PROPERTY_INDEX_COMPOSITE:
      return UC_PROPERTY_COMPOSITE;
    case UC_PROPERTY_INDEX_DECIMAL_DIGIT:
      return UC_PROPERTY_DECIMAL_DIGIT;
    case UC_PROPERTY_INDEX_NUMERIC:
      return UC_PROPERTY_NUMERIC;
    case UC_PROPERTY_INDEX_DIACRITIC:
      return UC_PROPERTY_DIACRITIC;
    case UC_PROPERTY_INDEX_EXTENDER:
      return UC_PROPERTY_EXTENDER;
    case UC_PROPERTY_INDEX_IGNORABLE_CONTROL:
      return UC_PROPERTY_IGNORABLE_CONTROL;
    default:
      abort();
    }
  invalid:
  return UC_PROPERTY_NONE;
}

c_tu_end sourceTU

end Libunistring.LibUnictype.PrByname
