#ifndef _LOCALE_IMPL_H
#define _LOCALE_IMPL_H

#include <locale.h>
#include <stdlib.h>
#include "libc.h"

#define LOCALE_NAME_MAX 23

struct __locale_map {
	const void *map;
	size_t map_size;
	char name[LOCALE_NAME_MAX + 1];
	const struct __locale_map *next;
};

extern hidden const struct __locale_map __c_dot_utf8;
extern hidden const struct __locale_struct __c_locale;
extern hidden const struct __locale_struct __c_dot_utf8_locale;

#define C_LOCALE ((locale_t)&__c_locale)
#define UTF8_LOCALE ((locale_t)&__c_dot_utf8_locale)

#define CURRENT_LOCALE C_LOCALE
#define CURRENT_UTF8 0

#undef MB_CUR_MAX
#define MB_CUR_MAX 1

#define LCTRANS(msg, lc, loc) ((void)(lc), (void)(loc), (msg))
#define LCTRANS_CUR(msg) (msg)

hidden char *__nl_langinfo_l(int, locale_t);

#endif
