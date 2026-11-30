/*
 * libpsl, pinned commit 88331dae: is_ip6() does not bound the number of groups after "::" in
 * the eighth position. Reached here through the public API only
 * (psl_is_cookie_domain_acceptable -> isip -> is_ip6). Fixed by patches/libpsl.patch.
 *
 *   ./repro            a 26-byte host name: prints 0 on the pinned build, 1 with the patch
 *   ./repro overflow   a 4 GiB host name (needs 4.1 GB of memory): with psl.c compiled with
 *                      -fsanitize=signed-integer-overflow, the pinned build reports
 *                      "psl.c:1704:17: runtime error: signed integer overflow:
 *                       2147483647 + 1 cannot be represented in type 'int'"
 *
 * Build, from a checkout of libpsl configured as in build/sanitize/obj/libpsl ($OBJ):
 *   clang -O3 -std=gnu17 -DNDEBUG -fPIC -DHAVE_CONFIG_H -I$OBJ -I$OBJ/include -I$OBJ/src \
 *         -Iinclude -Isrc -c src/psl.c src/lookup_string_in_fixed_set.c
 *   clang -I$OBJ/include -Iinclude libpsl-is_ip6.c psl.o lookup_string_in_fixed_set.o \
 *         -lidn2 -lunistring -o repro
 */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <libpsl.h>

int main(int argc, char **argv)
{
	const psl_ctx_t *psl = psl_builtin();
	const char *head = "1:2:3:4:5:6:7::";

	if (!psl)
		return 2;
	if (argc < 2) {
		/* not an IP address (eleven groups), so the suffix rules apply: acceptable */
		const char *host = "1:2:3:4:5:6:7::8:9:1.2.3.4";

		printf("%d\n", psl_is_cookie_domain_acceptable(psl, host, "2.3.4"));
	} else {
		size_t groups = (size_t)1 << 31, i;
		char *host = malloc(strlen(head) + 2 * groups + 2), *p;

		if (!host)
			return 2;
		memcpy(host, head, strlen(head));
		p = host + strlen(head);
		for (i = 0; i < groups; i++) {
			*p++ = '1';
			*p++ = ':';
		}
		*p++ = '1';
		*p = 0;
		printf("%d\n", psl_is_cookie_domain_acceptable(psl, host, "x"));
		free(host);
	}
	return 0;
}
