/*
 * zlib, pinned commit 617e19a8 (with patches/zlib.patch): inflateSync() evaluates NULL + 0.
 * Public calls only. Fixed by patches/zlib-strict.patch (strict C17, 6.5.6p8; the generated
 * code is the same).
 *
 * The sanitizers of current Clang do not report NULL + 0 in C, so the operands are read with a
 * debugger at the statement `strm->next_in += len;` of inflateSync (inflate.c:1302 before the
 * patch):
 *
 *   clang -std=c17 -O0 -g -I$Z zlib-inflateSync.c $Z/inflate.c $Z/inffast.c $Z/inftrees.c \
 *         $Z/zutil.c $Z/adler32.c $Z/crc32.c -o repro
 *   gdb -q -batch -ex 'break inflate.c:1302' -ex run \
 *       -ex 'print strm->next_in' -ex 'print len' ./repro
 *   $1 = (Bytef *) 0x0
 *   $2 = 0x0
 */
#include <stdio.h>
#include <string.h>
#include "zlib.h"

int main(void)
{
	z_stream s;
	int r1, r2, r3;

	memset(&s, 0, sizeof s);        /* next_in = Z_NULL, avail_in = 0, default allocators */
	r1 = inflateInit(&s);
	r2 = inflatePrime(&s, 16, 0);   /* sixteen bits in the bit buffer */
	r3 = inflateSync(&s);           /* no input: searches the bit buffer, then next_in += 0 */
	printf("inflateInit %d, inflatePrime %d, inflateSync %d\n", r1, r2, r3);
	inflateEnd(&s);
	return 0;
}
