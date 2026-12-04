# Patch register

One row per item of `patches/<lib>.patch`: the function it changes, its class against the patch policy of [SAFETY.md §4](SAFETY.md#4-pragmatic-systems-c--iso-c2y-policy--pre-proof-patching), what triggers the condition it guards and with what consequence, and what is done with the item. An item is one `Subject: [PATCH n/N]` block of the patch file, applied to the upstream commit pinned in [`lakefile.toml`](../lakefile.toml) (`[upstream.<lib>]`).

The register covers nine of the fifteen libraries (47 of 226 items). The others are listed under [Not yet classified](#not-yet-classified).

## Classes

- `defect`, with the category letter A–F of §4: bytes of an untrusted channel, a failure the environment may report, or a call the documentation permits reach a memory-safety fault on the pinned target. The row names the fault. A use after free has no letter in §4 and is listed under E.
- `misuse`: the trigger needs an argument, a callback result or an order of calls that the header, the manual or an upstream `assert` excludes.
- `model-only`: the C has no effect on memory on the pinned x86-64 build, and ISO C or the model calls it undefined: a pointer formed and not dereferenced, a call through a function-pointer type with the same calling convention, a shift count or a signed overflow whose result reaches no memory access, an overflow that needs an input no machine holds.
- `behaviour`: the item changes a result a caller can observe and has no memory-safety effect.
- `wrong`: the item introduces a defect, or the trigger it states cannot occur.
- `unclear`: reading did not settle the class; the row says what would.

An item whose parts fall in different classes carries the class of its strongest part, and the row names the parts.

## How a class is decided

The channel of the trigger is taken from the table [Which Inputs Are Hostile](SAFETY.md#trust-boundaries-which-inputs-are-hostile). Bytes of a file, a stream or a peer are arbitrary. Arguments, the order of calls and callback results are trusted as far as the header or manual restricts them: a value the documentation leaves open, or for which it defines an error result, is a permitted call. A failed allocation is a result the environment may give, so a fault that follows it counts when the calls made afterwards are permitted ones.

The evidence for every row is **by reading**: the item, the function at the pinned commit without the patch, its callers up to a public entry point, and the header or manual. The repository holds no reproducer for any item, and nothing in this file was run. `claims ASan`, `claims UBSan` and `claims LSan` mark an item whose message says a sanitizer confirmed it; the claim is not checked here. Where a row describes what the compiled code does with an undefined operation (a wrapped sum, a masked shift count), that is the x86-64 behaviour expected from the source, not a reading of the pinned object file.

For a `defect` the row says whether upstream's default branch holds an equivalent change, read at these commits: zlib `a28e8d5acad5`, libpsl `491a7a7d4409`, nghttp3 `27268d13047c`, zstd `42aeb1f5b690`, curl `0fbc528a7585`, gnulib `55aa9c169cf1`.

## Decisions

- `keep`: a defect with a sound fix and a reproducer.
- `keep, needs reproducer`: a defect by reading only.
- `withdraw`: remove the item from the patch (`misuse`, `model-only`, `behaviour`, `wrong`).
- `decide`: a question for the maintainers, stated in the row.

No row has the decision `keep`: no item has a reproducer.

## libpsl

| Item | File: function | Class | Trigger and consequence | Decision |
| --- | --- | --- | --- | --- |
| 1/9 | `src/lookup_string_in_fixed_set.c`: `GetNextOffset` | model-only | A DAFSA file read by `psl_load_fp` can make `*pos + 2` and `*offset += …` point up to 2 MiB past the end of the graph. Every dereference is behind `CHECK_LT(…, end)`, so no byte outside the graph is read. | withdraw |
| 2/9 | `src/lookup_string_in_fixed_set.c`: `LookupStringInFixedSet` | model-only | A DAFSA file with no bytes after its header leaves `psl->dafsa == NULL` with size 0; the lookup forms `NULL + 0` and returns −1 at its first comparison. `key` is not null at either call in `lookup_suffix`. | withdraw |
| 3/9 | `src/psl.c`: `suffix_compare_array`, `vector_alloc`, `vector_find`, `vector_sort` | model-only | `qsort` calls a comparator declared with `const psl_entry_t **` parameters through `int (*)(const void *, const void *)`. Both types have one calling convention on x86-64 System V, and the pinned build has no function-type sanitizer. | withdraw |
| 4/9 | `src/psl.c`: `vector_add` | defect A | A plain-text list with 2^30 rules, read by `psl_load_fp` or `psl_load_file`, reaches `v->max * 2` with `v->max == 2^30`: signed overflow in the `realloc` size and in the capacity. With a wrapped product `realloc` fails and the rule is dropped; with a product widened by the compiler the capacity turns negative and no longer bounds `v->entry[v->cur++]`. Needs about 170 GiB of heap for the entries. Upstream `master` unchanged. | keep, needs reproducer |
| 5/9 | `src/psl.c`: `psl_unregistrable_domain`, `psl_registrable_domain` | model-only | The backward scan over the domain ends with `p == domain - 1` (for an empty string it starts there). `*p` is read only while `p >= domain`. | withdraw |
| 6/9 | `src/psl.c`: `psl_load_fp` | model-only | `size *= 2` wraps only when the DAFSA buffer already holds 2^63 bytes. | withdraw |
| 7/9 | `src/psl.c`: `psl_load_fp` | model-only | A list with 2^31 rule lines (at least 4 GiB of input) overflows `nsuffixes`, `nexceptions` or `nwildcards`, which count a line even when its rule is not stored. The overflow is undefined in ISO C; the counters are only returned by `psl_suffix_count`, `psl_suffix_exception_count` and `psl_suffix_wildcard_count`. The `fail_idna` label releases nothing that upstream leaves allocated. | decide: reachable from a file, and no memory access depends on the value |
| 8/9 | `src/psl.c`: `is_ip6` | behaviour | The function has no array indexed by `i`, and every read of `s` stops at the terminator. The item makes `1:2:3:4:5:6:7::8` (eight groups and `::`) no IPv6 literal, which changes the answer of `psl_is_cookie_domain_acceptable` for such a host. | withdraw |
| 9/9 | `src/psl.c`: `vector_find` | wrong | The stated trigger is a vector of more than `INT_MAX / 2` entries. With 4/9 applied a vector holds at most 2^30, so `l + r` is at most 2^31 − 2 and the midpoint cannot overflow. | withdraw |

Totals: 1 defect, 6 model-only, 1 behaviour, 1 wrong.

## nghttp3

| Item | File: function | Class | Trigger and consequence | Decision |
| --- | --- | --- | --- | --- |
| 1/2 | `lib/nghttp3_qpack.c`: `nghttp3_qpack_decoder_dtable_dynamic_add` | defect E | `nghttp3_qpack_decoder_read_encoder` validates the name index of an Insert With Name Reference when it reads it and uses it when the value is complete, which can be a later call. A call to `nghttp3_qpack_decoder_set_max_dtable_capacity` between the two evicts and frees the entry, and the insert reads it: use after free. The header sets no condition on when the setter is called ("provided for debugging and testing purpose"). The encoder stream alone cannot interleave the two, and `nghttp3_conn` gives the application no access to its decoder, so only a program that drives the QPACK decoder directly is exposed. Claims ASan. Upstream `main` unchanged. | keep, needs reproducer |
| 2/2 | `lib/nghttp3_conn.c`: `nghttp3_conn_submit_request`, `nghttp3_conn_submit_info`, `nghttp3_conn_submit_response`, `nghttp3_conn_submit_trailers`, `nghttp3_conn_submit_shutdown_notice`, `nghttp3_conn_shutdown`, `nghttp3_conn_set_client_stream_priority` | misuse | A call before `nghttp3_conn_bind_control_stream` or `nghttp3_conn_bind_qpack_streams`. Upstream states the precondition as `assert(conn->tx.ctrl)` and `assert(conn->tx.qenc)`; the item replaces seven such assertions by `NGHTTP3_ERR_INVALID_STATE`. Claims UBSan. | withdraw |

Totals: 1 defect, 1 misuse.

## zlib

`Zlib.Spec.Goal.libz_safety` is proved against the patched code. Withdrawing an item changes the C of the functions named in its row, so their proofs and the binary comparison are redone; the Decision column names them.

| Item | File: function | Class | Trigger and consequence | Decision |
| --- | --- | --- | --- | --- |
| 1/7 | `gzlib.c`: `gzseek64` | model-only | `gzungetc` right after `gzopen` is documented ("at least the output buffer size of pushed characters is allowed") and leaves `state->x.pos` negative. A following `gzseek64` computes `GZ_OFF_MAX - pos`, a signed overflow, and for a target within the pushed count of `GZ_OFF_MAX` also `pos - state->x.pos`. With wrapping arithmetic the first gives a return of −1 and the second a skip count of −2^63, on which the next read does not end. No memory access depends on either value. | decide: without the item, the proof of `gzseek64` (and `gzseek`) needs wrapping signed arithmetic in the model, since `zlib.h` permits the trigger |
| 2/7 | `gzlib.c`: `gzoffset64` | model-only | `lseek(fd, 0, SEEK_CUR)` returning a negative value other than −1. Linux gives that only for descriptors with unsigned offsets (`/dev/mem`), and `offset -= avail_in` overflows only below −2^63 + 2^32. Upstream returns the negative number; nothing indexes with it. | withdraw; re-proof of `gzoffset64`, `gzoffset` |
| 3/7 | `gzread.c`: `gz_fetch`, `gz_look`, `gz_read`, `gzgets`, new `gz_room` | defect E | Part 1, defect: while a file is read transparently (no gzip header), `gz_load` can store bytes and then fail on a later `read` (`EINTR`, `EIO`, a reset connection). `gz_fetch` returns with `state->x.have` set and `state->x.next` not reset to `state->out`; `gz_read` and `gzgetc` then deliver `x.have` bytes from the stale pointer, which after a full buffer is the end of the allocation: a read of up to 2 × size − 1 bytes past `state->out`, copied to the caller. Upstream `develop` unchanged. Part 2, model-only: `gz_room` and its four uses guard `x.pos` against exceeding 2^63 − 1, which takes 2^63 bytes of output. | keep the `state->x.next = state->out` line of `gz_fetch`, needs reproducer; withdraw `gz_room` (re-proof of `gz_look`, `gz_fetch`, `gz_read`, `gzgets`) |
| 4/7 | `gzwrite.c`: `gz_write`, `gzputc`, `gzvprintf`, `gzprintf` | model-only | `state->x.pos` passing 2^63 − 1 while writing, which takes 2^63 bytes of input. | withdraw; re-proof of the four functions |
| 5/7 | `deflate.c`: `deflateBound_z` | behaviour | For a gzip header with `extra_len > 65535` upstream adds the whole `extra_len` to the bound and `deflate` writes its low 16 bits. The item lowers the returned bound; upstream's value is larger than needed, not unsafe. The function's contract states nothing about the value. | withdraw; re-proof of `deflateBound_z` |
| 6/7 | `deflate.c`: `deflateBound_z` | behaviour | With `Z_FIXED`, default `windowBits` and `memLevel`, and levels 1 to 3, a fixed block whose start has left the window has no stored fallback, and 3-byte matches at distances over 16384 cost 25 bits each, so the output can exceed the tight bound. `zlib.h` promises `Z_STREAM_END` for a buffer of `deflateBound` bytes; `deflate` itself never writes past `avail_out`. The item corrects a documented result, not a memory access in zlib. | withdraw from the safety patch; re-proof of `deflateBound_z` |
| 7/7 | `inflate.c`: `inflate` (states `EXLEN`, `EXTRA`); `inflate.h` | unclear | Upstream computes the write offset into `head->extra` from `head->extra_len`, a field of the caller's `gz_header` that `inflate` itself sets. For every value of that field the copy stays inside `extra_max` bytes, except that `len + copy` wraps when `extra_max` is above 2^32 − 65536. So an out-of-bounds write needs a buffer of nearly 4 GiB and a changed `extra_len`: written by the caller between two calls (misuse), or by a second stream that shares the header after `inflateCopy` and reads a different gzip header. `zlib.h` says nothing about sharing a `gz_header`. The item also lets the contract of `inflate` omit a relation between `extra_len` and the stream state. | decide: is a `gz_header` shared through `inflateCopy` a supported use; a reproducer needs a 4 GiB extra buffer. Withdrawing costs a re-proof of `inflate` and a `requires` on `extra_len` |

Totals: 1 defect, 3 model-only, 2 behaviour, 1 unclear.

## brotli

| Item | File: function | Class | Trigger and consequence | Decision |
| --- | --- | --- | --- | --- |
| 1/2 | `c/common/transform.c`: `ToUpperCase`, `BrotliTransformDictionaryWord` | model-only | A stream that applies an uppercase transform to a dictionary word ending in a UTF-8 lead byte makes `ToUpperCase` read and XOR one byte up to two positions after the word. The destinations are the decoder's ring buffer (542 bytes of slack beyond the write position) and the encoder's 543-byte word buffer: the access stays inside the allocation, ahead of the output position, and the byte is written again before it is emitted. The byte can be uninitialised, which the model rejects unless `allowUndefUIntRead` is set. | withdraw |
| 2/2 | `c/enc/encode.c`: `ChooseDistanceParams` | misuse | `BrotliEncoderSetParameter(BROTLI_PARAM_NPOSTFIX, v)` with `v >= 32` shifts by `v`. `encode.h`: "Range is from 0 to ::BROTLI_MAX_NPOSTFIX." The result of the shift is discarded by the range test on the next line. | withdraw |

Totals: 1 model-only, 1 misuse.

## zstd

| Item | File: function | Class | Trigger and consequence | Decision |
| --- | --- | --- | --- | --- |
| 01/10 | `lib/decompress/zstd_decompress_block.c`: `ZSTD_overlapCopy8` | model-only | For a match offset below 8 near the start of the output, `*ip -= sub2` forms a pointer up to 7 bytes before the buffer and the next statement adds 8. Nothing is accessed in between. | withdraw |
| 02/10 | `lib/dictBuilder/zdict.c`: `ZDICT_trainBuffer_legacy` | model-only | When `malloc` fails, `suffix0 + 1` is `NULL + 1`. The function tests `suffix0` and leaves before any use. | withdraw |
| 03/10 | `lib/dictBuilder/cover.c`: `COVER_map_init` | defect C | `ZDICT_trainFromBuffer_cover` with `k - d + 1 >= 2^30`, which needs `dictBufferCapacity >= k`; `zdict.h` constrains `k` only by "0 < k". The table size is `(U32)1 << 32`. With the shift count taken modulo 32 the table has one slot while `COVER_map_hash` shifts by 0, so `COVER_map_at` reads and writes `map->data[i]` for a 32-bit `i`: heap out of bounds. Upstream `dev` unchanged. | keep, needs reproducer |
| 04/10 | `lib/dictBuilder/zdict.c`: `ZDICT_trainFromBuffer_unsafe_legacy` | model-only | `selectivityLevel >= 33` (no bound in `zdict.h`) gives a shift count of 32 or more in `nbSamples >> proposedSelectivity`. The value is used only for a displayed suggestion. | withdraw |
| 05/10 | `lib/dictBuilder/fastcover.c`: `ZDICT_trainFromBuffer_fastCover`, `ZDICT_optimizeTrainFromBuffer_fastCover`, `FASTCOVER_ctx_init` | defect E | Part 1, defect: `ZDICT_trainFromBuffer_fastCover` passes the unchecked result of `calloc((U64)1 << f, 2)` to `FASTCOVER_buildDictionary`, which on a failed allocation reads and writes `segmentFreqs[idx]` at up to 2^(f+1) bytes above address 0 (4 GiB for `f = 31`). Upstream `dev` unchanged. Part 2, misuse: `f > 31` in the optimizing entry point; `zdict.h`: "constraint: 0 < f <= 31". Part 3, behaviour: the test on `d` and the 64-bit loop counter for `k` change which parameter sets return an error or loop without end. | keep the `calloc` test, needs reproducer; withdraw the rest |
| 06/10 | `lib/compress/zstd_compress.c`: `ZSTD_validateSequence`, `ZSTD_transferSequences_wBlockDelim`, `ZSTD_transferSequences_noDelim` | defect E | `ZSTD_compressSequences` with `ZSTD_c_validateSequences = 1`, for which `zstd.h` promises that "the function will detect invalid Sequences … and return an error", converts the offset and updates the repeat offsets before it validates. An offset of `0xFFFFFFFD` after a non-empty literal run becomes `offBase == 0`, and `ZSTD_updateRep` reads `rep[0xFFFFFFFF]`, 16 GiB above a three-element array. Offsets `0`, `0xFFFFFFFE` and `0xFFFFFFFF` pass validation as repeat codes. Upstream `dev` unchanged. | keep, needs reproducer |
| 07/10 | `lib/compress/zstd_compress.c`: `ZSTD_CCtx_loadDictionary_advanced` | misuse | `ZSTD_CCtx_loadDictionary_byReference` on a context from `ZSTD_initStaticCCtx`. `zstd.h`: "Limitation 1 : currently not compatible with internal dictionary creation, triggered by ZSTD_CCtx_loadDictionary()". Upstream allocates the `ZSTD_CDict` on the heap; `ZSTD_clearAllDicts` (the next dictionary load, a parameter reset) frees it, so the message's "can never be freed" does not hold. | withdraw |
| 08/10 | `lib/compress/zstd_compress.c`: `ZSTD_generateSequences` | defect E | The function leaves `zc->seqCollector` armed with the caller's `outSeqs`. The next `ZSTD_compress2` on the same context writes its sequences there; once the array is freed that is a write after free. `zstd.h` marks the function deprecated and "for debugging and informational purposes ONLY" and does not forbid reusing the context. Upstream `dev` unchanged. | keep, needs reproducer |
| 09/10 | `lib/dictBuilder/zdict.c`: `ZDICT_count`, `ZDICT_analyzePos`, `ZDICT_tryMerge`, `ZDICT_insertDictItem` | defect E | `ZDICT_trainFromBuffer_legacy` ends its copy of the samples with 32 fixed bytes (`ZDICT_fillNoise`) and bounds `ZDICT_count` by nothing else. Samples that contain those bytes match into and past the guard: `ZDICT_count` reads past the buffer, `start` wraps below 0 in the backward scan (`suffix[0xFFFFFFFF]`), and `doneMarks` is written past its 16 spare bytes. Upstream `dev` unchanged. | keep, needs reproducer |
| 10/10 | `lib/dictBuilder/zdict.c`: `ZDICT_addEntropyTablesFromBuffer_advanced` | defect E | Part 1, defect: `ZDICT_addEntropyTablesFromBuffer` with `dictBufferCapacity < 8`. `dictBufferCapacity - hSize` wraps, and the dictionary header and entropy tables are written past the caller's buffer. `zdict.h` documents no lower bound; the legacy trainer passes at least `ZDICT_DICTSIZE_MIN`. Upstream `dev` unchanged. Part 2, misuse: `dictContentSize > dictBufferCapacity`, a content that does not fit the buffer said to hold it. | keep, needs reproducer |

Totals: 6 defect, 3 model-only, 1 misuse.

## curl

| Item | File: function | Class | Trigger and consequence | Decision |
| --- | --- | --- | --- | --- |
| 1/9 | `lib/strequal.c`: `ncasecompare` | defect E | `curl_strnequal(a, b, n)` reads `a[n]` when the first `n` bytes match, before it tests the count. `curl_strnequal(3)`: "This function compares no more than the first length bytes". A buffer of exactly `n` bytes is read one byte past its end. Claims ASan. Upstream `master` holds the same change (commit `3b53dd8762`). | keep, needs reproducer; the item becomes empty when the pin includes the upstream commit |
| 2/9 | `lib/hash.c`: `hash_socket` | defect E | `curl_multi_assign` or `curl_multi_socket_action` with a socket below −1 (−1 is `CURL_SOCKET_BAD` and filtered): `socket % slots` is negative, and `Curl_hash_pick` reads `h->table` before its start and follows what it finds. The socket is a caller argument; `curl_multi_assign(3)` defines the result for a socket "not already in use by libcurl" as an error. Upstream `master` unchanged. | keep, needs reproducer |
| 3/9 | `lib/mprintf.c`: `out_number`, `formatf` | model-only | A format string passed to `curl_msnprintf` or `curl_maprintf` with a literal precision near ±2^31 (`%.-2147483647d`, `%#.2147483647x`) overflows `int` in the width and precision arithmetic. The values are pad counts handed to the bounded output functions. A format string is a caller argument, and libcurl's own carry no such precision. | withdraw |
| 4/9 | `lib/multi.c`: `curl_multi_cleanup` | misuse | `curl_multi_cleanup` while an easy handle that owns internal handles with pending timers (the message names DoH probes) is still added. The loop clears `data->multi` before `Curl_close`, so `Curl_expire_clear_all` leaves the freed handle's node in `multi->timeouts` and a later removal walks it: use after free. `curl_multi_cleanup(3)`: "should be called when all easy handles are removed". The function has code for remaining handles. Claims ASan. | decide: is "should be" a precondition; if not, the item is a defect E and needs a reproducer |
| 5/9 | `lib/curl_share.c`: `share_destroy`, `curl_share_setopt`; `lib/conncache.c`: `Curl_cpool_destroy` | defect F | `curl_share_setopt(CURLSHOPT_UNSHARE, CURL_LOCK_DATA_CONNECT)` after a transfer filled the shared pool clears the bit that `share_destroy` tests, so `curl_share_cleanup` does not destroy the pool: its tables and cached connections stay allocated. Both calls are documented. Claims LSan. Upstream `master` unchanged. | keep, needs reproducer |
| 6/9 | `lib/setopt.c`: `cookiefile` | defect F | On a handle attached to a cookie share: `CURLOPT_COOKIEFILE = NULL`, then `CURLOPT_COOKIELIST` with a cookie line (creates a private store), then `CURLOPT_COOKIEFILE = NULL` again. The second reset skips the cleanup because the share has cookies and clears `data->cookies`: the private store leaks. Each call is documented. Claims LSan. Upstream `master` unchanged. | keep, needs reproducer |
| 7/9 | `lib/setopt.c`: `setopt_long_misc`, `setopt_cptr_misc`; `lib/url.c`: `Curl_close` | defect F | On a handle attached to an HSTS share: `CURLOPT_HSTS_CTRL = 0`, then `CURLOPT_HSTS_CTRL = CURLHSTS_ENABLE` (creates a private cache). `curl_easy_cleanup` and a further `CURLOPT_HSTS_CTRL = 0` both skip `Curl_hsts_cleanup` because the share has a cache: the private one leaks. Each call is documented. Claims LSan. Upstream `master` unchanged. | keep, needs reproducer |
| 8/9 | `lib/setopt.c`: `setopt_copypostfields` | defect E | A second `CURLOPT_COPYPOSTFIELDS` whose `strdup` fails has already freed the first copy and returns `CURLE_OUT_OF_MEMORY` with `s->postfields` still pointing at it; the next transfer reads the freed body: use after free. Needs a failed allocation. Claims ASan. Upstream `master` unchanged. | keep, needs reproducer |
| 9/9 | `lib/formdata.c`: `formadd` | misuse | `curl_formadd` with `CURLFORM_STREAM` or `CURLFORM_BUFFERPTR` and then `CURLFORM_FILECONTENT` for one part: two content sources, a combination `curl_formadd(3)` does not describe. Upstream accepts it, and `curl_formfree` does not free the copied file name. Claims LSan. | withdraw |

Totals: 6 defect, 1 model-only, 2 misuse.

## libidn2

| Item | File: function | Class | Trigger and consequence | Decision |
| --- | --- | --- | --- | --- |
| 1/2 | `lib/tables.c`: `_compare`; `lib/tr46map.c`: `_compare_idna_map`, `_compare_nfcqc_map`; `lib/gentr46map.c`: `_compare_map`, `_compare_map_by_maplen` | model-only | `bsearch` and `qsort` call comparators through a cast to `int (*)(const void *, const void *)`. The types have one calling convention on x86-64 System V, and the pinned build has no function-type sanitizer. `lib/gentr46map.c` is the build-time table generator and is not among the project's `files`. | withdraw |
| 2/2 | `lib/decode.c`: `idn2_to_unicode_8z8z`, `idn2_to_unicode_8zlz` | misuse | `input == NULL`. The function comment says "@input: Input zero-terminated UTF-8 string" and allows NULL only for `@output`. Upstream returns `IDN2_OK` and leaves `*output` unwritten; nothing in the library reads it. | withdraw |

Totals: 1 model-only, 1 misuse.

## libunistring

Both items patch files that libunistring imports from gnulib; the pinned gnulib commit is in [`lakefile.toml`](../lakefile.toml) (`translation.libunistring.bootstrap-checkouts`).

| Item | File: function | Class | Trigger and consequence | Decision |
| --- | --- | --- | --- | --- |
| 1/2 | `lib/uninorm/uninorm-filter.c`: `uninorm_filter_write` | defect E | Part 1, defect: when `malloc` fails while the sort buffer grows, `sortbuf_allocated` is already doubled and the buffer is not. The function returns −1; a further `uninorm_filter_write` of a combining character followed by a starter, a flush or `uninorm_filter_free` sorts with scratch space past the end of the buffer: heap write out of bounds. Needs a failed allocation, a run of more than 64 combining characters, and a caller that continues after −1, which `uninorm.h` does not forbid. gnulib `master` unchanged. Part 2, model-only: the added size test triggers only at 2^60 buffered characters. | keep, needs reproducer |
| 2/2 | `lib/unistr/u8-check.c`: `u8_check`; `lib/unistr/u16-check.c`: `u16_check` | model-only | On a truncated sequence at the end of the input, `s + 2 <= s_end` (also `+ 3`, `+ 4`) forms a pointer up to 3 units past the end. The comparison fails and nothing is read. | withdraw |

Totals: 1 defect, 1 model-only.

## nghttp2

| Item | File: function | Class | Trigger and consequence | Decision |
| --- | --- | --- | --- | --- |
| 1/4 | `lib/nghttp2_session.c`: `nghttp2_session_send` | misuse | A send callback that returns more than the length it was given. `nghttp2.h`: "must send at most \|length\| bytes … It must return the number of bytes sent". Claims UBSan. | withdraw |
| 2/4 | `lib/nghttp2_hd.c`: `nghttp2_hd_inflate_end_headers` | misuse | `nghttp2_hd_inflate_end_headers` before `nghttp2_hd_inflate_hd3` has reported `NGHTTP2_HD_INFLATE_FINAL`, followed by another header block: the name and value buffers of the unfinished field are overwritten and leak. `nghttp2.h` gives the order: call the inflate function "repeatedly until" the final flag is set, "Then the application must call" `nghttp2_hd_inflate_end_headers`. The session code follows it. Claims LSan. | withdraw |
| 3/4 | `lib/nghttp2_submit.c`: `nghttp2_submit_data_shared`, `nghttp2_submit_data`, `nghttp2_submit_data2` | misuse | A null data provider, or one without a read callback. Upstream states the first as `assert(data_prd)`; the item replaces the assertions by `NGHTTP2_ERR_INVALID_ARGUMENT`. | withdraw |
| 4/4 | `lib/nghttp2_session.c`: `nghttp2_session_send`, `session_recv` | misuse | `nghttp2_session_send` or `nghttp2_session_recv` on a session with no send or receive callback. `nghttp2.h`: "This callback is required if the application uses `nghttp2_session_send()`" (likewise for `nghttp2_session_recv()`). | withdraw |

Totals: 4 misuse.

## Totals

| Library | Items | defect | misuse | model-only | behaviour | wrong | unclear | Items that claim a sanitizer |
| --- | --- | --- | --- | --- | --- | --- | --- | --- |
| libpsl | 9 | 1 | 0 | 6 | 1 | 1 | 0 | 0 |
| nghttp3 | 2 | 1 | 1 | 0 | 0 | 0 | 0 | 2 |
| zlib | 7 | 1 | 0 | 3 | 2 | 0 | 1 | 0 |
| brotli | 2 | 0 | 1 | 1 | 0 | 0 | 0 | 0 |
| zstd | 10 | 6 | 1 | 3 | 0 | 0 | 0 | 0 |
| curl | 9 | 6 | 2 | 1 | 0 | 0 | 0 | 7 |
| libidn2 | 2 | 0 | 1 | 1 | 0 | 0 | 0 | 0 |
| libunistring | 2 | 1 | 0 | 1 | 0 | 0 | 0 | 0 |
| nghttp2 | 4 | 0 | 4 | 0 | 0 | 0 | 0 | 2 |
| **Sum** | **47** | **16** | **10** | **16** | **3** | **1** | **1** | **11** |

By decision: 16 `keep, needs reproducer` (for zlib 3/7 and zstd 05/10 the decision keeps one part of the item and withdraws the rest), 27 `withdraw`, 4 `decide` (libpsl 7/9, zlib 1/7 and 7/7, curl 4/9).

Of the 16 defects, upstream's default branch holds an equivalent change for one, curl 1/9.

## The examples of SAFETY.md §4

The category table of [SAFETY.md §4](SAFETY.md#a-genuine-defects--patched-in-patcheslibpatch-before-proving) names nine code sites of zlib and libpsl as examples of its categories. Their rows above:

| Example in §4 | Category there | Item | Class here |
| --- | --- | --- | --- |
| `gzseek64`, `GZ_OFF_MAX - pos` for `pos < 0` | A | zlib 1/7 | model-only, `decide` |
| `vector_add`, `v->max *= 2` | A | libpsl 4/9 | defect A |
| `psl_load_fp` counter `++` | A | libpsl 7/9 | model-only, `decide` |
| `psl.c` backward loop forming `domain - 1` | B | libpsl 5/9 | model-only |
| `graph + length` before the `NULL` check | B | libpsl 2/9 | model-only |
| `realloc(psl->dafsa, size *= 2)` | C | libpsl 6/9 | model-only |
| comparator cast for `qsort` | D | libpsl 3/9, libidn2 1/2 | model-only |
| `is_ip6` loop index guard | E | libpsl 8/9 | behaviour |
| `offset == -1` instead of `< 0` | E | zlib 2/7 | model-only |

## Not yet classified

No item of these libraries has a row. Their patches hold 179 of the 226 items.

| Library | Items | Items that claim a sanitizer |
| --- | --- | --- |
| krb5 | 44 | 13 |
| libssh2 | 25 | 0 |
| ngtcp2 | 14 | 4 |
| openldap | 41 | 17 |
| openssl | 48 | 22 |
| rtmpdump | 7 | 0 |
