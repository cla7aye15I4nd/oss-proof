import Curl.IrisProof

/-!
# Top-Level Verification Contract & Safety Theorem for `curl` (`Curl.Contract`)

**Start here to audit what has been proved about the `curl` CLI.**

1. **Public entry contract** (`Curl.Code.mainContract`, defined in `proof/Curl/Code.lean`):
   ```lean
   c_contract "main" (argc : int, argv : char**) -> int
     requires argc >= 0 && posix_argv(argc, argv)
     ensures  no_ub
   ```
   Expanded against `tcb/Spec/ContractSafety.lean`, this states that starting from any fresh
   process image with valid `argc ≥ 0` and NUL-terminated `argv[0..argc-1]` + `argv[argc] = NULL`,
   no execution of `main` under `Semantics.step` + `Libc.call` ever reaches undefined behavior
   (no OOB access, no UAF, no uninit read, no signed overflow, no invalid free, no stack overflow).

2. **Verified C translation units** (`Curl.Code.tus`, mechanically translated by `tcb/c2lean/`):
   - `src/tool_main.c` (`main`, `main_checkfds`)
   - `src/tool_stderr.c` (`tool_init_stderr`)
   - `lib/curlx/timediff.c` (`curlx_mstotv`, `curlx_tvtoms`)
   - `lib/curlx/strcopy.c` (`curlx_strcopy`)
   - `lib/curlx/dynbuf.c` (all 12 non-variadic functions)
   - `lib/curlx/warnless.c` (all 18 integer conversion / clamping functions)
   - `lib/curlx/strdup.c` (all 4 functions) + `musl/src/string/explicit_bzero.c` (`explicit_bzero`)
   - `lib/bufref.c` (all 7 functions, with higher-order destructor callbacks & `CURL_UNCONST`)
   - `lib/strcase.c` (all 6 functions, with `const` lookup tables & constant-time `Curl_timestrcmp`)
   - `lib/llist.c` (all 12 functions, with doubly-linked list segment invariant & higher-order destructors)
   - `lib/curlx/nonblock.c` (`curlx_nonblock`, via `fcntl` `F_GETFL`/`F_SETFL`)
   - `lib/curlx/wait.c` (`curlx_wait_ms`, with address-taken `struct timeval`, `select` sleep, & `errno`)
   - `lib/strequal.c` (all 5 functions: `Curl_raw_toupper`, `casecompare`, `ncasecompare`, `curl_strequal`, `curl_strnequal`)
   - `lib/slist.c` (all 5 functions: `slist_get_last`, `Curl_slist_append_nodup`, `curl_slist_append`, `Curl_slist_duplicate`, `curl_slist_free_all`)
   - `lib/curlx/strparse.c` (all 22 functions: scanning, quoted words, `curlx_hexasciitable` base-8/10/16 integer parsing, `strncmp`/`strcspn` comparison, trimming)
   - `lib/curlx/timeval.c` (all 9 functions: `curlx_pnow`, `curlx_now`, `curlx_ptimediff_ms/us`, `curlx_timediff_ms/ceil_ms/us`, `curlx_us_to_ceil_ms`, `curlx_gmtime`) + 3 musl time TUs (`gettimeofday`, `__secs_to_tm`, `gmtime_r`)
   - `lib/splay.c` (all 11 functions: splay tree search/insert/remove/split/merge and `Curl_expire*` timeout management)
   - `lib/hash.c` (all 23 functions: seeded djb2/socket hashing, `hash_functions[2]` static `fnPtr` table, bucket chains, higher-order element/hash destructors and criterium filtering)

3. **Remaining unlinked assumptions** (`ToolMainInternalDeps` in `Curl.safety`):
   `errorf`, `globalconf_init`, `operate`, `globalconf_free` — discharged bottom-up as additional
   `curl` translation units are verified.

4. **Non-vacuity witnesses** live in `proof/Curl/NonVacuity.lean` (`Curl.NonVacuity.safety_nonvacuous`,
   `Curl.NonVacuity.contract_pre_satisfiable`).
-/

namespace Curl

open Iris Iris.ProgramLogic Core Semantics Spec Logic Curl.IrisProof Curl.IrisProof.ToolMain

/-- **Top-level whole-program safety theorem for `curl`.**
Discharges `main`, `main_checkfds`, `tool_init_stderr`, `fcntl`, `open`, and `signal`
unconditionally against `tcb/Semantics` + `tcb/Libc`, parameterized only over any continuation
`extraTUs` supplying the remaining 4 internal callees (`errorf`, `globalconf_init`, `operate`,
`globalconf_free`). -/
theorem safety (extraTUs : List TranslationUnit)
    (hExtFcntl : (linkTUs extraTUs).findFn? ⟨none, "fcntl"⟩ = none)
    (hExtOpen : (linkTUs extraTUs).findFn? ⟨none, "open"⟩ = none)
    (hExtSignal : (linkTUs extraTUs).findFn? ⟨none, "signal"⟩ = none)
    (hNoStderr : extraTUs.all (fun t => t.globals.all (fun g => g.sym != ⟨none, "stderr"⟩)) = true)
    (deps : ∀ [CGS HasLC.hasLC cFunctors],
      ToolMainInternalDeps (GF := cFunctors) (linkTUs (Curl.Code.tus ++ extraTUs)) Libc.call) :
    ContractSafety (Curl.Code.tus ++ extraTUs) Curl.Code.contracts Libc.call 64 :=
  Curl.IrisProof.safety extraTUs hExtFcntl hExtOpen hExtSignal hNoStderr deps

end Curl
