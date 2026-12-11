import Core
import Core.Notation
import Curl.Code.All.Src__tool_main
import Curl.Code.All.Src__tool_stderr
import Curl.Code.All.Lib__curlx__timediff
import Curl.Code.All.Lib__curlx__strcopy
import Curl.Code.All.Lib__curlx__dynbuf
import Curl.Code.All.Lib__curlx__warnless
import Curl.Code.All.Lib__curlx__strdup
import Curl.Code.All.Lib__bufref
import Curl.Code.All.Lib__strcase
import Curl.Code.All.Lib__llist
import Curl.Code.All.Lib__curlx__nonblock
import Curl.Code.All.Lib__curlx__wait
import Curl.Code.All.Lib__strequal
import Curl.Code.All.Lib__slist
import Curl.Code.All.Lib__curlx__strparse
import Curl.Code.All.Lib__curlx__timeval
import Curl.Code.All.Lib__splay
import Curl.Code.All.Lib__hash

/-!
# `Curl` Mechanically Translated Code & Public Contract (`Curl.Code`)

Houses the public `main` contract and links the verified `curl-core` translation units directly
from `Curl.Code.All.*` (generated mechanically from the pinned musl `curl-core` build in
`env/Dockerfile` by `tcb/c2lean/`), so execution (`diff-curl --module Curl.Code.All`) and
formal proofs (`Curl.IrisProof`) consume the exact same compiled `.olean` kernel definitions.

Enforced by `check-arch`: NEVER imports `Semantics`, `Libc`, `Logic`, or `Spec`.
-/

namespace Curl.Code

open Core
open scoped Core.Notation

/-- Verified `curl-core` translation units currently linked in `Curl.IrisProof`
(a subset of the 236 checked-in units under `proof/Curl/Code/All/`). -/
noncomputable def tus : List TranslationUnit :=
  [ Curl.Code.All.Src__tool_main.tu
  , Curl.Code.All.Lib__curlx__timediff.tu
  , Curl.Code.All.Src__tool_stderr.tu
  , Curl.Code.All.Lib__curlx__strcopy.tu
  , Curl.Code.All.Lib__curlx__dynbuf.tu
  , Curl.Code.All.Lib__curlx__warnless.tu
  , Curl.Code.All.Lib__curlx__strdup.tu
  , Curl.Code.All.Lib__bufref.tu
  , Curl.Code.All.Lib__strcase.tu
  , Curl.Code.All.Lib__llist.tu
  , Curl.Code.All.Lib__curlx__nonblock.tu
  , Curl.Code.All.Lib__curlx__wait.tu
  , Curl.Code.All.Lib__strequal.tu
  , Curl.Code.All.Lib__slist.tu
  , Curl.Code.All.Lib__curlx__strparse.tu
  , Curl.Code.All.Lib__curlx__timeval.tu
  , Curl.Code.All.Lib__splay.tu
  , Curl.Code.All.Lib__hash.tu ]

/-- Public entry contract for `src/tool_main.c:main(int argc, char **argv)`. -/
def mainContract : FnContract :=
  c_contract "main" (argc : int, argv : char**) -> int
    requires argc >= 0 && posix_argv(argc, argv)
    ensures  no_ub

/-- All public contracts verified for `Curl` (0 internal contracts in TCB). -/
def contracts : List FnContract := [mainContract]

end Curl.Code
