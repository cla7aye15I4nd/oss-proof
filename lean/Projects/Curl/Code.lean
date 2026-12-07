import Core

/-!
# `Curl` Profile 0 Translated Code (`Curl.Code`)

Awaiting Phase 3 translation of `curl` Profile 0 (`src/*.c` + core HTTP/1.1 `lib/*.c`).
Only `tool_main.c:main(argc, argv)` will carry the DSL contract
`requires argc >= 0 && posix_argv(argc, argv); ensures true;`.
-/

namespace Curl.Code

open Core

def tus : List TranslationUnit := []

end Curl.Code
