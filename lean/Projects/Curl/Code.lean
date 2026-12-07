import Core
import Curl.Code.ToolMain
import Curl.Code.ToolStderr
import Curl.Code.SlistWc
import Curl.Code.Terminal
import Curl.Code.ToolUtil
import Curl.Code.ToolDoswin
import Curl.Code.ToolVms
import Curl.Code.ToolCbSee
import Curl.Code.ToolCbSoc
import Curl.Code.ToolFiletime
import Curl.Code.ToolTime
import Curl.Code.LibLlist
import Curl.Code.CurlxStrcopy
import Curl.Code.CurlxTimediff
import Curl.Code.CurlxNonblock
import Curl.Code.CurlxWait
import Curl.Code.CurlxStrdup

/-!
# `Curl` Profile 0 Translated Code (`Curl.Code`)

Houses translated `curl` Profile 0 translation units (`Curl.Code.*`), each
verified 100% byte-for-byte ELF `.o` equal to upstream Clang `-O3`.
Only `src/tool_main.c:main(argc, argv)` carries a public DSL contract:
  `requires argc >= 0 && posix_argv(argc, argv); ensures true;`
-/

namespace Curl.Code

open Core

/-- Translation units currently linked and verified in `Curl.Proof`. -/
def tus : List TranslationUnit :=
  [ Curl.Code.ToolMain.tu
  , Curl.Code.CurlxTimediff.tu
  , Curl.Code.ToolStderr.tu ]

/-- All translated Profile 0 TUs (17/17 verified byte-for-byte equal to Clang `.c.o`). -/
def translatedTUs : List TranslationUnit :=
  [ Curl.Code.ToolMain.tu
  , Curl.Code.ToolStderr.tu
  , Curl.Code.SlistWc.tu
  , Curl.Code.Terminal.tu
  , Curl.Code.ToolUtil.tu
  , Curl.Code.ToolDoswin.tu
  , Curl.Code.ToolVms.tu
  , Curl.Code.ToolCbSee.tu
  , Curl.Code.ToolCbSoc.tu
  , Curl.Code.ToolFiletime.tu
  , Curl.Code.ToolTime.tu
  , Curl.Code.LibLlist.tu
  , Curl.Code.CurlxStrcopy.tu
  , Curl.Code.CurlxTimediff.tu
  , Curl.Code.CurlxNonblock.tu
  , Curl.Code.CurlxWait.tu
  , Curl.Code.CurlxStrdup.tu ]

end Curl.Code
