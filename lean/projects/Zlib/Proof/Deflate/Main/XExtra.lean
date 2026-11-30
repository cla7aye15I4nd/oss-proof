import Zlib.Proof.Deflate.Main.Spec
import Zlib.Proof.Deflate.Main.Boundary

/-!
# `deflate()` — the extra consumer clauses (`Zlib.Proof.DeflateMainXExtra`)

Moved to `DeflateMainSpec` (`DeflateMain.DeflateLastFlushOut`, `DeflateNotFinishState`, `DeflateSymRestAt`,
`DeflateSymNextRest`, `DeflateXExtra`, `DeflateXFull`, `DeflateXExtraC`, `DeflateXExtraT`; `DeflatePostWF*`); the
trailer-entry `sym_next` clause is the last conjunct of `DMTrlPre` (`DeflateMainBoundary`). Kept for imports.
-/
