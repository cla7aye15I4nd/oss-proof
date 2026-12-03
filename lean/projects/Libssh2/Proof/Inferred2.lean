import Libssh2.Proof.Inferred2.BcryptPbkdf
import Libssh2.Proof.Inferred2.Channel
import Libssh2.Proof.Inferred2.Crypt
import Libssh2.Proof.Inferred2.Global
import Libssh2.Proof.Inferred2.Hostkey
import Libssh2.Proof.Inferred2.Knownhost
import Libssh2.Proof.Inferred2.Misc
import Libssh2.Proof.Inferred2.Openssl
import Libssh2.Proof.Inferred2.Session
import Libssh2.Proof.Inferred2.Sftp

/-!
# Libssh2: bodies that call functions

One module per translation unit: functions without a loop that call other functions. See
`SepLogic.PCM.AutoInfer` for what the theorems assume of the callees: the specification
inferred for the callee in `Libssh2/Proof/Inferred/`, or a precondition the callee is handed.
-/
