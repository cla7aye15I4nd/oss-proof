import Libssh2.Proof.Inferred.Agent
import Libssh2.Proof.Inferred.Channel
import Libssh2.Proof.Inferred.Comp
import Libssh2.Proof.Inferred.Crypt
import Libssh2.Proof.Inferred.Hostkey
import Libssh2.Proof.Inferred.Knownhost
import Libssh2.Proof.Inferred.Mac
import Libssh2.Proof.Inferred.Misc
import Libssh2.Proof.Inferred.Openssl
import Libssh2.Proof.Inferred.Pem
import Libssh2.Proof.Inferred.Session
import Libssh2.Proof.Inferred.Sftp

/-!
# Libssh2: bodies proved under an inferred footprint

One module per translation unit; see `SepLogic.PCM.AutoInfer` for how the specifications are
found and what they assume.
-/
