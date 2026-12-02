import C99.Tool
import Libssh2.Safety

namespace Libssh2.Tool

def project : C99.Tool.Project where
  name := "libssh2"
  files := Libssh2.allFiles
  audit := {
    name := "libssh2"
    root := `Libssh2
    proofRoot := `Libssh2.Proof
    goal := ``Libssh2.Spec.Goal.safety
    proof := `Libssh2.Proof.safety
    projectDir := "lean/projects/Libssh2"
    statementFiles := ["lean/projects/Libssh2/Contract.lean", "lean/projects/Libssh2/Safety.lean"]
    statementModules := [`Libssh2.Safety]
    maxStatementLoc := 100
    codeFiles := [
      "lean/projects/Libssh2.lean",
      "lean/projects/Libssh2/Code/include/libssh2.h.lean",
      "lean/projects/Libssh2/Code/src/version.c.lean",
      "lean/projects/Libssh2/Code/src/agent.c.lean",
      "lean/projects/Libssh2/Code/src/bcrypt_pbkdf.c.lean",
      "lean/projects/Libssh2/Code/src/chacha.c.lean",
      "lean/projects/Libssh2/Code/src/channel.c.lean",
      "lean/projects/Libssh2/Code/src/cipher-chachapoly.c.lean",
      "lean/projects/Libssh2/Code/src/comp.c.lean",
      "lean/projects/Libssh2/Code/src/crypt.c.lean",
      "lean/projects/Libssh2/Code/src/global.c.lean",
      "lean/projects/Libssh2/Code/src/hostkey.c.lean",
      "lean/projects/Libssh2/Code/src/keepalive.c.lean",
      "lean/projects/Libssh2/Code/src/kex.c.lean",
      "lean/projects/Libssh2/Code/src/knownhost.c.lean",
      "lean/projects/Libssh2/Code/src/libgcrypt.c.lean",
      "lean/projects/Libssh2/Code/src/mac.c.lean",
      "lean/projects/Libssh2/Code/src/mbedtls.c.lean",
      "lean/projects/Libssh2/Code/src/misc.c.lean",
      "lean/projects/Libssh2/Code/src/openssl.c.lean",
      "lean/projects/Libssh2/Code/src/os400qc3.c.lean",
      "lean/projects/Libssh2/Code/src/packet.c.lean",
      "lean/projects/Libssh2/Code/src/pem.c.lean",
      "lean/projects/Libssh2/Code/src/poly1305.c.lean",
      "lean/projects/Libssh2/Code/src/publickey.c.lean",
      "lean/projects/Libssh2/Code/src/scp.c.lean",
      "lean/projects/Libssh2/Code/src/session.c.lean",
      "lean/projects/Libssh2/Code/src/sftp.c.lean",
      "lean/projects/Libssh2/Code/src/transport.c.lean",
      "lean/projects/Libssh2/Code/src/userauth.c.lean",
      "lean/projects/Libssh2/Code/src/userauth_kbd_packet.c.lean",
      "lean/projects/Libssh2/Code/src/wincng.c.lean"]
    forbiddenTokens := ["libssh2_version", "libssh2_crypto_engine", "libssh2_build_options", "ssh2_build_options"] }

end Libssh2.Tool

/-- `lake exe libssh2 …` -/
def main (args : List String) : IO UInt32 := C99.Tool.main Libssh2.Tool.project args
