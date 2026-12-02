import Libssh2.Code.src.«version.c»

import Libssh2.Code.src.«agent.c»
import Libssh2.Code.src.«bcrypt_pbkdf.c»
import Libssh2.Code.src.«chacha.c»
import Libssh2.Code.src.«channel.c»
import Libssh2.Code.src.«cipher-chachapoly.c»
import Libssh2.Code.src.«comp.c»
import Libssh2.Code.src.«crypt.c»
import Libssh2.Code.src.«global.c»
import Libssh2.Code.src.«hostkey.c»
import Libssh2.Code.src.«keepalive.c»
import Libssh2.Code.src.«kex.c»
import Libssh2.Code.src.«knownhost.c»
import Libssh2.Code.src.«libgcrypt.c»
import Libssh2.Code.src.«mac.c»
import Libssh2.Code.src.«mbedtls.c»
import Libssh2.Code.src.«misc.c»
import Libssh2.Code.src.«openssl.c»
import Libssh2.Code.src.«os400qc3.c»
import Libssh2.Code.src.«packet.c»
import Libssh2.Code.src.«pem.c»
import Libssh2.Code.src.«poly1305.c»
import Libssh2.Code.src.«publickey.c»
import Libssh2.Code.src.«scp.c»
import Libssh2.Code.src.«session.c»
import Libssh2.Code.src.«sftp.c»
import Libssh2.Code.src.«transport.c»
import Libssh2.Code.src.«userauth.c»
import Libssh2.Code.src.«userauth_kbd_packet.c»
import Libssh2.Code.src.«wincng.c»

namespace Libssh2

def contractedFiles : List C99.TU := [Version.versionABI, Version.versionTU]

def allFiles : List C99.TU := contractedFiles ++
  [
   Agent.sourceTU,
   BcryptPbkdf.sourceTU,
   Chacha.sourceTU,
   Channel.sourceTU,
   CipherChachapoly.sourceTU,
   Comp.sourceTU,
   Crypt.sourceTU,
   Global.sourceTU,
   Hostkey.sourceTU,
   Keepalive.sourceTU,
   Kex.sourceTU,
   Knownhost.sourceTU,
   Libgcrypt.sourceTU,
   Mac.sourceTU,
   Mbedtls.sourceTU,
   Misc.sourceTU,
   Openssl.sourceTU,
   Os400qc3.sourceTU,
   Packet.sourceTU,
   Pem.sourceTU,
   Poly1305.sourceTU,
   Publickey.sourceTU,
   Scp.sourceTU,
   Session.sourceTU,
   Sftp.sourceTU,
   Transport.sourceTU,
   Userauth.sourceTU,
   UserauthKbdPacket.sourceTU,
   Wincng.sourceTU]

def allContracts : List (C99.FnContract Unit) := Version.versionTUContracts

end Libssh2
