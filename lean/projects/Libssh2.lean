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

def contractedFiles : List C99.TU :=
  [Version.versionABI, Version.versionTU,
   Session.sourceTU, Keepalive.sourceTU, Misc.sourceTU,
   Channel.sourceTU, Sftp.sourceTU, Userauth.sourceTU,
   Agent.sourceTU, Openssl.sourceTU]

def allFiles : List C99.TU := contractedFiles ++
  [
   BcryptPbkdf.sourceTU,
   Chacha.sourceTU,
   CipherChachapoly.sourceTU,
   Comp.sourceTU,
   Crypt.sourceTU,
   Global.sourceTU,
   Hostkey.sourceTU,
   Kex.sourceTU,
   Knownhost.sourceTU,
   Libgcrypt.sourceTU,
   Mac.sourceTU,
   Mbedtls.sourceTU,
   Os400qc3.sourceTU,
   Packet.sourceTU,
   Pem.sourceTU,
   Poly1305.sourceTU,
   Publickey.sourceTU,
   Scp.sourceTU,
   Transport.sourceTU,
   UserauthKbdPacket.sourceTU,
   Wincng.sourceTU]

def allContracts : List (C99.FnContract Unit) :=
  Version.versionTUContracts ++
  Session.sourceTUContracts ++
  Keepalive.sourceTUContracts ++
  Misc.sourceTUContracts ++
  Channel.sourceTUContracts ++
  Sftp.sourceTUContracts ++
  Userauth.sourceTUContracts ++
  Agent.sourceTUContracts ++
  Openssl.sourceTUContracts

end Libssh2
