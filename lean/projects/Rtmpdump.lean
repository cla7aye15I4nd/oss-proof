import Rtmpdump.Code.librtmp.«log.c»
import Rtmpdump.Code.librtmp.«amf.c»
import Rtmpdump.Code.librtmp.«hashswf.c»
import Rtmpdump.Code.librtmp.«parseurl.c»
import Rtmpdump.Code.librtmp.«rtmp.c»

/-! The `librtmp` (`rtmpdump`) translation units and contracts. -/
namespace Rtmpdump

def contractedFiles : List C99.TU :=
  [Log.logABI, Log.logTU]

def allFiles : List C99.TU :=
  contractedFiles ++
  [Amf.amfTU, Hashswf.hashswfTU, Parseurl.parseurlTU, Rtmp.rtmpTU]

def allContracts : List (C99.FnContract Unit) :=
  Log.logTUContracts

end Rtmpdump
