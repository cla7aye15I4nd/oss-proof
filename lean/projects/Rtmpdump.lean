import Rtmpdump.Code.librtmp.«log.c»
import Rtmpdump.Code.librtmp.«amf.c»
import Rtmpdump.Code.librtmp.«hashswf.c»
import Rtmpdump.Code.librtmp.«parseurl.c»
import Rtmpdump.Code.librtmp.«rtmp.c»

/-! The `librtmp` (`rtmpdump`) translation units and contracts. -/
namespace Rtmpdump

def contractedFiles : List C99.TU :=
  [Log.logABI, Log.logTU, Hashswf.hashswfTU, Parseurl.parseurlTU]

def allFiles : List C99.TU :=
  contractedFiles ++
  [Amf.amfTU, Rtmp.rtmpTU]

def linkedContracts : List (C99.FnContract Unit) :=
  Log.logTUContracts ++ Hashswf.hashswfTUContracts ++
  [Parseurl.RTMP_ParsePlaypath_contract]

def allContracts : List (C99.FnContract Unit) :=
  Log.logTUContracts ++ Hashswf.hashswfTUContracts ++ Parseurl.parseurlTUContracts

end Rtmpdump
