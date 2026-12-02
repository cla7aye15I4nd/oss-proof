import Rtmpdump.Code.librtmp.«log.c»

/-! The `librtmp` (`rtmpdump`) translation units and contracts. -/
namespace Rtmpdump

def allFiles : List C99.TU :=
  [Log.logABI, Log.logTU]

def allContracts : List (C99.FnContract Unit) :=
  Log.logTUContracts

end Rtmpdump
