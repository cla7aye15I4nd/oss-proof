import Libunistring.Code.lib.glthread.«lock.c»
import Libunistring.Code.lib.glthread.«once.c»
import Libunistring.Code.lib.glthread.«threadlib.c»

namespace Libunistring.Groups.LibGlthread

def files : List C99.TU := [
  Libunistring.LibGlthread.Lock.sourceTU,
  Libunistring.LibGlthread.Once.sourceTU,
  Libunistring.LibGlthread.Threadlib.sourceTU
]

end Libunistring.Groups.LibGlthread
