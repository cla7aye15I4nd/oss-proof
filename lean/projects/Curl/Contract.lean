import C99.Spec

namespace Curl.Spec

open C99 Machine C99.Spec

/-- Valid writable `int errno` cell required by POSIX `fcntl(2)`. -/
def ErrnoWritable (m : Mem) (os : OSState) : Prop :=
  Writable m (.ptr os.errnoBlk 0) 4

end Curl.Spec
