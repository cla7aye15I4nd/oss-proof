import C99.Spec

namespace Ngtcp2.Spec

open C99 Machine C99.Spec

/-- The three fields of the v1.26.90 public ABI, including all bytes of its C string. -/
def VersionInfo (tags : TypeEnv) (m : Mem) (p : Val) : Prop :=
  readField? tags m p "ngtcp2_info" "age" = some (.int .i32 1) ∧
  readField? tags m p "ngtcp2_info" "version_num" = some (.int .i32 0x011a5a) ∧
  ∃ b, readField? tags m p "ngtcp2_info" "version_str" = some (.ptr b 0) ∧
    m.readBytes b 0 8 = some (("1.26.90".toUTF8.data.toList ++ [0]).map MemByte.byte)

def VersionResult (tags : TypeEnv) (m : Mem) (least : Int32) (ret : Val) : Prop :=
  if least.toInt > 0x011a5a then ret = .null else VersionInfo tags m ret

end Ngtcp2.Spec
