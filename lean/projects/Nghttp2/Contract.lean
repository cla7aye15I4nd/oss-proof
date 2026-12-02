import C99.Spec

namespace Nghttp2.Spec

open C99 Machine C99.Spec

/-- The four fields of the v1.71.90 public ABI, including all bytes of both C strings. -/
def VersionInfo (tags : TypeEnv) (m : Mem) (p : Val) : Prop :=
  readField? tags m p "nghttp2_info" "age" = some (.int .i32 1) ∧
  readField? tags m p "nghttp2_info" "version_num" = some (.int .i32 0x01475a) ∧
  (∃ b, readField? tags m p "nghttp2_info" "version_str" = some (.ptr b 0) ∧
    m.readBytes b 0 8 = some (("1.71.90".toUTF8.data.toList ++ [0]).map MemByte.byte)) ∧
  (∃ b, readField? tags m p "nghttp2_info" "proto_str" = some (.ptr b 0) ∧
    m.readBytes b 0 3 = some (("h2".toUTF8.data.toList ++ [0]).map MemByte.byte))

def VersionResult (tags : TypeEnv) (m : Mem) (least : Int32) (ret : Val) : Prop :=
  if least.toInt > 0x01475a then ret = .null else VersionInfo tags m ret

end Nghttp2.Spec
