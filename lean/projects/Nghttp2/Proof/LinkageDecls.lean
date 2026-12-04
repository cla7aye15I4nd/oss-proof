import Nghttp2
import C99.Proof.LinkageIndex

set_option maxRecDepth 32000
set_option maxHeartbeats 8000000

namespace Nghttp2.Proof.Linkage

open C99 C99.Sem

def decls : List (List (String × C99.Linkage × Bool)) := reflect_linkage_decls Nghttp2.contractedFiles

theorem decls_eq : Nghttp2.contractedFiles.map tuLinkageDecls = decls := rfl

def index : C99.Proof.LinkageIndex.Tables := reflect_linkage_index decls

theorem index_eq : C99.Proof.LinkageIndex.tables decls = index := rfl

end Nghttp2.Proof.Linkage
