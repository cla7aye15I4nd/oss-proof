import C99.Tool
import Brotli.Safety

namespace Brotli.Tool

def project : C99.Tool.Project where
  name := "brotli"
  files := Brotli.allFiles
  audit := {
    name := "brotli"
    root := `Brotli
    proofRoot := `Brotli.Proof
    goal := ``Brotli.Spec.Goal.safety
    proof := `Brotli.Proof.safety
    projectDir := "lean/projects/Brotli"
    statementFiles := ["lean/framework/C99/ContractSafety.lean", "lean/projects/Brotli/Contract.lean", "lean/projects/Brotli/Safety.lean"]
    statementModules := [`Brotli.Safety, `Brotli.Contract]
    maxStatementLoc := 100
    codeFiles := [
      "lean/projects/Brotli.lean",
      "lean/projects/Brotli/Code/c/common/context.c.lean",
      "lean/projects/Brotli/Code/c/common/platform.c.lean",
      "lean/projects/Brotli/Code/c/dec/dec_static_init.c.lean",
      "lean/projects/Brotli/Code/c/common/constants.c.lean",
      "lean/projects/Brotli/Code/c/dec/prefix.c.lean",
      "lean/projects/Brotli/Code/c/enc/command.c.lean",
      "lean/projects/Brotli/Code/c/enc/enc_static_init.c.lean",
      "lean/projects/Brotli/Code/c/common/dictionary.c.lean",
      "lean/projects/Brotli/Code/c/common/shared_dictionary.c.lean",
      "lean/projects/Brotli/Code/c/common/transform.c.lean",
      "lean/projects/Brotli/Code/c/dec/bit_reader.c.lean",
      "lean/projects/Brotli/Code/c/dec/decode.c.lean",
      "lean/projects/Brotli/Code/c/dec/huffman.c.lean",
      "lean/projects/Brotli/Code/c/dec/state.c.lean",
      "lean/projects/Brotli/Code/c/enc/backward_references.c.lean",
      "lean/projects/Brotli/Code/c/enc/backward_references_hq.c.lean",
      "lean/projects/Brotli/Code/c/enc/bit_cost.c.lean",
      "lean/projects/Brotli/Code/c/enc/block_splitter.c.lean",
      "lean/projects/Brotli/Code/c/enc/brotli_bit_stream.c.lean",
      "lean/projects/Brotli/Code/c/enc/cluster.c.lean",
      "lean/projects/Brotli/Code/c/enc/compound_dictionary.c.lean",
      "lean/projects/Brotli/Code/c/enc/compress_fragment.c.lean",
      "lean/projects/Brotli/Code/c/enc/compress_fragment_two_pass.c.lean",
      "lean/projects/Brotli/Code/c/enc/dictionary_hash.c.lean",
      "lean/projects/Brotli/Code/c/enc/encode.c.lean",
      "lean/projects/Brotli/Code/c/enc/encoder_dict.c.lean",
      "lean/projects/Brotli/Code/c/enc/entropy_encode.c.lean",
      "lean/projects/Brotli/Code/c/enc/fast_log.c.lean",
      "lean/projects/Brotli/Code/c/enc/histogram.c.lean",
      "lean/projects/Brotli/Code/c/enc/literal_cost.c.lean",
      "lean/projects/Brotli/Code/c/enc/memory.c.lean",
      "lean/projects/Brotli/Code/c/enc/metablock.c.lean",
      "lean/projects/Brotli/Code/c/enc/static_dict.c.lean",
      "lean/projects/Brotli/Code/c/enc/static_dict_lut.c.lean",
      "lean/projects/Brotli/Code/c/enc/utf8_util.c.lean"]
    forbiddenTokens := ["BrotliDefaultAllocFunc", "BrotliDefaultFreeFunc"] }

end Brotli.Tool

def main (args : List String) : IO UInt32 := C99.Tool.main Brotli.Tool.project args
