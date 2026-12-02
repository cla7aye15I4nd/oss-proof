import Brotli.Code.c.common.«context.c»
import Brotli.Code.c.common.«platform.c»
import Brotli.Code.c.dec.«dec_static_init.c»

import Brotli.Code.c.common.«constants.c»
import Brotli.Code.c.dec.«prefix.c»
import Brotli.Code.c.enc.«command.c»
import Brotli.Code.c.enc.«enc_static_init.c»

import Brotli.Code.c.common.«dictionary.c»
import Brotli.Code.c.common.«shared_dictionary.c»
import Brotli.Code.c.common.«transform.c»
import Brotli.Code.c.dec.«bit_reader.c»
import Brotli.Code.c.dec.«decode.c»
import Brotli.Code.c.dec.«huffman.c»
import Brotli.Code.c.dec.«state.c»
import Brotli.Code.c.enc.«backward_references.c»
import Brotli.Code.c.enc.«backward_references_hq.c»
import Brotli.Code.c.enc.«bit_cost.c»
import Brotli.Code.c.enc.«block_splitter.c»
import Brotli.Code.c.enc.«brotli_bit_stream.c»
import Brotli.Code.c.enc.«cluster.c»
import Brotli.Code.c.enc.«compound_dictionary.c»
import Brotli.Code.c.enc.«compress_fragment.c»
import Brotli.Code.c.enc.«compress_fragment_two_pass.c»
import Brotli.Code.c.enc.«dictionary_hash.c»
import Brotli.Code.c.enc.«encode.c»
import Brotli.Code.c.enc.«encoder_dict.c»
import Brotli.Code.c.enc.«entropy_encode.c»
import Brotli.Code.c.enc.«fast_log.c»
import Brotli.Code.c.enc.«histogram.c»
import Brotli.Code.c.enc.«literal_cost.c»
import Brotli.Code.c.enc.«memory.c»
import Brotli.Code.c.enc.«metablock.c»
import Brotli.Code.c.enc.«static_dict.c»
import Brotli.Code.c.enc.«static_dict_lut.c»
import Brotli.Code.c.enc.«utf8_util.c»

namespace Brotli

def contractedFiles : List C99.TU := [Platform.platformTU, DecStaticInit.initTU, Context.contextTU]

def allFiles : List C99.TU := contractedFiles ++
  [Constants.constantsTU, Prefix.prefixTU, Command.commandTU, EncStaticInit.initTU,
   Dictionary.sourceTU,
   SharedDictionary.sourceTU,
   Transform.sourceTU,
   BitReader.sourceTU,
   Decode.sourceTU,
   Huffman.sourceTU,
   State.sourceTU,
   BackwardReferences.sourceTU,
   BackwardReferencesHq.sourceTU,
   BitCost.sourceTU,
   BlockSplitter.sourceTU,
   BrotliBitStream.sourceTU,
   Cluster.sourceTU,
   CompoundDictionary.sourceTU,
   CompressFragment.sourceTU,
   CompressFragmentTwoPass.sourceTU,
   DictionaryHash.sourceTU,
   Encode.sourceTU,
   EncoderDict.sourceTU,
   EntropyEncode.sourceTU,
   FastLog.sourceTU,
   Histogram.sourceTU,
   LiteralCost.sourceTU,
   Memory.sourceTU,
   Metablock.sourceTU,
   StaticDict.sourceTU,
   StaticDictLut.sourceTU,
   Utf8Util.sourceTU]

def allContracts : List (C99.FnContract Unit) :=
  Platform.platformTUContracts ++ DecStaticInit.initTUContracts

end Brotli
