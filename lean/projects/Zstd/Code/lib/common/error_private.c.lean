import Zstd.Code.lib.«zstd_errors.h»
import Zstd.Contract

/-! The default error-string table from zstd. See `patches/ZSTD-LICENSE`. -/
namespace Zstd.ErrorStrings
open C99 Machine
c_spec_lib C99.Spec

c_tu_begin errorTU "lib/common/error_private.c"
c_include_local "../zstd_errors.h"
c_typedef ZSTD_ErrorCode ERR_enum;
c_proto const char *ERR_getErrorString(ERR_enum code);

c_fn const char *ERR_getErrorString(ERR_enum code)
  requires true;
  ensures cstring(ret);
{
  static const char * const notErrorCode = "Unspecified error code";
  switch (code) {
  case ZSTD_error_no_error: return "No error detected";
  case ZSTD_error_GENERIC: return "Error (generic)";
  case ZSTD_error_prefix_unknown: return "Unknown frame descriptor";
  case ZSTD_error_version_unsupported: return "Version not supported";
  case ZSTD_error_frameParameter_unsupported: return "Unsupported frame parameter";
  case ZSTD_error_frameParameter_windowTooLarge: return "Frame requires too much memory for decoding";
  case ZSTD_error_corruption_detected: return "Data corruption detected";
  case ZSTD_error_checksum_wrong: return "Restored data doesn't match checksum";
  case ZSTD_error_literals_headerWrong: return "Header of Literals' block doesn't respect format specification";
  case ZSTD_error_parameter_unsupported: return "Unsupported parameter";
  case ZSTD_error_parameter_combination_unsupported: return "Unsupported combination of parameters";
  case ZSTD_error_parameter_outOfBound: return "Parameter is out of bound";
  case ZSTD_error_init_missing: return "Context should be init first";
  case ZSTD_error_memory_allocation: return "Allocation error : not enough memory";
  case ZSTD_error_workSpace_tooSmall: return "workSpace buffer is not large enough";
  case ZSTD_error_stage_wrong: return "Operation not authorized at current processing stage";
  case ZSTD_error_tableLog_tooLarge: return "tableLog requires too much memory : unsupported";
  case ZSTD_error_maxSymbolValue_tooLarge: return "Unsupported max Symbol Value : too large";
  case ZSTD_error_maxSymbolValue_tooSmall: return "Specified maxSymbolValue is too small";
  case ZSTD_error_cannotProduce_uncompressedBlock: return "This mode cannot generate an uncompressed block";
  case ZSTD_error_stabilityCondition_notRespected: return "pledged buffer stability condition is not respected";
  case ZSTD_error_dictionary_corrupted: return "Dictionary is corrupted";
  case ZSTD_error_dictionary_wrong: return "Dictionary mismatch";
  case ZSTD_error_dictionaryCreation_failed: return "Cannot create Dictionary from provided samples";
  case ZSTD_error_dstSize_tooSmall: return "Destination buffer is too small";
  case ZSTD_error_srcSize_wrong: return "Src size is incorrect";
  case ZSTD_error_dstBuffer_null: return "Operation on NULL destination buffer";
  case ZSTD_error_noForwardProgress_destFull: return "Operation made no progress over multiple calls, due to output buffer being full";
  case ZSTD_error_noForwardProgress_inputEmpty: return "Operation made no progress over multiple calls, due to input being empty";
  case ZSTD_error_frameIndex_tooLarge: return "Frame index is too large";
  case ZSTD_error_seekableIO: return "An I/O error occurred when reading/seeking";
  case ZSTD_error_dstBuffer_wrong: return "Destination buffer is wrong";
  case ZSTD_error_srcBuffer_wrong: return "Source buffer is wrong";
  case ZSTD_error_sequenceProducer_failed: return "Block-level external sequence producer returned an error code";
  case ZSTD_error_externalSequences_invalid: return "External sequences are not valid";
  case ZSTD_error_maxCode:
  default: return notErrorCode;
  }
}
c_tu_end errorTU

end Zstd.ErrorStrings
