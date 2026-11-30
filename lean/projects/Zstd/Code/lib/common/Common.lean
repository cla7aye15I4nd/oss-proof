-- upstream-unit: zstd lib/common/zstd_common.c
import C99.DSL.Code
import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace Zstd.Code.lib.common.Common

open C99

c_tu_begin sourceTU "zstd_common.c"


c_typedef enum { ZSTD_error_no_error = 0, ZSTD_error_GENERIC = 1, ZSTD_error_prefix_unknown = 10, ZSTD_error_version_unsupported = 12, ZSTD_error_frameParameter_unsupported = 14, ZSTD_error_frameParameter_windowTooLarge = 16, ZSTD_error_corruption_detected = 20, ZSTD_error_checksum_wrong = 22, ZSTD_error_literals_headerWrong = 24, ZSTD_error_dictionary_corrupted = 30, ZSTD_error_dictionary_wrong = 32, ZSTD_error_dictionaryCreation_failed = 34, ZSTD_error_parameter_unsupported = 40, ZSTD_error_parameter_combination_unsupported = 41, ZSTD_error_parameter_outOfBound = 42, ZSTD_error_tableLog_tooLarge = 44, ZSTD_error_maxSymbolValue_tooLarge = 46, ZSTD_error_maxSymbolValue_tooSmall = 48, ZSTD_error_cannotProduce_uncompressedBlock = 49, ZSTD_error_stabilityCondition_notRespected = 50, ZSTD_error_stage_wrong = 60, ZSTD_error_init_missing = 62, ZSTD_error_memory_allocation = 64, ZSTD_error_workSpace_tooSmall = 66, ZSTD_error_dstSize_tooSmall = 70, ZSTD_error_srcSize_wrong = 72, ZSTD_error_dstBuffer_null = 74, ZSTD_error_noForwardProgress_destFull = 80, ZSTD_error_noForwardProgress_inputEmpty = 82, ZSTD_error_frameIndex_tooLarge = 100, ZSTD_error_seekableIO = 102, ZSTD_error_dstBuffer_wrong = 104, ZSTD_error_srcBuffer_wrong = 105, ZSTD_error_sequenceProducer_failed = 106, ZSTD_error_externalSequences_invalid = 107, ZSTD_error_maxCode = 120 } ZSTD_ErrorCode;

c_typedef unsigned long size_t;

c_typedef ZSTD_ErrorCode ERR_enum;

#[unproved]
c_fn static unsigned int ERR_isError(size_t code) {
  return (code > ((size_t)-ZSTD_error_maxCode));
}

abbrev «ERR_isError» := sourceTU_fn_ERR_isError

#[unproved]
c_fn static ERR_enum ERR_getErrorCode(size_t code) {
  if (!ERR_isError(code))
    return (ERR_enum)0;
  return (ERR_enum)(0 - code);
}

abbrev «ERR_getErrorCode» := sourceTU_fn_ERR_getErrorCode

c_proto const char * ERR_getErrorString(ERR_enum code);

#[unproved]
c_fn static const char * ERR_getErrorName(size_t code) {
  return ERR_getErrorString(ERR_getErrorCode(code));
}

abbrev «ERR_getErrorName» := sourceTU_fn_ERR_getErrorName

#[unproved]
c_fn unsigned int ZSTD_versionNumber(void) {
  return (1 * 100 * 100 + 6 * 100 + 0);
}

abbrev «ZSTD_versionNumber» := sourceTU_fn_ZSTD_versionNumber

#[unproved]
c_fn const char * ZSTD_versionString(void) {
  return "1.6.0";
}

abbrev «ZSTD_versionString» := sourceTU_fn_ZSTD_versionString

#[unproved]
c_fn unsigned int ZSTD_isError(size_t code) {
  return ERR_isError(code);
}

abbrev «ZSTD_isError» := sourceTU_fn_ZSTD_isError

#[unproved]
c_fn const char * ZSTD_getErrorName(size_t code) {
  return ERR_getErrorName(code);
}

abbrev «ZSTD_getErrorName» := sourceTU_fn_ZSTD_getErrorName

#[unproved]
c_fn ZSTD_ErrorCode ZSTD_getErrorCode(size_t code) {
  return ERR_getErrorCode(code);
}

abbrev «ZSTD_getErrorCode» := sourceTU_fn_ZSTD_getErrorCode

#[unproved]
c_fn const char * ZSTD_getErrorString(ZSTD_ErrorCode code) {
  return ERR_getErrorString(code);
}

abbrev «ZSTD_getErrorString» := sourceTU_fn_ZSTD_getErrorString

#[unproved]
c_fn int ZSTD_isDeterministicBuild(void) {
  return 1;
}

abbrev «ZSTD_isDeterministicBuild» := sourceTU_fn_ZSTD_isDeterministicBuild

c_tu_end sourceTU

end Zstd.Code.lib.common.Common
