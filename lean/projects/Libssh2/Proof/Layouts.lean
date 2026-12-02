import Libssh2.Safety

set_option maxRecDepth 200000
set_option maxHeartbeats 8000000

namespace Libssh2.Proof

open C99 C99.Sem

abbrev baseProg : Prog := progOfTUs Libssh2.contractedFiles

theorem sz_session : sizeofTy baseProg.tags (.structTy "_LIBSSH2_SESSION") = 82944 := by cbv
theorem al_session : alignofTy baseProg.tags (.structTy "_LIBSSH2_SESSION") = 8 := by cbv
theorem fl_session_abstract : fieldLayout? baseProg.tags (.structTy "_LIBSSH2_SESSION") "abstract" = some (0, .ptr .void) := by cbv
theorem fl_session_state : fieldLayout? baseProg.tags (.structTy "_LIBSSH2_SESSION") "state" = some (128, .int .i32) := by cbv
theorem fl_session_flag : fieldLayout? baseProg.tags (.structTy "_LIBSSH2_SESSION") "flag" = some (132, .structTy "flags") := by cbv
theorem fl_flags_sigpipe : fieldLayout? baseProg.tags (.structTy "flags") "sigpipe" = some (0, .int .i32) := by cbv
theorem fl_flags_compress : fieldLayout? baseProg.tags (.structTy "flags") "compress" = some (4, .int .i32) := by cbv
theorem fl_flags_quote_paths : fieldLayout? baseProg.tags (.structTy "flags") "quote_paths" = some (8, .int .i32) := by cbv
theorem fl_session_api_block_mode : fieldLayout? baseProg.tags (.structTy "_LIBSSH2_SESSION") "api_block_mode" = some (172, .int .i32) := by cbv
theorem fl_session_api_timeout_ms : fieldLayout? baseProg.tags (.structTy "_LIBSSH2_SESSION") "api_timeout_ms" = some (176, .int .i64) := by cbv
theorem fl_session_remote : fieldLayout? baseProg.tags (.structTy "_LIBSSH2_SESSION") "remote" = some (296, .structTy "endpoint_data") := by cbv
theorem fl_endpoint_banner : fieldLayout? baseProg.tags (.structTy "endpoint_data") "banner" = some (0, .ptr (.int .i8)) := by cbv
theorem fl_session_socket_block_directions : fieldLayout? baseProg.tags (.structTy "_LIBSSH2_SESSION") "socket_block_directions" = some (584, .int .i32) := by cbv
theorem fl_session_err_code : fieldLayout? baseProg.tags (.structTy "_LIBSSH2_SESSION") "err_code" = some (600, .int .i32) := by cbv
theorem fl_session_keepalive_interval : fieldLayout? baseProg.tags (.structTy "_LIBSSH2_SESSION") "keepalive_interval" = some (82912, .typedef "libssh2_int64_t" (.typedef "long long" (.int .i64))) := by cbv
theorem fl_session_keepalive_want_reply : fieldLayout? baseProg.tags (.structTy "_LIBSSH2_SESSION") "keepalive_want_reply" = some (82920, .int .i32) := by cbv
theorem fl_session_packet_read_timeout : fieldLayout? baseProg.tags (.structTy "_LIBSSH2_SESSION") "packet_read_timeout" = some (82936, .typedef "libssh2_int64_t" (.typedef "long long" (.int .i64))) := by cbv

theorem sz_channel : sizeofTy baseProg.tags (.structTy "_LIBSSH2_CHANNEL") = 792 := by cbv
theorem al_channel : alignofTy baseProg.tags (.structTy "_LIBSSH2_CHANNEL") = 8 := by cbv
theorem fl_channel_exit_status : fieldLayout? baseProg.tags (.structTy "_LIBSSH2_CHANNEL") "exit_status" = some (40, .int .i32) := by cbv
theorem fl_channel_exit_status_received : fieldLayout? baseProg.tags (.structTy "_LIBSSH2_CHANNEL") "exit_status_received" = some (44, .int .i32) := by cbv
theorem fl_channel_local : fieldLayout? baseProg.tags (.structTy "_LIBSSH2_CHANNEL") "local" = some (56, .structTy "channel_data") := by cbv
theorem fl_channel_data_win_init : fieldLayout? baseProg.tags (.structTy "channel_data") "window_size_initial" = some (4, .typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))) := by cbv
theorem fl_channel_data_win_size : fieldLayout? baseProg.tags (.structTy "channel_data") "window_size" = some (8, .typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))) := by cbv

theorem sz_sftp : sizeofTy baseProg.tags (.structTy "_LIBSSH2_SFTP") = 384 := by cbv
theorem al_sftp : alignofTy baseProg.tags (.structTy "_LIBSSH2_SFTP") = 8 := by cbv
theorem fl_sftp_channel : fieldLayout? baseProg.tags (.structTy "_LIBSSH2_SFTP") "channel" = some (0, .ptr (.typedef "LIBSSH2_CHANNEL" (.structTy "_LIBSSH2_CHANNEL"))) := by cbv
theorem fl_sftp_last_errno : fieldLayout? baseProg.tags (.structTy "_LIBSSH2_SFTP") "last_errno" = some (72, .typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))) := by cbv

theorem sz_sftp_handle : sizeofTy baseProg.tags (.structTy "_LIBSSH2_SFTP_HANDLE") = 4232 := by cbv
theorem al_sftp_handle : alignofTy baseProg.tags (.structTy "_LIBSSH2_SFTP_HANDLE") = 8 := by cbv
theorem fl_sftp_handle_u : fieldLayout? baseProg.tags (.structTy "_LIBSSH2_SFTP_HANDLE") "u" = some (4144, .unionTy "ssh2_sftp_handle_data") := by cbv
theorem fl_sftp_handle_u_file : fieldLayout? baseProg.tags (.unionTy "ssh2_sftp_handle_data") "file" = some (0, .structTy "ssh2_sftp_handle_file_data") := by cbv
theorem fl_sftp_handle_file_offset : fieldLayout? baseProg.tags (.structTy "ssh2_sftp_handle_file_data") "offset" = some (0, .typedef "libssh2_uint64_t" (.typedef "unsigned long long" (.int .u64))) := by cbv

theorem sz_agent : sizeofTy baseProg.tags (.structTy "_LIBSSH2_AGENT") = 104 := by cbv
theorem al_agent : alignofTy baseProg.tags (.structTy "_LIBSSH2_AGENT") = 8 := by cbv
theorem fl_agent_path : fieldLayout? baseProg.tags (.structTy "_LIBSSH2_AGENT") "identity_agent_path" = some (96, .ptr (.int .i8)) := by cbv

theorem sz_list_head : sizeofTy baseProg.tags (.structTy "list_head") = 16 := by cbv
theorem al_list_head : alignofTy baseProg.tags (.structTy "list_head") = 8 := by cbv
theorem fl_list_head_last : fieldLayout? baseProg.tags (.structTy "list_head") "last" = some (0, .ptr (.structTy "list_node")) := by cbv
theorem fl_list_head_first : fieldLayout? baseProg.tags (.structTy "list_head") "first" = some (8, .ptr (.structTy "list_node")) := by cbv

theorem sz_list_node : sizeofTy baseProg.tags (.structTy "list_node") = 24 := by cbv
theorem al_list_node : alignofTy baseProg.tags (.structTy "list_node") = 8 := by cbv
theorem fl_list_node_next : fieldLayout? baseProg.tags (.structTy "list_node") "next" = some (0, .ptr (.structTy "list_node")) := by cbv
theorem fl_list_node_prev : fieldLayout? baseProg.tags (.structTy "list_node") "prev" = some (8, .ptr (.structTy "list_node")) := by cbv

end Libssh2.Proof
