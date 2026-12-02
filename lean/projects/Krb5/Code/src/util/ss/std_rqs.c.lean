import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace Krb5.UtilSs.StdRqs

open C99

c_tu_begin sourceTU "src/util/ss/std_rqs.c"

c_struct _ss_request_entry {
  const char *const * command_names;
  void (*function)(int, const char *const *, int, void *);
  const char *const info_string;
  int flags;
};

c_typedef const struct _ss_request_entry ss_request_entry;

c_struct _ss_request_table {
  int version;
  ss_request_entry * requests;
};

c_typedef const struct _ss_request_table ss_request_table;

c_proto void ss_help(int arg0, const char *const * arg1, int arg2, void * arg3);

c_proto void ss_list_requests(int arg0, const char *const * arg1, int arg2, void * arg3);

c_proto void ss_quit(int arg0, const char *const * arg1, int arg2, void * arg3);

c_global extern ss_request_table ss_std_requests;

c_global static const char *const ssu00001[2] = { ".", (const char *)0 };

c_proto extern void ss_self_identify(int arg0, const char *const * arg1, int arg2, void * arg3);

c_global static const char *const ssu00002[2] = { "help", (const char *)0 };

c_global static const char *const ssu00003[3] = { "list_help", "lh", (const char *)0 };

c_proto extern void ss_unimplemented(int arg0, const char *const * arg1, int arg2, void * arg3);

c_global static const char *const ssu00004[4] = { "list_requests", "lr", "?", (const char *)0 };

c_global static const char *const ssu00005[3] = { "quit", "q", (const char *)0 };

c_global static const char *const ssu00006[3] = { "abbrev", "ab", (const char *)0 };

c_global static const char *const ssu00007[3] = { "execute", "e", (const char *)0 };

c_global static const char *const ssu00008[2] = { "?", (const char *)0 };

c_global static const char *const ssu00009[2] = { "subsystem_name", (const char *)0 };

c_proto extern void ss_subsystem_name(int arg0, const char *const * arg1, int arg2, void * arg3);

c_global static const char *const ssu00010[2] = { "subsystem_version", (const char *)0 };

c_proto extern void ss_subsystem_version(int arg0, const char *const * arg1, int arg2, void * arg3);

c_global static ss_request_entry ssu00011[11] = {
  { ssu00001, ss_self_identify, "Identify the subsystem.", 3 }, { ssu00002, ss_help, "Display info on command or topic.", 0 }, { ssu00003, ss_unimplemented, "List topics for which help is available.", 3 }, { ssu00004, ss_list_requests, "List available commands.", 0 }, { ssu00005, ss_quit, "Leave the subsystem.", 0 }, { ssu00006, ss_unimplemented, "Enable/disable abbreviation processing of request lines.", 3 }, { ssu00007, ss_unimplemented, "Execute a UNIX command line.", 3 }, { ssu00008, ss_unimplemented, "Produce a list of the most commonly used requests.", 3 },
  { ssu00009, ss_subsystem_name, "Return the name of this subsystem.", 1 }, { ssu00010, ss_subsystem_version, "Return the version of this subsystem.", 1 }, { 0, 0, 0, 0 }
};

c_global ss_request_table ss_std_requests = { 2, ssu00011 };

c_tu_end sourceTU

end Krb5.UtilSs.StdRqs
