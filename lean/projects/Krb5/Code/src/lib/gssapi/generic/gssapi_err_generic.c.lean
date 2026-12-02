import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace Krb5.LibGssapiGeneric.GssapiErrGeneric

open C99

c_tu_begin sourceTU "src/lib/gssapi/generic/gssapi_err_generic.c"

c_proto extern void initialize_ggss_error_table(void);

c_typedef const char * ncptr;

c_global static const ncptr text[22] = {
  ("No @ in SERVICE-NAME name string"), ("STRING-UID-NAME contains nondigits"), ("UID does not resolve to username"), ("Validation error"), ("Couldn't allocate gss_buffer_t data"), ("Message context invalid"), ("Buffer is the wrong size"), ("Credential usage type is unknown"),
  ("Unknown quality of protection specified"), ("Local host name could not be determined"), ("Hostname in SERVICE-NAME string could not be canonicalized"), ("Mechanism is incorrect"), ("Token header is malformed or corrupt"), ("Packet was replayed in wrong direction"), ("Token is missing data"), ("Token was reflected"),
  ("Received token ID does not match expected token ID"), ("The given credential's usage does not match the requested usage"), ("Storing of acceptor credentials is not supported by the mechanism"), ("Storing of non-default credentials is not supported by the mechanism"), "mit-krb5", 0
};

c_typedef long errcode_t;

c_struct error_table {
  const char *const * msgs;
  long base;
  unsigned int n_msgs;
};

c_proto extern errcode_t add_error_table(const struct error_table * arg0);

c_global const struct error_table et_ggss_error_table = { text, -2045022976L, 20 };

c_fn void initialize_ggss_error_table(void) {
  (void)add_error_table(&et_ggss_error_table);
}

c_tu_end sourceTU

end Krb5.LibGssapiGeneric.GssapiErrGeneric
