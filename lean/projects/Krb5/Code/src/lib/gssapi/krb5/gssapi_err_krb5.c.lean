import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace Krb5.LibGssapiKrb5.GssapiErrKrb5

open C99

c_tu_begin sourceTU "src/lib/gssapi/krb5/gssapi_err_krb5.c"

c_proto extern void initialize_k5g_error_table(void);

c_typedef const char * ncptr;

c_global static const ncptr text[19] = {
  ("Principal in credential cache does not match desired name"), ("No principal in keytab matches desired name"), ("Credential cache has no TGT"), ("Authenticator has no subkey"), ("Context is already fully established"), ("Unknown signature type in token"), ("Invalid field length in token"), ("Attempt to use incomplete security context"),
  ("Bad magic number for krb5_gss_ctx_id_t"), ("Bad magic number for krb5_gss_cred_id_t"), ("Bad magic number for krb5_gss_enc_desc"), ("Sequence number in token is corrupt"), ("Credential cache is empty"), ("Acceptor and Initiator share no checksum types"), ("Requested lucid context version not supported"), ("PRF input too long"),
  ("Bad magic number for iakerb_ctx_id_t"), "mit-krb5", 0
};

c_typedef long errcode_t;

c_struct error_table {
  const char *const * msgs;
  long base;
  unsigned int n_msgs;
};

c_proto extern errcode_t add_error_table(const struct error_table * arg0);

c_global const struct error_table et_k5g_error_table = { text, 39756032L, 17 };

c_fn void initialize_k5g_error_table(void) {
  (void)add_error_table(&et_k5g_error_table);
}

c_tu_end sourceTU

end Krb5.LibGssapiKrb5.GssapiErrKrb5
