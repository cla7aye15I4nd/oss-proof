import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace Krb5.LibKrb5ErrorTables.Asn1Err

open C99

c_tu_begin sourceTU "src/lib/krb5/error_tables/asn1_err.c"

c_proto extern void initialize_asn1_error_table(void);

c_typedef const char * ncptr;

c_global static const ncptr text[16] = {
  ("ASN.1 failed call to system time library"), ("ASN.1 structure is missing a required field"), ("ASN.1 unexpected field number"), ("ASN.1 type numbers are inconsistent"), ("ASN.1 value too large"), ("ASN.1 encoding ended unexpectedly"), ("ASN.1 identifier doesn't match expected value"), ("ASN.1 length doesn't match expected value"),
  ("ASN.1 badly-formatted encoding"), ("ASN.1 parse error"), ("ASN.1 bad return from gmtime"), ("ASN.1 indefinite encoding"), ("ASN.1 missing expected EOC"), ("ASN.1 object omitted in sequence"), "mit-krb5", 0
};

c_typedef long errcode_t;

c_struct error_table {
  const char *const * msgs;
  long base;
  unsigned int n_msgs;
};

c_proto extern errcode_t add_error_table(const struct error_table * arg0);

c_global const struct error_table et_asn1_error_table = { text, 1859794432L, 14 };

c_fn void initialize_asn1_error_table(void) {
  (void)add_error_table(&et_asn1_error_table);
}

c_tu_end sourceTU

end Krb5.LibKrb5ErrorTables.Asn1Err
