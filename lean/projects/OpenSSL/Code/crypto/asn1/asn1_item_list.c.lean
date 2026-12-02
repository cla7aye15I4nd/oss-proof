import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.CryptoAsn1.Asn1ItemList

open C99

c_tu_begin sourceTU "crypto/asn1/asn1_item_list.c"


c_typedef unsigned long size_t;

c_pp "extern int strcmp(const char *, const char *) __attribute__((nothrow, pure, nonnull(1, 2)));"
c_proto extern int strcmp(const char * __s1, const char * __s2);

c_fwd struct ASN1_ITEM_st;

c_typedef struct ASN1_ITEM_st ASN1_ITEM;

c_fwd struct ASN1_TEMPLATE_st;

c_typedef struct ASN1_TEMPLATE_st ASN1_TEMPLATE;

c_typedef_fn const ASN1_ITEM * ASN1_ITEM_EXP(void);

c_proto extern const ASN1_ITEM * ASN1_SEQUENCE_ANY_it(void);

c_proto extern const ASN1_ITEM * ASN1_SET_ANY_it(void);

c_proto extern const ASN1_ITEM * ASN1_ANY_it(void);

c_proto extern const ASN1_ITEM * ASN1_OBJECT_it(void);

c_proto extern const ASN1_ITEM * ASN1_BIT_STRING_it(void);

c_proto extern const ASN1_ITEM * ASN1_INTEGER_it(void);

c_proto extern const ASN1_ITEM * ASN1_ENUMERATED_it(void);

c_proto extern const ASN1_ITEM * ASN1_OCTET_STRING_it(void);

c_proto extern const ASN1_ITEM * ASN1_VISIBLESTRING_it(void);

c_proto extern const ASN1_ITEM * ASN1_UNIVERSALSTRING_it(void);

c_proto extern const ASN1_ITEM * ASN1_UTF8STRING_it(void);

c_proto extern const ASN1_ITEM * ASN1_NULL_it(void);

c_proto extern const ASN1_ITEM * ASN1_BMPSTRING_it(void);

c_proto extern const ASN1_ITEM * ASN1_PRINTABLE_it(void);

c_proto extern const ASN1_ITEM * DIRECTORYSTRING_it(void);

c_proto extern const ASN1_ITEM * DISPLAYTEXT_it(void);

c_proto extern const ASN1_ITEM * ASN1_PRINTABLESTRING_it(void);

c_proto extern const ASN1_ITEM * ASN1_T61STRING_it(void);

c_proto extern const ASN1_ITEM * ASN1_IA5STRING_it(void);

c_proto extern const ASN1_ITEM * ASN1_GENERALSTRING_it(void);

c_proto extern const ASN1_ITEM * ASN1_UTCTIME_it(void);

c_proto extern const ASN1_ITEM * ASN1_GENERALIZEDTIME_it(void);

c_proto extern const ASN1_ITEM * ASN1_TIME_it(void);

c_proto extern const ASN1_ITEM * ASN1_OCTET_STRING_NDEF_it(void);

c_struct ASN1_TEMPLATE_st {
  unsigned long flags;
  long tag;
  unsigned long offset;
  const char * field_name;
  ASN1_ITEM_EXP * item;
};

c_struct ASN1_ITEM_st {
  char itype;
  long utype;
  const ASN1_TEMPLATE * templates;
  long tcount;
  const void * funcs;
  long size;
  const char * sname;
};

c_proto extern const ASN1_ITEM * ASN1_BOOLEAN_it(void);

c_proto extern const ASN1_ITEM * ASN1_TBOOLEAN_it(void);

c_proto extern const ASN1_ITEM * ASN1_FBOOLEAN_it(void);

c_proto extern const ASN1_ITEM * ASN1_SEQUENCE_it(void);

c_proto extern const ASN1_ITEM * CBIGNUM_it(void);

c_proto extern const ASN1_ITEM * BIGNUM_it(void);

c_proto extern const ASN1_ITEM * INT32_it(void);

c_proto extern const ASN1_ITEM * ZINT32_it(void);

c_proto extern const ASN1_ITEM * UINT32_it(void);

c_proto extern const ASN1_ITEM * ZUINT32_it(void);

c_proto extern const ASN1_ITEM * INT64_it(void);

c_proto extern const ASN1_ITEM * ZINT64_it(void);

c_proto extern const ASN1_ITEM * UINT64_it(void);

c_proto extern const ASN1_ITEM * ZUINT64_it(void);

c_proto extern const ASN1_ITEM * LONG_it(void);

c_proto extern const ASN1_ITEM * ZLONG_it(void);

c_proto extern const ASN1_ITEM * ECPKPARAMETERS_it(void);

c_proto extern const ASN1_ITEM * ECPARAMETERS_it(void);

c_proto extern const ASN1_ITEM * RSAPublicKey_it(void);

c_proto extern const ASN1_ITEM * RSAPrivateKey_it(void);

c_proto extern const ASN1_ITEM * RSA_PSS_PARAMS_it(void);

c_proto extern const ASN1_ITEM * RSA_OAEP_PARAMS_it(void);

c_proto extern const ASN1_ITEM * DHparams_it(void);

c_proto extern const ASN1_ITEM * PKCS7_ISSUER_AND_SERIAL_it(void);

c_proto extern const ASN1_ITEM * PKCS7_SIGNER_INFO_it(void);

c_proto extern const ASN1_ITEM * PKCS7_RECIP_INFO_it(void);

c_proto extern const ASN1_ITEM * PKCS7_SIGNED_it(void);

c_proto extern const ASN1_ITEM * PKCS7_ENC_CONTENT_it(void);

c_proto extern const ASN1_ITEM * PKCS7_ENVELOPE_it(void);

c_proto extern const ASN1_ITEM * PKCS7_SIGN_ENVELOPE_it(void);

c_proto extern const ASN1_ITEM * PKCS7_DIGEST_it(void);

c_proto extern const ASN1_ITEM * PKCS7_ENCRYPT_it(void);

c_proto extern const ASN1_ITEM * PKCS7_it(void);

c_proto extern const ASN1_ITEM * PKCS7_ATTR_SIGN_it(void);

c_proto extern const ASN1_ITEM * PKCS7_ATTR_VERIFY_it(void);

c_proto extern const ASN1_ITEM * X509_ALGOR_it(void);

c_proto extern const ASN1_ITEM * X509_ALGORS_it(void);

c_proto extern const ASN1_ITEM * X509_VAL_it(void);

c_proto extern const ASN1_ITEM * X509_PUBKEY_it(void);

c_proto extern const ASN1_ITEM * X509_SIG_it(void);

c_proto extern const ASN1_ITEM * X509_REQ_INFO_it(void);

c_proto extern const ASN1_ITEM * X509_REQ_it(void);

c_proto extern const ASN1_ITEM * X509_ATTRIBUTE_it(void);

c_proto extern const ASN1_ITEM * X509_EXTENSION_it(void);

c_proto extern const ASN1_ITEM * X509_EXTENSIONS_it(void);

c_proto extern const ASN1_ITEM * X509_NAME_ENTRY_it(void);

c_proto extern const ASN1_ITEM * X509_NAME_it(void);

c_proto extern const ASN1_ITEM * X509_CINF_it(void);

c_proto extern const ASN1_ITEM * X509_it(void);

c_proto extern const ASN1_ITEM * X509_CERT_AUX_it(void);

c_proto extern const ASN1_ITEM * X509_REVOKED_it(void);

c_proto extern const ASN1_ITEM * X509_CRL_INFO_it(void);

c_proto extern const ASN1_ITEM * X509_CRL_it(void);

c_proto extern const ASN1_ITEM * NETSCAPE_SPKI_it(void);

c_proto extern const ASN1_ITEM * NETSCAPE_SPKAC_it(void);

c_proto extern const ASN1_ITEM * NETSCAPE_CERT_SEQUENCE_it(void);

c_proto extern const ASN1_ITEM * PBEPARAM_it(void);

c_proto extern const ASN1_ITEM * PBE2PARAM_it(void);

c_proto extern const ASN1_ITEM * PBKDF2PARAM_it(void);

c_proto extern const ASN1_ITEM * SCRYPT_PARAMS_it(void);

c_proto extern const ASN1_ITEM * PKCS8_PRIV_KEY_INFO_it(void);

c_proto extern const ASN1_ITEM * PROXY_POLICY_it(void);

c_proto extern const ASN1_ITEM * PROXY_CERT_INFO_EXTENSION_it(void);

c_proto extern const ASN1_ITEM * BASIC_CONSTRAINTS_it(void);

c_proto extern const ASN1_ITEM * SXNET_it(void);

c_proto extern const ASN1_ITEM * SXNETID_it(void);

c_proto extern const ASN1_ITEM * ISSUER_SIGN_TOOL_it(void);

c_proto extern const ASN1_ITEM * AUTHORITY_KEYID_it(void);

c_proto extern const ASN1_ITEM * PKEY_USAGE_PERIOD_it(void);

c_proto extern const ASN1_ITEM * GENERAL_NAME_it(void);

c_proto extern const ASN1_ITEM * GENERAL_NAMES_it(void);

c_proto extern const ASN1_ITEM * OTHERNAME_it(void);

c_proto extern const ASN1_ITEM * EDIPARTYNAME_it(void);

c_proto extern const ASN1_ITEM * EXTENDED_KEY_USAGE_it(void);

c_proto extern const ASN1_ITEM * CERTIFICATEPOLICIES_it(void);

c_proto extern const ASN1_ITEM * POLICYINFO_it(void);

c_proto extern const ASN1_ITEM * POLICYQUALINFO_it(void);

c_proto extern const ASN1_ITEM * USERNOTICE_it(void);

c_proto extern const ASN1_ITEM * NOTICEREF_it(void);

c_proto extern const ASN1_ITEM * CRL_DIST_POINTS_it(void);

c_proto extern const ASN1_ITEM * DIST_POINT_it(void);

c_proto extern const ASN1_ITEM * DIST_POINT_NAME_it(void);

c_proto extern const ASN1_ITEM * ISSUING_DIST_POINT_it(void);

c_proto extern const ASN1_ITEM * ACCESS_DESCRIPTION_it(void);

c_proto extern const ASN1_ITEM * AUTHORITY_INFO_ACCESS_it(void);

c_proto extern const ASN1_ITEM * POLICY_MAPPING_it(void);

c_proto extern const ASN1_ITEM * POLICY_MAPPINGS_it(void);

c_proto extern const ASN1_ITEM * GENERAL_SUBTREE_it(void);

c_proto extern const ASN1_ITEM * NAME_CONSTRAINTS_it(void);

c_proto extern const ASN1_ITEM * POLICY_CONSTRAINTS_it(void);

c_proto extern const ASN1_ITEM * ASRange_it(void);

c_proto extern const ASN1_ITEM * ASIdOrRange_it(void);

c_proto extern const ASN1_ITEM * ASIdentifierChoice_it(void);

c_proto extern const ASN1_ITEM * ASIdentifiers_it(void);

c_proto extern const ASN1_ITEM * IPAddressRange_it(void);

c_proto extern const ASN1_ITEM * IPAddressOrRange_it(void);

c_proto extern const ASN1_ITEM * IPAddressChoice_it(void);

c_proto extern const ASN1_ITEM * IPAddressFamily_it(void);

c_proto extern const ASN1_ITEM * CMS_EnvelopedData_it(void);

c_proto extern const ASN1_ITEM * CMS_ContentInfo_it(void);

c_proto extern const ASN1_ITEM * CMS_ReceiptRequest_it(void);

c_proto extern const ASN1_ITEM * OCSP_SINGLERESP_it(void);

c_proto extern const ASN1_ITEM * OCSP_CERTSTATUS_it(void);

c_proto extern const ASN1_ITEM * OCSP_REVOKEDINFO_it(void);

c_proto extern const ASN1_ITEM * OCSP_BASICRESP_it(void);

c_proto extern const ASN1_ITEM * OCSP_RESPDATA_it(void);

c_proto extern const ASN1_ITEM * OCSP_RESPID_it(void);

c_proto extern const ASN1_ITEM * OCSP_RESPONSE_it(void);

c_proto extern const ASN1_ITEM * OCSP_RESPBYTES_it(void);

c_proto extern const ASN1_ITEM * OCSP_ONEREQ_it(void);

c_proto extern const ASN1_ITEM * OCSP_CERTID_it(void);

c_proto extern const ASN1_ITEM * OCSP_REQUEST_it(void);

c_proto extern const ASN1_ITEM * OCSP_SIGNATURE_it(void);

c_proto extern const ASN1_ITEM * OCSP_REQINFO_it(void);

c_proto extern const ASN1_ITEM * OCSP_CRLID_it(void);

c_proto extern const ASN1_ITEM * OCSP_SERVICELOC_it(void);

c_proto extern const ASN1_ITEM * PKCS12_it(void);

c_proto extern const ASN1_ITEM * PKCS12_MAC_DATA_it(void);

c_proto extern const ASN1_ITEM * PKCS12_SAFEBAG_it(void);

c_proto extern const ASN1_ITEM * PKCS12_BAGS_it(void);

c_proto extern const ASN1_ITEM * PKCS12_SAFEBAGS_it(void);

c_proto extern const ASN1_ITEM * PKCS12_AUTHSAFES_it(void);

c_proto extern const ASN1_ITEM * X509_ACERT_it(void);

c_global static ASN1_ITEM_EXP * asn1_item_list[147] = {
  (ACCESS_DESCRIPTION_it), (ASIdOrRange_it), (ASIdentifierChoice_it), (ASIdentifiers_it), (ASN1_ANY_it), (ASN1_BIT_STRING_it), (ASN1_BMPSTRING_it), (ASN1_BOOLEAN_it),
  (ASN1_ENUMERATED_it), (ASN1_FBOOLEAN_it), (ASN1_GENERALIZEDTIME_it), (ASN1_GENERALSTRING_it), (ASN1_IA5STRING_it), (ASN1_INTEGER_it), (ASN1_NULL_it), (ASN1_OBJECT_it),
  (ASN1_OCTET_STRING_NDEF_it), (ASN1_OCTET_STRING_it), (ASN1_PRINTABLESTRING_it), (ASN1_PRINTABLE_it), (ASN1_SEQUENCE_ANY_it), (ASN1_SEQUENCE_it), (ASN1_SET_ANY_it), (ASN1_T61STRING_it),
  (ASN1_TBOOLEAN_it), (ASN1_TIME_it), (ASN1_UNIVERSALSTRING_it), (ASN1_UTCTIME_it), (ASN1_UTF8STRING_it), (ASN1_VISIBLESTRING_it), (ASRange_it), (AUTHORITY_INFO_ACCESS_it),
  (AUTHORITY_KEYID_it), (BASIC_CONSTRAINTS_it), (BIGNUM_it), (CBIGNUM_it), (CERTIFICATEPOLICIES_it), (CMS_ContentInfo_it), (CMS_EnvelopedData_it), (CMS_ReceiptRequest_it),
  (CRL_DIST_POINTS_it), (DHparams_it), (DIRECTORYSTRING_it), (DISPLAYTEXT_it), (DIST_POINT_NAME_it), (DIST_POINT_it), (ECPARAMETERS_it), (ECPKPARAMETERS_it),
  (EDIPARTYNAME_it), (EXTENDED_KEY_USAGE_it), (GENERAL_NAMES_it), (GENERAL_NAME_it), (GENERAL_SUBTREE_it), (IPAddressChoice_it), (IPAddressFamily_it), (IPAddressOrRange_it),
  (IPAddressRange_it), (ISSUING_DIST_POINT_it), (LONG_it), (NAME_CONSTRAINTS_it), (NETSCAPE_CERT_SEQUENCE_it), (NETSCAPE_SPKAC_it), (NETSCAPE_SPKI_it), (NOTICEREF_it),
  (OCSP_BASICRESP_it), (OCSP_CERTID_it), (OCSP_CERTSTATUS_it), (OCSP_CRLID_it), (OCSP_ONEREQ_it), (OCSP_REQINFO_it), (OCSP_REQUEST_it), (OCSP_RESPBYTES_it),
  (OCSP_RESPDATA_it), (OCSP_RESPID_it), (OCSP_RESPONSE_it), (OCSP_REVOKEDINFO_it), (OCSP_SERVICELOC_it), (OCSP_SIGNATURE_it), (OCSP_SINGLERESP_it), (OTHERNAME_it),
  (PBE2PARAM_it), (PBEPARAM_it), (PBKDF2PARAM_it), (PKCS12_AUTHSAFES_it), (PKCS12_BAGS_it), (PKCS12_MAC_DATA_it), (PKCS12_SAFEBAGS_it), (PKCS12_SAFEBAG_it),
  (PKCS12_it), (PKCS7_ATTR_SIGN_it), (PKCS7_ATTR_VERIFY_it), (PKCS7_DIGEST_it), (PKCS7_ENCRYPT_it), (PKCS7_ENC_CONTENT_it), (PKCS7_ENVELOPE_it), (PKCS7_ISSUER_AND_SERIAL_it),
  (PKCS7_RECIP_INFO_it), (PKCS7_SIGNED_it), (PKCS7_SIGNER_INFO_it), (PKCS7_SIGN_ENVELOPE_it), (PKCS7_it), (PKCS8_PRIV_KEY_INFO_it), (PKEY_USAGE_PERIOD_it), (POLICYINFO_it),
  (POLICYQUALINFO_it), (POLICY_CONSTRAINTS_it), (POLICY_MAPPINGS_it), (POLICY_MAPPING_it), (PROXY_CERT_INFO_EXTENSION_it), (PROXY_POLICY_it), (RSAPrivateKey_it), (RSAPublicKey_it),
  (RSA_OAEP_PARAMS_it), (RSA_PSS_PARAMS_it), (SCRYPT_PARAMS_it), (SXNETID_it), (SXNET_it), (ISSUER_SIGN_TOOL_it), (USERNOTICE_it), (X509_ACERT_it),
  (X509_ALGORS_it), (X509_ALGOR_it), (X509_ATTRIBUTE_it), (X509_CERT_AUX_it), (X509_CINF_it), (X509_CRL_INFO_it), (X509_CRL_it), (X509_EXTENSIONS_it),
  (X509_EXTENSION_it), (X509_NAME_ENTRY_it), (X509_NAME_it), (X509_PUBKEY_it), (X509_REQ_INFO_it), (X509_REQ_it), (X509_REVOKED_it), (X509_SIG_it),
  (X509_VAL_it), (X509_it), (ZLONG_it), (INT32_it), (UINT32_it), (ZINT32_it), (ZUINT32_it), (INT64_it),
  (UINT64_it), (ZINT64_it), (ZUINT64_it)
};

c_fn const ASN1_ITEM * ASN1_ITEM_lookup(const char * name) {
  size_t i;
  for (i = 0; i < ((sizeof((asn1_item_list))) / (sizeof(((asn1_item_list)[0])))); i++) {
    const ASN1_ITEM * it = (asn1_item_list[i]());
    if (strcmp(it->sname, name) == 0)
      return it;
  }
  return ((void *)0);
}

c_fn const ASN1_ITEM * ASN1_ITEM_get(size_t i) {
  if (i >= ((sizeof((asn1_item_list))) / (sizeof(((asn1_item_list)[0])))))
    return ((void *)0);
  return (asn1_item_list[i]());
}

c_tu_end sourceTU

end OpenSSL.CryptoAsn1.Asn1ItemList
