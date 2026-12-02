import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.CryptoCrmf.CrmfAsn

open C99

c_tu_begin sourceTU "crypto/crmf/crmf_asn.c"

c_fwd struct asn1_string_st;

c_typedef struct asn1_string_st ASN1_INTEGER;

c_typedef struct asn1_string_st ASN1_ENUMERATED;

c_typedef struct asn1_string_st ASN1_BIT_STRING;

c_typedef struct asn1_string_st ASN1_OCTET_STRING;

c_typedef struct asn1_string_st ASN1_PRINTABLESTRING;

c_typedef struct asn1_string_st ASN1_T61STRING;

c_typedef struct asn1_string_st ASN1_IA5STRING;

c_typedef struct asn1_string_st ASN1_GENERALSTRING;

c_typedef struct asn1_string_st ASN1_UNIVERSALSTRING;

c_typedef struct asn1_string_st ASN1_BMPSTRING;

c_typedef struct asn1_string_st ASN1_UTCTIME;

c_typedef struct asn1_string_st ASN1_TIME;

c_typedef struct asn1_string_st ASN1_GENERALIZEDTIME;

c_typedef struct asn1_string_st ASN1_VISIBLESTRING;

c_typedef struct asn1_string_st ASN1_UTF8STRING;

c_typedef struct asn1_string_st ASN1_STRING;

c_typedef int ASN1_BOOLEAN;

c_typedef int ASN1_NULL;

c_fwd struct asn1_type_st;

c_typedef struct asn1_type_st ASN1_TYPE;

c_fwd struct asn1_object_st;

c_typedef struct asn1_object_st ASN1_OBJECT;

c_fwd struct ASN1_ITEM_st;

c_typedef struct ASN1_ITEM_st ASN1_ITEM;

c_fwd struct X509_algor_st;

c_typedef struct X509_algor_st X509_ALGOR;

c_fwd struct X509_name_st;

c_typedef struct X509_name_st X509_NAME;

c_fwd struct X509_pubkey_st;

c_typedef struct X509_pubkey_st X509_PUBKEY;

c_fwd struct ASN1_TEMPLATE_st;

c_typedef struct ASN1_TEMPLATE_st ASN1_TEMPLATE;

c_fwd struct ASN1_VALUE_st;

c_typedef struct ASN1_VALUE_st ASN1_VALUE;

c_typedef_fn const ASN1_ITEM * ASN1_ITEM_EXP(void);

c_struct asn1_type_st {
  int type;
  union {
    char * ptr;
    ASN1_BOOLEAN boolean;
    ASN1_STRING * asn1_string;
    ASN1_OBJECT * object;
    ASN1_INTEGER * integer;
    ASN1_ENUMERATED * enumerated;
    ASN1_BIT_STRING * bit_string;
    ASN1_OCTET_STRING * octet_string;
    ASN1_PRINTABLESTRING * printablestring;
    ASN1_T61STRING * t61string;
    ASN1_IA5STRING * ia5string;
    ASN1_GENERALSTRING * generalstring;
    ASN1_BMPSTRING * bmpstring;
    ASN1_UNIVERSALSTRING * universalstring;
    ASN1_UTCTIME * utctime;
    ASN1_GENERALIZEDTIME * generalizedtime;
    ASN1_VISIBLESTRING * visiblestring;
    ASN1_UTF8STRING * utf8string;
    ASN1_STRING * set;
    ASN1_STRING * sequence;
    ASN1_VALUE * asn1_value;
  } value;
};

c_proto extern const ASN1_ITEM * ASN1_ANY_it(void);

c_proto extern const ASN1_ITEM * ASN1_OBJECT_it(void);

c_proto extern const ASN1_ITEM * ASN1_BIT_STRING_it(void);

c_proto extern const ASN1_ITEM * ASN1_INTEGER_it(void);

c_proto extern const ASN1_ITEM * ASN1_OCTET_STRING_it(void);

c_proto extern const ASN1_ITEM * ASN1_UTF8STRING_it(void);

c_proto extern const ASN1_ITEM * ASN1_NULL_it(void);

c_proto extern const ASN1_ITEM * ASN1_TIME_it(void);

c_proto void * ASN1_item_dup(const ASN1_ITEM * it, const void * x);

c_proto ASN1_VALUE * ASN1_item_new(const ASN1_ITEM * it);

c_proto void ASN1_item_free(ASN1_VALUE * val, const ASN1_ITEM * it);

c_proto ASN1_VALUE * ASN1_item_d2i(ASN1_VALUE * * val, const unsigned char * * in, long len, const ASN1_ITEM * it);

c_proto int ASN1_item_i2d(const ASN1_VALUE * val, unsigned char * * out, const ASN1_ITEM * it);

c_struct ASN1_TEMPLATE_st {
  unsigned long flags;
  long tag;
  unsigned long offset;
  const char * field_name;
  ASN1_ITEM_EXP * item;
};

c_fwd struct ASN1_ADB_TABLE_st;

c_typedef struct ASN1_ADB_TABLE_st ASN1_ADB_TABLE;

c_fwd struct ASN1_ADB_st;

c_typedef struct ASN1_ADB_st ASN1_ADB;

c_struct ASN1_ADB_st {
  unsigned long flags;
  unsigned long offset;
  int (*adb_cb)(long *);
  const ASN1_ADB_TABLE * tbl;
  long tblcount;
  const ASN1_TEMPLATE * default_tt;
  const ASN1_TEMPLATE * null_tt;
};

c_struct ASN1_ADB_TABLE_st {
  long value;
  const ASN1_TEMPLATE tt;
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

c_struct X509_algor_st {
  ASN1_OBJECT * algorithm;
  ASN1_TYPE * parameter;
};

c_fwd struct stack_st_X509_EXTENSION;

c_fwd struct stack_st_X509_ATTRIBUTE;

c_proto extern const ASN1_ITEM * X509_ALGOR_it(void);

c_proto extern const ASN1_ITEM * X509_PUBKEY_it(void);

c_proto extern const ASN1_ITEM * X509_ATTRIBUTE_it(void);

c_proto extern const ASN1_ITEM * X509_EXTENSION_it(void);

c_proto extern const ASN1_ITEM * X509_NAME_it(void);

c_struct otherName_st {
  ASN1_OBJECT * type_id;
  ASN1_TYPE * value;
};

c_typedef struct otherName_st OTHERNAME;

c_struct EDIPartyName_st {
  ASN1_STRING * nameAssigner;
  ASN1_STRING * partyName;
};

c_typedef struct EDIPartyName_st EDIPARTYNAME;

c_struct GENERAL_NAME_st {
  int type;
  union {
    char * ptr;
    OTHERNAME * otherName;
    ASN1_IA5STRING * rfc822Name;
    ASN1_IA5STRING * dNSName;
    ASN1_STRING * x400Address;
    X509_NAME * directoryName;
    EDIPARTYNAME * ediPartyName;
    ASN1_IA5STRING * uniformResourceIdentifier;
    ASN1_OCTET_STRING * iPAddress;
    ASN1_OBJECT * registeredID;
    ASN1_OCTET_STRING * ip;
    X509_NAME * dirn;
    ASN1_IA5STRING * ia5;
    ASN1_OBJECT * rid;
    ASN1_TYPE * other;
  } d;
};

c_typedef struct GENERAL_NAME_st GENERAL_NAME;

c_proto extern const ASN1_ITEM * GENERAL_NAME_it(void);

c_fwd struct CMS_EnvelopedData_st;

c_typedef struct CMS_EnvelopedData_st CMS_EnvelopedData;

c_proto extern const ASN1_ITEM * CMS_EnvelopedData_it(void);

c_fwd struct ossl_crmf_encryptedvalue_st;

c_typedef struct ossl_crmf_encryptedvalue_st OSSL_CRMF_ENCRYPTEDVALUE;

c_proto extern const ASN1_ITEM * OSSL_CRMF_ENCRYPTEDVALUE_it(void);

c_fwd struct ossl_crmf_encryptedkey_st;

c_typedef struct ossl_crmf_encryptedkey_st OSSL_CRMF_ENCRYPTEDKEY;

c_proto extern const ASN1_ITEM * OSSL_CRMF_ENCRYPTEDKEY_it(void);

c_fwd struct ossl_crmf_msg_st;

c_typedef struct ossl_crmf_msg_st OSSL_CRMF_MSG;

c_proto extern const ASN1_ITEM * OSSL_CRMF_MSG_it(void);

c_fwd struct stack_st_OSSL_CRMF_MSG;

c_fwd struct ossl_crmf_attributetypeandvalue_st;

c_typedef struct ossl_crmf_attributetypeandvalue_st OSSL_CRMF_ATTRIBUTETYPEANDVALUE;

c_fwd struct stack_st_OSSL_CRMF_ATTRIBUTETYPEANDVALUE;

c_fwd struct ossl_crmf_pbmparameter_st;

c_typedef struct ossl_crmf_pbmparameter_st OSSL_CRMF_PBMPARAMETER;

c_proto extern const ASN1_ITEM * OSSL_CRMF_PBMPARAMETER_it(void);

c_fwd struct ossl_crmf_poposigningkey_st;

c_typedef struct ossl_crmf_poposigningkey_st OSSL_CRMF_POPOSIGNINGKEY;

c_fwd struct ossl_crmf_certrequest_st;

c_typedef struct ossl_crmf_certrequest_st OSSL_CRMF_CERTREQUEST;

c_fwd struct ossl_crmf_certid_st;

c_typedef struct ossl_crmf_certid_st OSSL_CRMF_CERTID;

c_proto extern const ASN1_ITEM * OSSL_CRMF_CERTID_it(void);

c_fwd struct ossl_crmf_pkipublicationinfo_st;

c_typedef struct ossl_crmf_pkipublicationinfo_st OSSL_CRMF_PKIPUBLICATIONINFO;

c_proto extern const ASN1_ITEM * OSSL_CRMF_PKIPUBLICATIONINFO_it(void);

c_fwd struct ossl_crmf_singlepubinfo_st;

c_typedef struct ossl_crmf_singlepubinfo_st OSSL_CRMF_SINGLEPUBINFO;

c_proto extern const ASN1_ITEM * OSSL_CRMF_SINGLEPUBINFO_it(void);

c_fwd struct ossl_crmf_certtemplate_st;

c_typedef struct ossl_crmf_certtemplate_st OSSL_CRMF_CERTTEMPLATE;

c_proto extern const ASN1_ITEM * OSSL_CRMF_CERTTEMPLATE_it(void);

c_typedef struct stack_st_OSSL_CRMF_MSG OSSL_CRMF_MSGS;

c_proto extern const ASN1_ITEM * OSSL_CRMF_MSGS_it(void);

c_fwd struct ossl_crmf_optionalvalidity_st;

c_typedef struct ossl_crmf_optionalvalidity_st OSSL_CRMF_OPTIONALVALIDITY;

c_struct ossl_crmf_attributetypeandvalue_st {
  ASN1_OBJECT * type;
  union {
    ASN1_UTF8STRING * regToken;
    ASN1_UTF8STRING * authenticator;
    OSSL_CRMF_PKIPUBLICATIONINFO * pkiPublicationInfo;
    OSSL_CRMF_CERTID * oldCertID;
    X509_PUBKEY * protocolEncrKey;
    X509_ALGOR * algId;
    ASN1_INTEGER * rsaKeyLen;
    ASN1_UTF8STRING * utf8Pairs;
    OSSL_CRMF_CERTREQUEST * certReq;
    ASN1_TYPE * other;
  } value;
};

c_proto extern const ASN1_ITEM * OSSL_CRMF_ATTRIBUTETYPEANDVALUE_it(void);

c_struct ossl_crmf_encryptedvalue_st {
  X509_ALGOR * intendedAlg;
  X509_ALGOR * symmAlg;
  ASN1_BIT_STRING * encSymmKey;
  X509_ALGOR * keyAlg;
  ASN1_OCTET_STRING * valueHint;
  ASN1_BIT_STRING * encValue;
};

c_struct ossl_crmf_encryptedkey_st {
  int type;
  union {
    OSSL_CRMF_ENCRYPTEDVALUE * encryptedValue;
    CMS_EnvelopedData * envelopedData;
  } value;
};

c_struct ossl_crmf_privatekeyinfo_st {
  ASN1_INTEGER * version;
  X509_ALGOR * privateKeyAlgorithm;
  ASN1_OCTET_STRING * privateKey;
  struct stack_st_X509_ATTRIBUTE * attributes;
};

c_typedef struct ossl_crmf_privatekeyinfo_st OSSL_CRMF_PRIVATEKEYINFO;

c_proto extern const ASN1_ITEM * OSSL_CRMF_PRIVATEKEYINFO_it(void);

c_struct ossl_crmf_enckeywithid_identifier_st {
  int type;
  union {
    ASN1_UTF8STRING * string;
    GENERAL_NAME * generalName;
  } value;
};

c_typedef struct ossl_crmf_enckeywithid_identifier_st OSSL_CRMF_ENCKEYWITHID_IDENTIFIER;

c_proto extern const ASN1_ITEM * OSSL_CRMF_ENCKEYWITHID_IDENTIFIER_it(void);

c_struct ossl_crmf_enckeywithid_st {
  OSSL_CRMF_PRIVATEKEYINFO * privateKey;
  OSSL_CRMF_ENCKEYWITHID_IDENTIFIER * identifier;
};

c_typedef struct ossl_crmf_enckeywithid_st OSSL_CRMF_ENCKEYWITHID;

c_proto extern const ASN1_ITEM * OSSL_CRMF_ENCKEYWITHID_it(void);

c_struct ossl_crmf_certid_st {
  GENERAL_NAME * issuer;
  ASN1_INTEGER * serialNumber;
};

c_struct ossl_crmf_singlepubinfo_st {
  ASN1_INTEGER * pubMethod;
  GENERAL_NAME * pubLocation;
};

c_fwd struct stack_st_OSSL_CRMF_SINGLEPUBINFO;

c_typedef struct stack_st_OSSL_CRMF_SINGLEPUBINFO OSSL_CRMF_PUBINFOS;

c_struct ossl_crmf_pkipublicationinfo_st {
  ASN1_INTEGER * action;
  OSSL_CRMF_PUBINFOS * pubInfos;
};

c_struct ossl_crmf_pkmacvalue_st {
  X509_ALGOR * algId;
  ASN1_BIT_STRING * value;
};

c_typedef struct ossl_crmf_pkmacvalue_st OSSL_CRMF_PKMACVALUE;

c_proto extern const ASN1_ITEM * OSSL_CRMF_PKMACVALUE_it(void);

c_struct ossl_crmf_popoprivkey_st {
  int type;
  union {
    ASN1_BIT_STRING * thisMessage;
    ASN1_INTEGER * subsequentMessage;
    ASN1_BIT_STRING * dhMAC;
    OSSL_CRMF_PKMACVALUE * agreeMAC;
    ASN1_NULL * encryptedKey;
  } value;
};

c_typedef struct ossl_crmf_popoprivkey_st OSSL_CRMF_POPOPRIVKEY;

c_proto extern const ASN1_ITEM * OSSL_CRMF_POPOPRIVKEY_it(void);

c_struct ossl_crmf_pbmparameter_st {
  ASN1_OCTET_STRING * salt;
  X509_ALGOR * owf;
  ASN1_INTEGER * iterationCount;
  X509_ALGOR * mac;
};

c_struct ossl_crmf_poposigningkeyinput_authinfo_st {
  int type;
  union {
    GENERAL_NAME * sender;
    OSSL_CRMF_PKMACVALUE * publicKeyMAC;
  } value;
};

c_typedef struct ossl_crmf_poposigningkeyinput_authinfo_st OSSL_CRMF_POPOSIGNINGKEYINPUT_AUTHINFO;

c_proto extern const ASN1_ITEM * OSSL_CRMF_POPOSIGNINGKEYINPUT_AUTHINFO_it(void);

c_struct ossl_crmf_poposigningkeyinput_st {
  OSSL_CRMF_POPOSIGNINGKEYINPUT_AUTHINFO * authInfo;
  X509_PUBKEY * publicKey;
};

c_typedef struct ossl_crmf_poposigningkeyinput_st OSSL_CRMF_POPOSIGNINGKEYINPUT;

c_proto extern const ASN1_ITEM * OSSL_CRMF_POPOSIGNINGKEYINPUT_it(void);

c_struct ossl_crmf_poposigningkey_st {
  OSSL_CRMF_POPOSIGNINGKEYINPUT * poposkInput;
  X509_ALGOR * algorithmIdentifier;
  ASN1_BIT_STRING * signature;
};

c_proto extern const ASN1_ITEM * OSSL_CRMF_POPOSIGNINGKEY_it(void);

c_struct ossl_crmf_popo_st {
  int type;
  union {
    ASN1_NULL * raVerified;
    OSSL_CRMF_POPOSIGNINGKEY * signature;
    OSSL_CRMF_POPOPRIVKEY * keyEncipherment;
    OSSL_CRMF_POPOPRIVKEY * keyAgreement;
  } value;
};

c_typedef struct ossl_crmf_popo_st OSSL_CRMF_POPO;

c_proto extern const ASN1_ITEM * OSSL_CRMF_POPO_it(void);

c_struct ossl_crmf_optionalvalidity_st {
  ASN1_TIME * notBefore;
  ASN1_TIME * notAfter;
};

c_proto extern const ASN1_ITEM * OSSL_CRMF_OPTIONALVALIDITY_it(void);

c_struct ossl_crmf_certtemplate_st {
  ASN1_INTEGER * version;
  ASN1_INTEGER * serialNumber;
  X509_ALGOR * signingAlg;
  const X509_NAME * issuer;
  OSSL_CRMF_OPTIONALVALIDITY * validity;
  const X509_NAME * subject;
  X509_PUBKEY * publicKey;
  ASN1_BIT_STRING * issuerUID;
  ASN1_BIT_STRING * subjectUID;
  struct stack_st_X509_EXTENSION * extensions;
};

c_struct ossl_crmf_certrequest_st {
  ASN1_INTEGER * certReqId;
  OSSL_CRMF_CERTTEMPLATE * certTemplate;
  struct stack_st_OSSL_CRMF_ATTRIBUTETYPEANDVALUE * controls;
};

c_proto extern const ASN1_ITEM * OSSL_CRMF_CERTREQUEST_it(void);

c_struct ossl_crmf_msg_st {
  OSSL_CRMF_CERTREQUEST * certReq;
  OSSL_CRMF_POPO * popo;
  struct stack_st_OSSL_CRMF_ATTRIBUTETYPEANDVALUE * regInfo;
};

c_global static const ASN1_TEMPLATE OSSL_CRMF_PRIVATEKEYINFO_seq_tt[4] = { { (0), (0), __builtin_offsetof(OSSL_CRMF_PRIVATEKEYINFO, version), "version", (ASN1_INTEGER_it) }, { (0), (0), __builtin_offsetof(OSSL_CRMF_PRIVATEKEYINFO, privateKeyAlgorithm), "privateKeyAlgorithm", (X509_ALGOR_it) }, { (0), (0), __builtin_offsetof(OSSL_CRMF_PRIVATEKEYINFO, privateKey), "privateKey", (ASN1_OCTET_STRING_it) }, { (((1 << 3) | (2 << 6)) | ((1 << 1) | (1))), (0), __builtin_offsetof(OSSL_CRMF_PRIVATEKEYINFO, attributes), "attributes", (X509_ATTRIBUTE_it) } };

c_fn const ASN1_ITEM * OSSL_CRMF_PRIVATEKEYINFO_it(void) {
  static const ASN1_ITEM local_it = { 1, 16, OSSL_CRMF_PRIVATEKEYINFO_seq_tt, (sizeof((OSSL_CRMF_PRIVATEKEYINFO_seq_tt))) / (sizeof(ASN1_TEMPLATE)), ((void *)0), (sizeof(OSSL_CRMF_PRIVATEKEYINFO)), "OSSL_CRMF_PRIVATEKEYINFO" };
  return &local_it;
}

c_fn OSSL_CRMF_PRIVATEKEYINFO * d2i_OSSL_CRMF_PRIVATEKEYINFO(OSSL_CRMF_PRIVATEKEYINFO * * a, const unsigned char * * in, long len) {
  return (OSSL_CRMF_PRIVATEKEYINFO *)ASN1_item_d2i((ASN1_VALUE * *)a, in, len, (OSSL_CRMF_PRIVATEKEYINFO_it()));
}

c_fn int i2d_OSSL_CRMF_PRIVATEKEYINFO(const OSSL_CRMF_PRIVATEKEYINFO * a, unsigned char * * out) {
  return ASN1_item_i2d((const ASN1_VALUE *)a, out, (OSSL_CRMF_PRIVATEKEYINFO_it()));
}

c_fn OSSL_CRMF_PRIVATEKEYINFO * OSSL_CRMF_PRIVATEKEYINFO_new(void) {
  return (OSSL_CRMF_PRIVATEKEYINFO *)ASN1_item_new((OSSL_CRMF_PRIVATEKEYINFO_it()));
}

c_fn void OSSL_CRMF_PRIVATEKEYINFO_free(OSSL_CRMF_PRIVATEKEYINFO * a) {
  ASN1_item_free((ASN1_VALUE *)a, (OSSL_CRMF_PRIVATEKEYINFO_it()));
}

c_global static const ASN1_TEMPLATE OSSL_CRMF_ENCKEYWITHID_IDENTIFIER_ch_tt[2] = { { (0), (0), __builtin_offsetof(OSSL_CRMF_ENCKEYWITHID_IDENTIFIER, value.string), "value.string", (ASN1_UTF8STRING_it) }, { (0), (0), __builtin_offsetof(OSSL_CRMF_ENCKEYWITHID_IDENTIFIER, value.generalName), "value.generalName", (GENERAL_NAME_it) } };

c_fn const ASN1_ITEM * OSSL_CRMF_ENCKEYWITHID_IDENTIFIER_it(void) {
  static const ASN1_ITEM local_it = { 2, __builtin_offsetof(OSSL_CRMF_ENCKEYWITHID_IDENTIFIER, type), OSSL_CRMF_ENCKEYWITHID_IDENTIFIER_ch_tt, (sizeof((OSSL_CRMF_ENCKEYWITHID_IDENTIFIER_ch_tt))) / (sizeof(ASN1_TEMPLATE)), ((void *)0), (sizeof(OSSL_CRMF_ENCKEYWITHID_IDENTIFIER)), "OSSL_CRMF_ENCKEYWITHID_IDENTIFIER" };
  return &local_it;
}

c_fn OSSL_CRMF_ENCKEYWITHID_IDENTIFIER * d2i_OSSL_CRMF_ENCKEYWITHID_IDENTIFIER(OSSL_CRMF_ENCKEYWITHID_IDENTIFIER * * a, const unsigned char * * in, long len) {
  return (OSSL_CRMF_ENCKEYWITHID_IDENTIFIER *)ASN1_item_d2i((ASN1_VALUE * *)a, in, len, (OSSL_CRMF_ENCKEYWITHID_IDENTIFIER_it()));
}

c_fn int i2d_OSSL_CRMF_ENCKEYWITHID_IDENTIFIER(const OSSL_CRMF_ENCKEYWITHID_IDENTIFIER * a, unsigned char * * out) {
  return ASN1_item_i2d((const ASN1_VALUE *)a, out, (OSSL_CRMF_ENCKEYWITHID_IDENTIFIER_it()));
}

c_fn OSSL_CRMF_ENCKEYWITHID_IDENTIFIER * OSSL_CRMF_ENCKEYWITHID_IDENTIFIER_new(void) {
  return (OSSL_CRMF_ENCKEYWITHID_IDENTIFIER *)ASN1_item_new((OSSL_CRMF_ENCKEYWITHID_IDENTIFIER_it()));
}

c_fn void OSSL_CRMF_ENCKEYWITHID_IDENTIFIER_free(OSSL_CRMF_ENCKEYWITHID_IDENTIFIER * a) {
  ASN1_item_free((ASN1_VALUE *)a, (OSSL_CRMF_ENCKEYWITHID_IDENTIFIER_it()));
}

c_global static const ASN1_TEMPLATE OSSL_CRMF_ENCKEYWITHID_seq_tt[2] = { { (0), (0), __builtin_offsetof(OSSL_CRMF_ENCKEYWITHID, privateKey), "privateKey", (OSSL_CRMF_PRIVATEKEYINFO_it) }, { ((1)), (0), __builtin_offsetof(OSSL_CRMF_ENCKEYWITHID, identifier), "identifier", (OSSL_CRMF_ENCKEYWITHID_IDENTIFIER_it) } };

c_fn const ASN1_ITEM * OSSL_CRMF_ENCKEYWITHID_it(void) {
  static const ASN1_ITEM local_it = { 1, 16, OSSL_CRMF_ENCKEYWITHID_seq_tt, (sizeof((OSSL_CRMF_ENCKEYWITHID_seq_tt))) / (sizeof(ASN1_TEMPLATE)), ((void *)0), (sizeof(OSSL_CRMF_ENCKEYWITHID)), "OSSL_CRMF_ENCKEYWITHID" };
  return &local_it;
}

c_fn OSSL_CRMF_ENCKEYWITHID * d2i_OSSL_CRMF_ENCKEYWITHID(OSSL_CRMF_ENCKEYWITHID * * a, const unsigned char * * in, long len) {
  return (OSSL_CRMF_ENCKEYWITHID *)ASN1_item_d2i((ASN1_VALUE * *)a, in, len, (OSSL_CRMF_ENCKEYWITHID_it()));
}

c_fn int i2d_OSSL_CRMF_ENCKEYWITHID(const OSSL_CRMF_ENCKEYWITHID * a, unsigned char * * out) {
  return ASN1_item_i2d((const ASN1_VALUE *)a, out, (OSSL_CRMF_ENCKEYWITHID_it()));
}

c_fn OSSL_CRMF_ENCKEYWITHID * OSSL_CRMF_ENCKEYWITHID_new(void) {
  return (OSSL_CRMF_ENCKEYWITHID *)ASN1_item_new((OSSL_CRMF_ENCKEYWITHID_it()));
}

c_fn void OSSL_CRMF_ENCKEYWITHID_free(OSSL_CRMF_ENCKEYWITHID * a) {
  ASN1_item_free((ASN1_VALUE *)a, (OSSL_CRMF_ENCKEYWITHID_it()));
}

c_global static const ASN1_TEMPLATE OSSL_CRMF_CERTID_seq_tt[2] = { { (0), (0), __builtin_offsetof(OSSL_CRMF_CERTID, issuer), "issuer", (GENERAL_NAME_it) }, { (0), (0), __builtin_offsetof(OSSL_CRMF_CERTID, serialNumber), "serialNumber", (ASN1_INTEGER_it) } };

c_fn const ASN1_ITEM * OSSL_CRMF_CERTID_it(void) {
  static const ASN1_ITEM local_it = { 1, 16, OSSL_CRMF_CERTID_seq_tt, (sizeof((OSSL_CRMF_CERTID_seq_tt))) / (sizeof(ASN1_TEMPLATE)), ((void *)0), (sizeof(OSSL_CRMF_CERTID)), "OSSL_CRMF_CERTID" };
  return &local_it;
}

c_fn OSSL_CRMF_CERTID * d2i_OSSL_CRMF_CERTID(OSSL_CRMF_CERTID * * a, const unsigned char * * in, long len) {
  return (OSSL_CRMF_CERTID *)ASN1_item_d2i((ASN1_VALUE * *)a, in, len, (OSSL_CRMF_CERTID_it()));
}

c_fn int i2d_OSSL_CRMF_CERTID(const OSSL_CRMF_CERTID * a, unsigned char * * out) {
  return ASN1_item_i2d((const ASN1_VALUE *)a, out, (OSSL_CRMF_CERTID_it()));
}

c_fn OSSL_CRMF_CERTID * OSSL_CRMF_CERTID_new(void) {
  return (OSSL_CRMF_CERTID *)ASN1_item_new((OSSL_CRMF_CERTID_it()));
}

c_fn void OSSL_CRMF_CERTID_free(OSSL_CRMF_CERTID * a) {
  ASN1_item_free((ASN1_VALUE *)a, (OSSL_CRMF_CERTID_it()));
}

c_fn OSSL_CRMF_CERTID * OSSL_CRMF_CERTID_dup(const OSSL_CRMF_CERTID * x) {
  return ASN1_item_dup((OSSL_CRMF_CERTID_it()), x);
}

c_global static const ASN1_TEMPLATE OSSL_CRMF_ENCRYPTEDVALUE_seq_tt[6] = { { (((1 << 3) | (2 << 6)) | ((1))), (0), __builtin_offsetof(OSSL_CRMF_ENCRYPTEDVALUE, intendedAlg), "intendedAlg", (X509_ALGOR_it) }, { (((1 << 3) | (2 << 6)) | ((1))), (1), __builtin_offsetof(OSSL_CRMF_ENCRYPTEDVALUE, symmAlg), "symmAlg", (X509_ALGOR_it) }, { (((1 << 3) | (2 << 6)) | ((1))), (2), __builtin_offsetof(OSSL_CRMF_ENCRYPTEDVALUE, encSymmKey), "encSymmKey", (ASN1_BIT_STRING_it) }, { (((1 << 3) | (2 << 6)) | ((1))), (3), __builtin_offsetof(OSSL_CRMF_ENCRYPTEDVALUE, keyAlg), "keyAlg", (X509_ALGOR_it) }, { (((1 << 3) | (2 << 6)) | ((1))), (4), __builtin_offsetof(OSSL_CRMF_ENCRYPTEDVALUE, valueHint), "valueHint", (ASN1_OCTET_STRING_it) }, { (0), (0), __builtin_offsetof(OSSL_CRMF_ENCRYPTEDVALUE, encValue), "encValue", (ASN1_BIT_STRING_it) } };

c_fn const ASN1_ITEM * OSSL_CRMF_ENCRYPTEDVALUE_it(void) {
  static const ASN1_ITEM local_it = { 1, 16, OSSL_CRMF_ENCRYPTEDVALUE_seq_tt, (sizeof((OSSL_CRMF_ENCRYPTEDVALUE_seq_tt))) / (sizeof(ASN1_TEMPLATE)), ((void *)0), (sizeof(OSSL_CRMF_ENCRYPTEDVALUE)), "OSSL_CRMF_ENCRYPTEDVALUE" };
  return &local_it;
}

c_fn OSSL_CRMF_ENCRYPTEDVALUE * d2i_OSSL_CRMF_ENCRYPTEDVALUE(OSSL_CRMF_ENCRYPTEDVALUE * * a, const unsigned char * * in, long len) {
  return (OSSL_CRMF_ENCRYPTEDVALUE *)ASN1_item_d2i((ASN1_VALUE * *)a, in, len, (OSSL_CRMF_ENCRYPTEDVALUE_it()));
}

c_fn int i2d_OSSL_CRMF_ENCRYPTEDVALUE(const OSSL_CRMF_ENCRYPTEDVALUE * a, unsigned char * * out) {
  return ASN1_item_i2d((const ASN1_VALUE *)a, out, (OSSL_CRMF_ENCRYPTEDVALUE_it()));
}

c_fn OSSL_CRMF_ENCRYPTEDVALUE * OSSL_CRMF_ENCRYPTEDVALUE_new(void) {
  return (OSSL_CRMF_ENCRYPTEDVALUE *)ASN1_item_new((OSSL_CRMF_ENCRYPTEDVALUE_it()));
}

c_fn void OSSL_CRMF_ENCRYPTEDVALUE_free(OSSL_CRMF_ENCRYPTEDVALUE * a) {
  ASN1_item_free((ASN1_VALUE *)a, (OSSL_CRMF_ENCRYPTEDVALUE_it()));
}

c_global static const ASN1_TEMPLATE OSSL_CRMF_ENCRYPTEDKEY_ch_tt[2] = { { (0), (0), __builtin_offsetof(OSSL_CRMF_ENCRYPTEDKEY, value.encryptedValue), "value.encryptedValue", (OSSL_CRMF_ENCRYPTEDVALUE_it) }, { (((1 << 3) | (2 << 6)) | (0)), (0), __builtin_offsetof(OSSL_CRMF_ENCRYPTEDKEY, value.envelopedData), "value.envelopedData", (CMS_EnvelopedData_it) } };

c_fn const ASN1_ITEM * OSSL_CRMF_ENCRYPTEDKEY_it(void) {
  static const ASN1_ITEM local_it = { 2, __builtin_offsetof(OSSL_CRMF_ENCRYPTEDKEY, type), OSSL_CRMF_ENCRYPTEDKEY_ch_tt, (sizeof((OSSL_CRMF_ENCRYPTEDKEY_ch_tt))) / (sizeof(ASN1_TEMPLATE)), ((void *)0), (sizeof(OSSL_CRMF_ENCRYPTEDKEY)), "OSSL_CRMF_ENCRYPTEDKEY" };
  return &local_it;
}

c_fn OSSL_CRMF_ENCRYPTEDKEY * d2i_OSSL_CRMF_ENCRYPTEDKEY(OSSL_CRMF_ENCRYPTEDKEY * * a, const unsigned char * * in, long len) {
  return (OSSL_CRMF_ENCRYPTEDKEY *)ASN1_item_d2i((ASN1_VALUE * *)a, in, len, (OSSL_CRMF_ENCRYPTEDKEY_it()));
}

c_fn int i2d_OSSL_CRMF_ENCRYPTEDKEY(const OSSL_CRMF_ENCRYPTEDKEY * a, unsigned char * * out) {
  return ASN1_item_i2d((const ASN1_VALUE *)a, out, (OSSL_CRMF_ENCRYPTEDKEY_it()));
}

c_fn OSSL_CRMF_ENCRYPTEDKEY * OSSL_CRMF_ENCRYPTEDKEY_new(void) {
  return (OSSL_CRMF_ENCRYPTEDKEY *)ASN1_item_new((OSSL_CRMF_ENCRYPTEDKEY_it()));
}

c_fn void OSSL_CRMF_ENCRYPTEDKEY_free(OSSL_CRMF_ENCRYPTEDKEY * a) {
  ASN1_item_free((ASN1_VALUE *)a, (OSSL_CRMF_ENCRYPTEDKEY_it()));
}

c_global static const ASN1_TEMPLATE OSSL_CRMF_SINGLEPUBINFO_seq_tt[2] = { { (0), (0), __builtin_offsetof(OSSL_CRMF_SINGLEPUBINFO, pubMethod), "pubMethod", (ASN1_INTEGER_it) }, { (0), (0), __builtin_offsetof(OSSL_CRMF_SINGLEPUBINFO, pubLocation), "pubLocation", (GENERAL_NAME_it) } };

c_fn const ASN1_ITEM * OSSL_CRMF_SINGLEPUBINFO_it(void) {
  static const ASN1_ITEM local_it = { 1, 16, OSSL_CRMF_SINGLEPUBINFO_seq_tt, (sizeof((OSSL_CRMF_SINGLEPUBINFO_seq_tt))) / (sizeof(ASN1_TEMPLATE)), ((void *)0), (sizeof(OSSL_CRMF_SINGLEPUBINFO)), "OSSL_CRMF_SINGLEPUBINFO" };
  return &local_it;
}

c_fn OSSL_CRMF_SINGLEPUBINFO * d2i_OSSL_CRMF_SINGLEPUBINFO(OSSL_CRMF_SINGLEPUBINFO * * a, const unsigned char * * in, long len) {
  return (OSSL_CRMF_SINGLEPUBINFO *)ASN1_item_d2i((ASN1_VALUE * *)a, in, len, (OSSL_CRMF_SINGLEPUBINFO_it()));
}

c_fn int i2d_OSSL_CRMF_SINGLEPUBINFO(const OSSL_CRMF_SINGLEPUBINFO * a, unsigned char * * out) {
  return ASN1_item_i2d((const ASN1_VALUE *)a, out, (OSSL_CRMF_SINGLEPUBINFO_it()));
}

c_fn OSSL_CRMF_SINGLEPUBINFO * OSSL_CRMF_SINGLEPUBINFO_new(void) {
  return (OSSL_CRMF_SINGLEPUBINFO *)ASN1_item_new((OSSL_CRMF_SINGLEPUBINFO_it()));
}

c_fn void OSSL_CRMF_SINGLEPUBINFO_free(OSSL_CRMF_SINGLEPUBINFO * a) {
  ASN1_item_free((ASN1_VALUE *)a, (OSSL_CRMF_SINGLEPUBINFO_it()));
}

c_global static const ASN1_TEMPLATE OSSL_CRMF_PKIPUBLICATIONINFO_seq_tt[2] = { { (0), (0), __builtin_offsetof(OSSL_CRMF_PKIPUBLICATIONINFO, action), "action", (ASN1_INTEGER_it) }, { ((2 << 1) | (1)), (0), __builtin_offsetof(OSSL_CRMF_PKIPUBLICATIONINFO, pubInfos), "pubInfos", (OSSL_CRMF_SINGLEPUBINFO_it) } };

c_fn const ASN1_ITEM * OSSL_CRMF_PKIPUBLICATIONINFO_it(void) {
  static const ASN1_ITEM local_it = { 1, 16, OSSL_CRMF_PKIPUBLICATIONINFO_seq_tt, (sizeof((OSSL_CRMF_PKIPUBLICATIONINFO_seq_tt))) / (sizeof(ASN1_TEMPLATE)), ((void *)0), (sizeof(OSSL_CRMF_PKIPUBLICATIONINFO)), "OSSL_CRMF_PKIPUBLICATIONINFO" };
  return &local_it;
}

c_fn OSSL_CRMF_PKIPUBLICATIONINFO * d2i_OSSL_CRMF_PKIPUBLICATIONINFO(OSSL_CRMF_PKIPUBLICATIONINFO * * a, const unsigned char * * in, long len) {
  return (OSSL_CRMF_PKIPUBLICATIONINFO *)ASN1_item_d2i((ASN1_VALUE * *)a, in, len, (OSSL_CRMF_PKIPUBLICATIONINFO_it()));
}

c_fn int i2d_OSSL_CRMF_PKIPUBLICATIONINFO(const OSSL_CRMF_PKIPUBLICATIONINFO * a, unsigned char * * out) {
  return ASN1_item_i2d((const ASN1_VALUE *)a, out, (OSSL_CRMF_PKIPUBLICATIONINFO_it()));
}

c_fn OSSL_CRMF_PKIPUBLICATIONINFO * OSSL_CRMF_PKIPUBLICATIONINFO_new(void) {
  return (OSSL_CRMF_PKIPUBLICATIONINFO *)ASN1_item_new((OSSL_CRMF_PKIPUBLICATIONINFO_it()));
}

c_fn void OSSL_CRMF_PKIPUBLICATIONINFO_free(OSSL_CRMF_PKIPUBLICATIONINFO * a) {
  ASN1_item_free((ASN1_VALUE *)a, (OSSL_CRMF_PKIPUBLICATIONINFO_it()));
}

c_fn OSSL_CRMF_PKIPUBLICATIONINFO * OSSL_CRMF_PKIPUBLICATIONINFO_dup(const OSSL_CRMF_PKIPUBLICATIONINFO * x) {
  return ASN1_item_dup((OSSL_CRMF_PKIPUBLICATIONINFO_it()), x);
}

c_global static const ASN1_TEMPLATE OSSL_CRMF_PKMACVALUE_seq_tt[2] = { { (0), (0), __builtin_offsetof(OSSL_CRMF_PKMACVALUE, algId), "algId", (X509_ALGOR_it) }, { (0), (0), __builtin_offsetof(OSSL_CRMF_PKMACVALUE, value), "value", (ASN1_BIT_STRING_it) } };

c_fn const ASN1_ITEM * OSSL_CRMF_PKMACVALUE_it(void) {
  static const ASN1_ITEM local_it = { 1, 16, OSSL_CRMF_PKMACVALUE_seq_tt, (sizeof((OSSL_CRMF_PKMACVALUE_seq_tt))) / (sizeof(ASN1_TEMPLATE)), ((void *)0), (sizeof(OSSL_CRMF_PKMACVALUE)), "OSSL_CRMF_PKMACVALUE" };
  return &local_it;
}

c_fn OSSL_CRMF_PKMACVALUE * d2i_OSSL_CRMF_PKMACVALUE(OSSL_CRMF_PKMACVALUE * * a, const unsigned char * * in, long len) {
  return (OSSL_CRMF_PKMACVALUE *)ASN1_item_d2i((ASN1_VALUE * *)a, in, len, (OSSL_CRMF_PKMACVALUE_it()));
}

c_fn int i2d_OSSL_CRMF_PKMACVALUE(const OSSL_CRMF_PKMACVALUE * a, unsigned char * * out) {
  return ASN1_item_i2d((const ASN1_VALUE *)a, out, (OSSL_CRMF_PKMACVALUE_it()));
}

c_fn OSSL_CRMF_PKMACVALUE * OSSL_CRMF_PKMACVALUE_new(void) {
  return (OSSL_CRMF_PKMACVALUE *)ASN1_item_new((OSSL_CRMF_PKMACVALUE_it()));
}

c_fn void OSSL_CRMF_PKMACVALUE_free(OSSL_CRMF_PKMACVALUE * a) {
  ASN1_item_free((ASN1_VALUE *)a, (OSSL_CRMF_PKMACVALUE_it()));
}

c_global static const ASN1_TEMPLATE OSSL_CRMF_POPOPRIVKEY_ch_tt[5] = { { (((1 << 3) | (2 << 6)) | (0)), (0), __builtin_offsetof(OSSL_CRMF_POPOPRIVKEY, value.thisMessage), "value.thisMessage", (ASN1_BIT_STRING_it) }, { (((1 << 3) | (2 << 6)) | (0)), (1), __builtin_offsetof(OSSL_CRMF_POPOPRIVKEY, value.subsequentMessage), "value.subsequentMessage", (ASN1_INTEGER_it) }, { (((1 << 3) | (2 << 6)) | (0)), (2), __builtin_offsetof(OSSL_CRMF_POPOPRIVKEY, value.dhMAC), "value.dhMAC", (ASN1_BIT_STRING_it) }, { (((1 << 3) | (2 << 6)) | (0)), (3), __builtin_offsetof(OSSL_CRMF_POPOPRIVKEY, value.agreeMAC), "value.agreeMAC", (OSSL_CRMF_PKMACVALUE_it) }, { (((1 << 3) | (2 << 6)) | (0)), (4), __builtin_offsetof(OSSL_CRMF_POPOPRIVKEY, value.encryptedKey), "value.encryptedKey", (ASN1_NULL_it) } };

c_fn const ASN1_ITEM * OSSL_CRMF_POPOPRIVKEY_it(void) {
  static const ASN1_ITEM local_it = { 2, __builtin_offsetof(OSSL_CRMF_POPOPRIVKEY, type), OSSL_CRMF_POPOPRIVKEY_ch_tt, (sizeof((OSSL_CRMF_POPOPRIVKEY_ch_tt))) / (sizeof(ASN1_TEMPLATE)), ((void *)0), (sizeof(OSSL_CRMF_POPOPRIVKEY)), "OSSL_CRMF_POPOPRIVKEY" };
  return &local_it;
}

c_fn OSSL_CRMF_POPOPRIVKEY * d2i_OSSL_CRMF_POPOPRIVKEY(OSSL_CRMF_POPOPRIVKEY * * a, const unsigned char * * in, long len) {
  return (OSSL_CRMF_POPOPRIVKEY *)ASN1_item_d2i((ASN1_VALUE * *)a, in, len, (OSSL_CRMF_POPOPRIVKEY_it()));
}

c_fn int i2d_OSSL_CRMF_POPOPRIVKEY(const OSSL_CRMF_POPOPRIVKEY * a, unsigned char * * out) {
  return ASN1_item_i2d((const ASN1_VALUE *)a, out, (OSSL_CRMF_POPOPRIVKEY_it()));
}

c_fn OSSL_CRMF_POPOPRIVKEY * OSSL_CRMF_POPOPRIVKEY_new(void) {
  return (OSSL_CRMF_POPOPRIVKEY *)ASN1_item_new((OSSL_CRMF_POPOPRIVKEY_it()));
}

c_fn void OSSL_CRMF_POPOPRIVKEY_free(OSSL_CRMF_POPOPRIVKEY * a) {
  ASN1_item_free((ASN1_VALUE *)a, (OSSL_CRMF_POPOPRIVKEY_it()));
}

c_global static const ASN1_TEMPLATE OSSL_CRMF_PBMPARAMETER_seq_tt[4] = { { (0), (0), __builtin_offsetof(OSSL_CRMF_PBMPARAMETER, salt), "salt", (ASN1_OCTET_STRING_it) }, { (0), (0), __builtin_offsetof(OSSL_CRMF_PBMPARAMETER, owf), "owf", (X509_ALGOR_it) }, { (0), (0), __builtin_offsetof(OSSL_CRMF_PBMPARAMETER, iterationCount), "iterationCount", (ASN1_INTEGER_it) }, { (0), (0), __builtin_offsetof(OSSL_CRMF_PBMPARAMETER, mac), "mac", (X509_ALGOR_it) } };

c_fn const ASN1_ITEM * OSSL_CRMF_PBMPARAMETER_it(void) {
  static const ASN1_ITEM local_it = { 1, 16, OSSL_CRMF_PBMPARAMETER_seq_tt, (sizeof((OSSL_CRMF_PBMPARAMETER_seq_tt))) / (sizeof(ASN1_TEMPLATE)), ((void *)0), (sizeof(OSSL_CRMF_PBMPARAMETER)), "OSSL_CRMF_PBMPARAMETER" };
  return &local_it;
}

c_fn OSSL_CRMF_PBMPARAMETER * d2i_OSSL_CRMF_PBMPARAMETER(OSSL_CRMF_PBMPARAMETER * * a, const unsigned char * * in, long len) {
  return (OSSL_CRMF_PBMPARAMETER *)ASN1_item_d2i((ASN1_VALUE * *)a, in, len, (OSSL_CRMF_PBMPARAMETER_it()));
}

c_fn int i2d_OSSL_CRMF_PBMPARAMETER(const OSSL_CRMF_PBMPARAMETER * a, unsigned char * * out) {
  return ASN1_item_i2d((const ASN1_VALUE *)a, out, (OSSL_CRMF_PBMPARAMETER_it()));
}

c_fn OSSL_CRMF_PBMPARAMETER * OSSL_CRMF_PBMPARAMETER_new(void) {
  return (OSSL_CRMF_PBMPARAMETER *)ASN1_item_new((OSSL_CRMF_PBMPARAMETER_it()));
}

c_fn void OSSL_CRMF_PBMPARAMETER_free(OSSL_CRMF_PBMPARAMETER * a) {
  ASN1_item_free((ASN1_VALUE *)a, (OSSL_CRMF_PBMPARAMETER_it()));
}

c_global static const ASN1_TEMPLATE OSSL_CRMF_POPOSIGNINGKEYINPUT_AUTHINFO_ch_tt[2] = { { (((2 << 3) | (2 << 6)) | (0)), (0), __builtin_offsetof(OSSL_CRMF_POPOSIGNINGKEYINPUT_AUTHINFO, value.sender), "value.sender", (GENERAL_NAME_it) }, { (0), (0), __builtin_offsetof(OSSL_CRMF_POPOSIGNINGKEYINPUT_AUTHINFO, value.publicKeyMAC), "value.publicKeyMAC", (OSSL_CRMF_PKMACVALUE_it) } };

c_fn const ASN1_ITEM * OSSL_CRMF_POPOSIGNINGKEYINPUT_AUTHINFO_it(void) {
  static const ASN1_ITEM local_it = { 2, __builtin_offsetof(OSSL_CRMF_POPOSIGNINGKEYINPUT_AUTHINFO, type), OSSL_CRMF_POPOSIGNINGKEYINPUT_AUTHINFO_ch_tt, (sizeof((OSSL_CRMF_POPOSIGNINGKEYINPUT_AUTHINFO_ch_tt))) / (sizeof(ASN1_TEMPLATE)), ((void *)0), (sizeof(OSSL_CRMF_POPOSIGNINGKEYINPUT_AUTHINFO)), "OSSL_CRMF_POPOSIGNINGKEYINPUT_AUTHINFO" };
  return &local_it;
}

c_fn OSSL_CRMF_POPOSIGNINGKEYINPUT_AUTHINFO * d2i_OSSL_CRMF_POPOSIGNINGKEYINPUT_AUTHINFO(OSSL_CRMF_POPOSIGNINGKEYINPUT_AUTHINFO * * a, const unsigned char * * in, long len) {
  return (OSSL_CRMF_POPOSIGNINGKEYINPUT_AUTHINFO *)ASN1_item_d2i((ASN1_VALUE * *)a, in, len, (OSSL_CRMF_POPOSIGNINGKEYINPUT_AUTHINFO_it()));
}

c_fn int i2d_OSSL_CRMF_POPOSIGNINGKEYINPUT_AUTHINFO(const OSSL_CRMF_POPOSIGNINGKEYINPUT_AUTHINFO * a, unsigned char * * out) {
  return ASN1_item_i2d((const ASN1_VALUE *)a, out, (OSSL_CRMF_POPOSIGNINGKEYINPUT_AUTHINFO_it()));
}

c_fn OSSL_CRMF_POPOSIGNINGKEYINPUT_AUTHINFO * OSSL_CRMF_POPOSIGNINGKEYINPUT_AUTHINFO_new(void) {
  return (OSSL_CRMF_POPOSIGNINGKEYINPUT_AUTHINFO *)ASN1_item_new((OSSL_CRMF_POPOSIGNINGKEYINPUT_AUTHINFO_it()));
}

c_fn void OSSL_CRMF_POPOSIGNINGKEYINPUT_AUTHINFO_free(OSSL_CRMF_POPOSIGNINGKEYINPUT_AUTHINFO * a) {
  ASN1_item_free((ASN1_VALUE *)a, (OSSL_CRMF_POPOSIGNINGKEYINPUT_AUTHINFO_it()));
}

c_global static const ASN1_TEMPLATE OSSL_CRMF_POPOSIGNINGKEYINPUT_seq_tt[2] = { { (0), (0), __builtin_offsetof(OSSL_CRMF_POPOSIGNINGKEYINPUT, authInfo), "authInfo", (OSSL_CRMF_POPOSIGNINGKEYINPUT_AUTHINFO_it) }, { (0), (0), __builtin_offsetof(OSSL_CRMF_POPOSIGNINGKEYINPUT, publicKey), "publicKey", (X509_PUBKEY_it) } };

c_fn const ASN1_ITEM * OSSL_CRMF_POPOSIGNINGKEYINPUT_it(void) {
  static const ASN1_ITEM local_it = { 1, 16, OSSL_CRMF_POPOSIGNINGKEYINPUT_seq_tt, (sizeof((OSSL_CRMF_POPOSIGNINGKEYINPUT_seq_tt))) / (sizeof(ASN1_TEMPLATE)), ((void *)0), (sizeof(OSSL_CRMF_POPOSIGNINGKEYINPUT)), "OSSL_CRMF_POPOSIGNINGKEYINPUT" };
  return &local_it;
}

c_fn OSSL_CRMF_POPOSIGNINGKEYINPUT * d2i_OSSL_CRMF_POPOSIGNINGKEYINPUT(OSSL_CRMF_POPOSIGNINGKEYINPUT * * a, const unsigned char * * in, long len) {
  return (OSSL_CRMF_POPOSIGNINGKEYINPUT *)ASN1_item_d2i((ASN1_VALUE * *)a, in, len, (OSSL_CRMF_POPOSIGNINGKEYINPUT_it()));
}

c_fn int i2d_OSSL_CRMF_POPOSIGNINGKEYINPUT(const OSSL_CRMF_POPOSIGNINGKEYINPUT * a, unsigned char * * out) {
  return ASN1_item_i2d((const ASN1_VALUE *)a, out, (OSSL_CRMF_POPOSIGNINGKEYINPUT_it()));
}

c_fn OSSL_CRMF_POPOSIGNINGKEYINPUT * OSSL_CRMF_POPOSIGNINGKEYINPUT_new(void) {
  return (OSSL_CRMF_POPOSIGNINGKEYINPUT *)ASN1_item_new((OSSL_CRMF_POPOSIGNINGKEYINPUT_it()));
}

c_fn void OSSL_CRMF_POPOSIGNINGKEYINPUT_free(OSSL_CRMF_POPOSIGNINGKEYINPUT * a) {
  ASN1_item_free((ASN1_VALUE *)a, (OSSL_CRMF_POPOSIGNINGKEYINPUT_it()));
}

c_global static const ASN1_TEMPLATE OSSL_CRMF_POPOSIGNINGKEY_seq_tt[3] = { { (((1 << 3) | (2 << 6)) | ((1))), (0), __builtin_offsetof(OSSL_CRMF_POPOSIGNINGKEY, poposkInput), "poposkInput", (OSSL_CRMF_POPOSIGNINGKEYINPUT_it) }, { (0), (0), __builtin_offsetof(OSSL_CRMF_POPOSIGNINGKEY, algorithmIdentifier), "algorithmIdentifier", (X509_ALGOR_it) }, { (0), (0), __builtin_offsetof(OSSL_CRMF_POPOSIGNINGKEY, signature), "signature", (ASN1_BIT_STRING_it) } };

c_fn const ASN1_ITEM * OSSL_CRMF_POPOSIGNINGKEY_it(void) {
  static const ASN1_ITEM local_it = { 1, 16, OSSL_CRMF_POPOSIGNINGKEY_seq_tt, (sizeof((OSSL_CRMF_POPOSIGNINGKEY_seq_tt))) / (sizeof(ASN1_TEMPLATE)), ((void *)0), (sizeof(OSSL_CRMF_POPOSIGNINGKEY)), "OSSL_CRMF_POPOSIGNINGKEY" };
  return &local_it;
}

c_fn OSSL_CRMF_POPOSIGNINGKEY * d2i_OSSL_CRMF_POPOSIGNINGKEY(OSSL_CRMF_POPOSIGNINGKEY * * a, const unsigned char * * in, long len) {
  return (OSSL_CRMF_POPOSIGNINGKEY *)ASN1_item_d2i((ASN1_VALUE * *)a, in, len, (OSSL_CRMF_POPOSIGNINGKEY_it()));
}

c_fn int i2d_OSSL_CRMF_POPOSIGNINGKEY(const OSSL_CRMF_POPOSIGNINGKEY * a, unsigned char * * out) {
  return ASN1_item_i2d((const ASN1_VALUE *)a, out, (OSSL_CRMF_POPOSIGNINGKEY_it()));
}

c_fn OSSL_CRMF_POPOSIGNINGKEY * OSSL_CRMF_POPOSIGNINGKEY_new(void) {
  return (OSSL_CRMF_POPOSIGNINGKEY *)ASN1_item_new((OSSL_CRMF_POPOSIGNINGKEY_it()));
}

c_fn void OSSL_CRMF_POPOSIGNINGKEY_free(OSSL_CRMF_POPOSIGNINGKEY * a) {
  ASN1_item_free((ASN1_VALUE *)a, (OSSL_CRMF_POPOSIGNINGKEY_it()));
}

c_global static const ASN1_TEMPLATE OSSL_CRMF_POPO_ch_tt[4] = { { (((1 << 3) | (2 << 6)) | (0)), (0), __builtin_offsetof(OSSL_CRMF_POPO, value.raVerified), "value.raVerified", (ASN1_NULL_it) }, { (((1 << 3) | (2 << 6)) | (0)), (1), __builtin_offsetof(OSSL_CRMF_POPO, value.signature), "value.signature", (OSSL_CRMF_POPOSIGNINGKEY_it) }, { (((2 << 3) | (2 << 6)) | (0)), (2), __builtin_offsetof(OSSL_CRMF_POPO, value.keyEncipherment), "value.keyEncipherment", (OSSL_CRMF_POPOPRIVKEY_it) }, { (((2 << 3) | (2 << 6)) | (0)), (3), __builtin_offsetof(OSSL_CRMF_POPO, value.keyAgreement), "value.keyAgreement", (OSSL_CRMF_POPOPRIVKEY_it) } };

c_fn const ASN1_ITEM * OSSL_CRMF_POPO_it(void) {
  static const ASN1_ITEM local_it = { 2, __builtin_offsetof(OSSL_CRMF_POPO, type), OSSL_CRMF_POPO_ch_tt, (sizeof((OSSL_CRMF_POPO_ch_tt))) / (sizeof(ASN1_TEMPLATE)), ((void *)0), (sizeof(OSSL_CRMF_POPO)), "OSSL_CRMF_POPO" };
  return &local_it;
}

c_fn OSSL_CRMF_POPO * d2i_OSSL_CRMF_POPO(OSSL_CRMF_POPO * * a, const unsigned char * * in, long len) {
  return (OSSL_CRMF_POPO *)ASN1_item_d2i((ASN1_VALUE * *)a, in, len, (OSSL_CRMF_POPO_it()));
}

c_fn int i2d_OSSL_CRMF_POPO(const OSSL_CRMF_POPO * a, unsigned char * * out) {
  return ASN1_item_i2d((const ASN1_VALUE *)a, out, (OSSL_CRMF_POPO_it()));
}

c_fn OSSL_CRMF_POPO * OSSL_CRMF_POPO_new(void) {
  return (OSSL_CRMF_POPO *)ASN1_item_new((OSSL_CRMF_POPO_it()));
}

c_fn void OSSL_CRMF_POPO_free(OSSL_CRMF_POPO * a) {
  ASN1_item_free((ASN1_VALUE *)a, (OSSL_CRMF_POPO_it()));
}

c_global static const ASN1_TEMPLATE attributetypeandvalue_default_tt = { ((1)), (0), __builtin_offsetof(OSSL_CRMF_ATTRIBUTETYPEANDVALUE, value.other), "value.other", (ASN1_ANY_it) };

c_global static const ASN1_ADB_TABLE OSSL_CRMF_ATTRIBUTETYPEANDVALUE_adbtbl[9] = {
  { 315, { (0), (0), __builtin_offsetof(OSSL_CRMF_ATTRIBUTETYPEANDVALUE, value.regToken), "value.regToken", (ASN1_UTF8STRING_it) } }, { 316, { (0), (0), __builtin_offsetof(OSSL_CRMF_ATTRIBUTETYPEANDVALUE, value.authenticator), "value.authenticator", (ASN1_UTF8STRING_it) } }, { 317, { (0), (0), __builtin_offsetof(OSSL_CRMF_ATTRIBUTETYPEANDVALUE, value.pkiPublicationInfo), "value.pkiPublicationInfo", (OSSL_CRMF_PKIPUBLICATIONINFO_it) } }, { 319, { (0), (0), __builtin_offsetof(OSSL_CRMF_ATTRIBUTETYPEANDVALUE, value.oldCertID), "value.oldCertID", (OSSL_CRMF_CERTID_it) } }, { 320, { (0), (0), __builtin_offsetof(OSSL_CRMF_ATTRIBUTETYPEANDVALUE, value.protocolEncrKey), "value.protocolEncrKey", (X509_PUBKEY_it) } }, { 1259, { (0), (0), __builtin_offsetof(OSSL_CRMF_ATTRIBUTETYPEANDVALUE, value.algId), "value.algId", (X509_ALGOR_it) } }, { 1260, { (0), (0), __builtin_offsetof(OSSL_CRMF_ATTRIBUTETYPEANDVALUE, value.rsaKeyLen), "value.rsaKeyLen", (ASN1_INTEGER_it) } }, { 321, { (0), (0), __builtin_offsetof(OSSL_CRMF_ATTRIBUTETYPEANDVALUE, value.utf8Pairs), "value.utf8Pairs", (ASN1_UTF8STRING_it) } },
  { 322, { (0), (0), __builtin_offsetof(OSSL_CRMF_ATTRIBUTETYPEANDVALUE, value.certReq), "value.certReq", (OSSL_CRMF_CERTREQUEST_it) } }
};

c_fn static const ASN1_ITEM * OSSL_CRMF_ATTRIBUTETYPEANDVALUE_adb(void) {
  static const ASN1_ADB internal_adb = { 0, __builtin_offsetof(OSSL_CRMF_ATTRIBUTETYPEANDVALUE, type), 0, OSSL_CRMF_ATTRIBUTETYPEANDVALUE_adbtbl, (sizeof((OSSL_CRMF_ATTRIBUTETYPEANDVALUE_adbtbl))) / (sizeof(ASN1_ADB_TABLE)), &attributetypeandvalue_default_tt, ((void *)0) };
  return (const ASN1_ITEM *)&internal_adb;
}

c_proto void dummy_function(void);

c_global static const ASN1_TEMPLATE OSSL_CRMF_ATTRIBUTETYPEANDVALUE_seq_tt[2] = { { (0), (0), __builtin_offsetof(OSSL_CRMF_ATTRIBUTETYPEANDVALUE, type), "type", (ASN1_OBJECT_it) }, { (1 << 8), -1, 0, "OSSL_CRMF_ATTRIBUTETYPEANDVALUE", OSSL_CRMF_ATTRIBUTETYPEANDVALUE_adb } };

c_fn const ASN1_ITEM * OSSL_CRMF_ATTRIBUTETYPEANDVALUE_it(void) {
  static const ASN1_ITEM local_it = { 1, 16, OSSL_CRMF_ATTRIBUTETYPEANDVALUE_seq_tt, (sizeof((OSSL_CRMF_ATTRIBUTETYPEANDVALUE_seq_tt))) / (sizeof(ASN1_TEMPLATE)), ((void *)0), (sizeof(OSSL_CRMF_ATTRIBUTETYPEANDVALUE)), "OSSL_CRMF_ATTRIBUTETYPEANDVALUE" };
  return &local_it;
}

c_fn OSSL_CRMF_ATTRIBUTETYPEANDVALUE * d2i_OSSL_CRMF_ATTRIBUTETYPEANDVALUE(OSSL_CRMF_ATTRIBUTETYPEANDVALUE * * a, const unsigned char * * in, long len) {
  return (OSSL_CRMF_ATTRIBUTETYPEANDVALUE *)ASN1_item_d2i((ASN1_VALUE * *)a, in, len, (OSSL_CRMF_ATTRIBUTETYPEANDVALUE_it()));
}

c_fn int i2d_OSSL_CRMF_ATTRIBUTETYPEANDVALUE(const OSSL_CRMF_ATTRIBUTETYPEANDVALUE * a, unsigned char * * out) {
  return ASN1_item_i2d((const ASN1_VALUE *)a, out, (OSSL_CRMF_ATTRIBUTETYPEANDVALUE_it()));
}

c_fn OSSL_CRMF_ATTRIBUTETYPEANDVALUE * OSSL_CRMF_ATTRIBUTETYPEANDVALUE_new(void) {
  return (OSSL_CRMF_ATTRIBUTETYPEANDVALUE *)ASN1_item_new((OSSL_CRMF_ATTRIBUTETYPEANDVALUE_it()));
}

c_fn void OSSL_CRMF_ATTRIBUTETYPEANDVALUE_free(OSSL_CRMF_ATTRIBUTETYPEANDVALUE * a) {
  ASN1_item_free((ASN1_VALUE *)a, (OSSL_CRMF_ATTRIBUTETYPEANDVALUE_it()));
}

c_fn OSSL_CRMF_ATTRIBUTETYPEANDVALUE * OSSL_CRMF_ATTRIBUTETYPEANDVALUE_dup(const OSSL_CRMF_ATTRIBUTETYPEANDVALUE * x) {
  return ASN1_item_dup((OSSL_CRMF_ATTRIBUTETYPEANDVALUE_it()), x);
}

c_global static const ASN1_TEMPLATE OSSL_CRMF_OPTIONALVALIDITY_seq_tt[2] = { { (((2 << 3) | (2 << 6)) | ((1))), (0), __builtin_offsetof(OSSL_CRMF_OPTIONALVALIDITY, notBefore), "notBefore", (ASN1_TIME_it) }, { (((2 << 3) | (2 << 6)) | ((1))), (1), __builtin_offsetof(OSSL_CRMF_OPTIONALVALIDITY, notAfter), "notAfter", (ASN1_TIME_it) } };

c_fn const ASN1_ITEM * OSSL_CRMF_OPTIONALVALIDITY_it(void) {
  static const ASN1_ITEM local_it = { 1, 16, OSSL_CRMF_OPTIONALVALIDITY_seq_tt, (sizeof((OSSL_CRMF_OPTIONALVALIDITY_seq_tt))) / (sizeof(ASN1_TEMPLATE)), ((void *)0), (sizeof(OSSL_CRMF_OPTIONALVALIDITY)), "OSSL_CRMF_OPTIONALVALIDITY" };
  return &local_it;
}

c_fn OSSL_CRMF_OPTIONALVALIDITY * d2i_OSSL_CRMF_OPTIONALVALIDITY(OSSL_CRMF_OPTIONALVALIDITY * * a, const unsigned char * * in, long len) {
  return (OSSL_CRMF_OPTIONALVALIDITY *)ASN1_item_d2i((ASN1_VALUE * *)a, in, len, (OSSL_CRMF_OPTIONALVALIDITY_it()));
}

c_fn int i2d_OSSL_CRMF_OPTIONALVALIDITY(const OSSL_CRMF_OPTIONALVALIDITY * a, unsigned char * * out) {
  return ASN1_item_i2d((const ASN1_VALUE *)a, out, (OSSL_CRMF_OPTIONALVALIDITY_it()));
}

c_fn OSSL_CRMF_OPTIONALVALIDITY * OSSL_CRMF_OPTIONALVALIDITY_new(void) {
  return (OSSL_CRMF_OPTIONALVALIDITY *)ASN1_item_new((OSSL_CRMF_OPTIONALVALIDITY_it()));
}

c_fn void OSSL_CRMF_OPTIONALVALIDITY_free(OSSL_CRMF_OPTIONALVALIDITY * a) {
  ASN1_item_free((ASN1_VALUE *)a, (OSSL_CRMF_OPTIONALVALIDITY_it()));
}

c_global static const ASN1_TEMPLATE OSSL_CRMF_CERTTEMPLATE_seq_tt[10] = {
  { (((1 << 3) | (2 << 6)) | ((1))), (0), __builtin_offsetof(OSSL_CRMF_CERTTEMPLATE, version), "version", (ASN1_INTEGER_it) }, { (((1 << 3) | (2 << 6)) | ((1))), (1), __builtin_offsetof(OSSL_CRMF_CERTTEMPLATE, serialNumber), "serialNumber", (ASN1_INTEGER_it) }, { (((1 << 3) | (2 << 6)) | ((1))), (2), __builtin_offsetof(OSSL_CRMF_CERTTEMPLATE, signingAlg), "signingAlg", (X509_ALGOR_it) }, { (((2 << 3) | (2 << 6)) | ((1))), (3), __builtin_offsetof(OSSL_CRMF_CERTTEMPLATE, issuer), "issuer", (X509_NAME_it) }, { (((1 << 3) | (2 << 6)) | ((1))), (4), __builtin_offsetof(OSSL_CRMF_CERTTEMPLATE, validity), "validity", (OSSL_CRMF_OPTIONALVALIDITY_it) }, { (((2 << 3) | (2 << 6)) | ((1))), (5), __builtin_offsetof(OSSL_CRMF_CERTTEMPLATE, subject), "subject", (X509_NAME_it) }, { (((1 << 3) | (2 << 6)) | ((1))), (6), __builtin_offsetof(OSSL_CRMF_CERTTEMPLATE, publicKey), "publicKey", (X509_PUBKEY_it) }, { (((1 << 3) | (2 << 6)) | ((1))), (7), __builtin_offsetof(OSSL_CRMF_CERTTEMPLATE, issuerUID), "issuerUID", (ASN1_BIT_STRING_it) },
  { (((1 << 3) | (2 << 6)) | ((1))), (8), __builtin_offsetof(OSSL_CRMF_CERTTEMPLATE, subjectUID), "subjectUID", (ASN1_BIT_STRING_it) }, { (((1 << 3) | (2 << 6)) | ((2 << 1) | (1))), (9), __builtin_offsetof(OSSL_CRMF_CERTTEMPLATE, extensions), "extensions", (X509_EXTENSION_it) }
};

c_fn const ASN1_ITEM * OSSL_CRMF_CERTTEMPLATE_it(void) {
  static const ASN1_ITEM local_it = { 1, 16, OSSL_CRMF_CERTTEMPLATE_seq_tt, (sizeof((OSSL_CRMF_CERTTEMPLATE_seq_tt))) / (sizeof(ASN1_TEMPLATE)), ((void *)0), (sizeof(OSSL_CRMF_CERTTEMPLATE)), "OSSL_CRMF_CERTTEMPLATE" };
  return &local_it;
}

c_fn OSSL_CRMF_CERTTEMPLATE * d2i_OSSL_CRMF_CERTTEMPLATE(OSSL_CRMF_CERTTEMPLATE * * a, const unsigned char * * in, long len) {
  return (OSSL_CRMF_CERTTEMPLATE *)ASN1_item_d2i((ASN1_VALUE * *)a, in, len, (OSSL_CRMF_CERTTEMPLATE_it()));
}

c_fn int i2d_OSSL_CRMF_CERTTEMPLATE(const OSSL_CRMF_CERTTEMPLATE * a, unsigned char * * out) {
  return ASN1_item_i2d((const ASN1_VALUE *)a, out, (OSSL_CRMF_CERTTEMPLATE_it()));
}

c_fn OSSL_CRMF_CERTTEMPLATE * OSSL_CRMF_CERTTEMPLATE_new(void) {
  return (OSSL_CRMF_CERTTEMPLATE *)ASN1_item_new((OSSL_CRMF_CERTTEMPLATE_it()));
}

c_fn void OSSL_CRMF_CERTTEMPLATE_free(OSSL_CRMF_CERTTEMPLATE * a) {
  ASN1_item_free((ASN1_VALUE *)a, (OSSL_CRMF_CERTTEMPLATE_it()));
}

c_fn OSSL_CRMF_CERTTEMPLATE * OSSL_CRMF_CERTTEMPLATE_dup(const OSSL_CRMF_CERTTEMPLATE * x) {
  return ASN1_item_dup((OSSL_CRMF_CERTTEMPLATE_it()), x);
}

c_global static const ASN1_TEMPLATE OSSL_CRMF_CERTREQUEST_seq_tt[3] = { { (0), (0), __builtin_offsetof(OSSL_CRMF_CERTREQUEST, certReqId), "certReqId", (ASN1_INTEGER_it) }, { (0), (0), __builtin_offsetof(OSSL_CRMF_CERTREQUEST, certTemplate), "certTemplate", (OSSL_CRMF_CERTTEMPLATE_it) }, { ((2 << 1) | (1)), (0), __builtin_offsetof(OSSL_CRMF_CERTREQUEST, controls), "controls", (OSSL_CRMF_ATTRIBUTETYPEANDVALUE_it) } };

c_fn const ASN1_ITEM * OSSL_CRMF_CERTREQUEST_it(void) {
  static const ASN1_ITEM local_it = { 1, 16, OSSL_CRMF_CERTREQUEST_seq_tt, (sizeof((OSSL_CRMF_CERTREQUEST_seq_tt))) / (sizeof(ASN1_TEMPLATE)), ((void *)0), (sizeof(OSSL_CRMF_CERTREQUEST)), "OSSL_CRMF_CERTREQUEST" };
  return &local_it;
}

c_fn OSSL_CRMF_CERTREQUEST * d2i_OSSL_CRMF_CERTREQUEST(OSSL_CRMF_CERTREQUEST * * a, const unsigned char * * in, long len) {
  return (OSSL_CRMF_CERTREQUEST *)ASN1_item_d2i((ASN1_VALUE * *)a, in, len, (OSSL_CRMF_CERTREQUEST_it()));
}

c_fn int i2d_OSSL_CRMF_CERTREQUEST(const OSSL_CRMF_CERTREQUEST * a, unsigned char * * out) {
  return ASN1_item_i2d((const ASN1_VALUE *)a, out, (OSSL_CRMF_CERTREQUEST_it()));
}

c_fn OSSL_CRMF_CERTREQUEST * OSSL_CRMF_CERTREQUEST_new(void) {
  return (OSSL_CRMF_CERTREQUEST *)ASN1_item_new((OSSL_CRMF_CERTREQUEST_it()));
}

c_fn void OSSL_CRMF_CERTREQUEST_free(OSSL_CRMF_CERTREQUEST * a) {
  ASN1_item_free((ASN1_VALUE *)a, (OSSL_CRMF_CERTREQUEST_it()));
}

c_fn OSSL_CRMF_CERTREQUEST * OSSL_CRMF_CERTREQUEST_dup(const OSSL_CRMF_CERTREQUEST * x) {
  return ASN1_item_dup((OSSL_CRMF_CERTREQUEST_it()), x);
}

c_global static const ASN1_TEMPLATE OSSL_CRMF_MSG_seq_tt[3] = { { (0), (0), __builtin_offsetof(OSSL_CRMF_MSG, certReq), "certReq", (OSSL_CRMF_CERTREQUEST_it) }, { ((1)), (0), __builtin_offsetof(OSSL_CRMF_MSG, popo), "popo", (OSSL_CRMF_POPO_it) }, { ((2 << 1) | (1)), (0), __builtin_offsetof(OSSL_CRMF_MSG, regInfo), "regInfo", (OSSL_CRMF_ATTRIBUTETYPEANDVALUE_it) } };

c_fn const ASN1_ITEM * OSSL_CRMF_MSG_it(void) {
  static const ASN1_ITEM local_it = { 1, 16, OSSL_CRMF_MSG_seq_tt, (sizeof((OSSL_CRMF_MSG_seq_tt))) / (sizeof(ASN1_TEMPLATE)), ((void *)0), (sizeof(OSSL_CRMF_MSG)), "OSSL_CRMF_MSG" };
  return &local_it;
}

c_fn OSSL_CRMF_MSG * d2i_OSSL_CRMF_MSG(OSSL_CRMF_MSG * * a, const unsigned char * * in, long len) {
  return (OSSL_CRMF_MSG *)ASN1_item_d2i((ASN1_VALUE * *)a, in, len, (OSSL_CRMF_MSG_it()));
}

c_fn int i2d_OSSL_CRMF_MSG(const OSSL_CRMF_MSG * a, unsigned char * * out) {
  return ASN1_item_i2d((const ASN1_VALUE *)a, out, (OSSL_CRMF_MSG_it()));
}

c_fn OSSL_CRMF_MSG * OSSL_CRMF_MSG_new(void) {
  return (OSSL_CRMF_MSG *)ASN1_item_new((OSSL_CRMF_MSG_it()));
}

c_fn void OSSL_CRMF_MSG_free(OSSL_CRMF_MSG * a) {
  ASN1_item_free((ASN1_VALUE *)a, (OSSL_CRMF_MSG_it()));
}

c_fn OSSL_CRMF_MSG * OSSL_CRMF_MSG_dup(const OSSL_CRMF_MSG * x) {
  return ASN1_item_dup((OSSL_CRMF_MSG_it()), x);
}

c_global static const ASN1_TEMPLATE OSSL_CRMF_MSGS_item_tt = { ((2 << 1)), (0), 0, "OSSL_CRMF_MSGS", (OSSL_CRMF_MSG_it) };

c_fn const ASN1_ITEM * OSSL_CRMF_MSGS_it(void) {
  static const ASN1_ITEM local_it = { 0, -1, &OSSL_CRMF_MSGS_item_tt, 0, ((void *)0), 0, "OSSL_CRMF_MSGS" };
  return &local_it;
}

c_fn OSSL_CRMF_MSGS * d2i_OSSL_CRMF_MSGS(OSSL_CRMF_MSGS * * a, const unsigned char * * in, long len) {
  return (OSSL_CRMF_MSGS *)ASN1_item_d2i((ASN1_VALUE * *)a, in, len, (OSSL_CRMF_MSGS_it()));
}

c_fn int i2d_OSSL_CRMF_MSGS(const OSSL_CRMF_MSGS * a, unsigned char * * out) {
  return ASN1_item_i2d((const ASN1_VALUE *)a, out, (OSSL_CRMF_MSGS_it()));
}

c_fn OSSL_CRMF_MSGS * OSSL_CRMF_MSGS_new(void) {
  return (OSSL_CRMF_MSGS *)ASN1_item_new((OSSL_CRMF_MSGS_it()));
}

c_fn void OSSL_CRMF_MSGS_free(OSSL_CRMF_MSGS * a) {
  ASN1_item_free((ASN1_VALUE *)a, (OSSL_CRMF_MSGS_it()));
}

c_tu_end sourceTU

end OpenSSL.CryptoCrmf.CrmfAsn
