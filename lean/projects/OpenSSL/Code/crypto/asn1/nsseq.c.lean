import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.CryptoAsn1.Nsseq

open C99

c_tu_begin sourceTU "crypto/asn1/nsseq.c"

c_fwd struct asn1_object_st;

c_typedef struct asn1_object_st ASN1_OBJECT;

c_fwd struct ASN1_ITEM_st;

c_typedef struct ASN1_ITEM_st ASN1_ITEM;

c_fwd struct ASN1_TEMPLATE_st;

c_typedef struct ASN1_TEMPLATE_st ASN1_TEMPLATE;

c_fwd struct ASN1_VALUE_st;

c_typedef struct ASN1_VALUE_st ASN1_VALUE;

c_typedef_fn const ASN1_ITEM * ASN1_ITEM_EXP(void);

c_proto extern const ASN1_ITEM * ASN1_OBJECT_it(void);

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

c_struct ASN1_ITEM_st {
  char itype;
  long utype;
  const ASN1_TEMPLATE * templates;
  long tcount;
  const void * funcs;
  long size;
  const char * sname;
};

c_typedef_fn int ASN1_aux_cb(int, ASN1_VALUE * *, const ASN1_ITEM *, void *);

c_typedef_fn int ASN1_aux_const_cb(int, const ASN1_VALUE * *, const ASN1_ITEM *, void *);

c_struct ASN1_AUX_st {
  void * app_data;
  int flags;
  int ref_offset;
  int ref_lock;
  ASN1_aux_cb * asn1_cb;
  int enc_offset;
  ASN1_aux_const_cb * asn1_const_cb;
};

c_typedef struct ASN1_AUX_st ASN1_AUX;

c_proto ASN1_OBJECT * OBJ_nid2obj(int n);

c_fwd struct stack_st_X509;

c_struct Netscape_certificate_sequence {
  ASN1_OBJECT * type;
  struct stack_st_X509 * certs;
};

c_typedef struct Netscape_certificate_sequence NETSCAPE_CERT_SEQUENCE;

c_proto extern const ASN1_ITEM * X509_it(void);

c_proto extern const ASN1_ITEM * NETSCAPE_CERT_SEQUENCE_it(void);

c_fn static int nsseq_cb(int operation, ASN1_VALUE * * pval, const ASN1_ITEM * it, void * exarg) {
  if (operation == 1) {
    NETSCAPE_CERT_SEQUENCE * nsseq;
    nsseq = (NETSCAPE_CERT_SEQUENCE *)*pval;
    nsseq->type = OBJ_nid2obj(79);
  }
  return 1;
}

c_global static const ASN1_AUX NETSCAPE_CERT_SEQUENCE_aux = { ((void *)0), 0, 0, 0, nsseq_cb, 0, ((void *)0) };

c_global static const ASN1_TEMPLATE NETSCAPE_CERT_SEQUENCE_seq_tt[2] = { { (0), (0), __builtin_offsetof(NETSCAPE_CERT_SEQUENCE, type), "type", (ASN1_OBJECT_it) }, { (((2 << 3) | (2 << 6)) | ((2 << 1) | (1))), (0), __builtin_offsetof(NETSCAPE_CERT_SEQUENCE, certs), "certs", (X509_it) } };

c_fn const ASN1_ITEM * NETSCAPE_CERT_SEQUENCE_it(void) {
  static const ASN1_ITEM local_it = { 1, 16, NETSCAPE_CERT_SEQUENCE_seq_tt, (sizeof((NETSCAPE_CERT_SEQUENCE_seq_tt))) / (sizeof(ASN1_TEMPLATE)), &NETSCAPE_CERT_SEQUENCE_aux, (sizeof(NETSCAPE_CERT_SEQUENCE)), "NETSCAPE_CERT_SEQUENCE" };
  return &local_it;
}

c_fn NETSCAPE_CERT_SEQUENCE * d2i_NETSCAPE_CERT_SEQUENCE(NETSCAPE_CERT_SEQUENCE * * a, const unsigned char * * in, long len) {
  return (NETSCAPE_CERT_SEQUENCE *)ASN1_item_d2i((ASN1_VALUE * *)a, in, len, (NETSCAPE_CERT_SEQUENCE_it()));
}

c_fn int i2d_NETSCAPE_CERT_SEQUENCE(const NETSCAPE_CERT_SEQUENCE * a, unsigned char * * out) {
  return ASN1_item_i2d((const ASN1_VALUE *)a, out, (NETSCAPE_CERT_SEQUENCE_it()));
}

c_fn NETSCAPE_CERT_SEQUENCE * NETSCAPE_CERT_SEQUENCE_new(void) {
  return (NETSCAPE_CERT_SEQUENCE *)ASN1_item_new((NETSCAPE_CERT_SEQUENCE_it()));
}

c_fn void NETSCAPE_CERT_SEQUENCE_free(NETSCAPE_CERT_SEQUENCE * a) {
  ASN1_item_free((ASN1_VALUE *)a, (NETSCAPE_CERT_SEQUENCE_it()));
}

c_tu_end sourceTU

end OpenSSL.CryptoAsn1.Nsseq
