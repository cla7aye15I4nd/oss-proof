import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.CryptoOcsp.OcspHttp

open C99

c_tu_begin sourceTU "crypto/ocsp/ocsp_http.c"

c_fwd struct ASN1_ITEM_st;

c_typedef struct ASN1_ITEM_st ASN1_ITEM;

c_fwd struct bio_st;

c_typedef struct bio_st BIO;

c_fwd struct ossl_http_req_ctx_st;

c_typedef struct ossl_http_req_ctx_st OSSL_HTTP_REQ_CTX;

c_fwd struct ocsp_response_st;

c_typedef struct ocsp_response_st OCSP_RESPONSE;

c_fwd struct ASN1_VALUE_st;

c_typedef struct ASN1_VALUE_st ASN1_VALUE;

c_proto void * ASN1_item_d2i_bio(const ASN1_ITEM * it, BIO * in, void * pval);

c_proto OSSL_HTTP_REQ_CTX * OSSL_HTTP_REQ_CTX_new(BIO * wbio, BIO * rbio, int buf_size);

c_proto void OSSL_HTTP_REQ_CTX_free(OSSL_HTTP_REQ_CTX * rctx);

c_proto int OSSL_HTTP_REQ_CTX_set_request_line(OSSL_HTTP_REQ_CTX * rctx, int method_POST, const char * server, const char * port, const char * path);

c_proto int OSSL_HTTP_REQ_CTX_set_expected(OSSL_HTTP_REQ_CTX * rctx, const char * content_type, int asn1, int timeout, int keep_alive);

c_proto int OSSL_HTTP_REQ_CTX_set1_req(OSSL_HTTP_REQ_CTX * rctx, const char * content_type, const ASN1_ITEM * it, const ASN1_VALUE * req);

c_proto BIO * OSSL_HTTP_REQ_CTX_exchange(OSSL_HTTP_REQ_CTX * rctx);

c_fwd struct ocsp_request_st;

c_typedef struct ocsp_request_st OCSP_REQUEST;

c_proto OSSL_HTTP_REQ_CTX * OCSP_sendreq_new(BIO * io, const char * path, const OCSP_REQUEST * req, int buf_size);

c_proto extern const ASN1_ITEM * OCSP_RESPONSE_it(void);

c_proto extern const ASN1_ITEM * OCSP_REQUEST_it(void);

c_fn OSSL_HTTP_REQ_CTX * OCSP_sendreq_new(BIO * io, const char * path, const OCSP_REQUEST * req, int buf_size) {
  OSSL_HTTP_REQ_CTX * rctx = OSSL_HTTP_REQ_CTX_new(io, io, buf_size);
  if (rctx == ((void *)0))
    return ((void *)0);
  if (!OSSL_HTTP_REQ_CTX_set_request_line(rctx, 1, ((void *)0), ((void *)0), path))
    goto err;
  if (!OSSL_HTTP_REQ_CTX_set_expected(rctx, ((void *)0), 1, 0, 0))
    goto err;
  if (req != ((void *)0) && !OSSL_HTTP_REQ_CTX_set1_req(rctx, "application/ocsp-request", (OCSP_REQUEST_it()), (const ASN1_VALUE *)req))
    goto err;
  return rctx;
  err:
  OSSL_HTTP_REQ_CTX_free(rctx);
  return ((void *)0);
}

c_fn OCSP_RESPONSE * OCSP_sendreq_bio(BIO * b, const char * path, OCSP_REQUEST * req) {
  OCSP_RESPONSE * resp = ((void *)0);
  OSSL_HTTP_REQ_CTX * ctx;
  BIO * mem;
  ctx = OCSP_sendreq_new(b, path, req, 0);
  if (ctx == ((void *)0))
    return ((void *)0);
  mem = OSSL_HTTP_REQ_CTX_exchange(ctx);
  resp = (OCSP_RESPONSE *)ASN1_item_d2i_bio((OCSP_RESPONSE_it()), mem, ((void *)0));
  OSSL_HTTP_REQ_CTX_free(ctx);
  return resp;
}

c_tu_end sourceTU

end OpenSSL.CryptoOcsp.OcspHttp
