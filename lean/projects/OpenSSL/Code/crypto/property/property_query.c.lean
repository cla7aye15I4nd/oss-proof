import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.CryptoProperty.PropertyQuery

open C99

c_tu_begin sourceTU "crypto/property/property_query.c"

c_typedef long __int64_t;

c_typedef __int64_t int64_t;

c_fwd struct ossl_lib_ctx_st;

c_typedef struct ossl_lib_ctx_st OSSL_LIB_CTX;

c_typedef int (*c2lean_fp_1)(const void *, const void *);

c_proto const void * ossl_bsearch(const void * key, const void * base, int num, int size, int (*cmp)(const void *, const void *), int (*cmp_thunk)(c2lean_fp_1, const void *, const void *), int flags);

c_fwd struct ossl_property_list_st;

c_typedef struct ossl_property_list_st OSSL_PROPERTY_LIST;

c_typedef enum { OSSL_PROPERTY_TYPE_STRING, OSSL_PROPERTY_TYPE_NUMBER, OSSL_PROPERTY_TYPE_VALUE_UNDEFINED } OSSL_PROPERTY_TYPE;

c_fwd struct ossl_property_definition_st;

c_typedef struct ossl_property_definition_st OSSL_PROPERTY_DEFINITION;

c_proto const OSSL_PROPERTY_DEFINITION * ossl_property_find_property(const OSSL_PROPERTY_LIST * list, OSSL_LIB_CTX * libctx, const char * name);

c_typedef int OSSL_PROPERTY_IDX;

c_typedef enum { OSSL_PROPERTY_OPER_EQ, OSSL_PROPERTY_OPER_NE, OSSL_PROPERTY_OVERRIDE } OSSL_PROPERTY_OPER;

c_struct ossl_property_definition_st {
  OSSL_PROPERTY_IDX name_idx;
  OSSL_PROPERTY_TYPE type;
  OSSL_PROPERTY_OPER oper;
  unsigned int optional : 1;
  union {
    int64_t int_val;
    OSSL_PROPERTY_IDX str_val;
  } v;
};

c_struct ossl_property_list_st {
  int num_properties;
  unsigned int has_optional : 1;
  OSSL_PROPERTY_DEFINITION properties[1];
};

c_proto OSSL_PROPERTY_IDX ossl_property_name(OSSL_LIB_CTX * ctx, const char * s, int create);

c_proto const char * ossl_property_value_str(OSSL_LIB_CTX * ctx, OSSL_PROPERTY_IDX idx);

c_fn static int property_idx_cmp(const void * keyp, const void * compare) {
  OSSL_PROPERTY_IDX key = *(const OSSL_PROPERTY_IDX *)keyp;
  const OSSL_PROPERTY_DEFINITION * defn = (const OSSL_PROPERTY_DEFINITION *)compare;
  return key - defn->name_idx;
}

c_fn const OSSL_PROPERTY_DEFINITION * ossl_property_find_property(const OSSL_PROPERTY_LIST * list, OSSL_LIB_CTX * libctx, const char * name) {
  OSSL_PROPERTY_IDX name_idx;
  if (list == ((void *)0) || name == ((void *)0) || (name_idx = ossl_property_name(libctx, name, 0)) == 0)
    return ((void *)0);
  return ossl_bsearch(&name_idx, list->properties, list->num_properties, (sizeof((*list->properties))), &property_idx_cmp, ((void *)0), 0);
}

c_fn OSSL_PROPERTY_TYPE ossl_property_get_type(const OSSL_PROPERTY_DEFINITION * prop) {
  return prop->type;
}

c_fn const char * ossl_property_get_string_value(OSSL_LIB_CTX * libctx, const OSSL_PROPERTY_DEFINITION * prop) {
  const char * value = ((void *)0);
  if (prop != ((void *)0) && prop->type == OSSL_PROPERTY_TYPE_STRING)
    value = ossl_property_value_str(libctx, prop->v.str_val);
  return value;
}

c_fn int64_t ossl_property_get_number_value(const OSSL_PROPERTY_DEFINITION * prop) {
  int64_t value = 0;
  if (prop != ((void *)0) && prop->type == OSSL_PROPERTY_TYPE_NUMBER)
    value = prop->v.int_val;
  return value;
}

c_fn int ossl_property_has_optional(const OSSL_PROPERTY_LIST * query) {
  return query->has_optional ? 1 : 0;
}

c_fn int ossl_property_is_enabled(OSSL_LIB_CTX * ctx, const char * property_name, const OSSL_PROPERTY_LIST * prop_list) {
  const OSSL_PROPERTY_DEFINITION * prop;
  prop = ossl_property_find_property(prop_list, ctx, property_name);
  if (prop == ((void *)0) || prop->optional || prop->oper == OSSL_PROPERTY_OVERRIDE)
    return 0;
  return (prop->type == OSSL_PROPERTY_TYPE_STRING && ((prop->oper == OSSL_PROPERTY_OPER_EQ && prop->v.str_val == 1) || (prop->oper == OSSL_PROPERTY_OPER_NE && prop->v.str_val != 1)));
}

c_tu_end sourceTU

end OpenSSL.CryptoProperty.PropertyQuery
