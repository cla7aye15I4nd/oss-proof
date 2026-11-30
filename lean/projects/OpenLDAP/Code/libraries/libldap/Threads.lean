-- upstream-unit: openldap-ldap libraries/libldap/threads.c
import C99.DSL.Code
import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenLDAP.Code.libraries.libldap.Threads

open C99

c_tu_begin sourceTU "threads.c"

c_typedef unsigned long pthread_t;

c_proto extern unsigned int sleep(unsigned int __seconds);

c_proto extern int ldap_int_thread_initialize(void);

c_proto extern int ldap_int_thread_destroy(void);

c_typedef pthread_t ldap_int_thread_t;

c_proto extern int ldap_int_thread_pool_startup(void);

c_proto extern int ldap_int_thread_pool_shutdown(void);

c_typedef ldap_int_thread_t ldap_pvt_thread_t;

c_proto extern ldap_pvt_thread_t ldap_pvt_thread_self(void);

#[unproved]
c_fn int ldap_pvt_thread_initialize(void) {
  int rc;
  static int init = 0;
  ldap_pvt_thread_t tid;
  if (init++)
    return -1;
  rc = ldap_int_thread_initialize();
  if (rc)
    return rc;
  rc = ldap_int_thread_pool_startup();
  if (rc)
    return rc;
  tid = ldap_pvt_thread_self();
  return 0;
}

abbrev «ldap_pvt_thread_initialize» := sourceTU_fn_ldap_pvt_thread_initialize

#[unproved]
c_fn int ldap_pvt_thread_destroy(void) {
  (void)ldap_int_thread_pool_shutdown();
  return ldap_int_thread_destroy();
}

abbrev «ldap_pvt_thread_destroy» := sourceTU_fn_ldap_pvt_thread_destroy

#[unproved]
c_fn unsigned int ldap_pvt_thread_sleep(unsigned int interval) {
  sleep(interval);
  return 0;
}

abbrev «ldap_pvt_thread_sleep» := sourceTU_fn_ldap_pvt_thread_sleep

c_tu_end sourceTU

end OpenLDAP.Code.libraries.libldap.Threads
