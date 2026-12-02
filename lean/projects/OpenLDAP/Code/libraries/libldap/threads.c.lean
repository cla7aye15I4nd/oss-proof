import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenLDAP.Libldap.Threads

open C99

c_tu_begin sourceTU "libraries/libldap/threads.c"

c_typedef unsigned long pthread_t;

c_proto extern unsigned int sleep(unsigned int __seconds);

c_proto extern int ldap_int_thread_initialize(void);

c_proto extern int ldap_int_thread_destroy(void);

c_typedef pthread_t ldap_int_thread_t;

c_proto extern int ldap_int_thread_pool_startup(void);

c_proto extern int ldap_int_thread_pool_shutdown(void);

c_typedef ldap_int_thread_t ldap_pvt_thread_t;

c_proto extern int ldap_pvt_thread_initialize(void);

c_proto extern int ldap_pvt_thread_destroy(void);

c_proto extern unsigned int ldap_pvt_thread_sleep(unsigned int s);

c_proto extern ldap_pvt_thread_t ldap_pvt_thread_self(void);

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

c_fn int ldap_pvt_thread_destroy(void) {
  (void)ldap_int_thread_pool_shutdown();
  return ldap_int_thread_destroy();
}

c_fn unsigned int ldap_pvt_thread_sleep(unsigned int interval) {
  sleep(interval);
  return 0;
}

c_tu_end sourceTU

end OpenLDAP.Libldap.Threads
