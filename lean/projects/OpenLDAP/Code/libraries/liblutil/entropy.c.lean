import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenLDAP.Liblutil.Entropy

open C99

c_tu_begin sourceTU "libraries/liblutil/entropy.c"


c_typedef unsigned long size_t;

c_typedef long __ssize_t;

c_typedef __ssize_t ssize_t;

c_proto extern int close(int __fd);

c_proto extern ssize_t read(int __fd, void * __buf, size_t __nbytes);

c_pp "extern int open(const char *, int, ...) __attribute__((nonnull(1)));"
c_proto extern int open(const char * __file, int __oflag, ...);

c_typedef unsigned long ber_len_t;

c_proto extern int lutil_entropy(unsigned char * buf, ber_len_t nbytes);

c_fn int lutil_entropy(unsigned char * buf, ber_len_t nbytes) {
  if (nbytes == 0)
    return 0;
  {
    int rc;
    int fd;
    int n = 0;
    fd = open("/dev/urandom", 0);
    if (fd < 0)
      return -1;
    do {
      rc = read(fd, buf, nbytes);
      if (rc <= 0)
        break;
      buf += rc;
      nbytes -= rc;
      if (++n >= 4)
        break;
    } while (nbytes > 0);
    close(fd);
    return nbytes > 0 ? -1 : 0;
  }
  return -1;
}

c_tu_end sourceTU

end OpenLDAP.Liblutil.Entropy
