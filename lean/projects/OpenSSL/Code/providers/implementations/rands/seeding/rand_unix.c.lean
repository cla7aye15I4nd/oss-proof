import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.ProvidersImplementationsRandsSeeding.RandUnix

open C99

c_tu_begin sourceTU "providers/implementations/rands/seeding/rand_unix.c"


c_typedef unsigned long __uint64_t;

c_typedef unsigned long __dev_t;

c_typedef unsigned int __uid_t;

c_typedef unsigned int __gid_t;

c_typedef unsigned long __ino_t;

c_typedef unsigned int __mode_t;

c_typedef unsigned long __nlink_t;

c_typedef long __off_t;

c_typedef int __pid_t;

c_typedef long __time_t;

c_typedef long __suseconds_t;

c_typedef int __key_t;

c_typedef int __clockid_t;

c_typedef long __blksize_t;

c_typedef long __blkcnt_t;

c_typedef long __ssize_t;

c_typedef long __syscall_slong_t;

c_typedef __uint64_t uint64_t;

c_typedef __ino_t ino_t;

c_typedef __dev_t dev_t;

c_typedef __mode_t mode_t;

c_typedef __pid_t pid_t;

c_typedef __ssize_t ssize_t;

c_typedef __key_t key_t;

c_typedef __clockid_t clockid_t;

c_typedef __time_t time_t;

c_typedef unsigned long size_t;

c_struct timeval {
  __time_t tv_sec;
  __suseconds_t tv_usec;
};

c_struct timespec {
  __time_t tv_sec;
  __syscall_slong_t tv_nsec;
};

c_typedef long __fd_mask;

c_typedef struct {
  __fd_mask fds_bits[16];
} fd_set;

c_proto extern int select(int __nfds, fd_set * __readfds, fd_set * __writefds, fd_set * __exceptfds, struct timeval * __timeout);

c_typedef unsigned long pthread_t;

c_pp "extern time_t time(time_t *) __attribute__((nothrow));"
c_proto extern time_t time(time_t * __timer);

c_pp "extern int clock_gettime(clockid_t, struct timespec *) __attribute__((nothrow, nonnull(2)));"
c_proto extern int clock_gettime(clockid_t __clock_id, struct timespec * __tp);

c_typedef pthread_t CRYPTO_THREAD_ID;

c_proto CRYPTO_THREAD_ID CRYPTO_THREAD_get_current_id(void);

c_pp "extern int gettimeofday(struct timeval *restrict, void *restrict) __attribute__((nothrow, nonnull(1)));"
c_proto extern int gettimeofday(struct timeval * __tv, void * __tz);

c_proto extern int close(int __fd);

c_proto extern ssize_t read(int __fd, void * __buf, size_t __nbytes);

c_pp "extern __pid_t getpid(void) __attribute__((nothrow));"
c_proto extern __pid_t getpid(void);

c_pp "extern long syscall(long, ...) __attribute__((nothrow));"
c_proto extern long syscall(long __sysno, ...);

c_pp "extern void * memset(void *, int, size_t) __attribute__((nothrow, nonnull(1)));"
c_proto extern void * memset(void * __s, int __c, size_t __n);

c_pp "extern char * strchr(const char *, int) __attribute__((nothrow, pure, nonnull(1)));"
c_proto extern char * strchr(const char * __s, int __c);

c_pp "extern int * __errno_location(void) __attribute__((nothrow, const));"
c_proto extern int * __errno_location(void);

c_proto int ossl_strtoint(const char * str, char * * endptr, int base, int * result);

c_struct rand_pool_st {
  unsigned char * buffer;
  size_t len;
  int attached;
  int secure;
  size_t min_len;
  size_t max_len;
  size_t alloc_len;
  size_t entropy;
  size_t entropy_requested;
};

c_typedef struct rand_pool_st RAND_POOL;

c_proto size_t ossl_rand_pool_entropy_available(RAND_POOL * pool);

c_proto size_t ossl_rand_pool_bytes_needed(RAND_POOL * pool, unsigned int entropy_factor);

c_proto int ossl_rand_pool_add(RAND_POOL * pool, const unsigned char * buffer, size_t len, size_t entropy);

c_proto unsigned char * ossl_rand_pool_add_begin(RAND_POOL * pool, size_t len);

c_proto int ossl_rand_pool_add_end(RAND_POOL * pool, size_t len, size_t entropy);

c_proto void ossl_rand_pool_cleanup(void);

c_pp "extern int shmget(key_t, size_t, int) __attribute__((nothrow));"
c_proto extern int shmget(key_t __key, size_t __size, int __shmflg);

c_pp "extern void * shmat(int, const void *, int) __attribute__((nothrow));"
c_proto extern void * shmat(int __shmid, const void * __shmaddr, int __shmflg);

c_pp "extern int shmdt(const void *) __attribute__((nothrow));"
c_proto extern int shmdt(const void * __shmaddr);

c_struct utsname {
  char sysname[65];
  char nodename[65];
  char release[65];
  char version[65];
  char machine[65];
  char domainname[65];
};

c_pp "extern int uname(struct utsname *) __attribute__((nothrow));"
c_proto extern int uname(struct utsname * __name);

c_struct stat {
  __dev_t st_dev;
  __ino_t st_ino;
  __nlink_t st_nlink;
  __mode_t st_mode;
  __uid_t st_uid;
  __gid_t st_gid;
  int __pad0;
  __dev_t st_rdev;
  __off_t st_size;
  __blksize_t st_blksize;
  __blkcnt_t st_blocks;
  struct timespec st_atim;
  struct timespec st_mtim;
  struct timespec st_ctim;
  __syscall_slong_t __glibc_reserved[3];
};

c_pp "extern int fstat(int, struct stat *) __attribute__((nothrow, nonnull(2)));"
c_proto extern int fstat(int __fd, struct stat * __buf);

c_pp "extern int open(const char *, int, ...) __attribute__((nonnull(1)));"
c_proto extern int open(const char * __file, int __oflag, ...);

c_proto static uint64_t get_time_stamp(void);

c_pp "extern int getentropy(void *, size_t) __attribute__((weak));"
c_proto extern int getentropy(void * buffer, size_t length);

c_fn static ssize_t syscall_random(void * buf, size_t buflen) {
  if (getentropy != ((void *)0)) {
    if (getentropy(buf, buflen) == 0)
      return (ssize_t)buflen;
    if ((*__errno_location()) != 38)
      return -1;
  }
  return syscall(318, buf, buflen, 0);
}

c_global static const char * random_device_paths[4] = { "/dev/urandom", "/dev/random", "/dev/hwrng", "/dev/srandom" };

c_struct random_device {
  int fd;
  dev_t dev;
  ino_t ino;
  mode_t mode;
  dev_t rdev;
};

c_global static struct random_device random_devices[4];

c_global static int keep_random_devices_open = 1;

c_global static void * shm_addr;

c_fn static int wait_random_seeded(void) {
  static int seeded = 114 < 0;
  static const int kernel_version[2] = { 4, 8 };
  int kernel[2];
  int shm_id;
  int fd;
  int r;
  char c;
  char * p;
  struct utsname un;
  fd_set fds;
  if (!seeded) {
    if ((shm_id = shmget(114, 1, 0)) == -1) {
      if (uname(&un) == 0) {
        int val;
        char * end;
        kernel[0] = (ossl_strtoint(un.release, &end, 10, &val) && (*end == '.' || *end == '\x00')) ? val : 0;
        p = strchr(un.release, '.');
        kernel[1] = (p != ((void *)0) && ossl_strtoint(p + 1, &end, 10, &val) && (*end == '.' || *end == '\x00')) ? val : 0;
        if (kernel[0] > kernel_version[0] || (kernel[0] == kernel_version[0] && kernel[1] >= kernel_version[1])) {
          return 0;
        }
      }
      if ((fd = open("/dev/random", 0)) != -1) {
        if (1 && fd < 1024) {
          do {
            unsigned int __i;
            fd_set * __arr = (&fds);
            for (__i = 0; __i < (sizeof(fd_set)) / (sizeof(__fd_mask)); ++__i)
              ((__arr)->fds_bits)[__i] = 0;
          } while (0);
          ((void)(((&fds)->fds_bits)[((fd) / (8 * (int)(sizeof(__fd_mask))))] |= ((__fd_mask)(1UL << ((fd) % (8 * (int)(sizeof(__fd_mask))))))));
          while ((r = select(fd + 1, &fds, ((void *)0), ((void *)0), ((void *)0))) < 0 && (*__errno_location()) == 4)
            ;
        } else {
          while ((r = read(fd, &c, 1)) < 0 && (*__errno_location()) == 4)
            ;
        }
        close(fd);
        if (r == 1) {
          seeded = 1;
          shm_id = shmget(114, 1, 512 | 256 | (256 >> 3) | ((256 >> 3) >> 3));
        }
      }
    }
    if (shm_id != -1) {
      seeded = 1;
      shm_addr = shmat(shm_id, ((void *)0), 4096);
      if (shm_addr == (void *)-1)
        shm_addr = ((void *)0);
    }
  }
  return seeded;
}

c_fn static int check_random_device(struct random_device * rd) {
  struct stat st;
  return rd->fd != -1 && fstat(rd->fd, &st) != -1 && rd->dev == st.st_dev && rd->ino == st.st_ino && ((rd->mode ^ st.st_mode) & ~((256 | 128 | 64) | ((256 | 128 | 64) >> 3) | (((256 | 128 | 64) >> 3) >> 3))) == 0 && rd->rdev == st.st_rdev;
}

c_fn static int get_random_device(size_t n) {
  struct stat st;
  struct random_device * rd = &random_devices[n];
  if (check_random_device(rd))
    return rd->fd;
  if ((rd->fd = open(random_device_paths[n], 0)) == -1)
    return rd->fd;
  if (fstat(rd->fd, &st) != -1) {
    rd->dev = st.st_dev;
    rd->ino = st.st_ino;
    rd->mode = st.st_mode;
    rd->rdev = st.st_rdev;
  } else {
    close(rd->fd);
    rd->fd = -1;
  }
  return rd->fd;
}

c_fn static void close_random_device(size_t n) {
  struct random_device * rd = &random_devices[n];
  if (check_random_device(rd))
    close(rd->fd);
  rd->fd = -1;
}

c_fn int ossl_rand_pool_init(void) {
  size_t i;
  for (i = 0; i < ((sizeof((random_devices))) / (sizeof(((random_devices)[0])))); i++)
    random_devices[i].fd = -1;
  return 1;
}

c_fn void ossl_rand_pool_cleanup(void) {
  size_t i;
  for (i = 0; i < ((sizeof((random_devices))) / (sizeof(((random_devices)[0])))); i++)
    close_random_device(i);
  if (shm_addr != ((void *)0)) {
    shmdt(shm_addr);
    shm_addr = ((void *)0);
  }
}

c_fn void ossl_rand_pool_keep_random_devices_open(int keep) {
  if (!keep)
    ossl_rand_pool_cleanup();
  keep_random_devices_open = keep;
}

c_fn size_t ossl_pool_acquire_entropy(RAND_POOL * pool) {
  size_t entropy_available = 0;
  (void)entropy_available;
  {
    size_t bytes_needed;
    unsigned char * buffer;
    ssize_t bytes;
    int attempts = 3;
    bytes_needed = ossl_rand_pool_bytes_needed(pool, 1);
    while (bytes_needed != 0 && attempts.- > 0) {
      buffer = ossl_rand_pool_add_begin(pool, bytes_needed);
      bytes = syscall_random(buffer, bytes_needed);
      if (bytes > 0) {
        ossl_rand_pool_add_end(pool, bytes, 8 * bytes);
        bytes_needed -= bytes;
        attempts = 3;
      } else
        if (bytes < 0 && (*__errno_location()) != 4) {
          break;
        }
    }
  }
  entropy_available = ossl_rand_pool_entropy_available(pool);
  if (entropy_available > 0)
    return entropy_available;
  if (wait_random_seeded()) {
    size_t bytes_needed;
    unsigned char * buffer;
    size_t i;
    bytes_needed = ossl_rand_pool_bytes_needed(pool, 1);
    for (i = 0; bytes_needed > 0 && i < ((sizeof((random_device_paths))) / (sizeof(((random_device_paths)[0])))); i++) {
      ssize_t bytes = 0;
      int attempts = 3;
      const int fd = get_random_device(i);
      if (fd == -1)
        continue;
      while (bytes_needed != 0 && attempts.- > 0) {
        buffer = ossl_rand_pool_add_begin(pool, bytes_needed);
        bytes = read(fd, buffer, bytes_needed);
        if (bytes > 0) {
          ossl_rand_pool_add_end(pool, bytes, 8 * bytes);
          bytes_needed -= bytes;
          attempts = 3;
        } else
          if (bytes < 0 && (*__errno_location()) != 4) {
            break;
          }
      }
      if (bytes < 0 || !keep_random_devices_open)
        close_random_device(i);
      bytes_needed = ossl_rand_pool_bytes_needed(pool, 1);
    }
    entropy_available = ossl_rand_pool_entropy_available(pool);
    if (entropy_available > 0)
      return entropy_available;
  }
  return ossl_rand_pool_entropy_available(pool);
}

c_struct c2lean_anon_1 {
  pid_t pid;
  CRYPTO_THREAD_ID tid;
  uint64_t time;
};

c_fn int ossl_pool_add_nonce_data(RAND_POOL * pool) {
  struct c2lean_anon_1 data;
  memset(&data, 0, (sizeof((data))));
  data.pid = getpid();
  data.tid = CRYPTO_THREAD_get_current_id();
  data.time = get_time_stamp();
  return ossl_rand_pool_add(pool, (unsigned char *)&data, (sizeof((data))), 0);
}

c_fn static uint64_t get_time_stamp(void) {
  {
    struct timespec ts;
    if (clock_gettime(0, &ts) == 0)
      return ((((uint64_t)(ts.tv_sec)) << 32) + (ts.tv_nsec));
  }
  {
    struct timeval tv;
    if (gettimeofday(&tv, ((void *)0)) == 0)
      return ((((uint64_t)(tv.tv_sec)) << 32) + (tv.tv_usec));
  }
  return time(((void *)0));
}

c_tu_end sourceTU

end OpenSSL.ProvidersImplementationsRandsSeeding.RandUnix
