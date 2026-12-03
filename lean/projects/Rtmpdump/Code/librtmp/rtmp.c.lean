import C99.DSL
import C99.Spec

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace Rtmpdump.Rtmp

open C99 Machine C99.Spec

/-! Wide, byte-granular specification predicates for `librtmp/rtmp.c`. -/

abbrev RtmpStructPtr (tags : TypeEnv) (m : Mem) (p : Val) (ty : CTy) : Prop :=
  ∃ b off blk, p = .ptr b off ∧ m.blocks b = some blk ∧
    Mem.inBounds blk off (sizeofTy tags ty) = true ∧
    Mem.isAligned blk off (alignofTy tags ty) = true

abbrev RtmpRetNull (r : Val) : Prop := r = .null

abbrev RtmpOwnedMod (owned : BlockSet) : BlockSet := owned

abbrev RtmpFreePre (owned : BlockSet) (m : Mem) (r : Val) : Prop :=
  r = .null ∨ ∃ b blk, r = .ptr b 0 ∧ m.blocks b = some blk ∧ blk.kind = .heap ∧ ¬ owned b

abbrev RtmpFreePost (m' : Mem) (r : Val) : Prop :=
  r = .null ∨ ∃ b, r = .ptr b 0 ∧ m'.blocks b = none

abbrev ReadRtmpPath (tags : TypeEnv) (m : Mem) (r : Val) (path : List String) (v : Val) : Prop :=
  ∃ b off foff fty, r = .ptr b off ∧ memberPath? tags (.structTy "RTMP") path = some (foff, fty) ∧
    Sem.readVal tags m b (Int64.ofInt (off.toInt + foff)) fty = some v

abbrev RtmpSbSocketPre (tags : TypeEnv) (m : Mem) (r : Val) : Prop :=
  RtmpStructPtr tags m r (.structTy "RTMP") ∧
  ∃ v : BitVec 32, ReadRtmpPath tags m r ["m_sb", "sb_socket"] (.int .i32 v)

abbrev RtmpIsConnectedPost (tags : TypeEnv) (m' : Mem) (r : Val) (ret : Int32) : Prop :=
  ∃ v : BitVec 32, ReadRtmpPath tags m' r ["m_sb", "sb_socket"] (.int .i32 v) ∧
    ret = (if v == (-1 : BitVec 32) then 0 else 1)

abbrev RtmpSocketPost (tags : TypeEnv) (m' : Mem) (r : Val) (ret : Int32) : Prop :=
  ReadRtmpPath tags m' r ["m_sb", "sb_socket"] (.int .i32 ret.toBitVec)

abbrev RtmpSbTimedoutPre (tags : TypeEnv) (m : Mem) (r : Val) : Prop :=
  RtmpStructPtr tags m r (.structTy "RTMP") ∧
  ∃ v : BitVec 32, ReadRtmpPath tags m r ["m_sb", "sb_timedout"] (.int .i32 v)

abbrev RtmpIsTimedoutPost (tags : TypeEnv) (m' : Mem) (r : Val) (ret : Int32) : Prop :=
  ReadRtmpPath tags m' r ["m_sb", "sb_timedout"] (.int .i32 ret.toBitVec)

abbrev RtmpDurationPre (tags : TypeEnv) (m : Mem) (r : Val) : Prop :=
  RtmpStructPtr tags m r (.structTy "RTMP") ∧
  ∃ bits : BitVec 64, readField? tags m r "RTMP" "m_fDuration" = some (.int .u64 bits)

abbrev RtmpDurationPost (tags : TypeEnv) (m' : Mem) (r ret : Val) : Prop :=
  ∃ bits : BitVec 64, readField? tags m' r "RTMP" "m_fDuration" = some (.int .u64 bits) ∧
    ret = .int .u64 bits

abbrev RtmpPktMutPre (tags : TypeEnv) (owned : BlockSet) (m : Mem) (p : Val) : Prop :=
  TypedCell tags m p (.structTy "RTMPPacket") ∧ DisjointFrom p owned

abbrev RtmpPktResetPost (tags : TypeEnv) (m' : Mem) (p : Val) : Prop :=
  readField? tags m' p "RTMPPacket" "m_headerType" = some (.int .u8 0) ∧
  readField? tags m' p "RTMPPacket" "m_packetType" = some (.int .u8 0) ∧
  readField? tags m' p "RTMPPacket" "m_hasAbsTimestamp" = some (.int .u8 0) ∧
  readField? tags m' p "RTMPPacket" "m_nChannel" = some (.int .i32 0) ∧
  readField? tags m' p "RTMPPacket" "m_nTimeStamp" = some (.int .u32 0) ∧
  readField? tags m' p "RTMPPacket" "m_nInfoField2" = some (.int .i32 0) ∧
  readField? tags m' p "RTMPPacket" "m_nBodySize" = some (.int .u32 0) ∧
  readField? tags m' p "RTMPPacket" "m_nBytesRead" = some (.int .u32 0)

abbrev RtmpPktFreePre (tags : TypeEnv) (owned : BlockSet) (m : Mem) (p : Val) : Prop :=
  RtmpPktMutPre tags owned m p ∧
  ∃ v, readField? tags m p "RTMPPacket" "m_body" = some v ∧
    (v = .null ∨ ∃ bm blkm, v = .ptr bm 18 ∧ m.blocks bm = some blkm ∧
      blkm.kind = .heap ∧ 18 ≤ blkm.size ∧ ¬ owned bm ∧ PtrBlock p ≠ some bm)

abbrev RtmpPktFreeMod (tags : TypeEnv) (m : Mem) (p : Val) : BlockSet :=
  fun b => PtrBlock p = some b ∨
    ∃ bm, readField? tags m p "RTMPPacket" "m_body" = some (.ptr bm 18) ∧ b = bm

abbrev RtmpPktFreePost (tags : TypeEnv) (m m' : Mem) (p : Val) : Prop :=
  readField? tags m' p "RTMPPacket" "m_body" = some .null ∧
  ∀ bm, readField? tags m p "RTMPPacket" "m_body" = some (.ptr bm 18) → m'.blocks bm = none

c_spec_lib C99.Spec
c_spec_pred rtmp_ret_null [] := Rtmpdump.Rtmp.RtmpRetNull
c_spec_pred rtmp_owned_mod [owned] := Rtmpdump.Rtmp.RtmpOwnedMod
c_spec_pred rtmp_free_pre [owned, m] := Rtmpdump.Rtmp.RtmpFreePre
c_spec_pred rtmp_free_post [m'] := Rtmpdump.Rtmp.RtmpFreePost
c_spec_pred rtmp_sb_socket_pre [tags, m] := Rtmpdump.Rtmp.RtmpSbSocketPre
c_spec_pred rtmp_is_connected_post [tags, m'] := Rtmpdump.Rtmp.RtmpIsConnectedPost
c_spec_pred rtmp_socket_post [tags, m'] := Rtmpdump.Rtmp.RtmpSocketPost
c_spec_pred rtmp_sb_timedout_pre [tags, m] := Rtmpdump.Rtmp.RtmpSbTimedoutPre
c_spec_pred rtmp_is_timedout_post [tags, m'] := Rtmpdump.Rtmp.RtmpIsTimedoutPost
c_spec_pred rtmp_duration_pre [tags, m] := Rtmpdump.Rtmp.RtmpDurationPre
c_spec_pred rtmp_duration_post [tags, m'] := Rtmpdump.Rtmp.RtmpDurationPost
c_spec_pred rtmp_pkt_mut_pre [tags, owned, m] := Rtmpdump.Rtmp.RtmpPktMutPre
c_spec_pred rtmp_pkt_reset_post [tags, m'] := Rtmpdump.Rtmp.RtmpPktResetPost
c_spec_pred rtmp_pkt_free_pre [tags, owned, m] := Rtmpdump.Rtmp.RtmpPktFreePre
c_spec_pred rtmp_pkt_free_mod [tags, m] := Rtmpdump.Rtmp.RtmpPktFreeMod
c_spec_pred rtmp_pkt_free_post [tags, m, m'] := Rtmpdump.Rtmp.RtmpPktFreePost

c_tu_begin rtmpTU "librtmp/rtmp.c"


c_typedef signed char __int8_t;

c_typedef unsigned char __uint8_t;

c_typedef short __int16_t;

c_typedef unsigned short __uint16_t;

c_typedef int __int32_t;

c_typedef unsigned int __uint32_t;

c_typedef long __off_t;

c_typedef long __clock_t;

c_typedef long __time_t;

c_typedef long __suseconds_t;

c_typedef long __ssize_t;

c_typedef unsigned int __socklen_t;

c_typedef __int8_t int8_t;

c_typedef __int16_t int16_t;

c_typedef __int32_t int32_t;

c_typedef __uint8_t uint8_t;

c_typedef __uint16_t uint16_t;

c_typedef __uint32_t uint32_t;

c_typedef unsigned long size_t;

c_pp "extern int atoi(const char *) __attribute__((nothrow, pure, nonnull(1)));"
c_proto extern int atoi(const char * __nptr);

c_pp "extern double strtod(const char *restrict, char **restrict) __attribute__((nothrow, nonnull(1)));"
c_proto extern double strtod(const char * __nptr, char * * __endptr);

c_pp "extern long strtol(const char *restrict, char **restrict, int) __attribute__((nothrow, nonnull(1)));"
c_proto extern long strtol(const char * __nptr, char * * __endptr, int __base);

c_pp "extern inline int atoi(const char *) __attribute__((pure, nonnull(1), gnu_inline, nothrow));"
c_pp "extern inline __attribute__((gnu_inline)) int atoi(const char * __nptr) {"
c_pp "  return (int)strtol(__nptr, (char * *)((void *)0), 10);"
c_pp "}"

c_typedef __off_t off_t;

c_typedef __ssize_t ssize_t;

c_typedef __clock_t clock_t;

c_fn static inline __uint16_t __bswap_16(__uint16_t __bsx) {
  return ((__uint16_t)((((__bsx) >> 8) & 255) | (((__bsx) & 255) << 8)));
}

c_fn static inline __uint32_t __bswap_32(__uint32_t __bsx) {
  return ((((__bsx) & 4278190080U) >> 24) | (((__bsx) & 16711680U) >> 8) | (((__bsx) & 65280U) << 8) | (((__bsx) & 255U) << 24));
}

c_struct timeval {
  __time_t tv_sec;
  __suseconds_t tv_usec;
};

c_pp "extern int rand(void) __attribute__((nothrow));"
c_proto extern int rand(void);

c_pp "extern void * malloc(size_t) __attribute__((nothrow, malloc));"
c_proto extern void * malloc(size_t __size);

c_pp "extern void * calloc(size_t, size_t) __attribute__((nothrow, malloc));"
c_proto extern void * calloc(size_t __nmemb, size_t __size);

c_pp "extern void * realloc(void *, size_t) __attribute__((nothrow));"
c_proto extern void * realloc(void * __ptr, size_t __size);

c_pp "extern void free(void *) __attribute__((nothrow));"
c_proto extern void free(void * __ptr);

c_pp "extern void * memcpy(void *restrict, const void *restrict, size_t) __attribute__((nothrow, nonnull(1, 2)));"
c_proto extern void * memcpy(void * __dest, const void * __src, size_t __n);

c_pp "extern void * memset(void *, int, size_t) __attribute__((nothrow, nonnull(1)));"
c_proto extern void * memset(void * __s, int __c, size_t __n);

c_pp "extern int memcmp(const void *, const void *, size_t) __attribute__((nothrow, pure, nonnull(1, 2)));"
c_proto extern int memcmp(const void * __s1, const void * __s2, size_t __n);

c_pp "extern int strncmp(const char *, const char *, size_t) __attribute__((nothrow, pure, nonnull(1, 2)));"
c_proto extern int strncmp(const char * __s1, const char * __s2, size_t __n);

c_pp "extern char * strdup(const char *) __attribute__((nothrow, malloc, nonnull(1)));"
c_proto extern char * strdup(const char * __s);

c_pp "extern char * strchr(const char *, int) __attribute__((nothrow, pure, nonnull(1)));"
c_proto extern char * strchr(const char * __s, int __c);

c_pp "extern char * strstr(const char *, const char *) __attribute__((nothrow, pure, nonnull(1, 2)));"
c_proto extern char * strstr(const char * __haystack, const char * __needle);

c_pp "extern unsigned long strlen(const char *) __attribute__((nothrow, pure, nonnull(1)));"
c_proto extern unsigned long strlen(const char * __s);

c_pp "extern char * strerror(int) __attribute__((nothrow));"
c_proto extern char * strerror(int __errnum);

c_pp "extern int strcasecmp(const char *, const char *) __attribute__((nothrow, pure, nonnull(1, 2)));"
c_proto extern int strcasecmp(const char * __s1, const char * __s2);

c_pp "extern int strncasecmp(const char *, const char *, size_t) __attribute__((nothrow, pure, nonnull(1, 2)));"
c_proto extern int strncasecmp(const char * __s1, const char * __s2, size_t __n);

c_typedef __socklen_t socklen_t;

c_enum __socket_type {
  SOCK_STREAM = 1,
  SOCK_DGRAM = 2,
  SOCK_RAW = 3,
  SOCK_RDM = 4,
  SOCK_SEQPACKET = 5,
  SOCK_DCCP = 6,
  SOCK_PACKET = 10,
  SOCK_CLOEXEC = 524288,
  SOCK_NONBLOCK = 2048
};

c_typedef unsigned short sa_family_t;

c_pp "struct __attribute__((may_alias)) sockaddr;"
c_struct sockaddr {
  sa_family_t sa_family;
  char sa_data[14];
};

c_pp "extern int socket(int, int, int) __attribute__((nothrow));"
c_proto extern int socket(int __domain, int __type, int __protocol);

c_proto extern int connect(int __fd, const struct sockaddr * __addr, socklen_t __len);

c_proto extern ssize_t send(int __fd, const void * __buf, size_t __n, int __flags);

c_proto extern ssize_t recv(int __fd, void * __buf, size_t __n, int __flags);

c_pp "extern int setsockopt(int, int, int, const void *, socklen_t) __attribute__((nothrow));"
c_proto extern int setsockopt(int __fd, int __level, int __optname, const void * __optval, socklen_t __optlen);

c_struct tms {
  clock_t tms_utime;
  clock_t tms_stime;
  clock_t tms_cutime;
  clock_t tms_cstime;
};

c_pp "extern clock_t times(struct tms *) __attribute__((nothrow));"
c_proto extern clock_t times(struct tms * __buffer);

c_typedef uint32_t in_addr_t;

c_struct in_addr {
  in_addr_t s_addr;
};

c_enum {
  IPPROTO_IP = 0,
  IPPROTO_ICMP = 1,
  IPPROTO_IGMP = 2,
  IPPROTO_IPIP = 4,
  IPPROTO_TCP = 6,
  IPPROTO_EGP = 8,
  IPPROTO_PUP = 12,
  IPPROTO_UDP = 17,
  IPPROTO_IDP = 22,
  IPPROTO_TP = 29,
  IPPROTO_DCCP = 33,
  IPPROTO_IPV6 = 41,
  IPPROTO_RSVP = 46,
  IPPROTO_GRE = 47,
  IPPROTO_ESP = 50,
  IPPROTO_AH = 51,
  IPPROTO_MTP = 92,
  IPPROTO_BEETPH = 94,
  IPPROTO_ENCAP = 98,
  IPPROTO_PIM = 103,
  IPPROTO_COMP = 108,
  IPPROTO_L2TP = 115,
  IPPROTO_SCTP = 132,
  IPPROTO_UDPLITE = 136,
  IPPROTO_MPLS = 137,
  IPPROTO_ETHERNET = 143,
  IPPROTO_RAW = 255,
  IPPROTO_SMC = 256,
  IPPROTO_MPTCP = 262,
  IPPROTO_MAX
};

c_typedef uint16_t in_port_t;

c_pp "struct __attribute__((may_alias)) sockaddr_in;"
c_struct sockaddr_in {
  sa_family_t sin_family;
  in_port_t sin_port;
  struct in_addr sin_addr;
  unsigned char sin_zero[8];
};

c_struct hostent {
  char * h_name;
  char * * h_aliases;
  int h_addrtype;
  int h_length;
  char * * h_addr_list;
};

c_proto extern struct hostent * gethostbyname(const char * __name);

c_proto extern int close(int __fd);

c_proto extern unsigned int sleep(unsigned int __seconds);

c_enum {
  _SC_ARG_MAX,
  _SC_CHILD_MAX,
  _SC_CLK_TCK,
  _SC_NGROUPS_MAX,
  _SC_OPEN_MAX,
  _SC_STREAM_MAX,
  _SC_TZNAME_MAX,
  _SC_JOB_CONTROL,
  _SC_SAVED_IDS,
  _SC_REALTIME_SIGNALS,
  _SC_PRIORITY_SCHEDULING,
  _SC_TIMERS,
  _SC_ASYNCHRONOUS_IO,
  _SC_PRIORITIZED_IO,
  _SC_SYNCHRONIZED_IO,
  _SC_FSYNC,
  _SC_MAPPED_FILES,
  _SC_MEMLOCK,
  _SC_MEMLOCK_RANGE,
  _SC_MEMORY_PROTECTION,
  _SC_MESSAGE_PASSING,
  _SC_SEMAPHORES,
  _SC_SHARED_MEMORY_OBJECTS,
  _SC_AIO_LISTIO_MAX,
  _SC_AIO_MAX,
  _SC_AIO_PRIO_DELTA_MAX,
  _SC_DELAYTIMER_MAX,
  _SC_MQ_OPEN_MAX,
  _SC_MQ_PRIO_MAX,
  _SC_VERSION,
  _SC_PAGESIZE,
  _SC_RTSIG_MAX,
  _SC_SEM_NSEMS_MAX,
  _SC_SEM_VALUE_MAX,
  _SC_SIGQUEUE_MAX,
  _SC_TIMER_MAX,
  _SC_BC_BASE_MAX,
  _SC_BC_DIM_MAX,
  _SC_BC_SCALE_MAX,
  _SC_BC_STRING_MAX,
  _SC_COLL_WEIGHTS_MAX,
  _SC_EQUIV_CLASS_MAX,
  _SC_EXPR_NEST_MAX,
  _SC_LINE_MAX,
  _SC_RE_DUP_MAX,
  _SC_CHARCLASS_NAME_MAX,
  _SC_2_VERSION,
  _SC_2_C_BIND,
  _SC_2_C_DEV,
  _SC_2_FORT_DEV,
  _SC_2_FORT_RUN,
  _SC_2_SW_DEV,
  _SC_2_LOCALEDEF,
  _SC_PII,
  _SC_PII_XTI,
  _SC_PII_SOCKET,
  _SC_PII_INTERNET,
  _SC_PII_OSI,
  _SC_POLL,
  _SC_SELECT,
  _SC_UIO_MAXIOV,
  _SC_IOV_MAX = 60,
  _SC_PII_INTERNET_STREAM,
  _SC_PII_INTERNET_DGRAM,
  _SC_PII_OSI_COTS,
  _SC_PII_OSI_CLTS,
  _SC_PII_OSI_M,
  _SC_T_IOV_MAX,
  _SC_THREADS,
  _SC_THREAD_SAFE_FUNCTIONS,
  _SC_GETGR_R_SIZE_MAX,
  _SC_GETPW_R_SIZE_MAX,
  _SC_LOGIN_NAME_MAX,
  _SC_TTY_NAME_MAX,
  _SC_THREAD_DESTRUCTOR_ITERATIONS,
  _SC_THREAD_KEYS_MAX,
  _SC_THREAD_STACK_MIN,
  _SC_THREAD_THREADS_MAX,
  _SC_THREAD_ATTR_STACKADDR,
  _SC_THREAD_ATTR_STACKSIZE,
  _SC_THREAD_PRIORITY_SCHEDULING,
  _SC_THREAD_PRIO_INHERIT,
  _SC_THREAD_PRIO_PROTECT,
  _SC_THREAD_PROCESS_SHARED,
  _SC_NPROCESSORS_CONF,
  _SC_NPROCESSORS_ONLN,
  _SC_PHYS_PAGES,
  _SC_AVPHYS_PAGES,
  _SC_ATEXIT_MAX,
  _SC_PASS_MAX,
  _SC_XOPEN_VERSION,
  _SC_XOPEN_XCU_VERSION,
  _SC_XOPEN_UNIX,
  _SC_XOPEN_CRYPT,
  _SC_XOPEN_ENH_I18N,
  _SC_XOPEN_SHM,
  _SC_2_CHAR_TERM,
  _SC_2_C_VERSION,
  _SC_2_UPE,
  _SC_XOPEN_XPG2,
  _SC_XOPEN_XPG3,
  _SC_XOPEN_XPG4,
  _SC_CHAR_BIT,
  _SC_CHAR_MAX,
  _SC_CHAR_MIN,
  _SC_INT_MAX,
  _SC_INT_MIN,
  _SC_LONG_BIT,
  _SC_WORD_BIT,
  _SC_MB_LEN_MAX,
  _SC_NZERO,
  _SC_SSIZE_MAX,
  _SC_SCHAR_MAX,
  _SC_SCHAR_MIN,
  _SC_SHRT_MAX,
  _SC_SHRT_MIN,
  _SC_UCHAR_MAX,
  _SC_UINT_MAX,
  _SC_ULONG_MAX,
  _SC_USHRT_MAX,
  _SC_NL_ARGMAX,
  _SC_NL_LANGMAX,
  _SC_NL_MSGMAX,
  _SC_NL_NMAX,
  _SC_NL_SETMAX,
  _SC_NL_TEXTMAX,
  _SC_XBS5_ILP32_OFF32,
  _SC_XBS5_ILP32_OFFBIG,
  _SC_XBS5_LP64_OFF64,
  _SC_XBS5_LPBIG_OFFBIG,
  _SC_XOPEN_LEGACY,
  _SC_XOPEN_REALTIME,
  _SC_XOPEN_REALTIME_THREADS,
  _SC_ADVISORY_INFO,
  _SC_BARRIERS,
  _SC_BASE,
  _SC_C_LANG_SUPPORT,
  _SC_C_LANG_SUPPORT_R,
  _SC_CLOCK_SELECTION,
  _SC_CPUTIME,
  _SC_THREAD_CPUTIME,
  _SC_DEVICE_IO,
  _SC_DEVICE_SPECIFIC,
  _SC_DEVICE_SPECIFIC_R,
  _SC_FD_MGMT,
  _SC_FIFO,
  _SC_PIPE,
  _SC_FILE_ATTRIBUTES,
  _SC_FILE_LOCKING,
  _SC_FILE_SYSTEM,
  _SC_MONOTONIC_CLOCK,
  _SC_MULTI_PROCESS,
  _SC_SINGLE_PROCESS,
  _SC_NETWORKING,
  _SC_READER_WRITER_LOCKS,
  _SC_SPIN_LOCKS,
  _SC_REGEXP,
  _SC_REGEX_VERSION,
  _SC_SHELL,
  _SC_SIGNALS,
  _SC_SPAWN,
  _SC_SPORADIC_SERVER,
  _SC_THREAD_SPORADIC_SERVER,
  _SC_SYSTEM_DATABASE,
  _SC_SYSTEM_DATABASE_R,
  _SC_TIMEOUTS,
  _SC_TYPED_MEMORY_OBJECTS,
  _SC_USER_GROUPS,
  _SC_USER_GROUPS_R,
  _SC_2_PBS,
  _SC_2_PBS_ACCOUNTING,
  _SC_2_PBS_LOCATE,
  _SC_2_PBS_MESSAGE,
  _SC_2_PBS_TRACK,
  _SC_SYMLOOP_MAX,
  _SC_STREAMS,
  _SC_2_PBS_CHECKPOINT,
  _SC_V6_ILP32_OFF32,
  _SC_V6_ILP32_OFFBIG,
  _SC_V6_LP64_OFF64,
  _SC_V6_LPBIG_OFFBIG,
  _SC_HOST_NAME_MAX,
  _SC_TRACE,
  _SC_TRACE_EVENT_FILTER,
  _SC_TRACE_INHERIT,
  _SC_TRACE_LOG,
  _SC_LEVEL1_ICACHE_SIZE,
  _SC_LEVEL1_ICACHE_ASSOC,
  _SC_LEVEL1_ICACHE_LINESIZE,
  _SC_LEVEL1_DCACHE_SIZE,
  _SC_LEVEL1_DCACHE_ASSOC,
  _SC_LEVEL1_DCACHE_LINESIZE,
  _SC_LEVEL2_CACHE_SIZE,
  _SC_LEVEL2_CACHE_ASSOC,
  _SC_LEVEL2_CACHE_LINESIZE,
  _SC_LEVEL3_CACHE_SIZE,
  _SC_LEVEL3_CACHE_ASSOC,
  _SC_LEVEL3_CACHE_LINESIZE,
  _SC_LEVEL4_CACHE_SIZE,
  _SC_LEVEL4_CACHE_ASSOC,
  _SC_LEVEL4_CACHE_LINESIZE,
  _SC_IPV6 = 235,
  _SC_RAW_SOCKETS,
  _SC_V7_ILP32_OFF32,
  _SC_V7_ILP32_OFFBIG,
  _SC_V7_LP64_OFF64,
  _SC_V7_LPBIG_OFFBIG,
  _SC_SS_REPL_MAX,
  _SC_TRACE_EVENT_NAME_MAX,
  _SC_TRACE_NAME_MAX,
  _SC_TRACE_SYS_MAX,
  _SC_TRACE_USER_EVENT_MAX,
  _SC_XOPEN_STREAMS,
  _SC_THREAD_ROBUST_PRIO_INHERIT,
  _SC_THREAD_ROBUST_PRIO_PROTECT,
  _SC_MINSIGSTKSZ,
  _SC_SIGSTKSZ
};

c_pp "extern long sysconf(int) __attribute__((nothrow));"
c_proto extern long sysconf(int __name);

c_pp "extern in_addr_t inet_addr(const char *) __attribute__((nothrow));"
c_proto extern in_addr_t inet_addr(const char * __cp);

c_pp "extern int * __errno_location(void) __attribute__((nothrow, const));"
c_proto extern int * __errno_location(void);

c_typedef enum { AMF_NUMBER = 0, AMF_BOOLEAN, AMF_STRING, AMF_OBJECT, AMF_MOVIECLIP, AMF_NULL, AMF_UNDEFINED, AMF_REFERENCE, AMF_ECMA_ARRAY, AMF_OBJECT_END, AMF_STRICT_ARRAY, AMF_DATE, AMF_LONG_STRING, AMF_UNSUPPORTED, AMF_RECORDSET, AMF_XML_DOC, AMF_TYPED_OBJECT, AMF_AVMPLUS, AMF_INVALID = 255 } AMFDataType;

c_struct AVal {
  char * av_val;
  int av_len;
};

c_typedef struct AVal AVal;

c_fwd struct AMFObjectProperty;

c_struct AMFObject {
  int o_num;
  struct AMFObjectProperty * o_props;
};

c_typedef struct AMFObject AMFObject;

c_struct AMFObjectProperty {
  AVal p_name;
  AMFDataType p_type;
  union {
    double p_number;
    AVal p_aval;
    AMFObject p_object;
  } p_vu;
  int16_t p_UTCoffset;
};

c_typedef struct AMFObjectProperty AMFObjectProperty;

c_proto char * AMF_EncodeString(char * output, char * outend, const AVal * str);

c_proto char * AMF_EncodeNumber(char * output, char * outend, double dVal);

c_proto char * AMF_EncodeInt16(char * output, char * outend, short nVal);

c_proto char * AMF_EncodeInt24(char * output, char * outend, int nVal);

c_proto char * AMF_EncodeInt32(char * output, char * outend, int nVal);

c_proto char * AMF_EncodeBoolean(char * output, char * outend, int bVal);

c_proto char * AMF_EncodeNamedString(char * output, char * outend, const AVal * name, const AVal * value);

c_proto char * AMF_EncodeNamedNumber(char * output, char * outend, const AVal * name, double dVal);

c_proto char * AMF_EncodeNamedBoolean(char * output, char * outend, const AVal * name, int bVal);

c_proto unsigned short AMF_DecodeInt16(const char * data);

c_proto unsigned int AMF_DecodeInt24(const char * data);

c_proto unsigned int AMF_DecodeInt32(const char * data);

c_proto void AMF_DecodeString(const char * data, AVal * str);

c_proto double AMF_DecodeNumber(const char * data);

c_proto int AMF_Decode(AMFObject * obj, const char * pBuffer, int nSize, int bDecodeName);

c_proto void AMF_Dump(AMFObject * obj);

c_proto void AMF_Reset(AMFObject * obj);

c_proto void AMF_AddProp(AMFObject * obj, const AMFObjectProperty * prop);

c_proto AMFObjectProperty * AMF_GetProp(AMFObject * obj, const AVal * name, int nIndex);

c_proto double AMFProp_GetNumber(AMFObjectProperty * prop);

c_proto void AMFProp_GetString(AMFObjectProperty * prop, AVal * str);

c_proto void AMFProp_GetObject(AMFObjectProperty * prop, AMFObject * obj);

c_proto char * AMFProp_Encode(AMFObjectProperty * prop, char * pBuffer, char * pBufEnd);

c_global extern const char RTMPProtocolStringsLower[][7];

c_global extern const AVal RTMP_DefaultFlashVer;

c_global extern int RTMP_ctrlC;

c_proto uint32_t RTMP_GetTime(void);

c_struct RTMPChunk {
  int c_headerSize;
  int c_chunkSize;
  char * c_chunk;
  char c_header[18];
};

c_typedef struct RTMPChunk RTMPChunk;

c_struct RTMPPacket {
  uint8_t m_headerType;
  uint8_t m_packetType;
  uint8_t m_hasAbsTimestamp;
  int m_nChannel;
  uint32_t m_nTimeStamp;
  int32_t m_nInfoField2;
  uint32_t m_nBodySize;
  uint32_t m_nBytesRead;
  RTMPChunk * m_chunk;
  char * m_body;
};

c_typedef struct RTMPPacket RTMPPacket;

c_struct RTMPSockBuf {
  int sb_socket;
  int sb_size;
  char * sb_start;
  char sb_buf[16384];
  int sb_timedout;
  void * sb_ssl;
};

c_typedef struct RTMPSockBuf RTMPSockBuf;

c_proto void RTMPPacket_Reset(RTMPPacket * p);

c_proto void RTMPPacket_Dump(RTMPPacket * p);

c_proto int RTMPPacket_Alloc(RTMPPacket * p, uint32_t nSize);

c_proto void RTMPPacket_Free(RTMPPacket * p);

c_struct RTMP_LNK {
  AVal hostname;
  AVal sockshost;
  AVal playpath0;
  AVal playpath;
  AVal tcUrl;
  AVal swfUrl;
  AVal pageUrl;
  AVal app;
  AVal auth;
  AVal flashVer;
  AVal subscribepath;
  AVal usherToken;
  AVal token;
  AVal pubUser;
  AVal pubPasswd;
  AMFObject extras;
  int edepth;
  int seekTime;
  int stopTime;
  int lFlags;
  int swfAge;
  int protocol;
  int timeout;
  int pFlags;
  unsigned short socksport;
  unsigned short port;
};

c_typedef struct RTMP_LNK RTMP_LNK;

c_struct RTMP_READ {
  char * buf;
  char * bufpos;
  unsigned int buflen;
  uint32_t timestamp;
  uint8_t dataType;
  uint8_t flags;
  int8_t status;
  uint8_t initialFrameType;
  uint32_t nResumeTS;
  char * metaHeader;
  char * initialFrame;
  uint32_t nMetaHeaderSize;
  uint32_t nInitialFrameSize;
  uint32_t nIgnoredFrameCounter;
  uint32_t nIgnoredFlvFrameCounter;
};

c_typedef struct RTMP_READ RTMP_READ;

c_struct RTMP_METHOD {
  AVal name;
  int num;
};

c_typedef struct RTMP_METHOD RTMP_METHOD;

c_struct RTMP {
  int m_inChunkSize;
  int m_outChunkSize;
  int m_nBWCheckCounter;
  int m_nBytesIn;
  int m_nBytesInSent;
  int m_nBufferMS;
  int m_stream_id;
  int m_mediaChannel;
  uint32_t m_mediaStamp;
  uint32_t m_pauseStamp;
  int m_pausing;
  int m_nServerBW;
  int m_nClientBW;
  uint8_t m_nClientBW2;
  uint8_t m_bPlaying;
  uint8_t m_bSendEncoding;
  uint8_t m_bSendCounter;
  int m_numInvokes;
  int m_numCalls;
  RTMP_METHOD * m_methodCalls;
  int m_channelsAllocatedIn;
  int m_channelsAllocatedOut;
  RTMPPacket * * m_vecChannelsIn;
  RTMPPacket * * m_vecChannelsOut;
  int * m_channelTimestamp;
  double m_fAudioCodecs;
  double m_fVideoCodecs;
  double m_fEncoding;
  double m_fDuration;
  int m_msgCounter;
  int m_polling;
  int m_resplen;
  int m_unackd;
  AVal m_clientID;
  RTMP_READ m_read;
  RTMPPacket m_write;
  RTMPSockBuf m_sb;
  RTMP_LNK Link;
};

c_typedef struct RTMP RTMP;

c_proto int RTMP_ParseURL(const char * url, int * protocol, AVal * host, unsigned int * port, AVal * playpath, AVal * app);

c_proto void RTMP_SetBufferMS(RTMP * r, int size);

c_proto void RTMP_UpdateBufferMS(RTMP * r);

c_proto int RTMP_SetOpt(RTMP * r, const AVal * opt, AVal * arg);

c_proto int RTMP_SetupURL(RTMP * r, char * url);

c_proto void RTMP_SetupStream(RTMP * r, int protocol, AVal * hostname, unsigned int port, AVal * sockshost, AVal * playpath, AVal * tcUrl, AVal * swfUrl, AVal * pageUrl, AVal * app, AVal * auth, AVal * swfSHA256Hash, uint32_t swfSize, AVal * flashVer, AVal * subscribepath, AVal * usherToken, int dStart, int dStop, int bLiveStream, long timeout);

c_proto int RTMP_Connect(RTMP * r, RTMPPacket * cp);

c_proto int RTMP_Connect0(RTMP * r, struct sockaddr * svc);

c_proto int RTMP_Connect1(RTMP * r, RTMPPacket * cp);

c_proto int RTMP_Serve(RTMP * r);

c_proto int RTMP_TLS_Accept(RTMP * r, void * ctx);

c_proto int RTMP_ReadPacket(RTMP * r, RTMPPacket * packet);

c_proto int RTMP_SendPacket(RTMP * r, RTMPPacket * packet, int queue);

c_proto int RTMP_SendChunk(RTMP * r, RTMPChunk * chunk);

c_proto int RTMP_IsConnected(RTMP * r);

c_proto int RTMP_Socket(RTMP * r);

c_proto int RTMP_IsTimedout(RTMP * r);

c_proto double RTMP_GetDuration(RTMP * r);

c_proto int RTMP_ToggleStream(RTMP * r);

c_proto int RTMP_ConnectStream(RTMP * r, int seekTime);

c_proto int RTMP_ReconnectStream(RTMP * r, int seekTime);

c_proto void RTMP_DeleteStream(RTMP * r);

c_proto int RTMP_GetNextMediaPacket(RTMP * r, RTMPPacket * packet);

c_proto int RTMP_ClientPacket(RTMP * r, RTMPPacket * packet);

c_proto void RTMP_Init(RTMP * r);

c_proto void RTMP_Close(RTMP * r);

c_proto RTMP * RTMP_Alloc(void);

c_proto void RTMP_Free(RTMP * r);

c_proto void RTMP_EnableWrite(RTMP * r);

c_proto void * RTMP_TLS_AllocServerContext(const char * cert, const char * key);

c_proto void RTMP_TLS_FreeServerContext(void * ctx);

c_proto int RTMP_LibVersion(void);

c_proto void RTMP_UserInterrupt(void);

c_proto int RTMP_SendCtrl(RTMP * r, short nType, unsigned int nObject, unsigned int nTime);

c_proto int RTMP_SendPause(RTMP * r, int DoPause, int dTime);

c_proto int RTMP_Pause(RTMP * r, int DoPause);

c_proto int RTMP_FindFirstMatchingProperty(AMFObject * obj, const AVal * name, AMFObjectProperty * p);

c_proto int RTMPSockBuf_Fill(RTMPSockBuf * sb);

c_proto int RTMPSockBuf_Send(RTMPSockBuf * sb, const char * buf, int len);

c_proto int RTMPSockBuf_Close(RTMPSockBuf * sb);

c_proto int RTMP_SendCreateStream(RTMP * r);

c_proto int RTMP_SendSeek(RTMP * r, int dTime);

c_proto int RTMP_SendServerBW(RTMP * r);

c_proto int RTMP_SendClientBW(RTMP * r);

c_proto void RTMP_DropRequest(RTMP * r, int i, int freeit);

c_proto int RTMP_Read(RTMP * r, char * buf, int size);

c_proto int RTMP_Write(RTMP * r, const char * buf, int size);

c_pp "extern int snprintf(char *restrict, size_t, const char *restrict, ...) __attribute__((nothrow));"
c_proto extern int snprintf(char * __s, size_t __maxlen, const char * __format, ...);

c_pp "extern int sscanf(const char *restrict, const char *restrict, ...) __attribute__((nothrow));"
c_proto extern int sscanf(const char * __s, const char * __format, ...);

c_pp "extern int sscanf(const char *restrict, const char *restrict, ...) __asm__(\"__isoc99_sscanf\") __attribute__((nothrow));"

c_enum {
  RTMP_LOGCRIT = 0,
  RTMP_LOGERROR,
  RTMP_LOGWARNING,
  RTMP_LOGINFO,
  RTMP_LOGDEBUG,
  RTMP_LOGDEBUG2,
  RTMP_LOGALL
};

c_proto void RTMP_Log(int level, const char * format, ...);

c_proto void RTMP_LogHexString(int level, const uint8_t * data, unsigned long len);

c_global static const int packetSize[4] = { 12, 8, 4, 1 };

c_global int RTMP_ctrlC;

c_global const char RTMPProtocolStrings[9][7] = {
  "RTMP", "RTMPT", "RTMPE", "RTMPTE", "RTMPS", "RTMPTS", "", "",
  "RTMFP"
};

c_global const char RTMPProtocolStringsLower[9][7] = {
  "rtmp", "rtmpt", "rtmpe", "rtmpte", "rtmps", "rtmpts", "", "",
  "rtmfp"
};

c_global static const char * RTMPT_cmds[4] = { "open", "send", "idle", "close" };

c_typedef enum { RTMPT_OPEN = 0, RTMPT_SEND, RTMPT_IDLE, RTMPT_CLOSE } RTMPTCmd;

c_proto static int DumpMetaData(AMFObject * obj);

c_proto static int HandShake(RTMP * r, int FP9HandShake);

c_proto static int SocksNegotiate(RTMP * r);

c_proto static int SendConnectPacket(RTMP * r, RTMPPacket * cp);

c_proto static int SendCheckBW(RTMP * r);

c_proto static int SendCheckBWResult(RTMP * r, double txn);

c_proto static int SendDeleteStream(RTMP * r, double dStreamId);

c_proto static int SendFCSubscribe(RTMP * r, AVal * subscribepath);

c_proto static int SendPlay(RTMP * r);

c_proto static int SendBytesReceived(RTMP * r);

c_proto static int SendUsherToken(RTMP * r, AVal * usherToken);

c_proto static int HandleInvoke(RTMP * r, const char * body, unsigned int nBodySize);

c_proto static int HandleMetadata(RTMP * r, char * body, unsigned int len);

c_proto static void HandleChangeChunkSize(RTMP * r, const RTMPPacket * packet);

c_proto static void HandleAudio(RTMP * r, const RTMPPacket * packet);

c_proto static void HandleVideo(RTMP * r, const RTMPPacket * packet);

c_proto static void HandleCtrl(RTMP * r, const RTMPPacket * packet);

c_proto static void HandleServerBW(RTMP * r, const RTMPPacket * packet);

c_proto static void HandleClientBW(RTMP * r, const RTMPPacket * packet);

c_proto static int ReadN(RTMP * r, char * buffer, int n);

c_proto static int WriteN(RTMP * r, const char * buffer, int n);

c_proto static void DecodeTEA(AVal * key, AVal * text);

c_proto static int HTTP_Post(RTMP * r, RTMPTCmd cmd, const char * buf, int len);

c_proto static int HTTP_read(RTMP * r, int fill);

c_proto static void CloseInternal(RTMP * r, int reconnect);

c_global static int clk_tck;

c_fn uint32_t RTMP_GetTime(void) {
  struct tms t;
  if (!clk_tck)
    clk_tck = sysconf(_SC_CLK_TCK);
  return times(&t) * 1000 / clk_tck;
}

c_fn void RTMP_UserInterrupt(void)
  requires true;
  modifies rtmp_owned_mod();
  ensures true;
{
  RTMP_ctrlC = 1;
}

c_fn void RTMPPacket_Reset(RTMPPacket * p)
  requires rtmp_pkt_mut_pre(p);
  modifies p;
  ensures rtmp_pkt_reset_post(p);
{
  p->m_headerType = 0;
  p->m_packetType = 0;
  p->m_nChannel = 0;
  p->m_nTimeStamp = 0;
  p->m_nInfoField2 = 0;
  p->m_hasAbsTimestamp = 0;
  p->m_nBodySize = 0;
  p->m_nBytesRead = 0;
}

c_fn int RTMPPacket_Alloc(RTMPPacket * p, uint32_t nSize) {
  char * ptr;
  if (nSize > (18446744073709551615UL) - 18)
    return 0;
  ptr = calloc(1, (size_t)nSize + 18);
  if (!ptr)
    return 0;
  p->m_body = ptr + 18;
  p->m_nBytesRead = 0;
  return 1;
}

c_fn void RTMPPacket_Free(RTMPPacket * p)
  requires rtmp_pkt_free_pre(p);
  modifies rtmp_pkt_free_mod(p);
  ensures rtmp_pkt_free_post(p);
{
  if (p->m_body) {
    free(p->m_body - 18);
    p->m_body = ((void *)0);
  }
}

c_fn void RTMPPacket_Dump(RTMPPacket * p) {
  RTMP_Log(RTMP_LOGDEBUG, "RTMP PACKET: packet type: 0x%02x. channel: 0x%02x. info 1: %d info 2: %d. Body size: %u. body: 0x%02x", p->m_packetType, p->m_nChannel, p->m_nTimeStamp, p->m_nInfoField2, p->m_nBodySize, p->m_body ? (unsigned char)p->m_body[0] : 0);
}

c_fn int RTMP_LibVersion(void)
  requires true;
  modifies nothing;
  ensures ret == 131840;
{
  return 131840;
}

c_fn void RTMP_TLS_Init(...) {
}

c_fn void * RTMP_TLS_AllocServerContext(const char * cert, const char * key)
  requires true;
  modifies nothing;
  ensures rtmp_ret_null(ret);
{
  void * ctx = ((void *)0);
  return ctx;
}

c_fn void RTMP_TLS_FreeServerContext(void * ctx)
  requires true;
  modifies nothing;
  ensures true;
{
}

c_fn RTMP * RTMP_Alloc(void) {
  return calloc(1, (sizeof(RTMP)));
}

c_fn void RTMP_Free(RTMP * r)
  requires rtmp_free_pre(r);
  modifies r;
  ensures rtmp_free_post(r);
{
  free(r);
}

c_fn void RTMP_Init(RTMP * r) {
  memset(r, 0, (sizeof(RTMP)));
  r->m_sb.sb_socket = -1;
  r->m_inChunkSize = 128;
  r->m_outChunkSize = 128;
  r->m_nBufferMS = 30000;
  r->m_nClientBW = 2500000;
  r->m_nClientBW2 = 2;
  r->m_nServerBW = 2500000;
  r->m_fAudioCodecs = __c_flt "3191.0";
  r->m_fVideoCodecs = __c_flt "252.0";
  r->Link.timeout = 30;
  r->Link.swfAge = 30;
}

c_fn void RTMP_EnableWrite(RTMP * r) {
  r->Link.protocol |= 16;
}

c_fn double RTMP_GetDuration(RTMP * r)
  requires rtmp_duration_pre(r);
  modifies nothing;
  ensures rtmp_duration_post(r, ret);
{
  return r->m_fDuration;
}

c_fn int RTMP_IsConnected(RTMP * r)
  requires rtmp_sb_socket_pre(r);
  modifies nothing;
  ensures rtmp_is_connected_post(r, ret);
{
  return r->m_sb.sb_socket != -1;
}

c_fn int RTMP_Socket(RTMP * r)
  requires rtmp_sb_socket_pre(r);
  modifies nothing;
  ensures rtmp_socket_post(r, ret);
{
  return r->m_sb.sb_socket;
}

c_fn int RTMP_IsTimedout(RTMP * r)
  requires rtmp_sb_timedout_pre(r);
  modifies nothing;
  ensures rtmp_is_timedout_post(r, ret);
{
  return r->m_sb.sb_timedout;
}

c_fn void RTMP_SetBufferMS(RTMP * r, int size) {
  r->m_nBufferMS = size;
}

c_fn void RTMP_UpdateBufferMS(RTMP * r) {
  RTMP_SendCtrl(r, 3, r->m_stream_id, r->m_nBufferMS);
}

c_global static const char DEFAULT_FLASH_VER[15] = "LNX 10,0,32,18";

c_global const AVal RTMP_DefaultFlashVer = { (char *)DEFAULT_FLASH_VER, (sizeof((DEFAULT_FLASH_VER))) - 1 };

c_fn static void SocksSetup(RTMP * r, AVal * sockshost) {
  if (sockshost->av_len) {
    const char * socksport = strchr(sockshost->av_val, ':');
    char * hostname = strdup(sockshost->av_val);
    if (socksport)
      hostname[socksport - sockshost->av_val] = '\x00';
    r->Link.sockshost.av_val = hostname;
    r->Link.sockshost.av_len = strlen(hostname);
    r->Link.socksport = socksport ? atoi(socksport + 1) : 1080;
    RTMP_Log(RTMP_LOGDEBUG, "Connecting via SOCKS proxy: %s:%d", r->Link.sockshost.av_val, r->Link.socksport);
  } else {
    r->Link.sockshost.av_val = ((void *)0);
    r->Link.sockshost.av_len = 0;
    r->Link.socksport = 0;
  }
}

c_fn void RTMP_SetupStream(RTMP * r, int protocol, AVal * host, unsigned int port, AVal * sockshost, AVal * playpath, AVal * tcUrl, AVal * swfUrl, AVal * pageUrl, AVal * app, AVal * auth, AVal * swfSHA256Hash, uint32_t swfSize, AVal * flashVer, AVal * subscribepath, AVal * usherToken, int dStart, int dStop, int bLiveStream, long timeout) {
  RTMP_Log(RTMP_LOGDEBUG, "Protocol : %s", RTMPProtocolStrings[protocol & 7]);
  RTMP_Log(RTMP_LOGDEBUG, "Hostname : %.*s", host->av_len, host->av_val);
  RTMP_Log(RTMP_LOGDEBUG, "Port     : %d", port);
  RTMP_Log(RTMP_LOGDEBUG, "Playpath : %s", playpath->av_val);
  if (tcUrl && tcUrl->av_val)
    RTMP_Log(RTMP_LOGDEBUG, "tcUrl    : %s", tcUrl->av_val);
  if (swfUrl && swfUrl->av_val)
    RTMP_Log(RTMP_LOGDEBUG, "swfUrl   : %s", swfUrl->av_val);
  if (pageUrl && pageUrl->av_val)
    RTMP_Log(RTMP_LOGDEBUG, "pageUrl  : %s", pageUrl->av_val);
  if (app && app->av_val)
    RTMP_Log(RTMP_LOGDEBUG, "app      : %.*s", app->av_len, app->av_val);
  if (auth && auth->av_val)
    RTMP_Log(RTMP_LOGDEBUG, "auth     : %s", auth->av_val);
  if (subscribepath && subscribepath->av_val)
    RTMP_Log(RTMP_LOGDEBUG, "subscribepath : %s", subscribepath->av_val);
  if (usherToken && usherToken->av_val)
    RTMP_Log(RTMP_LOGDEBUG, "NetStream.Authenticate.UsherToken : %s", usherToken->av_val);
  if (flashVer && flashVer->av_val)
    RTMP_Log(RTMP_LOGDEBUG, "flashVer : %s", flashVer->av_val);
  if (dStart > 0)
    RTMP_Log(RTMP_LOGDEBUG, "StartTime     : %d msec", dStart);
  if (dStop > 0)
    RTMP_Log(RTMP_LOGDEBUG, "StopTime      : %d msec", dStop);
  RTMP_Log(RTMP_LOGDEBUG, "live     : %s", bLiveStream ? "yes" : "no");
  RTMP_Log(RTMP_LOGDEBUG, "timeout  : %ld sec", timeout);
  SocksSetup(r, sockshost);
  if (tcUrl && tcUrl->av_len)
    r->Link.tcUrl = *tcUrl;
  if (swfUrl && swfUrl->av_len)
    r->Link.swfUrl = *swfUrl;
  if (pageUrl && pageUrl->av_len)
    r->Link.pageUrl = *pageUrl;
  if (app && app->av_len)
    r->Link.app = *app;
  if (auth && auth->av_len) {
    r->Link.auth = *auth;
    r->Link.lFlags |= 1;
  }
  if (flashVer && flashVer->av_len)
    r->Link.flashVer = *flashVer;
  else
    r->Link.flashVer = RTMP_DefaultFlashVer;
  if (subscribepath && subscribepath->av_len)
    r->Link.subscribepath = *subscribepath;
  if (usherToken && usherToken->av_len)
    r->Link.usherToken = *usherToken;
  r->Link.seekTime = dStart;
  r->Link.stopTime = dStop;
  if (bLiveStream)
    r->Link.lFlags |= 2;
  r->Link.timeout = timeout;
  r->Link.protocol = protocol;
  r->Link.hostname = *host;
  r->Link.port = port;
  r->Link.playpath = *playpath;
  if (r->Link.port == 0) {
    if (protocol & 4)
      r->Link.port = 443;
    else
      if (protocol & 1)
        r->Link.port = 80;
      else
        r->Link.port = 1935;
  }
}

c_enum { OPT_STR = 0, OPT_INT, OPT_BOOL, OPT_CONN };

c_global static const char * optinfo[4] = { "string", "integer", "boolean", "AMF" };

c_struct urlopt {
  AVal name;
  off_t off;
  int otype;
  int omisc;
  char * use;
};

c_global static struct urlopt options[22] = {
  { { "socks", (sizeof(("socks"))) - 1 }, __builtin_offsetof(struct RTMP, Link.sockshost), OPT_STR, 0, "Use the specified SOCKS proxy" }, { { "app", (sizeof(("app"))) - 1 }, __builtin_offsetof(struct RTMP, Link.app), OPT_STR, 0, "Name of target app on server" }, { { "tcUrl", (sizeof(("tcUrl"))) - 1 }, __builtin_offsetof(struct RTMP, Link.tcUrl), OPT_STR, 0, "URL to played stream" }, { { "pageUrl", (sizeof(("pageUrl"))) - 1 }, __builtin_offsetof(struct RTMP, Link.pageUrl), OPT_STR, 0, "URL of played media's web page" }, { { "swfUrl", (sizeof(("swfUrl"))) - 1 }, __builtin_offsetof(struct RTMP, Link.swfUrl), OPT_STR, 0, "URL to player SWF file" }, { { "flashver", (sizeof(("flashver"))) - 1 }, __builtin_offsetof(struct RTMP, Link.flashVer), OPT_STR, 0, "Flash version string (default LNX 10,0,32,18)" }, { { "conn", (sizeof(("conn"))) - 1 }, __builtin_offsetof(struct RTMP, Link.extras), OPT_CONN, 0, "Append arbitrary AMF data to Connect message" }, { { "playpath", (sizeof(("playpath"))) - 1 }, __builtin_offsetof(struct RTMP, Link.playpath), OPT_STR, 0, "Path to target media on server" },
  { { "playlist", (sizeof(("playlist"))) - 1 }, __builtin_offsetof(struct RTMP, Link.lFlags), OPT_BOOL, 8, "Set playlist before play command" }, { { "live", (sizeof(("live"))) - 1 }, __builtin_offsetof(struct RTMP, Link.lFlags), OPT_BOOL, 2, "Stream is live, no seeking possible" }, { { "subscribe", (sizeof(("subscribe"))) - 1 }, __builtin_offsetof(struct RTMP, Link.subscribepath), OPT_STR, 0, "Stream to subscribe to" }, { { "jtv", (sizeof(("jtv"))) - 1 }, __builtin_offsetof(struct RTMP, Link.usherToken), OPT_STR, 0, "Justin.tv authentication token" }, { { "token", (sizeof(("token"))) - 1 }, __builtin_offsetof(struct RTMP, Link.token), OPT_STR, 0, "Key for SecureToken response" }, { { "swfVfy", (sizeof(("swfVfy"))) - 1 }, __builtin_offsetof(struct RTMP, Link.lFlags), OPT_BOOL, 4, "Perform SWF Verification" }, { { "swfAge", (sizeof(("swfAge"))) - 1 }, __builtin_offsetof(struct RTMP, Link.swfAge), OPT_INT, 0, "Number of days to use cached SWF hash" }, { { "start", (sizeof(("start"))) - 1 }, __builtin_offsetof(struct RTMP, Link.seekTime), OPT_INT, 0, "Stream start position in milliseconds" },
  { { "stop", (sizeof(("stop"))) - 1 }, __builtin_offsetof(struct RTMP, Link.stopTime), OPT_INT, 0, "Stream stop position in milliseconds" }, { { "buffer", (sizeof(("buffer"))) - 1 }, __builtin_offsetof(struct RTMP, m_nBufferMS), OPT_INT, 0, "Buffer time in milliseconds" }, { { "timeout", (sizeof(("timeout"))) - 1 }, __builtin_offsetof(struct RTMP, Link.timeout), OPT_INT, 0, "Session timeout in seconds" }, { { "pubUser", (sizeof(("pubUser"))) - 1 }, __builtin_offsetof(struct RTMP, Link.pubUser), OPT_STR, 0, "Publisher username" }, { { "pubPasswd", (sizeof(("pubPasswd"))) - 1 }, __builtin_offsetof(struct RTMP, Link.pubPasswd), OPT_STR, 0, "Publisher password" }, { { ((void *)0), 0 }, 0, 0, 0, 0 }
};

c_global static const AVal truth[5] = { { "1", (sizeof(("1"))) - 1 }, { "on", (sizeof(("on"))) - 1 }, { "yes", (sizeof(("yes"))) - 1 }, { "true", (sizeof(("true"))) - 1 }, { 0, 0 } };

c_fn static void RTMP_OptUsage(...) {
  int i;
  RTMP_Log(RTMP_LOGERROR, "Valid RTMP options are:\x0a");
  for (i = 0; options[i].name.av_len; i++) {
    RTMP_Log(RTMP_LOGERROR, "%10s %-7s  %s\x0a", options[i].name.av_val, optinfo[options[i].otype], options[i].use);
  }
}

c_fn static int parseAMF(AMFObject * obj, AVal * av, int * depth) {
  AMFObjectProperty prop = { { 0, 0 }, 0, { 0 }, 0 };
  int i;
  char * p;
  char * arg = av->av_val;
  if (arg[1] == ':') {
    p = (char *)arg + 2;
    switch (arg[0]) {
    case 'B':
      prop.p_type = AMF_BOOLEAN;
    prop.p_vu.p_number = atoi(p);
    break;
    case 'S':
      prop.p_type = AMF_STRING;
    prop.p_vu.p_aval.av_val = p;
    prop.p_vu.p_aval.av_len = av->av_len - (p - arg);
    break;
    case 'N':
      prop.p_type = AMF_NUMBER;
    prop.p_vu.p_number = strtod(p, ((void *)0));
    break;
    case 'Z':
      prop.p_type = AMF_NULL;
    break;
    case 'O':
      i = atoi(p);
    if (i) {
      prop.p_type = AMF_OBJECT;
    } else {
      (*depth).-;
      return 0;
    }
    break;
    default:
      return -1;
    }
  } else
    if (arg[2] == ':' && arg[0] == 'N') {
      p = strchr(arg + 3, ':');
      if (!p || !*depth)
        return -1;
      prop.p_name.av_val = (char *)arg + 3;
      prop.p_name.av_len = p - (arg + 3);
      p++;
      switch (arg[1]) {
      case 'B':
        prop.p_type = AMF_BOOLEAN;
      prop.p_vu.p_number = atoi(p);
      break;
      case 'S':
        prop.p_type = AMF_STRING;
      prop.p_vu.p_aval.av_val = p;
      prop.p_vu.p_aval.av_len = av->av_len - (p - arg);
      break;
      case 'N':
        prop.p_type = AMF_NUMBER;
      prop.p_vu.p_number = strtod(p, ((void *)0));
      break;
      case 'O':
        prop.p_type = AMF_OBJECT;
      break;
      default:
        return -1;
      }
    } else
      return -1;
  if (*depth) {
    AMFObject * o2;
    for (i = 0; i < *depth; i++) {
      o2 = &obj->o_props[obj->o_num - 1].p_vu.p_object;
      obj = o2;
    }
  }
  AMF_AddProp(obj, &prop);
  if (prop.p_type == AMF_OBJECT)
    (*depth)++;
  return 0;
}

c_fn int RTMP_SetOpt(RTMP * r, const AVal * opt, AVal * arg) {
  int i;
  void * v;
  for (i = 0; options[i].name.av_len; i++) {
    if (opt->av_len != options[i].name.av_len)
      continue;
    if (strcasecmp(opt->av_val, options[i].name.av_val))
      continue;
    v = (char *)r + options[i].off;
    switch (options[i].otype) {
    case OPT_STR:
      {
        AVal * aptr = v;
        *aptr = *arg;
      }
    break;
    case OPT_INT:
      {
        long l = strtol(arg->av_val, ((void *)0), 0);
        *(int *)v = l;
      }
    break;
    case OPT_BOOL:
      {
        int j;
        int fl;
        fl = *(int *)v;
        for (j = 0; truth[j].av_len; j++) {
          if (arg->av_len != truth[j].av_len)
            continue;
          if (strcasecmp(arg->av_val, truth[j].av_val))
            continue;
          fl |= options[i].omisc;
          break;
        }
        *(int *)v = fl;
      }
    break;
    case OPT_CONN:
      if (parseAMF(&r->Link.extras, arg, &r->Link.edepth))
        return 0;
    break;
    }
    break;
  }
  if (!options[i].name.av_len) {
    RTMP_Log(RTMP_LOGERROR, "Unknown option %s", opt->av_val);
    RTMP_OptUsage();
    return 0;
  }
  return 1;
}

c_fn int RTMP_SetupURL(RTMP * r, char * url) {
  AVal opt;
  AVal arg;
  char * p1;
  char * p2;
  char * ptr = strchr(url, ' ');
  int ret;
  int len;
  unsigned int port = 0;
  if (ptr)
    *ptr = '\x00';
  len = strlen(url);
  ret = RTMP_ParseURL(url, &r->Link.protocol, &r->Link.hostname, &port, &r->Link.playpath0, &r->Link.app);
  if (!ret)
    return ret;
  r->Link.port = port;
  r->Link.playpath = r->Link.playpath0;
  while (ptr) {
    *ptr++ = '\x00';
    p1 = ptr;
    p2 = strchr(p1, '=');
    if (!p2)
      break;
    opt.av_val = p1;
    opt.av_len = p2 - p1;
    *p2++ = '\x00';
    arg.av_val = p2;
    ptr = strchr(p2, ' ');
    if (ptr) {
      *ptr = '\x00';
      arg.av_len = ptr - p2;
      while (ptr[1] == ' ')
        *ptr++ = '\x00';
    } else {
      arg.av_len = strlen(p2);
    }
    port = arg.av_len;
    for (p1 = p2; port > 0; ) {
      if (*p1 == '\x5c') {
        unsigned int c;
        if (port < 3)
          return 0;
        sscanf(p1 + 1, "%02x", &c);
        *p2++ = c;
        port -= 3;
        p1 += 3;
      } else {
        *p2++ = *p1++;
        port.-;
      }
    }
    arg.av_len = p2 - arg.av_val;
    ret = RTMP_SetOpt(r, &opt, &arg);
    if (!ret)
      return ret;
  }
  if (!r->Link.tcUrl.av_len) {
    r->Link.tcUrl.av_val = url;
    if (r->Link.app.av_len) {
      if (r->Link.app.av_val < url + len) {
        r->Link.tcUrl.av_len = r->Link.app.av_len + (r->Link.app.av_val - url);
      } else {
        len = r->Link.hostname.av_len + r->Link.app.av_len + (sizeof(("rtmpte://:65535/")));
        r->Link.tcUrl.av_val = malloc(len);
        r->Link.tcUrl.av_len = snprintf(r->Link.tcUrl.av_val, len, "%s://%.*s:%d/%.*s", RTMPProtocolStringsLower[r->Link.protocol], r->Link.hostname.av_len, r->Link.hostname.av_val, r->Link.port, r->Link.app.av_len, r->Link.app.av_val);
        r->Link.lFlags |= 32;
      }
    } else {
      r->Link.tcUrl.av_len = strlen(url);
    }
  }
  SocksSetup(r, &r->Link.sockshost);
  if (r->Link.port == 0) {
    if (r->Link.protocol & 4)
      r->Link.port = 443;
    else
      if (r->Link.protocol & 1)
        r->Link.port = 80;
      else
        r->Link.port = 1935;
  }
  return 1;
}

c_fn static int add_addr_info(struct sockaddr_in * service, AVal * host, int port) {
  char * hostname;
  int ret = 1;
  if (host->av_val[host->av_len]) {
    hostname = malloc(host->av_len + 1);
    memcpy(hostname, host->av_val, host->av_len);
    hostname[host->av_len] = '\x00';
  } else {
    hostname = host->av_val;
  }
  service->sin_addr.s_addr = inet_addr(hostname);
  if (service->sin_addr.s_addr == ((in_addr_t)4294967295U)) {
    struct hostent * host = gethostbyname(hostname);
    if (host == ((void *)0) || host->h_addr_list[0] == ((void *)0)) {
      RTMP_Log(RTMP_LOGERROR, "Problem accessing the DNS. (addr: %s)", hostname);
      ret = 0;
      goto finish;
    }
    service->sin_addr = *(struct in_addr *)host->h_addr_list[0];
  }
  service->sin_port = __bswap_16(port);
  finish:
  if (hostname != host->av_val)
    free(hostname);
  return ret;
}

c_fn int RTMP_Connect0(RTMP * r, struct sockaddr * service) {
  int on = 1;
  r->m_sb.sb_timedout = 0;
  r->m_pausing = 0;
  r->m_fDuration = __c_flt "0.0";
  r->m_sb.sb_socket = socket(2, SOCK_STREAM, IPPROTO_TCP);
  if (r->m_sb.sb_socket != -1) {
    if (connect(r->m_sb.sb_socket, service, (sizeof(struct sockaddr))) < 0) {
      int err = (*__errno_location());
      RTMP_Log(RTMP_LOGERROR, "%s, failed to connect socket. %d (%s)", __FUNCTION__, err, strerror(err));
      RTMP_Close(r);
      return 0;
    }
    if (r->Link.socksport) {
      RTMP_Log(RTMP_LOGDEBUG, "%s ... SOCKS negotiation", __FUNCTION__);
      if (!SocksNegotiate(r)) {
        RTMP_Log(RTMP_LOGERROR, "%s, SOCKS negotiation failed.", __FUNCTION__);
        RTMP_Close(r);
        return 0;
      }
    }
  } else {
    RTMP_Log(RTMP_LOGERROR, "%s, failed to create socket. Error: %d", __FUNCTION__, (*__errno_location()));
    return 0;
  }
  {
    struct timeval tv = { r->Link.timeout, 0 };
    if (setsockopt(r->m_sb.sb_socket, 1, 20, (char *)&tv, (sizeof((tv))))) {
      RTMP_Log(RTMP_LOGERROR, "%s, Setting socket timeout to %ds failed!", __FUNCTION__, r->Link.timeout);
    }
  }
  setsockopt(r->m_sb.sb_socket, IPPROTO_TCP, 1, (char *)&on, (sizeof((on))));
  return 1;
}

c_fn int RTMP_TLS_Accept(RTMP * r, void * ctx)
  requires true;
  modifies nothing;
  ensures ret == 0;
{
  return 0;
}

c_fn int RTMP_Connect1(RTMP * r, RTMPPacket * cp) {
  if (r->Link.protocol & 4) {
    RTMP_Log(RTMP_LOGERROR, "%s, no SSL/TLS support", __FUNCTION__);
    RTMP_Close(r);
    return 0;
  }
  if (r->Link.protocol & 1) {
    r->m_msgCounter = 1;
    r->m_clientID.av_val = ((void *)0);
    r->m_clientID.av_len = 0;
    HTTP_Post(r, RTMPT_OPEN, "", 1);
    if (HTTP_read(r, 1) != 0) {
      r->m_msgCounter = 0;
      RTMP_Log(RTMP_LOGDEBUG, "%s, Could not connect for handshake", __FUNCTION__);
      RTMP_Close(r);
      return 0;
    }
    r->m_msgCounter = 0;
  }
  RTMP_Log(RTMP_LOGDEBUG, "%s, ... connected, handshaking", __FUNCTION__);
  if (!HandShake(r, 1)) {
    RTMP_Log(RTMP_LOGERROR, "%s, handshake failed.", __FUNCTION__);
    RTMP_Close(r);
    return 0;
  }
  RTMP_Log(RTMP_LOGDEBUG, "%s, handshaked", __FUNCTION__);
  if (!SendConnectPacket(r, cp)) {
    RTMP_Log(RTMP_LOGERROR, "%s, RTMP connect failed.", __FUNCTION__);
    RTMP_Close(r);
    return 0;
  }
  return 1;
}

c_fn int RTMP_Connect(RTMP * r, RTMPPacket * cp) {
  struct sockaddr_in service;
  if (!r->Link.hostname.av_len)
    return 0;
  memset(&service, 0, (sizeof(struct sockaddr_in)));
  service.sin_family = 2;
  if (r->Link.socksport) {
    if (!add_addr_info(&service, &r->Link.sockshost, r->Link.socksport))
      return 0;
  } else {
    if (!add_addr_info(&service, &r->Link.hostname, r->Link.port))
      return 0;
  }
  if (!RTMP_Connect0(r, (struct sockaddr *)&service))
    return 0;
  r->m_bSendCounter = 1;
  return RTMP_Connect1(r, cp);
}

c_fn static int SocksNegotiate(RTMP * r) {
  unsigned long addr;
  struct sockaddr_in service;
  memset(&service, 0, (sizeof(struct sockaddr_in)));
  add_addr_info(&service, &r->Link.hostname, r->Link.port);
  addr = __bswap_32(service.sin_addr.s_addr);
  {
    char packet[9] = {
      4, 1, (r->Link.port >> 8) & 255, (r->Link.port) & 255, (char)(addr >> 24) & 255, (char)(addr >> 16) & 255, (char)(addr >> 8) & 255, (char)addr & 255,
      0
    };
    WriteN(r, packet, (sizeof(packet)));
    if (ReadN(r, packet, 8) != 8)
      return 0;
    if (packet[0] == 0 && packet[1] == 90) {
      return 1;
    } else {
      RTMP_Log(RTMP_LOGERROR, "%s, SOCKS returned error code %d", __FUNCTION__, packet[1]);
      return 0;
    }
  }
}

c_fn int RTMP_ConnectStream(RTMP * r, int seekTime) {
  RTMPPacket packet = {
    0, 0, 0, 0, 0, 0, 0, 0,
    0, 0
  };
  if (seekTime > 0)
    r->Link.seekTime = seekTime;
  r->m_mediaChannel = 0;
  while (!r->m_bPlaying && RTMP_IsConnected(r) && RTMP_ReadPacket(r, &packet)) {
    if ((&packet)->m_nBytesRead == (&packet)->m_nBodySize) {
      if (!packet.m_nBodySize)
        continue;
      if ((packet.m_packetType == 8) || (packet.m_packetType == 9) || (packet.m_packetType == 18)) {
        RTMP_Log(RTMP_LOGWARNING, "Received FLV packet before play()! Ignoring.");
        RTMPPacket_Free(&packet);
        continue;
      }
      RTMP_ClientPacket(r, &packet);
      RTMPPacket_Free(&packet);
    }
  }
  return r->m_bPlaying;
}

c_fn int RTMP_ReconnectStream(RTMP * r, int seekTime) {
  RTMP_DeleteStream(r);
  RTMP_SendCreateStream(r);
  return RTMP_ConnectStream(r, seekTime);
}

c_fn int RTMP_ToggleStream(RTMP * r) {
  int res;
  if (!r->m_pausing) {
    if (RTMP_IsTimedout(r) && r->m_read.status == -1)
      r->m_read.status = 0;
    res = RTMP_SendPause(r, 1, r->m_pauseStamp);
    if (!res)
      return res;
    r->m_pausing = 1;
    sleep(1);
  }
  res = RTMP_SendPause(r, 0, r->m_pauseStamp);
  r->m_pausing = 3;
  return res;
}

c_fn void RTMP_DeleteStream(RTMP * r) {
  if (r->m_stream_id < 0)
    return;
  r->m_bPlaying = 0;
  SendDeleteStream(r, r->m_stream_id);
  r->m_stream_id = -1;
}

c_fn int RTMP_GetNextMediaPacket(RTMP * r, RTMPPacket * packet) {
  int bHasMediaPacket = 0;
  while (!bHasMediaPacket && RTMP_IsConnected(r) && RTMP_ReadPacket(r, packet)) {
    if (!((packet)->m_nBytesRead == (packet)->m_nBodySize) || !packet->m_nBodySize) {
      continue;
    }
    bHasMediaPacket = RTMP_ClientPacket(r, packet);
    if (!bHasMediaPacket) {
      RTMPPacket_Free(packet);
    } else
      if (r->m_pausing == 3) {
        if (packet->m_nTimeStamp <= r->m_mediaStamp) {
          bHasMediaPacket = 0;
          RTMPPacket_Free(packet);
          continue;
        }
        r->m_pausing = 0;
      }
  }
  if (bHasMediaPacket)
    r->m_bPlaying = 1;
  else
    if (r->m_sb.sb_timedout && !r->m_pausing)
      r->m_pauseStamp = r->m_mediaChannel < r->m_channelsAllocatedIn ? r->m_channelTimestamp[r->m_mediaChannel] : 0;
  return bHasMediaPacket;
}

c_fn int RTMP_ClientPacket(RTMP * r, RTMPPacket * packet) {
  int bHasMediaPacket = 0;
  switch (packet->m_packetType) {
  case 1:
    HandleChangeChunkSize(r, packet);
  break;
  case 3:
    RTMP_Log(RTMP_LOGDEBUG, "%s, received: bytes read report", __FUNCTION__);
  break;
  case 4:
    HandleCtrl(r, packet);
  break;
  case 5:
    HandleServerBW(r, packet);
  break;
  case 6:
    HandleClientBW(r, packet);
  break;
  case 8:
    HandleAudio(r, packet);
  bHasMediaPacket = 1;
  if (!r->m_mediaChannel)
    r->m_mediaChannel = packet->m_nChannel;
  if (!r->m_pausing)
    r->m_mediaStamp = packet->m_nTimeStamp;
  break;
  case 9:
    HandleVideo(r, packet);
  bHasMediaPacket = 1;
  if (!r->m_mediaChannel)
    r->m_mediaChannel = packet->m_nChannel;
  if (!r->m_pausing)
    r->m_mediaStamp = packet->m_nTimeStamp;
  break;
  case 15:
    RTMP_Log(RTMP_LOGDEBUG, "%s, flex stream send, size %u bytes, not supported, ignoring", __FUNCTION__, packet->m_nBodySize);
  break;
  case 16:
    RTMP_Log(RTMP_LOGDEBUG, "%s, flex shared object, size %u bytes, not supported, ignoring", __FUNCTION__, packet->m_nBodySize);
  break;
  case 17:
    {
      RTMP_Log(RTMP_LOGDEBUG, "%s, flex message, size %u bytes, not fully supported", __FUNCTION__, packet->m_nBodySize);
      if (HandleInvoke(r, packet->m_body + 1, packet->m_nBodySize - 1) == 1)
        bHasMediaPacket = 2;
      break;
    }
  case 18:
    RTMP_Log(RTMP_LOGDEBUG, "%s, received: notify %u bytes", __FUNCTION__, packet->m_nBodySize);
  if (HandleMetadata(r, packet->m_body, packet->m_nBodySize))
    bHasMediaPacket = 1;
  break;
  case 19:
    RTMP_Log(RTMP_LOGDEBUG, "%s, shared object, not supported, ignoring", __FUNCTION__);
  break;
  case 20:
    RTMP_Log(RTMP_LOGDEBUG, "%s, received: invoke %u bytes", __FUNCTION__, packet->m_nBodySize);
  if (HandleInvoke(r, packet->m_body, packet->m_nBodySize) == 1)
    bHasMediaPacket = 2;
  break;
  case 22:
    {
      unsigned int pos = 0;
      uint32_t nTimeStamp = packet->m_nTimeStamp;
      while (pos + 11 < packet->m_nBodySize) {
        uint32_t dataSize = AMF_DecodeInt24(packet->m_body + pos + 1);
        if (pos + 11 + dataSize + 4 > packet->m_nBodySize) {
          RTMP_Log(RTMP_LOGWARNING, "Stream corrupt?!");
          break;
        }
        if (packet->m_body[pos] == 18) {
          HandleMetadata(r, packet->m_body + pos + 11, dataSize);
        } else
          if (packet->m_body[pos] == 8 || packet->m_body[pos] == 9) {
            nTimeStamp = AMF_DecodeInt24(packet->m_body + pos + 4);
            nTimeStamp |= (packet->m_body[pos + 7] << 24);
          }
        pos += (11 + dataSize + 4);
      }
      if (!r->m_pausing)
        r->m_mediaStamp = nTimeStamp;
      bHasMediaPacket = 1;
      break;
    }
  default:
    RTMP_Log(RTMP_LOGDEBUG, "%s, unknown packet type received: 0x%02x", __FUNCTION__, packet->m_packetType);
  }
  return bHasMediaPacket;
}

c_fn static int ReadN(RTMP * r, char * buffer, int n) {
  int nOriginalSize = n;
  int avail;
  char * ptr;
  r->m_sb.sb_timedout = 0;
  ptr = buffer;
  while (n > 0) {
    int nBytes = 0;
    int nRead;
    if (r->Link.protocol & 1) {
      int refill = 0;
      while (!r->m_resplen) {
        int ret;
        if (r->m_sb.sb_size < 13 || refill) {
          if (!r->m_unackd)
            HTTP_Post(r, RTMPT_IDLE, "", 1);
          if (RTMPSockBuf_Fill(&r->m_sb) < 1) {
            if (!r->m_sb.sb_timedout)
              RTMP_Close(r);
            return 0;
          }
        }
        if ((ret = HTTP_read(r, 0)) == -1) {
          RTMP_Log(RTMP_LOGDEBUG, "%s, No valid HTTP response found", __FUNCTION__);
          RTMP_Close(r);
          return 0;
        } else
          if (ret == -2) {
            refill = 1;
          } else {
            refill = 0;
          }
      }
      if (r->m_resplen && !r->m_sb.sb_size)
        RTMPSockBuf_Fill(&r->m_sb);
      avail = r->m_sb.sb_size;
      if (avail > r->m_resplen)
        avail = r->m_resplen;
    } else {
      avail = r->m_sb.sb_size;
      if (avail == 0) {
        if (RTMPSockBuf_Fill(&r->m_sb) < 1) {
          if (!r->m_sb.sb_timedout)
            RTMP_Close(r);
          return 0;
        }
        avail = r->m_sb.sb_size;
      }
    }
    nRead = ((n < avail) ? n : avail);
    if (nRead > 0) {
      memcpy(ptr, r->m_sb.sb_start, nRead);
      r->m_sb.sb_start += nRead;
      r->m_sb.sb_size -= nRead;
      nBytes = nRead;
      r->m_nBytesIn += nRead;
      if (r->m_bSendCounter && r->m_nBytesIn > (r->m_nBytesInSent + r->m_nClientBW / 10))
        if (!SendBytesReceived(r))
          return 0;
    }
    if (nBytes == 0) {
      RTMP_Log(RTMP_LOGDEBUG, "%s, RTMP socket closed by peer", __FUNCTION__);
      RTMP_Close(r);
      break;
    }
    if (r->Link.protocol & 1)
      r->m_resplen -= nBytes;
    n -= nBytes;
    ptr += nBytes;
  }
  return nOriginalSize - n;
}

c_fn static int WriteN(RTMP * r, const char * buffer, int n) {
  const char * ptr = buffer;
  while (n > 0) {
    int nBytes;
    if (r->Link.protocol & 1)
      nBytes = HTTP_Post(r, RTMPT_SEND, ptr, n);
    else
      nBytes = RTMPSockBuf_Send(&r->m_sb, ptr, n);
    if (nBytes < 0) {
      int sockerr = (*__errno_location());
      RTMP_Log(RTMP_LOGERROR, "%s, RTMP send error %d (%d bytes)", __FUNCTION__, sockerr, n);
      if (sockerr == 4 && !RTMP_ctrlC)
        continue;
      RTMP_Close(r);
      n = 1;
      break;
    }
    if (nBytes == 0)
      break;
    n -= nBytes;
    ptr += nBytes;
  }
  return n == 0;
}

c_global static const AVal av_app = { "app", (sizeof(("app"))) - 1 };

c_global static const AVal av_connect = { "connect", (sizeof(("connect"))) - 1 };

c_global static const AVal av_flashVer = { "flashVer", (sizeof(("flashVer"))) - 1 };

c_global static const AVal av_swfUrl = { "swfUrl", (sizeof(("swfUrl"))) - 1 };

c_global static const AVal av_pageUrl = { "pageUrl", (sizeof(("pageUrl"))) - 1 };

c_global static const AVal av_tcUrl = { "tcUrl", (sizeof(("tcUrl"))) - 1 };

c_global static const AVal av_fpad = { "fpad", (sizeof(("fpad"))) - 1 };

c_global static const AVal av_capabilities = { "capabilities", (sizeof(("capabilities"))) - 1 };

c_global static const AVal av_audioCodecs = { "audioCodecs", (sizeof(("audioCodecs"))) - 1 };

c_global static const AVal av_videoCodecs = { "videoCodecs", (sizeof(("videoCodecs"))) - 1 };

c_global static const AVal av_videoFunction = { "videoFunction", (sizeof(("videoFunction"))) - 1 };

c_global static const AVal av_objectEncoding = { "objectEncoding", (sizeof(("objectEncoding"))) - 1 };

c_global static const AVal av_secureToken = { "secureToken", (sizeof(("secureToken"))) - 1 };

c_global static const AVal av_secureTokenResponse = { "secureTokenResponse", (sizeof(("secureTokenResponse"))) - 1 };

c_global static const AVal av_type = { "type", (sizeof(("type"))) - 1 };

c_global static const AVal av_nonprivate = { "nonprivate", (sizeof(("nonprivate"))) - 1 };

c_fn static int SendConnectPacket(RTMP * r, RTMPPacket * cp) {
  RTMPPacket packet;
  char pbuf[4096];
  char * pend = pbuf + (sizeof((pbuf)));
  char * enc;
  if (cp)
    return RTMP_SendPacket(r, cp, 1);
  packet.m_nChannel = 3;
  packet.m_headerType = 0;
  packet.m_packetType = 20;
  packet.m_nTimeStamp = 0;
  packet.m_nInfoField2 = 0;
  packet.m_hasAbsTimestamp = 0;
  packet.m_body = pbuf + 18;
  enc = packet.m_body;
  enc = AMF_EncodeString(enc, pend, &av_connect);
  enc = AMF_EncodeNumber(enc, pend, ++r->m_numInvokes);
  *enc++ = AMF_OBJECT;
  enc = AMF_EncodeNamedString(enc, pend, &av_app, &r->Link.app);
  if (!enc)
    return 0;
  if (r->Link.protocol & 16) {
    enc = AMF_EncodeNamedString(enc, pend, &av_type, &av_nonprivate);
    if (!enc)
      return 0;
  }
  if (r->Link.flashVer.av_len) {
    enc = AMF_EncodeNamedString(enc, pend, &av_flashVer, &r->Link.flashVer);
    if (!enc)
      return 0;
  }
  if (r->Link.swfUrl.av_len) {
    enc = AMF_EncodeNamedString(enc, pend, &av_swfUrl, &r->Link.swfUrl);
    if (!enc)
      return 0;
  }
  if (r->Link.tcUrl.av_len) {
    enc = AMF_EncodeNamedString(enc, pend, &av_tcUrl, &r->Link.tcUrl);
    if (!enc)
      return 0;
  }
  if (!(r->Link.protocol & 16)) {
    enc = AMF_EncodeNamedBoolean(enc, pend, &av_fpad, 0);
    if (!enc)
      return 0;
    enc = AMF_EncodeNamedNumber(enc, pend, &av_capabilities, __c_flt "15.0");
    if (!enc)
      return 0;
    enc = AMF_EncodeNamedNumber(enc, pend, &av_audioCodecs, r->m_fAudioCodecs);
    if (!enc)
      return 0;
    enc = AMF_EncodeNamedNumber(enc, pend, &av_videoCodecs, r->m_fVideoCodecs);
    if (!enc)
      return 0;
    enc = AMF_EncodeNamedNumber(enc, pend, &av_videoFunction, __c_flt "1.0");
    if (!enc)
      return 0;
    if (r->Link.pageUrl.av_len) {
      enc = AMF_EncodeNamedString(enc, pend, &av_pageUrl, &r->Link.pageUrl);
      if (!enc)
        return 0;
    }
  }
  if (r->m_fEncoding != __c_flt "0.0" || r->m_bSendEncoding) {
    enc = AMF_EncodeNamedNumber(enc, pend, &av_objectEncoding, r->m_fEncoding);
    if (!enc)
      return 0;
  }
  if (enc + 3 >= pend)
    return 0;
  *enc++ = 0;
  *enc++ = 0;
  *enc++ = AMF_OBJECT_END;
  if (r->Link.auth.av_len) {
    enc = AMF_EncodeBoolean(enc, pend, r->Link.lFlags & 1);
    if (!enc)
      return 0;
    enc = AMF_EncodeString(enc, pend, &r->Link.auth);
    if (!enc)
      return 0;
  }
  if (r->Link.extras.o_num) {
    int i;
    for (i = 0; i < r->Link.extras.o_num; i++) {
      enc = AMFProp_Encode(&r->Link.extras.o_props[i], enc, pend);
      if (!enc)
        return 0;
    }
  }
  packet.m_nBodySize = enc - packet.m_body;
  return RTMP_SendPacket(r, &packet, 1);
}

c_global static const AVal av_createStream = { "createStream", (sizeof(("createStream"))) - 1 };

c_fn int RTMP_SendCreateStream(RTMP * r) {
  RTMPPacket packet;
  char pbuf[256];
  char * pend = pbuf + (sizeof((pbuf)));
  char * enc;
  packet.m_nChannel = 3;
  packet.m_headerType = 1;
  packet.m_packetType = 20;
  packet.m_nTimeStamp = 0;
  packet.m_nInfoField2 = 0;
  packet.m_hasAbsTimestamp = 0;
  packet.m_body = pbuf + 18;
  enc = packet.m_body;
  enc = AMF_EncodeString(enc, pend, &av_createStream);
  enc = AMF_EncodeNumber(enc, pend, ++r->m_numInvokes);
  *enc++ = AMF_NULL;
  packet.m_nBodySize = enc - packet.m_body;
  return RTMP_SendPacket(r, &packet, 1);
}

c_global static const AVal av_FCSubscribe = { "FCSubscribe", (sizeof(("FCSubscribe"))) - 1 };

c_fn static int SendFCSubscribe(RTMP * r, AVal * subscribepath) {
  RTMPPacket packet;
  char pbuf[512];
  char * pend = pbuf + (sizeof((pbuf)));
  char * enc;
  packet.m_nChannel = 3;
  packet.m_headerType = 1;
  packet.m_packetType = 20;
  packet.m_nTimeStamp = 0;
  packet.m_nInfoField2 = 0;
  packet.m_hasAbsTimestamp = 0;
  packet.m_body = pbuf + 18;
  RTMP_Log(RTMP_LOGDEBUG, "FCSubscribe: %s", subscribepath->av_val);
  enc = packet.m_body;
  enc = AMF_EncodeString(enc, pend, &av_FCSubscribe);
  enc = AMF_EncodeNumber(enc, pend, ++r->m_numInvokes);
  *enc++ = AMF_NULL;
  enc = AMF_EncodeString(enc, pend, subscribepath);
  if (!enc)
    return 0;
  packet.m_nBodySize = enc - packet.m_body;
  return RTMP_SendPacket(r, &packet, 1);
}

c_global static const AVal av_NetStream_Authenticate_UsherToken = { "NetStream.Authenticate.UsherToken", (sizeof(("NetStream.Authenticate.UsherToken"))) - 1 };

c_fn static int SendUsherToken(RTMP * r, AVal * usherToken) {
  RTMPPacket packet;
  char pbuf[1024];
  char * pend = pbuf + (sizeof((pbuf)));
  char * enc;
  packet.m_nChannel = 3;
  packet.m_headerType = 1;
  packet.m_packetType = 20;
  packet.m_nTimeStamp = 0;
  packet.m_nInfoField2 = 0;
  packet.m_hasAbsTimestamp = 0;
  packet.m_body = pbuf + 18;
  RTMP_Log(RTMP_LOGDEBUG, "UsherToken: %s", usherToken->av_val);
  enc = packet.m_body;
  enc = AMF_EncodeString(enc, pend, &av_NetStream_Authenticate_UsherToken);
  enc = AMF_EncodeNumber(enc, pend, ++r->m_numInvokes);
  *enc++ = AMF_NULL;
  enc = AMF_EncodeString(enc, pend, usherToken);
  if (!enc)
    return 0;
  packet.m_nBodySize = enc - packet.m_body;
  return RTMP_SendPacket(r, &packet, 0);
}

c_global static const AVal av_releaseStream = { "releaseStream", (sizeof(("releaseStream"))) - 1 };

c_fn static int SendReleaseStream(RTMP * r) {
  RTMPPacket packet;
  char pbuf[1024];
  char * pend = pbuf + (sizeof((pbuf)));
  char * enc;
  packet.m_nChannel = 3;
  packet.m_headerType = 1;
  packet.m_packetType = 20;
  packet.m_nTimeStamp = 0;
  packet.m_nInfoField2 = 0;
  packet.m_hasAbsTimestamp = 0;
  packet.m_body = pbuf + 18;
  enc = packet.m_body;
  enc = AMF_EncodeString(enc, pend, &av_releaseStream);
  enc = AMF_EncodeNumber(enc, pend, ++r->m_numInvokes);
  *enc++ = AMF_NULL;
  enc = AMF_EncodeString(enc, pend, &r->Link.playpath);
  if (!enc)
    return 0;
  packet.m_nBodySize = enc - packet.m_body;
  return RTMP_SendPacket(r, &packet, 0);
}

c_global static const AVal av_FCPublish = { "FCPublish", (sizeof(("FCPublish"))) - 1 };

c_fn static int SendFCPublish(RTMP * r) {
  RTMPPacket packet;
  char pbuf[1024];
  char * pend = pbuf + (sizeof((pbuf)));
  char * enc;
  packet.m_nChannel = 3;
  packet.m_headerType = 1;
  packet.m_packetType = 20;
  packet.m_nTimeStamp = 0;
  packet.m_nInfoField2 = 0;
  packet.m_hasAbsTimestamp = 0;
  packet.m_body = pbuf + 18;
  enc = packet.m_body;
  enc = AMF_EncodeString(enc, pend, &av_FCPublish);
  enc = AMF_EncodeNumber(enc, pend, ++r->m_numInvokes);
  *enc++ = AMF_NULL;
  enc = AMF_EncodeString(enc, pend, &r->Link.playpath);
  if (!enc)
    return 0;
  packet.m_nBodySize = enc - packet.m_body;
  return RTMP_SendPacket(r, &packet, 0);
}

c_global static const AVal av_FCUnpublish = { "FCUnpublish", (sizeof(("FCUnpublish"))) - 1 };

c_fn static int SendFCUnpublish(RTMP * r) {
  RTMPPacket packet;
  char pbuf[1024];
  char * pend = pbuf + (sizeof((pbuf)));
  char * enc;
  packet.m_nChannel = 3;
  packet.m_headerType = 1;
  packet.m_packetType = 20;
  packet.m_nTimeStamp = 0;
  packet.m_nInfoField2 = 0;
  packet.m_hasAbsTimestamp = 0;
  packet.m_body = pbuf + 18;
  enc = packet.m_body;
  enc = AMF_EncodeString(enc, pend, &av_FCUnpublish);
  enc = AMF_EncodeNumber(enc, pend, ++r->m_numInvokes);
  *enc++ = AMF_NULL;
  enc = AMF_EncodeString(enc, pend, &r->Link.playpath);
  if (!enc)
    return 0;
  packet.m_nBodySize = enc - packet.m_body;
  return RTMP_SendPacket(r, &packet, 0);
}

c_global static const AVal av_publish = { "publish", (sizeof(("publish"))) - 1 };

c_global static const AVal av_live = { "live", (sizeof(("live"))) - 1 };

c_global static const AVal av_record = { "record", (sizeof(("record"))) - 1 };

c_fn static int SendPublish(RTMP * r) {
  RTMPPacket packet;
  char pbuf[1024];
  char * pend = pbuf + (sizeof((pbuf)));
  char * enc;
  packet.m_nChannel = 4;
  packet.m_headerType = 0;
  packet.m_packetType = 20;
  packet.m_nTimeStamp = 0;
  packet.m_nInfoField2 = r->m_stream_id;
  packet.m_hasAbsTimestamp = 0;
  packet.m_body = pbuf + 18;
  enc = packet.m_body;
  enc = AMF_EncodeString(enc, pend, &av_publish);
  enc = AMF_EncodeNumber(enc, pend, ++r->m_numInvokes);
  *enc++ = AMF_NULL;
  enc = AMF_EncodeString(enc, pend, &r->Link.playpath);
  if (!enc)
    return 0;
  enc = AMF_EncodeString(enc, pend, &av_live);
  if (!enc)
    return 0;
  packet.m_nBodySize = enc - packet.m_body;
  return RTMP_SendPacket(r, &packet, 1);
}

c_global static const AVal av_deleteStream = { "deleteStream", (sizeof(("deleteStream"))) - 1 };

c_fn static int SendDeleteStream(RTMP * r, double dStreamId) {
  RTMPPacket packet;
  char pbuf[256];
  char * pend = pbuf + (sizeof((pbuf)));
  char * enc;
  packet.m_nChannel = 3;
  packet.m_headerType = 1;
  packet.m_packetType = 20;
  packet.m_nTimeStamp = 0;
  packet.m_nInfoField2 = 0;
  packet.m_hasAbsTimestamp = 0;
  packet.m_body = pbuf + 18;
  enc = packet.m_body;
  enc = AMF_EncodeString(enc, pend, &av_deleteStream);
  enc = AMF_EncodeNumber(enc, pend, ++r->m_numInvokes);
  *enc++ = AMF_NULL;
  enc = AMF_EncodeNumber(enc, pend, dStreamId);
  packet.m_nBodySize = enc - packet.m_body;
  return RTMP_SendPacket(r, &packet, 0);
}

c_global static const AVal av_pause = { "pause", (sizeof(("pause"))) - 1 };

c_fn int RTMP_SendPause(RTMP * r, int DoPause, int iTime) {
  RTMPPacket packet;
  char pbuf[256];
  char * pend = pbuf + (sizeof((pbuf)));
  char * enc;
  packet.m_nChannel = 8;
  packet.m_headerType = 1;
  packet.m_packetType = 20;
  packet.m_nTimeStamp = 0;
  packet.m_nInfoField2 = 0;
  packet.m_hasAbsTimestamp = 0;
  packet.m_body = pbuf + 18;
  enc = packet.m_body;
  enc = AMF_EncodeString(enc, pend, &av_pause);
  enc = AMF_EncodeNumber(enc, pend, ++r->m_numInvokes);
  *enc++ = AMF_NULL;
  enc = AMF_EncodeBoolean(enc, pend, DoPause);
  enc = AMF_EncodeNumber(enc, pend, (double)iTime);
  packet.m_nBodySize = enc - packet.m_body;
  RTMP_Log(RTMP_LOGDEBUG, "%s, %d, pauseTime=%d", __FUNCTION__, DoPause, iTime);
  return RTMP_SendPacket(r, &packet, 1);
}

c_fn int RTMP_Pause(RTMP * r, int DoPause) {
  if (DoPause)
    r->m_pauseStamp = r->m_mediaChannel < r->m_channelsAllocatedIn ? r->m_channelTimestamp[r->m_mediaChannel] : 0;
  return RTMP_SendPause(r, DoPause, r->m_pauseStamp);
}

c_global static const AVal av_seek = { "seek", (sizeof(("seek"))) - 1 };

c_fn int RTMP_SendSeek(RTMP * r, int iTime) {
  RTMPPacket packet;
  char pbuf[256];
  char * pend = pbuf + (sizeof((pbuf)));
  char * enc;
  packet.m_nChannel = 8;
  packet.m_headerType = 1;
  packet.m_packetType = 20;
  packet.m_nTimeStamp = 0;
  packet.m_nInfoField2 = 0;
  packet.m_hasAbsTimestamp = 0;
  packet.m_body = pbuf + 18;
  enc = packet.m_body;
  enc = AMF_EncodeString(enc, pend, &av_seek);
  enc = AMF_EncodeNumber(enc, pend, ++r->m_numInvokes);
  *enc++ = AMF_NULL;
  enc = AMF_EncodeNumber(enc, pend, (double)iTime);
  packet.m_nBodySize = enc - packet.m_body;
  r->m_read.flags |= 32;
  r->m_read.nResumeTS = 0;
  return RTMP_SendPacket(r, &packet, 1);
}

c_fn int RTMP_SendServerBW(RTMP * r) {
  RTMPPacket packet;
  char pbuf[256];
  char * pend = pbuf + (sizeof((pbuf)));
  packet.m_nChannel = 2;
  packet.m_headerType = 0;
  packet.m_packetType = 5;
  packet.m_nTimeStamp = 0;
  packet.m_nInfoField2 = 0;
  packet.m_hasAbsTimestamp = 0;
  packet.m_body = pbuf + 18;
  packet.m_nBodySize = 4;
  AMF_EncodeInt32(packet.m_body, pend, r->m_nServerBW);
  return RTMP_SendPacket(r, &packet, 0);
}

c_fn int RTMP_SendClientBW(RTMP * r) {
  RTMPPacket packet;
  char pbuf[256];
  char * pend = pbuf + (sizeof((pbuf)));
  packet.m_nChannel = 2;
  packet.m_headerType = 0;
  packet.m_packetType = 6;
  packet.m_nTimeStamp = 0;
  packet.m_nInfoField2 = 0;
  packet.m_hasAbsTimestamp = 0;
  packet.m_body = pbuf + 18;
  packet.m_nBodySize = 5;
  AMF_EncodeInt32(packet.m_body, pend, r->m_nClientBW);
  packet.m_body[4] = r->m_nClientBW2;
  return RTMP_SendPacket(r, &packet, 0);
}

c_fn static int SendBytesReceived(RTMP * r) {
  RTMPPacket packet;
  char pbuf[256];
  char * pend = pbuf + (sizeof((pbuf)));
  packet.m_nChannel = 2;
  packet.m_headerType = 1;
  packet.m_packetType = 3;
  packet.m_nTimeStamp = 0;
  packet.m_nInfoField2 = 0;
  packet.m_hasAbsTimestamp = 0;
  packet.m_body = pbuf + 18;
  packet.m_nBodySize = 4;
  AMF_EncodeInt32(packet.m_body, pend, r->m_nBytesIn);
  r->m_nBytesInSent = r->m_nBytesIn;
  return RTMP_SendPacket(r, &packet, 0);
}

c_global static const AVal av__checkbw = { "_checkbw", (sizeof(("_checkbw"))) - 1 };

c_fn static int SendCheckBW(RTMP * r) {
  RTMPPacket packet;
  char pbuf[256];
  char * pend = pbuf + (sizeof((pbuf)));
  char * enc;
  packet.m_nChannel = 3;
  packet.m_headerType = 0;
  packet.m_packetType = 20;
  packet.m_nTimeStamp = 0;
  packet.m_nInfoField2 = 0;
  packet.m_hasAbsTimestamp = 0;
  packet.m_body = pbuf + 18;
  enc = packet.m_body;
  enc = AMF_EncodeString(enc, pend, &av__checkbw);
  enc = AMF_EncodeNumber(enc, pend, ++r->m_numInvokes);
  *enc++ = AMF_NULL;
  packet.m_nBodySize = enc - packet.m_body;
  return RTMP_SendPacket(r, &packet, 0);
}

c_global static const AVal av__result = { "_result", (sizeof(("_result"))) - 1 };

c_fn static int SendCheckBWResult(RTMP * r, double txn) {
  RTMPPacket packet;
  char pbuf[256];
  char * pend = pbuf + (sizeof((pbuf)));
  char * enc;
  packet.m_nChannel = 3;
  packet.m_headerType = 1;
  packet.m_packetType = 20;
  packet.m_nTimeStamp = 22 * r->m_nBWCheckCounter;
  packet.m_nInfoField2 = 0;
  packet.m_hasAbsTimestamp = 0;
  packet.m_body = pbuf + 18;
  enc = packet.m_body;
  enc = AMF_EncodeString(enc, pend, &av__result);
  enc = AMF_EncodeNumber(enc, pend, txn);
  *enc++ = AMF_NULL;
  enc = AMF_EncodeNumber(enc, pend, (double)r->m_nBWCheckCounter++);
  packet.m_nBodySize = enc - packet.m_body;
  return RTMP_SendPacket(r, &packet, 0);
}

c_global static const AVal av_ping = { "ping", (sizeof(("ping"))) - 1 };

c_global static const AVal av_pong = { "pong", (sizeof(("pong"))) - 1 };

c_fn static int SendPong(RTMP * r, double txn) {
  RTMPPacket packet;
  char pbuf[256];
  char * pend = pbuf + (sizeof((pbuf)));
  char * enc;
  packet.m_nChannel = 3;
  packet.m_headerType = 1;
  packet.m_packetType = 20;
  packet.m_nTimeStamp = 22 * r->m_nBWCheckCounter;
  packet.m_nInfoField2 = 0;
  packet.m_hasAbsTimestamp = 0;
  packet.m_body = pbuf + 18;
  enc = packet.m_body;
  enc = AMF_EncodeString(enc, pend, &av_pong);
  enc = AMF_EncodeNumber(enc, pend, txn);
  *enc++ = AMF_NULL;
  packet.m_nBodySize = enc - packet.m_body;
  return RTMP_SendPacket(r, &packet, 0);
}

c_global static const AVal av_play = { "play", (sizeof(("play"))) - 1 };

c_fn static int SendPlay(RTMP * r) {
  RTMPPacket packet;
  char pbuf[1024];
  char * pend = pbuf + (sizeof((pbuf)));
  char * enc;
  packet.m_nChannel = 8;
  packet.m_headerType = 0;
  packet.m_packetType = 20;
  packet.m_nTimeStamp = 0;
  packet.m_nInfoField2 = r->m_stream_id;
  packet.m_hasAbsTimestamp = 0;
  packet.m_body = pbuf + 18;
  enc = packet.m_body;
  enc = AMF_EncodeString(enc, pend, &av_play);
  enc = AMF_EncodeNumber(enc, pend, ++r->m_numInvokes);
  *enc++ = AMF_NULL;
  RTMP_Log(RTMP_LOGDEBUG, "%s, seekTime=%d, stopTime=%d, sending play: %s", __FUNCTION__, r->Link.seekTime, r->Link.stopTime, r->Link.playpath.av_val);
  enc = AMF_EncodeString(enc, pend, &r->Link.playpath);
  if (!enc)
    return 0;
  if (r->Link.lFlags & 2)
    enc = AMF_EncodeNumber(enc, pend, -__c_flt "1000.0");
  else {
    if (r->Link.seekTime > __c_flt "0.0")
      enc = AMF_EncodeNumber(enc, pend, r->Link.seekTime);
    else
      enc = AMF_EncodeNumber(enc, pend, __c_flt "0.0");
  }
  if (!enc)
    return 0;
  if (r->Link.stopTime) {
    enc = AMF_EncodeNumber(enc, pend, r->Link.stopTime - r->Link.seekTime);
    if (!enc)
      return 0;
  }
  packet.m_nBodySize = enc - packet.m_body;
  return RTMP_SendPacket(r, &packet, 1);
}

c_global static const AVal av_set_playlist = { "set_playlist", (sizeof(("set_playlist"))) - 1 };

c_global static const AVal av_0 = { "0", (sizeof(("0"))) - 1 };

c_fn static int SendPlaylist(RTMP * r) {
  RTMPPacket packet;
  char pbuf[1024];
  char * pend = pbuf + (sizeof((pbuf)));
  char * enc;
  packet.m_nChannel = 8;
  packet.m_headerType = 0;
  packet.m_packetType = 20;
  packet.m_nTimeStamp = 0;
  packet.m_nInfoField2 = r->m_stream_id;
  packet.m_hasAbsTimestamp = 0;
  packet.m_body = pbuf + 18;
  enc = packet.m_body;
  enc = AMF_EncodeString(enc, pend, &av_set_playlist);
  enc = AMF_EncodeNumber(enc, pend, 0);
  *enc++ = AMF_NULL;
  *enc++ = AMF_ECMA_ARRAY;
  *enc++ = 0;
  *enc++ = 0;
  *enc++ = 0;
  *enc++ = AMF_OBJECT;
  enc = AMF_EncodeNamedString(enc, pend, &av_0, &r->Link.playpath);
  if (!enc)
    return 0;
  if (enc + 3 >= pend)
    return 0;
  *enc++ = 0;
  *enc++ = 0;
  *enc++ = AMF_OBJECT_END;
  packet.m_nBodySize = enc - packet.m_body;
  return RTMP_SendPacket(r, &packet, 1);
}

c_fn static int SendSecureTokenResponse(RTMP * r, AVal * resp) {
  RTMPPacket packet;
  char pbuf[1024];
  char * pend = pbuf + (sizeof((pbuf)));
  char * enc;
  packet.m_nChannel = 3;
  packet.m_headerType = 1;
  packet.m_packetType = 20;
  packet.m_nTimeStamp = 0;
  packet.m_nInfoField2 = 0;
  packet.m_hasAbsTimestamp = 0;
  packet.m_body = pbuf + 18;
  enc = packet.m_body;
  enc = AMF_EncodeString(enc, pend, &av_secureTokenResponse);
  enc = AMF_EncodeNumber(enc, pend, __c_flt "0.0");
  *enc++ = AMF_NULL;
  enc = AMF_EncodeString(enc, pend, resp);
  if (!enc)
    return 0;
  packet.m_nBodySize = enc - packet.m_body;
  return RTMP_SendPacket(r, &packet, 0);
}

c_fn int RTMP_SendCtrl(RTMP * r, short nType, unsigned int nObject, unsigned int nTime) {
  RTMPPacket packet;
  char pbuf[256];
  char * pend = pbuf + (sizeof((pbuf)));
  int nSize;
  char * buf;
  RTMP_Log(RTMP_LOGDEBUG, "sending ctrl. type: 0x%04x", (unsigned short)nType);
  packet.m_nChannel = 2;
  packet.m_headerType = 1;
  packet.m_packetType = 4;
  packet.m_nTimeStamp = 0;
  packet.m_nInfoField2 = 0;
  packet.m_hasAbsTimestamp = 0;
  packet.m_body = pbuf + 18;
  switch (nType) {
  case 3:
    nSize = 10;
  break;
  case 26:
    nSize = 3;
  break;
  case 27:
    nSize = 44;
  break;
  default:
    nSize = 6;
  break;
  }
  packet.m_nBodySize = nSize;
  buf = packet.m_body;
  buf = AMF_EncodeInt16(buf, pend, nType);
  if (nType == 27) {
  } else
    if (nType == 26) {
      *buf = nObject & 255;
    } else {
      if (nSize > 2)
        buf = AMF_EncodeInt32(buf, pend, nObject);
      if (nSize > 6)
        buf = AMF_EncodeInt32(buf, pend, nTime);
    }
  return RTMP_SendPacket(r, &packet, 0);
}

c_fn static void AV_erase(RTMP_METHOD * vals, int * num, int i, int freeit) {
  if (freeit)
    free(vals[i].name.av_val);
  (*num).-;
  for (; i < *num; i++) {
    vals[i] = vals[i + 1];
  }
  vals[i].name.av_val = ((void *)0);
  vals[i].name.av_len = 0;
  vals[i].num = 0;
}

c_fn void RTMP_DropRequest(RTMP * r, int i, int freeit) {
  AV_erase(r->m_methodCalls, &r->m_numCalls, i, freeit);
}

c_fn static void AV_queue(RTMP_METHOD * * vals, int * num, AVal * av, int txn) {
  char * tmp;
  if (!(*num & 15))
    *vals = realloc(*vals, (*num + 16) * (sizeof(RTMP_METHOD)));
  tmp = malloc(av->av_len + 1);
  memcpy(tmp, av->av_val, av->av_len);
  tmp[av->av_len] = '\x00';
  (*vals)[*num].num = txn;
  (*vals)[*num].name.av_len = av->av_len;
  (*vals)[(*num)++].name.av_val = tmp;
}

c_fn static void AV_clear(RTMP_METHOD * vals, int num) {
  int i;
  for (i = 0; i < num; i++)
    free(vals[i].name.av_val);
  free(vals);
}

c_global static const AVal av_onBWDone = { "onBWDone", (sizeof(("onBWDone"))) - 1 };

c_global static const AVal av_onFCSubscribe = { "onFCSubscribe", (sizeof(("onFCSubscribe"))) - 1 };

c_global static const AVal av_onFCUnsubscribe = { "onFCUnsubscribe", (sizeof(("onFCUnsubscribe"))) - 1 };

c_global static const AVal av__onbwcheck = { "_onbwcheck", (sizeof(("_onbwcheck"))) - 1 };

c_global static const AVal av__onbwdone = { "_onbwdone", (sizeof(("_onbwdone"))) - 1 };

c_global static const AVal av__error = { "_error", (sizeof(("_error"))) - 1 };

c_global static const AVal av_close = { "close", (sizeof(("close"))) - 1 };

c_global static const AVal av_code = { "code", (sizeof(("code"))) - 1 };

c_global static const AVal av_level = { "level", (sizeof(("level"))) - 1 };

c_global static const AVal av_description = { "description", (sizeof(("description"))) - 1 };

c_global static const AVal av_onStatus = { "onStatus", (sizeof(("onStatus"))) - 1 };

c_global static const AVal av_playlist_ready = { "playlist_ready", (sizeof(("playlist_ready"))) - 1 };

c_global static const AVal av_NetStream_Failed = { "NetStream.Failed", (sizeof(("NetStream.Failed"))) - 1 };

c_global static const AVal av_NetStream_Play_Failed = { "NetStream.Play.Failed", (sizeof(("NetStream.Play.Failed"))) - 1 };

c_global static const AVal av_NetStream_Play_StreamNotFound = { "NetStream.Play.StreamNotFound", (sizeof(("NetStream.Play.StreamNotFound"))) - 1 };

c_global static const AVal av_NetConnection_Connect_InvalidApp = { "NetConnection.Connect.InvalidApp", (sizeof(("NetConnection.Connect.InvalidApp"))) - 1 };

c_global static const AVal av_NetStream_Play_Start = { "NetStream.Play.Start", (sizeof(("NetStream.Play.Start"))) - 1 };

c_global static const AVal av_NetStream_Play_Complete = { "NetStream.Play.Complete", (sizeof(("NetStream.Play.Complete"))) - 1 };

c_global static const AVal av_NetStream_Play_Stop = { "NetStream.Play.Stop", (sizeof(("NetStream.Play.Stop"))) - 1 };

c_global static const AVal av_NetStream_Seek_Notify = { "NetStream.Seek.Notify", (sizeof(("NetStream.Seek.Notify"))) - 1 };

c_global static const AVal av_NetStream_Pause_Notify = { "NetStream.Pause.Notify", (sizeof(("NetStream.Pause.Notify"))) - 1 };

c_global static const AVal av_NetStream_Play_PublishNotify = { "NetStream.Play.PublishNotify", (sizeof(("NetStream.Play.PublishNotify"))) - 1 };

c_global static const AVal av_NetStream_Play_UnpublishNotify = { "NetStream.Play.UnpublishNotify", (sizeof(("NetStream.Play.UnpublishNotify"))) - 1 };

c_global static const AVal av_NetStream_Publish_Start = { "NetStream.Publish.Start", (sizeof(("NetStream.Publish.Start"))) - 1 };

c_global static const AVal av_NetConnection_Connect_Rejected = { "NetConnection.Connect.Rejected", (sizeof(("NetConnection.Connect.Rejected"))) - 1 };

c_fn static int HandleInvoke(RTMP * r, const char * body, unsigned int nBodySize) {
  AMFObject obj;
  AVal method;
  double txn;
  int ret = 0;
  int nRes;
  if (body[0] != 2) {
    RTMP_Log(RTMP_LOGWARNING, "%s, Sanity failed. no string method in invoke packet", __FUNCTION__);
    return 0;
  }
  nRes = AMF_Decode(&obj, body, nBodySize, 0);
  if (nRes < 0) {
    RTMP_Log(RTMP_LOGERROR, "%s, error decoding invoke packet", __FUNCTION__);
    return 0;
  }
  AMF_Dump(&obj);
  AMFProp_GetString(AMF_GetProp(&obj, ((void *)0), 0), &method);
  txn = AMFProp_GetNumber(AMF_GetProp(&obj, ((void *)0), 1));
  RTMP_Log(RTMP_LOGDEBUG, "%s, server invoking <%s>", __FUNCTION__, method.av_val);
  if (((&method)->av_len == (&av__result)->av_len && !memcmp((&method)->av_val, (&av__result)->av_val, (&method)->av_len))) {
    AVal methodInvoked = { 0, 0 };
    int i;
    for (i = 0; i < r->m_numCalls; i++) {
      if (r->m_methodCalls[i].num == (int)txn) {
        methodInvoked = r->m_methodCalls[i].name;
        AV_erase(r->m_methodCalls, &r->m_numCalls, i, 0);
        break;
      }
    }
    if (!methodInvoked.av_val) {
      RTMP_Log(RTMP_LOGDEBUG, "%s, received result id %f without matching request", __FUNCTION__, txn);
      goto leave;
    }
    RTMP_Log(RTMP_LOGDEBUG, "%s, received result for method call <%s>", __FUNCTION__, methodInvoked.av_val);
    if (((&methodInvoked)->av_len == (&av_connect)->av_len && !memcmp((&methodInvoked)->av_val, (&av_connect)->av_val, (&methodInvoked)->av_len))) {
      if (r->Link.token.av_len) {
        AMFObjectProperty p;
        if (RTMP_FindFirstMatchingProperty(&obj, &av_secureToken, &p)) {
          DecodeTEA(&r->Link.token, &p.p_vu.p_aval);
          SendSecureTokenResponse(r, &p.p_vu.p_aval);
        }
      }
      if (r->Link.protocol & 16) {
        SendReleaseStream(r);
        SendFCPublish(r);
      } else {
        RTMP_SendServerBW(r);
        RTMP_SendCtrl(r, 3, 0, 300);
      }
      RTMP_SendCreateStream(r);
      if (!(r->Link.protocol & 16)) {
        if (r->Link.usherToken.av_len)
          SendUsherToken(r, &r->Link.usherToken);
        if (r->Link.subscribepath.av_len)
          SendFCSubscribe(r, &r->Link.subscribepath);
        else
          if (r->Link.lFlags & 2)
            SendFCSubscribe(r, &r->Link.playpath);
      }
    } else
      if (((&methodInvoked)->av_len == (&av_createStream)->av_len && !memcmp((&methodInvoked)->av_val, (&av_createStream)->av_val, (&methodInvoked)->av_len))) {
        r->m_stream_id = (int)AMFProp_GetNumber(AMF_GetProp(&obj, ((void *)0), 3));
        if (r->Link.protocol & 16) {
          SendPublish(r);
        } else {
          if (r->Link.lFlags & 8)
            SendPlaylist(r);
          SendPlay(r);
          RTMP_SendCtrl(r, 3, r->m_stream_id, r->m_nBufferMS);
        }
      } else
        if (((&methodInvoked)->av_len == (&av_play)->av_len && !memcmp((&methodInvoked)->av_val, (&av_play)->av_val, (&methodInvoked)->av_len)) || ((&methodInvoked)->av_len == (&av_publish)->av_len && !memcmp((&methodInvoked)->av_val, (&av_publish)->av_val, (&methodInvoked)->av_len))) {
          r->m_bPlaying = 1;
        }
    free(methodInvoked.av_val);
  } else
    if (((&method)->av_len == (&av_onBWDone)->av_len && !memcmp((&method)->av_val, (&av_onBWDone)->av_val, (&method)->av_len))) {
      if (!r->m_nBWCheckCounter)
        SendCheckBW(r);
    } else
      if (((&method)->av_len == (&av_onFCSubscribe)->av_len && !memcmp((&method)->av_val, (&av_onFCSubscribe)->av_val, (&method)->av_len))) {
      } else
        if (((&method)->av_len == (&av_onFCUnsubscribe)->av_len && !memcmp((&method)->av_val, (&av_onFCUnsubscribe)->av_val, (&method)->av_len))) {
          RTMP_Close(r);
          ret = 1;
        } else
          if (((&method)->av_len == (&av_ping)->av_len && !memcmp((&method)->av_val, (&av_ping)->av_val, (&method)->av_len))) {
            SendPong(r, txn);
          } else
            if (((&method)->av_len == (&av__onbwcheck)->av_len && !memcmp((&method)->av_val, (&av__onbwcheck)->av_val, (&method)->av_len))) {
              SendCheckBWResult(r, txn);
            } else
              if (((&method)->av_len == (&av__onbwdone)->av_len && !memcmp((&method)->av_val, (&av__onbwdone)->av_val, (&method)->av_len))) {
                int i;
                for (i = 0; i < r->m_numCalls; i++)
                  if (((&r->m_methodCalls[i].name)->av_len == (&av__checkbw)->av_len && !memcmp((&r->m_methodCalls[i].name)->av_val, (&av__checkbw)->av_val, (&r->m_methodCalls[i].name)->av_len))) {
                    AV_erase(r->m_methodCalls, &r->m_numCalls, i, 1);
                    break;
                  }
              } else
                if (((&method)->av_len == (&av__error)->av_len && !memcmp((&method)->av_val, (&av__error)->av_val, (&method)->av_len))) {
                  RTMP_Log(RTMP_LOGERROR, "rtmp server sent error");
                } else
                  if (((&method)->av_len == (&av_close)->av_len && !memcmp((&method)->av_val, (&av_close)->av_val, (&method)->av_len))) {
                    RTMP_Log(RTMP_LOGERROR, "rtmp server requested close");
                    RTMP_Close(r);
                  } else
                    if (((&method)->av_len == (&av_onStatus)->av_len && !memcmp((&method)->av_val, (&av_onStatus)->av_val, (&method)->av_len))) {
                      AMFObject obj2;
                      AVal code;
                      AVal level;
                      AMFProp_GetObject(AMF_GetProp(&obj, ((void *)0), 3), &obj2);
                      AMFProp_GetString(AMF_GetProp(&obj2, &av_code, -1), &code);
                      AMFProp_GetString(AMF_GetProp(&obj2, &av_level, -1), &level);
                      RTMP_Log(RTMP_LOGDEBUG, "%s, onStatus: %s", __FUNCTION__, code.av_val);
                      if (((&code)->av_len == (&av_NetStream_Failed)->av_len && !memcmp((&code)->av_val, (&av_NetStream_Failed)->av_val, (&code)->av_len)) || ((&code)->av_len == (&av_NetStream_Play_Failed)->av_len && !memcmp((&code)->av_val, (&av_NetStream_Play_Failed)->av_val, (&code)->av_len)) || ((&code)->av_len == (&av_NetStream_Play_StreamNotFound)->av_len && !memcmp((&code)->av_val, (&av_NetStream_Play_StreamNotFound)->av_val, (&code)->av_len)) || ((&code)->av_len == (&av_NetConnection_Connect_InvalidApp)->av_len && !memcmp((&code)->av_val, (&av_NetConnection_Connect_InvalidApp)->av_val, (&code)->av_len))) {
                        r->m_stream_id = -1;
                        RTMP_Close(r);
                        RTMP_Log(RTMP_LOGERROR, "Closing connection: %s", code.av_val);
                      } else
                        if (((&code)->av_len == (&av_NetStream_Play_Start)->av_len && !memcmp((&code)->av_val, (&av_NetStream_Play_Start)->av_val, (&code)->av_len)) || ((&code)->av_len == (&av_NetStream_Play_PublishNotify)->av_len && !memcmp((&code)->av_val, (&av_NetStream_Play_PublishNotify)->av_val, (&code)->av_len))) {
                          int i;
                          r->m_bPlaying = 1;
                          for (i = 0; i < r->m_numCalls; i++) {
                            if (((&r->m_methodCalls[i].name)->av_len == (&av_play)->av_len && !memcmp((&r->m_methodCalls[i].name)->av_val, (&av_play)->av_val, (&r->m_methodCalls[i].name)->av_len))) {
                              AV_erase(r->m_methodCalls, &r->m_numCalls, i, 1);
                              break;
                            }
                          }
                        } else
                          if (((&code)->av_len == (&av_NetStream_Publish_Start)->av_len && !memcmp((&code)->av_val, (&av_NetStream_Publish_Start)->av_val, (&code)->av_len))) {
                            int i;
                            r->m_bPlaying = 1;
                            for (i = 0; i < r->m_numCalls; i++) {
                              if (((&r->m_methodCalls[i].name)->av_len == (&av_publish)->av_len && !memcmp((&r->m_methodCalls[i].name)->av_val, (&av_publish)->av_val, (&r->m_methodCalls[i].name)->av_len))) {
                                AV_erase(r->m_methodCalls, &r->m_numCalls, i, 1);
                                break;
                              }
                            }
                          } else
                            if (((&code)->av_len == (&av_NetStream_Play_Complete)->av_len && !memcmp((&code)->av_val, (&av_NetStream_Play_Complete)->av_val, (&code)->av_len)) || ((&code)->av_len == (&av_NetStream_Play_Stop)->av_len && !memcmp((&code)->av_val, (&av_NetStream_Play_Stop)->av_val, (&code)->av_len)) || ((&code)->av_len == (&av_NetStream_Play_UnpublishNotify)->av_len && !memcmp((&code)->av_val, (&av_NetStream_Play_UnpublishNotify)->av_val, (&code)->av_len))) {
                              RTMP_Close(r);
                              ret = 1;
                            } else
                              if (((&code)->av_len == (&av_NetStream_Seek_Notify)->av_len && !memcmp((&code)->av_val, (&av_NetStream_Seek_Notify)->av_val, (&code)->av_len))) {
                                r->m_read.flags &= ~32;
                              } else
                                if (((&code)->av_len == (&av_NetStream_Pause_Notify)->av_len && !memcmp((&code)->av_val, (&av_NetStream_Pause_Notify)->av_val, (&code)->av_len))) {
                                  if (r->m_pausing == 1 || r->m_pausing == 2) {
                                    RTMP_SendPause(r, 0, r->m_pauseStamp);
                                    r->m_pausing = 3;
                                  }
                                }
                    } else
                      if (((&method)->av_len == (&av_playlist_ready)->av_len && !memcmp((&method)->av_val, (&av_playlist_ready)->av_val, (&method)->av_len))) {
                        int i;
                        for (i = 0; i < r->m_numCalls; i++) {
                          if (((&r->m_methodCalls[i].name)->av_len == (&av_set_playlist)->av_len && !memcmp((&r->m_methodCalls[i].name)->av_val, (&av_set_playlist)->av_val, (&r->m_methodCalls[i].name)->av_len))) {
                            AV_erase(r->m_methodCalls, &r->m_numCalls, i, 1);
                            break;
                          }
                        }
                      } else {
                      }
  leave:
  AMF_Reset(&obj);
  return ret;
}

c_fn int RTMP_FindFirstMatchingProperty(AMFObject * obj, const AVal * name, AMFObjectProperty * p) {
  int n;
  for (n = 0; n < obj->o_num; n++) {
    AMFObjectProperty * prop = AMF_GetProp(obj, ((void *)0), n);
    if (((&prop->p_name)->av_len == (name)->av_len && !memcmp((&prop->p_name)->av_val, (name)->av_val, (&prop->p_name)->av_len))) {
      memcpy(p, prop, (sizeof((*prop))));
      return 1;
    }
    if (prop->p_type == AMF_OBJECT || prop->p_type == AMF_ECMA_ARRAY) {
      if (RTMP_FindFirstMatchingProperty(&prop->p_vu.p_object, name, p))
        return 1;
    }
  }
  return 0;
}

c_fn int RTMP_FindPrefixProperty(AMFObject * obj, const AVal * name, AMFObjectProperty * p) {
  int n;
  for (n = 0; n < obj->o_num; n++) {
    AMFObjectProperty * prop = AMF_GetProp(obj, ((void *)0), n);
    if (prop->p_name.av_len > name->av_len && !memcmp(prop->p_name.av_val, name->av_val, name->av_len)) {
      memcpy(p, prop, (sizeof((*prop))));
      return 1;
    }
    if (prop->p_type == AMF_OBJECT) {
      if (RTMP_FindPrefixProperty(&prop->p_vu.p_object, name, p))
        return 1;
    }
  }
  return 0;
}

c_fn static int DumpMetaData(AMFObject * obj) {
  AMFObjectProperty * prop;
  int n;
  int len;
  for (n = 0; n < obj->o_num; n++) {
    char str[256] = "";
    prop = AMF_GetProp(obj, ((void *)0), n);
    switch (prop->p_type) {
    case AMF_OBJECT:
    case AMF_ECMA_ARRAY:
    case AMF_STRICT_ARRAY:
      if (prop->p_name.av_len)
        RTMP_Log(RTMP_LOGINFO, "%.*s:", prop->p_name.av_len, prop->p_name.av_val);
    DumpMetaData(&prop->p_vu.p_object);
    break;
    case AMF_NUMBER:
      snprintf(str, 255, "%.2f", prop->p_vu.p_number);
    break;
    case AMF_BOOLEAN:
      snprintf(str, 255, "%s", prop->p_vu.p_number != __c_flt "0.0" ? "TRUE" : "FALSE");
    break;
    case AMF_STRING:
      len = snprintf(str, 255, "%.*s", prop->p_vu.p_aval.av_len, prop->p_vu.p_aval.av_val);
    if (len >= 1 && str[len - 1] == '\x0a')
      str[len - 1] = '\x00';
    break;
    case AMF_DATE:
      snprintf(str, 255, "timestamp:%.2f", prop->p_vu.p_number);
    break;
    default:
      snprintf(str, 255, "INVALID TYPE 0x%02x", (unsigned char)prop->p_type);
    }
    if (str[0] && prop->p_name.av_len) {
      RTMP_Log(RTMP_LOGINFO, "  %-22.*s%s", prop->p_name.av_len, prop->p_name.av_val, str);
    }
  }
  return 0;
}

c_global static const AVal av_onMetaData = { "onMetaData", (sizeof(("onMetaData"))) - 1 };

c_global static const AVal av_duration = { "duration", (sizeof(("duration"))) - 1 };

c_global static const AVal av_video = { "video", (sizeof(("video"))) - 1 };

c_global static const AVal av_audio = { "audio", (sizeof(("audio"))) - 1 };

c_fn static int HandleMetadata(RTMP * r, char * body, unsigned int len) {
  AMFObject obj;
  AVal metastring;
  int ret = 0;
  int nRes = AMF_Decode(&obj, body, len, 0);
  if (nRes < 0) {
    RTMP_Log(RTMP_LOGERROR, "%s, error decoding meta data packet", __FUNCTION__);
    return 0;
  }
  AMF_Dump(&obj);
  AMFProp_GetString(AMF_GetProp(&obj, ((void *)0), 0), &metastring);
  if (((&metastring)->av_len == (&av_onMetaData)->av_len && !memcmp((&metastring)->av_val, (&av_onMetaData)->av_val, (&metastring)->av_len))) {
    AMFObjectProperty prop;
    RTMP_Log(RTMP_LOGINFO, "Metadata:");
    DumpMetaData(&obj);
    if (RTMP_FindFirstMatchingProperty(&obj, &av_duration, &prop)) {
      r->m_fDuration = prop.p_vu.p_number;
    }
    if (RTMP_FindPrefixProperty(&obj, &av_video, &prop))
      r->m_read.dataType |= 1;
    if (RTMP_FindPrefixProperty(&obj, &av_audio, &prop))
      r->m_read.dataType |= 4;
    ret = 1;
  }
  AMF_Reset(&obj);
  return ret;
}

c_fn static void HandleChangeChunkSize(RTMP * r, const RTMPPacket * packet) {
  if (packet->m_nBodySize >= 4) {
    r->m_inChunkSize = AMF_DecodeInt32(packet->m_body);
    RTMP_Log(RTMP_LOGDEBUG, "%s, received: chunk size change to %d", __FUNCTION__, r->m_inChunkSize);
  }
}

c_fn static void HandleAudio(RTMP * r, const RTMPPacket * packet) {
}

c_fn static void HandleVideo(RTMP * r, const RTMPPacket * packet) {
}

c_fn static void HandleCtrl(RTMP * r, const RTMPPacket * packet) {
  short nType = -1;
  unsigned int tmp;
  if (packet->m_body && packet->m_nBodySize >= 2)
    nType = AMF_DecodeInt16(packet->m_body);
  RTMP_Log(RTMP_LOGDEBUG, "%s, received ctrl. type: %d, len: %d", __FUNCTION__, nType, packet->m_nBodySize);
  if (packet->m_nBodySize >= 6) {
    switch (nType) {
    case 0:
      tmp = AMF_DecodeInt32(packet->m_body + 2);
    RTMP_Log(RTMP_LOGDEBUG, "%s, Stream Begin %d", __FUNCTION__, tmp);
    break;
    case 1:
      tmp = AMF_DecodeInt32(packet->m_body + 2);
    RTMP_Log(RTMP_LOGDEBUG, "%s, Stream EOF %d", __FUNCTION__, tmp);
    if (r->m_pausing == 1)
      r->m_pausing = 2;
    break;
    case 2:
      tmp = AMF_DecodeInt32(packet->m_body + 2);
    RTMP_Log(RTMP_LOGDEBUG, "%s, Stream Dry %d", __FUNCTION__, tmp);
    break;
    case 4:
      tmp = AMF_DecodeInt32(packet->m_body + 2);
    RTMP_Log(RTMP_LOGDEBUG, "%s, Stream IsRecorded %d", __FUNCTION__, tmp);
    break;
    case 6:
      tmp = AMF_DecodeInt32(packet->m_body + 2);
    RTMP_Log(RTMP_LOGDEBUG, "%s, Ping %d", __FUNCTION__, tmp);
    RTMP_SendCtrl(r, 7, tmp, 0);
    break;
    case 31:
      tmp = AMF_DecodeInt32(packet->m_body + 2);
    RTMP_Log(RTMP_LOGDEBUG, "%s, Stream BufferEmpty %d", __FUNCTION__, tmp);
    if (!(r->Link.lFlags & 16))
      break;
    if (!r->m_pausing) {
      r->m_pauseStamp = r->m_mediaChannel < r->m_channelsAllocatedIn ? r->m_channelTimestamp[r->m_mediaChannel] : 0;
      RTMP_SendPause(r, 1, r->m_pauseStamp);
      r->m_pausing = 1;
    } else
      if (r->m_pausing == 2) {
        RTMP_SendPause(r, 0, r->m_pauseStamp);
        r->m_pausing = 3;
      }
    break;
    case 32:
      tmp = AMF_DecodeInt32(packet->m_body + 2);
    RTMP_Log(RTMP_LOGDEBUG, "%s, Stream BufferReady %d", __FUNCTION__, tmp);
    break;
    default:
      tmp = AMF_DecodeInt32(packet->m_body + 2);
    RTMP_Log(RTMP_LOGDEBUG, "%s, Stream xx %d", __FUNCTION__, tmp);
    break;
    }
  }
  if (nType == 26) {
    RTMP_Log(RTMP_LOGDEBUG, "%s, SWFVerification ping received: ", __FUNCTION__);
    if (packet->m_nBodySize > 2 && packet->m_body[2] > 1) {
      RTMP_Log(RTMP_LOGERROR, "%s: SWFVerification Type %d request not supported! Patches welcome...", __FUNCTION__, packet->m_body[2]);
    }
    RTMP_Log(RTMP_LOGERROR, "%s: Ignoring SWFVerification request, no CRYPTO support!", __FUNCTION__);
  }
}

c_fn static void HandleServerBW(RTMP * r, const RTMPPacket * packet) {
  r->m_nServerBW = AMF_DecodeInt32(packet->m_body);
  RTMP_Log(RTMP_LOGDEBUG, "%s: server BW = %d", __FUNCTION__, r->m_nServerBW);
}

c_fn static void HandleClientBW(RTMP * r, const RTMPPacket * packet) {
  r->m_nClientBW = AMF_DecodeInt32(packet->m_body);
  if (packet->m_nBodySize > 4)
    r->m_nClientBW2 = packet->m_body[4];
  else
    r->m_nClientBW2 = -1;
  RTMP_Log(RTMP_LOGDEBUG, "%s: client BW = %d %d", __FUNCTION__, r->m_nClientBW, r->m_nClientBW2);
}

c_fn static int DecodeInt32LE(const char * data) {
  unsigned char * c = (unsigned char *)data;
  unsigned int val;
  val = (c[3] << 24) | (c[2] << 16) | (c[1] << 8) | c[0];
  return val;
}

c_fn static int EncodeInt32LE(char * output, int nVal) {
  output[0] = nVal;
  nVal >>= 8;
  output[1] = nVal;
  nVal >>= 8;
  output[2] = nVal;
  nVal >>= 8;
  output[3] = nVal;
  return 4;
}

c_fn int RTMP_ReadPacket(RTMP * r, RTMPPacket * packet) {
  uint8_t hbuf[18] = { 0 };
  char * header = (char *)hbuf;
  int nSize;
  int hSize;
  int nToRead;
  int nChunk;
  int extendedTimestamp;
  RTMP_Log(RTMP_LOGDEBUG2, "%s: fd=%d", __FUNCTION__, r->m_sb.sb_socket);
  if (ReadN(r, (char *)hbuf, 1) == 0) {
    RTMP_Log(RTMP_LOGERROR, "%s, failed to read RTMP packet header", __FUNCTION__);
    return 0;
  }
  packet->m_headerType = (hbuf[0] & 192) >> 6;
  packet->m_nChannel = (hbuf[0] & 63);
  header++;
  if (packet->m_nChannel == 0) {
    if (ReadN(r, (char *)&hbuf[1], 1) != 1) {
      RTMP_Log(RTMP_LOGERROR, "%s, failed to read RTMP packet header 2nd byte", __FUNCTION__);
      return 0;
    }
    packet->m_nChannel = hbuf[1];
    packet->m_nChannel += 64;
    header++;
  } else
    if (packet->m_nChannel == 1) {
      int tmp;
      if (ReadN(r, (char *)&hbuf[1], 2) != 2) {
        RTMP_Log(RTMP_LOGERROR, "%s, failed to read RTMP packet header 3nd byte", __FUNCTION__);
        return 0;
      }
      tmp = (hbuf[2] << 8) + hbuf[1];
      packet->m_nChannel = tmp + 64;
      RTMP_Log(RTMP_LOGDEBUG, "%s, m_nChannel: %0x", __FUNCTION__, packet->m_nChannel);
      header += 2;
    }
  nSize = packetSize[packet->m_headerType];
  if (packet->m_nChannel >= r->m_channelsAllocatedIn) {
    int n = packet->m_nChannel + 10;
    int * timestamp = realloc(r->m_channelTimestamp, (sizeof(int)) * n);
    RTMPPacket * * packets = realloc(r->m_vecChannelsIn, (sizeof(RTMPPacket *)) * n);
    if (!timestamp)
      free(r->m_channelTimestamp);
    if (!packets)
      free(r->m_vecChannelsIn);
    r->m_channelTimestamp = timestamp;
    r->m_vecChannelsIn = packets;
    if (!timestamp || !packets) {
      r->m_channelsAllocatedIn = 0;
      return 0;
    }
    memset(r->m_channelTimestamp + r->m_channelsAllocatedIn, 0, (sizeof(int)) * (n - r->m_channelsAllocatedIn));
    memset(r->m_vecChannelsIn + r->m_channelsAllocatedIn, 0, (sizeof(RTMPPacket *)) * (n - r->m_channelsAllocatedIn));
    r->m_channelsAllocatedIn = n;
  }
  if (nSize == 12)
    packet->m_hasAbsTimestamp = 1;
  else
    if (nSize < 12) {
      if (r->m_vecChannelsIn[packet->m_nChannel])
        memcpy(packet, r->m_vecChannelsIn[packet->m_nChannel], (sizeof(RTMPPacket)));
    }
  nSize.-;
  if (nSize > 0 && ReadN(r, header, nSize) != nSize) {
    RTMP_Log(RTMP_LOGERROR, "%s, failed to read RTMP packet header. type: %x", __FUNCTION__, (unsigned int)hbuf[0]);
    return 0;
  }
  hSize = nSize + (header - (char *)hbuf);
  if (nSize >= 3) {
    packet->m_nTimeStamp = AMF_DecodeInt24(header);
    if (nSize >= 6) {
      packet->m_nBodySize = AMF_DecodeInt24(header + 3);
      packet->m_nBytesRead = 0;
      RTMPPacket_Free(packet);
      if (r->m_vecChannelsIn[packet->m_nChannel])
        r->m_vecChannelsIn[packet->m_nChannel]->m_body = ((void *)0);
      if (nSize > 6) {
        packet->m_packetType = header[6];
        if (nSize == 11)
          packet->m_nInfoField2 = DecodeInt32LE(header + 7);
      }
    }
  }
  extendedTimestamp = packet->m_nTimeStamp == 16777215;
  if (extendedTimestamp) {
    if (ReadN(r, header + nSize, 4) != 4) {
      RTMP_Log(RTMP_LOGERROR, "%s, failed to read extended timestamp", __FUNCTION__);
      return 0;
    }
    packet->m_nTimeStamp = AMF_DecodeInt32(header + nSize);
    hSize += 4;
  }
  RTMP_LogHexString(RTMP_LOGDEBUG2, (uint8_t *)hbuf, hSize);
  if (packet->m_nBodySize > 0 && packet->m_body == ((void *)0)) {
    if (!RTMPPacket_Alloc(packet, packet->m_nBodySize)) {
      RTMP_Log(RTMP_LOGDEBUG, "%s, failed to allocate packet", __FUNCTION__);
      return 0;
    }
    packet->m_headerType = (hbuf[0] & 192) >> 6;
  }
  nToRead = packet->m_nBodySize - packet->m_nBytesRead;
  nChunk = r->m_inChunkSize;
  if (nToRead < nChunk)
    nChunk = nToRead;
  if (packet->m_chunk) {
    packet->m_chunk->c_headerSize = hSize;
    memcpy(packet->m_chunk->c_header, hbuf, hSize);
    packet->m_chunk->c_chunk = packet->m_body + packet->m_nBytesRead;
    packet->m_chunk->c_chunkSize = nChunk;
  }
  if (ReadN(r, packet->m_body + packet->m_nBytesRead, nChunk) != nChunk) {
    RTMP_Log(RTMP_LOGERROR, "%s, failed to read RTMP packet body. len: %u", __FUNCTION__, packet->m_nBodySize);
    return 0;
  }
  RTMP_LogHexString(RTMP_LOGDEBUG2, (uint8_t *)packet->m_body + packet->m_nBytesRead, nChunk);
  packet->m_nBytesRead += nChunk;
  if (!r->m_vecChannelsIn[packet->m_nChannel])
    r->m_vecChannelsIn[packet->m_nChannel] = malloc((sizeof(RTMPPacket)));
  memcpy(r->m_vecChannelsIn[packet->m_nChannel], packet, (sizeof(RTMPPacket)));
  if (extendedTimestamp) {
    r->m_vecChannelsIn[packet->m_nChannel]->m_nTimeStamp = 16777215;
  }
  if ((packet)->m_nBytesRead == (packet)->m_nBodySize) {
    if (!packet->m_hasAbsTimestamp)
      packet->m_nTimeStamp += r->m_channelTimestamp[packet->m_nChannel];
    r->m_channelTimestamp[packet->m_nChannel] = packet->m_nTimeStamp;
    r->m_vecChannelsIn[packet->m_nChannel]->m_body = ((void *)0);
    r->m_vecChannelsIn[packet->m_nChannel]->m_nBytesRead = 0;
    r->m_vecChannelsIn[packet->m_nChannel]->m_hasAbsTimestamp = 0;
  } else {
    packet->m_body = ((void *)0);
  }
  return 1;
}

c_fn static int HandShake(RTMP * r, int FP9HandShake) {
  int i;
  uint32_t uptime;
  uint32_t suptime;
  int bMatch;
  char type;
  char clientbuf[1537];
  char * clientsig = clientbuf + 1;
  char serversig[1536];
  clientbuf[0] = 3;
  uptime = __bswap_32(RTMP_GetTime());
  memcpy(clientsig, &uptime, 4);
  memset(&clientsig[4], 0, 4);
  for (i = 8; i < 1536; i++)
    clientsig[i] = (char)(rand() % 256);
  if (!WriteN(r, clientbuf, 1536 + 1))
    return 0;
  if (ReadN(r, &type, 1) != 1)
    return 0;
  RTMP_Log(RTMP_LOGDEBUG, "%s: Type Answer   : %02X", __FUNCTION__, type);
  if (type != clientbuf[0])
    RTMP_Log(RTMP_LOGWARNING, "%s: Type mismatch: client sent %d, server answered %d", __FUNCTION__, clientbuf[0], type);
  if (ReadN(r, serversig, 1536) != 1536)
    return 0;
  memcpy(&suptime, serversig, 4);
  suptime = __bswap_32(suptime);
  RTMP_Log(RTMP_LOGDEBUG, "%s: Server Uptime : %d", __FUNCTION__, suptime);
  RTMP_Log(RTMP_LOGDEBUG, "%s: FMS Version   : %d.%d.%d.%d", __FUNCTION__, serversig[4], serversig[5], serversig[6], serversig[7]);
  if (!WriteN(r, serversig, 1536))
    return 0;
  if (ReadN(r, serversig, 1536) != 1536)
    return 0;
  bMatch = (memcmp(serversig, clientsig, 1536) == 0);
  if (!bMatch) {
    RTMP_Log(RTMP_LOGWARNING, "%s, client signature does not match!", __FUNCTION__);
  }
  return 1;
}

c_fn static int SHandShake(RTMP * r) {
  int i;
  char serverbuf[1537];
  char * serversig = serverbuf + 1;
  char clientsig[1536];
  uint32_t uptime;
  int bMatch;
  if (ReadN(r, serverbuf, 1) != 1)
    return 0;
  RTMP_Log(RTMP_LOGDEBUG, "%s: Type Request  : %02X", __FUNCTION__, serverbuf[0]);
  if (serverbuf[0] != 3) {
    RTMP_Log(RTMP_LOGERROR, "%s: Type unknown: client sent %02X", __FUNCTION__, serverbuf[0]);
    return 0;
  }
  uptime = __bswap_32(RTMP_GetTime());
  memcpy(serversig, &uptime, 4);
  memset(&serversig[4], 0, 4);
  for (i = 8; i < 1536; i++)
    serversig[i] = (char)(rand() % 256);
  if (!WriteN(r, serverbuf, 1536 + 1))
    return 0;
  if (ReadN(r, clientsig, 1536) != 1536)
    return 0;
  memcpy(&uptime, clientsig, 4);
  uptime = __bswap_32(uptime);
  RTMP_Log(RTMP_LOGDEBUG, "%s: Client Uptime : %d", __FUNCTION__, uptime);
  RTMP_Log(RTMP_LOGDEBUG, "%s: Player Version: %d.%d.%d.%d", __FUNCTION__, clientsig[4], clientsig[5], clientsig[6], clientsig[7]);
  if (!WriteN(r, clientsig, 1536))
    return 0;
  if (ReadN(r, clientsig, 1536) != 1536)
    return 0;
  bMatch = (memcmp(serversig, clientsig, 1536) == 0);
  if (!bMatch) {
    RTMP_Log(RTMP_LOGWARNING, "%s, client signature does not match!", __FUNCTION__);
  }
  return 1;
}

c_fn int RTMP_SendChunk(RTMP * r, RTMPChunk * chunk) {
  int wrote;
  char hbuf[18];
  RTMP_Log(RTMP_LOGDEBUG2, "%s: fd=%d, size=%d", __FUNCTION__, r->m_sb.sb_socket, chunk->c_chunkSize);
  RTMP_LogHexString(RTMP_LOGDEBUG2, (uint8_t *)chunk->c_header, chunk->c_headerSize);
  if (chunk->c_chunkSize) {
    char * ptr = chunk->c_chunk - chunk->c_headerSize;
    RTMP_LogHexString(RTMP_LOGDEBUG2, (uint8_t *)chunk->c_chunk, chunk->c_chunkSize);
    memcpy(hbuf, ptr, chunk->c_headerSize);
    memcpy(ptr, chunk->c_header, chunk->c_headerSize);
    wrote = WriteN(r, ptr, chunk->c_headerSize + chunk->c_chunkSize);
    memcpy(ptr, hbuf, chunk->c_headerSize);
  } else
    wrote = WriteN(r, chunk->c_header, chunk->c_headerSize);
  return wrote;
}

c_fn int RTMP_SendPacket(RTMP * r, RTMPPacket * packet, int queue) {
  const RTMPPacket * prevPacket;
  uint32_t last = 0;
  int nSize;
  int hSize;
  int cSize;
  char * header;
  char * hptr;
  char * hend;
  char hbuf[18];
  char c;
  uint32_t t;
  char * buffer;
  char * tbuf = ((void *)0);
  char * toff = ((void *)0);
  int nChunkSize;
  int tlen;
  if (packet->m_nChannel >= r->m_channelsAllocatedOut) {
    int n = packet->m_nChannel + 10;
    RTMPPacket * * packets = realloc(r->m_vecChannelsOut, (sizeof(RTMPPacket *)) * n);
    if (!packets) {
      free(r->m_vecChannelsOut);
      r->m_vecChannelsOut = ((void *)0);
      r->m_channelsAllocatedOut = 0;
      return 0;
    }
    r->m_vecChannelsOut = packets;
    memset(r->m_vecChannelsOut + r->m_channelsAllocatedOut, 0, (sizeof(RTMPPacket *)) * (n - r->m_channelsAllocatedOut));
    r->m_channelsAllocatedOut = n;
  }
  prevPacket = r->m_vecChannelsOut[packet->m_nChannel];
  if (prevPacket && packet->m_headerType != 0) {
    if (prevPacket->m_nBodySize == packet->m_nBodySize && prevPacket->m_packetType == packet->m_packetType && packet->m_headerType == 1)
      packet->m_headerType = 2;
    if (prevPacket->m_nTimeStamp == packet->m_nTimeStamp && packet->m_headerType == 2)
      packet->m_headerType = 3;
    last = prevPacket->m_nTimeStamp;
  }
  if (packet->m_headerType > 3) {
    RTMP_Log(RTMP_LOGERROR, "sanity failed!! trying to send header of type: 0x%02x.", (unsigned char)packet->m_headerType);
    return 0;
  }
  nSize = packetSize[packet->m_headerType];
  hSize = nSize;
  cSize = 0;
  t = packet->m_nTimeStamp - last;
  if (packet->m_body) {
    header = packet->m_body - nSize;
    hend = packet->m_body;
  } else {
    header = hbuf + 6;
    hend = hbuf + (sizeof((hbuf)));
  }
  if (packet->m_nChannel > 319)
    cSize = 2;
  else
    if (packet->m_nChannel > 63)
      cSize = 1;
  if (cSize) {
    header -= cSize;
    hSize += cSize;
  }
  if (t >= 16777215) {
    header -= 4;
    hSize += 4;
    RTMP_Log(RTMP_LOGWARNING, "Larger timestamp than 24-bit: 0x%x", t);
  }
  hptr = header;
  c = packet->m_headerType << 6;
  switch (cSize) {
  case 0:
    c |= packet->m_nChannel;
  break;
  case 1:
    break;
  case 2:
    c |= 1;
  break;
  }
  *hptr++ = c;
  if (cSize) {
    int tmp = packet->m_nChannel - 64;
    *hptr++ = tmp & 255;
    if (cSize == 2)
      *hptr++ = tmp >> 8;
  }
  if (nSize > 1) {
    hptr = AMF_EncodeInt24(hptr, hend, t > 16777215 ? 16777215 : t);
  }
  if (nSize > 4) {
    hptr = AMF_EncodeInt24(hptr, hend, packet->m_nBodySize);
    *hptr++ = packet->m_packetType;
  }
  if (nSize > 8)
    hptr += EncodeInt32LE(hptr, packet->m_nInfoField2);
  if (t >= 16777215)
    hptr = AMF_EncodeInt32(hptr, hend, t);
  nSize = packet->m_nBodySize;
  buffer = packet->m_body;
  nChunkSize = r->m_outChunkSize;
  RTMP_Log(RTMP_LOGDEBUG2, "%s: fd=%d, size=%d", __FUNCTION__, r->m_sb.sb_socket, nSize);
  if (r->Link.protocol & 1) {
    int chunks = (nSize + nChunkSize - 1) / nChunkSize;
    if (chunks > 1) {
      tlen = chunks * (cSize + 1) + nSize + hSize;
      tbuf = malloc(tlen);
      if (!tbuf)
        return 0;
      toff = tbuf;
    }
  }
  while (nSize + hSize) {
    int wrote;
    if (nSize < nChunkSize)
      nChunkSize = nSize;
    RTMP_LogHexString(RTMP_LOGDEBUG2, (uint8_t *)header, hSize);
    RTMP_LogHexString(RTMP_LOGDEBUG2, (uint8_t *)buffer, nChunkSize);
    if (tbuf) {
      memcpy(toff, header, nChunkSize + hSize);
      toff += nChunkSize + hSize;
    } else {
      wrote = WriteN(r, header, nChunkSize + hSize);
      if (!wrote)
        return 0;
    }
    nSize -= nChunkSize;
    buffer += nChunkSize;
    hSize = 0;
    if (nSize > 0) {
      header = buffer - 1;
      hSize = 1;
      if (cSize) {
        header -= cSize;
        hSize += cSize;
      }
      if (t >= 16777215) {
        header -= 4;
        hSize += 4;
      }
      *header = (192 | c);
      if (cSize) {
        int tmp = packet->m_nChannel - 64;
        header[1] = tmp & 255;
        if (cSize == 2)
          header[2] = tmp >> 8;
      }
      if (t >= 16777215) {
        char * extendedTimestamp = header + 1 + cSize;
        AMF_EncodeInt32(extendedTimestamp, extendedTimestamp + 4, t);
      }
    }
  }
  if (tbuf) {
    int wrote = WriteN(r, tbuf, toff - tbuf);
    free(tbuf);
    tbuf = ((void *)0);
    if (!wrote)
      return 0;
  }
  if (packet->m_packetType == 20) {
    AVal method;
    char * ptr;
    ptr = packet->m_body + 1;
    AMF_DecodeString(ptr, &method);
    RTMP_Log(RTMP_LOGDEBUG, "Invoking %s", method.av_val);
    if (queue) {
      int txn;
      ptr += 3 + method.av_len;
      txn = (int)AMF_DecodeNumber(ptr);
      AV_queue(&r->m_methodCalls, &r->m_numCalls, &method, txn);
    }
  }
  if (!r->m_vecChannelsOut[packet->m_nChannel])
    r->m_vecChannelsOut[packet->m_nChannel] = malloc((sizeof(RTMPPacket)));
  memcpy(r->m_vecChannelsOut[packet->m_nChannel], packet, (sizeof(RTMPPacket)));
  return 1;
}

c_fn int RTMP_Serve(RTMP * r) {
  return SHandShake(r);
}

c_fn void RTMP_Close(RTMP * r) {
  CloseInternal(r, 0);
}

c_fn static void CloseInternal(RTMP * r, int reconnect) {
  int i;
  if (RTMP_IsConnected(r)) {
    if (r->m_stream_id > 0) {
      i = r->m_stream_id;
      r->m_stream_id = 0;
      if ((r->Link.protocol & 16))
        SendFCUnpublish(r);
      SendDeleteStream(r, i);
    }
    if (r->m_clientID.av_val) {
      HTTP_Post(r, RTMPT_CLOSE, "", 1);
      free(r->m_clientID.av_val);
      r->m_clientID.av_val = ((void *)0);
      r->m_clientID.av_len = 0;
    }
    RTMPSockBuf_Close(&r->m_sb);
  }
  r->m_stream_id = -1;
  r->m_sb.sb_socket = -1;
  r->m_nBWCheckCounter = 0;
  r->m_nBytesIn = 0;
  r->m_nBytesInSent = 0;
  if (r->m_read.flags & 1) {
    free(r->m_read.buf);
    r->m_read.buf = ((void *)0);
  }
  r->m_read.dataType = 0;
  r->m_read.flags = 0;
  r->m_read.status = 0;
  r->m_read.nResumeTS = 0;
  r->m_read.nIgnoredFrameCounter = 0;
  r->m_read.nIgnoredFlvFrameCounter = 0;
  r->m_write.m_nBytesRead = 0;
  RTMPPacket_Free(&r->m_write);
  for (i = 0; i < r->m_channelsAllocatedIn; i++) {
    if (r->m_vecChannelsIn[i]) {
      RTMPPacket_Free(r->m_vecChannelsIn[i]);
      free(r->m_vecChannelsIn[i]);
      r->m_vecChannelsIn[i] = ((void *)0);
    }
  }
  free(r->m_vecChannelsIn);
  r->m_vecChannelsIn = ((void *)0);
  free(r->m_channelTimestamp);
  r->m_channelTimestamp = ((void *)0);
  r->m_channelsAllocatedIn = 0;
  for (i = 0; i < r->m_channelsAllocatedOut; i++) {
    if (r->m_vecChannelsOut[i]) {
      free(r->m_vecChannelsOut[i]);
      r->m_vecChannelsOut[i] = ((void *)0);
    }
  }
  free(r->m_vecChannelsOut);
  r->m_vecChannelsOut = ((void *)0);
  r->m_channelsAllocatedOut = 0;
  AV_clear(r->m_methodCalls, r->m_numCalls);
  r->m_methodCalls = ((void *)0);
  r->m_numCalls = 0;
  r->m_numInvokes = 0;
  r->m_bPlaying = 0;
  r->m_sb.sb_size = 0;
  r->m_msgCounter = 0;
  r->m_resplen = 0;
  r->m_unackd = 0;
  if (r->Link.lFlags & 32 && !reconnect) {
    free(r->Link.tcUrl.av_val);
    r->Link.tcUrl.av_val = ((void *)0);
    r->Link.lFlags ^= 32;
  }
  if (r->Link.lFlags & 64 && !reconnect) {
    free(r->Link.app.av_val);
    r->Link.app.av_val = ((void *)0);
    r->Link.lFlags ^= 64;
  }
  if (!reconnect) {
    free(r->Link.playpath0.av_val);
    r->Link.playpath0.av_val = ((void *)0);
  }
}

c_fn int RTMPSockBuf_Fill(RTMPSockBuf * sb) {
  int nBytes;
  if (!sb->sb_size)
    sb->sb_start = sb->sb_buf;
  while (1) {
    nBytes = (sizeof((sb->sb_buf))) - 1 - sb->sb_size - (sb->sb_start - sb->sb_buf);
    {
      nBytes = recv(sb->sb_socket, sb->sb_start + sb->sb_size, nBytes, 0);
    }
    if (nBytes != -1) {
      sb->sb_size += nBytes;
    } else {
      int sockerr = (*__errno_location());
      RTMP_Log(RTMP_LOGDEBUG, "%s, recv returned %d. GetSockError(): %d (%s)", __FUNCTION__, nBytes, sockerr, strerror(sockerr));
      if (sockerr == 4 && !RTMP_ctrlC)
        continue;
      if (sockerr == 11 || sockerr == 11) {
        sb->sb_timedout = 1;
        nBytes = 0;
      }
    }
    break;
  }
  return nBytes;
}

c_fn int RTMPSockBuf_Send(RTMPSockBuf * sb, const char * buf, int len) {
  int rc;
  {
    rc = send(sb->sb_socket, buf, len, 0);
  }
  return rc;
}

c_fn int RTMPSockBuf_Close(RTMPSockBuf * sb) {
  if (sb->sb_socket != -1)
    return close(sb->sb_socket);
  return 0;
}

c_fn static void DecodeTEA(AVal * key, AVal * text) {
  uint32_t * v;
  uint32_t k[4] = { 0 };
  uint32_t u;
  uint32_t z;
  uint32_t y;
  uint32_t sum = 0;
  uint32_t e;
  uint32_t DELTA = 2654435769U;
  int32_t p;
  int32_t q;
  int i;
  int n;
  unsigned char * ptr;
  unsigned char * out;
  if (text->av_len < 8)
    return;
  ptr = (unsigned char *)key->av_val;
  u = 0;
  n = 0;
  v = k;
  p = key->av_len > 16 ? 16 : key->av_len;
  for (i = 0; i < p; i++) {
    u |= (uint32_t)ptr[i] << (n * 8);
    if (n == 3) {
      *v++ = u;
      u = 0;
      n = 0;
    } else {
      n++;
    }
  }
  if (u)
    *v = u;
  n = text->av_len / 8;
  out = malloc((size_t)n * 8);
  if (!out)
    return;
  ptr = (unsigned char *)text->av_val;
  v = (uint32_t *)out;
  for (i = 0; i < n; i++) {
    u = (uint32_t)(((((ptr[0]) & 64) ? ((ptr[0]) & 15) + 9 : ((ptr[0]) & 15)) << 4) + (((ptr[1]) & 64) ? ((ptr[1]) & 15) + 9 : ((ptr[1]) & 15)));
    u |= (uint32_t)(((((ptr[2]) & 64) ? ((ptr[2]) & 15) + 9 : ((ptr[2]) & 15)) << 4) + (((ptr[3]) & 64) ? ((ptr[3]) & 15) + 9 : ((ptr[3]) & 15))) << 8;
    u |= (uint32_t)(((((ptr[4]) & 64) ? ((ptr[4]) & 15) + 9 : ((ptr[4]) & 15)) << 4) + (((ptr[5]) & 64) ? ((ptr[5]) & 15) + 9 : ((ptr[5]) & 15))) << 16;
    u |= (uint32_t)(((((ptr[6]) & 64) ? ((ptr[6]) & 15) + 9 : ((ptr[6]) & 15)) << 4) + (((ptr[7]) & 64) ? ((ptr[7]) & 15) + 9 : ((ptr[7]) & 15))) << 24;
    *v++ = u;
    ptr += 8;
  }
  v = (uint32_t *)out;
  z = v[n - 1];
  y = v[0];
  q = 6 + 52 / n;
  sum = q * DELTA;
  while (sum != 0) {
    e = sum >> 2 & 3;
    for (p = n - 1; p > 0; p.-)
      z = v[p - 1], y = v[p] -= (((z >> 5) ^ (y << 2)) + ((y >> 3) ^ (z << 4))) ^ ((sum ^ y) + (k[(p & 3) ^ e] ^ z));
    ;
    z = v[n - 1];
    y = v[0] -= (((z >> 5) ^ (y << 2)) + ((y >> 3) ^ (z << 4))) ^ ((sum ^ y) + (k[(p & 3) ^ e] ^ z));
    ;
    sum -= DELTA;
  }
  text->av_len = n * 4;
  memcpy(text->av_val, out, (size_t)text->av_len);
  free(out);
}

c_fn static int HTTP_Post(RTMP * r, RTMPTCmd cmd, const char * buf, int len) {
  char hbuf[512];
  int hlen = snprintf(hbuf, (sizeof((hbuf))), "POST /%s%s/%d HTTP/1.1\x0d\x0aHost: %.*s:%d\x0d\x0aAccept: */*\x0d\x0aUser-Agent: Shockwave Flash\x0d\x0aConnection: Keep-Alive\x0d\x0aCache-Control: no-cache\x0d\x0aContent-type: application/x-fcs\x0d\x0aContent-length: %d\x0d\x0a\x0d\x0a", RTMPT_cmds[cmd], r->m_clientID.av_val ? r->m_clientID.av_val : "", r->m_msgCounter, r->Link.hostname.av_len, r->Link.hostname.av_val, r->Link.port, len);
  RTMPSockBuf_Send(&r->m_sb, hbuf, hlen);
  hlen = RTMPSockBuf_Send(&r->m_sb, buf, len);
  r->m_msgCounter++;
  r->m_unackd++;
  return hlen;
}

c_fn static int HTTP_read(RTMP * r, int fill) {
  char * ptr;
  long hlen;
  restart:
  if (fill)
    RTMPSockBuf_Fill(&r->m_sb);
  if (r->m_sb.sb_size < 13) {
    if (fill)
      goto restart;
    return -2;
  }
  if (strncmp(r->m_sb.sb_start, "HTTP/1.1 200 ", 13))
    return -1;
  r->m_sb.sb_start[r->m_sb.sb_size] = '\x00';
  if (!strstr(r->m_sb.sb_start, "\x0d\x0a\x0d\x0a")) {
    if (fill)
      goto restart;
    return -2;
  }
  ptr = r->m_sb.sb_start + (sizeof(("HTTP/1.1 200")));
  while ((ptr = strstr(ptr, "Content-"))) {
    if (!strncasecmp(ptr + 8, "length:", 7))
      break;
    ptr += 8;
  }
  if (!ptr || strlen(ptr) < 16)
    return -1;
  hlen = strtol(ptr + 16, ((void *)0), 10);
  if (hlen < 1 || hlen > 2147483647)
    return -1;
  ptr = strstr(ptr + 16, "\x0d\x0a\x0d\x0a");
  if (!ptr)
    return -1;
  ptr += 4;
  if ((r->m_sb.sb_start + r->m_sb.sb_size) - ptr < (r->m_clientID.av_val ? 1 : hlen)) {
    if (fill)
      goto restart;
    return -2;
  }
  r->m_sb.sb_size -= ptr - r->m_sb.sb_start;
  r->m_sb.sb_start = ptr;
  r->m_unackd.-;
  if (!r->m_clientID.av_val) {
    r->m_clientID.av_len = hlen;
    r->m_clientID.av_val = malloc(hlen + 1);
    if (!r->m_clientID.av_val)
      return -1;
    r->m_clientID.av_val[0] = '/';
    memcpy(r->m_clientID.av_val + 1, ptr, hlen - 1);
    r->m_clientID.av_val[hlen] = 0;
    r->m_sb.sb_size = 0;
  } else {
    r->m_polling = *ptr++;
    r->m_resplen = hlen - 1;
    r->m_sb.sb_start++;
    r->m_sb.sb_size.-;
  }
  return 0;
}

c_fn static int Read_1_Packet(RTMP * r, char * buf, unsigned int buflen) {
  uint32_t prevTagSize = 0;
  int rtnGetNextMediaPacket = 0;
  int ret = -1;
  RTMPPacket packet = {
    0, 0, 0, 0, 0, 0, 0, 0,
    0, 0
  };
  int recopy = 0;
  unsigned int size;
  char * ptr;
  char * pend;
  uint32_t nTimeStamp = 0;
  unsigned int len;
  rtnGetNextMediaPacket = RTMP_GetNextMediaPacket(r, &packet);
  while (rtnGetNextMediaPacket) {
    char * packetBody = packet.m_body;
    unsigned int nPacketLen = packet.m_nBodySize;
    if (rtnGetNextMediaPacket == 2) {
      RTMP_Log(RTMP_LOGDEBUG, "Got Play.Complete or Play.Stop from server. Assuming stream is complete");
      ret = -3;
      break;
    }
    r->m_read.dataType |= (((packet.m_packetType == 8) << 2) | (packet.m_packetType == 9));
    if (packet.m_packetType == 9 && nPacketLen <= 5) {
      RTMP_Log(RTMP_LOGDEBUG, "ignoring too small video packet: size: %d", nPacketLen);
      ret = 0;
      break;
    }
    if (packet.m_packetType == 8 && nPacketLen <= 1) {
      RTMP_Log(RTMP_LOGDEBUG, "ignoring too small audio packet: size: %d", nPacketLen);
      ret = 0;
      break;
    }
    if (r->m_read.flags & 32) {
      ret = 0;
      break;
    }
    if (r->m_read.flags & 2) {
      if (packet.m_nTimeStamp == 0) {
        if (r->m_read.nMetaHeaderSize > 0 && packet.m_packetType == 18) {
          AMFObject metaObj;
          int nRes = AMF_Decode(&metaObj, packetBody, nPacketLen, 0);
          if (nRes >= 0) {
            AVal metastring;
            AMFProp_GetString(AMF_GetProp(&metaObj, ((void *)0), 0), &metastring);
            if (((&metastring)->av_len == (&av_onMetaData)->av_len && !memcmp((&metastring)->av_val, (&av_onMetaData)->av_val, (&metastring)->av_len))) {
              if ((r->m_read.nMetaHeaderSize != nPacketLen) || (memcmp(r->m_read.metaHeader, packetBody, r->m_read.nMetaHeaderSize) != 0)) {
                ret = -2;
              }
            }
            AMF_Reset(&metaObj);
            if (ret == -2)
              break;
          }
        }
        if (r->m_read.nInitialFrameSize > 0) {
          if (packet.m_packetType == r->m_read.initialFrameType && r->m_read.nInitialFrameSize == nPacketLen) {
            if (memcmp(r->m_read.initialFrame, packetBody, r->m_read.nInitialFrameSize) == 0) {
              RTMP_Log(RTMP_LOGDEBUG, "Checked keyframe successfully!");
              r->m_read.flags |= 8;
              ret = 0;
              break;
            }
          }
          if (packet.m_packetType == 22) {
            unsigned int pos = 0;
            uint32_t ts = 0;
            while (pos + 11 < nPacketLen) {
              uint32_t dataSize = AMF_DecodeInt24(packetBody + pos + 1);
              ts = AMF_DecodeInt24(packetBody + pos + 4);
              ts |= (packetBody[pos + 7] << 24);
              if (packetBody[pos] == r->m_read.initialFrameType) {
                if (ts == r->m_read.nResumeTS) {
                  RTMP_Log(RTMP_LOGDEBUG, "Found keyframe with resume-keyframe timestamp!");
                  if (r->m_read.nInitialFrameSize != dataSize || memcmp(r->m_read.initialFrame, packetBody + pos + 11, r->m_read.nInitialFrameSize) != 0) {
                    RTMP_Log(RTMP_LOGERROR, "FLV Stream: Keyframe doesn't match!");
                    ret = -2;
                    break;
                  }
                  r->m_read.flags |= 16;
                  if (pos + 11 + dataSize + 4 > nPacketLen) {
                    RTMP_Log(RTMP_LOGWARNING, "Non skipable packet since it doesn't end with chunk, stream corrupt!");
                    ret = -2;
                    break;
                  }
                  packetBody += (pos + 11 + dataSize + 4);
                  nPacketLen -= (pos + 11 + dataSize + 4);
                  goto stopKeyframeSearch;
                } else
                  if (r->m_read.nResumeTS < ts) {
                    goto stopKeyframeSearch;
                  }
              }
              pos += (11 + dataSize + 4);
            }
            if (ts < r->m_read.nResumeTS) {
              RTMP_Log(RTMP_LOGERROR, "First packet does not contain keyframe, all timestamps are smaller than the keyframe timestamp; probably the resume seek failed?");
            }
            stopKeyframeSearch:
            ;
            if (!(r->m_read.flags & 16)) {
              RTMP_Log(RTMP_LOGERROR, "Couldn't find the seeked keyframe in this chunk!");
              ret = 0;
              break;
            }
          }
        }
      }
      if (packet.m_nTimeStamp > 0 && (r->m_read.flags & (8 | 16))) {
        r->m_read.flags |= (8 | 16);
      }
      if (!(r->m_read.flags & 8) && packet.m_packetType != 22) {
        RTMP_Log(RTMP_LOGWARNING, "Stream does not start with requested frame, ignoring data... ");
        r->m_read.nIgnoredFrameCounter++;
        if (r->m_read.nIgnoredFrameCounter > 50)
          ret = -2;
        else
          ret = 0;
        break;
      }
      if (!(r->m_read.flags & 16) && packet.m_packetType == 22) {
        RTMP_Log(RTMP_LOGWARNING, "Stream does not start with requested FLV frame, ignoring data... ");
        r->m_read.nIgnoredFlvFrameCounter++;
        if (r->m_read.nIgnoredFlvFrameCounter > 50)
          ret = -2;
        else
          ret = 0;
        break;
      }
      if (!(r->m_read.flags & 4) && packet.m_packetType != 22) {
        if (packet.m_nTimeStamp == 0) {
          ret = 0;
          break;
        } else {
          r->m_read.flags |= 4;
        }
      }
    }
    size = nPacketLen + ((packet.m_packetType == 8 || packet.m_packetType == 9 || packet.m_packetType == 18) ? 11 : 0) + (packet.m_packetType != 22 ? 4 : 0);
    if (size + 4 > buflen) {
      r->m_read.buf = malloc(size + 4);
      if (r->m_read.buf == 0) {
        RTMP_Log(RTMP_LOGERROR, "Couldn't allocate memory!");
        ret = -2;
        break;
      }
      recopy = 1;
      ptr = r->m_read.buf;
    } else {
      ptr = buf;
    }
    pend = ptr + size + 4;
    if (packet.m_packetType == 8 || packet.m_packetType == 9 || packet.m_packetType == 18) {
      nTimeStamp = r->m_read.nResumeTS + packet.m_nTimeStamp;
      prevTagSize = 11 + nPacketLen;
      *ptr = packet.m_packetType;
      ptr++;
      ptr = AMF_EncodeInt24(ptr, pend, nPacketLen);
      ptr = AMF_EncodeInt24(ptr, pend, nTimeStamp);
      *ptr = (char)((nTimeStamp & 4278190080U) >> 24);
      ptr++;
      ptr = AMF_EncodeInt24(ptr, pend, 0);
    }
    memcpy(ptr, packetBody, nPacketLen);
    len = nPacketLen;
    if (packet.m_packetType == 22) {
      unsigned int pos = 0;
      int delta;
      nTimeStamp = AMF_DecodeInt24(packetBody + 4);
      nTimeStamp |= (packetBody[7] << 24);
      delta = packet.m_nTimeStamp - nTimeStamp + r->m_read.nResumeTS;
      while (pos + 11 < nPacketLen) {
        uint32_t dataSize = AMF_DecodeInt24(packetBody + pos + 1);
        nTimeStamp = AMF_DecodeInt24(packetBody + pos + 4);
        nTimeStamp |= (packetBody[pos + 7] << 24);
        if (delta) {
          nTimeStamp += delta;
          AMF_EncodeInt24(ptr + pos + 4, pend, nTimeStamp);
          ptr[pos + 7] = nTimeStamp >> 24;
        }
        r->m_read.dataType |= (((*(packetBody + pos) == 8) << 2) | (*(packetBody + pos) == 9));
        if (pos + 11 + dataSize + 4 > nPacketLen) {
          if (pos + 11 + dataSize > nPacketLen) {
            RTMP_Log(RTMP_LOGERROR, "Wrong data size (%u), stream corrupted, aborting!", dataSize);
            ret = -2;
            break;
          }
          RTMP_Log(RTMP_LOGWARNING, "No tagSize found, appending!");
          prevTagSize = dataSize + 11;
          AMF_EncodeInt32(ptr + pos + 11 + dataSize, pend, prevTagSize);
          size += 4;
          len += 4;
        } else {
          prevTagSize = AMF_DecodeInt32(packetBody + pos + 11 + dataSize);
          if (prevTagSize != (dataSize + 11)) {
            prevTagSize = dataSize + 11;
            AMF_EncodeInt32(ptr + pos + 11 + dataSize, pend, prevTagSize);
          }
        }
        pos += prevTagSize + 4;
      }
    }
    ptr += len;
    if (packet.m_packetType != 22) {
      AMF_EncodeInt32(ptr, pend, prevTagSize);
    }
    r->m_read.timestamp = (r->Link.lFlags & 2) ? packet.m_nTimeStamp : nTimeStamp;
    ret = size;
    break;
  }
  if (rtnGetNextMediaPacket)
    RTMPPacket_Free(&packet);
  if (recopy) {
    len = ret > buflen ? buflen : ret;
    memcpy(buf, r->m_read.buf, len);
    r->m_read.bufpos = r->m_read.buf + len;
    r->m_read.buflen = ret - len;
  }
  return ret;
}

c_global static const char flvHeader[13] = {
  'F', 'L', 'V', 1, 0, 0, 0, 0,
  9, 0, 0, 0, 0
};

c_fn int RTMP_Read(RTMP * r, char * buf, int size) {
  int nRead = 0;
  int total = 0;
  fail:
  switch (r->m_read.status) {
  case -1:
  case -3:
    return 0;
  case -2:
    (*__errno_location()) = 22;
  return -1;
  default:
    break;
  }
  if (!(r->m_read.flags & 1)) {
    if (!(r->m_read.flags & 2)) {
      char * mybuf = malloc((128 * 1024));
      char * end = mybuf + (128 * 1024);
      int cnt = 0;
      r->m_read.buf = mybuf;
      r->m_read.buflen = (128 * 1024);
      memcpy(mybuf, flvHeader, (sizeof((flvHeader))));
      r->m_read.buf += (sizeof((flvHeader)));
      r->m_read.buflen -= (sizeof((flvHeader)));
      cnt += (sizeof((flvHeader)));
      while (r->m_read.timestamp == 0) {
        nRead = Read_1_Packet(r, r->m_read.buf, r->m_read.buflen);
        if (nRead < 0) {
          free(mybuf);
          r->m_read.buf = ((void *)0);
          r->m_read.buflen = 0;
          r->m_read.status = nRead;
          goto fail;
        }
        if (r->m_read.buf < mybuf || r->m_read.buf > end) {
          mybuf = realloc(mybuf, cnt + nRead);
          memcpy(mybuf + cnt, r->m_read.buf, nRead);
          free(r->m_read.buf);
          r->m_read.buf = mybuf + cnt + nRead;
          break;
        }
        cnt += nRead;
        r->m_read.buf += nRead;
        r->m_read.buflen -= nRead;
        if (r->m_read.dataType == 5)
          break;
      }
      mybuf[4] = r->m_read.dataType;
      r->m_read.buflen = r->m_read.buf - mybuf;
      r->m_read.buf = mybuf;
      r->m_read.bufpos = mybuf;
    }
    r->m_read.flags |= 1;
  }
  if ((r->m_read.flags & 32) && r->m_read.buf) {
    free(r->m_read.buf);
    r->m_read.buf = ((void *)0);
    r->m_read.bufpos = ((void *)0);
    r->m_read.buflen = 0;
  }
  if (r->m_read.buf) {
    nRead = r->m_read.buflen;
    if (nRead > size)
      nRead = size;
    memcpy(buf, r->m_read.bufpos, nRead);
    r->m_read.buflen -= nRead;
    if (!r->m_read.buflen) {
      free(r->m_read.buf);
      r->m_read.buf = ((void *)0);
      r->m_read.bufpos = ((void *)0);
    } else {
      r->m_read.bufpos += nRead;
    }
    buf += nRead;
    total += nRead;
    size -= nRead;
  }
  while (size > 0 && (nRead = Read_1_Packet(r, buf, size)) >= 0) {
    if (!nRead)
      continue;
    buf += nRead;
    total += nRead;
    size -= nRead;
    break;
  }
  if (nRead < 0)
    r->m_read.status = nRead;
  if (size < 0)
    total += size;
  return total;
}

c_global static const AVal av_setDataFrame = { "@setDataFrame", (sizeof(("@setDataFrame"))) - 1 };

c_fn int RTMP_Write(RTMP * r, const char * buf, int size) {
  RTMPPacket * pkt = &r->m_write;
  char * pend;
  char * enc;
  int s2 = size;
  int ret;
  int num;
  pkt->m_nChannel = 4;
  pkt->m_nInfoField2 = r->m_stream_id;
  while (s2) {
    if (!pkt->m_nBytesRead) {
      if (size < 11) {
        return 0;
      }
      if (buf[0] == 'F' && buf[1] == 'L' && buf[2] == 'V') {
        buf += 13;
        s2 -= 13;
      }
      pkt->m_packetType = *buf++;
      pkt->m_nBodySize = AMF_DecodeInt24(buf);
      buf += 3;
      pkt->m_nTimeStamp = AMF_DecodeInt24(buf);
      buf += 3;
      pkt->m_nTimeStamp |= *buf++ << 24;
      buf += 3;
      s2 -= 11;
      if (((pkt->m_packetType == 8 || pkt->m_packetType == 9) && !pkt->m_nTimeStamp) || pkt->m_packetType == 18) {
        pkt->m_headerType = 0;
        if (pkt->m_packetType == 18)
          pkt->m_nBodySize += 16;
      } else {
        pkt->m_headerType = 1;
      }
      if (!RTMPPacket_Alloc(pkt, pkt->m_nBodySize)) {
        RTMP_Log(RTMP_LOGDEBUG, "%s, failed to allocate packet", __FUNCTION__);
        return 0;
      }
      enc = pkt->m_body;
      pend = enc + pkt->m_nBodySize;
      if (pkt->m_packetType == 18) {
        enc = AMF_EncodeString(enc, pend, &av_setDataFrame);
        pkt->m_nBytesRead = enc - pkt->m_body;
      }
    } else {
      enc = pkt->m_body + pkt->m_nBytesRead;
    }
    num = pkt->m_nBodySize - pkt->m_nBytesRead;
    if (num > s2)
      num = s2;
    memcpy(enc, buf, num);
    pkt->m_nBytesRead += num;
    s2 -= num;
    buf += num;
    if (pkt->m_nBytesRead == pkt->m_nBodySize) {
      ret = RTMP_SendPacket(r, pkt, 0);
      RTMPPacket_Free(pkt);
      pkt->m_nBytesRead = 0;
      if (!ret)
        return -1;
      buf += 4;
      s2 -= 4;
      if (s2 < 0)
        break;
    }
  }
  return size + s2;
}

c_tu_end rtmpTU

end Rtmpdump.Rtmp
