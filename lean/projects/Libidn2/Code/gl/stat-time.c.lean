import C99.DSL
import Libidn2.Contract

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace Libidn2.Gl.StatTime

open C99

c_spec_lib C99.Spec
c_spec_pred read_stat [m] := Libidn2.Spec.ReadStat
c_spec_pred read_i64_at [m] := Libidn2.Spec.ReadI64At

c_tu_begin sourceTU "gl/stat-time.c"


c_typedef unsigned long __dev_t;

c_typedef unsigned int __uid_t;

c_typedef unsigned int __gid_t;

c_typedef unsigned long __ino_t;

c_typedef unsigned int __mode_t;

c_typedef unsigned long __nlink_t;

c_typedef long __off_t;

c_typedef long __time_t;

c_typedef long __blksize_t;

c_typedef long __blkcnt_t;

c_typedef long __syscall_slong_t;

c_struct timespec {
  __time_t tv_sec;
  __syscall_slong_t tv_nsec;
};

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

c_pp "extern long get_stat_atime_ns(const struct stat *) __attribute__((pure));"
c_proto extern long get_stat_atime_ns(const struct stat * st);
c_fn long get_stat_atime_ns(const struct stat * st)
  requires read_stat(st);
  modifies nothing;
  ensures read_i64_at(st, lean((80 : Int64)), ret);
{
  return ((st)->st_atim).tv_nsec;
}

c_pp "extern long get_stat_ctime_ns(const struct stat *) __attribute__((pure));"
c_proto extern long get_stat_ctime_ns(const struct stat * st);
c_fn long get_stat_ctime_ns(const struct stat * st)
  requires read_stat(st);
  modifies nothing;
  ensures read_i64_at(st, lean((112 : Int64)), ret);
{
  return ((st)->st_ctim).tv_nsec;
}

c_pp "extern long get_stat_mtime_ns(const struct stat *) __attribute__((pure));"
c_proto extern long get_stat_mtime_ns(const struct stat * st);
c_fn long get_stat_mtime_ns(const struct stat * st)
  requires read_stat(st);
  modifies nothing;
  ensures read_i64_at(st, lean((96 : Int64)), ret);
{
  return ((st)->st_mtim).tv_nsec;
}

c_pp "extern long get_stat_birthtime_ns(const struct stat *) __attribute__((pure));"
c_proto extern long get_stat_birthtime_ns(const struct stat * st);
c_fn long get_stat_birthtime_ns(const struct stat * st)
  requires true;
  modifies nothing;
  ensures ret == 0;
{
  return 0;
}

c_pp "extern struct timespec get_stat_atime(const struct stat *) __attribute__((pure));"
c_proto extern struct timespec get_stat_atime(const struct stat * st);
c_fn struct timespec get_stat_atime(const struct stat * st) {
  return ((st)->st_atim);
}

c_pp "extern struct timespec get_stat_ctime(const struct stat *) __attribute__((pure));"
c_proto extern struct timespec get_stat_ctime(const struct stat * st);
c_fn struct timespec get_stat_ctime(const struct stat * st) {
  return ((st)->st_ctim);
}

c_pp "extern struct timespec get_stat_mtime(const struct stat *) __attribute__((pure));"
c_proto extern struct timespec get_stat_mtime(const struct stat * st);
c_fn struct timespec get_stat_mtime(const struct stat * st) {
  return ((st)->st_mtim);
}

c_pp "extern struct timespec get_stat_birthtime(const struct stat *) __attribute__((pure));"
c_proto extern struct timespec get_stat_birthtime(const struct stat * st);
c_fn struct timespec get_stat_birthtime(const struct stat * st) {
  struct timespec t;
  t = (struct timespec){ (-1), (-1) };
  return t;
}

c_proto extern int stat_time_normalize(int result, struct stat * st);
c_fn int stat_time_normalize(int result, struct stat * st)
  requires true;
  modifies nothing;
  ensures ret == result;
{
  return result;
}

c_tu_end sourceTU

end Libidn2.Gl.StatTime
