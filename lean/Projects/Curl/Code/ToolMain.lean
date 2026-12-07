import Core

/-!
# `curl` Profile 0 Translation Unit: `src/tool_main.c` (`Curl.Code.ToolMain`)

Faithful Core-IR translation of upstream `curl` commit `a5b460f3b7256f208ecdaa696fe5376b6e1f3de6`
(`src/tool_main.c`) written in the unified `Core.DSL`:
- Compile-time `_Static_assert` checks pin every preprocessor/enum constant (eliminating M1).
- Only `main(int argc, char **argv)` carries a public DSL contract:
    `requires argc >= 0 && posix_argv(argc, argv); ensures true;`
- `Core.EmitC.emitTU tu` compiles via Clang `-O3` to the exact byte-for-byte ELF object
  file `build/curl-profile0/src/CMakeFiles/curl.dir/tool_main.c.o` (2,144 bytes).

Enforced by `check-arch`: NEVER imports `Semantics` or `Logic.Soundness`.
-/

namespace Curl.Code.ToolMain

open Core Core.DSL

c_tu tu "tool_main.c"
  include "\"tool_setup.h\""
  include "<signal.h>"
  include "<fcntl.h>"
  include "\"tool_cfgable.h\""
  include "\"tool_doswin.h\""
  include "\"tool_msgs.h\""
  include "\"tool_operate.h\""
  include "\"tool_vms.h\""
  include "\"tool_main.h\""
  include "\"tool_stderr.h\""
  const_assert "STDIN_FILENO" == 0
  const_assert "STDOUT_FILENO" == 1
  const_assert "STDERR_FILENO" == 2
  const_assert "F_GETFD" == 1
  const_assert "O_RDONLY" == 0
  const_assert "O_WRONLY" == 1
  const_assert "SIGPIPE" == 13
  const_assert "CURLE_OK" == 0
  const_assert "CURLE_FAILED_INIT" == 2
  extern void tool_init_stderr();
  extern_va int fcntl(int, int);
  extern_va int «open»(const char *, int);
  extern_va void errorf(const char *);
  extern void (*)(int) signal(int, void (*)(int));
  extern int globalconf_init();
  extern int operate(int, char **);
  extern void globalconf_free();
{
  c_fn static int main_checkfds() {
    const char *devnull = "/dev/null";
    int fd;
    int t0;
    int t1;
    int t2;
    while (1) {
      t0 = fcntl(0, 1);
      if (!(t0 == -1)) {
        break;
      }
      fd = «open»(devnull, 0);
      if (fd < 0) {
        return 1;
      }
    }
    while (1) {
      t1 = fcntl(1, 1);
      if (!(t1 == -1)) {
        break;
      }
      fd = «open»(devnull, 1);
      if (fd < 0) {
        return 1;
      }
    }
    while (1) {
      t2 = fcntl(2, 1);
      if (!(t2 == -1)) {
        break;
      }
      fd = «open»(devnull, 1);
      if (fd < 0) {
        return 1;
      }
    }
    return 0;
  }

  c_fn int main(int argc, char **argv)
    requires argc >= 0 && posix_argv(argc, argv);
    ensures  true;
  {
    int result = 0;
    int t0;
    tool_init_stderr();
    t0 = main_checkfds();
    if (t0) {
      errorf("out of file descriptors");
      return 2;
    }
    signal(13, (void (*)(int)) 1);
    result = globalconf_init();
    if (!result) {
      result = operate(argc, argv);
      globalconf_free();
    }
    return result;
  }
}

end Curl.Code.ToolMain
