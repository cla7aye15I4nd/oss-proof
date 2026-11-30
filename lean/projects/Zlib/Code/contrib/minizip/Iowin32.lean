-- upstream-unit: zlib-win64 contrib/minizip/iowin32.c
import C99.DSL.Code
import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace Zlib.Code.contrib.minizip.Iowin32

open C99

c_link_alias C2L_DLL_IMPORT := dllImport

c_tu_begin sourceTU "iowin32.c"


c_typedef unsigned long long size_t;

c_typedef unsigned short wchar_t;

c_proto void free(void * _Memory);

c_proto void * malloc(size_t _Size);

c_typedef unsigned short wchar_t;

c_typedef unsigned long uLong;

c_typedef void * voidpf;

c_typedef unsigned long long ui64_t;

c_typedef ui64_t ZPOS64_T;

c_typedef voidpf (*open_file_func)(voidpf, const char *, int);

c_typedef uLong (*read_file_func)(voidpf, voidpf, void *, uLong);

c_typedef uLong (*write_file_func)(voidpf, voidpf, const void *, uLong);

c_typedef int (*close_file_func)(voidpf, voidpf);

c_typedef int (*testerror_file_func)(voidpf, voidpf);

c_typedef long (*tell_file_func)(voidpf, voidpf);

c_typedef long (*seek_file_func)(voidpf, voidpf, uLong, int);

c_struct zlib_filefunc_def_s {
  open_file_func zopen_file;
  read_file_func zread_file;
  write_file_func zwrite_file;
  tell_file_func ztell_file;
  seek_file_func zseek_file;
  close_file_func zclose_file;
  testerror_file_func zerror_file;
  voidpf opaque;
};

c_typedef struct zlib_filefunc_def_s zlib_filefunc_def;

c_typedef ZPOS64_T (*tell64_file_func)(voidpf, voidpf);

c_typedef long (*seek64_file_func)(voidpf, voidpf, ZPOS64_T, int);

c_typedef voidpf (*open64_file_func)(voidpf, const void *, int);

c_struct zlib_filefunc64_def_s {
  open64_file_func zopen64_file;
  read_file_func zread_file;
  write_file_func zwrite_file;
  tell64_file_func ztell64_file;
  seek64_file_func zseek64_file;
  close_file_func zclose_file;
  testerror_file_func zerror_file;
  voidpf opaque;
};

c_typedef struct zlib_filefunc64_def_s zlib_filefunc64_def;

c_typedef int WINBOOL;

c_typedef int BOOL;

c_typedef unsigned long DWORD;

c_typedef DWORD * LPDWORD;

c_typedef void * LPVOID;

c_typedef const void * LPCVOID;

c_typedef long long LONG_PTR;

c_typedef unsigned long long ULONG_PTR;

c_typedef void * PVOID;

c_typedef char CHAR;

c_typedef long LONG;

c_typedef wchar_t WCHAR;

c_typedef const WCHAR * LPCWSTR;

c_typedef const CHAR * LPCSTR;

c_typedef LPCSTR LPCTSTR;

c_typedef LONG * PLONG;

c_typedef void * HANDLE;

c_typedef long long LONGLONG;

c_union _LARGE_INTEGER {
  struct {
    DWORD LowPart;
    LONG HighPart;
  } ;
  struct {
    DWORD LowPart;
    LONG HighPart;
  } u;
  LONGLONG QuadPart;
};

c_typedef union _LARGE_INTEGER LARGE_INTEGER;

c_struct _SECURITY_ATTRIBUTES {
  DWORD nLength;
  LPVOID lpSecurityDescriptor;
  WINBOOL bInheritHandle;
};

c_typedef struct _SECURITY_ATTRIBUTES * LPSECURITY_ATTRIBUTES;

c_struct _OVERLAPPED {
  ULONG_PTR Internal;
  ULONG_PTR InternalHigh;
  union {
    struct {
      DWORD Offset;
      DWORD OffsetHigh;
    } ;
    PVOID Pointer;
  } ;
  HANDLE hEvent;
};

c_typedef struct _OVERLAPPED * LPOVERLAPPED;

c_proto C2L_DLL_IMPORT DWORD GetLastError(void);

c_proto C2L_DLL_IMPORT DWORD SetFilePointer(HANDLE hFile, LONG lDistanceToMove, PLONG lpDistanceToMoveHigh, DWORD dwMoveMethod);

c_proto C2L_DLL_IMPORT HANDLE CreateFileA(LPCSTR lpFileName, DWORD dwDesiredAccess, DWORD dwShareMode, LPSECURITY_ATTRIBUTES lpSecurityAttributes, DWORD dwCreationDisposition, DWORD dwFlagsAndAttributes, HANDLE hTemplateFile);

c_proto C2L_DLL_IMPORT HANDLE CreateFileW(LPCWSTR lpFileName, DWORD dwDesiredAccess, DWORD dwShareMode, LPSECURITY_ATTRIBUTES lpSecurityAttributes, DWORD dwCreationDisposition, DWORD dwFlagsAndAttributes, HANDLE hTemplateFile);

c_proto C2L_DLL_IMPORT WINBOOL ReadFile(HANDLE hFile, LPVOID lpBuffer, DWORD nNumberOfBytesToRead, LPDWORD lpNumberOfBytesRead, LPOVERLAPPED lpOverlapped);

c_proto C2L_DLL_IMPORT WINBOOL WriteFile(HANDLE hFile, LPCVOID lpBuffer, DWORD nNumberOfBytesToWrite, LPDWORD lpNumberOfBytesWritten, LPOVERLAPPED lpOverlapped);

c_proto C2L_DLL_IMPORT WINBOOL CloseHandle(HANDLE hObject);

c_typedef struct {
  HANDLE hf;
  int error;
} WIN32FILE_IOWIN;

#[unproved]
c_fn static void win32_translate_open_mode(int mode, DWORD * lpdwDesiredAccess, DWORD * lpdwCreationDisposition, DWORD * lpdwShareMode, DWORD * lpdwFlagsAndAttributes) {
  *lpdwDesiredAccess = *lpdwShareMode = *lpdwFlagsAndAttributes = *lpdwCreationDisposition = 0;
  if ((mode & (3)) == (1)) {
    *lpdwDesiredAccess = (2147483648UL);
    *lpdwCreationDisposition = 3;
    *lpdwShareMode = 1;
  } else
    if (mode & (4)) {
      *lpdwDesiredAccess = (1073741824L) | (2147483648UL);
      *lpdwCreationDisposition = 3;
    } else
      if (mode & (8)) {
        *lpdwDesiredAccess = (1073741824L) | (2147483648UL);
        *lpdwCreationDisposition = 2;
      }
}

abbrev «win32_translate_open_mode» := sourceTU_fn_win32_translate_open_mode

#[unproved]
c_fn static voidpf win32_build_iowin(HANDLE hFile) {
  voidpf ret = ((void *)0);
  if ((hFile != ((void *)0)) && (hFile != ((HANDLE)(LONG_PTR)-1))) {
    WIN32FILE_IOWIN w32fiow;
    w32fiow.hf = hFile;
    w32fiow.error = 0;
    ret = malloc((sizeof(WIN32FILE_IOWIN)));
    if (ret == ((void *)0))
      CloseHandle(hFile);
    else
      *((WIN32FILE_IOWIN *)ret) = w32fiow;
  }
  return ret;
}

abbrev «win32_build_iowin» := sourceTU_fn_win32_build_iowin

#[unproved]
c_fn voidpf win32_open64_file_func(voidpf opaque, const void * filename, int mode) {
  (void)opaque;
  DWORD dwDesiredAccess;
  DWORD dwCreationDisposition;
  DWORD dwShareMode;
  DWORD dwFlagsAndAttributes;
  HANDLE hFile = ((void *)0);
  win32_translate_open_mode(mode, &dwDesiredAccess, &dwCreationDisposition, &dwShareMode, &dwFlagsAndAttributes);
  if ((filename != ((void *)0)) && (dwDesiredAccess != 0))
    hFile = CreateFileA((LPCTSTR)filename, dwDesiredAccess, dwShareMode, ((void *)0), dwCreationDisposition, dwFlagsAndAttributes, ((void *)0));
  return win32_build_iowin(hFile);
}

abbrev «win32_open64_file_func» := sourceTU_fn_win32_open64_file_func

#[unproved]
c_fn voidpf win32_open64_file_funcA(voidpf opaque, const void * filename, int mode) {
  (void)opaque;
  DWORD dwDesiredAccess;
  DWORD dwCreationDisposition;
  DWORD dwShareMode;
  DWORD dwFlagsAndAttributes;
  HANDLE hFile = ((void *)0);
  win32_translate_open_mode(mode, &dwDesiredAccess, &dwCreationDisposition, &dwShareMode, &dwFlagsAndAttributes);
  if ((filename != ((void *)0)) && (dwDesiredAccess != 0))
    hFile = CreateFileA((LPCSTR)filename, dwDesiredAccess, dwShareMode, ((void *)0), dwCreationDisposition, dwFlagsAndAttributes, ((void *)0));
  return win32_build_iowin(hFile);
}

abbrev «win32_open64_file_funcA» := sourceTU_fn_win32_open64_file_funcA

#[unproved]
c_fn voidpf win32_open64_file_funcW(voidpf opaque, const void * filename, int mode) {
  (void)opaque;
  DWORD dwDesiredAccess;
  DWORD dwCreationDisposition;
  DWORD dwShareMode;
  DWORD dwFlagsAndAttributes;
  HANDLE hFile = ((void *)0);
  win32_translate_open_mode(mode, &dwDesiredAccess, &dwCreationDisposition, &dwShareMode, &dwFlagsAndAttributes);
  if ((filename != ((void *)0)) && (dwDesiredAccess != 0))
    hFile = CreateFileW((LPCWSTR)filename, dwDesiredAccess, dwShareMode, ((void *)0), dwCreationDisposition, dwFlagsAndAttributes, ((void *)0));
  return win32_build_iowin(hFile);
}

abbrev «win32_open64_file_funcW» := sourceTU_fn_win32_open64_file_funcW

#[unproved]
c_fn voidpf win32_open_file_func(voidpf opaque, const char * filename, int mode) {
  (void)opaque;
  DWORD dwDesiredAccess;
  DWORD dwCreationDisposition;
  DWORD dwShareMode;
  DWORD dwFlagsAndAttributes;
  HANDLE hFile = ((void *)0);
  win32_translate_open_mode(mode, &dwDesiredAccess, &dwCreationDisposition, &dwShareMode, &dwFlagsAndAttributes);
  if ((filename != ((void *)0)) && (dwDesiredAccess != 0))
    hFile = CreateFileA((LPCTSTR)filename, dwDesiredAccess, dwShareMode, ((void *)0), dwCreationDisposition, dwFlagsAndAttributes, ((void *)0));
  return win32_build_iowin(hFile);
}

abbrev «win32_open_file_func» := sourceTU_fn_win32_open_file_func

#[unproved]
c_fn uLong win32_read_file_func(voidpf opaque, voidpf stream, void * buf, uLong size) {
  (void)opaque;
  uLong ret = 0;
  HANDLE hFile = ((void *)0);
  if (stream != ((void *)0))
    hFile = ((WIN32FILE_IOWIN *)stream)->hf;
  if (hFile != ((void *)0)) {
    if (!ReadFile(hFile, buf, size, &ret, ((void *)0))) {
      DWORD dwErr = GetLastError();
      if (dwErr == 38L)
        dwErr = 0;
      ((WIN32FILE_IOWIN *)stream)->error = (int)dwErr;
    }
  }
  return ret;
}

abbrev «win32_read_file_func» := sourceTU_fn_win32_read_file_func

#[unproved]
c_fn uLong win32_write_file_func(voidpf opaque, voidpf stream, const void * buf, uLong size) {
  (void)opaque;
  uLong ret = 0;
  HANDLE hFile = ((void *)0);
  if (stream != ((void *)0))
    hFile = ((WIN32FILE_IOWIN *)stream)->hf;
  if (hFile != ((void *)0)) {
    if (!WriteFile(hFile, buf, size, &ret, ((void *)0))) {
      DWORD dwErr = GetLastError();
      if (dwErr == 38L)
        dwErr = 0;
      ((WIN32FILE_IOWIN *)stream)->error = (int)dwErr;
    }
  }
  return ret;
}

abbrev «win32_write_file_func» := sourceTU_fn_win32_write_file_func

#[unproved]
c_fn static BOOL MySetFilePointerEx(HANDLE hFile, LARGE_INTEGER pos, LARGE_INTEGER * newPos, DWORD dwMoveMethod) {
  LONG lHigh = pos.HighPart;
  DWORD dwNewPos = SetFilePointer(hFile, pos.LowPart, &lHigh, dwMoveMethod);
  BOOL fOk = 1;
  if (dwNewPos == 4294967295U)
    if (GetLastError() != 0L)
      fOk = 0;
  if ((newPos != ((void *)0)) && (fOk)) {
    newPos->LowPart = dwNewPos;
    newPos->HighPart = lHigh;
  }
  return fOk;
}

abbrev «MySetFilePointerEx» := sourceTU_fn_MySetFilePointerEx

#[unproved]
c_fn long win32_tell_file_func(voidpf opaque, voidpf stream) {
  (void)opaque;
  long ret = -1;
  HANDLE hFile = ((void *)0);
  if (stream != ((void *)0))
    hFile = ((WIN32FILE_IOWIN *)stream)->hf;
  if (hFile != ((void *)0)) {
    LARGE_INTEGER pos;
    pos.QuadPart = 0;
    if (!MySetFilePointerEx(hFile, pos, &pos, 1)) {
      DWORD dwErr = GetLastError();
      ((WIN32FILE_IOWIN *)stream)->error = (int)dwErr;
      ret = -1;
    } else
      ret = (long)pos.LowPart;
  }
  return ret;
}

abbrev «win32_tell_file_func» := sourceTU_fn_win32_tell_file_func

#[unproved]
c_fn ZPOS64_T win32_tell64_file_func(voidpf opaque, voidpf stream) {
  (void)opaque;
  ZPOS64_T ret = (ZPOS64_T)-1;
  HANDLE hFile = ((void *)0);
  if (stream != ((void *)0))
    hFile = ((WIN32FILE_IOWIN *)stream)->hf;
  if (hFile) {
    LARGE_INTEGER pos;
    pos.QuadPart = 0;
    if (!MySetFilePointerEx(hFile, pos, &pos, 1)) {
      DWORD dwErr = GetLastError();
      ((WIN32FILE_IOWIN *)stream)->error = (int)dwErr;
      ret = (ZPOS64_T)-1;
    } else
      ret = pos.QuadPart;
  }
  return ret;
}

abbrev «win32_tell64_file_func» := sourceTU_fn_win32_tell64_file_func

#[unproved]
c_fn long win32_seek_file_func(voidpf opaque, voidpf stream, uLong offset, int origin) {
  (void)opaque;
  DWORD dwMoveMethod = 4294967295U;
  HANDLE hFile = ((void *)0);
  long ret = -1;
  if (stream != ((void *)0))
    hFile = ((WIN32FILE_IOWIN *)stream)->hf;
  switch (origin) {
  case (1):
    dwMoveMethod = 1;
  break;
  case (2):
    dwMoveMethod = 2;
  break;
  case (0):
    dwMoveMethod = 0;
  break;
  default:
    return -1;
  }
  if (hFile != ((void *)0)) {
    LARGE_INTEGER pos;
    pos.QuadPart = offset;
    if (!MySetFilePointerEx(hFile, pos, ((void *)0), dwMoveMethod)) {
      DWORD dwErr = GetLastError();
      ((WIN32FILE_IOWIN *)stream)->error = (int)dwErr;
      ret = -1;
    } else
      ret = 0;
  }
  return ret;
}

abbrev «win32_seek_file_func» := sourceTU_fn_win32_seek_file_func

#[unproved]
c_fn long win32_seek64_file_func(voidpf opaque, voidpf stream, ZPOS64_T offset, int origin) {
  (void)opaque;
  DWORD dwMoveMethod = 4294967295U;
  HANDLE hFile = ((void *)0);
  long ret = -1;
  if (stream != ((void *)0))
    hFile = ((WIN32FILE_IOWIN *)stream)->hf;
  switch (origin) {
  case (1):
    dwMoveMethod = 1;
  break;
  case (2):
    dwMoveMethod = 2;
  break;
  case (0):
    dwMoveMethod = 0;
  break;
  default:
    return -1;
  }
  if (hFile) {
    LARGE_INTEGER pos;
    pos.QuadPart = offset;
    if (!MySetFilePointerEx(hFile, pos, ((void *)0), dwMoveMethod)) {
      DWORD dwErr = GetLastError();
      ((WIN32FILE_IOWIN *)stream)->error = (int)dwErr;
      ret = -1;
    } else
      ret = 0;
  }
  return ret;
}

abbrev «win32_seek64_file_func» := sourceTU_fn_win32_seek64_file_func

#[unproved]
c_fn int win32_close_file_func(voidpf opaque, voidpf stream) {
  (void)opaque;
  int ret = -1;
  if (stream != ((void *)0)) {
    HANDLE hFile;
    hFile = ((WIN32FILE_IOWIN *)stream)->hf;
    if (hFile != ((void *)0)) {
      CloseHandle(hFile);
      ret = 0;
    }
    free(stream);
  }
  return ret;
}

abbrev «win32_close_file_func» := sourceTU_fn_win32_close_file_func

#[unproved]
c_fn int win32_error_file_func(voidpf opaque, voidpf stream) {
  (void)opaque;
  int ret = -1;
  if (stream != ((void *)0)) {
    ret = ((WIN32FILE_IOWIN *)stream)->error;
  }
  return ret;
}

abbrev «win32_error_file_func» := sourceTU_fn_win32_error_file_func

#[unproved]
c_fn void fill_win32_filefunc(zlib_filefunc_def * pzlib_filefunc_def) {
  pzlib_filefunc_def->zopen_file = win32_open_file_func;
  pzlib_filefunc_def->zread_file = win32_read_file_func;
  pzlib_filefunc_def->zwrite_file = win32_write_file_func;
  pzlib_filefunc_def->ztell_file = win32_tell_file_func;
  pzlib_filefunc_def->zseek_file = win32_seek_file_func;
  pzlib_filefunc_def->zclose_file = win32_close_file_func;
  pzlib_filefunc_def->zerror_file = win32_error_file_func;
  pzlib_filefunc_def->opaque = ((void *)0);
}

abbrev «fill_win32_filefunc» := sourceTU_fn_fill_win32_filefunc

#[unproved]
c_fn void fill_win32_filefunc64(zlib_filefunc64_def * pzlib_filefunc_def) {
  pzlib_filefunc_def->zopen64_file = win32_open64_file_func;
  pzlib_filefunc_def->zread_file = win32_read_file_func;
  pzlib_filefunc_def->zwrite_file = win32_write_file_func;
  pzlib_filefunc_def->ztell64_file = win32_tell64_file_func;
  pzlib_filefunc_def->zseek64_file = win32_seek64_file_func;
  pzlib_filefunc_def->zclose_file = win32_close_file_func;
  pzlib_filefunc_def->zerror_file = win32_error_file_func;
  pzlib_filefunc_def->opaque = ((void *)0);
}

abbrev «fill_win32_filefunc64» := sourceTU_fn_fill_win32_filefunc64

#[unproved]
c_fn void fill_win32_filefunc64A(zlib_filefunc64_def * pzlib_filefunc_def) {
  pzlib_filefunc_def->zopen64_file = win32_open64_file_funcA;
  pzlib_filefunc_def->zread_file = win32_read_file_func;
  pzlib_filefunc_def->zwrite_file = win32_write_file_func;
  pzlib_filefunc_def->ztell64_file = win32_tell64_file_func;
  pzlib_filefunc_def->zseek64_file = win32_seek64_file_func;
  pzlib_filefunc_def->zclose_file = win32_close_file_func;
  pzlib_filefunc_def->zerror_file = win32_error_file_func;
  pzlib_filefunc_def->opaque = ((void *)0);
}

abbrev «fill_win32_filefunc64A» := sourceTU_fn_fill_win32_filefunc64A

#[unproved]
c_fn void fill_win32_filefunc64W(zlib_filefunc64_def * pzlib_filefunc_def) {
  pzlib_filefunc_def->zopen64_file = win32_open64_file_funcW;
  pzlib_filefunc_def->zread_file = win32_read_file_func;
  pzlib_filefunc_def->zwrite_file = win32_write_file_func;
  pzlib_filefunc_def->ztell64_file = win32_tell64_file_func;
  pzlib_filefunc_def->zseek64_file = win32_seek64_file_func;
  pzlib_filefunc_def->zclose_file = win32_close_file_func;
  pzlib_filefunc_def->zerror_file = win32_error_file_func;
  pzlib_filefunc_def->opaque = ((void *)0);
}

abbrev «fill_win32_filefunc64W» := sourceTU_fn_fill_win32_filefunc64W

c_tu_end sourceTU

end Zlib.Code.contrib.minizip.Iowin32
