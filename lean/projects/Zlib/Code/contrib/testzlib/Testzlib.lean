-- upstream-unit: zlib-win64 contrib/testzlib/testzlib.c
import C99.DSL.Code
import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace Zlib.Code.contrib.testzlib.Testzlib

open C99

c_link_alias C2L_DLL_IMPORT := dllImport

c_tu_begin sourceTU "testzlib.c"


c_typedef unsigned long long size_t;

c_struct _iobuf {
  char * _ptr;
  int _cnt;
  char * _base;
  int _flag;
  int _file;
  int _charbuf;
  int _bufsiz;
  char * _tmpfname;
};

c_typedef struct _iobuf FILE;

c_pp "int printf(const char *, ...) __asm__(\"__mingw_printf\") __attribute__((nonnull(1)));"
c_proto int printf(const char * __format, ...);

c_proto int fclose(FILE * _File);

c_proto FILE * fopen(const char * _Filename, const char * _Mode);

c_proto unsigned long long fread(void * _DstBuf, size_t _ElementSize, size_t _Count, FILE * _File);

c_proto int fseek(FILE * _File, long _Offset, int _Origin);

c_proto long ftell(FILE * _File);

c_proto long atol(const char * _Str);

c_proto void * malloc(size_t _Size);

c_proto void * realloc(void * _Memory, size_t _NewSize);

c_typedef int WINBOOL;

c_typedef int BOOL;

c_typedef unsigned long DWORD;

c_typedef long LONG;

c_typedef long long LONGLONG;

c_typedef unsigned long long ULONGLONG;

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

c_typedef ULONGLONG DWORDLONG;

c_proto int memcmp(const void * _Buf1, const void * _Buf2, size_t _Size);

c_proto void * memset(void * _Dst, int _Val, size_t _Size);

c_proto C2L_DLL_IMPORT WINBOOL QueryPerformanceCounter(LARGE_INTEGER * lpPerformanceCount);

c_proto C2L_DLL_IMPORT WINBOOL QueryPerformanceFrequency(LARGE_INTEGER * lpFrequency);

c_proto C2L_DLL_IMPORT DWORD GetTickCount(void);

c_typedef unsigned char Byte;

c_typedef unsigned int uInt;

c_typedef unsigned long uLong;

c_typedef Byte Bytef;

c_typedef void * voidpf;

c_typedef voidpf (*alloc_func)(voidpf, uInt, uInt);

c_typedef void (*free_func)(voidpf, voidpf);

c_fwd struct internal_state;

c_struct z_stream_s {
  Bytef * next_in;
  uInt avail_in;
  uLong total_in;
  Bytef * next_out;
  uInt avail_out;
  uLong total_out;
  char * msg;
  struct internal_state * state;
  alloc_func zalloc;
  free_func zfree;
  voidpf opaque;
  int data_type;
  uLong adler;
  uLong reserved;
};

c_typedef struct z_stream_s z_stream;

c_typedef z_stream * z_streamp;

c_proto extern int deflate(z_streamp strm, int flush);

c_proto extern int deflateEnd(z_streamp strm);

c_proto extern int inflate(z_streamp strm, int flush);

c_proto extern int inflateEnd(z_streamp strm);

c_proto extern int deflateInit_(z_streamp strm, int level, const char * version, int stream_size);

c_proto extern int inflateInit_(z_streamp strm, const char * version, int stream_size);

#[unproved]
c_fn void MyDoMinus64(LARGE_INTEGER * R, LARGE_INTEGER A, LARGE_INTEGER B) {
  R->HighPart = A.HighPart - B.HighPart;
  if (A.LowPart >= B.LowPart)
    R->LowPart = A.LowPart - B.LowPart;
  else {
    R->LowPart = A.LowPart - B.LowPart;
    R->HighPart.-;
  }
}

abbrev «MyDoMinus64» := sourceTU_fn_MyDoMinus64

c_proto unsigned long long __rdtsc(void);

#[unproved]
c_fn void BeginCountRdtsc(LARGE_INTEGER * pbeginTime64) {
  pbeginTime64->QuadPart = __rdtsc();
}

abbrev «BeginCountRdtsc» := sourceTU_fn_BeginCountRdtsc

#[unproved]
c_fn LARGE_INTEGER GetResRdtsc(LARGE_INTEGER beginTime64, BOOL fComputeTimeQueryPerf) {
  LARGE_INTEGER LIres;
  unsigned long long res = __rdtsc() - ((unsigned long long)(beginTime64.QuadPart));
  LIres.QuadPart = res;
  return LIres;
}

abbrev «GetResRdtsc» := sourceTU_fn_GetResRdtsc

#[unproved]
c_fn void BeginCountPerfCounter(LARGE_INTEGER * pbeginTime64, BOOL fComputeTimeQueryPerf) {
  if ((!fComputeTimeQueryPerf) || (!QueryPerformanceCounter(pbeginTime64))) {
    pbeginTime64->LowPart = GetTickCount();
    pbeginTime64->HighPart = 0;
  }
}

abbrev «BeginCountPerfCounter» := sourceTU_fn_BeginCountPerfCounter

#[unproved]
c_fn DWORD GetMsecSincePerfCounter(LARGE_INTEGER beginTime64, BOOL fComputeTimeQueryPerf) {
  LARGE_INTEGER endTime64;
  LARGE_INTEGER ticksPerSecond;
  LARGE_INTEGER ticks;
  DWORDLONG ticksShifted;
  DWORDLONG tickSecShifted;
  DWORD dwLog = 16 + 0;
  DWORD dwRet;
  if ((!fComputeTimeQueryPerf) || (!QueryPerformanceCounter(&endTime64)))
    dwRet = (GetTickCount() - beginTime64.LowPart) * 1;
  else {
    MyDoMinus64(&ticks, endTime64, beginTime64);
    QueryPerformanceFrequency(&ticksPerSecond);
    {
      ticksShifted = (((ULONGLONG)(*(DWORDLONG *)&ticks)) >> (dwLog));
      tickSecShifted = (((ULONGLONG)(*(DWORDLONG *)&ticksPerSecond)) >> (dwLog));
    }
    dwRet = (DWORD)((((DWORD)ticksShifted) * 1000) / (DWORD)(tickSecShifted));
    dwRet *= 1;
  }
  return dwRet;
}

abbrev «GetMsecSincePerfCounter» := sourceTU_fn_GetMsecSincePerfCounter

#[unproved]
c_fn int ReadFileMemory(const char * filename, long * plFileSize, unsigned char * * pFilePtr) {
  FILE * stream;
  unsigned char * ptr;
  int retVal = 1;
  stream = fopen(filename, "rb");
  if (stream == ((void *)0))
    return 0;
  fseek(stream, 0, 2);
  *plFileSize = ftell(stream);
  fseek(stream, 0, 0);
  ptr = malloc((*plFileSize) + 1);
  if (ptr == ((void *)0))
    retVal = 0;
  else {
    if (fread(ptr, 1, *plFileSize, stream) != (*plFileSize))
      retVal = 0;
  }
  fclose(stream);
  *pFilePtr = ptr;
  return retVal;
}

abbrev «ReadFileMemory» := sourceTU_fn_ReadFileMemory

#[unproved]
c_fn int main(int argc, char * * argv) {
  int BlockSizeCompress = 32768;
  int BlockSizeUncompress = 32768;
  int cprLevel = (-1);
  long lFileSize;
  unsigned char * FilePtr;
  long lBufferSizeCpr;
  long lBufferSizeUncpr;
  long lCompressedSize = 0;
  unsigned char * CprPtr;
  unsigned char * UncprPtr;
  long lSizeCpr;
  long lSizeUncpr;
  DWORD dwGetTick;
  DWORD dwMsecQP;
  LARGE_INTEGER li_qp;
  LARGE_INTEGER li_rdtsc;
  LARGE_INTEGER dwResRdtsc;
  if (argc <= 1) {
    printf("run TestZlib <File> [BlockSizeCompress] [BlockSizeUncompress] [compres. level]\x0a");
    return 0;
  }
  if (ReadFileMemory(argv[1], &lFileSize, &FilePtr) == 0) {
    printf("error reading %s\x0a", argv[1]);
    return 1;
  } else
    printf("file %s read, %ld bytes\x0a", argv[1], lFileSize);
  if (argc >= 3)
    BlockSizeCompress = atol(argv[2]);
  if (argc >= 4)
    BlockSizeUncompress = atol(argv[3]);
  if (argc >= 5)
    cprLevel = (int)atol(argv[4]);
  lBufferSizeCpr = lFileSize + (lFileSize / 16) + 512;
  lBufferSizeUncpr = lBufferSizeCpr;
  CprPtr = (unsigned char *)malloc(lBufferSizeCpr + BlockSizeCompress);
  BeginCountPerfCounter(&li_qp, 1);
  dwGetTick = GetTickCount();
  BeginCountRdtsc(&li_rdtsc);
  {
    z_stream zcpr;
    int ret = 0;
    long lOrigToDo = lFileSize;
    long lOrigDone = 0;
    int step = 0;
    memset(&zcpr, 0, (sizeof(z_stream)));
    deflateInit_((&zcpr), (cprLevel), "1.4.0.1-motley", (int)(sizeof(z_stream)));
    zcpr.next_in = FilePtr;
    zcpr.next_out = CprPtr;
    do {
      long all_read_before = zcpr.total_in;
      zcpr.avail_in = (((lOrigToDo) < (BlockSizeCompress)) ? (lOrigToDo) : (BlockSizeCompress));
      zcpr.avail_out = BlockSizeCompress;
      ret = deflate(&zcpr, (zcpr.avail_in == lOrigToDo) ? 4 : 2);
      lOrigDone += (zcpr.total_in - all_read_before);
      lOrigToDo -= (zcpr.total_in - all_read_before);
      step++;
    } while (ret == 0);
    lSizeCpr = zcpr.total_out;
    deflateEnd(&zcpr);
    dwGetTick = GetTickCount() - dwGetTick;
    dwMsecQP = GetMsecSincePerfCounter(li_qp, 1);
    dwResRdtsc = GetResRdtsc(li_rdtsc, 1);
    printf("total compress size = %u, in %u step\x0a", lSizeCpr, step);
    printf("time = %u msec = %f sec\x0a", dwGetTick, dwGetTick / (double)__c_flt "1000.0");
    printf("defcpr time QP = %u msec = %f sec\x0a", dwMsecQP, dwMsecQP / (double)__c_flt "1000.0");
    printf("defcpr result rdtsc = %I64x\x0a\x0a", dwResRdtsc.QuadPart);
  }
  CprPtr = (unsigned char *)realloc(CprPtr, lSizeCpr);
  UncprPtr = (unsigned char *)malloc(lBufferSizeUncpr + BlockSizeUncompress);
  BeginCountPerfCounter(&li_qp, 1);
  dwGetTick = GetTickCount();
  BeginCountRdtsc(&li_rdtsc);
  {
    z_stream zcpr;
    int ret = 0;
    long lOrigToDo = lSizeCpr;
    long lOrigDone = 0;
    int step = 0;
    memset(&zcpr, 0, (sizeof(z_stream)));
    inflateInit_((&zcpr), "1.4.0.1-motley", (int)(sizeof(z_stream)));
    zcpr.next_in = CprPtr;
    zcpr.next_out = UncprPtr;
    do {
      long all_read_before = zcpr.total_in;
      zcpr.avail_in = (((lOrigToDo) < (BlockSizeUncompress)) ? (lOrigToDo) : (BlockSizeUncompress));
      zcpr.avail_out = BlockSizeUncompress;
      ret = inflate(&zcpr, 2);
      lOrigDone += (zcpr.total_in - all_read_before);
      lOrigToDo -= (zcpr.total_in - all_read_before);
      step++;
    } while (ret == 0);
    lSizeUncpr = zcpr.total_out;
    inflateEnd(&zcpr);
    dwGetTick = GetTickCount() - dwGetTick;
    dwMsecQP = GetMsecSincePerfCounter(li_qp, 1);
    dwResRdtsc = GetResRdtsc(li_rdtsc, 1);
    printf("total uncompress size = %u, in %u step\x0a", lSizeUncpr, step);
    printf("time = %u msec = %f sec\x0a", dwGetTick, dwGetTick / (double)__c_flt "1000.0");
    printf("uncpr  time QP = %u msec = %f sec\x0a", dwMsecQP, dwMsecQP / (double)__c_flt "1000.0");
    printf("uncpr  result rdtsc = %I64x\x0a\x0a", dwResRdtsc.QuadPart);
  }
  if (lSizeUncpr == lFileSize) {
    if (memcmp(FilePtr, UncprPtr, lFileSize) == 0)
      printf("compare ok\x0a");
  }
  return 0;
}

abbrev «main» := sourceTU_fn_main

c_tu_end sourceTU

end Zlib.Code.contrib.testzlib.Testzlib
