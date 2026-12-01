import C99.DSL

/- unzip.c -- IO for uncompress .zip files using zlib
   part of the MiniZip project - ( https://www.winimage.com/zLibDll/minizip.html )

         Copyright (C) 1998-2026 Gilles Vollant (minizip) ( https://www.winimage.com/zLibDll/minizip.html )

         Modifications of Unzip for Zip64
         Copyright (C) 2007-2008 Even Rouault

         Modifications for Zip64 support on both zip and unzip
         Copyright (C) 2009-2010 Mathias Svensson ( https://result42.com )

         For more info read MiniZip_info.txt


  ------------------------------------------------------------------------------------
  Decryption code comes from crypt.c by Info-ZIP but has been greatly reduced in terms of
  compatibility with older software. The following is from the original crypt.c.
  Code woven in by Terry Thorsen 1/2003.

  Copyright (c) 1990-2000 Info-ZIP.  All rights reserved.

  See the accompanying file LICENSE, version 2000-Apr-09 or later
  (the contents of which are also included in zip.h) for terms of use.
  If, for some reason, all these files are missing, the Info-ZIP license
  also may be found at:  ftp://ftp.info-zip.org/pub/infozip/license.html

        crypt.c (full version) by Info-ZIP.      Last revised:  [see crypt.h]

  The encryption/decryption parts of this source code (as opposed to the
  non-echoing password parts) were originally written in Europe.  The
  whole source package can be freely distributed, including from the USA.
  (Prior to January 2000, re-export from the US was a violation of US law.)

        This encryption code is a direct transcription of the algorithm from
  Roger Schlafly, described by Phil Katz in the file appnote.txt.  This
  file (appnote.txt) is distributed with the PKZIP program (even in the
  version without encryption capabilities).

        ------------------------------------------------------------------------------------

        Changes in unzip.c

        2007-2008 - Even Rouault - Addition of cpl_unzGetCurrentFileZStreamPos
  2007-2008 - Even Rouault - Decoration of symbol names unz* -> cpl_unz*
  2007-2008 - Even Rouault - Remove old C style function prototypes
  2007-2008 - Even Rouault - Add unzip support for ZIP64

        Copyright (C) 2007-2008 Even Rouault


  Oct-2009 - Mathias Svensson - Removed cpl_* from symbol names (Even Rouault added them but since this is now moved to a new project (minizip64) I renamed them again).
  Oct-2009 - Mathias Svensson - Fixed problem if uncompressed size was > 4G and compressed size was <4G
                                should only read the compressed/uncompressed size from the Zip64 format if
                                the size from normal header was 0xFFFFFFFF
  Oct-2009 - Mathias Svensson - Applied some bug fixes from patches received from Gilles Vollant
  Oct-2009 - Mathias Svensson - Applied support to unzip files with compression method BZIP2 (bzip2 lib is required)
                                Patch created by Daniel Borca

  Jan-2010 - back to unzip and minizip 1.0 name scheme, with compatibility layer

  Copyright (C) 1998 - 2010 Gilles Vollant, Even Rouault, Mathias Svensson


Header functions from crypt.h include code from Info-ZIP. See LICENSE.Info-Zip.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace Zlib.MiniZip.unzip

open C99

c_tu_begin sourceTU "contrib/minizip/unzip.c"


c_typedef unsigned long size_t;

c_typedef long __off_t;

c_typedef __off_t off_t;

c_pp "extern void * malloc(size_t) __attribute__((nothrow, malloc));"
c_proto extern void * malloc(size_t __size);

c_pp "extern void free(void *) __attribute__((nothrow));"
c_proto extern void free(void * __ptr);

c_pp "extern int strcmp(const char *, const char *) __attribute__((nothrow, pure, nonnull(1, 2)));"
c_proto extern int strcmp(const char * __s1, const char * __s2);

c_pp "extern unsigned long strlen(const char *) __attribute__((nothrow, pure, nonnull(1)));"
c_proto extern unsigned long strlen(const char * __s);

c_typedef unsigned char Byte;

c_typedef unsigned int uInt;

c_typedef unsigned long uLong;

c_typedef Byte Bytef;

c_typedef void * voidpf;

c_typedef void * voidp;

c_typedef unsigned int z_crc_t;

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

c_proto extern int inflate(z_streamp strm, int flush);

c_proto extern int inflateEnd(z_streamp strm);

c_proto extern uLong crc32(uLong crc, const Bytef * buf, uInt len);

c_proto extern int inflateInit2_(z_streamp strm, int windowBits, const char * version, int stream_size);

c_proto extern const z_crc_t * get_crc_table(void);

c_typedef unsigned long ui64_t;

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

c_proto void fill_fopen64_filefunc(zlib_filefunc64_def * pzlib_filefunc_def);

c_struct zlib_filefunc64_32_def_s {
  zlib_filefunc64_def zfile_func64;
  open_file_func zopen32_file;
  tell_file_func ztell32_file;
  seek_file_func zseek32_file;
};

c_typedef struct zlib_filefunc64_32_def_s zlib_filefunc64_32_def;

c_proto voidpf call_zopen64(const zlib_filefunc64_32_def * pfilefunc, const void * filename, int mode);

c_proto long call_zseek64(const zlib_filefunc64_32_def * pfilefunc, voidpf filestream, ZPOS64_T offset, int origin);

c_proto ZPOS64_T call_ztell64(const zlib_filefunc64_32_def * pfilefunc, voidpf filestream);

c_proto void fill_zlib_filefunc64_32_def_from_filefunc32(zlib_filefunc64_32_def * p_filefunc64_32, const zlib_filefunc_def * p_filefunc32);

c_typedef voidp unzFile;

c_global extern const char unz_copyright[];

c_struct tm_unz_s {
  int tm_sec;
  int tm_min;
  int tm_hour;
  int tm_mday;
  int tm_mon;
  int tm_year;
};

c_typedef struct tm_unz_s tm_unz;

c_struct unz_global_info64_s {
  ZPOS64_T number_entry;
  uLong size_comment;
};

c_typedef struct unz_global_info64_s unz_global_info64;

c_struct unz_global_info_s {
  uLong number_entry;
  uLong size_comment;
};

c_typedef struct unz_global_info_s unz_global_info;

c_struct unz_file_info64_s {
  uLong version;
  uLong version_needed;
  uLong flag;
  uLong compression_method;
  uLong dosDate;
  uLong crc;
  ZPOS64_T compressed_size;
  ZPOS64_T uncompressed_size;
  uLong size_filename;
  uLong size_file_extra;
  uLong size_file_comment;
  uLong disk_num_start;
  uLong internal_fa;
  uLong external_fa;
  tm_unz tmu_date;
};

c_typedef struct unz_file_info64_s unz_file_info64;

c_struct unz_file_info_s {
  uLong version;
  uLong version_needed;
  uLong flag;
  uLong compression_method;
  uLong dosDate;
  uLong crc;
  uLong compressed_size;
  uLong uncompressed_size;
  uLong size_filename;
  uLong size_file_extra;
  uLong size_file_comment;
  uLong disk_num_start;
  uLong internal_fa;
  uLong external_fa;
  tm_unz tmu_date;
};

c_typedef struct unz_file_info_s unz_file_info;

c_proto extern int unzStringFileNameCompare(const char * fileName1, const char * fileName2, int iCaseSensitivity);

c_proto extern unzFile unzOpen(const char * path);

c_proto extern unzFile unzOpen64(const void * path);

c_proto extern unzFile unzOpen2(const char * path, zlib_filefunc_def * pzlib_filefunc_def);

c_proto extern unzFile unzOpen2_64(const void * path, zlib_filefunc64_def * pzlib_filefunc_def);

c_proto extern int unzClose(unzFile file);

c_proto extern int unzGetGlobalInfo(unzFile file, unz_global_info * pglobal_info);

c_proto extern int unzGetGlobalInfo64(unzFile file, unz_global_info64 * pglobal_info);

c_proto extern int unzGetGlobalComment(unzFile file, char * szComment, uLong uSizeBuf);

c_proto extern int unzGoToFirstFile(unzFile file);

c_proto extern int unzGoToNextFile(unzFile file);

c_proto extern int unzLocateFile(unzFile file, const char * szFileName, int iCaseSensitivity);

c_struct unz_file_pos_s {
  uLong pos_in_zip_directory;
  uLong num_of_file;
};

c_typedef struct unz_file_pos_s unz_file_pos;

c_proto extern int unzGetFilePos(unzFile file, unz_file_pos * file_pos);

c_proto extern int unzGoToFilePos(unzFile file, unz_file_pos * file_pos);

c_struct unz64_file_pos_s {
  ZPOS64_T pos_in_zip_directory;
  ZPOS64_T num_of_file;
};

c_typedef struct unz64_file_pos_s unz64_file_pos;

c_proto extern int unzGetFilePos64(unzFile file, unz64_file_pos * file_pos);

c_proto extern int unzGoToFilePos64(unzFile file, const unz64_file_pos * file_pos);

c_proto extern int unzGetCurrentFileInfo64(unzFile file, unz_file_info64 * pfile_info, char * szFileName, uLong fileNameBufferSize, void * extraField, uLong extraFieldBufferSize, char * szComment, uLong commentBufferSize);

c_proto extern int unzGetCurrentFileInfo(unzFile file, unz_file_info * pfile_info, char * szFileName, uLong fileNameBufferSize, void * extraField, uLong extraFieldBufferSize, char * szComment, uLong commentBufferSize);

c_proto extern ZPOS64_T unzGetCurrentFileZStreamPos64(unzFile file);

c_proto extern int unzOpenCurrentFile(unzFile file);

c_proto extern int unzOpenCurrentFilePassword(unzFile file, const char * password);

c_proto extern int unzOpenCurrentFile2(unzFile file, int * method, int * level, int raw);

c_proto extern int unzOpenCurrentFile3(unzFile file, int * method, int * level, int raw, const char * password);

c_proto extern int unzCloseCurrentFile(unzFile file);

c_proto extern int unzReadCurrentFile(unzFile file, voidp buf, unsigned int len);

c_proto extern off_t unztell(unzFile file);

c_proto extern ZPOS64_T unztell64(unzFile file);

c_proto extern int unzeof(unzFile file);

c_proto extern int unzGetLocalExtrafield(unzFile file, voidp buf, unsigned int len);

c_proto extern ZPOS64_T unzGetOffset64(unzFile file);

c_proto extern uLong unzGetOffset(unzFile file);

c_proto extern int unzSetOffset64(unzFile file, ZPOS64_T pos);

c_proto extern int unzSetOffset(unzFile file, uLong pos);

c_global const char unz_copyright[95] = " unzip 1.01 Copyright 1998-2004 Gilles Vollant - https://www.winimage.com/zLibDll/minizip.html";

c_struct unz_file_info64_internal_s {
  ZPOS64_T offset_curfile;
};

c_typedef struct unz_file_info64_internal_s unz_file_info64_internal;

c_typedef struct {
  char * read_buffer;
  z_stream stream;
  ZPOS64_T pos_in_zipfile;
  uLong stream_initialised;
  ZPOS64_T offset_local_extrafield;
  uInt size_local_extrafield;
  ZPOS64_T pos_local_extrafield;
  ZPOS64_T total_out_64;
  uLong crc32;
  uLong crc32_wait;
  ZPOS64_T rest_read_compressed;
  ZPOS64_T rest_read_uncompressed;
  zlib_filefunc64_32_def z_filefunc;
  voidpf filestream;
  uLong compression_method;
  ZPOS64_T byte_before_the_zipfile;
  int raw;
} file_in_zip64_read_info_s;

c_typedef struct {
  zlib_filefunc64_32_def z_filefunc;
  int is64bitOpenFunction;
  voidpf filestream;
  unz_global_info64 gi;
  ZPOS64_T byte_before_the_zipfile;
  ZPOS64_T num_file;
  ZPOS64_T pos_in_central_dir;
  ZPOS64_T current_file_ok;
  ZPOS64_T central_pos;
  ZPOS64_T size_central_dir;
  ZPOS64_T offset_central_dir;
  unz_file_info64 cur_file_info;
  unz_file_info64_internal cur_file_info_internal;
  file_in_zip64_read_info_s * pfile_in_zip_read;
  int encrypted;
  int isZip64;
  unsigned long keys[3];
  const z_crc_t * pcrc_32_tab;
} unz64_s;

c_fn static int decrypt_byte(unsigned long * pkeys, const z_crc_t * pcrc_32_tab) {
  unsigned int temp;
  (void)pcrc_32_tab;
  temp = ((unsigned int)(*(pkeys + 2)) & 65535) | 2;
  return (int)(((temp * (temp ^ 1)) >> 8) & 255);
}

c_fn static int update_keys(unsigned long * pkeys, const z_crc_t * pcrc_32_tab, int c) {
  (*(pkeys + 0)) = ((*(pcrc_32_tab + (((int)((*(pkeys + 0))) ^ (c)) & 255))) ^ (((*(pkeys + 0))) >> 8));
  (*(pkeys + 1)) += (*(pkeys + 0)) & 255;
  (*(pkeys + 1)) = (*(pkeys + 1)) * 134775813L + 1;
  {
    int keyshift = (int)((*(pkeys + 1)) >> 24);
    (*(pkeys + 2)) = ((*(pcrc_32_tab + (((int)((*(pkeys + 2))) ^ (keyshift)) & 255))) ^ (((*(pkeys + 2))) >> 8));
  }
  return c;
}

c_fn static void init_keys(const char * passwd, unsigned long * pkeys, const z_crc_t * pcrc_32_tab) {
  *(pkeys + 0) = 305419896L;
  *(pkeys + 1) = 591751049L;
  *(pkeys + 2) = 878082192L;
  while (*passwd != '\x00') {
    update_keys(pkeys, pcrc_32_tab, (int)*passwd);
    passwd++;
  }
}

c_fn static int unz64local_getShort(const zlib_filefunc64_32_def * pzlib_filefunc_def, voidpf filestream, uLong * pX) {
  unsigned char c[2];
  int err = (int)((*((*pzlib_filefunc_def).zfile_func64.zread_file))((*pzlib_filefunc_def).zfile_func64.opaque, filestream, c, 2));
  if (err == 2) {
    *pX = c[0] | ((uLong)c[1] << 8);
    return (0);
  } else {
    *pX = 0;
    if (((*((*pzlib_filefunc_def).zfile_func64.zerror_file))((*pzlib_filefunc_def).zfile_func64.opaque, filestream)))
      return ((-1));
    else
      return (0);
  }
}

c_fn static int unz64local_getLong(const zlib_filefunc64_32_def * pzlib_filefunc_def, voidpf filestream, uLong * pX) {
  unsigned char c[4];
  int err = (int)((*((*pzlib_filefunc_def).zfile_func64.zread_file))((*pzlib_filefunc_def).zfile_func64.opaque, filestream, c, 4));
  if (err == 4) {
    *pX = c[0] | ((uLong)c[1] << 8) | ((uLong)c[2] << 16) | ((uLong)c[3] << 24);
    return (0);
  } else {
    *pX = 0;
    if (((*((*pzlib_filefunc_def).zfile_func64.zerror_file))((*pzlib_filefunc_def).zfile_func64.opaque, filestream)))
      return ((-1));
    else
      return (0);
  }
}

c_fn static int unz64local_getLong64(const zlib_filefunc64_32_def * pzlib_filefunc_def, voidpf filestream, ZPOS64_T * pX) {
  unsigned char c[8];
  int err = (int)((*((*pzlib_filefunc_def).zfile_func64.zread_file))((*pzlib_filefunc_def).zfile_func64.opaque, filestream, c, 8));
  if (err == 8) {
    *pX = c[0] | ((ZPOS64_T)c[1] << 8) | ((ZPOS64_T)c[2] << 16) | ((ZPOS64_T)c[3] << 24) | ((ZPOS64_T)c[4] << 32) | ((ZPOS64_T)c[5] << 40) | ((ZPOS64_T)c[6] << 48) | ((ZPOS64_T)c[7] << 56);
    return (0);
  } else {
    *pX = 0;
    if (((*((*pzlib_filefunc_def).zfile_func64.zerror_file))((*pzlib_filefunc_def).zfile_func64.opaque, filestream)))
      return ((-1));
    else
      return (0);
  }
}

c_fn static int strcmpcasenosensitive_internal(const char * fileName1, const char * fileName2) {
  for (; ; ) {
    char c1 = *(fileName1++);
    char c2 = *(fileName2++);
    if ((c1 >= 'a') && (c1 <= 'z'))
      c1 -= 32;
    if ((c2 >= 'a') && (c2 <= 'z'))
      c2 -= 32;
    if (c1 == '\x00')
      return ((c2 == '\x00') ? 0 : -1);
    if (c2 == '\x00')
      return 1;
    if (c1 < c2)
      return -1;
    if (c1 > c2)
      return 1;
  }
}

c_fn extern int unzStringFileNameCompare(const char * fileName1, const char * fileName2, int iCaseSensitivity) {
  if (iCaseSensitivity == 0)
    iCaseSensitivity = 1;
  if (iCaseSensitivity == 1)
    return strcmp(fileName1, fileName2);
  return strcmpcasenosensitive_internal(fileName1, fileName2);
}

c_fn static ZPOS64_T unz64local_SearchCentralDir(const zlib_filefunc64_32_def * pzlib_filefunc_def, voidpf filestream) {
  unsigned char * buf;
  ZPOS64_T uSizeFile;
  ZPOS64_T uBackRead;
  ZPOS64_T uMaxBack = 65535 + 22;
  ZPOS64_T uPosFound = ((ZPOS64_T)(-1));
  if ((call_zseek64((&(*pzlib_filefunc_def)), (filestream), (0), ((2)))) != 0)
    return ((ZPOS64_T)(-1));
  uSizeFile = (call_ztell64((&(*pzlib_filefunc_def)), (filestream)));
  if (uMaxBack > uSizeFile)
    uMaxBack = uSizeFile;
  buf = (unsigned char *)(malloc((1024) + 4));
  if (buf == ((void *)0))
    return ((ZPOS64_T)(-1));
  uBackRead = 4;
  while (uBackRead < uMaxBack) {
    uLong uReadSize;
    ZPOS64_T uReadPos;
    int i;
    if (uBackRead + (1024) > uMaxBack)
      uBackRead = uMaxBack;
    else
      uBackRead += (1024);
    uReadPos = uSizeFile - uBackRead;
    uReadSize = (((1024) + 4) < (uSizeFile - uReadPos)) ? ((1024) + 4) : (uLong)(uSizeFile - uReadPos);
    if ((call_zseek64((&(*pzlib_filefunc_def)), (filestream), (uReadPos), ((0)))) != 0)
      break;
    if (((*((*pzlib_filefunc_def).zfile_func64.zread_file))((*pzlib_filefunc_def).zfile_func64.opaque, filestream, buf, uReadSize)) != uReadSize)
      break;
    for (i = (int)uReadSize - 4; i >= 0; .-i)
      if (((*(buf + i)) == 80) && ((*(buf + i + 1)) == 75) && ((*(buf + i + 2)) == 5) && ((*(buf + i + 3)) == 6)) {
        uPosFound = uReadPos + (unsigned int)i;
        break;
      }
    if (uPosFound != ((ZPOS64_T)(-1)))
      break;
  }
  free(buf);
  return uPosFound;
}

c_fn static ZPOS64_T unz64local_SearchCentralDir64(const zlib_filefunc64_32_def * pzlib_filefunc_def, voidpf filestream, ZPOS64_T centralDirPos) {
  ZPOS64_T uPosFound;
  uLong uL;
  ZPOS64_T relativeOffset;
  if (centralDirPos == ((ZPOS64_T)(-1)) || centralDirPos < 20)
    return ((ZPOS64_T)(-1));
  uPosFound = centralDirPos - 20;
  if ((call_zseek64((&(*pzlib_filefunc_def)), (filestream), (uPosFound), ((0)))) != 0)
    return ((ZPOS64_T)(-1));
  if (unz64local_getLong(pzlib_filefunc_def, filestream, &uL) != (0) || uL != 117853008)
    return ((ZPOS64_T)(-1));
  if (unz64local_getLong(pzlib_filefunc_def, filestream, &uL) != (0))
    return ((ZPOS64_T)(-1));
  if (uL != 0)
    return ((ZPOS64_T)(-1));
  if (unz64local_getLong64(pzlib_filefunc_def, filestream, &relativeOffset) != (0))
    return ((ZPOS64_T)(-1));
  if (unz64local_getLong(pzlib_filefunc_def, filestream, &uL) != (0))
    return ((ZPOS64_T)(-1));
  if (uL != 1)
    return ((ZPOS64_T)(-1));
  if ((call_zseek64((&(*pzlib_filefunc_def)), (filestream), (relativeOffset), ((0)))) != 0)
    return ((ZPOS64_T)(-1));
  if (unz64local_getLong(pzlib_filefunc_def, filestream, &uL) != (0))
    return ((ZPOS64_T)(-1));
  if (uL != 101075792)
    return ((ZPOS64_T)(-1));
  return relativeOffset;
}

c_fn static unzFile unzOpenInternal(const void * path, zlib_filefunc64_32_def * pzlib_filefunc64_32_def, int is64bitOpenFunction) {
  unz64_s us;
  unz64_s * s;
  ZPOS64_T central_pos;
  ZPOS64_T central_pos64;
  uLong uL;
  uLong number_disk;
  uLong number_disk_with_CD;
  ZPOS64_T number_entry_CD;
  int err = (0);
  if (unz_copyright[0] != ' ')
    return ((void *)0);
  us.z_filefunc.zseek32_file = ((void *)0);
  us.z_filefunc.ztell32_file = ((void *)0);
  if (pzlib_filefunc64_32_def == ((void *)0))
    fill_fopen64_filefunc(&us.z_filefunc.zfile_func64);
  else
    us.z_filefunc = *pzlib_filefunc64_32_def;
  us.is64bitOpenFunction = is64bitOpenFunction;
  us.filestream = (call_zopen64((&(us.z_filefunc)), (path), ((1) | (4))));
  if (us.filestream == ((void *)0))
    return ((void *)0);
  central_pos = unz64local_SearchCentralDir(&us.z_filefunc, us.filestream);
  central_pos64 = unz64local_SearchCentralDir64(&us.z_filefunc, us.filestream, central_pos);
  if (central_pos64 != ((ZPOS64_T)(-1))) {
    uLong uS;
    ZPOS64_T uL64;
    central_pos = central_pos64;
    us.isZip64 = 1;
    if ((call_zseek64((&(us.z_filefunc)), (us.filestream), (central_pos), ((0)))) != 0)
      err = ((-1));
    if (unz64local_getLong(&us.z_filefunc, us.filestream, &uL) != (0))
      err = ((-1));
    if (unz64local_getLong64(&us.z_filefunc, us.filestream, &uL64) != (0))
      err = ((-1));
    if (unz64local_getShort(&us.z_filefunc, us.filestream, &uS) != (0))
      err = ((-1));
    if (unz64local_getShort(&us.z_filefunc, us.filestream, &uS) != (0))
      err = ((-1));
    if (unz64local_getLong(&us.z_filefunc, us.filestream, &number_disk) != (0))
      err = ((-1));
    if (unz64local_getLong(&us.z_filefunc, us.filestream, &number_disk_with_CD) != (0))
      err = ((-1));
    if (unz64local_getLong64(&us.z_filefunc, us.filestream, &us.gi.number_entry) != (0))
      err = ((-1));
    if (unz64local_getLong64(&us.z_filefunc, us.filestream, &number_entry_CD) != (0))
      err = ((-1));
    if ((number_entry_CD != us.gi.number_entry) || (number_disk_with_CD != 0) || (number_disk != 0))
      err = (-103);
    if (unz64local_getLong64(&us.z_filefunc, us.filestream, &us.size_central_dir) != (0))
      err = ((-1));
    if (unz64local_getLong64(&us.z_filefunc, us.filestream, &us.offset_central_dir) != (0))
      err = ((-1));
    us.gi.size_comment = 0;
  } else {
    if (central_pos == ((ZPOS64_T)(-1)))
      err = ((-1));
    us.isZip64 = 0;
    if ((call_zseek64((&(us.z_filefunc)), (us.filestream), (central_pos), ((0)))) != 0)
      err = ((-1));
    if (unz64local_getLong(&us.z_filefunc, us.filestream, &uL) != (0))
      err = ((-1));
    if (unz64local_getShort(&us.z_filefunc, us.filestream, &number_disk) != (0))
      err = ((-1));
    if (unz64local_getShort(&us.z_filefunc, us.filestream, &number_disk_with_CD) != (0))
      err = ((-1));
    if (unz64local_getShort(&us.z_filefunc, us.filestream, &uL) != (0))
      err = ((-1));
    us.gi.number_entry = uL;
    if (unz64local_getShort(&us.z_filefunc, us.filestream, &uL) != (0))
      err = ((-1));
    number_entry_CD = uL;
    if ((number_entry_CD != us.gi.number_entry) || (number_disk_with_CD != 0) || (number_disk != 0))
      err = (-103);
    if (unz64local_getLong(&us.z_filefunc, us.filestream, &uL) != (0))
      err = ((-1));
    us.size_central_dir = uL;
    if (unz64local_getLong(&us.z_filefunc, us.filestream, &uL) != (0))
      err = ((-1));
    us.offset_central_dir = uL;
    if (unz64local_getShort(&us.z_filefunc, us.filestream, &us.gi.size_comment) != (0))
      err = ((-1));
  }
  if ((central_pos < us.offset_central_dir + us.size_central_dir) && (err == (0)))
    err = (-103);
  if (err != (0)) {
    ((*((us.z_filefunc).zfile_func64.zclose_file))((us.z_filefunc).zfile_func64.opaque, us.filestream));
    return ((void *)0);
  }
  us.byte_before_the_zipfile = central_pos - (us.offset_central_dir + us.size_central_dir);
  us.central_pos = central_pos;
  us.pfile_in_zip_read = ((void *)0);
  us.encrypted = 0;
  s = (unz64_s *)(malloc((sizeof(unz64_s))));
  if (s != ((void *)0)) {
    *s = us;
    unzGoToFirstFile((unzFile)s);
  }
  return (unzFile)s;
}

c_fn extern unzFile unzOpen2(const char * path, zlib_filefunc_def * pzlib_filefunc32_def) {
  if (pzlib_filefunc32_def != ((void *)0)) {
    zlib_filefunc64_32_def zlib_filefunc64_32_def_fill;
    fill_zlib_filefunc64_32_def_from_filefunc32(&zlib_filefunc64_32_def_fill, pzlib_filefunc32_def);
    return unzOpenInternal(path, &zlib_filefunc64_32_def_fill, 0);
  } else
    return unzOpenInternal(path, ((void *)0), 0);
}

c_fn extern unzFile unzOpen2_64(const void * path, zlib_filefunc64_def * pzlib_filefunc_def) {
  if (pzlib_filefunc_def != ((void *)0)) {
    zlib_filefunc64_32_def zlib_filefunc64_32_def_fill;
    zlib_filefunc64_32_def_fill.zfile_func64 = *pzlib_filefunc_def;
    zlib_filefunc64_32_def_fill.zopen32_file = ((void *)0);
    zlib_filefunc64_32_def_fill.ztell32_file = ((void *)0);
    zlib_filefunc64_32_def_fill.zseek32_file = ((void *)0);
    return unzOpenInternal(path, &zlib_filefunc64_32_def_fill, 1);
  } else
    return unzOpenInternal(path, ((void *)0), 1);
}

c_fn extern unzFile unzOpen(const char * path) {
  return unzOpenInternal(path, ((void *)0), 0);
}

c_fn extern unzFile unzOpen64(const void * path) {
  return unzOpenInternal(path, ((void *)0), 1);
}

c_fn extern int unzClose(unzFile file) {
  unz64_s * s;
  if (file == ((void *)0))
    return (-102);
  s = (unz64_s *)file;
  if (s->pfile_in_zip_read != ((void *)0))
    unzCloseCurrentFile(file);
  ((*((s->z_filefunc).zfile_func64.zclose_file))((s->z_filefunc).zfile_func64.opaque, s->filestream));
  free(s);
  return (0);
}

c_fn extern int unzGetGlobalInfo64(unzFile file, unz_global_info64 * pglobal_info) {
  unz64_s * s;
  if (file == ((void *)0))
    return (-102);
  s = (unz64_s *)file;
  *pglobal_info = s->gi;
  return (0);
}

c_fn extern int unzGetGlobalInfo(unzFile file, unz_global_info * pglobal_info32) {
  unz64_s * s;
  if (file == ((void *)0))
    return (-102);
  s = (unz64_s *)file;
  pglobal_info32->number_entry = (uLong)s->gi.number_entry;
  pglobal_info32->size_comment = s->gi.size_comment;
  return (0);
}

c_fn static void unz64local_DosDateToTmuDate(ZPOS64_T ulDosDate, tm_unz * ptm) {
  ZPOS64_T uDate;
  uDate = (ZPOS64_T)(ulDosDate >> 16);
  ptm->tm_mday = (int)(uDate & 31);
  ptm->tm_mon = (int)((((uDate) & 480) / 32) - 1);
  ptm->tm_year = (int)(((uDate & 65024) / 512) + 1980);
  ptm->tm_hour = (int)((ulDosDate & 63488) / 2048);
  ptm->tm_min = (int)((ulDosDate & 2016) / 32);
  ptm->tm_sec = (int)(2 * (ulDosDate & 31));
}

c_fn static int unz64local_GetCurrentFileInfoInternal(unzFile file, unz_file_info64 * pfile_info, unz_file_info64_internal * pfile_info_internal, char * szFileName, uLong fileNameBufferSize, void * extraField, uLong extraFieldBufferSize, char * szComment, uLong commentBufferSize) {
  unz64_s * s;
  unz_file_info64 file_info;
  unz_file_info64_internal file_info_internal;
  int err = (0);
  uLong uMagic;
  long lSeek = 0;
  uLong uL;
  unsigned int zip64_required;
  unsigned int zip64_consumed = 0;
  if (file == ((void *)0))
    return (-102);
  s = (unz64_s *)file;
  if ((call_zseek64((&(s->z_filefunc)), (s->filestream), (s->pos_in_central_dir + s->byte_before_the_zipfile), ((0)))) != 0)
    err = ((-1));
  if (err == (0)) {
    if (unz64local_getLong(&s->z_filefunc, s->filestream, &uMagic) != (0))
      err = ((-1));
    else
      if (uMagic != 33639248)
        err = (-103);
  }
  if (unz64local_getShort(&s->z_filefunc, s->filestream, &file_info.version) != (0))
    err = ((-1));
  if (unz64local_getShort(&s->z_filefunc, s->filestream, &file_info.version_needed) != (0))
    err = ((-1));
  if (unz64local_getShort(&s->z_filefunc, s->filestream, &file_info.flag) != (0))
    err = ((-1));
  if (unz64local_getShort(&s->z_filefunc, s->filestream, &file_info.compression_method) != (0))
    err = ((-1));
  if (unz64local_getLong(&s->z_filefunc, s->filestream, &file_info.dosDate) != (0))
    err = ((-1));
  unz64local_DosDateToTmuDate(file_info.dosDate, &file_info.tmu_date);
  if (unz64local_getLong(&s->z_filefunc, s->filestream, &file_info.crc) != (0))
    err = ((-1));
  if (unz64local_getLong(&s->z_filefunc, s->filestream, &uL) != (0))
    err = ((-1));
  file_info.compressed_size = uL;
  if (unz64local_getLong(&s->z_filefunc, s->filestream, &uL) != (0))
    err = ((-1));
  file_info.uncompressed_size = uL;
  if (unz64local_getShort(&s->z_filefunc, s->filestream, &file_info.size_filename) != (0))
    err = ((-1));
  if (unz64local_getShort(&s->z_filefunc, s->filestream, &file_info.size_file_extra) != (0))
    err = ((-1));
  if (unz64local_getShort(&s->z_filefunc, s->filestream, &file_info.size_file_comment) != (0))
    err = ((-1));
  if (unz64local_getShort(&s->z_filefunc, s->filestream, &file_info.disk_num_start) != (0))
    err = ((-1));
  if (unz64local_getShort(&s->z_filefunc, s->filestream, &file_info.internal_fa) != (0))
    err = ((-1));
  if (unz64local_getLong(&s->z_filefunc, s->filestream, &file_info.external_fa) != (0))
    err = ((-1));
  if (unz64local_getLong(&s->z_filefunc, s->filestream, &uL) != (0))
    err = ((-1));
  file_info_internal.offset_curfile = uL;
  if (err != (0))
    return err;
  zip64_required = (file_info.uncompressed_size == (4294967295U) ? 1U : 0U) | (file_info.compressed_size == (4294967295U) ? 2U : 0U) | (file_info_internal.offset_curfile == (4294967295U) ? 4U : 0U) | (file_info.disk_num_start == 65535 ? 8U : 0U);
  lSeek += file_info.size_filename;
  if ((err == (0)) && (szFileName != ((void *)0))) {
    uLong uSizeRead;
    if (file_info.size_filename < fileNameBufferSize) {
      *(szFileName + file_info.size_filename) = '\x00';
      uSizeRead = file_info.size_filename;
    } else
      uSizeRead = fileNameBufferSize;
    if ((file_info.size_filename > 0) && (fileNameBufferSize > 0))
      if (((*((s->z_filefunc).zfile_func64.zread_file))((s->z_filefunc).zfile_func64.opaque, s->filestream, szFileName, uSizeRead)) != uSizeRead)
        err = ((-1));
    lSeek -= uSizeRead;
  }
  if ((err == (0)) && (extraField != ((void *)0))) {
    ZPOS64_T uSizeRead;
    if (file_info.size_file_extra < extraFieldBufferSize)
      uSizeRead = file_info.size_file_extra;
    else
      uSizeRead = extraFieldBufferSize;
    if (lSeek != 0) {
      if ((call_zseek64((&(s->z_filefunc)), (s->filestream), ((ZPOS64_T)lSeek), ((1)))) == 0)
        lSeek = 0;
      else
        err = ((-1));
    }
    if ((file_info.size_file_extra > 0) && (extraFieldBufferSize > 0))
      if (((*((s->z_filefunc).zfile_func64.zread_file))((s->z_filefunc).zfile_func64.opaque, s->filestream, extraField, (uLong)uSizeRead)) != uSizeRead)
        err = ((-1));
    lSeek += file_info.size_file_extra - (uLong)uSizeRead;
  } else
    lSeek += file_info.size_file_extra;
  if ((err == (0)) && (file_info.size_file_extra != 0)) {
    uLong acc = 0;
    lSeek -= file_info.size_file_extra;
    if (lSeek != 0) {
      if ((call_zseek64((&(s->z_filefunc)), (s->filestream), ((ZPOS64_T)lSeek), ((1)))) == 0)
        lSeek = 0;
      else
        err = ((-1));
    }
    while (acc < file_info.size_file_extra) {
      uLong headerId;
      uLong dataSize;
      uLong used = 0;
      uLong remaining = file_info.size_file_extra - acc;
      if (remaining < 4)
        return (-103);
      if (unz64local_getShort(&s->z_filefunc, s->filestream, &headerId) != (0) || unz64local_getShort(&s->z_filefunc, s->filestream, &dataSize) != (0))
        return ((-1));
      remaining -= 4;
      if (dataSize > remaining)
        return (-103);
      if (headerId == 1) {
        if ((zip64_required & 1U) && !(zip64_consumed & 1U)) {
          if (dataSize - used < 8)
            return (-103);
          if (unz64local_getLong64(&s->z_filefunc, s->filestream, &file_info.uncompressed_size) != (0))
            return ((-1));
          used += 8;
          zip64_consumed |= 1U;
        }
        if ((zip64_required & 2U) && !(zip64_consumed & 2U)) {
          if (dataSize - used < 8)
            return (-103);
          if (unz64local_getLong64(&s->z_filefunc, s->filestream, &file_info.compressed_size) != (0))
            return ((-1));
          used += 8;
          zip64_consumed |= 2U;
        }
        if ((zip64_required & 4U) && !(zip64_consumed & 4U)) {
          if (dataSize - used < 8)
            return (-103);
          if (unz64local_getLong64(&s->z_filefunc, s->filestream, &file_info_internal.offset_curfile) != (0))
            return ((-1));
          used += 8;
          zip64_consumed |= 4U;
        }
        if ((zip64_required & 8U) && !(zip64_consumed & 8U)) {
          if (dataSize - used < 4)
            return (-103);
          if (unz64local_getLong(&s->z_filefunc, s->filestream, &file_info.disk_num_start) != (0))
            return ((-1));
          used += 4;
          zip64_consumed |= 8U;
        }
      }
      if (used < dataSize && (call_zseek64((&(s->z_filefunc)), (s->filestream), (dataSize - used), ((1)))) != 0)
        return ((-1));
      acc += 4 + dataSize;
    }
  }
  if ((err == (0)) && (szComment != ((void *)0))) {
    uLong uSizeRead;
    if (file_info.size_file_comment < commentBufferSize) {
      *(szComment + file_info.size_file_comment) = '\x00';
      uSizeRead = file_info.size_file_comment;
    } else
      uSizeRead = commentBufferSize;
    if (lSeek != 0) {
      if ((call_zseek64((&(s->z_filefunc)), (s->filestream), ((ZPOS64_T)lSeek), ((1)))) == 0)
        lSeek = 0;
      else
        err = ((-1));
    }
    if ((file_info.size_file_comment > 0) && (commentBufferSize > 0))
      if (((*((s->z_filefunc).zfile_func64.zread_file))((s->z_filefunc).zfile_func64.opaque, s->filestream, szComment, uSizeRead)) != uSizeRead)
        err = ((-1));
    lSeek += file_info.size_file_comment - uSizeRead;
  } else
    lSeek += file_info.size_file_comment;
  if ((err == (0)) && (pfile_info != ((void *)0)))
    *pfile_info = file_info;
  if ((err == (0)) && (pfile_info_internal != ((void *)0)))
    *pfile_info_internal = file_info_internal;
  return err;
}

c_fn extern int unzGetCurrentFileInfo64(unzFile file, unz_file_info64 * pfile_info, char * szFileName, uLong fileNameBufferSize, void * extraField, uLong extraFieldBufferSize, char * szComment, uLong commentBufferSize) {
  return unz64local_GetCurrentFileInfoInternal(file, pfile_info, ((void *)0), szFileName, fileNameBufferSize, extraField, extraFieldBufferSize, szComment, commentBufferSize);
}

c_fn extern int unzGetCurrentFileInfo(unzFile file, unz_file_info * pfile_info, char * szFileName, uLong fileNameBufferSize, void * extraField, uLong extraFieldBufferSize, char * szComment, uLong commentBufferSize) {
  int err;
  unz_file_info64 file_info64;
  err = unz64local_GetCurrentFileInfoInternal(file, &file_info64, ((void *)0), szFileName, fileNameBufferSize, extraField, extraFieldBufferSize, szComment, commentBufferSize);
  if ((err == (0)) && (pfile_info != ((void *)0))) {
    pfile_info->version = file_info64.version;
    pfile_info->version_needed = file_info64.version_needed;
    pfile_info->flag = file_info64.flag;
    pfile_info->compression_method = file_info64.compression_method;
    pfile_info->dosDate = file_info64.dosDate;
    pfile_info->crc = file_info64.crc;
    pfile_info->size_filename = file_info64.size_filename;
    pfile_info->size_file_extra = file_info64.size_file_extra;
    pfile_info->size_file_comment = file_info64.size_file_comment;
    pfile_info->disk_num_start = file_info64.disk_num_start;
    pfile_info->internal_fa = file_info64.internal_fa;
    pfile_info->external_fa = file_info64.external_fa;
    pfile_info->tmu_date = file_info64.tmu_date;
    pfile_info->compressed_size = (uLong)file_info64.compressed_size;
    pfile_info->uncompressed_size = (uLong)file_info64.uncompressed_size;
  }
  return err;
}

c_fn extern int unzGoToFirstFile(unzFile file) {
  int err = (0);
  unz64_s * s;
  if (file == ((void *)0))
    return (-102);
  s = (unz64_s *)file;
  s->pos_in_central_dir = s->offset_central_dir;
  s->num_file = 0;
  err = unz64local_GetCurrentFileInfoInternal(file, &s->cur_file_info, &s->cur_file_info_internal, ((void *)0), 0, ((void *)0), 0, ((void *)0), 0);
  s->current_file_ok = (err == (0));
  return err;
}

c_fn extern int unzGoToNextFile(unzFile file) {
  unz64_s * s;
  int err;
  if (file == ((void *)0))
    return (-102);
  s = (unz64_s *)file;
  if (!s->current_file_ok)
    return (-100);
  if (s->gi.number_entry != 65535)
    if (s->num_file + 1 == s->gi.number_entry)
      return (-100);
  s->pos_in_central_dir += (46) + s->cur_file_info.size_filename + s->cur_file_info.size_file_extra + s->cur_file_info.size_file_comment;
  s->num_file++;
  err = unz64local_GetCurrentFileInfoInternal(file, &s->cur_file_info, &s->cur_file_info_internal, ((void *)0), 0, ((void *)0), 0, ((void *)0), 0);
  s->current_file_ok = (err == (0));
  return err;
}

c_fn extern int unzLocateFile(unzFile file, const char * szFileName, int iCaseSensitivity) {
  unz64_s * s;
  int err;
  unz_file_info64 cur_file_infoSaved;
  unz_file_info64_internal cur_file_info_internalSaved;
  ZPOS64_T num_fileSaved;
  ZPOS64_T pos_in_central_dirSaved;
  if (file == ((void *)0))
    return (-102);
  if (strlen(szFileName) >= (256))
    return (-102);
  s = (unz64_s *)file;
  if (!s->current_file_ok)
    return (-100);
  num_fileSaved = s->num_file;
  pos_in_central_dirSaved = s->pos_in_central_dir;
  cur_file_infoSaved = s->cur_file_info;
  cur_file_info_internalSaved = s->cur_file_info_internal;
  err = unzGoToFirstFile(file);
  while (err == (0)) {
    char szCurrentFileName[257];
    err = unzGetCurrentFileInfo64(file, ((void *)0), szCurrentFileName, (sizeof((szCurrentFileName))) - 1, ((void *)0), 0, ((void *)0), 0);
    if (err == (0)) {
      if (unzStringFileNameCompare(szCurrentFileName, szFileName, iCaseSensitivity) == 0)
        return (0);
      err = unzGoToNextFile(file);
    }
  }
  s->num_file = num_fileSaved;
  s->pos_in_central_dir = pos_in_central_dirSaved;
  s->cur_file_info = cur_file_infoSaved;
  s->cur_file_info_internal = cur_file_info_internalSaved;
  return err;
}

c_fn extern int unzGetFilePos64(unzFile file, unz64_file_pos * file_pos) {
  unz64_s * s;
  if (file == ((void *)0) || file_pos == ((void *)0))
    return (-102);
  s = (unz64_s *)file;
  if (!s->current_file_ok)
    return (-100);
  file_pos->pos_in_zip_directory = s->pos_in_central_dir;
  file_pos->num_of_file = s->num_file;
  return (0);
}

c_fn extern int unzGetFilePos(unzFile file, unz_file_pos * file_pos) {
  unz64_file_pos file_pos64;
  int err = unzGetFilePos64(file, &file_pos64);
  if (err == (0)) {
    file_pos->pos_in_zip_directory = (uLong)file_pos64.pos_in_zip_directory;
    file_pos->num_of_file = (uLong)file_pos64.num_of_file;
  }
  return err;
}

c_fn extern int unzGoToFilePos64(unzFile file, const unz64_file_pos * file_pos) {
  unz64_s * s;
  int err;
  if (file == ((void *)0) || file_pos == ((void *)0))
    return (-102);
  s = (unz64_s *)file;
  s->pos_in_central_dir = file_pos->pos_in_zip_directory;
  s->num_file = file_pos->num_of_file;
  err = unz64local_GetCurrentFileInfoInternal(file, &s->cur_file_info, &s->cur_file_info_internal, ((void *)0), 0, ((void *)0), 0, ((void *)0), 0);
  s->current_file_ok = (err == (0));
  return err;
}

c_fn extern int unzGoToFilePos(unzFile file, unz_file_pos * file_pos) {
  unz64_file_pos file_pos64;
  if (file_pos == ((void *)0))
    return (-102);
  file_pos64.pos_in_zip_directory = file_pos->pos_in_zip_directory;
  file_pos64.num_of_file = file_pos->num_of_file;
  return unzGoToFilePos64(file, &file_pos64);
}

c_fn static int unz64local_CheckCurrentFileCoherencyHeader(unz64_s * s, uInt * piSizeVar, ZPOS64_T * poffset_local_extrafield, uInt * psize_local_extrafield) {
  uLong uMagic;
  uLong uData;
  uLong uFlags;
  uLong size_filename;
  uLong size_extra_field;
  int err = (0);
  *piSizeVar = 0;
  *poffset_local_extrafield = 0;
  *psize_local_extrafield = 0;
  if ((call_zseek64((&(s->z_filefunc)), (s->filestream), (s->cur_file_info_internal.offset_curfile + s->byte_before_the_zipfile), ((0)))) != 0)
    return ((-1));
  if (err == (0)) {
    if (unz64local_getLong(&s->z_filefunc, s->filestream, &uMagic) != (0))
      err = ((-1));
    else
      if (uMagic != 67324752)
        err = (-103);
  }
  if (unz64local_getShort(&s->z_filefunc, s->filestream, &uData) != (0))
    err = ((-1));
  if (unz64local_getShort(&s->z_filefunc, s->filestream, &uFlags) != (0))
    err = ((-1));
  if (unz64local_getShort(&s->z_filefunc, s->filestream, &uData) != (0))
    err = ((-1));
  else
    if ((err == (0)) && (uData != s->cur_file_info.compression_method))
      err = (-103);
  if ((err == (0)) && (s->cur_file_info.compression_method != 0) && (s->cur_file_info.compression_method != 12) && (s->cur_file_info.compression_method != 8))
    err = (-103);
  if (unz64local_getLong(&s->z_filefunc, s->filestream, &uData) != (0))
    err = ((-1));
  if (unz64local_getLong(&s->z_filefunc, s->filestream, &uData) != (0))
    err = ((-1));
  else
    if ((err == (0)) && (uData != s->cur_file_info.crc) && ((uFlags & 8) == 0))
      err = (-103);
  if (unz64local_getLong(&s->z_filefunc, s->filestream, &uData) != (0))
    err = ((-1));
  else
    if (uData != 4294967295U && (err == (0)) && (uData != s->cur_file_info.compressed_size) && ((uFlags & 8) == 0))
      err = (-103);
  if (unz64local_getLong(&s->z_filefunc, s->filestream, &uData) != (0))
    err = ((-1));
  else
    if (uData != 4294967295U && (err == (0)) && (uData != s->cur_file_info.uncompressed_size) && ((uFlags & 8) == 0))
      err = (-103);
  if (unz64local_getShort(&s->z_filefunc, s->filestream, &size_filename) != (0))
    err = ((-1));
  else
    if ((err == (0)) && (size_filename != s->cur_file_info.size_filename))
      err = (-103);
  *piSizeVar += (uInt)size_filename;
  if (unz64local_getShort(&s->z_filefunc, s->filestream, &size_extra_field) != (0))
    err = ((-1));
  *poffset_local_extrafield = s->cur_file_info_internal.offset_curfile + (30) + size_filename;
  *psize_local_extrafield = (uInt)size_extra_field;
  *piSizeVar += (uInt)size_extra_field;
  return err;
}

c_fn extern int unzOpenCurrentFile3(unzFile file, int * method, int * level, int raw, const char * password) {
  int err = (0);
  uInt iSizeVar;
  unz64_s * s;
  file_in_zip64_read_info_s * pfile_in_zip_read_info;
  ZPOS64_T offset_local_extrafield;
  uInt size_local_extrafield;
  char source[12];
  if (file == ((void *)0))
    return (-102);
  s = (unz64_s *)file;
  if (!s->current_file_ok)
    return (-102);
  if (s->pfile_in_zip_read != ((void *)0))
    unzCloseCurrentFile(file);
  if (unz64local_CheckCurrentFileCoherencyHeader(s, &iSizeVar, &offset_local_extrafield, &size_local_extrafield) != (0))
    return (-103);
  pfile_in_zip_read_info = (file_in_zip64_read_info_s *)(malloc((sizeof(file_in_zip64_read_info_s))));
  if (pfile_in_zip_read_info == ((void *)0))
    return (-104);
  pfile_in_zip_read_info->read_buffer = (char *)(malloc((16384)));
  pfile_in_zip_read_info->offset_local_extrafield = offset_local_extrafield;
  pfile_in_zip_read_info->size_local_extrafield = size_local_extrafield;
  pfile_in_zip_read_info->pos_local_extrafield = 0;
  pfile_in_zip_read_info->raw = raw;
  if (pfile_in_zip_read_info->read_buffer == ((void *)0)) {
    free(pfile_in_zip_read_info);
    return (-104);
  }
  pfile_in_zip_read_info->stream_initialised = 0;
  if (method != ((void *)0))
    *method = (int)s->cur_file_info.compression_method;
  if (level != ((void *)0)) {
    *level = 6;
    switch (s->cur_file_info.flag & 6) {
    case 6:
      *level = 1;
    break;
    case 4:
      *level = 2;
    break;
    case 2:
      *level = 9;
    break;
    }
  }
  if ((s->cur_file_info.compression_method != 0) && (s->cur_file_info.compression_method != 12) && (s->cur_file_info.compression_method != 8))
    err = (-103);
  pfile_in_zip_read_info->crc32_wait = s->cur_file_info.crc;
  pfile_in_zip_read_info->crc32 = 0;
  pfile_in_zip_read_info->total_out_64 = 0;
  pfile_in_zip_read_info->compression_method = s->cur_file_info.compression_method;
  pfile_in_zip_read_info->filestream = s->filestream;
  pfile_in_zip_read_info->z_filefunc = s->z_filefunc;
  pfile_in_zip_read_info->byte_before_the_zipfile = s->byte_before_the_zipfile;
  pfile_in_zip_read_info->stream.total_out = 0;
  if ((s->cur_file_info.compression_method == 12) && (!raw)) {
    pfile_in_zip_read_info->raw = 1;
  } else
    if ((s->cur_file_info.compression_method == 8) && (!raw)) {
      pfile_in_zip_read_info->stream.zalloc = (alloc_func)0;
      pfile_in_zip_read_info->stream.zfree = (free_func)0;
      pfile_in_zip_read_info->stream.opaque = (voidpf)0;
      pfile_in_zip_read_info->stream.next_in = 0;
      pfile_in_zip_read_info->stream.avail_in = 0;
      err = inflateInit2_((&pfile_in_zip_read_info->stream), (-15), "1.4.0.1-motley", (int)(sizeof(z_stream)));
      if (err == 0)
        pfile_in_zip_read_info->stream_initialised = 8;
      else {
        free(pfile_in_zip_read_info->read_buffer);
        free(pfile_in_zip_read_info);
        return err;
      }
    }
  pfile_in_zip_read_info->rest_read_compressed = s->cur_file_info.compressed_size;
  pfile_in_zip_read_info->rest_read_uncompressed = s->cur_file_info.uncompressed_size;
  pfile_in_zip_read_info->pos_in_zipfile = s->cur_file_info_internal.offset_curfile + (30) + iSizeVar;
  pfile_in_zip_read_info->stream.avail_in = (uInt)0;
  s->pfile_in_zip_read = pfile_in_zip_read_info;
  s->encrypted = 0;
  if (password != ((void *)0)) {
    int i;
    s->pcrc_32_tab = get_crc_table();
    init_keys(password, s->keys, s->pcrc_32_tab);
    if ((call_zseek64((&(s->z_filefunc)), (s->filestream), (s->pfile_in_zip_read->pos_in_zipfile + s->pfile_in_zip_read->byte_before_the_zipfile), (0))) != 0)
      return (-104);
    if (((*((s->z_filefunc).zfile_func64.zread_file))((s->z_filefunc).zfile_func64.opaque, s->filestream, source, 12)) < 12)
      return (-104);
    for (i = 0; i < 12; i++)
      (update_keys(s->keys, s->pcrc_32_tab, source[i] ^= decrypt_byte(s->keys, s->pcrc_32_tab)));
    s->pfile_in_zip_read->pos_in_zipfile += 12;
    s->encrypted = 1;
  }
  return (0);
}

c_fn extern int unzOpenCurrentFile(unzFile file) {
  return unzOpenCurrentFile3(file, ((void *)0), ((void *)0), 0, ((void *)0));
}

c_fn extern int unzOpenCurrentFilePassword(unzFile file, const char * password) {
  return unzOpenCurrentFile3(file, ((void *)0), ((void *)0), 0, password);
}

c_fn extern int unzOpenCurrentFile2(unzFile file, int * method, int * level, int raw) {
  return unzOpenCurrentFile3(file, method, level, raw, ((void *)0));
}

c_fn extern ZPOS64_T unzGetCurrentFileZStreamPos64(unzFile file) {
  unz64_s * s;
  file_in_zip64_read_info_s * pfile_in_zip_read_info;
  s = (unz64_s *)file;
  if (file == ((void *)0))
    return 0;
  pfile_in_zip_read_info = s->pfile_in_zip_read;
  if (pfile_in_zip_read_info == ((void *)0))
    return 0;
  return pfile_in_zip_read_info->pos_in_zipfile + pfile_in_zip_read_info->byte_before_the_zipfile;
}

c_fn extern int unzReadCurrentFile(unzFile file, voidp buf, unsigned int len) {
  int err = (0);
  uInt iRead = 0;
  unz64_s * s;
  file_in_zip64_read_info_s * pfile_in_zip_read_info;
  if (file == ((void *)0))
    return (-102);
  s = (unz64_s *)file;
  pfile_in_zip_read_info = s->pfile_in_zip_read;
  if (pfile_in_zip_read_info == ((void *)0))
    return (-102);
  if (pfile_in_zip_read_info->read_buffer == ((void *)0))
    return (-100);
  if (len == 0)
    return 0;
  pfile_in_zip_read_info->stream.next_out = (Bytef *)buf;
  pfile_in_zip_read_info->stream.avail_out = (uInt)len;
  if ((len > pfile_in_zip_read_info->rest_read_uncompressed) && (!(pfile_in_zip_read_info->raw)))
    pfile_in_zip_read_info->stream.avail_out = (uInt)pfile_in_zip_read_info->rest_read_uncompressed;
  if ((len > pfile_in_zip_read_info->rest_read_compressed + pfile_in_zip_read_info->stream.avail_in) && (pfile_in_zip_read_info->raw))
    pfile_in_zip_read_info->stream.avail_out = (uInt)pfile_in_zip_read_info->rest_read_compressed + pfile_in_zip_read_info->stream.avail_in;
  while (pfile_in_zip_read_info->stream.avail_out > 0) {
    if ((pfile_in_zip_read_info->stream.avail_in == 0) && (pfile_in_zip_read_info->rest_read_compressed > 0)) {
      uInt uReadThis = (16384);
      if (pfile_in_zip_read_info->rest_read_compressed < uReadThis)
        uReadThis = (uInt)pfile_in_zip_read_info->rest_read_compressed;
      if (uReadThis == 0)
        return (0);
      if ((call_zseek64((&(pfile_in_zip_read_info->z_filefunc)), (pfile_in_zip_read_info->filestream), (pfile_in_zip_read_info->pos_in_zipfile + pfile_in_zip_read_info->byte_before_the_zipfile), ((0)))) != 0)
        return ((-1));
      if (((*((pfile_in_zip_read_info->z_filefunc).zfile_func64.zread_file))((pfile_in_zip_read_info->z_filefunc).zfile_func64.opaque, pfile_in_zip_read_info->filestream, pfile_in_zip_read_info->read_buffer, uReadThis)) != uReadThis)
        return ((-1));
      if (s->encrypted) {
        uInt i;
        for (i = 0; i < uReadThis; i++)
          pfile_in_zip_read_info->read_buffer[i] = (char)(update_keys(s->keys, s->pcrc_32_tab, pfile_in_zip_read_info->read_buffer[i] ^= decrypt_byte(s->keys, s->pcrc_32_tab)));
      }
      pfile_in_zip_read_info->pos_in_zipfile += uReadThis;
      pfile_in_zip_read_info->rest_read_compressed -= uReadThis;
      pfile_in_zip_read_info->stream.next_in = (Bytef *)pfile_in_zip_read_info->read_buffer;
      pfile_in_zip_read_info->stream.avail_in = (uInt)uReadThis;
    }
    if ((pfile_in_zip_read_info->compression_method == 0) || (pfile_in_zip_read_info->raw)) {
      uInt uDoCopy;
      uInt i;
      if ((pfile_in_zip_read_info->stream.avail_in == 0) && (pfile_in_zip_read_info->rest_read_compressed == 0))
        return (iRead == 0) ? (0) : (int)iRead;
      if (pfile_in_zip_read_info->stream.avail_out < pfile_in_zip_read_info->stream.avail_in)
        uDoCopy = pfile_in_zip_read_info->stream.avail_out;
      else
        uDoCopy = pfile_in_zip_read_info->stream.avail_in;
      for (i = 0; i < uDoCopy; i++)
        *(pfile_in_zip_read_info->stream.next_out + i) = *(pfile_in_zip_read_info->stream.next_in + i);
      pfile_in_zip_read_info->total_out_64 = pfile_in_zip_read_info->total_out_64 + uDoCopy;
      pfile_in_zip_read_info->crc32 = crc32(pfile_in_zip_read_info->crc32, pfile_in_zip_read_info->stream.next_out, uDoCopy);
      pfile_in_zip_read_info->rest_read_uncompressed -= uDoCopy;
      pfile_in_zip_read_info->stream.avail_in -= uDoCopy;
      pfile_in_zip_read_info->stream.avail_out -= uDoCopy;
      pfile_in_zip_read_info->stream.next_out += uDoCopy;
      pfile_in_zip_read_info->stream.next_in += uDoCopy;
      pfile_in_zip_read_info->stream.total_out += uDoCopy;
      iRead += uDoCopy;
    } else
      if (pfile_in_zip_read_info->compression_method == 12) {
      } else {
        ZPOS64_T uTotalOutBefore;
        ZPOS64_T uTotalOutAfter;
        const Bytef * bufBefore;
        ZPOS64_T uOutThis;
        int flush = 2;
        uTotalOutBefore = pfile_in_zip_read_info->stream.total_out;
        bufBefore = pfile_in_zip_read_info->stream.next_out;
        err = inflate(&pfile_in_zip_read_info->stream, flush);
        if ((err >= 0) && (pfile_in_zip_read_info->stream.msg != ((void *)0)))
          err = (-3);
        uTotalOutAfter = pfile_in_zip_read_info->stream.total_out;
        if (uTotalOutAfter < uTotalOutBefore)
          uTotalOutAfter += 1LL << 32;
        uOutThis = uTotalOutAfter - uTotalOutBefore;
        pfile_in_zip_read_info->total_out_64 = pfile_in_zip_read_info->total_out_64 + uOutThis;
        pfile_in_zip_read_info->crc32 = crc32(pfile_in_zip_read_info->crc32, bufBefore, (uInt)(uOutThis));
        pfile_in_zip_read_info->rest_read_uncompressed -= uOutThis;
        iRead += (uInt)(uTotalOutAfter - uTotalOutBefore);
        if (err == 1)
          return (iRead == 0) ? (0) : (int)iRead;
        if (err != 0)
          break;
      }
  }
  if (err == 0)
    return (int)iRead;
  return err;
}

c_fn extern off_t unztell(unzFile file) {
  unz64_s * s;
  file_in_zip64_read_info_s * pfile_in_zip_read_info;
  if (file == ((void *)0))
    return (-102);
  s = (unz64_s *)file;
  pfile_in_zip_read_info = s->pfile_in_zip_read;
  if (pfile_in_zip_read_info == ((void *)0))
    return (-102);
  return (off_t)pfile_in_zip_read_info->stream.total_out;
}

c_fn extern ZPOS64_T unztell64(unzFile file) {
  unz64_s * s;
  file_in_zip64_read_info_s * pfile_in_zip_read_info;
  if (file == ((void *)0))
    return (ZPOS64_T)-1;
  s = (unz64_s *)file;
  pfile_in_zip_read_info = s->pfile_in_zip_read;
  if (pfile_in_zip_read_info == ((void *)0))
    return (ZPOS64_T)-1;
  return pfile_in_zip_read_info->total_out_64;
}

c_fn extern int unzeof(unzFile file) {
  unz64_s * s;
  file_in_zip64_read_info_s * pfile_in_zip_read_info;
  if (file == ((void *)0))
    return (-102);
  s = (unz64_s *)file;
  pfile_in_zip_read_info = s->pfile_in_zip_read;
  if (pfile_in_zip_read_info == ((void *)0))
    return (-102);
  if (pfile_in_zip_read_info->rest_read_uncompressed == 0)
    return 1;
  else
    return 0;
}

c_fn extern int unzGetLocalExtrafield(unzFile file, voidp buf, unsigned int len) {
  unz64_s * s;
  file_in_zip64_read_info_s * pfile_in_zip_read_info;
  uInt read_now;
  ZPOS64_T size_to_read;
  if (file == ((void *)0))
    return (-102);
  s = (unz64_s *)file;
  pfile_in_zip_read_info = s->pfile_in_zip_read;
  if (pfile_in_zip_read_info == ((void *)0))
    return (-102);
  size_to_read = (pfile_in_zip_read_info->size_local_extrafield - pfile_in_zip_read_info->pos_local_extrafield);
  if (buf == ((void *)0))
    return (int)size_to_read;
  if (len > size_to_read)
    read_now = (uInt)size_to_read;
  else
    read_now = (uInt)len;
  if (read_now == 0)
    return 0;
  if ((call_zseek64((&(pfile_in_zip_read_info->z_filefunc)), (pfile_in_zip_read_info->filestream), (pfile_in_zip_read_info->offset_local_extrafield + pfile_in_zip_read_info->pos_local_extrafield), ((0)))) != 0)
    return ((-1));
  if (((*((pfile_in_zip_read_info->z_filefunc).zfile_func64.zread_file))((pfile_in_zip_read_info->z_filefunc).zfile_func64.opaque, pfile_in_zip_read_info->filestream, buf, read_now)) != read_now)
    return ((-1));
  return (int)read_now;
}

c_fn extern int unzCloseCurrentFile(unzFile file) {
  int err = (0);
  unz64_s * s;
  file_in_zip64_read_info_s * pfile_in_zip_read_info;
  if (file == ((void *)0))
    return (-102);
  s = (unz64_s *)file;
  pfile_in_zip_read_info = s->pfile_in_zip_read;
  if (pfile_in_zip_read_info == ((void *)0))
    return (-102);
  if ((pfile_in_zip_read_info->rest_read_uncompressed == 0) && (!pfile_in_zip_read_info->raw)) {
    if (pfile_in_zip_read_info->crc32 != pfile_in_zip_read_info->crc32_wait)
      err = (-105);
  }
  free(pfile_in_zip_read_info->read_buffer);
  pfile_in_zip_read_info->read_buffer = ((void *)0);
  if (pfile_in_zip_read_info->stream_initialised == 8)
    inflateEnd(&pfile_in_zip_read_info->stream);
  pfile_in_zip_read_info->stream_initialised = 0;
  free(pfile_in_zip_read_info);
  s->pfile_in_zip_read = ((void *)0);
  return err;
}

c_fn extern int unzGetGlobalComment(unzFile file, char * szComment, uLong uSizeBuf) {
  unz64_s * s;
  uLong uReadThis;
  if (file == ((void *)0))
    return (int)(-102);
  s = (unz64_s *)file;
  uReadThis = uSizeBuf;
  if (uReadThis > s->gi.size_comment)
    uReadThis = s->gi.size_comment;
  if ((call_zseek64((&(s->z_filefunc)), (s->filestream), (s->central_pos + 22), ((0)))) != 0)
    return ((-1));
  if (uReadThis > 0) {
    *szComment = '\x00';
    if (((*((s->z_filefunc).zfile_func64.zread_file))((s->z_filefunc).zfile_func64.opaque, s->filestream, szComment, uReadThis)) != uReadThis)
      return ((-1));
  }
  if ((szComment != ((void *)0)) && (uSizeBuf > s->gi.size_comment))
    *(szComment + s->gi.size_comment) = '\x00';
  return (int)uReadThis;
}

c_fn extern ZPOS64_T unzGetOffset64(unzFile file) {
  unz64_s * s;
  if (file == ((void *)0))
    return 0;
  s = (unz64_s *)file;
  if (!s->current_file_ok)
    return 0;
  if (s->gi.number_entry != 0 && s->gi.number_entry != 65535)
    if (s->num_file == s->gi.number_entry)
      return 0;
  return s->pos_in_central_dir;
}

c_fn extern uLong unzGetOffset(unzFile file) {
  ZPOS64_T offset64;
  if (file == ((void *)0))
    return 0;
  offset64 = unzGetOffset64(file);
  return (uLong)offset64;
}

c_fn extern int unzSetOffset64(unzFile file, ZPOS64_T pos) {
  unz64_s * s;
  int err;
  if (file == ((void *)0))
    return (-102);
  s = (unz64_s *)file;
  s->pos_in_central_dir = pos;
  s->num_file = s->gi.number_entry;
  err = unz64local_GetCurrentFileInfoInternal(file, &s->cur_file_info, &s->cur_file_info_internal, ((void *)0), 0, ((void *)0), 0, ((void *)0), 0);
  s->current_file_ok = (err == (0));
  return err;
}

c_fn extern int unzSetOffset(unzFile file, uLong pos) {
  return unzSetOffset64(file, pos);
}

c_tu_end sourceTU

end Zlib.MiniZip.unzip
