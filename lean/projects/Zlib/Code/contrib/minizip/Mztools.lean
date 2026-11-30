-- upstream-unit: zlib-tools contrib/minizip/mztools.c
import C99.DSL.Code
import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace Zlib.Code.contrib.minizip.Mztools

open C99

c_tu_begin sourceTU "mztools.c"


c_typedef unsigned long size_t;

c_typedef unsigned long __uint64_t;

c_typedef long __off_t;

c_typedef long __off64_t;

c_fwd struct _IO_FILE;

c_typedef struct _IO_FILE FILE;

c_fwd struct _IO_marker;

c_fwd struct _IO_codecvt;

c_fwd struct _IO_wide_data;

c_typedef void _IO_lock_t;

c_struct _IO_FILE {
  int _flags;
  char * _IO_read_ptr;
  char * _IO_read_end;
  char * _IO_read_base;
  char * _IO_write_base;
  char * _IO_write_ptr;
  char * _IO_write_end;
  char * _IO_buf_base;
  char * _IO_buf_end;
  char * _IO_save_base;
  char * _IO_backup_base;
  char * _IO_save_end;
  struct _IO_marker * _markers;
  struct _IO_FILE * _chain;
  int _fileno;
  int _flags2 : 24;
  char _short_backupbuf[1];
  __off_t _old_offset;
  unsigned short _cur_column;
  signed char _vtable_offset;
  char _shortbuf[1];
  _IO_lock_t * _lock;
  __off64_t _offset;
  struct _IO_codecvt * _codecvt;
  struct _IO_wide_data * _wide_data;
  struct _IO_FILE * _freeres_list;
  void * _freeres_buf;
  struct _IO_FILE * * _prevchain;
  int _mode;
  int _unused3;
  __uint64_t _total_written;
  char _unused2[8];
};

c_pp "extern int remove(const char *) __attribute__((nothrow));"
c_proto extern int remove(const char * __filename);

c_pp "extern int fclose(FILE *) __attribute__((nonnull(1)));"
c_proto extern int fclose(FILE * __stream);

c_pp "extern FILE * fopen(const char *restrict, const char *restrict) __attribute__((malloc));"
c_proto extern FILE * fopen(const char * __filename, const char * __modes);

c_pp "extern unsigned long fread(void *restrict, size_t, size_t, FILE *restrict) __attribute__((nonnull(4)));"
c_proto extern unsigned long fread(void * __ptr, size_t __size, size_t __n, FILE * __stream);

c_pp "extern unsigned long fwrite(const void *restrict, size_t, size_t, FILE *restrict) __attribute__((nonnull(4)));"
c_proto extern unsigned long fwrite(const void * __ptr, size_t __size, size_t __n, FILE * __s);

c_pp "extern void * malloc(size_t) __attribute__((nothrow, malloc));"
c_proto extern void * malloc(size_t __size);

c_pp "extern void free(void *) __attribute__((nothrow));"
c_proto extern void free(void * __ptr);

c_pp "extern unsigned long strlen(const char *) __attribute__((nothrow, pure, nonnull(1)));"
c_proto extern unsigned long strlen(const char * __s);

c_typedef unsigned long uLong;

#[unproved]
c_fn extern int unzRepair(const char * file, const char * fileOut, const char * fileOutTmp, uLong * nRecovered, uLong * bytesRecovered) {
  int err = 0;
  FILE * fpZip = fopen(file, "rb");
  FILE * fpOut = fopen(fileOut, "wb");
  FILE * fpOutCD = fopen(fileOutTmp, "wb");
  if (fpZip != ((void *)0) && fpOut != ((void *)0) && fpOutCD != ((void *)0)) {
    int entries = 0;
    uLong totalBytes = 0;
    char header[30];
    char filename[1024];
    char extra[1024];
    int offset = 0;
    int offsetCD = 0;
    while (fread(header, 1, 30, fpZip) == 30) {
      int currentOffset = offset;
      if (((uLong)(((unsigned char)*(header)) | (((unsigned char)*(header + 1)) << 8)) | ((uLong)(((unsigned char)*((header) + 2)) | (((unsigned char)*((header) + 2 + 1)) << 8)) << 16)) == 67324752) {
        unsigned int version = (((unsigned char)*(header + 4)) | (((unsigned char)*(header + 4 + 1)) << 8));
        unsigned int gpflag = (((unsigned char)*(header + 6)) | (((unsigned char)*(header + 6 + 1)) << 8));
        unsigned int method = (((unsigned char)*(header + 8)) | (((unsigned char)*(header + 8 + 1)) << 8));
        unsigned int filetime = (((unsigned char)*(header + 10)) | (((unsigned char)*(header + 10 + 1)) << 8));
        unsigned int filedate = (((unsigned char)*(header + 12)) | (((unsigned char)*(header + 12 + 1)) << 8));
        unsigned int crc = ((uLong)(((unsigned char)*(header + 14)) | (((unsigned char)*(header + 14 + 1)) << 8)) | ((uLong)(((unsigned char)*((header + 14) + 2)) | (((unsigned char)*((header + 14) + 2 + 1)) << 8)) << 16));
        unsigned int cpsize = ((uLong)(((unsigned char)*(header + 18)) | (((unsigned char)*(header + 18 + 1)) << 8)) | ((uLong)(((unsigned char)*((header + 18) + 2)) | (((unsigned char)*((header + 18) + 2 + 1)) << 8)) << 16));
        unsigned int uncpsize = ((uLong)(((unsigned char)*(header + 22)) | (((unsigned char)*(header + 22 + 1)) << 8)) | ((uLong)(((unsigned char)*((header + 22) + 2)) | (((unsigned char)*((header + 22) + 2 + 1)) << 8)) << 16));
        unsigned int fnsize = (((unsigned char)*(header + 26)) | (((unsigned char)*(header + 26 + 1)) << 8));
        unsigned int extsize = (((unsigned char)*(header + 28)) | (((unsigned char)*(header + 28 + 1)) << 8));
        filename[0] = extra[0] = '\x00';
        if (fwrite(header, 1, 30, fpOut) == 30) {
          offset += 30;
        } else {
          err = (-1);
          break;
        }
        if (fnsize > 0) {
          if (fnsize < (sizeof((filename)))) {
            if (fread(filename, 1, fnsize, fpZip) == fnsize) {
              if (fwrite(filename, 1, fnsize, fpOut) == fnsize) {
                offset += fnsize;
              } else {
                err = (-1);
                break;
              }
            } else {
              err = (-1);
              break;
            }
          } else {
            err = (-1);
            break;
          }
        } else {
          err = (-2);
          break;
        }
        if (extsize > 0) {
          if (extsize < (sizeof((extra)))) {
            if (fread(extra, 1, extsize, fpZip) == extsize) {
              if (fwrite(extra, 1, extsize, fpOut) == extsize) {
                offset += extsize;
              } else {
                err = (-1);
                break;
              }
            } else {
              err = (-1);
              break;
            }
          } else {
            err = (-1);
            break;
          }
        }
        {
          int dataSize = cpsize;
          if (dataSize == 0) {
            dataSize = uncpsize;
          }
          if (dataSize > 0) {
            char * data = malloc(dataSize);
            if (data != ((void *)0)) {
              if ((int)fread(data, 1, dataSize, fpZip) == dataSize) {
                if ((int)fwrite(data, 1, dataSize, fpOut) == dataSize) {
                  offset += dataSize;
                  totalBytes += dataSize;
                } else {
                  err = (-1);
                }
              } else {
                err = (-1);
              }
              free(data);
              if (err != 0) {
                break;
              }
            } else {
              err = (-4);
              break;
            }
          }
        }
        {
          char central[46];
          char * comment = "";
          int comsize = (int)strlen(comment);
          do {
            do {
              do {
                *((unsigned char *)((unsigned char *)((unsigned char *)(central)))) = (unsigned char)(((33639248) & 65535) & 255);
              } while (0);
              do {
                *((unsigned char *)(((unsigned char *)((unsigned char *)(central))) + 1)) = (unsigned char)((((33639248) & 65535) >> 8) & 255);
              } while (0);
            } while (0);
            do {
              do {
                *((unsigned char *)((unsigned char *)((unsigned char *)(central) + 2))) = (unsigned char)(((33639248) >> 16) & 255);
              } while (0);
              do {
                *((unsigned char *)(((unsigned char *)((unsigned char *)(central) + 2)) + 1)) = (unsigned char)((((33639248) >> 16) >> 8) & 255);
              } while (0);
            } while (0);
          } while (0);
          do {
            do {
              *((unsigned char *)((unsigned char *)(central + 4))) = (unsigned char)((version) & 255);
            } while (0);
            do {
              *((unsigned char *)(((unsigned char *)(central + 4)) + 1)) = (unsigned char)(((version) >> 8) & 255);
            } while (0);
          } while (0);
          do {
            do {
              *((unsigned char *)((unsigned char *)(central + 6))) = (unsigned char)((version) & 255);
            } while (0);
            do {
              *((unsigned char *)(((unsigned char *)(central + 6)) + 1)) = (unsigned char)(((version) >> 8) & 255);
            } while (0);
          } while (0);
          do {
            do {
              *((unsigned char *)((unsigned char *)(central + 8))) = (unsigned char)((gpflag) & 255);
            } while (0);
            do {
              *((unsigned char *)(((unsigned char *)(central + 8)) + 1)) = (unsigned char)(((gpflag) >> 8) & 255);
            } while (0);
          } while (0);
          do {
            do {
              *((unsigned char *)((unsigned char *)(central + 10))) = (unsigned char)((method) & 255);
            } while (0);
            do {
              *((unsigned char *)(((unsigned char *)(central + 10)) + 1)) = (unsigned char)(((method) >> 8) & 255);
            } while (0);
          } while (0);
          do {
            do {
              *((unsigned char *)((unsigned char *)(central + 12))) = (unsigned char)((filetime) & 255);
            } while (0);
            do {
              *((unsigned char *)(((unsigned char *)(central + 12)) + 1)) = (unsigned char)(((filetime) >> 8) & 255);
            } while (0);
          } while (0);
          do {
            do {
              *((unsigned char *)((unsigned char *)(central + 14))) = (unsigned char)((filedate) & 255);
            } while (0);
            do {
              *((unsigned char *)(((unsigned char *)(central + 14)) + 1)) = (unsigned char)(((filedate) >> 8) & 255);
            } while (0);
          } while (0);
          do {
            do {
              do {
                *((unsigned char *)((unsigned char *)((unsigned char *)(central + 16)))) = (unsigned char)(((crc) & 65535) & 255);
              } while (0);
              do {
                *((unsigned char *)(((unsigned char *)((unsigned char *)(central + 16))) + 1)) = (unsigned char)((((crc) & 65535) >> 8) & 255);
              } while (0);
            } while (0);
            do {
              do {
                *((unsigned char *)((unsigned char *)((unsigned char *)(central + 16) + 2))) = (unsigned char)(((crc) >> 16) & 255);
              } while (0);
              do {
                *((unsigned char *)(((unsigned char *)((unsigned char *)(central + 16) + 2)) + 1)) = (unsigned char)((((crc) >> 16) >> 8) & 255);
              } while (0);
            } while (0);
          } while (0);
          do {
            do {
              do {
                *((unsigned char *)((unsigned char *)((unsigned char *)(central + 20)))) = (unsigned char)(((cpsize) & 65535) & 255);
              } while (0);
              do {
                *((unsigned char *)(((unsigned char *)((unsigned char *)(central + 20))) + 1)) = (unsigned char)((((cpsize) & 65535) >> 8) & 255);
              } while (0);
            } while (0);
            do {
              do {
                *((unsigned char *)((unsigned char *)((unsigned char *)(central + 20) + 2))) = (unsigned char)(((cpsize) >> 16) & 255);
              } while (0);
              do {
                *((unsigned char *)(((unsigned char *)((unsigned char *)(central + 20) + 2)) + 1)) = (unsigned char)((((cpsize) >> 16) >> 8) & 255);
              } while (0);
            } while (0);
          } while (0);
          do {
            do {
              do {
                *((unsigned char *)((unsigned char *)((unsigned char *)(central + 24)))) = (unsigned char)(((uncpsize) & 65535) & 255);
              } while (0);
              do {
                *((unsigned char *)(((unsigned char *)((unsigned char *)(central + 24))) + 1)) = (unsigned char)((((uncpsize) & 65535) >> 8) & 255);
              } while (0);
            } while (0);
            do {
              do {
                *((unsigned char *)((unsigned char *)((unsigned char *)(central + 24) + 2))) = (unsigned char)(((uncpsize) >> 16) & 255);
              } while (0);
              do {
                *((unsigned char *)(((unsigned char *)((unsigned char *)(central + 24) + 2)) + 1)) = (unsigned char)((((uncpsize) >> 16) >> 8) & 255);
              } while (0);
            } while (0);
          } while (0);
          do {
            do {
              *((unsigned char *)((unsigned char *)(central + 28))) = (unsigned char)((fnsize) & 255);
            } while (0);
            do {
              *((unsigned char *)(((unsigned char *)(central + 28)) + 1)) = (unsigned char)(((fnsize) >> 8) & 255);
            } while (0);
          } while (0);
          do {
            do {
              *((unsigned char *)((unsigned char *)(central + 30))) = (unsigned char)((extsize) & 255);
            } while (0);
            do {
              *((unsigned char *)(((unsigned char *)(central + 30)) + 1)) = (unsigned char)(((extsize) >> 8) & 255);
            } while (0);
          } while (0);
          do {
            do {
              *((unsigned char *)((unsigned char *)(central + 32))) = (unsigned char)((comsize) & 255);
            } while (0);
            do {
              *((unsigned char *)(((unsigned char *)(central + 32)) + 1)) = (unsigned char)(((comsize) >> 8) & 255);
            } while (0);
          } while (0);
          do {
            do {
              *((unsigned char *)((unsigned char *)(central + 34))) = (unsigned char)((0) & 255);
            } while (0);
            do {
              *((unsigned char *)(((unsigned char *)(central + 34)) + 1)) = (unsigned char)(((0) >> 8) & 255);
            } while (0);
          } while (0);
          do {
            do {
              *((unsigned char *)((unsigned char *)(central + 36))) = (unsigned char)((0) & 255);
            } while (0);
            do {
              *((unsigned char *)(((unsigned char *)(central + 36)) + 1)) = (unsigned char)(((0) >> 8) & 255);
            } while (0);
          } while (0);
          do {
            do {
              do {
                *((unsigned char *)((unsigned char *)((unsigned char *)(central + 38)))) = (unsigned char)(((0) & 65535) & 255);
              } while (0);
              do {
                *((unsigned char *)(((unsigned char *)((unsigned char *)(central + 38))) + 1)) = (unsigned char)((((0) & 65535) >> 8) & 255);
              } while (0);
            } while (0);
            do {
              do {
                *((unsigned char *)((unsigned char *)((unsigned char *)(central + 38) + 2))) = (unsigned char)(((0) >> 16) & 255);
              } while (0);
              do {
                *((unsigned char *)(((unsigned char *)((unsigned char *)(central + 38) + 2)) + 1)) = (unsigned char)((((0) >> 16) >> 8) & 255);
              } while (0);
            } while (0);
          } while (0);
          do {
            do {
              do {
                *((unsigned char *)((unsigned char *)((unsigned char *)(central + 42)))) = (unsigned char)(((currentOffset) & 65535) & 255);
              } while (0);
              do {
                *((unsigned char *)(((unsigned char *)((unsigned char *)(central + 42))) + 1)) = (unsigned char)((((currentOffset) & 65535) >> 8) & 255);
              } while (0);
            } while (0);
            do {
              do {
                *((unsigned char *)((unsigned char *)((unsigned char *)(central + 42) + 2))) = (unsigned char)(((currentOffset) >> 16) & 255);
              } while (0);
              do {
                *((unsigned char *)(((unsigned char *)((unsigned char *)(central + 42) + 2)) + 1)) = (unsigned char)((((currentOffset) >> 16) >> 8) & 255);
              } while (0);
            } while (0);
          } while (0);
          if (fwrite(central, 1, 46, fpOutCD) == 46) {
            offsetCD += 46;
            if (fnsize > 0) {
              if (fwrite(filename, 1, fnsize, fpOutCD) == fnsize) {
                offsetCD += fnsize;
              } else {
                err = (-1);
                break;
              }
            } else {
              err = (-2);
              break;
            }
            if (extsize > 0) {
              if (fwrite(extra, 1, extsize, fpOutCD) == extsize) {
                offsetCD += extsize;
              } else {
                err = (-1);
                break;
              }
            }
            if (comsize > 0) {
              if ((int)fwrite(comment, 1, comsize, fpOutCD) == comsize) {
                offsetCD += comsize;
              } else {
                err = (-1);
                break;
              }
            }
          } else {
            err = (-1);
            break;
          }
        }
        entries++;
      } else {
        break;
      }
    }
    {
      int entriesZip = entries;
      char end[22];
      char * comment = "";
      int comsize = (int)strlen(comment);
      if (entriesZip > 65535) {
        entriesZip = 65535;
      }
      do {
        do {
          do {
            *((unsigned char *)((unsigned char *)((unsigned char *)(end)))) = (unsigned char)(((101010256) & 65535) & 255);
          } while (0);
          do {
            *((unsigned char *)(((unsigned char *)((unsigned char *)(end))) + 1)) = (unsigned char)((((101010256) & 65535) >> 8) & 255);
          } while (0);
        } while (0);
        do {
          do {
            *((unsigned char *)((unsigned char *)((unsigned char *)(end) + 2))) = (unsigned char)(((101010256) >> 16) & 255);
          } while (0);
          do {
            *((unsigned char *)(((unsigned char *)((unsigned char *)(end) + 2)) + 1)) = (unsigned char)((((101010256) >> 16) >> 8) & 255);
          } while (0);
        } while (0);
      } while (0);
      do {
        do {
          *((unsigned char *)((unsigned char *)(end + 4))) = (unsigned char)((0) & 255);
        } while (0);
        do {
          *((unsigned char *)(((unsigned char *)(end + 4)) + 1)) = (unsigned char)(((0) >> 8) & 255);
        } while (0);
      } while (0);
      do {
        do {
          *((unsigned char *)((unsigned char *)(end + 6))) = (unsigned char)((0) & 255);
        } while (0);
        do {
          *((unsigned char *)(((unsigned char *)(end + 6)) + 1)) = (unsigned char)(((0) >> 8) & 255);
        } while (0);
      } while (0);
      do {
        do {
          *((unsigned char *)((unsigned char *)(end + 8))) = (unsigned char)((entriesZip) & 255);
        } while (0);
        do {
          *((unsigned char *)(((unsigned char *)(end + 8)) + 1)) = (unsigned char)(((entriesZip) >> 8) & 255);
        } while (0);
      } while (0);
      do {
        do {
          *((unsigned char *)((unsigned char *)(end + 10))) = (unsigned char)((entriesZip) & 255);
        } while (0);
        do {
          *((unsigned char *)(((unsigned char *)(end + 10)) + 1)) = (unsigned char)(((entriesZip) >> 8) & 255);
        } while (0);
      } while (0);
      do {
        do {
          do {
            *((unsigned char *)((unsigned char *)((unsigned char *)(end + 12)))) = (unsigned char)(((offsetCD) & 65535) & 255);
          } while (0);
          do {
            *((unsigned char *)(((unsigned char *)((unsigned char *)(end + 12))) + 1)) = (unsigned char)((((offsetCD) & 65535) >> 8) & 255);
          } while (0);
        } while (0);
        do {
          do {
            *((unsigned char *)((unsigned char *)((unsigned char *)(end + 12) + 2))) = (unsigned char)(((offsetCD) >> 16) & 255);
          } while (0);
          do {
            *((unsigned char *)(((unsigned char *)((unsigned char *)(end + 12) + 2)) + 1)) = (unsigned char)((((offsetCD) >> 16) >> 8) & 255);
          } while (0);
        } while (0);
      } while (0);
      do {
        do {
          do {
            *((unsigned char *)((unsigned char *)((unsigned char *)(end + 16)))) = (unsigned char)(((offset) & 65535) & 255);
          } while (0);
          do {
            *((unsigned char *)(((unsigned char *)((unsigned char *)(end + 16))) + 1)) = (unsigned char)((((offset) & 65535) >> 8) & 255);
          } while (0);
        } while (0);
        do {
          do {
            *((unsigned char *)((unsigned char *)((unsigned char *)(end + 16) + 2))) = (unsigned char)(((offset) >> 16) & 255);
          } while (0);
          do {
            *((unsigned char *)(((unsigned char *)((unsigned char *)(end + 16) + 2)) + 1)) = (unsigned char)((((offset) >> 16) >> 8) & 255);
          } while (0);
        } while (0);
      } while (0);
      do {
        do {
          *((unsigned char *)((unsigned char *)(end + 20))) = (unsigned char)((comsize) & 255);
        } while (0);
        do {
          *((unsigned char *)(((unsigned char *)(end + 20)) + 1)) = (unsigned char)(((comsize) >> 8) & 255);
        } while (0);
      } while (0);
      if (fwrite(end, 1, 22, fpOutCD) == 22) {
        if (comsize > 0) {
          if ((int)fwrite(comment, 1, comsize, fpOutCD) != comsize) {
            err = (-1);
          }
        }
      } else {
        err = (-1);
      }
    }
    fclose(fpOutCD);
    if (err == 0) {
      fpOutCD = fopen(fileOutTmp, "rb");
      if (fpOutCD != ((void *)0)) {
        int nRead;
        char buffer[8192];
        while ((nRead = (int)fread(buffer, 1, (sizeof((buffer))), fpOutCD)) > 0) {
          if ((int)fwrite(buffer, 1, nRead, fpOut) != nRead) {
            err = (-1);
            break;
          }
        }
        fclose(fpOutCD);
      }
    }
    fclose(fpZip);
    fclose(fpOut);
    (void)remove(fileOutTmp);
    if (err == 0) {
      if (nRecovered != ((void *)0)) {
        *nRecovered = entries;
      }
      if (bytesRecovered != ((void *)0)) {
        *bytesRecovered = totalBytes;
      }
    }
  } else {
    if (fpOutCD != ((void *)0))
      fclose(fpOutCD);
    if (fpZip != ((void *)0))
      fclose(fpZip);
    if (fpOut != ((void *)0))
      fclose(fpOut);
    err = (-2);
  }
  return err;
}

abbrev «unzRepair» := sourceTU_fn_unzRepair

c_tu_end sourceTU

end Zlib.Code.contrib.minizip.Mztools
