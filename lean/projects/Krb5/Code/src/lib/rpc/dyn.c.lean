import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace Krb5.LibRpc.Dyn

open C99

c_tu_begin sourceTU "src/lib/rpc/dyn.c"


c_typedef unsigned long size_t;

c_typedef unsigned long __uint64_t;

c_typedef long __off_t;

c_typedef long __off64_t;

c_fwd struct _IO_FILE;

c_fwd struct _IO_FILE;

c_typedef struct _IO_FILE FILE;

c_fwd struct _IO_FILE;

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

c_global extern FILE * stderr;

c_pp "extern int fprintf(FILE *restrict, const char *restrict, ...) __attribute__((nonnull(1)));"
c_proto extern int fprintf(FILE * __stream, const char * __format, ...);

c_pp "extern void * malloc(size_t) __attribute__((nothrow, malloc));"
c_proto extern void * malloc(size_t __size);

c_pp "extern void * realloc(void *, size_t) __attribute__((nothrow));"
c_proto extern void * realloc(void * __ptr, size_t __size);

c_pp "extern void free(void *) __attribute__((nothrow));"
c_proto extern void free(void * __ptr);

c_pp "extern void * memcpy(void *restrict, const void *restrict, size_t) __attribute__((nothrow, nonnull(1, 2)));"
c_proto extern void * memcpy(void * __dest, const void * __src, size_t __n);

c_pp "extern void * memmove(void *, const void *, size_t) __attribute__((nothrow, nonnull(1, 2)));"
c_proto extern void * memmove(void * __dest, const void * __src, size_t __n);

c_pp "extern void * memset(void *, int, size_t) __attribute__((nothrow, nonnull(1)));"
c_proto extern void * memset(void * __s, int __c, size_t __n);

c_typedef char * DynPtr;

c_struct _DynObject {
  DynPtr array;
  int el_size;
  int num_el;
  int size;
  int inc;
  int debug;
  int paranoid;
  int initzero;
};

c_typedef struct _DynObject * DynObject;

c_proto DynObject gssrpcint_DynCreate(int el_size, int inc);

c_proto DynObject gssrpcint_DynCopy(DynObject obj);

c_proto int gssrpcint_DynDestroy(DynObject obj);

c_proto int gssrpcint_DynRelease(DynObject obj);

c_proto int gssrpcint_DynAdd(DynObject obj, void * el);

c_proto int gssrpcint_DynPut(DynObject obj, void * el, int idx);

c_proto int gssrpcint_DynInsert(DynObject obj, int idx, void * els, int num);

c_proto int gssrpcint_DynDelete(DynObject obj, int idx);

c_proto DynPtr gssrpcint_DynGet(DynObject obj, int num);

c_proto DynPtr gssrpcint_DynArray(DynObject obj);

c_proto int gssrpcint_DynDebug(DynObject obj, int state);

c_proto int gssrpcint_DynParanoid(DynObject obj, int state);

c_proto int gssrpcint_DynInitzero(DynObject obj, int state);

c_proto int gssrpcint_DynSize(DynObject obj);

c_proto int gssrpcint_DynCapacity(DynObject obj);

c_proto int gssrpcint_DynAppend(DynObject obj, DynPtr els, int num);

c_typedef struct _DynObject DynObjectRecP;

c_typedef struct _DynObject * DynObjectP;

c_proto int gssrpcint_DynRealloc(DynObjectP obj, int req);

c_proto int gssrpcint_DynResize(DynObjectP obj, int req);

c_fn int gssrpcint_DynAppend(DynObjectP obj, DynPtr els, int num) {
  return gssrpcint_DynInsert(obj, gssrpcint_DynSize(obj), els, num);
}

c_global static int default_increment = 100;

c_fn DynObject gssrpcint_DynCreate(int el_size, int inc) {
  DynObjectP obj;
  obj = (DynObjectP)malloc((sizeof(DynObjectRecP)));
  if (obj == ((void *)0))
    return ((void *)0);
  obj->array = (DynPtr)malloc(1);
  if (obj->array == ((void *)0)) {
    free(obj);
    return ((void *)0);
  }
  obj->array[0] = '\x00';
  obj->el_size = el_size;
  obj->num_el = obj->size = 0;
  obj->debug = obj->paranoid = 0;
  obj->inc = (inc) ? inc : default_increment;
  obj->initzero = 0;
  return obj;
}

c_fn DynObject gssrpcint_DynCopy(DynObjectP obj) {
  DynObjectP obj1;
  obj1 = (DynObjectP)malloc((sizeof(DynObjectRecP)));
  if (obj1 == ((void *)0))
    return ((void *)0);
  obj1->el_size = obj->el_size;
  obj1->num_el = obj->num_el;
  obj1->size = obj->size;
  obj1->inc = obj->inc;
  obj1->debug = obj->debug;
  obj1->paranoid = obj->paranoid;
  obj1->initzero = obj->initzero;
  obj1->array = (char *)malloc((size_t)(obj1->el_size * obj1->size));
  if (obj1->array == ((void *)0)) {
    free(obj1);
    return ((void *)0);
  }
  memcpy(obj1->array, obj->array, (size_t)(obj1->el_size * obj1->size));
  return obj1;
}

c_fn int gssrpcint_DynDestroy(DynObjectP obj) {
  if (obj->paranoid) {
    if (obj->debug)
      fprintf(stderr, "dyn: destroy: zeroing %d bytes from %p.\x0a", obj->el_size * obj->size, obj->array);
    memset(obj->array, 0, (size_t)(obj->el_size * obj->size));
  }
  free(obj->array);
  free(obj);
  return -1000;
}

c_fn int gssrpcint_DynRelease(DynObjectP obj) {
  if (obj->debug)
    fprintf(stderr, "dyn: release: freeing object structure.\x0a");
  free(obj);
  return -1000;
}

c_fn int gssrpcint_DynDebug(DynObjectP obj, int state) {
  obj->debug = state;
  fprintf(stderr, "dyn: debug: Debug state set to %d.\x0a", state);
  return -1000;
}

c_fn int gssrpcint_DynDelete(DynObjectP obj, int idx) {
  if (idx < 0) {
    if (obj->debug)
      fprintf(stderr, "dyn: delete: bad index %d\x0a", idx);
    return -1002;
  }
  if (idx >= obj->num_el) {
    if (obj->debug)
      fprintf(stderr, "dyn: delete: Highest index is %d.\x0a", obj->num_el);
    return -1002;
  }
  if (idx == obj->num_el - 1) {
    if (obj->paranoid) {
      if (obj->debug)
        fprintf(stderr, "dyn: delete: last element, zeroing.\x0a");
      memset(obj->array + idx * obj->el_size, 0, (size_t)obj->el_size);
    } else {
      if (obj->debug)
        fprintf(stderr, "dyn: delete: last element, punting.\x0a");
    }
  } else {
    if (obj->debug)
      fprintf(stderr, "dyn: delete: copying %d bytes from %p + %d to + %d.\x0a", obj->el_size * (obj->num_el - idx - 1), obj->array, (idx + 1) * obj->el_size, idx * obj->el_size);
    memmove(obj->array + idx * obj->el_size, obj->array + (idx + 1) * obj->el_size, (size_t)obj->el_size * (obj->num_el - idx - 1));
    if (obj->paranoid) {
      if (obj->debug)
        fprintf(stderr, "dyn: delete: zeroing %d bytes from %p + %d\x0a", obj->el_size, obj->array, obj->el_size * (obj->num_el - 1));
      memset(obj->array + obj->el_size * (obj->num_el - 1), 0, (size_t)obj->el_size);
    }
  }
  .-obj->num_el;
  if (obj->debug)
    fprintf(stderr, "dyn: delete: done.\x0a");
  return -1000;
}

c_fn int gssrpcint_DynInitzero(DynObjectP obj, int state) {
  obj->initzero = state;
  if (obj->debug)
    fprintf(stderr, "dyn: initzero: initzero set to %d.\x0a", state);
  return -1000;
}

c_fn int gssrpcint_DynInsert(DynObjectP obj, int idx, void * els_in, int num) {
  DynPtr els = (DynPtr)els_in;
  int ret;
  if (idx < 0 || idx > obj->num_el) {
    if (obj->debug)
      fprintf(stderr, "dyn: insert: index %d is not in [0,%d]\x0a", idx, obj->num_el);
    return -1002;
  }
  if (num < 1) {
    if (obj->debug)
      fprintf(stderr, "dyn: insert: cannot insert %d elements\x0a", num);
    return -1003;
  }
  if (obj->debug)
    fprintf(stderr, "dyn: insert: Moving %d bytes from %p + %d to + %d\x0a", (obj->num_el - idx) * obj->el_size, obj->array, obj->el_size * idx, obj->el_size * (idx + num));
  if ((ret = gssrpcint_DynResize(obj, obj->num_el + num)) != -1000)
    return ret;
  memmove(obj->array + obj->el_size * (idx + num), obj->array + obj->el_size * idx, (size_t)((obj->num_el - idx) * obj->el_size));
  if (obj->debug)
    fprintf(stderr, "dyn: insert: Copying %d bytes from %p to %p + %d\x0a", obj->el_size * num, els, obj->array, obj->el_size * idx);
  memmove(obj->array + obj->el_size * idx, els, (size_t)(obj->el_size * num));
  obj->num_el += num;
  if (obj->debug)
    fprintf(stderr, "dyn: insert: done.\x0a");
  return -1000;
}

c_fn int gssrpcint_DynParanoid(DynObjectP obj, int state) {
  obj->paranoid = state;
  if (obj->debug)
    fprintf(stderr, "dyn: paranoid: Paranoia set to %d.\x0a", state);
  return -1000;
}

c_fn DynPtr gssrpcint_DynArray(DynObjectP obj) {
  if (obj->debug)
    fprintf(stderr, "dyn: array: returning array pointer %p.\x0a", obj->array);
  return obj->array;
}

c_fn DynPtr gssrpcint_DynGet(DynObjectP obj, int num) {
  if (num < 0) {
    if (obj->debug)
      fprintf(stderr, "dyn: get: bad index %d\x0a", num);
    return ((void *)0);
  }
  if (num >= obj->num_el) {
    if (obj->debug)
      fprintf(stderr, "dyn: get: highest element is %d.\x0a", obj->num_el);
    return ((void *)0);
  }
  if (obj->debug)
    fprintf(stderr, "dyn: get: Returning address %p + %d.\x0a", obj->array, obj->el_size * num);
  return (DynPtr)obj->array + obj->el_size * num;
}

c_fn int gssrpcint_DynAdd(DynObjectP obj, void * el) {
  int ret;
  ret = gssrpcint_DynPut(obj, el, obj->num_el);
  if (ret != -1000)
    return ret;
  ++obj->num_el;
  return ret;
}

c_fn int gssrpcint_DynPut(DynObjectP obj, void * el_in, int idx) {
  DynPtr el = (DynPtr)el_in;
  int ret;
  if (obj->debug)
    fprintf(stderr, "dyn: put: Writing %d bytes from %p to %p + %d\x0a", obj->el_size, el, obj->array, idx * obj->el_size);
  if ((ret = gssrpcint_DynResize(obj, idx)) != -1000)
    return ret;
  memmove(obj->array + idx * obj->el_size, el, (size_t)obj->el_size);
  if (obj->debug)
    fprintf(stderr, "dyn: put: done.\x0a");
  return -1000;
}

c_fn int gssrpcint_DynResize(DynObjectP obj, int req) {
  int size;
  if (obj->size > req)
    return -1000;
  else
    if (obj->inc > 0)
      return gssrpcint_DynRealloc(obj, (req - obj->size) / obj->inc + 1);
    else {
      if (obj->size == 0)
        size = -obj->inc;
      else
        size = obj->size;
      while (size <= req)
        size <<= 1;
      return gssrpcint_DynRealloc(obj, size);
    }
}

c_fn int gssrpcint_DynRealloc(DynObjectP obj, int num_incs) {
  DynPtr temp;
  int new_size_in_bytes;
  if (obj->inc > 0)
    new_size_in_bytes = obj->el_size * (obj->size + obj->inc * num_incs);
  else
    new_size_in_bytes = obj->el_size * num_incs;
  if (obj->debug)
    fprintf(stderr, "dyn: alloc: Increasing object by %d bytes (%d incs).\x0a", new_size_in_bytes - obj->el_size * obj->size, num_incs);
  temp = (DynPtr)realloc(obj->array, (size_t)new_size_in_bytes);
  if (temp == ((void *)0)) {
    if (obj->debug)
      fprintf(stderr, "dyn: alloc: Out of memory.\x0a");
    return -1001;
  } else {
    obj->array = temp;
    if (obj->inc > 0)
      obj->size += obj->inc * num_incs;
    else
      obj->size = num_incs;
  }
  if (obj->debug)
    fprintf(stderr, "dyn: alloc: done.\x0a");
  return -1000;
}

c_fn int gssrpcint_DynSize(DynObjectP obj) {
  if (obj->debug)
    fprintf(stderr, "dyn: size: returning size %d.\x0a", obj->num_el);
  return obj->num_el;
}

c_fn int gssrpcint_DynCapacity(DynObjectP obj) {
  if (obj->debug)
    fprintf(stderr, "dyn: capacity: returning cap of %d.\x0a", obj->size);
  return obj->size;
}

c_tu_end sourceTU

end Krb5.LibRpc.Dyn
