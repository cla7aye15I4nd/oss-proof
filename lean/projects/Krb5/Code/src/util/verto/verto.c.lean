import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace Krb5.UtilVerto.Verto

open C99

c_tu_begin sourceTU "src/util/verto/verto.c"


c_typedef unsigned long size_t;

c_typedef int __pid_t;

c_typedef long __time_t;

c_typedef __pid_t pid_t;

c_typedef __time_t time_t;

c_pp "extern void * realloc(void *, size_t) __attribute__((nothrow));"
c_proto extern void * realloc(void * __ptr, size_t __size);

c_pp "extern void free(void *) __attribute__((nothrow));"
c_proto extern void free(void * __ptr);

c_pp "extern void * memset(void *, int, size_t) __attribute__((nothrow, nonnull(1)));"
c_proto extern void * memset(void * __s, int __c, size_t __n);

c_pp "extern int strcmp(const char *, const char *) __attribute__((nothrow, pure, nonnull(1, 2)));"
c_proto extern int strcmp(const char * __s1, const char * __s2);

c_pp "extern char * strchr(const char *, int) __attribute__((nothrow, pure, nonnull(1)));"
c_proto extern char * strchr(const char * __s, int __c);

c_pp "extern void __assert_fail(const char *, const char *, unsigned int, const char *) __attribute__((nothrow, cold, noreturn));"
c_proto extern void __assert_fail(const char * __assertion, const char * __file, unsigned int __line, const char * __function);

c_proto extern int close(int __fd);

c_typedef pid_t verto_proc;

c_typedef int verto_proc_status;

c_fwd struct verto_ctx;

c_typedef struct verto_ctx verto_ctx;

c_fwd struct verto_ev;

c_typedef struct verto_ev verto_ev;

c_typedef enum { VERTO_EV_TYPE_NONE = 0, VERTO_EV_TYPE_IO = 1, VERTO_EV_TYPE_TIMEOUT = 1 << 1, VERTO_EV_TYPE_IDLE = 1 << 2, VERTO_EV_TYPE_SIGNAL = 1 << 3, VERTO_EV_TYPE_CHILD = 1 << 4 } verto_ev_type;

c_typedef enum { VERTO_EV_FLAG_NONE = 0, VERTO_EV_FLAG_PERSIST = 1, VERTO_EV_FLAG_PRIORITY_LOW = 1 << 1, VERTO_EV_FLAG_PRIORITY_MEDIUM = 1 << 2, VERTO_EV_FLAG_PRIORITY_HIGH = 1 << 3, VERTO_EV_FLAG_IO_READ = 1 << 4, VERTO_EV_FLAG_IO_WRITE = 1 << 5, VERTO_EV_FLAG_IO_ERROR = 1 << 7, VERTO_EV_FLAG_IO_CLOSE_FD = 1 << 8, VERTO_EV_FLAG_REINITIABLE = 1 << 6, _VERTO_EV_FLAG_MUTABLE_MASK = 62, _VERTO_EV_FLAG_MAX = 256 } verto_ev_flag;

c_typedef_fn void verto_callback(verto_ctx *, verto_ev *);

c_proto verto_ctx * verto_new(const char * impl, verto_ev_type reqtypes);

c_proto verto_ctx * verto_default(const char * impl, verto_ev_type reqtypes);

c_proto int verto_set_default(const char * impl, verto_ev_type reqtypes);

c_proto int verto_set_allocator(void * (*resize)(void *, size_t), int hierarchical);

c_proto void verto_free(verto_ctx * ctx);

c_proto void verto_cleanup(void);

c_proto void verto_run(verto_ctx * ctx);

c_proto void verto_run_once(verto_ctx * ctx);

c_proto void verto_break(verto_ctx * ctx);

c_proto int verto_reinitialize(verto_ctx * ctx);

c_proto verto_ev * verto_add_io(verto_ctx * ctx, verto_ev_flag flags, verto_callback * callback, int fd);

c_proto verto_ev * verto_add_timeout(verto_ctx * ctx, verto_ev_flag flags, verto_callback * callback, time_t interval);

c_proto verto_ev * verto_add_idle(verto_ctx * ctx, verto_ev_flag flags, verto_callback * callback);

c_proto verto_ev * verto_add_signal(verto_ctx * ctx, verto_ev_flag flags, verto_callback * callback, int signal);

c_proto verto_ev * verto_add_child(verto_ctx * ctx, verto_ev_flag flags, verto_callback * callback, verto_proc proc);

c_proto void verto_set_private(verto_ev * ev, void * priv, verto_callback * free);

c_proto void * verto_get_private(const verto_ev * ev);

c_proto verto_ev_type verto_get_type(const verto_ev * ev);

c_proto verto_ev_flag verto_get_flags(const verto_ev * ev);

c_proto void verto_set_flags(verto_ev * ev, verto_ev_flag flags);

c_proto int verto_get_fd(const verto_ev * ev);

c_proto verto_ev_flag verto_get_fd_state(const verto_ev * ev);

c_proto time_t verto_get_interval(const verto_ev * ev);

c_proto int verto_get_signal(const verto_ev * ev);

c_proto verto_proc verto_get_proc(const verto_ev * ev);

c_proto verto_proc_status verto_get_proc_status(const verto_ev * ev);

c_proto verto_ctx * verto_get_ctx(const verto_ev * ev);

c_proto void verto_del(verto_ev * ev);

c_proto verto_ev_type verto_get_supported_types(verto_ctx * ctx);

c_typedef void verto_mod_ctx;

c_typedef void verto_mod_ev;

c_typedef struct {
  verto_mod_ctx * (*ctx_new)(...);
  verto_mod_ctx * (*ctx_default)(...);
  void (*ctx_free)(verto_mod_ctx *);
  void (*ctx_run)(verto_mod_ctx *);
  void (*ctx_run_once)(verto_mod_ctx *);
  void (*ctx_break)(verto_mod_ctx *);
  void (*ctx_reinitialize)(verto_mod_ctx *);
  void (*ctx_set_flags)(verto_mod_ctx *, const verto_ev *, verto_mod_ev *);
  verto_mod_ev * (*ctx_add)(verto_mod_ctx *, const verto_ev *, verto_ev_flag *);
  void (*ctx_del)(verto_mod_ctx *, const verto_ev *, verto_mod_ev *);
} verto_ctx_funcs;

c_typedef struct {
  unsigned int vers;
  const char * name;
  const char * symb;
  verto_ev_type types;
  verto_ctx_funcs * funcs;
} verto_module;

c_proto verto_ctx * verto_convert_module(const verto_module * module, int deflt, verto_mod_ctx * ctx);

c_proto void verto_fire(verto_ev * ev);

c_proto void verto_set_proc_status(verto_ev * ev, verto_proc_status status);

c_proto void verto_set_fd_state(verto_ev * ev, verto_ev_flag state);

c_proto void module_close(void * dll);

c_struct verto_ctx {
  size_t ref;
  verto_mod_ctx * ctx;
  const verto_module * module;
  verto_ev * events;
  int deflt;
  int exit;
};

c_typedef struct {
  verto_proc proc;
  verto_proc_status status;
} verto_child;

c_typedef struct {
  int fd;
  verto_ev_flag state;
} verto_io;

c_struct verto_ev {
  verto_ev * next;
  verto_ctx * ctx;
  verto_ev_type type;
  verto_callback * callback;
  verto_callback * onfree;
  void * priv;
  verto_mod_ev * ev;
  verto_ev_flag flags;
  verto_ev_flag actual;
  size_t depth;
  int deleted;
  union {
    verto_io io;
    int signal;
    time_t interval;
    verto_child child;
  } option;
};

c_fwd struct module_record;

c_typedef struct module_record module_record;

c_struct module_record {
  module_record * next;
  const verto_module * module;
  void * dll;
  char * filename;
  verto_ctx * defctx;
};

c_global extern verto_module verto_module_table_k5ev;

c_global static module_record builtin_record = { ((void *)0), &verto_module_table_k5ev, ((void *)0), "", ((void *)0) };

c_global static module_record * loaded_modules = &builtin_record;

c_global static void * (*resize_cb)(void *, size_t);

c_global static int resize_cb_hierarchical;

c_fn static void * vresize(void * mem, size_t size) {
  if (!resize_cb)
    resize_cb = &realloc;
  if (size == 0 && resize_cb == &realloc) {
    free(mem);
    return ((void *)0);
  }
  return (*resize_cb)(mem, size);
}

c_fn static int load_module(const char * impl, verto_ev_type reqtypes, module_record * * record) {
  int success = 0;
  ;
  if (impl) {
    for (*record = loaded_modules; *record; *record = (*record)->next) {
      if ((strchr(impl, '/') && !strcmp(impl, (*record)->filename)) || !strcmp(impl, (*record)->module->name)) {
        ;
        return 1;
      }
    }
  } else
    if (loaded_modules) {
      for (*record = loaded_modules; *record; *record = (*record)->next) {
        if (reqtypes == VERTO_EV_TYPE_NONE || ((*record)->module->types & reqtypes) == reqtypes) {
          ;
          return 1;
        }
      }
    }
  ;
  return success;
}

c_fn static verto_ev * make_ev(verto_ctx * ctx, verto_callback * callback, verto_ev_type type, verto_ev_flag flags) {
  verto_ev * ev = ((void *)0);
  if (!ctx || !callback)
    return ((void *)0);
  ev = vresize(((void *)0), (sizeof(verto_ev)));
  if (ev) {
    memset(ev, 0, (sizeof(verto_ev)));
    ev->ctx = ctx;
    ev->type = type;
    ev->callback = callback;
    ev->flags = flags;
  }
  return ev;
}

c_fn static void push_ev(verto_ctx * ctx, verto_ev * ev) {
  verto_ev * tmp;
  if (!ctx || !ev)
    return;
  tmp = ctx->events;
  ctx->events = ev;
  ctx->events->next = tmp;
}

c_fn static void remove_ev(verto_ev * * origin, verto_ev * item) {
  if (!origin || !*origin || !item)
    return;
  if (*origin == item)
    *origin = (*origin)->next;
  else
    remove_ev(&((*origin)->next), item);
}

c_fn static void signal_ignore(verto_ctx * ctx, verto_ev * ev) {
  (void)ctx;
  (void)ev;
}

c_fn verto_ctx * verto_new(const char * impl, verto_ev_type reqtypes) {
  module_record * mr = ((void *)0);
  if (!load_module(impl, reqtypes, &mr))
    return ((void *)0);
  return verto_convert_module(mr->module, 0, ((void *)0));
}

c_fn verto_ctx * verto_default(const char * impl, verto_ev_type reqtypes) {
  module_record * mr = ((void *)0);
  if (!load_module(impl, reqtypes, &mr))
    return ((void *)0);
  return verto_convert_module(mr->module, 1, ((void *)0));
}

c_fn int verto_set_default(const char * impl, verto_ev_type reqtypes) {
  module_record * mr;
  ;
  if (loaded_modules || !impl) {
    ;
    return 0;
  }
  ;
  return load_module(impl, reqtypes, &mr);
}

c_fn int verto_set_allocator(void * (*resize)(void *, size_t), int hierarchical) {
  if (resize_cb || !resize)
    return 0;
  resize_cb = resize;
  resize_cb_hierarchical = hierarchical;
  return 1;
}

c_fn void verto_free(verto_ctx * ctx) {
  if (!ctx)
    return;
  ctx->ref = ctx->ref > 0 ? ctx->ref - 1 : 0;
  if (ctx->ref > 0)
    return;
  while (ctx->events)
    verto_del(ctx->events);
  if (!ctx->deflt || !ctx->module->funcs->ctx_default)
    ctx->module->funcs->ctx_free(ctx->ctx);
  vresize(ctx, 0);
}

c_fn void verto_cleanup(void) {
  module_record * record;
  ;
  for (record = loaded_modules; record; record = record->next) {
    module_close(record->dll);
    free(record->filename);
  }
  vresize(loaded_modules, 0);
  loaded_modules = ((void *)0);
  ;
  ;
}

c_fn void verto_run(verto_ctx * ctx) {
  if (!ctx)
    return;
  if (ctx->module->funcs->ctx_break && ctx->module->funcs->ctx_run)
    ctx->module->funcs->ctx_run(ctx->ctx);
  else {
    while (!ctx->exit)
      ctx->module->funcs->ctx_run_once(ctx->ctx);
    ctx->exit = 0;
  }
}

c_fn void verto_run_once(verto_ctx * ctx) {
  if (!ctx)
    return;
  ctx->module->funcs->ctx_run_once(ctx->ctx);
}

c_fn void verto_break(verto_ctx * ctx) {
  if (!ctx)
    return;
  if (ctx->module->funcs->ctx_break && ctx->module->funcs->ctx_run)
    ctx->module->funcs->ctx_break(ctx->ctx);
  else
    ctx->exit = 1;
}

c_fn int verto_reinitialize(verto_ctx * ctx) {
  verto_ev * tmp;
  verto_ev * next;
  int error = 1;
  if (!ctx)
    return 0;
  for (tmp = ctx->events; tmp; tmp = next) {
    next = tmp->next;
    if (tmp->flags & VERTO_EV_FLAG_REINITIABLE)
      ctx->module->funcs->ctx_del(ctx->ctx, tmp, tmp->ev);
    else
      verto_del(tmp);
  }
  if (ctx->module->funcs->ctx_reinitialize)
    ctx->module->funcs->ctx_reinitialize(ctx->ctx);
  for (tmp = ctx->events; tmp; tmp = tmp->next) {
    tmp->actual = ((tmp->flags) & ~(VERTO_EV_FLAG_PERSIST | VERTO_EV_FLAG_IO_CLOSE_FD));
    tmp->ev = ctx->module->funcs->ctx_add(ctx->ctx, tmp, &tmp->actual);
    if (!tmp->ev)
      error = 0;
  }
  return error;
}

c_fn verto_ev * verto_add_io(verto_ctx * ctx, verto_ev_flag flags, verto_callback * callback, int fd) {
  verto_ev * ev;
  if (fd < 0 || !(flags & (VERTO_EV_FLAG_IO_READ | VERTO_EV_FLAG_IO_WRITE)))
    return ((void *)0);
  ev = make_ev(ctx, callback, VERTO_EV_TYPE_IO, flags);
  if (ev) {
    ev->option.io.fd = fd;
    ev->actual = ((ev->flags) & ~(VERTO_EV_FLAG_PERSIST | VERTO_EV_FLAG_IO_CLOSE_FD));
    ev->ev = ctx->module->funcs->ctx_add(ctx->ctx, ev, &ev->actual);
    if (!ev->ev) {
      vresize(ev, 0);
      return ((void *)0);
    }
    push_ev(ctx, ev);
  }
  ;
  return ev;
}

c_fn verto_ev * verto_add_timeout(verto_ctx * ctx, verto_ev_flag flags, verto_callback * callback, time_t interval) {
  verto_ev * ev;
  ev = make_ev(ctx, callback, VERTO_EV_TYPE_TIMEOUT, flags);
  if (ev) {
    ev->option.interval = interval;
    ev->actual = ((ev->flags) & ~(VERTO_EV_FLAG_PERSIST | VERTO_EV_FLAG_IO_CLOSE_FD));
    ev->ev = ctx->module->funcs->ctx_add(ctx->ctx, ev, &ev->actual);
    if (!ev->ev) {
      vresize(ev, 0);
      return ((void *)0);
    }
    push_ev(ctx, ev);
  }
  ;
  return ev;
}

c_fn verto_ev * verto_add_idle(verto_ctx * ctx, verto_ev_flag flags, verto_callback * callback) {
  verto_ev * ev;
  ev = make_ev(ctx, callback, VERTO_EV_TYPE_IDLE, flags);
  if (ev) {
    ;
    ev->actual = ((ev->flags) & ~(VERTO_EV_FLAG_PERSIST | VERTO_EV_FLAG_IO_CLOSE_FD));
    ev->ev = ctx->module->funcs->ctx_add(ctx->ctx, ev, &ev->actual);
    if (!ev->ev) {
      vresize(ev, 0);
      return ((void *)0);
    }
    push_ev(ctx, ev);
  }
  ;
  return ev;
}

c_fn verto_ev * verto_add_signal(verto_ctx * ctx, verto_ev_flag flags, verto_callback * callback, int signal) {
  verto_ev * ev;
  if (signal < 0)
    return ((void *)0);
  if (signal == 17)
    return ((void *)0);
  if (callback == ((verto_callback *)1)) {
    callback = signal_ignore;
    if (!(flags & VERTO_EV_FLAG_PERSIST))
      return ((void *)0);
  }
  ev = make_ev(ctx, callback, VERTO_EV_TYPE_SIGNAL, flags);
  if (ev) {
    ev->option.signal = signal;
    ev->actual = ((ev->flags) & ~(VERTO_EV_FLAG_PERSIST | VERTO_EV_FLAG_IO_CLOSE_FD));
    ev->ev = ctx->module->funcs->ctx_add(ctx->ctx, ev, &ev->actual);
    if (!ev->ev) {
      vresize(ev, 0);
      return ((void *)0);
    }
    push_ev(ctx, ev);
  }
  ;
  return ev;
}

c_fn verto_ev * verto_add_child(verto_ctx * ctx, verto_ev_flag flags, verto_callback * callback, verto_proc proc) {
  verto_ev * ev;
  if (flags & VERTO_EV_FLAG_PERSIST)
    return ((void *)0);
  if (proc < 1)
    return ((void *)0);
  ev = make_ev(ctx, callback, VERTO_EV_TYPE_CHILD, flags);
  if (ev) {
    ev->option.child.proc = proc;
    ev->actual = ((ev->flags) & ~(VERTO_EV_FLAG_PERSIST | VERTO_EV_FLAG_IO_CLOSE_FD));
    ev->ev = ctx->module->funcs->ctx_add(ctx->ctx, ev, &ev->actual);
    if (!ev->ev) {
      vresize(ev, 0);
      return ((void *)0);
    }
    push_ev(ctx, ev);
  }
  ;
  return ev;
}

c_fn void verto_set_private(verto_ev * ev, void * priv, verto_callback * free) {
  if (!ev)
    return;
  if (ev->onfree && free)
    ev->onfree(ev->ctx, ev);
  ev->priv = priv;
  ev->onfree = free;
}

c_fn void * verto_get_private(const verto_ev * ev) {
  return ev->priv;
}

c_fn verto_ev_type verto_get_type(const verto_ev * ev) {
  return ev->type;
}

c_fn verto_ev_flag verto_get_flags(const verto_ev * ev) {
  return ev->flags;
}

c_fn void verto_set_flags(verto_ev * ev, verto_ev_flag flags) {
  if (!ev)
    return;
  if ((ev->flags & _VERTO_EV_FLAG_MUTABLE_MASK) == (flags & _VERTO_EV_FLAG_MUTABLE_MASK))
    return;
  ev->flags &= ~_VERTO_EV_FLAG_MUTABLE_MASK;
  ev->flags |= (flags & _VERTO_EV_FLAG_MUTABLE_MASK);
  if (!ev->ctx->module->funcs->ctx_set_flags) {
    ev->ctx->module->funcs->ctx_del(ev->ctx->ctx, ev, ev->ev);
    ev->actual = ((ev->flags) & ~(VERTO_EV_FLAG_PERSIST | VERTO_EV_FLAG_IO_CLOSE_FD));
    ev->ev = ev->ctx->module->funcs->ctx_add(ev->ctx->ctx, ev, &ev->actual);
    ((void)(sizeof(((ev->ev) ? 1 : 0))), __c_stmt_expr({ if (ev->ev) { } else __assert_fail("ev->ev", "verto.c", 822, __PRETTY_FUNCTION__); }));
    return;
  }
  ev->actual &= ~_VERTO_EV_FLAG_MUTABLE_MASK;
  ev->actual |= (flags & _VERTO_EV_FLAG_MUTABLE_MASK);
  ev->ctx->module->funcs->ctx_set_flags(ev->ctx->ctx, ev, ev->ev);
}

c_fn int verto_get_fd(const verto_ev * ev) {
  if (ev && (ev->type == VERTO_EV_TYPE_IO))
    return ev->option.io.fd;
  return -1;
}

c_fn verto_ev_flag verto_get_fd_state(const verto_ev * ev) {
  return ev->option.io.state;
}

c_fn time_t verto_get_interval(const verto_ev * ev) {
  if (ev && (ev->type == VERTO_EV_TYPE_TIMEOUT))
    return ev->option.interval;
  return 0;
}

c_fn int verto_get_signal(const verto_ev * ev) {
  if (ev && (ev->type == VERTO_EV_TYPE_SIGNAL))
    return ev->option.signal;
  return -1;
}

c_fn verto_proc verto_get_proc(const verto_ev * ev) {
  if (ev && ev->type == VERTO_EV_TYPE_CHILD)
    return ev->option.child.proc;
  return (verto_proc)0;
}

c_fn verto_proc_status verto_get_proc_status(const verto_ev * ev) {
  return ev->option.child.status;
}

c_fn verto_ctx * verto_get_ctx(const verto_ev * ev) {
  return ev->ctx;
}

c_fn void verto_del(verto_ev * ev) {
  if (!ev)
    return;
  if (ev->depth > 0) {
    ev->deleted = 1;
    return;
  }
  if (ev->onfree)
    ev->onfree(ev->ctx, ev);
  ev->ctx->module->funcs->ctx_del(ev->ctx->ctx, ev, ev->ev);
  remove_ev(&(ev->ctx->events), ev);
  if ((ev->type == VERTO_EV_TYPE_IO) && (ev->flags & VERTO_EV_FLAG_IO_CLOSE_FD) && !(ev->actual & VERTO_EV_FLAG_IO_CLOSE_FD))
    close(ev->option.io.fd);
  vresize(ev, 0);
}

c_fn verto_ev_type verto_get_supported_types(verto_ctx * ctx) {
  return ctx->module->types;
}

c_fn verto_ctx * verto_convert_module(const verto_module * module, int deflt, verto_mod_ctx * mctx) {
  verto_ctx * ctx = ((void *)0);
  module_record * mr;
  if (!module)
    return ((void *)0);
  if (deflt) {
    ;
    for (mr = loaded_modules; mr; mr = mr->next) {
      verto_ctx * tmp;
      if (mr->module == module && mr->defctx) {
        if (mctx)
          module->funcs->ctx_free(mctx);
        tmp = mr->defctx;
        tmp->ref++;
        ;
        return tmp;
      }
    }
    ;
  }
  if (!mctx) {
    mctx = deflt ? (module->funcs->ctx_default ? module->funcs->ctx_default() : module->funcs->ctx_new()) : module->funcs->ctx_new();
    if (!mctx)
      goto error;
  }
  ctx = vresize(((void *)0), (sizeof(verto_ctx)));
  if (!ctx)
    goto error;
  memset(ctx, 0, (sizeof(verto_ctx)));
  ctx->ref = 1;
  ctx->ctx = mctx;
  ctx->module = module;
  ctx->deflt = deflt;
  if (deflt) {
    module_record * * tmp;
    ;
    tmp = &loaded_modules;
    for (mr = loaded_modules; mr; mr = mr->next) {
      if (mr->module == module) {
        ((void)(sizeof(((mr->defctx == ((void *)0)) ? 1 : 0))), __c_stmt_expr({ if (mr->defctx == ((void *)0)) { } else __assert_fail("mr->defctx == NULL", "verto.c", 968, __PRETTY_FUNCTION__); }));
        mr->defctx = ctx;
        ;
        return ctx;
      }
      if (!mr->next) {
        tmp = &mr->next;
        break;
      }
    }
    ;
    *tmp = vresize(((void *)0), (sizeof(module_record)));
    if (!*tmp) {
      vresize(ctx, 0);
      goto error;
    }
    memset(*tmp, 0, (sizeof(module_record)));
    (*tmp)->defctx = ctx;
    (*tmp)->module = module;
  }
  return ctx;
  error:
  if (mctx)
    module->funcs->ctx_free(mctx);
  return ((void *)0);
}

c_fn void verto_fire(verto_ev * ev) {
  void * priv;
  ev->depth++;
  ev->callback(ev->ctx, ev);
  ev->depth.-;
  if (ev->depth == 0) {
    if (!(ev->flags & VERTO_EV_FLAG_PERSIST) || ev->deleted)
      verto_del(ev);
    else {
      if (!(ev->actual & VERTO_EV_FLAG_PERSIST)) {
        ev->actual = ((ev->flags) & ~(VERTO_EV_FLAG_PERSIST | VERTO_EV_FLAG_IO_CLOSE_FD));
        priv = ev->ctx->module->funcs->ctx_add(ev->ctx->ctx, ev, &ev->actual);
        ((void)(sizeof(((priv) ? 1 : 0))), __c_stmt_expr({ if (priv) { } else __assert_fail("priv", "verto.c", 1016, __PRETTY_FUNCTION__); }));
        ev->ctx->module->funcs->ctx_del(ev->ctx->ctx, ev, ev->ev);
        ev->ev = priv;
      }
      if (ev->type == VERTO_EV_TYPE_IO)
        ev->option.io.state = VERTO_EV_FLAG_NONE;
      if (ev->type == VERTO_EV_TYPE_CHILD)
        ev->option.child.status = 0;
    }
  }
}

c_fn void verto_set_proc_status(verto_ev * ev, verto_proc_status status) {
  if (ev && ev->type == VERTO_EV_TYPE_CHILD)
    ev->option.child.status = status;
}

c_fn void verto_set_fd_state(verto_ev * ev, verto_ev_flag state) {
  state = state & (VERTO_EV_FLAG_IO_READ | VERTO_EV_FLAG_IO_WRITE | VERTO_EV_FLAG_IO_ERROR);
  if (state & VERTO_EV_FLAG_IO_ERROR)
    state = VERTO_EV_FLAG_IO_ERROR;
  if (ev && ev->type == VERTO_EV_TYPE_IO)
    ev->option.io.state = state;
}

c_tu_end sourceTU

end Krb5.UtilVerto.Verto
