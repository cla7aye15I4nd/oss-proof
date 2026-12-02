import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenLDAP.Libldap.Avl

open C99

c_tu_begin sourceTU "libraries/libldap/avl.c"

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

c_typedef unsigned long ber_len_t;

c_proto extern void * ber_memalloc(ber_len_t s);

c_proto extern void * ber_memrealloc(void * p, ber_len_t s);

c_proto extern void ber_memfree(void * p);

c_fwd struct avlnode;

c_typedef struct avlnode Avlnode;

c_struct avlnode {
  void * avl_data;
  struct avlnode * avl_link[2];
  char avl_bits[2];
  signed char avl_bf;
};

c_typedef int (*AVL_APPLY)(void *, void *);

c_typedef int (*AVL_CMP)(const void *, const void *);

c_typedef int (*AVL_DUP)(void *, void *);

c_typedef void (*AVL_FREE)(void *);

c_proto extern int ldap_avl_free(Avlnode * root, AVL_FREE dfree);

c_proto extern int ldap_avl_insert(Avlnode * * arg0, void * arg1, AVL_CMP arg2, AVL_DUP arg3);

c_proto extern void * ldap_avl_delete(Avlnode * * arg0, void * arg1, AVL_CMP arg2);

c_proto extern void * ldap_avl_find(Avlnode * arg0, const void * arg1, AVL_CMP arg2);

c_proto extern Avlnode * ldap_avl_find2(Avlnode * arg0, const void * arg1, AVL_CMP arg2);

c_proto extern void * ldap_avl_find_lin(Avlnode * arg0, const void * arg1, AVL_CMP arg2);

c_proto extern int ldap_avl_dup_error(void * arg0, void * arg1);

c_proto extern int ldap_avl_dup_ok(void * arg0, void * arg1);

c_proto extern int ldap_avl_apply(Avlnode * arg0, AVL_APPLY arg1, void * arg2, int arg3, int arg4);

c_proto extern int ldap_avl_prefixapply(Avlnode * arg0, void * arg1, AVL_CMP arg2, void * arg3, AVL_CMP arg4, void * arg5, int arg6);

c_global static const int avl_bfs[2] = { (-1), 1 };

c_fn int ldap_avl_insert(Avlnode * * root, void * data, AVL_CMP fcmp, AVL_DUP fdup) {
  Avlnode * t;
  Avlnode * p;
  Avlnode * s;
  Avlnode * q;
  Avlnode * r;
  int a;
  int cmp;
  int ncmp;
  if (*root == ((void *)0)) {
    if ((r = (Avlnode *)ber_memalloc((sizeof(Avlnode)))) == ((void *)0)) {
      return (-1);
    }
    r->avl_link[0] = r->avl_link[1] = ((void *)0);
    r->avl_data = data;
    r->avl_bits[0] = r->avl_bits[1] = 0;
    r->avl_bf = 0;
    *root = r;
    return (0);
  }
  t = ((void *)0);
  s = p = *root;
  while (1) {
    cmp = fcmp(data, p->avl_data);
    if (cmp == 0)
      return (*fdup)(p->avl_data, data);
    cmp = (cmp > 0);
    q = p->avl_link[cmp];
    if (q == ((void *)0)) {
      if ((q = (Avlnode *)ber_memalloc((sizeof(Avlnode)))) == ((void *)0)) {
        return (-1);
      }
      q->avl_link[0] = q->avl_link[1] = ((void *)0);
      q->avl_data = data;
      q->avl_bits[0] = q->avl_bits[1] = 0;
      q->avl_bf = 0;
      p->avl_link[cmp] = q;
      break;
    } else
      if (q->avl_bf) {
        t = p;
        s = q;
      }
    p = q;
  }
  cmp = fcmp(data, s->avl_data) > 0;
  r = p = s->avl_link[cmp];
  a = avl_bfs[cmp];
  while (p != q) {
    cmp = fcmp(data, p->avl_data) > 0;
    p->avl_bf = avl_bfs[cmp];
    p = p->avl_link[cmp];
  }
  if (s->avl_bf == 0) {
    s->avl_bf = a;
    return 0;
  } else
    if (s->avl_bf == -a) {
      s->avl_bf = 0;
      return 0;
    } else
      if (s->avl_bf == a) {
        cmp = (a > 0);
        ncmp = !cmp;
        if (r->avl_bf == a) {
          p = r;
          s->avl_link[cmp] = r->avl_link[ncmp];
          r->avl_link[ncmp] = s;
          s->avl_bf = 0;
          r->avl_bf = 0;
        } else
          if (r->avl_bf == -a) {
            p = r->avl_link[ncmp];
            r->avl_link[ncmp] = p->avl_link[cmp];
            p->avl_link[cmp] = r;
            s->avl_link[cmp] = p->avl_link[ncmp];
            p->avl_link[ncmp] = s;
            if (p->avl_bf == a) {
              s->avl_bf = -a;
              r->avl_bf = 0;
            } else
              if (p->avl_bf == -a) {
                s->avl_bf = 0;
                r->avl_bf = a;
              } else {
                s->avl_bf = 0;
                r->avl_bf = 0;
              }
            p->avl_bf = 0;
          }
        if (t == ((void *)0))
          *root = p;
        else
          if (s == t->avl_link[1])
            t->avl_link[1] = p;
          else
            t->avl_link[0] = p;
      }
  return 0;
}

c_fn void * ldap_avl_delete(Avlnode * * root, void * data, AVL_CMP fcmp) {
  Avlnode * p;
  Avlnode * q;
  Avlnode * r;
  Avlnode * top;
  int side;
  int side_bf;
  int shorter;
  int nside;
  Avlnode * pptr[64];
  unsigned char pdir[64];
  int depth = 0;
  if (*root == ((void *)0))
    return ((void *)0);
  p = *root;
  while (1) {
    side = fcmp(data, p->avl_data);
    if (!side)
      break;
    side = (side > 0);
    pdir[depth] = side;
    pptr[depth++] = p;
    p = p->avl_link[side];
    if (p == ((void *)0))
      return p;
  }
  data = p->avl_data;
  if (p->avl_link[0] && p->avl_link[1]) {
    q = p->avl_link[0];
    side = depth;
    pdir[depth++] = 0;
    while (q->avl_link[1]) {
      pdir[depth] = 1;
      pptr[depth++] = q;
      q = q->avl_link[1];
    }
    r = p->avl_link[0];
    p->avl_link[0] = q->avl_link[0];
    q->avl_link[0] = r;
    q->avl_link[1] = p->avl_link[1];
    p->avl_link[1] = ((void *)0);
    q->avl_bf = p->avl_bf;
    pptr[side] = q;
    if (side) {
      r = pptr[side - 1];
      r->avl_link[pdir[side - 1]] = q;
    } else {
      *root = q;
    }
    if (depth - side > 1) {
      r = pptr[depth - 1];
      r->avl_link[1] = p;
    } else {
      q->avl_link[0] = p;
    }
  }
  q = p->avl_link[0] ? p->avl_link[0] : p->avl_link[1];
  ber_memfree(p);
  if (!depth) {
    *root = q;
    return data;
  }
  depth.-;
  p = pptr[depth];
  side = pdir[depth];
  p->avl_link[side] = q;
  top = ((void *)0);
  shorter = 1;
  while (shorter) {
    p = pptr[depth];
    side = pdir[depth];
    nside = !side;
    side_bf = avl_bfs[side];
    if (p->avl_bf == 0) {
      p->avl_bf = avl_bfs[nside];
      shorter = 0;
    } else
      if (p->avl_bf == side_bf) {
        p->avl_bf = 0;
      } else {
        if (depth)
          top = pptr[depth - 1];
        else
          top = ((void *)0);
        q = p->avl_link[nside];
        if (q->avl_bf == 0) {
          p->avl_link[nside] = q->avl_link[side];
          q->avl_link[side] = p;
          shorter = 0;
          q->avl_bf = side_bf;
          p->avl_bf = (-side_bf);
        } else
          if (q->avl_bf == p->avl_bf) {
            p->avl_link[nside] = q->avl_link[side];
            q->avl_link[side] = p;
            shorter = 1;
            q->avl_bf = 0;
            p->avl_bf = 0;
          } else {
            r = q->avl_link[side];
            q->avl_link[side] = r->avl_link[nside];
            r->avl_link[nside] = q;
            p->avl_link[nside] = r->avl_link[side];
            r->avl_link[side] = p;
            if (r->avl_bf == side_bf) {
              q->avl_bf = (-side_bf);
              p->avl_bf = 0;
            } else
              if (r->avl_bf == (-side_bf)) {
                q->avl_bf = 0;
                p->avl_bf = side_bf;
              } else {
                q->avl_bf = 0;
                p->avl_bf = 0;
              }
            r->avl_bf = 0;
            q = r;
          }
        if (top == ((void *)0)) {
          *root = q;
        } else
          if (top->avl_link[0] == p) {
            top->avl_link[0] = q;
          } else {
            top->avl_link[1] = q;
          }
        p = q;
      }
    if (!depth)
      break;
    depth.-;
  }
  return data;
}

c_fn static int avl_inapply(Avlnode * root, AVL_APPLY fn, void * arg, int stopflag) {
  if (root == 0)
    return ((-6));
  if (root->avl_link[0] != 0)
    if (avl_inapply(root->avl_link[0], fn, arg, stopflag) == stopflag)
      return (stopflag);
  if ((*fn)(root->avl_data, arg) == stopflag)
    return (stopflag);
  if (root->avl_link[1] == 0)
    return ((-6));
  else
    return (avl_inapply(root->avl_link[1], fn, arg, stopflag));
}

c_fn static int avl_postapply(Avlnode * root, AVL_APPLY fn, void * arg, int stopflag) {
  if (root == 0)
    return ((-6));
  if (root->avl_link[0] != 0)
    if (avl_postapply(root->avl_link[0], fn, arg, stopflag) == stopflag)
      return (stopflag);
  if (root->avl_link[1] != 0)
    if (avl_postapply(root->avl_link[1], fn, arg, stopflag) == stopflag)
      return (stopflag);
  return ((*fn)(root->avl_data, arg));
}

c_fn static int avl_preapply(Avlnode * root, AVL_APPLY fn, void * arg, int stopflag) {
  if (root == 0)
    return ((-6));
  if ((*fn)(root->avl_data, arg) == stopflag)
    return (stopflag);
  if (root->avl_link[0] != 0)
    if (avl_preapply(root->avl_link[0], fn, arg, stopflag) == stopflag)
      return (stopflag);
  if (root->avl_link[1] == 0)
    return ((-6));
  else
    return (avl_preapply(root->avl_link[1], fn, arg, stopflag));
}

c_fn int ldap_avl_apply(Avlnode * root, AVL_APPLY fn, void * arg, int stopflag, int type) {
  switch (type) {
  case 2:
    return (avl_inapply(root, fn, arg, stopflag));
  case 1:
    return (avl_preapply(root, fn, arg, stopflag));
  case 3:
    return (avl_postapply(root, fn, arg, stopflag));
  default:
    fprintf(stderr, "Invalid traversal type %d\x0a", type);
  return (-1);
  }
}

c_fn int ldap_avl_prefixapply(Avlnode * root, void * data, AVL_CMP fmatch, void * marg, AVL_CMP fcmp, void * carg, int stopflag) {
  int cmp;
  if (root == 0)
    return ((-6));
  cmp = (*fcmp)(data, root->avl_data);
  if (cmp == 0) {
    if ((*fmatch)(root->avl_data, marg) == stopflag)
      return (stopflag);
    if (root->avl_link[0] != 0)
      if (ldap_avl_prefixapply(root->avl_link[0], data, fmatch, marg, fcmp, carg, stopflag) == stopflag)
        return (stopflag);
    if (root->avl_link[1] != 0)
      return (ldap_avl_prefixapply(root->avl_link[1], data, fmatch, marg, fcmp, carg, stopflag));
    else
      return ((-6));
  } else
    if (cmp < 0) {
      if (root->avl_link[0] != 0)
        return (ldap_avl_prefixapply(root->avl_link[0], data, fmatch, marg, fcmp, carg, stopflag));
    } else {
      if (root->avl_link[1] != 0)
        return (ldap_avl_prefixapply(root->avl_link[1], data, fmatch, marg, fcmp, carg, stopflag));
    }
  return ((-6));
}

c_fn int ldap_avl_free(Avlnode * root, AVL_FREE dfree) {
  int nleft;
  int nright;
  if (root == 0)
    return (0);
  nleft = nright = 0;
  if (root->avl_link[0] != 0)
    nleft = ldap_avl_free(root->avl_link[0], dfree);
  if (root->avl_link[1] != 0)
    nright = ldap_avl_free(root->avl_link[1], dfree);
  if (dfree)
    (*dfree)(root->avl_data);
  ber_memfree(root);
  return (nleft + nright + 1);
}

c_fn Avlnode * ldap_avl_find2(Avlnode * root, const void * data, AVL_CMP fcmp) {
  int cmp;
  while (root != 0 && (cmp = (*fcmp)(data, root->avl_data)) != 0) {
    cmp = cmp > 0;
    root = root->avl_link[cmp];
  }
  return root;
}

c_fn void * ldap_avl_find(Avlnode * root, const void * data, AVL_CMP fcmp) {
  int cmp;
  while (root != 0 && (cmp = (*fcmp)(data, root->avl_data)) != 0) {
    cmp = cmp > 0;
    root = root->avl_link[cmp];
  }
  return (root ? root->avl_data : 0);
}

c_fn void * ldap_avl_find_lin(Avlnode * root, const void * data, AVL_CMP fcmp) {
  void * res;
  if (root == 0)
    return (((void *)0));
  if ((*fcmp)(data, root->avl_data) == 0)
    return (root->avl_data);
  if (root->avl_link[0] != 0)
    if ((res = ldap_avl_find_lin(root->avl_link[0], data, fcmp)) != ((void *)0))
      return (res);
  if (root->avl_link[1] == 0)
    return (((void *)0));
  else
    return (ldap_avl_find_lin(root->avl_link[1], data, fcmp));
}

c_global static void * * avl_list;

c_global static int avl_maxlist;

c_global static int ldap_avl_nextlist;

c_fn static int avl_buildlist(void * data, void * arg) {
  static int slots;
  if (avl_list == (void * *)0) {
    avl_list = (void * *)ber_memalloc(100 * (sizeof(void *)));
    slots = 100;
    avl_maxlist = 0;
  } else
    if (avl_maxlist == slots) {
      slots += 100;
      avl_list = (void * *)ber_memrealloc((char *)avl_list, (unsigned int)slots * (sizeof(void *)));
    }
  avl_list[avl_maxlist++] = data;
  return (0);
}

c_fn void * ldap_avl_getfirst(Avlnode * root) {
  if (avl_list) {
    ber_memfree((char *)avl_list);
    avl_list = (void * *)0;
  }
  avl_maxlist = 0;
  ldap_avl_nextlist = 0;
  if (root == 0)
    return (0);
  (void)ldap_avl_apply(root, avl_buildlist, (void *)0, -1, 2);
  return (avl_list[ldap_avl_nextlist++]);
}

c_fn void * ldap_avl_getnext(void) {
  if (avl_list == 0)
    return (0);
  if (ldap_avl_nextlist == avl_maxlist) {
    ber_memfree((void *)avl_list);
    avl_list = (void * *)0;
    return (0);
  }
  return (avl_list[ldap_avl_nextlist++]);
}

c_fn int ldap_avl_dup_error(void * left, void * right) {
  return (-1);
}

c_fn int ldap_avl_dup_ok(void * left, void * right) {
  return (0);
}

c_tu_end sourceTU

end OpenLDAP.Libldap.Avl
