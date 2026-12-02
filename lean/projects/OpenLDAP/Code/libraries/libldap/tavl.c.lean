import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenLDAP.Libldap.Tavl

open C99

c_tu_begin sourceTU "libraries/libldap/tavl.c"

c_typedef unsigned long ber_len_t;

c_proto extern void * ber_memalloc(ber_len_t s);

c_proto extern void ber_memfree(void * p);

c_fwd struct tavlnode;

c_typedef struct tavlnode TAvlnode;

c_struct tavlnode {
  void * avl_data;
  struct tavlnode * avl_link[2];
  char avl_bits[2];
  signed char avl_bf;
};

c_typedef int (*AVL_CMP)(const void *, const void *);

c_typedef int (*AVL_DUP)(void *, void *);

c_typedef void (*AVL_FREE)(void *);

c_proto extern int ldap_tavl_free(TAvlnode * root, AVL_FREE dfree);

c_proto extern int ldap_tavl_insert(TAvlnode * * arg0, void * arg1, AVL_CMP arg2, AVL_DUP arg3);

c_proto extern void * ldap_tavl_delete(TAvlnode * * arg0, void * arg1, AVL_CMP arg2);

c_proto extern void * ldap_tavl_find(TAvlnode * arg0, const void * arg1, AVL_CMP arg2);

c_proto extern TAvlnode * ldap_tavl_find2(TAvlnode * arg0, const void * arg1, AVL_CMP arg2);

c_proto extern TAvlnode * ldap_tavl_find3(TAvlnode * arg0, const void * arg1, AVL_CMP arg2, int * ret);

c_proto extern TAvlnode * ldap_tavl_end(TAvlnode * arg0, int direction);

c_proto extern TAvlnode * ldap_tavl_next(TAvlnode * arg0, int direction);

c_global static const int avl_bfs[2] = { (-1), 1 };

c_fn int ldap_tavl_insert(TAvlnode * * root, void * data, AVL_CMP fcmp, AVL_DUP fdup) {
  TAvlnode * t;
  TAvlnode * p;
  TAvlnode * s;
  TAvlnode * q;
  TAvlnode * r;
  int a;
  int cmp;
  int ncmp;
  if (*root == ((void *)0)) {
    if ((r = (TAvlnode *)ber_memalloc((sizeof(TAvlnode)))) == ((void *)0)) {
      return (-1);
    }
    r->avl_link[0] = r->avl_link[1] = ((void *)0);
    r->avl_data = data;
    r->avl_bf = 0;
    r->avl_bits[0] = r->avl_bits[1] = 1;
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
    q = ((p)->avl_bits[cmp]) == 0 ? (p)->avl_link[cmp] : ((void *)0);
    if (q == ((void *)0)) {
      if ((q = (TAvlnode *)ber_memalloc((sizeof(TAvlnode)))) == ((void *)0)) {
        return (-1);
      }
      q->avl_link[cmp] = p->avl_link[cmp];
      q->avl_link[!cmp] = p;
      q->avl_data = data;
      q->avl_bf = 0;
      q->avl_bits[0] = q->avl_bits[1] = 1;
      p->avl_link[cmp] = q;
      p->avl_bits[cmp] = 0;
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
          if (r->avl_bits[ncmp] == 1) {
            r->avl_bits[ncmp] = 0;
            s->avl_bits[cmp] = 1;
          } else {
            s->avl_link[cmp] = r->avl_link[ncmp];
            r->avl_link[ncmp] = s;
          }
          s->avl_bf = 0;
          r->avl_bf = 0;
        } else
          if (r->avl_bf == -a) {
            p = r->avl_link[ncmp];
            if (p->avl_bits[cmp] == 1) {
              p->avl_bits[cmp] = 0;
              r->avl_bits[ncmp] = 1;
            } else {
              r->avl_link[ncmp] = p->avl_link[cmp];
              p->avl_link[cmp] = r;
            }
            if (p->avl_bits[ncmp] == 1) {
              p->avl_bits[ncmp] = 0;
              s->avl_link[cmp] = p;
              s->avl_bits[cmp] = 1;
            } else {
              s->avl_link[cmp] = p->avl_link[ncmp];
              p->avl_link[ncmp] = s;
            }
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

c_fn void * ldap_tavl_delete(TAvlnode * * root, void * data, AVL_CMP fcmp) {
  TAvlnode * p;
  TAvlnode * q;
  TAvlnode * r;
  TAvlnode * top;
  int side;
  int side_bf;
  int shorter;
  int nside = -1;
  TAvlnode * pptr[64];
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
    if (p->avl_bits[side] == 1)
      return ((void *)0);
    p = p->avl_link[side];
  }
  data = p->avl_data;
  if (p->avl_bits[0] == 0 && p->avl_bits[1] == 0 && p->avl_link[0] && p->avl_link[1]) {
    q = p->avl_link[0];
    side = depth;
    pdir[depth++] = 0;
    while (q->avl_bits[1] == 0 && q->avl_link[1]) {
      pdir[depth] = 1;
      pptr[depth++] = q;
      q = q->avl_link[1];
    }
    r = p->avl_link[0];
    p->avl_link[0] = q->avl_link[0];
    q->avl_link[0] = r;
    q->avl_link[1] = p->avl_link[1];
    p->avl_link[1] = q;
    p->avl_bits[0] = q->avl_bits[0];
    p->avl_bits[1] = q->avl_bits[1];
    q->avl_bits[0] = q->avl_bits[1] = 0;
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
    r = q->avl_link[1];
    while (r->avl_bits[0] == 0 && r->avl_link[0])
      r = r->avl_link[0];
    r->avl_link[0] = q;
  }
  if (p->avl_link[0] && p->avl_bits[0] == 0) {
    q = p->avl_link[0];
    r = p->avl_link[1];
    nside = 1;
  } else
    if (p->avl_link[1] && p->avl_bits[1] == 0) {
      q = p->avl_link[1];
      r = p->avl_link[0];
      nside = 0;
    } else {
      q = ((void *)0);
      if (depth > 0)
        r = p->avl_link[pdir[depth - 1]];
      else
        r = ((void *)0);
    }
  ber_memfree(p);
  if (q) {
    for (; q->avl_bits[nside] == 0 && q->avl_link[nside]; q = q->avl_link[nside])
      ;
    q->avl_link[nside] = r;
  }
  if (!depth) {
    *root = q;
    return data;
  }
  depth.-;
  p = pptr[depth];
  side = pdir[depth];
  p->avl_link[side] = q;
  if (!q) {
    p->avl_bits[side] = 1;
    p->avl_link[side] = r;
  }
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
          if (q->avl_bits[side] == 1) {
            q->avl_bits[side] = 0;
            p->avl_bits[nside] = 1;
          } else {
            p->avl_link[nside] = q->avl_link[side];
            q->avl_link[side] = p;
          }
          shorter = 0;
          q->avl_bf = side_bf;
          p->avl_bf = (-side_bf);
        } else
          if (q->avl_bf == p->avl_bf) {
            if (q->avl_bits[side] == 1) {
              q->avl_bits[side] = 0;
              p->avl_bits[nside] = 1;
            } else {
              p->avl_link[nside] = q->avl_link[side];
              q->avl_link[side] = p;
            }
            shorter = 1;
            q->avl_bf = 0;
            p->avl_bf = 0;
          } else {
            r = q->avl_link[side];
            if (r->avl_bits[nside] == 1) {
              r->avl_bits[nside] = 0;
              q->avl_bits[side] = 1;
            } else {
              q->avl_link[side] = r->avl_link[nside];
              r->avl_link[nside] = q;
            }
            if (r->avl_bits[side] == 1) {
              r->avl_bits[side] = 0;
              p->avl_bits[nside] = 1;
              p->avl_link[nside] = r;
            } else {
              p->avl_link[nside] = r->avl_link[side];
              r->avl_link[side] = p;
            }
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

c_fn int ldap_tavl_free(TAvlnode * root, AVL_FREE dfree) {
  int nleft;
  int nright;
  if (root == 0)
    return (0);
  nleft = ldap_tavl_free(((root)->avl_bits[0]) == 0 ? (root)->avl_link[0] : ((void *)0), dfree);
  nright = ldap_tavl_free(((root)->avl_bits[1]) == 0 ? (root)->avl_link[1] : ((void *)0), dfree);
  if (dfree)
    (*dfree)(root->avl_data);
  ber_memfree(root);
  return (nleft + nright + 1);
}

c_fn TAvlnode * ldap_tavl_find3(TAvlnode * root, const void * data, AVL_CMP fcmp, int * ret) {
  int cmp = -1;
  int dir;
  TAvlnode * prev = root;
  while (root != 0 && (cmp = (*fcmp)(data, root->avl_data)) != 0) {
    prev = root;
    dir = cmp > 0;
    root = ((root)->avl_bits[dir]) == 0 ? (root)->avl_link[dir] : ((void *)0);
  }
  *ret = cmp;
  return root ? root : prev;
}

c_fn TAvlnode * ldap_tavl_find2(TAvlnode * root, const void * data, AVL_CMP fcmp) {
  int cmp;
  while (root != 0 && (cmp = (*fcmp)(data, root->avl_data)) != 0) {
    cmp = cmp > 0;
    root = ((root)->avl_bits[cmp]) == 0 ? (root)->avl_link[cmp] : ((void *)0);
  }
  return root;
}

c_fn void * ldap_tavl_find(TAvlnode * root, const void * data, AVL_CMP fcmp) {
  int cmp;
  while (root != 0 && (cmp = (*fcmp)(data, root->avl_data)) != 0) {
    cmp = cmp > 0;
    root = ((root)->avl_bits[cmp]) == 0 ? (root)->avl_link[cmp] : ((void *)0);
  }
  return (root ? root->avl_data : 0);
}

c_fn TAvlnode * ldap_tavl_end(TAvlnode * root, int dir) {
  if (root) {
    while (root->avl_bits[dir] == 0)
      root = root->avl_link[dir];
  }
  return root;
}

c_fn TAvlnode * ldap_tavl_next(TAvlnode * root, int dir) {
  if (root) {
    int c = root->avl_bits[dir];
    root = root->avl_link[dir];
    if (c == 0) {
      dir ^= 1;
      while (root->avl_bits[dir] == 0)
        root = root->avl_link[dir];
    }
  }
  return root;
}

c_tu_end sourceTU

end OpenLDAP.Libldap.Tavl
