import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.CryptoRbtree.Rbtree

open C99

c_tu_begin sourceTU "crypto/rbtree/rbtree.c"

c_typedef unsigned long uintptr_t;

c_struct ossl_rbt_type {
  int (*t_compare)(const void *, const void *);
  uintptr_t t_offset;
};

c_fwd struct ossl_rbt_entry;

c_struct ossl_rbt_tree {
  struct ossl_rbt_entry * rb_root;
};

c_struct ossl_rbt_entry {
  struct ossl_rbt_entry * rb_parent;
  struct ossl_rbt_entry * rb_left;
  struct ossl_rbt_entry * rb_right;
  unsigned int rb_color;
};

c_fn static struct ossl_rbt_entry * rbt_n2e(const struct ossl_rbt_type * t, void * node) {
  uintptr_t addr = (uintptr_t)node;
  return (struct ossl_rbt_entry *)(addr + t->t_offset);
}

c_fn static void * rbt_e2n(const struct ossl_rbt_type * t, struct ossl_rbt_entry * rbe) {
  uintptr_t addr = (uintptr_t)rbe;
  return (void *)(addr - t->t_offset);
}

c_fn static void rbe_set(struct ossl_rbt_entry * rbe, struct ossl_rbt_entry * parent) {
  (rbe)->rb_parent = parent;
  (rbe)->rb_left = (rbe)->rb_right = ((void *)0);
  (rbe)->rb_color = 1;
}

c_fn static void rbe_set_blackred(struct ossl_rbt_entry * black, struct ossl_rbt_entry * red) {
  (black)->rb_color = 0;
  (red)->rb_color = 1;
}

c_fn static void rbe_rotate_left(struct ossl_rbt_tree * rbt, struct ossl_rbt_entry * rbe) {
  struct ossl_rbt_entry * parent;
  struct ossl_rbt_entry * tmp;
  tmp = (rbe)->rb_right;
  (rbe)->rb_right = (tmp)->rb_left;
  if ((rbe)->rb_right != ((void *)0))
    ((tmp)->rb_left)->rb_parent = rbe;
  parent = (rbe)->rb_parent;
  (tmp)->rb_parent = parent;
  if (parent != ((void *)0)) {
    if (rbe == (parent)->rb_left)
      (parent)->rb_left = tmp;
    else
      (parent)->rb_right = tmp;
  } else
    (rbt)->rb_root = tmp;
  (tmp)->rb_left = rbe;
  (rbe)->rb_parent = tmp;
}

c_fn static void rbe_rotate_right(struct ossl_rbt_tree * rbt, struct ossl_rbt_entry * rbe) {
  struct ossl_rbt_entry * parent;
  struct ossl_rbt_entry * tmp;
  tmp = (rbe)->rb_left;
  (rbe)->rb_left = (tmp)->rb_right;
  if ((rbe)->rb_left != ((void *)0))
    ((tmp)->rb_right)->rb_parent = rbe;
  parent = (rbe)->rb_parent;
  (tmp)->rb_parent = parent;
  if (parent != ((void *)0)) {
    if (rbe == (parent)->rb_left)
      (parent)->rb_left = tmp;
    else
      (parent)->rb_right = tmp;
  } else
    (rbt)->rb_root = tmp;
  (tmp)->rb_right = rbe;
  (rbe)->rb_parent = tmp;
}

c_fn static void rbe_insert_color(struct ossl_rbt_tree * rbt, struct ossl_rbt_entry * rbe) {
  struct ossl_rbt_entry * parent;
  struct ossl_rbt_entry * gparent;
  struct ossl_rbt_entry * tmp;
  while ((parent = (rbe)->rb_parent) != ((void *)0) && (parent)->rb_color == 1) {
    gparent = (parent)->rb_parent;
    if (parent == (gparent)->rb_left) {
      tmp = (gparent)->rb_right;
      if (tmp != ((void *)0) && (tmp)->rb_color == 1) {
        (tmp)->rb_color = 0;
        rbe_set_blackred(parent, gparent);
        rbe = gparent;
        continue;
      }
      if ((parent)->rb_right == rbe) {
        rbe_rotate_left(rbt, parent);
        tmp = parent;
        parent = rbe;
        rbe = tmp;
      }
      rbe_set_blackred(parent, gparent);
      rbe_rotate_right(rbt, gparent);
    } else {
      tmp = (gparent)->rb_left;
      if (tmp != ((void *)0) && (tmp)->rb_color == 1) {
        (tmp)->rb_color = 0;
        rbe_set_blackred(parent, gparent);
        rbe = gparent;
        continue;
      }
      if ((parent)->rb_left == rbe) {
        rbe_rotate_right(rbt, parent);
        tmp = parent;
        parent = rbe;
        rbe = tmp;
      }
      rbe_set_blackred(parent, gparent);
      rbe_rotate_left(rbt, gparent);
    }
  }
  ((rbt)->rb_root)->rb_color = 0;
}

c_fn static void rbe_remove_color(struct ossl_rbt_tree * rbt, struct ossl_rbt_entry * parent, struct ossl_rbt_entry * rbe) {
  struct ossl_rbt_entry * tmp;
  while ((rbe == ((void *)0) || (rbe)->rb_color == 0) && rbe != (rbt)->rb_root) {
    if ((parent)->rb_left == rbe) {
      tmp = (parent)->rb_right;
      if ((tmp)->rb_color == 1) {
        rbe_set_blackred(tmp, parent);
        rbe_rotate_left(rbt, parent);
        tmp = (parent)->rb_right;
      }
      if (((tmp)->rb_left == ((void *)0) || ((tmp)->rb_left)->rb_color == 0) && ((tmp)->rb_right == ((void *)0) || ((tmp)->rb_right)->rb_color == 0)) {
        (tmp)->rb_color = 1;
        rbe = parent;
        parent = (rbe)->rb_parent;
      } else {
        if ((tmp)->rb_right == ((void *)0) || ((tmp)->rb_right)->rb_color == 0) {
          struct ossl_rbt_entry * oleft;
          oleft = (tmp)->rb_left;
          if (oleft != ((void *)0))
            (oleft)->rb_color = 0;
          (tmp)->rb_color = 1;
          rbe_rotate_right(rbt, tmp);
          tmp = (parent)->rb_right;
        }
        (tmp)->rb_color = (parent)->rb_color;
        (parent)->rb_color = 0;
        if ((tmp)->rb_right)
          ((tmp)->rb_right)->rb_color = 0;
        rbe_rotate_left(rbt, parent);
        rbe = (rbt)->rb_root;
        break;
      }
    } else {
      tmp = (parent)->rb_left;
      if ((tmp)->rb_color == 1) {
        rbe_set_blackred(tmp, parent);
        rbe_rotate_right(rbt, parent);
        tmp = (parent)->rb_left;
      }
      if (((tmp)->rb_left == ((void *)0) || ((tmp)->rb_left)->rb_color == 0) && ((tmp)->rb_right == ((void *)0) || ((tmp)->rb_right)->rb_color == 0)) {
        (tmp)->rb_color = 1;
        rbe = parent;
        parent = (rbe)->rb_parent;
      } else {
        if ((tmp)->rb_left == ((void *)0) || ((tmp)->rb_left)->rb_color == 0) {
          struct ossl_rbt_entry * oright;
          oright = (tmp)->rb_right;
          if (oright != ((void *)0))
            (oright)->rb_color = 0;
          (tmp)->rb_color = 1;
          rbe_rotate_left(rbt, tmp);
          tmp = (parent)->rb_left;
        }
        (tmp)->rb_color = (parent)->rb_color;
        (parent)->rb_color = 0;
        if ((tmp)->rb_left != ((void *)0))
          ((tmp)->rb_left)->rb_color = 0;
        rbe_rotate_right(rbt, parent);
        rbe = (rbt)->rb_root;
        break;
      }
    }
  }
  if (rbe != ((void *)0))
    (rbe)->rb_color = 0;
}

c_fn static struct ossl_rbt_entry * rbe_remove(struct ossl_rbt_tree * rbt, struct ossl_rbt_entry * rbe) {
  struct ossl_rbt_entry * child;
  struct ossl_rbt_entry * parent;
  struct ossl_rbt_entry * old = rbe;
  unsigned int color;
  if ((rbe)->rb_left == ((void *)0))
    child = (rbe)->rb_right;
  else
    if ((rbe)->rb_right == ((void *)0))
      child = (rbe)->rb_left;
    else {
      struct ossl_rbt_entry * tmp;
      rbe = (rbe)->rb_right;
      while ((tmp = (rbe)->rb_left) != ((void *)0))
        rbe = tmp;
      child = (rbe)->rb_right;
      parent = (rbe)->rb_parent;
      color = (rbe)->rb_color;
      if (child != ((void *)0))
        (child)->rb_parent = parent;
      if (parent != ((void *)0)) {
        if ((parent)->rb_left == rbe)
          (parent)->rb_left = child;
        else
          (parent)->rb_right = child;
      } else
        (rbt)->rb_root = child;
      if ((rbe)->rb_parent == old)
        parent = rbe;
      *rbe = *old;
      tmp = (old)->rb_parent;
      if (tmp != ((void *)0)) {
        if ((tmp)->rb_left == old)
          (tmp)->rb_left = rbe;
        else
          (tmp)->rb_right = rbe;
      } else
        (rbt)->rb_root = rbe;
      ((old)->rb_left)->rb_parent = rbe;
      if ((old)->rb_right)
        ((old)->rb_right)->rb_parent = rbe;
      goto color;
    }
  parent = (rbe)->rb_parent;
  color = (rbe)->rb_color;
  if (child != ((void *)0))
    (child)->rb_parent = parent;
  if (parent != ((void *)0)) {
    if ((parent)->rb_left == rbe)
      (parent)->rb_left = child;
    else
      (parent)->rb_right = child;
  } else
    (rbt)->rb_root = child;
  color:
  if (color == 0)
    rbe_remove_color(rbt, parent, child);
  return old;
}

c_fn void * ossl_rbt_remove(const struct ossl_rbt_type * t, struct ossl_rbt_tree * rbt, void * elm) {
  struct ossl_rbt_entry * rbe = rbt_n2e(t, elm);
  struct ossl_rbt_entry * old;
  old = rbe_remove(rbt, rbe);
  return old == ((void *)0) ? ((void *)0) : rbt_e2n(t, old);
}

c_fn void * ossl_rbt_insert(const struct ossl_rbt_type * t, struct ossl_rbt_tree * rbt, void * elm) {
  struct ossl_rbt_entry * rbe = rbt_n2e(t, elm);
  struct ossl_rbt_entry * tmp;
  struct ossl_rbt_entry * parent = ((void *)0);
  void * node;
  int comp = 0;
  tmp = (rbt)->rb_root;
  while (tmp != ((void *)0)) {
    parent = tmp;
    node = rbt_e2n(t, tmp);
    comp = (*t->t_compare)(elm, node);
    if (comp < 0)
      tmp = (tmp)->rb_left;
    else
      if (comp > 0)
        tmp = (tmp)->rb_right;
      else
        return node;
  }
  rbe_set(rbe, parent);
  if (parent != ((void *)0)) {
    if (comp < 0)
      (parent)->rb_left = rbe;
    else
      (parent)->rb_right = rbe;
  } else
    (rbt)->rb_root = rbe;
  rbe_insert_color(rbt, rbe);
  return ((void *)0);
}

c_fn void * ossl_rbt_find(const struct ossl_rbt_type * t, struct ossl_rbt_tree * rbt, const void * key) {
  struct ossl_rbt_entry * tmp = (rbt)->rb_root;
  void * node;
  int comp;
  while (tmp != ((void *)0)) {
    node = rbt_e2n(t, tmp);
    comp = (*t->t_compare)(key, node);
    if (comp < 0)
      tmp = (tmp)->rb_left;
    else
      if (comp > 0)
        tmp = (tmp)->rb_right;
      else
        return node;
  }
  return ((void *)0);
}

c_fn void * ossl_rbt_nfind(const struct ossl_rbt_type * t, struct ossl_rbt_tree * rbt, const void * key) {
  struct ossl_rbt_entry * tmp = (rbt)->rb_root;
  void * node;
  void * res = ((void *)0);
  int comp;
  while (tmp != ((void *)0)) {
    node = rbt_e2n(t, tmp);
    comp = (*t->t_compare)(key, node);
    if (comp < 0) {
      res = node;
      tmp = (tmp)->rb_left;
    } else
      if (comp > 0)
        tmp = (tmp)->rb_right;
      else
        return node;
  }
  return res;
}

c_fn void * ossl_rbt_next(const struct ossl_rbt_type * t, void * elm) {
  struct ossl_rbt_entry * rbe = rbt_n2e(t, elm);
  if ((rbe)->rb_right != ((void *)0)) {
    rbe = (rbe)->rb_right;
    while ((rbe)->rb_left != ((void *)0))
      rbe = (rbe)->rb_left;
  } else {
    if ((rbe)->rb_parent && (rbe == ((rbe)->rb_parent)->rb_left))
      rbe = (rbe)->rb_parent;
    else {
      while ((rbe)->rb_parent && (rbe == ((rbe)->rb_parent)->rb_right))
        rbe = (rbe)->rb_parent;
      rbe = (rbe)->rb_parent;
    }
  }
  return rbe == ((void *)0) ? ((void *)0) : rbt_e2n(t, rbe);
}

c_fn void * ossl_rbt_prev(const struct ossl_rbt_type * t, void * elm) {
  struct ossl_rbt_entry * rbe = rbt_n2e(t, elm);
  if ((rbe)->rb_left) {
    rbe = (rbe)->rb_left;
    while ((rbe)->rb_right)
      rbe = (rbe)->rb_right;
  } else {
    if ((rbe)->rb_parent && (rbe == ((rbe)->rb_parent)->rb_right))
      rbe = (rbe)->rb_parent;
    else {
      while ((rbe)->rb_parent && (rbe == ((rbe)->rb_parent)->rb_left))
        rbe = (rbe)->rb_parent;
      rbe = (rbe)->rb_parent;
    }
  }
  return rbe == ((void *)0) ? ((void *)0) : rbt_e2n(t, rbe);
}

c_fn void * ossl_rbt_root(const struct ossl_rbt_type * t, struct ossl_rbt_tree * rbt) {
  struct ossl_rbt_entry * rbe = (rbt)->rb_root;
  return rbe == ((void *)0) ? rbe : rbt_e2n(t, rbe);
}

c_fn void * ossl_rbt_min(const struct ossl_rbt_type * t, struct ossl_rbt_tree * rbt) {
  struct ossl_rbt_entry * rbe = (rbt)->rb_root;
  struct ossl_rbt_entry * parent = ((void *)0);
  while (rbe != ((void *)0)) {
    parent = rbe;
    rbe = (rbe)->rb_left;
  }
  return parent == ((void *)0) ? ((void *)0) : rbt_e2n(t, parent);
}

c_fn void * ossl_rbt_max(const struct ossl_rbt_type * t, struct ossl_rbt_tree * rbt) {
  struct ossl_rbt_entry * rbe = (rbt)->rb_root;
  struct ossl_rbt_entry * parent = ((void *)0);
  while (rbe != ((void *)0)) {
    parent = rbe;
    rbe = (rbe)->rb_right;
  }
  return parent == ((void *)0) ? ((void *)0) : rbt_e2n(t, parent);
}

c_fn void * ossl_rbt_left(const struct ossl_rbt_type * t, void * node) {
  struct ossl_rbt_entry * rbe = rbt_n2e(t, node);
  rbe = (rbe)->rb_left;
  return rbe == ((void *)0) ? ((void *)0) : rbt_e2n(t, rbe);
}

c_fn void * ossl_rbt_right(const struct ossl_rbt_type * t, void * node) {
  struct ossl_rbt_entry * rbe = rbt_n2e(t, node);
  rbe = (rbe)->rb_right;
  return rbe == ((void *)0) ? ((void *)0) : rbt_e2n(t, rbe);
}

c_fn void * ossl_rbt_parent(const struct ossl_rbt_type * t, void * node) {
  struct ossl_rbt_entry * rbe = rbt_n2e(t, node);
  rbe = (rbe)->rb_parent;
  return rbe == ((void *)0) ? ((void *)0) : rbt_e2n(t, rbe);
}

c_fn void ossl_rbt_set_left(const struct ossl_rbt_type * t, void * node, void * left) {
  struct ossl_rbt_entry * rbe = rbt_n2e(t, node);
  struct ossl_rbt_entry * rbl = (left == ((void *)0)) ? ((void *)0) : rbt_n2e(t, left);
  (rbe)->rb_left = rbl;
}

c_fn void ossl_rbt_set_right(const struct ossl_rbt_type * t, void * node, void * right) {
  struct ossl_rbt_entry * rbe = rbt_n2e(t, node);
  struct ossl_rbt_entry * rbr = (right == ((void *)0)) ? ((void *)0) : rbt_n2e(t, right);
  (rbe)->rb_right = rbr;
}

c_fn void ossl_rbt_set_parent(const struct ossl_rbt_type * t, void * node, void * parent) {
  struct ossl_rbt_entry * rbe = rbt_n2e(t, node);
  struct ossl_rbt_entry * rbp = (parent == ((void *)0)) ? ((void *)0) : rbt_n2e(t, parent);
  (rbe)->rb_parent = rbp;
}

c_fn void ossl_rbt_init_rbe(const struct ossl_rbt_type * t, void * node) {
  struct ossl_rbt_entry * rbe = rbt_n2e(t, node);
  (rbe)->rb_parent = ((void *)0);
  (rbe)->rb_left = ((void *)0);
  (rbe)->rb_right = ((void *)0);
}

c_tu_end sourceTU

end OpenSSL.CryptoRbtree.Rbtree
