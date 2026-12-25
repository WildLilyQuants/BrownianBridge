"""Exhaustive exact-arithmetic check of notes/InitialProposal.md over all tree shapes.

Values are linear forms in e_n = sigma_n * xi_n (dict node -> Fraction coefficient).
Checks, for every tree shape with up to NMAX nodes (root = last time, no right child):
  1. pathwise: emitted increments == differences of the standard (recursive) BB path
  2. distribution: covariance of emitted increments == diag(t_k - t_{k-1})
  3. memory: Z values can live in one slot per tree depth (no live-slot collisions)
"""
import random
from fractions import Fraction as F
from functools import lru_cache

class N:
    def __init__(s, L=None, R=None): s.L, s.R = L, R

@lru_cache(None)
def shapes(k):
    if k == 0: return [None]
    out = []
    for i in range(k):
        for l in shapes(i):
            for r in shapes(k - 1 - i):
                out.append((l, r))
    return out

def build(sh, depth=0):
    if sh is None: return None
    n = N(build(sh[0], depth + 1), build(sh[1], depth + 1)); n.d = depth; return n

def inorder(n):
    return [] if n is None else inorder(n.L) + [n] + inorder(n.R)

def lin_add(a, b, k=1):
    r = dict(a)
    for x, c in b.items(): r[x] = r.get(x, 0) + k * c
    return {x: c for x, c in r.items() if c != 0}

def check(sh):
    root = build(sh)
    nodes = inorder(root)
    assert root is nodes[-1]                 # root has max time
    ts = sorted(random.sample(range(1, 1000), len(nodes)))
    for n, t in zip(nodes, ts): n.T = F(t)
    var = {}                                  # sigma_n^2
    # --- reference: standard BB, values of W at each node
    W = {id(root): {id(root): F(1)}}; var[id(root)] = root.T
    def ref(n, t, Wt, q):
        a = (n.T - t) / (q.T - t)
        var[id(n)] = (n.T - t) * (q.T - n.T) / (q.T - t)
        W[id(n)] = lin_add(lin_add(Wt, lin_add(W[id(q)], Wt, -1), a), {id(n): F(1)})
        if n.L: ref(n.L, t, Wt, n)
        if n.R: ref(n.R, n.T, W[id(n)], q)
    if root.L: ref(root.L, F(0), {}, root)
    # --- proposal, Z stored in slots indexed by depth
    slot, owner, emitted = {}, {}, []
    def put(n, v):
        assert owner.get(n.d) in (None, id(n)), "slot collision"
        owner[n.d] = id(n); slot[n.d] = v
    def gen(n, t, q):
        a = (n.T - t) / (q.T - t)
        put(n, lin_add({id(n): F(1)}, slot[q.d], a))      # mean a*Z(q) + sigma*xi
        slot[q.d] = lin_add(slot[q.d], slot[n.d], -1)
        if n.L: gen(n.L, t, n)
        emitted.append(slot[n.d]); owner[n.d] = None       # emit: slot now free
        if n.R: gen(n.R, n.T, q)
    put(root, {id(root): F(1)})
    if root.L: gen(root.L, F(0), root)
    emitted.append(slot[root.d])
    # 1. pathwise
    prev = {}
    for n, z in zip(nodes, emitted):
        assert lin_add(W[id(n)], prev, -1) == z, "pathwise mismatch"
        prev = W[id(n)]
    # 2. covariance
    tprev = F(0)
    for i, zi in enumerate(emitted):
        for j, zj in enumerate(emitted):
            c = sum(zi[x] * zj.get(x, 0) * var[x] for x in zi)
            assert c == ((nodes[i].T - tprev) if i == j else 0), "covariance"
        tprev = nodes[i].T

random.seed(1)
total = 0
for k in range(1, 11):
    for lsh in shapes(k - 1):                 # root has no right child
        check((lsh, None)); total += 1
print("all checks passed for", total, "tree shapes (1..10 nodes)")
