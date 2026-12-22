"""Independent finite checks for the two graph arguments in twelve.tex.
Uses only Python's standard library. A test cannot certify the theorems.
"""
import itertools as it
from collections import Counter
from math import prod


def forest(n, edges):
    parent = list(range(n))
    def root(v):
        while parent[v] != v:
            parent[v] = parent[parent[v]]
            v = parent[v]
        return v
    tree, chords = [], []
    for i, (a, b) in enumerate(edges):
        a, b = root(a), root(b)
        if a != b:
            parent[a] = b
            tree.append(i)
        else:
            chords.append(i)
    return tree, chords, [root(v) for v in range(n)]


def coedges(n, edges):
    # Coefficients of each edge in the mod-2 fundamental cycles.
    # Two equal columns give a two-edge cut, zero gives a bridge.
    tree, chords, _ = forest(n, edges)
    assert len(tree) == n - 1
    incidences = [0] * n
    columns = [0] * len(edges)
    for i, j in enumerate(chords):
        a, b = edges[j]
        columns[j] = 1 << i
        incidences[a] ^= columns[j]
        incidences[b] ^= columns[j]
    adj = [[] for v in range(n)]
    for j in tree:
        a, b = edges[j]
        adj[a].append((b, j))
        adj[b].append((a, j))
    order = [(0, -1, -1)]
    for v, father, e in order:
        for w, k in adj[v]:
            if w != father:
                order.append((w, v, k))
    assert len(order) == n
    for v, father, e in order[:0:-1]:
        columns[e] = incidences[v]
        incidences[father] ^= columns[e]
    assert incidences[0] == 0
    return columns


def lift(h, edges, q):
    n = len(h)
    tree, chords, _ = forest(n, edges)
    assert len(tree) == n - 1
    d = 2*sum(h)+len(chords)
    starts = [len(chords)+2*sum(h[:i]) for i in range(n)]
    verts = {}
    def vid(i, t):
        j = starts[i]
        key = (i, t[:j]+t[j+2*h[i]:])
        return verts.setdefault(key, len(verts))
    chord = {i:j for j,i in enumerate(chords)}
    new, origin = [], []
    for t in it.product(range(q), repeat=d):
        for i, (v, w) in enumerate(edges):
            u = list(t)
            if i in chord:
                j = chord[i]
                u[j] = (u[j]+1) % q
            new.append((vid(v,t),vid(w,tuple(u))))
            origin.append(i)
    assert len(verts) == sum(q**(d-2*g) for g in h)
    return len(verts), new, origin


def check_graph(h, edges, q):
    n, new, origin = lift(h, edges, q)
    cols = coedges(n, new)
    assert 0 not in cols and len(set(cols)) == len(cols)
    seen = {}
    for i,(v,w) in enumerate(new):
        assert v != w
        key = min(v,w), max(v,w)
        if key in seen:
            x, y = edges[origin[i]]
            assert x == y and h[x]>0 and seen[key]==origin[i]
        seen[key] = origin[i]
    # Verify each nonempty cut whose components all have positive
    # vertices, the situation used for matching the tame torsors.
    for mask in range(1, 1<<len(edges)):
        keep = [e for i,e in enumerate(edges) if not (mask>>i)&1]
        _, _, downstairs = forest(len(h), keep)
        if {downstairs[i] for i,g in enumerate(h) if g} != set(downstairs):
            continue
        _, _, upstairs = forest(n,[e for i,e in enumerate(new)
                                     if not (mask>>origin[i])&1])
        ends = Counter()
        for i,(v,w) in enumerate(new):
            if (mask>>origin[i])&1:
                ends[upstairs[v],origin[i],0] += 1
                ends[upstairs[w],origin[i],1] += 1
        assert all(a%q==0 for a in ends.values())
        stats["cut systems"] += 1
    stats["covers"] += 1
    stats["edges"] += len(new)
    stats["parallel"] += len(new)-len(seen)
    stats["pairs"] += len(new)*(len(new)-1)//2


def compositions(n,total):
    if n==1:
        yield (total,)
    else:
        for r in range(total+1):
            for t in compositions(n-1,total-r):
                yield (r,)+t


def graph_list(g):
    for n in range(1,2*g-1):
        possible = list(it.combinations_with_replacement(range(n),2))
        for hsum in range(g+1):
            m = g+n-1-hsum
            if not m:
                continue
            for edges in it.combinations_with_replacement(possible,m):
                if len(forest(n,edges)[0]) != n-1:
                    continue
                valences = Counter(it.chain.from_iterable(edges))
                for h in compositions(n,hsum):
                    if min(2*h[i]+valences[i] for i in range(n)) >= 3:
                        yield h, edges


stats=Counter()
for genus in (2,3):
    for h,edges in graph_list(genus):
        for q in (3,4):
            check_graph(h,edges,q)
for h, edges in [
    ((1,0,1,1,1),[(0,1),(1,2),(1,3),(1,4)]),
    ((0,0,0,0),[(0,0),(0,1),(1,2),(1,3),(2,2),(3,3),(1,1)]),
    ((0,)*6, [(0,1),(1,2),(2,0),(3,4),(4,5),(5,3),(0,3),(1,4),(2,5)]),
    ((2,),[(0,0),(0,0)]),
]:
    check_graph(h,edges,3)
assert stats["parallel"] and stats["cut systems"]
print(dict(stats))

