#!/usr/bin/env python3
"""Exact checks for punctured triangle patterns (Python standard library)."""

import json
from collections import Counter, defaultdict
from fractions import Fraction
from itertools import combinations, product

if not __debug__:
    raise SystemExit("Refusing optimized mode: checks require assertions.")


def P(x,y):
    assert x != y
    return (x,y) if x < y else (y,x)


def consecutive(w):
    return {P(a,b) for a,b in zip(w,w[1:])}


def expand(words, sign):
    return [(sign, P(w[i],w[-1]), w[i+1]) for w in words for i in range(len(w)-2)]


def graphs():
    # Liu--Zhang--Li 2612.08585, Example 2.4. The puncture is xy.
    red = list(map(tuple, ["atc","bsc","btyx","asxy"]))
    blue = list(map(tuple, ["asc","btc","bsx","aty"]))
    yield "Na", tuple(sorted("abcstxy")), P("x","y"), red, blue

    # Oberwolfach Report 1/2026, Fig.1. The extra four-edge blue
    # detour compresses the five residual inner sides to one puncture.
    outer = lambda j: (j % 5)+1
    inner = lambda j: (j % 5)+6
    red = [(outer(i),outer(i-1),inner(i-1),inner(i+1)) for i in range(5)]
    blue = [(outer(i),outer(i+1),inner(i+1)) for i in range(5)]
    blue.append((6,9,7,10,8))
    yield "Petersen", tuple(range(1,11)), P(6,8), red, blue


def cut_witness(V,pivot,marks):
    # A two-valued label assignment gives a 0/1 semimetric. Red
    # equalities fail only when both ends agree and the apex differs.
    x,y = pivot
    rest = sorted(set(V)-{x,y})
    for b in product(range(2), repeat=len(rest)):
        s = dict(zip(rest,b)) | {x:0,y:1}
        if all(not (s[a]==s[c]!=s[z]) for (a,c),z in marks.items()):
            d = {p:abs(s[p[0]]-s[p[1]]) for p in combinations(V,2)}
            assert d[pivot] == 1
            assert all(d[P(a,c)] == d[P(a,z)]+d[P(z,c)] for (a,c),z in marks.items())
            return tuple(s[x] for x in V)
    return None


def rows(V, marks):
    yield from ((1,p,z) for p in combinations(V,2) for z in V if z not in p)
    yield from ((-1,p,z) for p,z in sorted(marks.items()))


def tilesides(face):
    s,(x,y),z = face
    assert s in (1,-1) and x < y and z not in (x,y)
    return ((P(x,z),s), (P(y,z),s), ((x,y),-s))


def boundary(tiles):
    c = Counter()
    for face,t in tiles.items():
        assert type(t) is int and t > 0
        for p,v in tilesides(face):
            c[p] += v*t
    return {p:v for p,v in c.items() if v}


def simplex(V, pivot, marks):
    """Exact feasibility for sum(c_j * signed-row_j) = -unit(pivot).
    Returns a punctured diagram or a dual semimetric with d[pivot]>0.
    Phase I, explicit artificial identity columns and Bland pivoting.
    """
    from math import lcm
    assert tuple(sorted(set(V))) == V and len(V) >= 3
    Pairs = list(combinations(V,2))
    R = list(rows(V,marks))
    N, m = len(Pairs),len(R)
    idx = dict(zip(Pairs,range(N)))
    tab = [[Fraction(0)]*(m+N+1) for _ in Pairs]
    B = list(range(m,m+N))
    for j,row in enumerate(R):
        for p,v in tilesides(row):
            tab[idx[p]][j] = Fraction(-v)
    for i,p in enumerate(Pairs):
        tab[i][m+i] = Fraction(1)
        tab[i][-1] = Fraction(int(p == pivot))
    # Reduced costs for maximizing the negative artificial mass.
    rc = [sum(t[j] for t in tab) for j in range(m)]+[Fraction(0)]*N
    while True:
        j = next((j for j,r in enumerate(rc) if r > 0),None)
        if j is None:
            break
        _,_,i = min((t[-1]/t[j],B[i],i) for i,t in enumerate(tab) if t[j]>0)
        row = [v/tab[i][j] for v in tab[i]]
        nonzero = [(c,r) for c,r in enumerate(row) if r]
        for a,tt in enumerate(tab):
            if a != i and tt[j]:
                val = tt[j]
                for c,r in nonzero:
                    tt[c] -= val*r
        val = rc[j]
        for c,r in nonzero:
            if c < len(rc):
                rc[c] -= val*r
        tab[i], B[i] = row,j
    assert all(t[-1] >= 0 for t in tab)
    if any(t[-1] for t,b in zip(tab,B) if b>=m):
        d = dict(zip(Pairs,(1+t for t in rc[m:])))
        assert d[pivot] > 0 and all(dd>=0 for dd in d.values())
        assert all(sum(v*d[p] for p,v in tilesides(row))>=0 for row in R)
        return None,d
    multiple = lcm(*(t[-1].denominator for t in tab))
    tiles = Counter({R[b]:int(t[-1]*multiple) for b,t in zip(B,tab) if t[-1]})
    assert boundary(tiles) == {pivot:-multiple}
    assert all(x*x <= 3**len(tiles) for x in list(tiles.values())+[multiple])
    tiles.update(tiles.copy())
    x,y = pivot
    z = next(z for z in V if z not in pivot)
    if multiple > 1:
        tiles[(1,P(x,z),y)] += multiple-1
        tiles[(1,P(y,z),x)] += multiple-1
    assert boundary(tiles) == {pivot:-2}
    assert sum(tiles.values())**2 <= 4*(N+1)**2*3**N
    return tiles,None


def connected_patch(tiles,pivot):
    """Pair all unlike signs on each labelled side and remove closed components."""
    positive,negative = defaultdict(list),defaultdict(list)
    faces = []
    for face,t in sorted(tiles.items()):
        for _ in range(t):
            for p,v in tilesides(face):
                (positive if v==1 else negative)[p].append(len(faces))
            faces.append(face)
    adjacency = [set() for _ in faces]
    free = []
    for p in sorted(positive.keys()|negative.keys()):
        left,right = positive[p], negative[p]
        assert len(right)-len(left) == 2*(p==pivot)
        for i,j in zip(left,right):
            assert i != j
            adjacency[i].add(j)
            adjacency[j].add(i)
        free.extend(right[len(left):])
    assert len(free)==2
    reached = {free[0]}
    todo = list(reached)
    while todo:
        i=todo.pop()
        for j in adjacency[i]-reached:
            reached.add(j)
            todo.append(j)
    assert free[1] in reached
    diagram = Counter(faces[i] for i in reached)
    assert boundary(diagram) == {pivot:-2}
    return diagram


def substrings(w):
    assert len(set(w))==len(w)
    return {P(x,y):(w[i:j+1] if x<y else w[i:j+1][::-1])
            for i,x in enumerate(w) for j,y in enumerate(w) if i<j}


def extend_family(words):
    table = {}
    for w in words:
        for p,r in substrings(w).items():
            if p in table and table[p]!=r:
                return None
            table[p] = r
    return table


def candidates(V,E,p):
    """List induced paths by chord-free prefix recursion, never all simple walks."""
    x,y = p
    def grow(prefix):
        if prefix[-1]==y:
            yield prefix
        else:
            for z in V:
                if z in prefix or P(prefix[-1],z) not in E:
                    continue
                if any(P(v,z) in E for v in prefix[:-1]):
                    continue
                yield from grow(prefix+(z,))
    yield from grow((x,))


def wedge(V,E,p):
    x,y = p
    return next(((x,z,y) for z in V if z not in p and P(x,z) in E and P(y,z) in E), None)


def rainbow(V,E,marks):
    colors = {}
    for p in combinations(V,2):
        if p not in marks and (p in E or wedge(V,E,p) is not None):
            continue
        colors[p] = [w for w in candidates(V,E,p) if p not in marks or marks[p] in w[1:-1]]
    order = sorted(colors,key=lambda p:(len(colors[p]),p))
    def select(i,choice):
        if i==len(order):
            return choice
        for w in colors[order[i]]:
            # Only pairwise tests of already selected local paths.
            if all(extend_family((w,v)) is not None for v in choice):
                r = select(i+1,choice+(w,))
                if r is not None:
                    return r
        return None
    return select(0,())


def full_check(V,E,words,marks):
    # Fill missing pairs; re-read the whole routing from scratch.
    table = extend_family(words)
    assert table is not None
    for p in combinations(V,2):
        if p not in table:
            table[p] = p if p in E else wedge(V,E,p)
    assert len(table)==len(V)*(len(V)-1)//2
    for p,w in table.items():
        assert w and w[0]==p[0] and w[-1]==p[1] and set(w)<=set(V)
        assert consecutive(w)<=E and ((p in E)==(len(w)==2))
        assert all(table[q]==v for q,v in substrings(w).items())
    assert all(z in table[p][1:-1] for p,z in marks.items())
    return table


def bounds(V,E,pivot,marks,words):
    table = extend_family(words)
    assert table is not None and all(z in table[p][1:-1] for p,z in marks.items())
    low = {pivot} | {p for p,w in table.items() if len(w)==2}
    high = set(combinations(V,2)) - {p for p,w in table.items() if len(w)>2}
    for p in sorted(high-table.keys()):
        if p in E:
            low.add(p)
        else:
            low |= consecutive(wedge(V,E,p))
    assert low<=E<=high
    assert all(P(x,z) in low or P(y,z) in low for (x,y),z in marks.items())
    return low,high


def check_diagram(name,V,pivot,R,B):
    E = set().union(*(consecutive(w) for w in R))
    assert all(consecutive(w)<=E for w in B) and pivot in E
    faces = Counter(expand(R,-1)+expand(B,1))
    assert boundary(faces)=={pivot:-2}
    assert connected_patch(faces,pivot)==faces
    marks = {p:z for s,p,z in faces if s==-1}
    assert len(marks)==sum(s==-1 for s,p,z in faces)
    # Independent rational reconstruction without the explicit faces.
    tile_solution,dual = simplex(V,pivot,marks)
    assert dual is None
    new = connected_patch(tile_solution,pivot)
    assert {p:z for s,p,z in new if s==-1} == marks
    assert cut_witness(V,pivot,marks) is None
    for p in marks:
        smaller = {q:z for q,z in marks.items() if p!=q}
        assert cut_witness(V,pivot,smaller) is not None
    # Re-find words, without giving the selector the original paths.
    chosen = rainbow(V,E,marks)
    assert chosen is not None
    full_check(V,E,chosen,marks)
    low,high = bounds(V,E,pivot,marks,chosen)
    optional = sorted(high-low)
    assert len(optional)<=16
    for bits in product(range(2),repeat=len(optional)):
        G = low|{p for p,b in zip(optional,bits) if b}
        full_check(V,G,chosen,marks)
    return dict(graph=name, vertices=len(V), marks=len(marks), original_faces=sum(faces.values()),
                rebuilt_faces=sum(new.values()), cut_witnesses=len(marks),
                color_count=len(chosen), forced_edges=len(low), free_pairs=len(optional),
                forbidden_hosts=2**len(optional))


def is_connected(V,E):
    if not V:
        return False
    seen = {V[0]}
    for _ in V:
        seen |= {x for p in E if seen.intersection(p) for x in p}
    return len(seen)==len(V)


def recognize(V,E,stats=None):
    """Exact (exponential) classification of any small labelled connected host.
    V is a sorted tuple, E a set of increasing pairs. Returns None if
    neighborly metrizable, otherwise an independently checkable witness.
    Only partial tip maps are enumerated, not complete path systems.
    """
    assert tuple(sorted(set(V)))==V and E<=set(combinations(V,2)) and is_connected(V,E)
    if len(V)<3:
        return None
    choices={}
    for p in combinations(V,2):
        if p not in E:
            choices[p] = [None]+sorted({z for w in candidates(V,E,p) for z in (w[1],w[-2])})
    # A feasible cut separating an edge rules that edge out at once.
    # This is optional pruning only; the exact phase-I test is decisive.
    index = {x:i for i,x in enumerate(V)}
    cuts = range(1 << (len(V)-1)) if len(V) <= 14 else range(0)
    def kind(a,b):
        return sum(1 << k for k in cuts if ((k >> index[a])^(k >> index[b]))&1)
    separated = {p:kind(*p) for p in combinations(V,2)}
    incompatible = {(p,z):separated[P(p[0],z)] & separated[P(p[1],z)]
                    for p in choices for z in choices[p] if z is not None}
    for vec in product(*choices.values()):
        marks = {p:z for p,z in zip(choices,vec) if z is not None}
        # For all-common-neighbor tips the usual graph distance suffices.
        if all(P(x,z) in E and P(y,z) in E for (x,y),z in marks.items()):
            continue
        if stats is not None:
            stats["maps"]+=1
        excluded = 0
        for token in marks.items():
            excluded |= incompatible[token]
        for e in sorted(E):
            if (~excluded)&separated[e]:
                continue
            if rainbow(V,E,marks) is None:
                break  # all smaller submaps have their own iteration
            if stats is not None:
                stats["simplex"]+=1
            tiles,d = simplex(V,e,marks)
            if d is not None:
                continue
            current = marks.copy()
            for q in marks:
                smaller = current.copy()
                del smaller[q]
                if cut_witness(V,e,smaller) is None:
                    test,semimetric = simplex(V,e,smaller)
                    if semimetric is None:
                        current,tiles = smaller,test
            words = rainbow(V,E,current)
            if words is not None:
                full_check(V,E,words,current)
                core = connected_patch(tiles,e)
                assert {p:z for sign,p,z in core if sign==-1} == current
                return e,current,core,words
    return None


def small(nmax):
    checks = Counter()
    for n in range(1,nmax+1):
        V=tuple(range(n))
        pairs=list(combinations(V,2))
        for bits in product(range(2),repeat=len(pairs)):
            E={p for p,b in zip(pairs,bits) if b}
            if is_connected(V,E):
                assert recognize(V,E,checks) is None
                checks["connected_hosts"]+=1
    return dict(checks)


def negative_controls():
    # In K_3,3 minus xy all four local two-hop prescriptions agree, but
    # xy cannot be added: each of its four candidate words is blocked.
    V = tuple(range(6))
    E = {P(a,b) for a in (0,3,4) for b in (1,2,5)}-{(0,5)}
    marks = {(0,3):1,(0,4):2,(1,5):4,(2,5):3}
    prescribed = tuple((a,z,b) for (a,b),z in marks.items())
    assert extend_family(prescribed) is not None
    paths = list(candidates(V,E,(0,5)))
    assert len(paths)==4 and all(extend_family(prescribed+(p,)) is None for p in paths)
    assert rainbow(V,E,marks) is None
    recovered = marks | {(1,5):3}
    full_check(V,E,rainbow(V,E,recovered),recovered)
    # In K_4,4 a realization may have no color-cut witness separating
    # a particular edge. Failure of that shortcut is NOT an obstruction.
    V=tuple(range(8))
    E={(a,b) for a in range(4) for b in range(4,8)}
    marks={p:4+sum(p)%4 for p in combinations(range(4),2)}
    marks.update({p:sum(p)%4 for p in combinations(range(4,8),2)})
    assert cut_witness(V,(0,4),marks) is None
    tiles,d = simplex(V,(0,4),marks)
    assert tiles is None and d[(0,4)]>0
    full_check(V,E,rainbow(V,E,marks),marks)
    d={p:1 if p in E else 2 for p in combinations(V,2)}
    assert all(sum(v*d[p] for p,v in tilesides(row)) >= 0 for row in rows(V,marks))
    return {"blocked_far_paths":len(paths),"control_no_cut":"positive_metric_verified"}


def automatic_example():
    # No supplied pivot, no prescribed path or precomputed mark map.
    V = tuple(sorted("abcstxy"))
    missing = set(map(tuple, ("ac","bc","ax","ay","bx","by","sy","tx")))
    E = set(combinations(V,2))-missing
    assert len(E)==13
    stats = Counter()
    e,A,tiles,words = recognize(V,E,stats)
    assert e in E and boundary(tiles)=={e:-2}
    for p in A:
        reduced={q:z for q,z in A.items() if q!=p}
        assert cut_witness(V,e,reduced) is not None
    return dict(pivot=''.join(e),marks={''.join(p):z for p,z in A.items()},
                word_choices=[''.join(w) for w in words],histogram=dict(stats))


if __name__=="__main__":
    report = dict(examples=[check_diagram(*src) for src in graphs()],
                  negative_controls=negative_controls(), labelled_upto_5=small(5),
                  from_edges_only=automatic_example())
    assert report["labelled_upto_5"]["connected_hosts"] == 772
    print(json.dumps(report,sort_keys=True,indent=2))

