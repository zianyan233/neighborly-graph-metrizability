#!/usr/bin/env python3
"""Residual verification for the sharp missing-edge threshold.
Run next to verify.py. Everything is integral or exact Fraction arithmetic.
"""
import json
from itertools import combinations, permutations
from math import lcm

from verify import P, consecutive, expand, simplex, substrings

if not __debug__:
    raise SystemExit("Do not disable residual checks.")


def situations():
    # Exactly the residual cases of the counting lemma. A second long
    # word, if present, shares 012 or 123 and has its new vertex at an end.
    first = (0,1,2,3)
    for n in (7,8):
        yield n,(first,),4
    for common in (first[:3],first[1:]):
        for extra in ((4,)+common,common+(4,)):
            yield 7,(first,extra),2


def atlas(n,long,k):
    """Enumerate incidences, not host graphs. Missing pairs are precisely
    nonconsecutive letters in an existing word and the new short bases.
    A short word has prescribed nonedge endpoints and two edge legs.
    """
    V = tuple(range(n))
    chords = {p for w in long for p,s in substrings(w).items() if len(s)>2}
    legs = set().union(*(consecutive(w) for w in long))
    assert chords.isdisjoint(legs) and len(chords)+k==7
    degrees = [sum(x in w for w in long) for x in V]
    choices = []
    for a,b in combinations(V,2):
        if (a,b) in chords or (a,b) in legs:
            continue
        for z in V:
            if z==a or z==b:
                continue
            edgepair = {P(a,z),P(z,b)}
            if edgepair.isdisjoint(chords):
                choices.append(((a,z,b),(a,b),edgepair))

    def extend(start,chosen,nonedges,links):
        remaining = k-len(chosen)
        # The remaining short words contribute exactly three letters each.
        if sum(max(0,2-d) for d in degrees)>3*remaining:
            return
        if not remaining:
            yield long+chosen
            return
        for i in range(start,len(choices)):
            w,base,steps = choices[i]
            if base in nonedges or base in links or steps & nonedges:
                continue
            for x in w:
                degrees[x]+=1
            yield from extend(i+1,chosen+(w,),nonedges|{base},links|steps)
            for x in w:
                degrees[x]-=1
    yield from extend(0,(),chords,legs)


def cut_pool(n):
    # Index all two-class cut semimetrics, identifying a cut with its
    # complement by setting the last bit to zero.
    pairs = list(combinations(range(n),2))
    limit = 1 << (n-1)
    sep = {p:sum(1<<c for c in range(limit) if ((c>>p[0])^(c>>p[1]))&1) for p in pairs}
    def covers(W):
        mask = (1<<limit)-1
        for w in W:
            for a,z,b in combinations(w,3):
                mask &= ~(sep[P(a,z)] & sep[P(z,b)])
        return [p for p in pairs if (mask & sep[p])==0]
    return covers


def canonical(W,p):
    """Permute unused labels and reflect the fixed support 0123.
    The isomorphism maps both the residual words and distinguished pair.
    """
    assert len(W)==5 and W[0]==(0,1,2,3)
    cases = []
    for tail in permutations((4,5,6)):
        for head in ((0,1,2,3),(3,2,1,0)):
            perm = head+tail
            new = [tuple(perm[i] for i in w) for w in W[1:]]
            key = tuple(sorted(min(w,w[::-1]) for w in new))
            cases.append((key,P(perm[p[0]],perm[p[1]]),perm))
    return min(cases)


def certify(n,W,p,d):
    assert d[p] > 0 and set(d)==set(combinations(range(n),2))
    assert all(isinstance(v,int) and v>=0 for v in d.values())
    for a,b,c in combinations(range(n),3):
        x,y,z = d[a,b],d[a,c],d[b,c]
        assert max(x,y,z)*2<=x+y+z
    for w in W:
        assert d[P(w[0],w[-1])]==sum(d[e] for e in consecutive(w))


def residual():
    results,certificate = [],{}
    for n,long,k in situations():
        failures = cut_pool(n)
        hits = 0
        count = 0
        for W in atlas(n,long,k):
            count+=1
            for p in failures(W):
                hits+=1
                assert n==7 and len(long)==1
                short,pivot,perm = canonical(W,p)
                if (short,pivot) not in certificate:
                    normalized = long+short
                    marks = {base:z for _,base,z in expand(normalized,-1)}
                    tiles,d = simplex(tuple(range(n)),pivot,marks)
                    assert tiles is None
                    den = lcm(*(v.denominator for v in d.values()))
                    scaled = {e:int(v*den) for e,v in d.items()}
                    certify(n,normalized,pivot,scaled)
                    certificate[short,pivot] = scaled
                mapped = certificate[short,pivot]
                # Replay every witness after transporting it back, even
                # when the same normalized type was seen earlier.
                back = {(a,b):mapped[P(perm[a],perm[b])] for a,b in combinations(range(n),2)}
                certify(n,W,p,back)
        results.append(dict(n=n,long=long,short=k,cases=count,extra=hits))
    assert len(certificate)==30
    assert [r["cases"] for r in results]==[14352,11928,4,4,4,4]
    assert [r["extra"] for r in results]==[306,0,0,0,0,0]
    return results,certificate


if __name__=="__main__":
    results,certificate = residual()
    out = {"charts":results,"integer_exceptions":len(certificate),
           "all_cases":sum(r["cases"] for r in results),
           "max_integer":max(v for d in certificate.values() for v in d.values())}
    print(json.dumps(out,sort_keys=True,indent=2))
