#!/usr/bin/env python3
"""Read the actual kernel certificate data and independently check the
label-level meaning of every bit. Direct sets, no packed adjacency masks.
"""
import json
import re
from collections import Counter
from itertools import combinations, permutations
from pathlib import Path
from trilevel import pair, steps, demand, compatible, extend

if not __debug__:
    raise SystemExit("Assertions required.")


def canon(w):
    return min(w,w[::-1])


def tag(w):
    a,z,b = canon(w)
    return 64*a+8*b+z


def direct_metric(words,unit,n):
    # Exactly the definition from SharpTier, including unused pairs.
    H=set().union(*(steps(w) for w in words))
    assert unit<=H
    d={}
    for a,b in combinations(range(n),2):
        via=any(pair(a,z) in unit and pair(b,z) in unit for z in range(n))
        d[a,b] = 1 if (a,b) in unit else 2 if (a,b) in H or via else 3
    for a,b,c in combinations(range(n),3):
        x,y,z=d[a,b],d[a,c],d[b,c]
        assert 2*max(x,y,z)<=x+y+z
    for w in words:
        assert sum(d[p] for p in steps(w))==d[demand(w)]


def verify():
    src=(Path(__file__).resolve().parents[1]/"lean"/"SharpCharts.lean").read_text()
    long=(0,1,2,3)
    def eligible(S,w):
        return (all(compatible(w,p) for p in S) and
                set(range(7))<=set().union(*map(set,S+(w,))))
    forms=[
        ((4,0,1),(4,3,2)),((4,0,1),(3,4,5)),((4,0,1),(4,3,5)),
        ((0,4,5),(3,4,5)),((0,4,5),(3,4,6)),((0,4,5),(4,3,6)),
        ((4,0,5),(4,3,6))]
    witnessed=set()
    totals=[]
    for i,(left,right) in enumerate(forms):
        # Match named chart parameters and the exact lists Lean consumes.
        p,q=tag(left),tag(right)
        assert f"theorem chart{i} : Covers {p} {q}" in src
        get=lambda k: json.loads(re.search(f"^def {k}{i} : .*? := (.*)$",src,re.M)[1])
        labels,cert=get("labels"),get("cert")
        S=(long,canon(left),canon(right))
        options=sorted((w for w in permutations(range(8),3)
                       if w[0]<w[-1] and eligible(S,w)),key=tag)
        assert [tag(w) for w in options]==labels and len(cert)==len(options)
        count=0
        for j,u in enumerate(options):
            vs=[]
            for v in options[j+1:]:
                if not compatible(u,v):
                    continue
                freq=Counter(x for w in S+(u,v) for x in w)
                if all(freq[x]>=2 for x in range(7)) and freq[7]!=1:
                    vs.append(v)
            assert len(vs)==len(cert[j])
            for v,code in zip(vs,cert[j]):
                W=S+(u,v)
                n=len(set().union(*map(set,W)))
                unit=steps(long)
                for r,w in enumerate(W[1:]):
                    digit=(code//(4**r))%4
                    if digit!=2:
                        unit.add(pair(*w[:2]))
                    if digit!=1:
                        unit.add(pair(*w[1:]))
                direct_metric(W,unit,n)
                count+=1
                for head in (long,long[::-1]):
                    for tail in permutations(range(4,n)):
                        pi=head+tail
                        sig=tuple(sorted(canon(tuple(pi[x] for x in z)) for z in W[1:]))
                        witnessed.add((n,sig))
        totals.append(count)
    assert totals==[40,88,89,80,148,127,117]
    # Do not presume the normalization lemma: check coverage against all
    # labelled incidence records of the independent Python enumerator.
    full=Counter()
    covered=set()
    for n,L,k in [(7,(long,),4),(8,(long,),4)]+[
        (7,(long,w),2) for w in ((4,0,1,2),(0,1,2,4),(4,1,2,3),(1,2,3,4))]:
        for short in extend(n,L,k):
            W=L+short
            H=set().union(*map(steps,W))
            if any(pair(w[0],z) in H and pair(w[-1],z) in H
                   for w in L for z in range(n)):
                assert len(L)==1
                sig=(n,tuple(sorted(map(canon,short))))
                assert sig in witnessed
                covered.add(sig)
                full["covered_by_chart"]+=1
            else:
                direct_metric(W,H,n)
                full["all_unit_steps"]+=1
    assert covered==witnessed and sum(full.values())==26296
    return {"normalized":totals,"total":sum(totals),"full":dict(full)}


if __name__=="__main__":
    print(json.dumps(verify(),sort_keys=True))
