#!/usr/bin/env python3
"""Independent residual test, using only positive distances in {1,2,3}.

No LP, graph enumeration, or external files. A fixed 0123 has four extra
short words, or one second long word and two extra short words. Generate
the short words in lexicographic order, checking overlap directly.
"""
from itertools import combinations, permutations
from collections import Counter

if not __debug__:
    raise SystemExit("Assertions required.")


def pair(x, y):
    return (x, y) if x < y else (y, x)


def steps(w):
    return {pair(a, b) for a, b in zip(w, w[1:])}


def demand(w):
    return pair(w[0], w[-1])


def compatible(u, v):
    """u is a new maximal two-step word. If two or more letters coincide,
    their only possible shared nontrivial interval is one common step."""
    common = set(u).intersection(v)
    return len(common) <= 1 or (
        len(common) == 2 and tuple(sorted(common)) in steps(u) & steps(v)
    )


def extend(n, long, k):
    short = [u for u in permutations(range(n), 3)
             if u[0] < u[-1] and all(compatible(u, v) for v in long)]
    ok = [{j for j in range(i + 1, len(short)) if compatible(u, short[j])}
          for i, u in enumerate(short)]

    def rec(degree, allowed, left):
        if sum(max(0, 2 - d) for d in degree) > 3 * left:
            return
        if left == 0:
            yield ()
            return
        forced = {x for x, d in enumerate(degree) if d + left == 2}
        for i in sorted(allowed):
            u = short[i]
            if forced.issubset(u):
                new = [d + int(x in u) for x, d in enumerate(degree)]
                for suffix in rec(new, allowed & ok[i], left - 1):
                    yield (u,) + suffix
    yield from rec([sum(x in w for w in long) for x in range(n)], set(range(len(short))), k)


def witness(n, long, short):
    pinned = set().union(*map(steps, long))
    fixed = set(map(demand, long))
    arms = list(map(steps, short))
    support = pinned.union(*arms)
    for h in range(4):
        for D in combinations(sorted(support - pinned), h):
            doubled = set(D)
            if any(s <= doubled for s in arms):
                continue
            unit = support - doubled
            far = fixed | {demand(w) for w, s in zip(short, arms) if s & doubled}
            if any(pair(a, z) in unit and pair(b, z) in unit
                   for a, b in far for z in range(n)):
                continue
            assert unit.isdisjoint(far)
            # Replay the entire metric, including all triangles, from scratch.
            d = [[0 if i == j else 1 if pair(i, j) in unit else
                  3 if pair(i, j) in far else 2 for i in range(n)] for j in range(n)]
            for a, b, c in combinations(range(n), 3):
                x, y, z = d[a][b], d[b][c], d[c][a]
                assert 2 * max(x, y, z) <= x + y + z
            for w in long + short:
                assert d[w[0]][w[-1]] == sum(d[a][b] for a, b in zip(w, w[1:]))
            return h
    raise AssertionError((n, long, short))


def main():
    counts = []
    for n, extra in ((7, ()), (8, ()), (7, (4,0,1,2)), (7, (0,1,2,4)),
                     (7, (4,1,2,3)), (7, (1,2,3,4))):
        long = ((0,1,2,3),) + ((extra,) if extra else ())
        k = 2 if extra else 4
        c = Counter(witness(n, long, short) for short in extend(n, long, k))
        print(n, long, sum(c.values()), [c[i] for i in range(4)])
        counts.append(sum(c.values()))
    assert counts == [14352,11928,4,4,4,4]


if __name__ == '__main__':
    main()
