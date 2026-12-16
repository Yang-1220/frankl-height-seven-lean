#!/usr/bin/env python3
"""Exact seven-letter layer inequality. Run with Python 3, no packages.
Letters P,a,x,y,u,v,w are local symbols. No family-size bound is used.
"""
from itertools import combinations, product

letters = "Paxyuvw"
empty = frozenset()
R = frozenset("axy")
D = frozenset("uvw")
Pa = frozenset("Pa")
xy = frozenset("xy")


def subsets(s, limit):
    for size in range(limit + 1):
        for t in combinations(sorted(s), size):
            yield frozenset(t)


masks = list(subsets(letters, 7))
price = {t: 8*len(t) + 2*len(t & set("Pxy")) - 31 for t in masks}


def close(H, t):
    """If H is meet-closed, so is this one-step extension."""
    return H | {t} | {z & t for z in H}


def score(H):
    return sum(price[t] for t in H)


def verify(j, k):
    # u is outside M. v,w have ordered classes j,k in 0,...,4.
    loc = dict(zip("uvw", (0, j, k)))
    A = Pa | {b for b in D if loc[b] == 1}
    sides = [A | {i} | {b for b in D if loc[b] == c}
             for i, c in (("x", 2), ("y", 3))]

    def valid(t, d):
        if len(t) > 6-d or (xy <= t and "a" not in t):
            return False
        if D <= t and not set("ax") <= t:
            return False
        if Pa <= t:
            if not A <= t or (d == 2 and t != A):
                return False
            if any((t & (side-A)) and t != side for side in sides):
                return False
        return True

    def test(d, minimum):
        allowance = 8 if d == 1 and minimum else 0
        gains = [t for t in masks
                 if price[t] > 0 and minimum <= t and valid(t, d)]
        gains.sort(key=price.get, reverse=True)

        def finish(H):
            # Along the path containing all actual gains, new masks
            # needed to repair least traces can only decrease the score.
            if score(H) <= allowance:
                return
            if d == 1:
                for i in letters:
                    through = [t for t in H if i in t]
                    if not through:
                        continue
                    q = frozenset.intersection(*through)
                    opposite = xy - {i}

                    def allowed(t):
                        return (len(t) <= 3 and not Pa <= t and
                                (t != R or i not in xy or opposite in H))

                    if allowed(q):
                        continue
                    # Every possible actual least trace through i is
                    # contained in q. Include the side exception explicitly.
                    for t in subsets(q, 3):
                        if (t != q and i in t and minimum <= t
                                and valid(t, d) and allowed(t)):
                            finish(close(H, t))
                    if not minimum and i in xy and R <= q:
                        enlarged = close(close(H, R), opposite)
                        if enlarged == H:
                            raise RuntimeError("non-strict extension")
                        finish(enlarged)
                    return
            raise AssertionError(("unresolved layer", j, k, d, minimum, H))

        def visit(H, start):
            # All subsets of the ordered positive list, allowing forced
            # repeated entries but never charging the same mask twice.
            upper = score(H) - allowance + sum(price[t] for t in gains[start:])
            if upper <= 0:
                return
            if score(H) > allowance:
                finish(H)
            for pos in range(start, len(gains)):
                if upper <= 0:
                    break
                t = gains[pos]
                upper -= price[t]
                if t not in H:
                    visit(close(H, t), pos+1)

        visit({minimum}, 0)

    count = 0
    for t in subsets(D, 1):
        test(1, t)
        count += 1
    for t in subsets(letters, 2):
        if t not in (Pa, xy):
            test(2, t)
            count += 1
    return count


if __name__ == "__main__":
    total = sum(verify(j, k) for j, k in product(range(5), repeat=2))
    if total != 25*(4+27):
        raise RuntimeError("unexpected number of cases")
    print("PASS:", total, "local cases (25 ordered classes, 4 single and 27 double minima)")
