#!/usr/bin/env python3
"""Finite checks for the proof, with exact integer arithmetic and no dependencies."""

from fractions import Fraction
from itertools import permutations, product
from math import factorial


def require(condition, witness):
    if not condition:
        raise AssertionError(witness)


def compose(p, r):
    """Apply r, then p."""
    return tuple(p[j] for j in r)


def inverse(p):
    ans = [None] * len(p)
    for i, j in enumerate(p):
        ans[j] = i
    require(None not in ans, ("not a permutation", p))
    return tuple(ans)


def block_start(n):
    return n * (n + 1) // 2


def exchange(n, width):
    t = list(range(width))
    for i in range(n):
        j = block_start(n) + i
        t[i], t[j] = t[j], t[i]
    return tuple(t)


def check_intervals(stop):
    # Check the two support separations without enumerating symmetric groups.
    previous_end = 0
    for n in range(1, stop + 1):
        q = block_start(n)
        require(q >= n and q >= previous_end, ("intervals", n))
        previous_end = q + n
        require(previous_end < block_start(n + 1), ("next block", n))
    print(f"Intervals 1..{stop}: I_n and J_n disjoint, all earlier supports below q_n")


def check_permutations(stop):
    width = block_start(stop) + stop
    identity = tuple(range(width))
    old = set()
    pair_count = 0
    generator_tests = 0
    for n in range(1, stop + 1):
        q = block_start(n)
        t = exchange(n, width)
        require(inverse(t) == t, ("involution", n))
        subgroup = {p + identity[n:] for p in permutations(range(n))}
        block = {compose(f, t) for f in subgroup}
        reverse = {inverse(x) for x in block}
        require(len(block) == factorial(n) and block.isdisjoint(old), ("size", n))
        require(reverse == {compose(t, f) for f in subgroup}, ("inverse", n))
        require(all(x[q] == q for x in old), ("earlier block", n))
        require(all(x[q] < n for x in block), ("current block", n))

        # Adjacent swaps generate F_n. Test both correct and incorrect sides.
        for i in range(n - 1):
            p = list(identity)
            p[i], p[i + 1] = p[i + 1], p[i]
            g = tuple(p)
            require({compose(g, x) for x in block} == block, ("left", n, i))
            require({compose(x, g) for x in reverse} == reverse, ("right", n, i))
            require(block.isdisjoint(compose(x, g) for x in block), ("wrong side", n, i))
            require(reverse.isdisjoint(compose(g, x) for x in reverse), ("dual side", n, i))
            generator_tests += 1

        # For each new unordered pair, form the actual right difference.
        # Its inverse has the same support, so this checks both orientations.
        rows = sorted(block)
        for i, x in enumerate(rows):
            xi = inverse(x)
            for y in old:
                d = compose(xi, y)
                require(d[q] != q and d not in subgroup, ("cross", n, x, y))
                pair_count += 1
            for y in rows[:i]:
                d = compose(xi, y)
                require(d != identity and d not in subgroup, ("inside", n, x, y))
                require(d[:q] == identity[:q] and d[q+n:] == identity[q+n:],
                        ("fresh support", n, x, y))
                pair_count += 1
        old.update(block)
        print(f"S_{n}: q={q:2d}  |X_n|={len(block):3d}  prefix={len(old):3d}"
              f"  density={Fraction(len(block & old), len(block))}")
    require(2 * pair_count == len(old) * (len(old) - 1), "pair count")
    print(f"All {pair_count} distinct unordered pairs verified in the prefix")
    print(f"All {generator_tests} adjacent-generator tests passed in both orientations")


# A finite-index check inside the infinite group Z^3 semidirect C_3.
# The generator cycles coordinates. The FC-centre consists of translations.
def rotate(x, k):
    k %= 3
    return x[k:] + x[:k]


def mul(a, b):
    x, k = a
    y, j = b
    return (tuple(s + t for s, t in zip(x, rotate(y, k))), (k + j) % 3)


def expand(f, t):
    return {mul(x, v) for x in f for v in t}


def loss(f, g, left):
    return {x for x in f if (mul(g, x) if left else mul(x, g)) not in f}


def check_transversal(n):
    # A large offset separates the three shadows in the translation coordinates.
    t = {((0, 0, 0), k) for k in range(3)}
    box = range(-n, n + 1)
    f = {(rotate((a + 4*n + 2, b, c), k), k)
         for a, b, c in product(box, repeat=3) for k in range(3)}
    y = expand(f, t)
    require(f <= y and len(y) == 3 * len(f), ("expansion", n))
    require(Fraction(len(f & y), len(y)) == Fraction(1, 3), ("density", n))
    r = ((0, 0, 0), 1)
    require(not loss(f, r, True) and loss(f, r, False) == f, ("rotation", n))
    require(not loss(y, r, False), ("right repair", n))

    tests = [r, ((1, 0, 0), 0), ((-1, 1, 0), 2), ((2, -1, 1), 1)]
    for g in tests:
        # tg = h_t v_t. Conjugating h_t runs over its three rotations.
        d = {(rotate(mul(t0, g)[0], k), 0) for t0 in t for k in range(3)}
        left_bad = loss(f, g, True)
        right_bad = set().union(*(loss(f, a, True) for a in d))
        require(loss(y, g, True) <= expand(left_bad, t), ("left loss", n, g))
        require(loss(y, g, False) <= expand(right_bad, t), ("right loss", n, g))
    l = Fraction(len(loss(f, tests[1], True)), len(f))
    require(l == Fraction(1, 2*n + 1), ("unit translation", n))
    print(f"Index 3, n={n}: |F|={len(f):5d}  |FT|={len(y):5d}  "
          f"unit loss={l}  density after expansion=1/3")


if __name__ == "__main__":
    check_intervals(10000)
    check_permutations(6)
    for radius in (1, 2, 4, 7):
        check_transversal(radius)
    print("PASS (exact finite checks only)")
