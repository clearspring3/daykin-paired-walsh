"""Independent integer Walsh checks on three-wise intersecting families."""

from itertools import combinations_with_replacement
from fractions import Fraction as Q


def downsets(n):
    if n == 0:
        yield set()
        yield {0}
        return
    smaller = list(downsets(n - 1))
    for u in smaller:
        for v in smaller:
            if v <= u:
                yield u | {x + (1 << (n - 1)) for x in v}


def check(n, F):
    N = 1 << n
    a = Q(len(F), N)
    # Direct character table, independent of the Lean product implementation.
    c = [Q(sum((-1) ** ((s & x).bit_count()) for x in F), N) for s in range(N)]
    i = min((1 << j for j in range(n)), key=c.__getitem__)
    m = -c[i]
    assert 0 <= m <= a and min(c) == -m
    assert (a - m) / 2 == min(Q(sum(not x & (1 << j) for x in F), N) for j in range(n))
    p = [(c[s], c[s | i]) for s in range(N) if not s & i]
    assert sum(x * x + y * y for x, y in p) == a
    assert sum(x**3 + y**3 for x, y in p) == 0
    assert sum((x + y) ** 2 for x, y in p) == a - m
    assert sum((x + y) ** 3 for x, y in p) == 0

    def loss(x, y):
        return a * (m * (x * x + y * y) + x**3 + y**3) - (a + m) * x * y * (m + x + y)

    assert all(loss(x, y) >= 0 and x + y <= a - m for x, y in p[1:])
    assert loss(*p[0]) == a * a * (a + m) ** 2
    assert sum(loss(x, y) for x, y in p) == a * a * m + (a + m) * m * m / 2
    assert ((a - m) / 2 + Q(11, 4)) ** 2 <= 8


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Assertions required")
    for n in range(1, 6):
        full = (1 << n) - 1
        count = 0
        for D in downsets(n):
            if any(
                x | y | z == full for x, y, z in combinations_with_replacement(D, 3)
            ):
                continue
            check(n, {full ^ x for x in D})
            count += 1
        print(n, count, "eligible upsets passed")
    for core in (4, 7, 10):
        for n in (core, core + 1):
            check(
                n,
                {
                    x
                    for x in range(1 << n)
                    if (x % (1 << core)).bit_count() >= core - (core - 1) // 3
                },
            )
    print("Six threshold examples passed")
