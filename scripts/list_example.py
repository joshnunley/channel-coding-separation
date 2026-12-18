"""Finite square-root formula and independent small-subset checks.

Rows of the symbolic array are integer coefficients on sqrt(1)...sqrt(n).
No floating point is used in the coefficient identities. Decimal is used
only for the numerical diagnostics and the gain display.
"""
from decimal import Decimal as D, localcontext
from math import comb, sqrt


def symbolic(n):
    """Solve the triangular system without evaluating the radicals."""
    rows = []
    for m in range(n + 1):
        a = [0] * (n + 1)
        a[n] += 1
        if m < n:
            a[n - m] -= 1
        for j, row in enumerate(rows):
            b = comb(m, j)
            a = [u - b * v for u, v in zip(a, row)]
        rows.append(a)
    return rows


def check_supports(n):
    """Count each hit explicitly, without assuming symmetric codebooks."""
    rows = symbolic(n)
    for codebook in range(1 << n):
        count = [0] * (n + 1)
        for report in range(1 << n):
            if report & codebook:
                count[report.bit_count()] += 1
        got = [sum(a * b for a, b in zip(count, c)) for c in zip(*rows)]
        want = [0] * (n + 1)
        if codebook:
            want[codebook.bit_count()] = 1
        assert got == want
    return 1 << n


def gain(n):
    """Use forward differences, with extra precision for cancellation."""
    with localcontext() as ctx:
        ctx.prec = n + 50
        rt = [D(j).sqrt() for j in range(n + 1)]
        values = [rt[-1] - r for r in reversed(rt)]
        m = []
        for _ in range(n + 1):
            m.append(values[0])
            values = [b - a for a, b in zip(values, values[1:])]
        assert m[0] == 0 and all(a > 0 for a in m[1:])
        if n <= 12:
            for row, mass in zip(symbolic(n), m):
                assert abs(sum(a * r for a, r in zip(row, rt)) - mass) < D("1e-36")
        weighted = [comb(n, j) * a for j, a in enumerate(m)]
        assert abs(sum(j * a for j, a in enumerate(weighted)) - n) < D("1e-36")
        assert abs(sum(weighted) - rt[n]) < D("1e-36")
        g = sum(a * r for a, r in zip(weighted, rt)) / rt[n]
        centered = float(g) * sqrt(3.141592653589793) - float(D(n).ln()) / 2
        assert -2 <= centered <= 2
        return g


def run():
    count = sum(check_supports(n) for n in range(1, 11))
    print("Exact subset hit sums:", count, "codebooks, sizes 1 through 10")
    print("Finite gains G_N. Decimal display, rounded to eight places")
    for n in (1, 2, 3, 4, 8, 12, 16, 32, 64, 128, 256, 512):
        print(f"{n:4d}  {gain(n):.8f}")


if __name__ == "__main__":
    run()
