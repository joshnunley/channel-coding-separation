"""Exact small examples. Only the Python standard library is needed."""

from fractions import Fraction as Q
from itertools import combinations, product
from random import Random


def check_channel(w):
    assert w and w[0]
    for row in w:
        assert len(row) == len(w[0]) and min(row) >= 0 and sum(row) == 1


def coverage(w, k):
    """At fixed rows, choose a best message separately for each output."""
    return max(sum(map(max, zip(*rows))) for rows in combinations(w, min(k, len(w))))


def weighted(w, weights):
    """Enumerate all encoders. Optimize the decoder separately at each output."""
    choices = [[tuple(p * v for v in row) for row in w] for p in weights]
    best = max(sum(map(max, zip(*rows))) for rows in product(*choices))
    return best / sum(weights)


def tree_example():
    # Consecutive branch probabilities are rational for this small illustration.
    # The asymptotic tree theorem uses different, square-root probabilities.
    sizes = [1, 2, 4]
    probs = [Q(1, 2), Q(1, 4), Q(1, 4)]
    w = [[p if x % size == i else Q(0)
          for size, p in zip(sizes, probs) for i in range(size)] for x in range(4)]
    above = [Q(1), Q(3, 2), Q(2)]
    v = []
    for size, peak in zip(sizes, above):
        rest = (size - peak) / (size - 1) if size > 1 else Q(1)
        for i in range(size):
            v.append([(peak if x % size == i else rest) / 4 for x in range(4)])
    for channel in (w, v):
        check_channel(channel)
        expected = [Q(1), Q(3, 2), Q(7, 4), Q(2)]
        assert [coverage(channel, k) for k in range(1, 5)] == expected
        assert all(coverage(channel, k) == 2 for k in range(4, 9))
    print("Both uniform success probabilities, k=1,...,4:", *(s / k for k, s in enumerate(expected, 1)))
    pw, pv = (weighted(ch, [2, 1, 1, 1]) for ch in (w, v))
    assert (pw, pv) == (Q(3, 5), Q(1, 2))
    print("Prior (2,1,1,1)/5. Best probabilities:", pw, pv, "ratio", pw / pv)
    # Uniform success factors can understate the value even when every error loses.
    benchmark = max(sum([2, 1, 1, 1][:k]) * coverage(w, k) / (5 * k)
                    for k in range(1, 5))
    assert benchmark == Q(1, 2)
    print("Credited benchmark for this prior:", benchmark)


def prior_example():
    # Resolve every k through the common refinement of the equal-cell partitions.
    m, r, depth = 4, 2, 1
    levels = [m**i for i in range(depth + 1)]
    n = levels[-1]
    raw = [Q(r, m)**i for i in range(depth + 1)]
    law = [q / sum(raw) for q in raw]
    w = [[q if x % size == label else Q(0)
          for size, q in zip(levels, law) for label in range(size)] for x in range(n)]
    knots = sorted({Q(i, k) for k in range(1, n+1) for i in range(k+1)})
    cells = list(zip(knots, knots[1:]))
    v = []
    for k in range(1, n+1):
        height = sum(q * min(k, size) for q, size in zip(law, levels))
        rest = (k - height) / (k - 1) if k > 1 else Q(1)
        for i in range(k):
            v.append([(b-a) * (height if int(k*a) == i else rest) for a, b in cells])
    for ch in (w, v):
        check_channel(ch)
        for k in range(1, max(len(w), len(v))+1):
            assert coverage(ch, k) == sum(q * min(k, t) for q, t in zip(law, levels))
    print("Common partition construction:", len(v), "rows on", len(cells), "atoms")
    # Larger instances use the inequalities, without enumerating any strategies.
    for d, r, m in ((8, 4, 512), (60, 12, 32768), (240, 20, 1048576)):
        cap = Q(r, r-1) + (d+1)*Q(r, m-r)
        lower = (d+1) / cap
        assert lower > 1
        print("M, R, d:", m, r, d, "certified ratio at least", lower)


def greedy(w, n):
    maxima = [0] * len(w[0])
    score, gains, residuals = [], [], [w]
    for _ in range(n):
        row = max(residuals[-1], key=sum)
        gains.append(sum(row))
        maxima = [x+y for x, y in zip(maxima, row)]
        score.append(sum(maxima))
        residuals.append([[max(0, v-x) for v, x in zip(row, maxima)] for row in w])
    return score, gains, residuals


def paired(w, f):
    return sum(x*y for a, b in zip(w, zip(*f)) for x, y in zip(a, b))


def drop_examples():
    rng = Random(20261218)
    total = 0
    for a, b in product(range(1, 8), repeat=2):
        n = min(a, b)
        for _ in range(32):
            w = [[rng.randrange(6) for _ in range(b)] for _ in range(a)]
            f = [[rng.randrange(6) for _ in range(a)] for _ in range(b)]
            sa, da, wa = greedy(w, n)
            sb, db, fb = greedy(f, n)
            residual = [paired(u, v) for u, v in zip(wa, fb)]
            assert residual[-1] == 0
            for i in range(n):
                assert 0 <= residual[i] - residual[i+1] <= 2*da[i]*db[i]
                assert sa[i] <= coverage(w, i+1) and sb[i] <= coverage(f, i+1)
            total += 1
    print("Paired residual tests on integer matrices:", total)


if __name__ == "__main__":
    tree_example()
    prior_example()
    drop_examples()
    from list_example import run
    run()
