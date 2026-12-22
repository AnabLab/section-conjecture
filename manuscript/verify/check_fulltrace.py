"""Exact finite identities used when averaging the full set of lifts."""
from fractions import Fraction as F
from random import Random


def dist2(x):
    return min(x % 1, (-x) % 1)**2


def check_periodic():
    # The potential -dist(x,Z)^2 in one real coordinate, summed over
    # coordinates, gives a periodic function v with v+||z||^2 psh.
    # This verifies the 1/m^2 oscillation of its normalized trace.
    count = 0
    for m in range(1, 35):
        for j in range(-73, 74):
            x = F(j, 37)
            trace = -sum(dist2((x+t)/m) for t in range(m))/m
            shift = F(m-1, 2)
            const = -F(m*m-1, 12*m*m)
            assert trace == const - dist2(x + shift)/(m*m)
            assert const - trace <= F(1, 4*m*m)
            count += 1
    print(count, "periodic potential traces")


def avg(a):
    return F(sum(a), len(a))


def pos(x):
    return max(0, x)


def check_sheets():
    rng = Random(164629)
    count = wrong = 0
    for d in (1, 2, 3, 7, 11):
        for h in (1, 2, 5, 8):
            for windows in (1, 3, 12):
                for _ in range(20):
                    permutation = list(range(d))
                    rng.shuffle(permutation)
                    bijection = {}
                    for i in range(d):
                        p = list(range(h))
                        rng.shuffle(p)
                        for j in range(h):
                            for w in range(windows):
                                bijection[(i, j, w)] = (permutation[i], p[j], w)
                    keys = list(bijection)
                    assert set(keys) == set(bijection.values())

                    def row():
                        return {u: rng.randrange(-50, 51) for u in keys}

                    ap, ai, bi, target = row(), row(), row(), row()
                    internal_b = row()
                    internal_a = {u: internal_b[bijection[u]] for u in keys}
                    assert avg(internal_a.values()) == avg(internal_b.values())
                    internal_arc_complex = row()
                    lhs = avg(ap.values()) - avg(internal_a.values())
                    lhs -= avg(ai.values()) - avg(internal_arc_complex.values())
                    deficit = pos(avg(internal_arc_complex.values()) - avg(bi.values()))
                    rhs = pos(avg(ap.values()) - avg(target.values()))
                    rhs += abs(avg(ai.values()) - avg(target.values()))
                    rhs += deficit + abs(avg(bi.values()) - avg(internal_b.values()))
                    assert lhs <= rhs
                    other = avg([pos(internal_arc_complex[u] - bi[bijection[u]])
                                 for u in keys])
                    assert deficit <= other
                    wrong += deficit < other
                    count += 1
    assert wrong > 500
    print(count, "signed mean inequalities,", wrong, "strict changes if taking positive parts first")


def check_example():
    # At each of two common points, a sum of two readings is 1.
    # Averaging with the same law works. Choosing a different point
    # for each request could make the resulting sum zero.
    values = [[0, 1], [1, 0]]
    for n in range(1, 45):
        for i in range(n+1):
            law = (F(i, n), 1-F(i, n))
            summed = sum(sum(law[j]*values[j][u] for j in range(2)) for u in range(2))
            assert summed == 1
    assert sum(values[u][u] for u in range(2)) == 0
    print("common-family identity and variable-family counterexample passed")


if __name__ == "__main__":
    check_periodic()
    check_sheets()
    check_example()
