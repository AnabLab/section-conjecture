"""Finite checks for the total disk deficit argument. Standard Python 3."""

from itertools import product
from math import comb, prod
from random import Random


def indices(b, d):
    """Monomials of total degree at most d in b variables."""
    if b == 0:
        yield ()
    else:
        for i in range(d + 1):
            for tail in indices(b - 1, d - i):
                yield (i,) + tail


def jet_row(basis, node, alpha, modulus):
    """Coefficient of X^alpha after translating by node. No division."""
    return [prod(comb(j, i) * pow(a, j-i, modulus)
                 if j >= i else 0 for j, i, a in zip(m, alpha, node))
            % modulus for m in basis]


def scalar_product(a, b, modulus):
    return sum(x*y for x, y in zip(a, b)) % modulus


def recover(rows, n, p, modulus):
    """Row echelon reduction with unit pivots on the translated coefficients."""
    selected = {}
    for row in rows:
        for j, k in enumerate(row[:-1]):
            k = row[j]
            if not k % p:
                continue
            if j not in selected:
                inv = pow(k, -1, modulus)
                selected[j] = [(inv*x) % modulus for x in row]
                break
            sub = selected[j]
            row = [(x-k*y) % modulus for x, y in zip(row, sub)]
        if len(selected) == n:
            break
    assert len(selected) == n
    # To lift the modular rank result, eliminate all entries, including
    # multiples of p to the left of a chosen pivot in an echelon row.
    square = [selected[j] for j in range(n)]
    for j in range(n):
        inv = pow(square[j][j], -1, modulus)
        square[j] = [x * inv % modulus for x in square[j]]
        for i in range(n):
            if i == j:
                continue
            k = square[i][j]
            if k:
                square[i] = [(x-k*y) % modulus
                             for x, y in zip(square[i], square[j])]
    assert all(row[:-1] == [int(i == j) for j in range(n)]
               for i, row in enumerate(square))
    return [row[-1] for row in square]


def example(grid, orders, modulus):
    """Products of powers of axis equations, sharp for the multiplicity bound."""
    b = len(grid)
    coeff = {(0,)*b: 1}
    for j, row in enumerate(grid):
        for a, r in zip(row, orders[j]):
            for _ in range(r):
                new = {}
                for m, x in coeff.items():
                    up = m[:j] + (m[j]+1,) + m[j+1:]
                    new[m] = (new.get(m, 0) - a*x) % modulus
                    new[up] = (new.get(up, 0) + x) % modulus
                coeff = new
    return coeff


def verify(p, length, b, d, trials, random):
    modulus = p**5
    basis = list(indices(b, d))
    n = len(basis)
    assert n == comb(d+b, b)
    threshold = d*length**(b-1)
    result = 0
    high = 0
    for _ in range(trials):
        grid = [[a+p*random.randrange(p**4)
                 for a in random.sample(range(1, p), length)] for j in range(b)]
        nodes = list(product(*grid))
        weights = [[0]*length for j in range(b)]
        for i in range(d):
            weights[random.randrange(b)][random.randrange(length)] += 1
        sharp = example(grid, weights, modulus)
        vector = [sharp.get(m, 0) for m in basis]
        assert any(x % p for x in vector)
        orders = []
        for point in nodes:
            r = sum(counts[axis.index(a)] for counts, axis, a in zip(weights, grid, point))
            orders.append(r)
            values = [(sum(i), scalar_product(jet_row(basis, point, i, modulus),
                                             vector, modulus))
                      for i in indices(b, r)]
            assert all(not x for s, x in values if s < r)
            assert any(x % p for s, x in values if s == r)
        assert sum(orders) == threshold
        orders[random.randrange(len(nodes))] += 1
        for ms in [orders, random.sample(orders, len(nodes))]:
            assert sum(ms) == threshold + 1
            coefs = [random.randrange(modulus) for i in basis]
            def input_rows():
                nonlocal high
                for node, multiplicity in zip(nodes, ms):
                    for alpha in indices(b, multiplicity-1):
                        high += int(max(alpha) >= p)
                        row = jet_row(basis, node, alpha, modulus)
                        yield row + [scalar_product(row, coefs, modulus)]
            assert recover(input_rows(), n, p, modulus) == coefs
            result += 1
    print("p =", p, "axes", b, "degree", d, "grid size", length**b,
          "sharp examples", trials, "systems", result, "large orders", high)
    return result*n, high


if __name__ == "__main__":
    random = Random(90271)
    configs = [(3, 2, 1, 12, 24), (3, 2, 2, 6, 16), (3, 2, 3, 4, 8),
               (5, 3, 2, 7, 12), (5, 3, 3, 3, 8), (7, 5, 1, 15, 10),
               (7, 3, 2, 5, 10), (11, 4, 2, 7, 8), (17, 4, 3, 2, 4)]
    pairs = [verify(*config, random) for config in configs]
    assert sum(r for _, r in pairs) > 0
    print("Recovered coefficients", sum(n for n, _ in pairs))
