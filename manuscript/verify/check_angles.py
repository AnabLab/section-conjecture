"""Exact finite tests for the sorted-list inequalities of angles.tex."""
from itertools import combinations_with_replacement, permutations


def call(v,t):
    return sum(max(0,x-t) for x in v)


def check():
    bound = 3
    n = 4
    a = list(combinations_with_replacement(range(-bound,bound+1),n))
    tests = 0
    for v in a:
        for w in a:
            # Multiply the normalized inequality by n * bound^2.
            delta = max(abs(call(v,t)-call(w,t)) for t in set(v+w))
            cost = sum((x-y)**2 for x,y in zip(v,w))
            assert cost <= 4 * bound * delta
            tests += 1
    print("Checked", tests, "pairs of empirical distributions.")
    for v in a:
        for w in permutations((-3,-1,1,3)):
            loss = sum(abs(y-x) for x,y in zip(v,w))
            first = sum(max(0,y-x) for x,y in zip(v,w))
            assert loss <= 2*first+abs(sum(v)-sum(w))
    print("Checked", 24*len(a), "prescribed matchings.")
    v = (-3,-3,3,3)
    w = v[::-1]
    assert sorted(v) == sorted(w)
    assert sum(abs(y-x) for x,y in zip(v,w)) == 2 * n * bound


if __name__ == "__main__":
    check()
