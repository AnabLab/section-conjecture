"""Small exact tests for the flag identities in Sections 15, 16 and 22.

These check finite examples of the combinatorial and linear algebra. They
do not test the ATG estimates, geometry or arithmetic of the proof.
Run with standard Python 3, with assertions on.
"""
from itertools import product
from math import lcm
from random import Random

def all_tuples(shape):
    return list(product(*(range(d) for d in shape)))

def add(x,y,shape):
    return tuple((a+b)%d for a,b,d in zip(x,y,shape))

def subgroups(shape):
    """Enumerate subgroups by adjoining one generator at a time."""
    zero = (0,)*len(shape)
    points = all_tuples(shape)
    base = frozenset([zero])
    level = {base}
    seen = {base}
    while level:
        new = set()
        for h in level:
            yield h
            completed = set(h)
            for u in points:
                if u in completed:
                    continue
                v = u
                h1 = set(h)
                while v not in h:
                    h1.update(add(x,v,shape) for x in h)
                    v = add(v,u,shape)
                hh = frozenset(h1)
                completed.update(hh)
                if hh not in seen:
                    new.add(hh)
                    seen.add(hh)
        level = new

def partition(values):
    codes = {}
    return [codes.setdefault(v,len(codes)) for v in values]

def flag_coordinates(shape):
    """Check every subgroup including nonsplit extensions."""
    points = all_tuples(shape)
    n = len(shape)
    root = lcm(*shape)
    values = {x:{h:sum(u*v*(root//d) for u,v,d in zip(x,h,shape))%root
                   for h in points} for x in points}
    total = nonsplit = 0
    for h in subgroups(shape):
        total += 1
        steps = [[g for g in h if not any(g[j:])] for j in range(n+1)]
        sizes = [len(steps[j+1])//len(steps[j]) for j in range(n)]
        if any(d not in (1,s) for d,s in zip(sizes,shape)):
            nonsplit += 1
        choices = []
        for j,d in enumerate(sizes):
            rep = next(g for g in steps[j+1] if g[j] == (shape[j]//d)%shape[j])
            choices.append(rep)
        restriction = lambda x,j: tuple(values[x][g] for g in steps[j])
        old, new = [], []
        sections = [{} for _ in shape]
        for x in points:
            a,b = [],[]
            for j,d in enumerate(sizes):
                v,w = x[j]%d, x[j]//d
                # Choose an extension for each character on the earlier part.
                x0 = sections[j].setdefault(restriction(x,j),x)
                difference = (values[x][choices[j]]-values[x0][choices[j]])%root
                assert difference%(root//d) == 0
                u = difference//(root//d)
                a.append((v,w))
                b.append((u,w))
            old.append(tuple(a))
            new.append(tuple(b))
        assert len(set(old)) == len(set(new)) == len(points)
        assert partition(restriction(x,n) for x in points) == partition(
            tuple(u for u,w in b) for b in new)
        for j in range(n+1):
            assert partition(x[:j] for x in points) == partition(b[:j] for b in new)
        # Compare the complete filtration of the midpoint, including ties.
        for threshold in range(n+1):
            def hot(b):
                return tuple(val for j,(u,w) in enumerate(b)
                             for heat,val in [(n-j,u),(n-j-1,w)] if heat>=threshold)
            assert partition(map(hot,old)) == partition(map(hot,new))
        # Verify all exponents in the flat distance identities with t=1.
        ell = lambda q: q.bit_length()-1
        vth = sum((n-j-1)**2*ell(s) for j,s in enumerate(shape))
        bh = sum((n-j-1)*ell(d) for j,d in enumerate(sizes))
        sums = [0]*3
        for j,(s,d) in enumerate(zip(shape,sizes)):
            a = n-j-1
            for speed,bit in [(ell(d),1),(ell(s//d),0)]:
                p,q,y,yp,u = 2*bit,2*a,bit,bit+a,-2*a
                assert 2*yp == p+q
                for i,val in enumerate([(p-q)**2,(y-yp)**2,(u-yp)**2-(u-y)**2]):
                    sums[i] += val*speed
        assert sums == [4*(ell(len(h))+vth-2*bh),vth,5*vth+2*bh]
    return total,nonsplit

def prefix(shape,n):
    """Check the projection formula for all n-tuples of subgroups."""
    subs = list(subgroups(shape))
    zero = (0,)*len(shape)
    count = 0
    for ws in product(subs,repeat=n):
        proj = [set() for _ in range(n)]
        for xs in product(*ws):
            s = zero
            partial = []
            for x in xs:
                s = add(x,s,shape)
                partial.append(s)
            for j in range(n):
                if all(v==zero for v in partial[j+1:]):
                    proj[j].add(partial[j])
        h = ws[0]
        for j,w in enumerate(ws[1:]):
            assert proj[j] == h.intersection(w)
            h = {add(x,y,shape) for x,y in product(h,w)}
        assert proj[-1] == h
        count += 1
    return count

def group_size(gens, modulus):
    """Order of a submodule generated by rows over Z/(2^b) by elimination."""
    a = [[v%modulus for v in row] for row in gens]
    order = 1
    while a and a[0]:
        cut, i, j = min(((v&-v) or modulus,i,j)
                        for i,row in enumerate(a) for j,v in enumerate(row))
        if cut == modulus:
            break
        row = a.pop(i)
        unit = row[j]//cut
        row = [v*pow(unit,-1,modulus)%modulus for v in row]
        assert row[j]==cut
        order *= modulus//cut
        a = [[(v-(r[j]//cut)*row[b])%modulus for b,v in enumerate(r) if b!=j]
                  for r in a]
    return order

def test_chain(hdim, b, lengths):
    """Check images, intersections and cumulative sums for the actual list.

    hdim counts nonconstant polynomial inputs. The other coordinates use
    one generator each. This includes nonsplit constant digit subgroups.
    """
    n = 2**b
    keys = ['pc']+['p%d'%i for i in range(hdim)]+list('XITVBNQO')
    v = {k:[int(k==l) for l in keys] for k in keys}
    w = lambda *names: [v[x] for x in names]
    scaled = lambda e,row:[2**e*z for z in row]
    lin = lambda u,q:[x-y for x,y in zip(v[u],v[q])]
    ph = keys[1:1+hdim]
    g = w(*ph,'B')+[lin('X','N'),lin('I','Q')]
    slot = [g,w('V','B'),w('V','Q')]
    expected = [w('B'),w('V')]
    assert sum(lengths)==b
    high = b
    for width in reversed(lengths):
        lo = high-width
        tail = w('I')+[scaled(lo,v[name]) for name in ph]
        slot.append(tail+[scaled(lo,v['pc'])])
        expected.append(tail+[scaled(high,v['pc'])])
        high=lo
    slot += [w('pc','T','N'), w('X','T','V','O')]
    expected += [w('pc'),w('X','T','V')]
    left = slot[0]
    for right,inter in zip(slot[1:],expected):
        # Containment and the order identity characterize the intersection.
        ll = group_size(left,n)
        rr = group_size(right,n)
        assert group_size(left+inter,n) == ll
        assert group_size(right+inter,n) == rr
        left = left+right
        assert group_size(left,n)*group_size(inter,n) == ll*rr
    assert group_size(left,n)==n**len(keys)

def row_test(seed, trials):
    """Check the flag volume difference by submodule cardinalities."""
    r = Random(seed)
    for _ in range(trials):
        n = 2**r.randint(1,4)
        p,w = r.randint(1,5),r.randint(1,3)
        d = p*w
        start = w*r.randrange(p)
        end = start+w
        def inputs():
            return [[r.randrange(n) for j in range(d)] for i in range(r.randint(1,2*d))]
        left,right = inputs(),inputs()
        perm = list(range(w))
        r.shuffle(perm)
        def size(rows):
            return group_size(rows,n)
        def zero_after(rows,k):
            return [row[:k] for row in rows]
        def move(rows):
            return [row[:start]+[row[start+i] for i in perm]+row[end:] for row in rows]
        # Compute gain conditional on both pasts being zero by subtraction.
        joint = [x[:start]+[0]*start+x[start:end] for x in left]
        joint += [[0]*start+x[:start]+x[start:end] for x in move(right)]
        numerator = size(joint)
        denominator = size(zero_after(left,end))*size(zero_after(right,start))
        assert numerator%denominator == 0
        plain = [x+[0]*d for x in left]+[[0]*d+y for y in right]
        shear = [x+[0]*d for x in left]+[[0]*start+yy[start:end]+[0]*(d-end)+y
                      for y,yy in zip(right,move(right))]
        fills = [[int(i==j) for j in range(2*d)] for i in
                 list(range(end,d))+list(range(d+start,2*d))]
        assert size(shear+fills)*denominator == size(plain+fills)*numerator

if __name__ == '__main__':
    for shape in [(2,4,2),(4,4,4),(2,8,4),(2,2,2,2),(4,2,2,2)]:
        print('label coordinates, total and with a proper nonzero cyclic step',
              shape,flag_coordinates(shape))
    for shape in [(4,),(2,2)]:
        print('ordered lists of length 5',shape,prefix(shape,5))
    checks = 0
    for b in range(1,7):
        for mask in range(1<<(b-1)):
            cuts = [0]+[j for j in range(1,b) if (mask>>(j-1))&1]+[b]
            widths = [j-i for i,j in zip(cuts,cuts[1:])]
            for d in (1,3,6):
                test_chain(d,b,widths)
                checks += 1
    print('successive intersections',checks)
    row_test(21,500)
    print('full-row difference',500)
