"""Verify the nested batch construction by binary row reduction, without enumerating a product."""
from random import Random

rng = Random(16531)
d = 4

def basis(xs):
    pivots = {}
    for w in xs:
        while w:
            i = w.bit_length() - 1
            if i not in pivots:
                pivots[i] = w
                break
            w ^= pivots[i]
    return list(pivots.values())

def span(xs):
    out={0}
    for x in xs:
        out |= {y ^ x for y in out}
    return out

def output_list(subspaces, instructions):
    spaces = [span(x) for x in subspaces]
    for i,j in instructions:
        A,B=spaces[i],spaces[j]
        spaces[i],spaces[j]=A&B,span(A|B)
    return spaces

def arrangement(inputs, instructions, batches):
    # Each slot mask represents an F2 combination of original slots
    assert len(inputs)==batches**len(instructions)
    if not instructions:
        return inputs[0], [list(range(len(inputs[0])))]
    i,j=instructions[0]
    blocks=[[] for _ in range(batches+1)]
    for n,src in enumerate(inputs):
        t=n//(len(inputs)//batches)
        a=list(src)
        a[j]=None
        blocks[t].append(a)
        if t:
            a[j]=inputs[n-len(inputs)//batches][i]^inputs[n-len(inputs)//batches][j]
        if t+1==batches:
            blocks[-1].append([src[i]^src[j]])
    ordered=[x for row in blocks[0] for x in row if x is not None]
    good=[]
    for block in blocks[1:-1]:
        refined,good1=arrangement(block,instructions[1:],batches)
        good.extend([[r+len(ordered) for r in part] for part in good1])
        ordered.extend(refined)
    ordered.extend(x for row in blocks[-1] for x in row)
    return ordered,good

def check(m,s,b):
    length=m*b**s
    splits=[[1<<(i+j*m) for i in range(m)] for j in range(b**s)]
    rules=[rng.sample(range(m),2) for _ in range(s)]
    v=[basis(rng.sample(range(1<<d),rng.randrange(d+2))) for _ in range(m)]
    target=output_list(v,rules)
    mat,good=arrangement(splits,rules,b)
    assert len(good)==(b-1)**s and len(mat)==len(basis(mat))==length
    columns=[0]*length
    for i,mask in enumerate(mat):
        while mask:
            k = mask.bit_length()-1
            mask ^= 1<<k
            columns[k] |= 1<<(d*i)
    source=[z*column for k,column in enumerate(columns) for z in v[k%m]]
    gr=[[] for _ in range(length)]
    for w in basis(source):
        j=(w.bit_length()-1)//d
        gr[j].append(w>>(d*j))
    for group in good:
        assert [span(gr[j]) for j in group] == target
    return len(good)*m

if __name__=='__main__':
    cases=[(rng.randrange(2,7),rng.randrange(1,5),rng.randrange(2,5)) for j in range(180)]
    print("binary batch experiments",len(cases),"verified slots",sum(check(*c) for c in cases))
