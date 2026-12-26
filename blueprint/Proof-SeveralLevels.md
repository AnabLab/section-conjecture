# How much growth is needed for the finite-level criterion?

[Mathematical checks](ProofChecks.md) · [The tower estimate](Proof-GlobalTower.md) · [From the criterion to a section](Proof-LogToPoint.md)

**Result.** At a locus of dimension $e$ it suffices to combine $2e+1$ levels, each contributing defect at least one, provided they separate the coordinates of that locus and have distinct conductors. This gives a second check of the passage from [Theorem 5.1](../manuscript/splitglobal.tex#L46-L74) to [Criterion 6.1](../manuscript/cuttest.tex#L11-L54). It uses the same logarithm and abelian Zilber–Pink inputs. The manuscript uses a single large defect at one level. The following argument also works in that case.

## 1. A weaker sufficient tower statement

Fix the pointed tower over $K$ and the odd prime $p$ of §5. Put $T=T_pJ_X$. Use the exact order $p^n$ character factors of that section. Consider the following hypothesis for every tower used, including towers after descent.

> For each permitted finite Galois-stable list of nonzero closed submodules of $T$, there is some level $n\ge1$ at which the factor selected by this list has strictly positive simultaneous logarithmic defect.

The hypothesis follows from Theorem 5.1. There is no asserted threshold or relative rate in this weaker hypothesis.

Fix an irreducible closed locus $V$ of dimension $e$ in the product of **all** conjugate curves. Assume all projections are dominant and no pair lies on a graph of an isomorphism. Take the [separating list](../manuscript/layerfinite.tex#L26-L65) for this locus. For each pair of indices $i\ne j$ the list ensures that any retained character at $i$ is nontrivial on the projection of elements of the joint geometric monodromy group $H_\infty$ whose $j$-coordinate is zero. Use the actual image lattice, including its finite index.

Set $n_0=0$. At step $r$ add $p^{n_{r-1}}T$ to the separating list. This is a permitted nonzero submodule. At any level at most $n_{r-1}$ all characters are trivial on it. Since the zero factor has defect zero, the witness $n_r$ must be strictly larger than $n_{r-1}$. Write $F_r$ for its factor. Stop at $m=2e+1$ and put $b=n_m$. The list can depend on $V$. All steps use **the same pointed tower**.

## 2. Generation on a common component

Write $C_b\to C_{n_r}$ for the tower projections. Form the maps to $F_r$ by composing with the normalized Abel map of §6 and a projection with denominators cleared. Together with the conjugates they give a map on the product of level-$b$ curves to
$$
 B=\prod_{r=1}^{m}\operatorname{Res}_{K/\mathbb Q}F_r.
$$
Consider a component over $V$. As in [Proposition 7.2](../manuscript/layerfinite.tex#L83-L112), pull back to a smooth proper resolution of $V$ and choose a connected component $W$ mapping onto the given component. Over the isomorphism locus the map is finite étale, and properness gives the surjection on taking closures. The deck group on $W$ is the image $H_b$ of $H_\infty$. Each map $W\to C_b^{(i)}$ is dominant by the corresponding assertion downstairs and finiteness of the cover of the curve.

Injectivity on invariant differentials follows in two stages.

1. **Within one coordinate** work first on $C_b^{(i)}$. Each summand injects since the projection to its abelian factor is surjective, the Abel map induces an isomorphism on invariant differentials up to a nonzero scalar, and the tower map is finite separable. Its characters under the full deck group have order $p^{n_r}$, by inflation from that level. Thus the sum over $r$ injects. Pull this entire sum back to $W$. Dominance in characteristic zero preserves its injectivity.
2. **Across coordinates** use $H_b$. For a character in coordinate $i$ and any $j\ne i$, a witness in $H_\infty$ from §1 maps to an element of $H_b$ on which this character is nontrivial while every character from $j$ is trivial. This works even when the two conductors differ. Hence the spaces for distinct coordinates have disjoint character support. Translations on abelian targets have no effect on invariant differentials. Changing all characters to inverses would give the same disjointness.

The order matters. Restricting two characters of distinct conductors to a subgroup can make them equal, for instance on the common kernel. The within-coordinate argument uses dominance before comparing different coordinates. No nonisogeny of the factors is needed.

If the differences of the image generated only a proper abelian subvariety of $B$, a nonzero invariant differential on the positive-dimensional quotient would pull back to zero on $W$. This contradicts the injectivity just proved.

## 3. Defect and descent

By additivity, integrality and [compatibility with restriction of scalars](../manuscript/layerfinite.tex#L114-L118),
$$
 \delta_p(B/\mathbb Q)=\sum_r\delta_p(F_r/K)\ge 2e+1 .
$$
The component image has dimension at most $e$. [Proposition 7.4](../manuscript/layerfinite.tex#L162-L203) therefore removes a nonempty open of that image, uniformly in the testing prime and embedding.

For a finite étale tower projection $\pi:C_n\to C_a$ of degree $D$, the chosen Abel maps satisfy $\pi_*b_n(y)=D b_a(\pi y)$. Indeed $K_{C_n}=\pi^*K_{C_a}$ and $2g_n-2=D(2g_a-2)$. The simultaneous logarithm condition at any $n\ge b$ passes to each $F_r$ by applying the norm and the projection and dividing by the relevant degree. Division is in the testing field $\mathbb Q_\ell$. In the product use the generators supported on separate factors. This permits different coefficients for different $r$ while preserving a **single** coefficient vector over all places of $K$ above $\ell$.

The remaining [finite-image and induction argument](../manuscript/layerfinite.tex#L226-L282) is unchanged. For a fixed tower the intersection with each exceptional set is proper, and its finite pushdown has smaller dimension. Induct, taking the largest level used. The entire finite certificate depends on that prefix, so compactness of admissible splittings gives a finite subcover. The graph case still uses [descent of the tests](../manuscript/cutjoint.tex#L129-L178), where the prime and tower are compatible with restriction to the smaller field.

This proves the stated sufficiency. It does not give the stronger growth assertion from the weaker one.

## 4. Which character list has to be stable?

There is a useful distinction in [§5, lines 454–469](../manuscript/splitglobal.tex#L454-L469). Read “the surviving list” as the list defining $F_n$. The exact support of the product of chosen differences can be smaller and need not be stable.

Indeed the input is in the kernel of pushforward to level $n-1$. Over a splitting field its character support has exact order $p^n$. Multiplication by the differences multiplies the $\chi$ component by $\prod_H(\chi(a_H)-1)$ up to inversion convention. This kills every component trivial on any $H$. Every remaining one is in the list defined by nontriviality on **each submodule**. The list is stable since the finite collection of submodules is stable. Thus every further $\rho_n(\beta)$ carries that image into the required summand. This is the content needed for the [coefficient argument](../SectionConjecture/PartI/RetainedClasses.lean#L420-L476) and its [passage to the edge](../SectionConjecture/PartI/RetainedClasses.lean#L563-L596).

Here is a test within the arithmetic setting. Take the list consisting only of $T$. At a place where $K_v=\mathbb Q_p$, the mod-$p$ cyclotomic image contains a nonsquare, since $\Phi_p(1+X)$ is Eisenstein. An element $g$ with that multiplier on the Weil pairing cannot be scalar modulo $p$, since a scalar has square multiplier. There is an $a$ such that $a,ga$ are independent modulo $p$. Otherwise every line would be stable, which forces a linear transformation to be scalar by testing basis vectors and their pairwise sums.

Extend $a,ga$ to a $\mathbb Z_p$-basis of $T$. Set $a_T=a$. A character taking value $1$ on $a$ and a primitive $p^n$-th root on $ga$ is killed by $\delta_a-1$. Its pullback by $g$ survives. Both have exact order $p^n$ and belong to the stable list. In §2 above it is also the stable list that gives separation. No step has to impose stability of the exact support.

## 5. Why one still descends at an isomorphism graph

A large simultaneous defect over $K$ does not force the diagonal over a proper subfield to miss the logarithm span. The following numerical example tests this potential shortcut.

Take $K=\mathbb Q(\sqrt5)$ and $A/\mathbb Q$ given by $y^2=x^3-25x$. The point $P=(25/4,75/8)$ has $x(2P)=1681/144$. Its valuation at 3 is $-2$, so $2P$ is nonzero in the torsion-free formal group above the origin of the good reduction at 3. In particular $P$ has infinite order. The quadratic twist by 5 is isomorphic over $\mathbb Q$ to $A_1:y^2=x^3-x$.

For completeness $A_1(\mathbb Q)$ has only the points with $y=0$ and the origin. Otherwise the legs $(x^2-1)/y,2x/y$ up to sign give a rational right triangle of area one. Clearing denominators gives an integral right triangle of square area. Choose one of least hypotenuse. It is primitive, since dividing by a common factor leaves integral area which is a rational square. The primitive parametrization gives square area $mn(m-n)(m+n)$ with $m>n>0$ coprime of opposite parity. The factors are pairwise coprime, so all are squares. Write $m=r^2,\ n=s^2,\ m+n=t^2,\ m-n=u^2$. Odd squares agree modulo 8, so $4$ divides $n$. The legs $(t+u)/2,(t-u)/2$ now give an integral right triangle with square area $n/4$ and smaller hypotenuse $r$, a contradiction.

Consequently $R-\sigma R$ is torsion for each $R\in A(K)$, where $\sigma$ is the nonidentity automorphism. Under the twist isomorphism that difference corresponds to a rational point of $A_1$. At every split prime the simultaneous log span for $A^m/K$ is exactly the diagonal. Containment follows from the torsion difference, and equality from $P$ in each of the $m$ factors, since the local logarithm on points over a finite extension has torsion kernel. Thus $\delta_p(A^m/K)=m$ while $\delta_p(A^m/\mathbb Q)=0$. No diagonal point is excluded by this test, even at $m>4$.

One can also realize a generating curve over $\mathbb Q$ in this example. Compose the $m$ double covers $A\to\mathbb P^1$ with rational projectivities sending $x(P)$ to zero and making their branch sets pairwise disjoint. At each step the transformations satisfying the first requirement have a rational parametrization and only finitely many proper incidence conditions to avoid. The fibre product is smooth, since at most one factor ramifies at a point. Over the algebraic closure the square classes are independent by the separate odd valuations at the branch points, so it is geometrically connected. It has the rational point given by $P$ on every factor. For $m=5$ the degree is 32 with 20 branch values of inertia two, giving $2g-2=-64+320=256$. The pullbacks of the five elliptic differentials have distinct sign characters. They are independent, hence the image generates $A^5$.

That example concerns the inference from dimensions and generation alone. It makes no assertion that the example is a new factor of a tower. The valid descent in §8 traces a simultaneous **relation** to the smaller field and starts its defect calculation there.
