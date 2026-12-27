# Three tests for the separating character list

In [Lemma 7.1 and Proposition 7.2](../manuscript/layerfinite.tex#L9-L112), start on a resolution $U$ of the fixed irreducible locus $V$. Let $D$ be the image of its Albanese in the product of the conjugate Jacobians. Take $c$ such that the actual joint monodromy on $U$ contains $p^cT_pD$. For $i\ne j$ the test submodule at $i$ is
$$
 H_{ij}=q_i\big(p^c T_p((\ker q_j)^0)\big).
$$
The order of these choices matters. This note gives examples over $\overline{\mathbb Q}$, with tower primes satisfying [the restrictions in §5](../manuscript/splitglobal.tex#L22-L40) when the excluded set is $\{2\}$. They isolate failures of possible simplifications. They are compatible with the manuscript's conclusions.

## 1. The normalization can lose all monodromy at a specified level

Use a curve with two indexed copies, for example §3 below. Fix any $m\ge1$. The geometric cover
$$
 C_m\times C_m\to X\times X
$$
has group $G=J_X[p^m]^2$. On the product upstairs choose a general divisor $W$ from the external product of two very ample bundles. It is smooth since in the resulting embedding hyperplanes containing the tangent plane at some point form a proper closed subset by the incidence dimension bound. It is connected. Indeed for the inverse bundle, $H^0$ and $H^1$ vanish by [Künneth over a field](https://stacks.math.columbia.edu/tag/0BEC) since both inverse factors have negative degree. The divisor sequence gives $H^0(\mathcal O_W)=\overline{\mathbb Q}$. Therefore $W$ is irreducible. This connectedness proof also applies after pulling back to any higher product of the two towers.

Take $W$ with trivial stabilizer in $G$. A translation failing to preserve the line bundle cannot fix any such divisor. For a nonidentity translation preserving it, the fixed divisors form a proper closed subset of the linear system, since a hyperplane can contain one point and omit its translate. There are finitely many conditions.

Let $V$ be the image. Both projections are dominant by ampleness. Any two different translates of $W$ meet in a nonempty finite set, since their intersection number is positive and they share no component. Hence $W\to V$ is generically one-to-one and finite, giving the normalization. The intersections identify distinct points because the action is free. Thus $V$ is singular and cannot be a graph. Its inverse image is the connected reducible union of all translates. The monodromy over $V$ at level $m$ is all of $G$. Over $W$ the same torsor has a section and splits completely. Its monodromy is zero.

At level $m+r$ the preimage of $W$ under the higher product cover of the level-$m$ product is connected by the same divisor computation. Thus the joint image over the normalization is exactly $p^m(T_pJ_X)^2$ in the inverse limit. In particular $D=J_X^2$ but $c\ge m$ is necessary. The [possibility of a zero selected factor at small levels](../manuscript/splitglobal.tex#L46-L55) is useful here.

For the general singular locus in the paper, the finite étale preimage is reduced and each component dominates, by flatness and going down. Take the dense smooth open on which the resolution is an isomorphism. Each generic component gives a connected component over this open and extends to a component over the resolution, since the latter pullback is regular, finite étale and all its components dominate. Its proper image is precisely the closure of the corresponding generic component downstairs. This supplies the smooth component needed for the differential argument without assuming that connected and irreducible components coincide over $V$.

## 2. Primitive characters alone need not generate the product

Set $K=\mathbb Q(\sqrt2)$, $a=\sqrt2$ and $f(x)=x(x-1)(x-2)(x-3)(x-5)$. Take smooth completions of
$$
 Z:\ y^2=f(x),\qquad X_\pm:\ y^2=f(t^2\pm a).
$$
The conjugate genus-four curves have rational points at infinity. Both map by degree two to the genus-two $Z$, by $r_\pm(t,y)=(t^2\pm a,y)$. The two quadratic extensions ramify over the disjoint, nonempty pairs of points at $x=a,-a$. At infinity $x$ has a pole of order two. Thus $V=X_+\times_Z X_-$ is smooth and irreducible and dominates both factors.

The curves are not even geometrically isomorphic. At the place over $7$ with $a\equiv3$, two branch points of $X_+$, namely $\pm\sqrt{3-a}$, coalesce on reduction. All other branch points are units with distinct reductions. For $X_-$ all ten reductions are distinct since $4$ is not a root of $f$ modulo seven. Take the coalescing pair first and any two of the other branches in
$$
 \frac{(z_1-z_2)(z_3-z_4)}{(z_1-z_3)(z_2-z_4)}.
$$
This has positive valuation, whereas all ordered branch cross ratios for $X_-$ are units. An isomorphism would identify the branch sets by a projectivity, since the canonical system of each curve factors through its hyperelliptic map followed by a rational normal embedding. This contradicts preservation of cross ratios.

Point the tower at the infinity with $y/t^5=1$. The prime $17$ splits with $a$ reducing to $6$ or $11$. Both reductions are smooth. Counting the affine fibres of $y^2=f(t^2+a)$ gives the following data.

| $a$ | One point | Two points | Total with both infinities | Trace |
|---|---|---|---|---|
| $6$ | $4,8,9,13$ | $6,11$ | $10$ | $8$ |
| $11$ | $3,5,12,14$ | $1,7,10,16$ | $14$ | $4$ |

Both traces are nonzero modulo $17$. At level $n$ the norm on the division coordinate gives a map $R_\pm:C_{\pm,n}\to C_{Z,n}$ based at infinity. The deck maps are onto since $r_{\pm,*}r_\pm^*=[2]$. On each irreducible lift of $V$, the two maps to $C_{Z,n}$ differ by one constant translation, since their projections agree on $Z$ and the deck group is finite constant.

Take any $\chi$ of order $17^n$ on the deck group of $C_{Z,n}$. Its eigenspace of regular differentials is nonzero. Indeed the character line bundle on $Z$ is torsion of degree zero and nontrivial, since a trivial summand would give a nonconstant regular function on the connected proper cover. Riemann–Roch for its product with the canonical bundle gives dimension $g_Z-1=1$. Pull back a nonzero such form by $R_\pm$. The two nonzero pullbacks have primitive characters and on the lift of $V$ are proportional by the character of the constant translation. This gives a nonzero kernel on the invariant forms of the product of the primitive-only factors, hence the differences fail to generate it. Passage through the normalized Abel maps only introduces nonzero integer scalars.

The actual test eliminates this relation. On $D$ one has $r_{+,*}q_+=r_{-,*}q_-$ by taking differences on $V$. Each displayed character is therefore trivial on the corresponding $H_{ij}$.

## 3. No single finite list separates supports for arbitrary loci

Keep $K$ and use two copies of the genus-two curve $X:y^2=x^6+1$ from $\mathbb Q$, pointed at infinity. The split prime $7$ gives $16$ points and trace $-8$. Let $E:v^2=u^3+1$ and take
$$
 R=(x^2,y),\qquad S=(x^{-2},y/x^3),\qquad r_t=R+[t]S .
$$
The first two maps have degree two. Their cross terms $R_*S^*$ and $S_*R^*$ vanish because $x\mapsto-x$ fixes $R$ and negates $S$. Thus $(R_*,S_*)$ gives an isomorphism on $7$-adic Tate modules, with inverse the sum of the pullbacks divided by two. In these coordinates $r_{t,*}$ is $(1,t)$, and $r_{t,*}r_t^*=[2(1+t^2)]$ gives its degree.

Fix any finite list of nonzero closed test submodules at both coordinates. A nonzero submodule is killed by at most one slope $(1,t)$ because the kernels for distinct slopes intersect trivially. Choose distinct positive $t,u$ avoiding all forbidden slopes. Take an irreducible component of $r_t(P)=r_u(Q)$ as $V$. It dominates both curves by finiteness and flatness and cannot be an isomorphism graph since the degrees differ.

A primitive $\mathbb Z_7$-linear functional on $T_7E$ can be chosen nonzero on each of the finitely many projected submodules by avoiding finitely many proper rational linear subspaces and scaling. Compose with both slopes. Modulo $7^n$ the resulting characters are primitive and meet all the proposed tests for every sufficiently large $n$. Yet their restrictions to the joint monodromy agree, by the equation on $V$. Each occurs on the individual cover by the same Riemann–Roch calculation. This disproves disjointness of supports for a list independent of $V$. It does not give the stronger failure in §2, since on the elliptic common base the analogous eigenspaces have dimension zero.

## 4. The quantifiers used in the proof

For a fixed $V$, [Lemma 7.1](../manuscript/layerfinite.tex#L25-L38) ensures $H_{ij}\ne0$. Its homomorphisms are defined over number fields, so the required Galois orbits are finite. A character retained at $i$ is nontrivial on the image of an element of the joint monodromy which is zero at $j$. This separates the two supports. Collisions **within** a coordinate are harmless, since the pullbacks on global regular forms from that single curve are already injective by dominance in characteristic zero. Here linear independence is over the constants, even if the component itself is a curve. This proves the joint injectivity used for [generation by differences](Proof-LogToPoint.md#31-does-one-deck-convention-work-over-every-conjugate).

The [finite-level argument](../manuscript/layerfinite.tex#L220-L281) first chooses the character list at one locus, then its level. Later loci may use different lists. Strict drops of dimension and finite branching give a finite tree for that tower. Norm descends from larger levels on the **full Jacobians** before projection. Norm from a higher primitive factor itself to the lower Jacobian is zero by the intervening deck kernel. Each finite tree of tests applies on the open set of splittings with its specified finite reduction. Only then does compactness yield a common cutoff. Pointwise growth of locally constant functions on a compact space alone is insufficient. On binary sequences, the function which is zero if the first one occurs at position $n$ and $n$ otherwise tends to infinity pointwise while its minimum is always zero.
