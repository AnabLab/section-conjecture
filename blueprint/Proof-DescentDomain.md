# Which elements are used for descent and avoidance?

These checks concern [Lemma 8.2](../manuscript/cutjoint.tex#L91-L170)
and [the finite avoidance argument](../manuscript/cutjoint.tex#L29-L86).
They specify the image after imposing the section condition, the
fields for the centralizer test, and the finite quotient that permits
deleting a common set of Dirichlet density zero.

## 1. Put the surjectivity on constants

Let $E\subset K$ be the smaller field, $F_E$ its descended function
field and $F=F_EK$ in a common algebraic closure $\Omega$. For a
transported automorphism $\rho$ over $F_E$ put
$g=\rho|_{\overline{\mathbb Q}}$. Write
$$
 G'=G_K\cap gG_K g^{-1}=G_{K\,g(K)} .
$$
This subgroup is open and can be nonnormal.

In [the description before the conjugacy lemma](../SectionConjecture/PartI/Main.lean#L5531-L5562)
consider $\sigma,\sigma'$ over $F$ with
$\sigma'=\rho\sigma\rho^{-1}$. The image statement at line 5540
holds **before** imposing the section condition on $\sigma$.
Indeed $\rho(F)=F_E\rho(K)$, so with just the field conditions
$\sigma'$ ranges over $\operatorname{Gal}(\Omega/F\rho(K))$.
With the section condition its image is the preimage of the
transported section in the geometrically abelian quotient over $G'$.
For example, take $\rho=1$ and a geometric element with nonzero
abelian class. It satisfies the field conditions but fails the
section condition over the identity.

The needed surjection is onto $G'$ **on constants**. For $r\in G'$
lift $f(g^{-1}rg)$ to an absolute element $\sigma$ over $F$.
Then $\rho\sigma\rho^{-1}$ fixes $F_E$ and $K$ and restricts to
$r$. Its class in the abelian quotient is forced by $r$ because
transport preserves the closed geometric commutator. The comparison
of the arithmetic groups under finite extension identifies the group
over $K$ with the preimage of $G_K$ in the group over $E$.
Thus conjugation transports the continuous abelian section to a
continuous abelian section on $G'$. The decomposition groups for
$K\,g(K)$ are the intersections $G'\cap D_V$ with all prolongations
included. The local comparisons therefore give the needed comparisons
on their entire domains. The local-to-global argument gives one
geometric conjugator for this $\rho$ on all of $G'$.
[The proof by transport](../SectionConjecture/PartI/DescentConj.lean#L74-L139)
uses this direction.

Take one open $H$ normal in $G_E$ and contained in $G_K$, for instance
the group of the finite common Galois field. It is contained in each
such $G'$. After the geometric correction every $g\in G_E$ has a
lift normalizing $f(H)$ in the geometrically abelian group. Here
$f$ denotes the section *in that quotient*. The normalizer is closed
as $f(H)$ is compact and the two inclusions are closed conditions.
Its geometric kernel centralizes $f(H)$ by injectivity of projection
on $f(H)$. This kernel is trivial by the Tate-module argument.
Hence the normalizer maps homeomorphically onto $G_E$. Its inverse is
the descended section, agreeing over $G_K$ because $f(G_K)$ already
normalizes $f(H)$. No compatibility of the separate corrections
as $g$ varies was assumed. See [the normalizer step](../SectionConjecture/PartI/Main.lean#L5564-L5582).

## 2. The centralizer uses finite places

At [the invocation of rational torsion](../manuscript/cutjoint.tex#L140-L167)
the local fields are nonarchimedean. Over a finite extension of
$\mathbb Q_q$, a compact abelian variety has an open torsion-free
subgroup by the formal logarithm, hence finite torsion. The same
conclusion over number fields follows by embedding into a completion.
A Tate vector fixed by a single open subgroup would give a whole
compatible tower in that one finite extension, impossible by finite
torsion. Over $\mathbb R$ the identity component of a positive-dimensional
abelian variety is a real torus with nontrivial Tate vectors.
The real places in [the logarithmic test](../manuscript/genapp.tex#L69-L85)
instead use odd coefficients. A cocycle for an involution $c$ with
values in an odd-primary module has
$z(c)=(c-1)(-z(c)/2)$, so there is no such first cohomology obstruction.

When a representative in the full group is required, the quotient
by the closed geometric commutator admits a continuous **set** lift
in the groups at issue. For a quotient $q:P\to Q$ choose decreasing
cofinal open normals $U_i$ of $P$, available by countability of the
number-field function field and of its algebraic closure. Choose
sections of $Q/q(U_i)\leftarrow P/U_i$ compatibly on the finite
sets. At a refinement, the discrepancy with the preceding representative
belongs to the image of $\ker q$ modulo $U_i$. Correct it by a lift in
$\ker q$ without changing the target. Pass to inverse limits. There
is no assertion of exact multiplicativity or preservation of order
two by this lift. [The tests](../SectionConjecture/PartI/Main.lean#L9854-L9895) use those
properties of the original full section before descending the
finite-place consequences.

## 3. The stronger deletion in the manuscript

The [cutoff criterion](../manuscript/cuttest.tex#L41-L53) allows a
common deletion of Dirichlet density zero. Topological density of
Frobenii with cofinite exclusions would not by itself suffice.
The pinned [cyclic test](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/NumberTheory/Transcendence/Arith/Prime/CyclicTests.lean#L19-L31)
and [its theorem](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/NumberTheory/Transcendence/Arith/Prime/CyclicDistribution.lean#L9-L12)
give exactly the stronger conclusion with a choice of test as follows.

By [the common-kernel argument](Proof-LogToPoint.md#5-from-finitely-many-exceptional-loci-to-diagonal-marks)
take one finite Galois $L/\mathbb Q$ containing the desired splitting
field and the finitely many data with their conjugates. Tests giving
a nonzero rational torsion point fail everywhere and can be set aside.
Choose $h\in G_L$ in the common Tate kernel at the chosen coefficient
primes with all the remaining integral cocycle values nonzero.
For each choose a finite torsion level detecting its value, increasing
levels within a conjugate family to a common level.

A cocycle together with its action is a homomorphism into a finite
semidirect product at each such level. Take the normal core in
$G_{\mathbb Q}$ of their common kernel inside $G_L$. This gives
a locally constant finite quotient $q$ recording $L$. At $q(h)$
all these actions are trivial. Conjugation by $G_L$ transports each
value by an invertible action, since the cocycle terms from the
conjugator cancel. For the other cosets the prescribed conjugate tests
give the same nonvanishing. Changing a cocycle representative adds
a coboundary, which also vanishes on a trivial-action element.

Use the predicate that $q(\sigma)$ generates a conjugate of
$\langle q(h)\rangle$. This is invariant both under conjugation and
under replacement by any generator of the same cyclic subgroup. For
a conjugate $k$ of $q(h)$ and $\gcd(a,\operatorname{ord} k)=1$,
$$
 z(k^a)=a z(k),\qquad \operatorname{ord}(z(k))\mid\operatorname{ord} k
$$
because the action on that cyclic group is trivial. Thus each nonzero
value stays nonzero. Away from the finite set ramified in the
quotient this predicate on geometric Frobenius is independent of
prolongation and of inversion. This supplies the cofinite Frobenius
equivalence in the pinned theorem. Every selected prime splits in
$L$. Local vanishing of a test would give a coboundary on that
Frobenius, impossible. If there are no cocycles to detect, use the
identity in the splitting quotient.

The natural density relative to rational primes is positive, since
the finite test contains $q(h)$. It gives the same Dirichlet density.
Indeed for $A(x)=d\pi(x)+o(\pi(x))$ integrate against $s x^{-s-1}$
for $s>1$. The bounded initial interval disappears on division by
$\sum_p p^{-s}$ as $s\downarrow1$, and the tail error is at most
any prescribed positive multiple of that denominator after increasing
the initial interval. The common deletion therefore leaves a testing
prime. Only one fixed finite splitting requirement is imposed at this
step. Requiring splitting in all fields of an infinite tower at once
would already fail for $\mathbb Q(\zeta_{2^j})$.

## 4. A different density assertion for descent

To detect an arbitrary element on an open subgroup of $G_K$, one may
intersect the dense union of odd decomposition groups with the open
subgroup. Here one uses all prolongations. There is no requirement of
complete splitting over $\mathbb Q$. For a nonnormal $K/\mathbb Q$
the decomposition groups at completely split primes would all lie
in the proper closed subgroup for the normal closure of $K$, since
every conjugate of $K$ then lies locally in $\mathbb Q_p$.
For instance $x^3-2$ modulo 5 has a linear factor and an irreducible
quadratic. A degree-one prime need not imply complete splitting.
In §3 the field in which we require splitting is Galois.

Likewise one cannot intersect a topologically dense set with an
arbitrary closed Tate kernel and claim density in that kernel.
Good Frobenii away from $\ell$ have nontrivial cyclotomic multiplier
on a positive-dimensional Jacobian and thus miss that full kernel.
One either closes the comparison loci on an open group first or
works with the finite torsion levels of §3.
