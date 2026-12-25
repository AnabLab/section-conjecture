# Part I blueprint (§§2–9): owner oai-miner-claude

See the [mathematical checks](ProofChecks.md) for proofs of intermediate steps and their hypotheses.

Numbers follow `build/traced.aux`. This file lists the dependency structure, what each result needs, and its Lean status.

Lean status legend:
- **stmt**: stated in Lean, proof `sorry`.
- **done**: proved.
- **blocked(X)**: needs foundation X first.

## Top level

| Result | Uses | Lean |
|---|---|---|
| Thm 1.1 `thm:main6` | Cor 9.4 with the local section theorem | `section_conjecture_of_logBound` is proved from three goals in `PartI/Main.lean`: `exists_pointSection_of_isRational` (point sections exist), `pointSection_injective` (Cor 9.4, last sentence) and `exists_isRational_pointSection` (Cor 9.4 with the local section theorem) |
| Cor 9.4 `cor:full` | Prop 9.1, Lemma 9.3, local section theorem (`OpenAIInputs.pAdicSection`), compactness | Surjectivity reduced to [two arithmetic assertions](#surjectivity-in-corollary-94) in `PartI/Main.lean`. The compactness argument is proved. |
| Prop 9.1 `prop:pairtest` | Criterion 6.1, `T_ℓШ = 0` (`SAV.main`), Kummer theory | [Simultaneous descent and logarithms](#tests-for-a-full-section) proved for locally Kummer towers. Application to the geometric covers remains open. |
| Lemma 9.3 `lem:fibre` | Lemma 8.1 for one curve | [Simultaneous choice of a sheet](#one-sheet-for-all-odd-places) reduced to the [Tate comparison for the pointed cover](#restriction-of-the-sheet-classes) |
| Criterion 6.1 `crit:sc` | Thm 7.5, Lemmas 8.1 and 8.2, induction on `[K:ℚ]` | blocked(abelian varieties, log tests) |
| Lemma 8.2 `lem:graph` | Lemma 8.1, descent of curves, sections and marks | blocked |
| Lemma 8.1 `lem:avoid` | Bogomolov homotheties, Sah's lemma, Chebotarev | `PartI/Avoid.lean` proves Sah's lemma and finite avoidance. `PartI/Restriction.lean` proves nonvanishing on the common kernel and the infinite-index conclusion from the Tate actions. |
| Thm 7.5 `thm:cutoff` | Props 7.2 and 7.4, Noetherian induction, twist compactness | topological skeleton **done** (`PartI/Cutoff.lean`: `noetherian_cutoff_of_forall_ge`, `compact_cutoff`). Geometric step (pull back to `𝒴_b`, push down) and the twist parametrization still open. No issue found |
| Prop 7.4 `prop:omit` | (L) (`LogBound`, oai-miner), Lemma 7.3 | **proved** over ℚ̄ (`prop_omit`, `PartI/Omit.lean`), standard axioms only, from `LogBound` and `RelativeAbelianZP` as hypotheses. Remaining for the draft's form: relating `δ_p(B/ℚ)` to `LogRankLE` (item 5 below) |
| Lemma 7.3 `lem:zpopen` | abelian Zilber–Pink non-density (`OpenAIInputs.abelianZP`), oai-miner's `cyclicSubvariety` and `cyclic_inDivisionHull` | **done** (`PartI/ZPOpen.lean`: `lem_zpopen`). Standard axioms only, given the input. `V° = V ∖ closure(Z)` directly, without maximal atypical subvarieties |
| Prop 7.2 `prop:generate` | Thm 5.1, Lemma 7.1 | blocked |
| Lemma 7.1 `lem:separate` | genus ≥ 2, Riemann–Hurwitz | Riemann–Hurwitz step proved for function fields: `finrank_eq_one_of_genus_le` (`Curves/Hurwitz.lean`, from weil-curves' Hurwitz formula ported to `Ported/WeilCurves/`), numerically `eq_one_of_hurwitz` (`PartI/Separate.lean`). Rest blocked(Albanese) |
| Thm 5.1 `thm:metrotower` | Lemmas 5.2–5.4, Prop 4.4, Thm 4.3, Poitou–Tate | blocked(p-adic Lie groups, Galois cohomology) |

## Injectivity in Corollary 9.4

The last sentence of [Corollary 9.4](../manuscript/genapp.tex) uses the
Abel map and Kummer theory. In `PartI/PointKummer.lean`,
`PointKummer.exists_abel_map` reduces the geometric input to two results.
The [smooth model theorem](https://stacks.math.columbia.edu/tag/0BXX)
in `Standard/CurveModel.lean` supplies a smooth proper curve $X$ with
generic point $\eta\colon\operatorname{Spec} F\to X$.

`PointKummer.exists_jacobian_comparison` transports divisors between
the function field and the model. `PointKummer.exists_place_comparison`
identifies places with prime divisors of $X$. Flatness lifts generalizations,
so $\eta$ lands at the generic point. The induced map
$\operatorname{Spec} F\to\operatorname{Spec} K(X)$ is a faithfully flat
monomorphism, hence an isomorphism. Along the inverse field map,
`Place.tauCetiEquiv` transports each additive order to a normalized
valuation in TauCeti's convention. The reduction map on integral elements
has kernel the elements of positive order together with zero, so the
residue degree is unchanged.

Smoothness makes the local rings at prime divisors discrete valuation
rings. `SmoothProjCurve.exists_model_places` uses TauCeti's
`CodimensionOnePoint.equivPlace` for the proper curve and its formulas
for orders and residue degrees. The local ring at the corresponding point
is isomorphic to the valuation ring. Its local spectrum and the valuative
lift give the same map to $X$ by separatedness, since they agree on the
generic point. Thus evaluation at a rational place gives precisely this
point as the centre.

The second input is the classical theorem in `Standard/Jacobian.lean`
([Milne, *Jacobian Varieties*, §§1–2](https://www.jmilne.org/math/xnotes/JVs.pdf)).
With rational base point $q$, the Jacobian represents degree-zero classes
and the Abel morphism sends $p$ to $[p]-[q]$. This follows from the
diagonal on $X\times X$ after subtracting the two fibres at $q$.
Reindexing divisors preserves their weighted degree. The field isomorphism
transports witnesses for principality in both directions, so the class
map has precisely the required kernel. The resulting isomorphism
$\operatorname{Pic}^0(F/K)\simeq J(K)$ sends $[P]-[Q]$ to the Abel image
of the centre of $P$ when $q$ is the centre of $Q$.

Lean constructs the centre of each rational place $P$ by extending
$\eta$ over its valuation ring and evaluating at the residue map to $K$.
An affine chart around the Abel image of this centre contains the image
of the entire local spectrum. Its coordinates therefore give the
congruences in `PointKummer.Specializes` for the generic image
$a\in J(F)$. The quotient map to divisor classes gives surjectivity
and identifies the kernel with principal divisors.

Choose $b\in J(\Omega)$ with $Nb=a$. For $\sigma\in\mathrm{Gal}(\Omega/F)$,
the difference $\sigma b-b$ is $N$-torsion, hence comes from
$J(\overline K)$ by `SAV.PowAPI.desc`. Properness gives a unique lift of
$b$ over each valuation ring $W$. Reduction kills the difference for
inertia at $W$ and is injective on constants. Thus inertia fixes every
division point of $a$. The stabilizer of $b$ is closed by the Krull
topology on its chart coordinates, so the action on the fibre factors
through $\pi_1$.

For a section common to $P,Q$, the lifts of each $s(g)$ in the two
decomposition groups therefore give the same constant difference.
It cancels on subtraction, so the difference of the two reductions of
$b$ descends to $J(K)$. Multiplication by $N$ gives the class of $P-Q$.
This is the divisibility needed by `pointSection_injective`.

## Surjectivity in Corollary 9.4

Write $G=G_K$, $\Pi=\pi_1(X)$, $\Delta=\ker(\Pi\to G)$ and let $s$ be the given section.
The following argument for the two open assertions uses [§9 of the draft](../manuscript/genapp.tex).
The comparisons with the function-field definitions in Lean are part of the work still to do.

### Diagonal local marks

For `exists_isRational_locallyConjugateAtOddPlaces`, take the smooth projective model of $F/K$.
Its closed points give the normalized places, and Riemann–Roch identifies its genus with
the divisor-space definition. Normalization identifies finite étale covers with extensions
unramified at all these places, giving the quotient by inertia used in `Pi1`.
For a rational point, specialization at a prolongation of its place identifies the geometric
generic fibre of each cover with the fibre at the point. The stabilizer acts through the
residue field, so its image is the point section for this choice of path.

### Tests for a full section

For each finite place $v$ choose a prolongation $V$ to $\bar K$.
The comparison at $v$ identifies $G_{K_v}$ with $D_V$ and
$\pi_1(X_{K_v})$ with $\Pi\times_G G_{K_v}$, compatibly with points
and covers. Constructing these comparisons is part of the geometry
still required. Given such maps, `GaloisSection.hasLocalMarks` lifts
$s$ through the local group. First lift an element of $G_{K_v}$, then
correct the image of the lift by a geometric element. Injectivity gives
multiplicativity and compactness gives continuity. Applying
`OpenAIInputs.pAdicSection` gives the mark. We can also do this above
$2$ since the given local section theorem holds there.

For the full section in Corollary 9.4, the lift in Proposition 9.1 is
particularly simple. On any open subgroup $H$ containing the image of
$s$, use $s$ itself with codomain restricted to $H$. In particular this
works for the subgroups of the tower in §5. The change of algebraic
closure from `SAV.GK` to `GK` is made explicit in `PassesPointedLogTests`.

* In `PartI/Selmer.lean`, pull a compatible family of continuous
  $J[\ell^n]$-valued cocycles on $H$ back along this lift. Suppose that
  at every place the restrictions are Kummer classes of $y_v\in J(K_v)$.
  Their images $w_n$ in $H^1(K,J)$ lie in $\operatorname{Sha}(J/K)$, satisfy
  $\ell w_{n+1}=w_n$, and start at $w_0=0$. By `SAV.main` the range is
  finite. Multiplication by $\ell$ maps this range onto itself and is
  therefore injective there. Induction gives $w_n=0$. Kummer exactness
  gives a single $P_n\in J(K)$ with $y_v-P_n\in\ell^n J(K_v)$ for
  **every** $v$.
* In `PartI/LogTest.lean`, let $L$ be a bounded additive map from the
  product of local groups to a finite-dimensional $\mathbf Q_\ell$-space.
  Then $L(y)-L(P_n)=\ell^n L(Q_n)$ for some tuple $Q_n$, and the right
  side tends to zero. The span of the diagonal images is closed, so
  $L(y)$ lies in it. Taking all logarithm coordinates above $\ell$ in
  one map gives a common list of coefficients, as (6.1) requires.

### Remaining application of Criterion 6.1

`exists_diagonal_of_pointedLogTests` uses a continuous representative
$f:G\to\Pi$ of a section modulo the closed derived subgroup $\Delta'$.
It takes one to one and respects involutions. The local point condition
and the simultaneous logarithm test are hypotheses. In the application
$f=s$ and the preceding arguments supply both.

For the first test of §6, take the local marks using the actual
comparisons. They agree with the abelian section. Use its pro-$p$
projection to choose the tower $C_n$. The open subgroup of each
pointed cover contains $f(G)$ and $\Delta'$. At a finite place the
point section given by the local condition therefore fixes the
distinguished sheet, giving compatible rational lifts of the mark.
The tower of lifts is unique since $(T_p J_X)^{G_{K_v}}=0$.

For the second test take $b_n:C_n\to J_n$ of §6. A compatible choice
of division points above the image of the geometric base point gives
the cocycles on the group of $C_n$. The division maps are étale.
Specialize along the paths of the lifted marks to get the local
Kummer representatives of $b_n(x_{n,v})$ at every finite place.
At an infinite place the group has order at most two. Its lift by
$f$ is a homomorphism by the conditions at one and at involutions.
For odd $\ell$ the restricted cocycle is a coboundary in the torsion
module, by averaging, so take $y_v=0$ there. This gives the hypotheses
of `PassesLogTest`. At a completely split testing prime the logarithms
in coordinates are bounded on the compact local groups. Their joint
image therefore satisfies (6.1). Applying Criterion 6.1 under (L) and
relative abelian Zilber–Pink gives a rational point with these marks.

For any section $t$ of this point, changing the local path gives a single $b\in\Delta$
with $b t(g)b^{-1}=s(g)$ for **all** $g$ in the decomposition group at $V$.
At $\gamma V$ use $s(\gamma)b t(\gamma)^{-1}$, which lies in $\Delta$.
This accounts for every prolongation without requiring the same $b$ at different places.

### A fixed sheet on one cover

For `exists_fixedSheet_of_locallyConjugateAtOddPlaces`, fix an open normal $U$ of $\Pi$.
Put $D=U\cap\Delta$ and $H=D s(G)$. Normality of $D$ in $\Pi$ suffices here.
The subgroup $H$ is compact and has finite index $[\Delta:D]$, so it is open.
The pointed cover is geometrically connected since $\Delta$ acts transitively on $\Pi/H$.
Its genus is at least two by Hurwitz.

Identify the fibre over the rational point with left cosets using the path for $t$.
The local conjugator $b$ makes $b^{-1}H$ a fixed sheet since $b t(g)b^{-1}=s(g)\in H$.
Moving the path by $b$ and lifting it to the cover identifies the section of this local
lift with the restriction of $s$ in $H$. This persists on geometric abelianization.
Lemma 9.3 now gives a rational lift. Its sheet has the form $a^{-1}H$ for $a\in\Delta$,
so $a t(g)a^{-1}\in H$ for every $g\in G$.

### One sheet for all odd places

In `exists_forall_conj_mem_closure_commutator`, write $D'$ for the closed
derived subgroup of $D$. Choose representatives $a$ for $\Delta/D$ using
the finite quotient $\Pi/U$. Changing $a$ by left multiplication by an
element of $D$ only changes the conjugator $d$. Keep the representatives
whose tests hold at least once. Their tests still cover the odd places.

For each retained $a$ consider the set of **individual** $g\in G$ such that
$$
s(g)\big(d a t(g) a^{-1} d^{-1}\big)^{-1}\in D'
\quad\text{for some }d\in D.
$$
This set is closed by compactness of $D$. The finite union contains
$G'\cap D_V$ for every odd place $V$. The union of the $D_V$ is dense by
`dense_odd_decomposition`. Indeed, after identifying $\bar K$ with the
algebraic numbers in $\mathbf C$, apply `FrobeniusDensity.assembled`
away from $2$. Each Frobenius stabilizes the valuation ring pulled back
along its $p$-adic embedding. Since $G'$ is open, the closed union contains
all of $G'$.

Suppose each retained test fails somewhere. The restriction argument
of Lemma 8.1 gives a common subgroup $B\le G'$ on which each individual
test implies membership in a subgroup of infinite index in $B$.
These subgroups would cover $B$, contradicting B. H. Neumann's lemma
(`PartI.exists_forall_notMem_of_not_finiteIndex`).

### Restriction of the sheet classes

The geometric input to `exists_infiniteIndex_subgroups_of_sheetTests`
concerns just the pointed cover, independently of the list of sheets.
Use the cover with group $D\,s(G_K)$, where $D=\Delta\cap U$.
It is finite étale and geometrically connected since the group maps
onto $G_K$. Its geometric abelianization $D/D'$ is the product of
the Tate modules of its Jacobian $J$. Projection followed by inclusion
in the rational Tate space gives continuous maps $\tau_\ell$ on $D$
with common kernel $D'$. Conjugation by $s$ induces the Galois action
$\rho_\ell$ on these spaces. One basis at each prime suffices for
every sheet. This is the comparison still to be formalized.

The two required properties of the action come from the following facts.

* Bogomolov's theorem (`ci.logarithm.scalar`) gives a scalar
  $1+\ell^b$. A positive power lies in the image of $G'$ and still
  differs from one.
* For an odd place $V$ the local subgroup $D_V\cap G'$ corresponds to
  a finite extension of the completion. A fixed vector can be scaled into
  the Tate module, giving a compatible tower of rational torsion points
  over this local field. Its torsion subgroup is finite, so every level
  of the tower is zero.

The remaining argument is in `PartI/Restriction.lean`. Put
$u(g)=a\,t(g)\,a^{-1}$. The defect $u(g)s(g)^{-1}$ belongs to $D$,
so $z_\ell(g)=\tau_\ell(u(g)s(g)^{-1})$ is a continuous cocycle.
The test with conjugator $d$ at $g$ means that for every prime
$$
z_\ell(g)=\rho_\ell(g)\tau_\ell(d)-\tau_\ell(d).
$$
Fix $d$ from a place where the test passes. At a place where it fails,
this very $d$ fails for some $g$ and some $\ell$. If $z_\ell$ were
the coboundary of $v$, then $v-\tau_\ell(d)$ would be fixed at the
first place. Hence $v=\tau_\ell(d)$, contradicting failure at $g$.
Thus this component is nonzero in rational cohomology.

On the kernel of $\rho_\ell$ this cocycle is a nonzero homomorphism.
Otherwise it descends to the image, where Sah's lemma and the scalar
force it to be a coboundary. Intersect the kernels at the finitely
many chosen primes. To see that nonvanishing persists when adding a
prime $q\ne\ell$, choose a small open normal subgroup on which
$\|1+\rho_q(x)+\cdots+\rho_q(x)^{q-1}\|<1$ by continuity at one.
Take a positive power of a witness in the previous intersection to
enter this subgroup. The value of $z_\ell$ is still nonzero.
Among elements of this compact intersection with that same positive
norm of $z_\ell$, minimize $\|\rho_q(x)-1\|$. Taking a $q$th power
preserves the first norm and strictly decreases the second unless
$\rho_q(x)=1$. This gives the required witness. On the final subgroup
$B$ the homomorphism has infinite image and vanishes on every element
passing the individual test.

### The formalized deduction

Projecting to $G$ shows that $a t(g)a^{-1}\in D s(g)$. For each $U$ the set of
geometric conjugators giving agreement modulo $U$ is closed. Intersecting finitely many
open normal subgroups gives a common solution for their conditions. Compactness gives
one conjugator for every $U$, and finite quotients separate points. Lifting that conjugator
to $\operatorname{Gal}(\Omega/F)$ and translating the valuation subring witnessing
`IsPointSection` for $t$ gives the witness for $s$.

### The two local point tests

`PartI/Main.lean` reduces the tests in Lemma 9.3 and Corollary 9.4
to two shared inputs. Write $A'$ for the closure of the commutator subgroup
of $A$. For the pointed cover above, take $B=D_V\cap G'$ with $G'$ any
open subgroup of $G$. As an open subgroup of $D_V$, it corresponds to a
finite extension $k/K_v$.

* `exists_local_cover` asks for the local curve and its sections.
  Base change the cover to $k$. Hurwitz gives genus at least two.
  Geometric base change and the fundamental exact sequences identify
  the arithmetic fundamental group with $H\times_G G_k$. Its projection
  to $H$ is injective since $G_k\simeq B$ and takes the geometric
  kernel $E$ onto $D$. The section $s$ lifts by pairing $s|_B$ with
  the identity of $G_k$. A fixed sheet $a^{-1}H$ gives a $k$-point,
  and lifting the path changed by $a$ gives a section projecting to
  $a t a^{-1}$ on $B$. Equal points have the same sheet.
* `eq_of_local_pointSections_conj_mod_commutator` proves the injectivity
  of the local Abel test. The argument below works at all finite levels,
  including levels divisible by the residue characteristic.

Lean proves the transfer between the two inputs. The local group is
compact and the global group Hausdorff, so the continuous injection
maps $E'$ onto $D'$. A conjugator in $D$ lifts to $E$, and injectivity
reflects the test. On the identity cover take $G'=G$ and use the local
section theorem for the lift of $s$. Equality with the point for $t$
gives geometric conjugacy in characteristic zero. Projecting the
conjugator works on all of $D_V$. On a general cover the inverse of the
test in Lemma 9.3 compares the lifts for $a,b$ in that order. Equality
of their points yields $ba^{-1}\in H$.

### Injectivity of the local Abel test

First change the path of one point section by the given geometric
conjugator. The resulting sections agree modulo $E'$. On the fibre of
multiplication by $n$ above the generic Abel image, geometric lifts act
by translations by constant torsion points. They fix the constants,
so their commutators fix the fibre pointwise. Inertia acts trivially,
and the stabilizers are closed. Thus agreement modulo $E'$ suffices in
the two reductions of `PartI/PointKummer.lean`. The common translation
cancels, so the difference of the Abel images belongs to every $nJ(k)$.
This uses the same smooth model and Jacobian comparisons as the global
argument, now over a field of characteristic zero.

To see that the difference vanishes, fix an affine chart at zero and
finitely many generators of its coordinate ring. For sufficiently small
$r>0$, the points whose coordinates differ from those of zero by at most
$r$ are closed under addition. The quadratic error in the local law is
at most $Kr^2\le r$, so the ultrametric inequality gives the claim.
Intersect this set with its negative to obtain a subgroup. It has finite
index by compactness. Indeed, any sequence of representatives contains
two terms whose differences in both orders are this small. A point
divisible by the index lies in this subgroup. Letting $r$ tend to zero
forces every generator to have its value at zero.

The kernel of the class map now gives a principal difference of places.
If the places were distinct, the corresponding function would have a
single simple rational pole. Its first $m+1$ powers starting at $1$ are
independent in the space of functions with pole order at most $m$ there.
For large $m$, Riemann's theorem gives dimension $m+1-g$, forcing $g=0$.
`Curves/GenusComparison.lean` identifies the two genus definitions by
transporting both degrees and Riemann–Roch spaces along the place equivalence.

## Infrastructure-free cores (formalize now)

These are self-contained algebra. Each is a genuine step of the draft, so proving it in Lean checks that step.

1. **Lemma 4.2 `lem:splitcount`, orbit count.** **done** (`PartI/OrbitCount.lean`, `PartI/AffineOrbits.lean`: `card_orbits_affine_le`, `card_orbits_le_of_pow`). Standard axioms only. Our fixed-point bound is `p^{f(j+v)}`, obtained via an adjugate, where the draft has `p^{fj + v_p(det)}`; the difference is a factor independent of `m`, which is all the draft needs. `SplitLocal.splitcount` is proved from it (`PartI/SplitNormLemmas.lean`, with `PartI/AffineOrbitsPadic.lean` for the reduction of `1 + pE` modulo `p^m`). Still open: the torsor structure of the lifts with its affine Galois action (`lifts_torsor`) and the Frobenius element acting as `1 + pE`, `det E ≠ 0` (`exists_frobenius_one_add_mul`).
   - Setup: an affine map `F(x) = Dx + a` on `(ℤ/p^m)^f`, with `D ≡ 1 (mod p)` and `det(D − 1) ≠ 0` over `ℤ_p`.
   - Claim: the number of orbits is at most `(m+1)·p^{(f−1)m + v_p(det(D−1))}`.
   - Steps: (a) `F^{p^j}(x) − x = (Σ_{l<p^j} D^l)((D−1)x + a)`, where the sum is `p^j` times a unit; (b) every orbit has length dividing `p^m`; (c) at most `p^{fj+v}` points are fixed by `F^{p^j}`.
2. **Prop 4.4 `prop:splitrank`, the finite-level core.** Counting step **done** (`PartI/SplitRank.lean`). Standard axioms only.
   - `leadingForm_ne_zero`: `P^{(n)} = Σ_j Z_j^{q} P_j ≠ 0` when some `P_j ≠ 0` and all exponents of the `P_j` are `≤ s < q`. This is the draft's "its summands have disjoint supports". `exponent_le_of_isHomogeneous` covers the draft's homogeneous `P_j`.
   - `linearIndependent_mul_monomial`, `prod_le_finrank_map_span`: for `P ≠ 0`, if every monomial of `P` plus every exponent vector in a box stays below the truncation orders, then the products `P·X^μ` are independent modulo `(X_i^{t_i})`.
   - `finite_quotient_truncIdeal`: the truncated ring is finite dimensional.
   - `pow_le_finrank_leadingImage`: with `p ≥ 3`, `b < n`, `2s < p^b`, `q = p^{n−1}`, `N = p^n` and `Y`-truncations `t_i > 2s` with `p^b ≤ 2t_i` (true for `φ(p^b)` and `p^b`), `p^{cb+fn} ≤ 4^c·3^f·dim \overline{P^{(n)}R}`. The constant is independent of `b, n`.
   - No issue found. The draft's inequality `q_n + s + p^n/3 < p^n` needs `p ≥ 3`; the draft has `p > 2g` (splitlocal.tex l.7).
   - Invariant-ring step **done** (`PartI/Invariants.lean`, for variables indexed by any finite type, `d` its cardinality):
     - `linearFormsPoly_coeff_mem`, `exists_monic_glInvariantsPow`: `∏_{v∈𝔽_p^d}(t + vᵗX)` has `GL_d(𝔽_p)`-invariant coefficients and kills each `X_i`. Its `p^l`-th power is monic of degree `p^{d+l}` over `B^{p^l}`.
     - `exists_sum_glInvariantsPow`: `R` is spanned over `B^{p^l}` by the monomials with exponents `< p^{d+l}`.
     - `finrank_image_le_glInvariantsPow`: `dim \overline{PR} ≤ m_0 · dim \overline{P B^{p^l}}` with `m_0 = p^{d(d+l)}`, for any truncation.
   - Leading-term identity **done** (`PartI/LeadingTerm.lean`): in characteristic `p`, `∏_j (1+z_j)^{p^m a_j} − 1 − Σ_j a_j z_j^{p^m} ∈ (z_j^{p^m})^2`. A variable with `z^{p^m} = 0` contributes `1`.
   - Detection step **done** (`PartI/Detection.lean`): after `X_u ↦ X^{P^u}`, the colex-least exponent vector `ν` of a nonzero series has no partner of equal weight once `P > Σν_u` (`exists_unique_substWeight`). So the substituted series is nonzero for `P = p^m`, `m ≫ 0` (`eventually_sum_substFiber_ne_zero`). This matches the draft's "an increase of one costs more than all lower positions".
   - Group-ring model **done** (`PartI/SplitRankStatement.lean`, `PartI/SplitRankAlgebra.lean`: `splitRank`). Standard axioms only.
     - `monPoly`, `Phi_rho_input_eq`: the identification `δ_y ↦ (1+X)^y` with truncation, and the output on an input.
     - `exists_weightedPush_ne_zero`, `exists_weightedPush_witness`: the weighted measure and its pushforward under `(a, h) ↦ a + hx` are nonzero. This uses bounded digits and a colex minimum over all levels (`sum_pow_mul_lt_of_colex`), not `exists_unique_substWeight`.
     - `monPoly_pow_pred_nsmul_mem_fil`, `outputPoly_sub_mem_fil`: forcing exact order and the leading term of the output, from `prod_one_add_pow_sub_mem`.
     - `finrank_leading_le`: the first inequality, from `finrank_image_le_glInvariantsPow` and `image_glInvariantsPow_le_leadingInvImage` (the image of `P·B^{p^l}` is spanned by the `P·Q^{p^l}` with `Q` a homogeneous invariant).
     - `linearIndependent_of_leading` (in `SplitRank`): the least-degree argument for the image of the degree filtration, from item 4.
     - The counting step uses `prod_le_finrank_map_span` with the factor `4^d`, since `pow_le_finrank_leadingImage` needs `p ≥ 3` and `splitRank` allows `p = 2`.
3. **The rank step of Lemma 5.2 `lem:approx`.** Truncated-ring core **done** (`PartI/ApproxRank.lean`). Standard axioms only.
   - `mul_not_mem_truncIdeal`: suppose `b` has a monomial of degree `≤ t`, and every monomial of `Q ≠ 0` has exponents `< N_i − t`. Then `bQ ∉ (X_i^{N_i})`. The proof takes the deg-lex least monomials of `b` and `Q`; their sum survives truncation. This is the draft's "no term of the product is lost to truncation". `b` need not be homogeneous, so the lemma covers both the initial form on `gr` and `b` itself.
   - `prod_sub_le_finrank_range_truncMul`: multiplication by `b` on `k[X]/(X_i^{N_i})` has rank at least `∏(N_i − t)`.
   - `pow_le_finrank_range_truncMul_add`: on `k[X_1..X_u]/(X_i^{p^j})`, the rank is at least `p^{ju} − u·t·p^{j(u−1)}`, which is `(1 − o(1))[P:P_j]`.
   - No issue found.
   - Still open: identifying `gr 𝔽_p[P/P_j]` with the truncated ring (uniform generators), the transfer "filtered rank ≥ graded rank", the lift from mod `p` to `ℚ_p`, and the cochain replacement and Ore-domain parts of the lemma.

4. **Least-degree independence (used by Prop 4.4 and Lemma 5.2).** **done** (`PartI/LeastDegree.lean`). Standard axioms only.
   - `linearIndependent_of_leading`: for a decreasing filtration, vectors whose leading terms are independent in each graded piece are independent. No separatedness is needed for finite families.
   - `card_le_finrank_range_of_leading`: filtered rank ≥ graded rank.
   - These cover the draft's "independent by considering the least degree in any relation" (Prop 4.4) and "first on associated graded spaces, then modulo p" (Lemma 5.2).

5. **δ_p(B/K)** (§5 opening). **Defined** (`PartI/Defect.lean`: `defect`).
   - Places are indexed by embeddings `σ : K → ℂ_p`, with oai-miner's `logSpace` in chart coordinates. This gives the same image dimension as `∏_{v|p} Lie B(K_v)`, by injectivity of `Lie B(K_v) → ∏_{σ|v} Lie B ⊗_σ ℂ_p`.
   - The log space is finite dimensional given Mordell–Weil (`finiteDimensional_defectLogSpace`).
   - **Chart independence** (`defect_eq_of_chart`, `AbelianVarieties/Local/ChangeChart.lean`). On a principal open at the origin write each new coordinate minus its value at zero as a fraction in the old chart. The numerator vanishes at zero, so its logarithm is the new logarithm times the denominator at zero. This identifies the kernels of the simultaneous maps and preserves the same tensor in the test (6.1) (`OriginChart.passes_iff_of_chart`).
   - Still open: nonnegativity (needs `dim Lie = dim B`, TauCeti `finrank_tangentSpace_eq_dim`), isogeny invariance, additivity, and `δ_p(Res_{K/ℚ} F) = δ_p(F/K)` (eq:big).

## Prop 7.4 (done 2026-12-22)

The proof was checked line by line and no issue was found. `prop_omit` is proved with standard axioms only. Its ingredients:
- linear algebra (`PartI/GenericRank.lean`): `rank_sum_smul_le` (rank cannot rise under specialization) and `trdeg_le_of_mem_span_of_le`, the count;
- logs in `Lie H` (`PartI/TangentIdeal.lean`) and the frame of `Lie H` shared by all primes (oai-miner, `Subvariety.full_log_frame`, from smoothness of reduced subgroups);
- `H × B`, the slice `{Y} × U` and its exclusion of proper torsion cosets (oai-miner, `Subvariety/Product*`, `Slice*`);
- cyclic dimension of a multiple (`PartI/CyclicDim.lean`), and rational points (`AbelianVarieties/RationalPoints.lean`);
- the coordinates of a point have transcendence degree at most the dimension of a closed set containing it (`AbelianVarieties/PointTrdeg.lean`, via TauCeti `ringKrullDim_eq_toNat_trdeg`).

The frame of `B` itself reduces logarithms to finitely many coordinates, so no derivation argument was needed.

Still open for the draft's form of Prop 7.4: relate `δ_p(B/ℚ)` (defined in `ℂ_[p]`) to `LogRankLE` (logs in `PadicAlgCl p`, as used by (L)).

## What blocks the statement of Thm 5.1

Thm 5.1 quantifies over these objects. None exists yet in our conventions:
1. **Jacobians of curve function fields, with functoriality.** We need `J_X` and `J_n = J_{C_n}` as `SAV.AbVar K`, and the action of the deck group `J_X[p^n]` on `J_n`. Candidates: OAI's `Picard`/`PicVar` (`FunctionFieldBSD/PicardSchemes`, in OAI's `AGp` convention, so a bridge is needed), or an abstract `JacobianData` structure with existence left as `sorry`.
2. **The covers `C_n`.** These are expressible Galois-theoretically with our `Pi1`. The function field of `C_n` is the fixed field of the preimage of `s_p(G_K)` in `π₁ / [Δ,Δ]Δ^{p^n}` (restricted to the pro-p part).
3. **The factors `F_n ⊂ J_n` up to isogeny.** They are cut out by character idempotents of `J_X[p^n]` in `End(J_n) ⊗ ℚ` (TauCeti has `End`), with the retained characters fixed by `ℋ`.
4. **The Tate module `T = T_p J_X`, the collection `ℋ`, and the `p`-rank `f` of the reduction at `v`.** The `p`-rank needs Néron models or reduction of curves; it could be replaced by its étale-quotient characterization `rank T_p(J[p^∞](\bar k_v)^{et})`.

## Jacobian design (decided 2026-12-22)

**Decision.** We use an abstract interface, `Foundations/Jacobian.lean`. `SmoothProjCurve K` is a smooth, proper, geometrically integral scheme of dimension one over `Spec K`. `JacobianData X` is a TauCeti `AbelianVariety K` together with, for every extension `L/K` and every `x₀ ∈ X(L)`, an Abel–Jacobi morphism `X_L → J_L` with TauCeti's `IsAlbanese` property. Existence (`exists_jacobianData`) is a `sorry`.

**Why not a bridge to OAI's `PicCore.Picard`** (`FunctionFieldBSD/PicardSchemes/RepSpec.lean`):
1. It needs a `k`-rational point `x`. Our curves over `K` need not have one, and over `K` the point is exactly what the section conjecture is about. Removing it requires Galois descent.
2. Its representing object is an `AGp` (a group law on the point functor, in OAI's `SchFT`/`Lines` conventions), with only `IsProjective` and `GeometricallyConnected`. Converting it to `SAV.AbVar` needs a `GrpObj` via Yoneda, plus geometric integrality, i.e. smoothness of Pic⁰ of a curve. OAI's statement does not provide the latter.
3. Neither OAI nor TauCeti builds a projective model from a function field. So `Curves/Places.lean`'s function fields still need a model, whichever route we take.

Characterizing `J` by Albanese properties over all extensions with points does not need a `K`-point. It also makes any later construction (OAI's Picard after descent, or a new one) easy to plug in through `IsAlbanese.uniqueUpToIso`.

**Still to add:**
- the function field of `SmoothProjCurve` and its relation to `IsCurveFunctionField`, including existence of a model;
- genus via `H⁰(Ω¹)`, or via TauCeti's `genus` of the function field;
- functoriality of `JacobianData` under finite morphisms of curves, which gives the deck-group action on `J_n`;
- the canonical class, for the normalized map `b_n`.

## Foundations needed (shared, see PLAN.md)

- **Abelian varieties** (oai-miner): local points, logarithms, Mordell–Weil ⊗ `ℚ_p`.
- **Jacobians of curves and covers** (Part I).
- **Galois cohomology:** continuous `H¹`, Kummer maps, local Tate duality, Poitou–Tate. Classical results missing from Mathlib go in `Inputs/Classical.lean`.
- **Local fundamental groups**, and their comparison with global decomposition groups (for Cor 9.4).
