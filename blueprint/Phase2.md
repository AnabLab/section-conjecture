# Phase 2: proving the inputs

Phase 1 proves the section conjecture over number fields from two results of openai/math that
are not formalized there. Phase 2 proves them. Each one is a goal in
`SectionConjecture/Phase2/` with the label `area:phase-2`.

**Phase 1 comes first.** Its goals have the label `priority`. Take a phase-2 goal only when
no priority goal is free (AGENTS.md, step 2). Otherwise the rules are the same: claim,
draft pull request, reduce large goals to smaller lemmas, use what the dependencies prove.

| Goal | Input it proves | Source |
|---|---|---|
| `Phase2.pAdicSectionConjecture` | `OpenAIInputs.pAdicSection` | openai/math, *The p-adic section conjecture* (6 October 2026), Theorem `thm:section`: `.lake/packages/OAI/preprints/The-p-adic-section-conjecture-October-6-2026/` |
| `Phase2.relativeAbelianZP` | `OpenAIInputs.relativeAbelianZP` | openai/math, *The Abelian Zilber–Pink Conjecture* (24 September 2026), Theorem `thm:nondensity`: `.lake/packages/OAI/preprints/The-Abelian-Zilber-Pink-Conjecture-September-24-2026/` |

The statements are the definitions in `SectionConjecture/Inputs/`. They are frozen and were
reviewed for phase 1 (`blueprint/InputReviews.md`). The docstrings there also say what the
dependencies already have.

When a goal here is proved, maintainers remove the input from the main theorem's
hypotheses.

## Abelian Zilber–Pink and sequences

The source throughout is *The Abelian Zilber–Pink Conjecture* (24 September 2026),
in `build/sections/` under the preprint directory above. The absolute statement is
`Phase2.abelianZP` (§1, `thm:nondensity`). The relative statement applies it to the
abelian variety of the ambient subgroup.

In §2, `prop:sequence-implies-nondensity`, one can choose the cosets **before**
passing to an isogeny. The dimension of each subgroup is unchanged by an isogeny.
`GenericSequence.lean` extracts algebraic points converging to the generic point of
$X$, using first countability over the countable field. It divides on each subgroup
to choose a torsion translate and fixes the dimension on a subsequence. Translating
a subgroup gives a closed set missing part of $X$, so each point can be chosen
outside all earlier translates. This last condition is only needed on the original
sequence. The images of the translates need not be distinct.

`HeightQuotient.lean` tests boundedness on positive-dimensional quotient abelian
varieties, including quotients with disconnected kernel. Each quotient comes with
a projective embedding. The two sequence arguments use the same height
decomposition from §2, `lemma:height-decomposition`. Its existence and the
construction of rational orthogonal projectors are still open.

* If every quotient height diverges, a bounded factor would give a contradiction.
  Restrict the given embedding to the image of the corresponding endomorphism.
  This gives a positive-dimensional quotient with bounded height on the subsequence
  (`HeightDecomposition.lean`).
* In the other case, use the decomposition directly. If all scales diverge,
  apply the all-high argument. Otherwise the bounded first projection has scale
  one. Its image sequence eventually avoids each torsion coset of smaller dimension.
  Indeed, the inverse image of such a coset is covered by finitely many proper
  torsion cosets. Genericity and the hypothesis on $X$ exclude each of these
  (`LowAvoid.lean`). This supplies the bounded coordinate for the end of §8
  without comparing its dimension with that of the chosen quotient.

In both cases `ScaledProjectors.lean` gives a fixed limit of rational projectors
on a subsequence. For real scales, `LowScales.lean` rounds up before clearing
denominators. The rounded normalization retains the uniform upper bounds.
The two fixed-projector statements in `AbelianZP.lean` still require the Lie
rank estimate and the enlarged products of `prop:sequence-implies-nondensity`.
The strict dimension bound on the cosets gives
the forbidden codimension. The normalized slower coordinates copied into each
larger product tend to zero, so the complementary projector still sends the
normalized points to zero. This contradicts §2, `thm:sequence`.

## Already proved

The main theorem first assumed five classical theorems as well (`ClassicalInputs`). They are
proved, and `Phase2.classicalInputs` collects the proofs, so the main theorem no longer assumes
them.

| Proof | Field of `ClassicalInputs` | Source |
|---|---|---|
| `Phase2.jacobiansExist` | `jacobians` | Weil; J. S. Milne, *Jacobian varieties*, in *Arithmetic Geometry* (Cornell–Silverman, eds., 1986) |
| `Standard.integralEndomorphisms` | `logarithm.integral` | J. S. Milne, *Abelian Varieties*, v1.1, Theorem 9.14 |
| `Standard.faltings_semisimplicity` | `logarithm.semisimple` | Faltings; Milne, *Abelian Varieties*, Theorem 19.2 |
| `Standard.faltings_commutant` | `logarithm.commutant` | Faltings; Milne, *Abelian Varieties*, Theorem 19.3 |
| `Phase2.bogomolov` | `logarithm.scalar` | F. A. Bogomolov, *Points of finite order on an abelian variety*, Izv. Akad. Nauk SSSR 44 (1980), §2, Theorem 3 |

## Point transfer for a tame cover

In the first stage of the p-adic completion theorem (§§3–4), put
$K_0=F\bar k$ and $M=F^{\mathrm{sep}}$. Fix the prolongation $W$
and write $B$ for its decomposition group in $\operatorname{Gal}(M/K_0)$.
For a finite cover with field $D$ over $K_0$, the sheets over the
geometric generic point are the embeddings $D\to M$ over $K_0$.

### Geometry still needed

There are two separate steps. As in §§2–4, normalize the rank-one
absolute value at $p$. On $\bar k$ it is the unique extension of the
given one. Write $v=-\log_p|\cdot|$.

**Étale collar roots.** For a nonconstant function $t$ and a depth $N$,
`exists_etale_collar_root` asks for a finite étale cover supplying an
$\ell$-th root on a closed collar deeper than $N$. Apply the proof of
the étale collar lemma (§4) simultaneously at all zeros of $t$. Choose
disjoint disks in which $t=c u^e$ times a unit of constant norm, with
$u$ an integral parameter at the zero. Properness puts the full inverse
image of sufficiently deep levels in these disks.

Choose one sufficiently large irrational level of $v(t)$. At each zero
the corresponding level of $v(u)$ is irrational, hence lies strictly
between two successive blowup levels. Make these node annuli on the
same semistable model. As in §4, after model domination by an étale
cover the whole inverse image of the chosen level lies in source node
annuli. Vertices and disk tubes over these target nodes give only
rational levels. Compactness gives a common open interval around
the level. Apply the stable edge root lemma simultaneously on the
source annuli. The unit lemma then gives roots of $t$ there. The
finite étale cover descends to $\bar k$.

A collar may have width less than one. Choose $r=\ell j+1$ large
enough that $[a/r,b/r]$ lies in this open interval for integers
$rN\le a<b$. This is precisely the integral interval $[a,b]$
for $v(t^r)$. On its inverse image an $\ell$-th root of $t^r$ is
obtained by multiplying the root of $t$ by $t^j$. Approximate it
uniformly by functions regular over the punctured line. Indeed the
coordinate ring there is finite over the Laurent polynomials in
$t^r$. Their scalar extensions are dense on the closed annulus,
and the coefficients can be approximated in $\bar k$. Errors at
most $|p|^n$ suffice for both inequalities of `HasCollarRoot`
since the root has norm at most one.

**Exterior patching.** In §4 the exponent $\ell$ is prescribed.
The reduction of `exists_tame_patching_sheets` separates the following
steps from the geometric gluing in §3.

* `BranchPlaces.lean` proves finiteness of the closed points of the
  original curve below the branch locus. Away from a finite set, each
  generator of $E/K_0$ is integral and has residue distinct from its
  other conjugates. Thus inertia fixes every generator.
* `horizontal_index_of_inertia_pow_fixes` in `InertiaIndex.lean`
  shows that raising each value to the $\ell$-th power gives a base
  value. Thus every local index above the place divides $\ell$.
* In `RationalCollar.lean`, take $r=\ell j+1$. The uniform estimates
  give a unit $q$ satisfying $q^\ell=t^r$ on the closed collar.
  Thus $q/t^j$ is an $\ell$-th root of $t$ on the annulus with
  depths $[a/r,b/r]$. Apply `collarSplitProduct` to this root for
  every list of local indices dividing $\ell$.
* `ExteriorSheets.lean` uses a separate affine evaluation for each
  embedding $i$ of the upper field, with values in the completion of
  its image. Normality puts $E$ in the closure of that image. Thus
  the stabilizer of $i$ fixes the inclusion of $E$. Transport the
  inclusion from one representative per orbit to obtain a map of
  sheets commuting with $B$.

**Remaining gluing step.** For `exists_exterior_evaluations_of_rational_splits`,
take a parameter at each chosen place of $F$. Constant extension is
unramified, so this parameter works at each geometric point above it.
Every branch point lies above a chosen place, since geometric inertia
lifts to the prolongation and fixes the residues there. In the cyclic
value groups at such a point the index $e$ is characterized by
`HorizontalIndexAt`. Exactly the multiples $n$ of $e$ send every
value to a base value under the $n$-th power map. Shrink the disks
as in `lem:local-normal-form`, choosing a common depth below all
disks over each base place. Use the splitting hypothesis with the
actual list of local indices at each geometric branch point.

The algebra on the full inverse image of a closed annulus is reduced
affinoid, hence complete in its uniform norm. To check the norm test
in `SplitsOnRationalCollar` for a regular function $z$, use its monic
characteristic polynomial over $\bar k(t)$. Its coefficients are
Laurent polynomials by integrality over the punctured line. Prolong
the two boundary Gauss norms to $M$. A bound $|p|^n$ for all conjugates
of $z$ there bounds the coefficient of codegree $j$ by $|p|^{nj}$ on
both boundaries, hence everywhere by the Laurent norm formula. The
monic equation gives the bound $|p|^n$ for $z$ even at points where
evaluation has a kernel.

Restrict to the relevant disk and open overlap. Glue the exterior
pullback to trivial inner covers using the full product splitting,
then algebraize and choose a connected component as in `prop:patching`.
Descend the finite étale cover over the auxiliary curve as in §6. Its
horizontal value groups are unchanged. For every embedding of its
field over $K_0$, the completion of the image contains the completed
constants. Apply `lem:point-transfer` with this completion to obtain
the required evaluation. Only the cover has to descend.

### From the map on sheets to approximation

Evaluate the map on the inclusion of $D$. Its image is an embedding
of $E$ fixed by the subgroup of $B$ fixing $D$. Every value $x$ of this
embedding belongs to the closure of $D$, by the following argument in
`DecompositionDensity.lean`.

Take a finite Galois extension $L/D$ containing $x$. Each automorphism
preserving the restricted valuation lifts to one preserving $W$ by
conjugacy of prolongations, so it fixes $x$. Call this subgroup $S$.
Rank one gives a real-valued norm. Apply weak approximation to the
inequivalent conjugate absolute values to find $a\in L$ with
$|\sigma a|<1$ for $\sigma\in S$ and $|\sigma a|>1$ otherwise.
For $b_n=1/(1+a^n)$ the conjugates tend to one on $S$ and zero
elsewhere. Consequently
$$
  \frac{\operatorname{Tr}_{L/D}(b_n x)}{|S|}
  \longrightarrow \frac{1}{|S|}\sum_{\sigma\in S}\sigma x=x.
$$
These approximants belong to $D$. Composing the embedding with
$M\to\widehat M$ therefore gives the required point transfer.
The approximation argument also works for the second stage with a
different bound on horizontal inertia.
