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

**Exterior patching.** `exists_tame_patching_sheets` uses one local
parameter $t$ per branch point and depths inside disjoint branch
disks avoiding the fixed analytic point. Here the common order is
prescribed. The general patching goal for §6 chooses its own orders,
which need not equal $\ell$.

* Form the compositum of the auxiliary fields. The proofs of
  `finite_compositum_fixed_by_inertia_powers` and `HasCollarRoot.mono`
  give the same inertia bound and all the roots there.
* To recover the analytic root from the estimates, use the coordinate
  ring over the punctured line with coordinate $T=t^r$. This ring is
  finite free over $\bar k[T,T^{-1}]$, a principal ideal domain.
  In a basis $e_i$, the coefficients of a regular function $f$ are
  $\operatorname{Tr}(e_i^* f)$ for the trace-dual basis of the function
  field extension. Prolong both boundary Gauss norms to $M$. The
  estimates apply also after every conjugation over $\bar k(T)$.
  For $f=q_{n+1}-q_n$ or $f=q_n^\ell-T$ this bounds the coefficients
  by $C|p|^n$ at both endpoints, where $C$ bounds the finitely many
  conjugates of the $e_i^*$ there. The Laurent norm is the maximum
  of the endpoint norms. Thus the sequence converges coefficientwise
  in the annulus algebra, with limit $q$ satisfying $q^\ell=T$.
* On the collar $q/t^j$ is an $\ell$-th root of $t$. Every horizontal
  index divides $\ell$ since the horizontal inertia group on the
  Galois cover is cyclic in residue characteristic zero.
  The local normal form of §3 thus splits over each overlap. Patch
  the exterior pullback to the trivial covers of the inner disks
  and descend the finite étale upper cover to $\bar k$. The upper
  cover has unchanged horizontal value groups.
* Evaluate the exterior map of §3 on the $\widehat M$-valued points
  coming from the embeddings of the upper field $D$ into $M$. All
  lie over the same base point with its specified map of completed
  residue fields. The group $B$ preserves the normalized absolute
  value and acts isometrically on $\widehat M$, fixing
  $\widehat{\bar k}$. Thus evaluation is $B$-equivariant. Projection
  to the input curve gives points over its generic point, hence
  embeddings $E\to\widehat M$. Their values belong to $M$ since
  they are algebraic over $K_0$ and $M$ is algebraically closed.
  This gives a map from the sheets of $D$ to those of $E$.
  Only the cover has to descend.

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
