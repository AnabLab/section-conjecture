# Using a common sample for the stationary data and the prices

The [sampling law](../manuscript/trsync.tex#L1-L49) and
[the fixed-family argument](../manuscript/trmean.tex#L212-L237)
use different types of constancy. In one, a law over a number field
is restricted and sampled. In the other, a function on a whole
continued fibre is held fixed while a label and a displacement vary.
Here are the checks connecting them, including the two conventions
for embeddings at infinity.

## 1. A stationary choice above the short marking

The field of one packet contains the marked point, basis and generator
at the short level. In [the list of translates](../manuscript/trperiod.tex#L571-L605)
only $r$ changes, by $b_{n_0}\widehat\varpi$. A primitive root
extending the short one at a higher dyadic level can be chosen once
for the whole list. The power map between the primitive roots is
surjective. The fixed auxiliary data, in particular stationary Tate
choices, can likewise be chosen once. The moving frames at the
different points are **averaged over all markings**. No canonical
identification of those fibres across all labels is required.

There is an extra consideration if algebraic representatives have
already been chosen independently for each centre. Write $L$ for
the sample field, $j:L\to\overline{\mathbb Q}$ for its specified
inclusion and $u_a:L\to k$, $v_a:k\to\overline{\mathbb Q}$
for [the two maps of the centre](../SectionConjecture/LogBound/MarkedCentres/Field.lean#L19-L47).
They satisfy $v_a u_a=j$. The
[fixed ground calculation](../SectionConjecture/LogBound/MarkedCentres/Constants.lean#L44-L57)
identifies the maps $v_a$ on the included ground field $K$.
It does not equate the images of an arbitrary higher root in $k$.

Choose the stationary data in the one algebraic closure of $j(L)$
in $\overline{\mathbb Q}$. If representatives in $k$ are required,
use $v_a^{-1}$ of those data. Here each $v_a$ is onto, since its
image is algebraically closed and $\overline{\mathbb Q}$ is
algebraic over the image. Equivalently transport from a fixed
representative by $v_a^{-1}v_{a_0}$, which fixes $K$ and sends
$u_{a_0}(x)$ to $u_a(x)$ for $x\in L$. All polynomial relations
and the prescribed short marking are respected. This operation
is performed on algebraic coefficients before evaluating any
analytic function. It makes no assertion about applying a field
automorphism to a convergent series.

For each complex embedding the resulting unmarked instructions,
stationary choices, scoring and projections in the internal row
are independent of the label. The power of the averaging argument
is that the **mean** of the remaining moving terms is a single
function of the point. Analytic continuation may permute the
lifts and markings. The horizontal positions and pivot columns
are fixed, and final gates have disappeared from the negative
expression. The count at each lift is constant because we kept
the full covers. This proves the constancy needed in
[the trace estimate](Proof-InternalTrace.md).

At $p$ the event used for a given request constrains the short
record. Extending to a larger finite field gives the same number
of prolongations above every embedding. It preserves the mass
of that event. Requiring one prescribed embedding of the entire
higher marking field would change the mass and could already fix
the short record. We never impose that requirement.

## 2. The two orientations at infinity

[The paper construction](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/The-p-adic-Schanuel-conjecture-December-11-2026/build/main.tex#L4276-L4296) samples embeddings of
fields containing $i$ with one orientation of $i$. This is
sufficient when the chosen complex embedding of a fixed field
including $i$ is prescribed compatibly. The
[arithmetic sheet](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/NumberTheory/Transcendence/PeriodBounds/ExactCosts/ArithmeticData.lean#L35-L67)
uses the probability on **all** embeddings, with a mirror identity
for the conditional kernel. [Restriction to a finite field](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/NumberTheory/Transcendence/PeriodBounds/ExactCosts/EmbeddingLaws.lean#L45-L69)
is uniform on its embeddings. Here is a direct way to reconcile
the laws if proceeding from the first convention.

Before conditioning, mix the original sample and its reflected
sample with probabilities $1/2,1/2$. On the reflected sample use
$$
 (\sigma,(P_t)_t)\longmapsto
 (\bar\sigma,(P_t^\#)_t),\qquad P_t^\#(U)=P_t(\bar U)
$$
simultaneously for the parameters in use. Complex conjugation is
taken entrywise in orthonormal coordinates. A change of these
coordinates is harmless by the isometry rule, since conjugates of
unitaries are unitary. For an abstract algebraic tensor $T$,
$P_t^\#(\bar\sigma T)=P_t(\sigma T)$. The same identity holds for
the norm of the realized tensor. Keep its geometric value $H(T)$
on the abstract coefficients. Each algebraic comparison gap is
unchanged on the paired sample, without any assertion that $H$
is invariant under arbitrary field automorphisms.

The local rules in [the adelic theorem](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/Adelic-comparison-for-tensors-and-Hodge-filtrations-December-11-2026/build/main.tex#L386-L423) persist because
conjugation preserves tensor operations, operator norms, scalar
absolute values, indices and placement distances. For a linear
operation over the abstract field, conjugating back the reflected
realization gives the original realization, so the same increase
bound applies. Plurisubharmonicity holds since on a complex line
the restriction is a subharmonic function composed with reflection
in its parameter. The action respects the topology of pointwise
convergence and the translation invariance of the original law.
The finite lists therefore have the same estimates, and the
mixture gives the full embedding law, with the two conditional
laws related by reflection.

Now restrict to the fixed ground embedding. This order works
whether or not that ground field contains $i$. When the ground
field of the draw is smaller than the field with all diagrams,
keep the finitely many possible restrictions, as in
[the finite construction](Proof-GroundFields.md#4-a-finite-construction-for-the-smaller-ground-law).
A particular restriction need not have the right short paths
for the diagram designed at another restriction. Use the
prescribed alternative at that embedding. The algebraic row
comparisons are still priced on the full unconditioned law.
The positive part of the extra trace discrepancy may be localized
to the intended alternative. Reflecting an already conditioned
working event would in general replace it with a different event.

## 3. Which density factors multiply?

Start with the independent uniform label, complex embedding and the
conditional functional law. Under this base law integrate over the
label and the displacement circle together, with all other complex
data fixed. For the trace test the integrand may be bounded by
$$
 1_{\mathfrak B}\left(\sup_{\mathcal C} f
     -f(\kappa_{Q_\varpi}(\Delta))\right)_+ .
$$
Take the positive part **after** the two full means, as in
[the trace values](../SectionConjecture/LogBound/ScoredTrace/Values.lean#L19-L38).
The uniform grid and integration now give the fixed-family estimate.
Conditioning on $\mathfrak B$ costs the reciprocal of its joint
probability, bounded by the box count. No lower bound for each
individual label is required. For a given label the additional
request kernels at $p$ have mass one, so integrating them does not
change this complex expectation.

Conversely a nonnegative receiver error for one request can be
bounded by the maximum over labels of the conditional mean for
that request. The other request kernels integrate to one. Bound
the conditional mean by the unconditional mean divided by the
[one record mass](../manuscript/trperiod.tex#L555-L569).
One may sum over the fixed finite request list. There is no
product of reciprocal record masses and no sum over all labels.
This uses the joint embedding and functional law, with no
invariance assumption on a chosen function of one embedding.
Fix the actual label and ordinary angles only after these
estimates, as in [the selection step](../manuscript/trsync.tex#L70-L111).
