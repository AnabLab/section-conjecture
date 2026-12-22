# Inputs to the simultaneous five-flag construction

The goal [`Counterexample.systems`](../SectionConjecture/LogBound/Realization.lean#L25-L49)
asks for a single family of [`Flags.System`](../SectionConjecture/LogBound/Flags/System.lean#L27-L62)
in the proof of Theorem 19.1 and (17.3). This note proposes **no change**
to the hypotheses. The [addendum](Addendum.md) states Theorem 19.1 with its
quantifiers (Statement 9) and quotes many of the results listed here.

Choose the auxiliary coordinates before approximation. After fixing a
projection with the dimension and transcendence degree bounds, choose
$\eta_0>0$ **before** $0<d<R$, then $C\ge0$ before $t\ge1$ and
$0<\delta\le1$. For each resulting system the geometric targets are fixed
before the choice of receiving points. Use one phase and, at each successful
cloud index, one tuple of units per receiver shared across its tests.
Both copies at a given vertex must use the same marking even though
the estimates average over many markings.

**Scope of the decision.** First check A5, M3–M5 and S6. These contain
the grid, cusp, generation, disk and row results for which a missing
construction or a difference in hypotheses would affect many downstream
lemmas. The smaller S8 selection statement also admits a direct proof
attempt. M10–M11 and S14 have particularly close Lean proofs worth
using directly. The closing checklist identifies what remains here even
if every linked preprint statement is available.

## What needs a decision

| Part | Lean evidence | Work for this project |
|---|---|---|
| Selection of split sheets (§§11–12) | Pinned Lean theorems, already used here | Retain the existing proof. Prove the density count and Kummer estimates separately. |
| Adelic functionals, metrics, graded flags and gates | Multiple proofs at the pin, some internal or in different representations | Use proved results directly where applicable. Identify bridges before proposing any missing theorem. |
| Grid, variation and hole energy | The pin contains explicit interfaces with prerequisites. See A5–A7. | Find the proofs for the particular thermal data. Check which classes still need instances. |
| Complex periods, degeneration and realization | M1–M11 include both proofs and conditional theorems | Separate existence of calibrated finite diagrams from their use in the five-flag system. |
| Moving leaves, joint errors, shifted digit tests and signed mean | New arguments of the manuscript | Prove these here. An input asserting (17.3), a successful receiver or the desired rank inequality would be circular. |

**How to read this map.** Each item specifies the part used, with the hypotheses
and normalizations in the linked theorem or calculation. Source links use
[`25d68c07`](https://github.com/openai/math/tree/25d68c071b4859f800ddbe07a3d51f37830104d2)
and manuscript links use the frozen text in this repository. The list includes
proof techniques and normalization conventions to distinguish them from possible
imported statements. It covers the explicit S, M and A references from §10 through
the appendices (161 citations), including repeated uses, plus five direct
Lean references. A few further links give the enclosing
theorem where a citation begins or ends inside its proof.

**Lean status.** “Used” means a direct use in the project. “Source” identifies
a declaration at the pin, sometimes private, for which a local import or a
translation to the objects here is still needed. “Conditional” means there is
an explicit prerequisite to discharge. “Unmatched” records a search result,
with no implication that the theorem is absent or may be assumed. Lean links are
relative to `OAI.NumberTheory.Transcendence` except that `ZP/` abbreviates
`OAI.AlgebraicGeometry.ZilberPink`.

**Local import check.** In the 22 December 2026 cache the external Lean
links below had compiled modules available only in S1. I checked
imports and `#print axioms` for `Approximation.start` and
`Inputs.SplitSheets.fromBall`. Both used only the three standard axioms.
For the other links the status is based on source inspection. I did not
build the dependencies. Cache availability can change independently of the
mathematics. Any proposed input needs a search for a matching theorem
across the dependencies and an independent review of its exact statement.

## A · Adelic comparison for tensors and Hodge filtrations

### A1 · One geometric functional and local laws

**Source** [A 386–417](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/Adelic-comparison-for-tensors-and-Hodge-filtrations-December-11-2026/build/main.tex#L386-L417)

**Used at** [poobjects 14](../manuscript/poobjects.tex#L14), [resdisk 7](../manuscript/resdisk.tex#L7)

For placed tensors over a number field there is a homogeneous, scalar-invariant
$H$, additive on products and monotone under restriction. For every $\lambda>0$
there are translation-invariant Borel laws on local functionals $P_v$, additive
on products, with scalar value $\lambda\log|c|_v$ and contraction under unit
leg maps. The direct sum parameter is $W$ for $H$ and finite places, $W+\lambda/2$
at infinity. Moving a leg of dimension $q$ costs at most its displacement times
$\log q$. The exponential is continuous and the archimedean functional is
plurisubharmonic. For $T\ne0$,
$P_v(T)\le H(T)+\lambda\log F_v(T)$ and
$\sum_v n_v(\mathbb E P_v(T)-H(T))\ge0$.
A uniform $H$-increase at most $a$ under $L$ gives local increase at most
$a+\lambda\log\|L\|_v$. Use S2 for simultaneous fields and parameters.

**Source.** [`PeriodBounds/FieldComparison/InequalityProofs` 23–31](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/NumberTheory/Transcendence/PeriodBounds/FieldComparison/InequalityProofs.lean#L23-L31)
proves existence in the [`PeriodBounds/ExactCosts/ArithmeticData` 52–96](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/NumberTheory/Transcendence/PeriodBounds/ExactCosts/ArithmeticData.lean#L52-L96)
formalism. Compare [`PadicSchanuel/LocalWeights/JointExistence` 19–45](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/NumberTheory/Transcendence/PadicSchanuel/LocalWeights/JointExistence.lean#L19-L45)
and the private proof in [`PadicSchanuel/Theorem` 71–80](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/NumberTheory/Transcendence/PadicSchanuel/Theorem.lean#L71-L80). Check the finite
test, margin and field conventions in the passage to the common law.

### A2 · Normalized volume on a marked open

**Source** [A 2064–2082](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/Adelic-comparison-for-tensors-and-Hodge-filtrations-December-11-2026/build/main.tex#L2064-L2082), [A 2087–2110](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/Adelic-comparison-for-tensors-and-Hodge-filtrations-December-11-2026/build/main.tex#L2087-L2110)

**Used at** [trmean 277](../manuscript/trmean.tex#L277), [trmean 302](../manuscript/trmean.tex#L302)

At fixed $B$, send the hub distance $h$ to infinity after subtracting
$(h+\lambda/2)\log D$ for $D$ rows. The collapsed matrix gives
$(\lambda/D)\sum_i\log\sigma_i$ at full row rank and $-\infty$ otherwise.
Volume is plurisubharmonic in holomorphic families, and left multiplication by
$g$ adds $(\lambda/D)\log|\det g|$. The identity pivots and the comparison
with the fixed negative presentation in §22 are additional work.

**Source.** [`PeriodBounds/TensorArrays/RankDrop` 43–61](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/NumberTheory/Transcendence/PeriodBounds/TensorArrays/RankDrop.lean#L43-L61) and
[`PeriodBounds/TensorArrays/Plurisubharmonicity` 176–184](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/NumberTheory/Transcendence/PeriodBounds/TensorArrays/Plurisubharmonicity.lean#L176-L184) concern
`MuralPSH`. Its `dsh` clause assumes surjectivity throughout the domain.
Use the identity pivots to justify that hypothesis before applying it.

### A3 · Products and interpolation

**Source** [A 2814–2925](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/Adelic-comparison-for-tensors-and-Hodge-filtrations-December-11-2026/build/main.tex#L2814-L2925), [A 4568–4581](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/Adelic-comparison-for-tensors-and-Hodge-filtrations-December-11-2026/build/main.tex#L4568-L4581)

**Used at** [fxstart 64](../manuscript/fxstart.tex#L64), [trcal 414](../manuscript/trcal.tex#L414), [trwindow 258](../manuscript/trwindow.tex#L258)

The two orders of positive subquotients agree, with normalized volume additive
on products. Tensoring by a fixed factor is isometric. For varying pairs the
cross term in squared distance is twice the inner product of increments of the
affine additive $1$-Lipschitz center. Tensor products of disk interpolants
with disjoint auxiliaries, constants, and fixed isometric changes of output
respect interpolation. See also [A 4597–4606](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/Adelic-comparison-for-tensors-and-Hodge-filtrations-December-11-2026/build/main.tex#L4597-L4606). This is the rule for passive
references. One cannot simply add squared distances of arbitrary moving factors.

**Source.** [`Schanuel/Proof` 351–365](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/NumberTheory/Transcendence/Schanuel/Proof.lean#L351-L365) proves an interchange result.
See [`PeriodBounds/DiskInterpolationProofs` 16–31](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/NumberTheory/Transcendence/PeriodBounds/DiskInterpolationProofs.lean#L16-L31) for the interpolation
system of [`PeriodBounds/SurfaceEnergy/JetCost/DiskInterpolation` 46–70](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/NumberTheory/Transcendence/PeriodBounds/SurfaceEnergy/JetCost/DiskInterpolation.lean#L46-L70).
Match the presentation and constant factors, including central restrictions.

### A4 · Grading

**Source** [A 8120–8202](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/Adelic-comparison-for-tensors-and-Hodge-filtrations-December-11-2026/build/main.tex#L8120-L8202)

**Used at** [pometric 151](../manuscript/pometric.tex#L151)

For a capped state and an exact sequence $0\to K\to X\to Q\to0$,
grading is nonexpansive, fixes split states and preserves total length.
The quotient length is $-h_x(Q)$ and the kernel gets the remainder.
The factors inherit the caps independently of a section. For compatible
maps the two costs, or squared shear displacements, sum to at most the
original cost. See the end of [A 8196–8207](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/Adelic-comparison-for-tensors-and-Hodge-filtrations-December-11-2026/build/main.tex#L8196-L8207).

**Source.** [`PeriodBounds/StateSpace/ComplexResults` 136–151](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/NumberTheory/Transcendence/PeriodBounds/StateSpace/ComplexResults.lean#L136-L151)
and [`PeriodBounds/StateSpace/ComplexResults` 198–203](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/NumberTheory/Transcendence/PeriodBounds/StateSpace/ComplexResults.lean#L198-L203) prove grading laws.
The split-coordinate formulation needs transport to the chosen exact sequence.

### A5 · A common Hodge grid

**Source** [A 12229–12259](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/Adelic-comparison-for-tensors-and-Hodge-filtrations-December-11-2026/build/main.tex#L12229-L12259)

**Used at** [trcal 100](../manuscript/trcal.tex#L100)

Use [A 13206–13228](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/Adelic-comparison-for-tensors-and-Hodge-filtrations-December-11-2026/build/main.tex#L13206-L13228) for each fixed index range $[-N,N]^2$. On the common
interior cap interval (width $T=1/2$), the localized nodes have consecutive
antidiagonal energy $o(r/k)$, $r=\log k$, and finite-product orbit speeds
at most $\exp(Ck)$. The macroscopic grid has coordinatewise meet and join,
saturated steps of increment $T$ with opposite signs, conjugation swapping
indices, $W_{01}=A^-$ and $W_{10}=A^+$. The marker and activation squares are
$W_{00}$ and $W_{11}$. Squared distance and energy carry $2/k^2$, then a
further $1/r$ in macroscopic units. Both lists must use this same grid.

**Conditional.** [`PeriodBounds/HodgeGrids/Hodge` 66–86](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/NumberTheory/Transcendence/PeriodBounds/HodgeGrids/Hodge.lean#L66-L86) specifies production
and sharpening. [`PeriodBounds/FlagInterpolation/UniformThresholds` 82–99](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/NumberTheory/Transcendence/PeriodBounds/FlagInterpolation/UniformThresholds.lean#L82-L99)
takes `Grid.Hodge` and overlap laws as prerequisites. The construction
interface [`PeriodBounds/HodgeGrids/Construction` 6–16](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/NumberTheory/Transcendence/PeriodBounds/HodgeGrids/Construction.lean#L6-L16) packages numerical
estimates. I found no unconditional proof of this particular class.

**Alternative with a proof.** [`ZP/Grid/Cells/Construction` 22–36](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/AlgebraicGeometry/ZilberPink/Grid/Cells/Construction.lean#L22-L36) proves
`gridworks` in a nonstandard model. In [`ZP/Grid/Cells/System` 35–66](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/AlgebraicGeometry/ZilberPink/Grid/Cells/System.lean#L35-L66) the
grid has meet, join, conjugation, marker and `eta_lo`, the last giving
$1-\operatorname{trim}(\beta)\le\eta$ under `Listen`.
[`ZP/Transport/SynchronizedGrids` 19–22](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/AlgebraicGeometry/ZilberPink/Transport/SynchronizedGrids.lean#L19-L22) gives synchronization, used with
`gridworks` in [`ZP/Availability/Theorem` 19–37](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/AlgebraicGeometry/ZilberPink/Availability/Theorem.lean#L19-L37). This is a promising
way to obtain a common floor. One must still relate its engines,
temperatures, bad exponents and readouts to the two places used here.

### A6 · The variation estimate and finite-bottom recentering

**Source** [A 13471–13495](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/Adelic-comparison-for-tensors-and-Hodge-filtrations-December-11-2026/build/main.tex#L13471-L13495), [A 14035–14054](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/Adelic-comparison-for-tensors-and-Hodge-filtrations-December-11-2026/build/main.tex#L14035-L14054)

**Used at** [trcal 143](../manuscript/trcal.tex#L143), [trcal 248](../manuscript/trcal.tex#L248)

For integral polarized **pure** variations of bounded rank in the grid on a
finite-type hyperbolic curve, the Hodge-orthonormal construction is equivariant,
has Lipschitz constant $\le\exp(Ck)$ and transport energy
$\le o(r/k)\operatorname{area}(C)$ in A's units, also on a common digit band.
Apply this to M's pure blocks. The relative $H_1$ at the cusp is a limit
subquotient. Recentering contracts, tensorizes, is isometric and equivariant
on the common caps $[0,T]$, takes cold to $Q$, costs $O(1)$ for the indicated
upper-digit step on a fixed number of wires and does not increase energy.

**Source / unmatched.** [`PeriodBounds/RegistryProofs` 12–20](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/NumberTheory/Transcendence/PeriodBounds/RegistryProofs.lean#L12-L20) gives a
recentering result. [`PeriodBounds/GeometricFamilies/VariationProofs` 23–36](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/NumberTheory/Transcendence/PeriodBounds/GeometricFamilies/VariationProofs.lean#L23-L36)
supplies Griffiths variation data. See also
[`ZP/Transport/PolarizedVariation` 26–61](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/AlgebraicGeometry/ZilberPink/Transport/PolarizedVariation.lean#L26-L61) and
[`ZP/Transport/PeriodCalibration/Conclusion` 82–93](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/AlgebraicGeometry/ZilberPink/Transport/PeriodCalibration/Conclusion.lean#L82-L93). In particular
`VariationBase.Generates` there asks for generation of the full matrix
algebra by loops. Spanning translates of vectors and covectors as in M3
do not alone imply that stronger condition. Check its actual use before
applying this route to a block.

### A7 · Holes and leakage

**Source** [A 14830–14876](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/Adelic-comparison-for-tensors-and-Hodge-filtrations-December-11-2026/build/main.tex#L14830-L14876)

**Used at** [trcal 252](../manuscript/trcal.tex#L252)

For the integral label field factoring through the level, with Lipschitz
bound $\exp(Ck)$, raw degree-normalized $J\le\epsilon_kkr$,
$\epsilon_k\to0$, take bounded centers separated from each other and the
punctures by $\exp(-Ck)$. Holes of radius $\exp(-C'k)$ for sufficiently
large $C'$ have $J_{\rm holes}\le\epsilon'_kkr$, $\epsilon'_k\to0$.
With common caps this survives recentering. At finite replica level the
raw Cauchy leak per register dimension and input mode is at most
$C\epsilon'_kkr/(\lambda D)+Ck\lambda D$ as $B\to\infty$ at fixed $k,n$.
The choice of $\lambda D$ and the separate auxiliary errors belong to
Appendix A of the manuscript.

**Conditional.** [`PeriodBounds/HodgeBounds/HoleCost/FieldBoundsProof` 86–109](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/NumberTheory/Transcendence/PeriodBounds/HodgeBounds/HoleCost/FieldBoundsProof.lean#L86-L109)
proves `HoleUpper` and `Jacket` from prerequisites. See also
[`PeriodBounds/HodgeBounds/ShearCalibration/DoubleLeakageProofs` 17–40](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/NumberTheory/Transcendence/PeriodBounds/HodgeBounds/ShearCalibration/DoubleLeakageProofs.lean#L17-L40).
The normalization by degree and the order of limits must agree.

### A8 · A one-variable radius argument

**Source** [A 15516–15584](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/Adelic-comparison-for-tensors-and-Hodge-filtrations-December-11-2026/build/main.tex#L15516-L15584)

**Used at** [trradius 28](../manuscript/trradius.tex#L28), [trradius 71](../manuscript/trradius.tex#L71)

A marked identification with the inertia model for a finite $2$-group
torsor on a punctured disk over a complete algebraically closed extension
of a finite completion extends to radius $a|4|_v^{\log_2|G|}$.
Appendix C uses the double-cover argument on the lifts of a marking.
It proves the stronger loss **once per central elementary layer** and
passes to several variables. The group-order estimate alone loses that rank independence.

**Source for the estimate.** [`PeriodBounds/HodgeBounds/PuiseuxBounds/RadiusLifting` 289–302](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/NumberTheory/Transcendence/PeriodBounds/HodgeBounds/PuiseuxBounds/RadiusLifting.lean#L289-L302)
proves `floatsAll_lift` with loss $-2\log\|\#\ker\|$ before dividing by
the expansion degree. See [`ZP/Transport/Height/Torsors` 87–99](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/AlgebraicGeometry/ZilberPink/Transport/Height/Torsors.lean#L87-L99) for the
root cover, [`ZP/Transport/Height/HighLevelRadius` 63–87](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/AlgebraicGeometry/ZilberPink/Transport/Height/HighLevelRadius.lean#L63-L87) for fixed-bottom
lifting and [`ZP/Transport/Height/AdelicBounds` 147–159](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/AlgebraicGeometry/ZilberPink/Transport/Height/AdelicBounds.lean#L147-L159) for coefficient
slopes. I found no exact statement with the rank-independent cost of
Appendix C. At **fixed rank** $d$, however, a subgroup of
$\mathrm{GL}_d(\mathbb Z/2^b)$ has order at most $2^{bd^2}$. Hence for
$b=O(1+\log k)$ even the group-order loss is $O_d(1+\log k)$ at 2 and
zero at odd places for the binary kernel. This may suffice for
[trmark 226–255](../manuscript/trmark.tex#L226-L255) after identifying the local charts,
the original $z$ exponent and the simultaneous mixed coefficient bounds.

## M · Monodromy and algebraic relations among periods

### M1 · Calculus of finite wires

**Source** [M 1998–2185](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/Monodromy-and-algebraic-relations-among-periods-December-11-2026/build/main.tex#L1998-L2185)

**Used at** [pometric 161](../manuscript/pometric.tex#L161), [poobjects 98](../manuscript/poobjects.tex#L98), [poobjects 126](../manuscript/poobjects.tex#L126)

In signal units, $\mathrm{size}(x)=\lim(\ell(x)-\ell_0\log|A|)/(rT)$.
On capped objects arrows compose, add and pass to subquotients. Grading
preserves total size and residues on a subquotient are transitive.
For $f:A\to B$, passage to $f_!x$ loses between zero and
$\lim\log|\ker f|/r$ in size. Pullback loses at most
$\lim\log|\operatorname{coker} f|/r$ in complementary size.
Both logarithms $o(r)$ suffice for inverse size-preserving operations.
These rules apply to a bounded number of operations.

**Source.** [`PeriodBounds/DigitWindows/Arrows` 175–195](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/NumberTheory/Transcendence/PeriodBounds/DigitWindows/Arrows.lean#L175-L195),
[`PeriodBounds/DigitWindows/WireGrading` 128–168](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/NumberTheory/Transcendence/PeriodBounds/DigitWindows/WireGrading.lean#L128-L168) and
[`PeriodBounds/DigitWindows/WireGrading` 181–210](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/NumberTheory/Transcendence/PeriodBounds/DigitWindows/WireGrading.lean#L181-L210) include `grade_size`,
`push_loss`, `pull_loss` and the isogeny calculation.

### M2 · Two flags, one active length

**Source** [M 2284–2368](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/Monodromy-and-algebraic-relations-among-periods-December-11-2026/build/main.tex#L2284-L2368), [M 5503–5530](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/Monodromy-and-algebraic-relations-among-periods-December-11-2026/build/main.tex#L5503-L5530)

**Used at** [trcal 114](../manuscript/trcal.tex#L114), [trchoice 128](../manuscript/trchoice.tex#L128), [trperiod 1161](../manuscript/trperiod.tex#L1161), [trperiod 1213](../manuscript/trperiod.tex#L1213), [trrank 416](../manuscript/trrank.tex#L416), [trwindow 42](../manuscript/trwindow.tex#L42)

For the lattice data, two controlled frames and generic exponent of
[M 2235–2296](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/Monodromy-and-algebraic-relations-among-periods-December-11-2026/build/main.tex#L2235-L2296), the simultaneous assignment $L(V,F;G)$ respects subbands.
On a sufficiently wide band with right endpoint tending to $R$ its size is
$2R\dim V-\mathrm{wt}(V)+2\eta h(F)+2(1-\eta)h(G)$.
The marker switches at $m/2$ on a line of weight $m$ with both indices zero.
Here $0<\eta_0(\beta_+)\le\eta\le1$ with the floor independent of ranges,
grid and thermal data (proof in [M 5226–5341](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/Monodromy-and-algebraic-relations-among-periods-December-11-2026/build/main.tex#L5226-L5341)). Active perturbations
$\le e^{-C_0k}$ and dormant ones $\le t^\epsilon$ at M's deformation scale
leave the object unchanged. Direct sums become products and integral
subpower maps preserving the data give arrows. Induced flags give the
residues for a subspace of subpower height with simultaneous tempered frames
for the two flags separately, the second in moving coordinates.

**Conditional.** [`PeriodBounds/FlagInterpolation/FlagAssignment` 231–269](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/NumberTheory/Transcendence/PeriodBounds/FlagInterpolation/FlagAssignment.lean#L231-L269)
gives the law package. The floor is a lemma,
[`PeriodBounds/FlagInterpolation/AssignmentBounds` 83–94](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/NumberTheory/Transcendence/PeriodBounds/FlagInterpolation/AssignmentBounds.lean#L83-L94), assuming
`GridAssignmentBounds`, activation, marking and a fixed bound $b<1$.
[`PeriodBounds/FlagInterpolation/FlagResolution` 154–156](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/NumberTheory/Transcendence/PeriodBounds/FlagInterpolation/FlagResolution.lean#L154-L156) gives a construction
from thermal and state-space laws. Track the remaining assignment laws,
including the floor, before changing the test degree.

### M3 · Geometric source of moving blocks

**Source** [M 3354–3432](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/Monodromy-and-algebraic-relations-among-periods-December-11-2026/build/main.tex#L3354-L3432), [M 6260–6284](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/Monodromy-and-algebraic-relations-among-periods-December-11-2026/build/main.tex#L6260-L6284)

**Used at** [fxstart 8](../manuscript/fxstart.tex#L8), [trperiod 1043](../manuscript/trperiod.tex#L1043)

The realization result is [M 3598–3620](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/Monodromy-and-algebraic-relations-among-periods-December-11-2026/build/main.tex#L3598-L3620). After the allowed shrinking and
cover, a compatibly presented system has a pure one-variable block with flat
rational inertia-stable $U_0\subset U_1$ in the tangential fiber, substructures
of the limit mixed Hodge structure, with $U_1/U_0$ the requested system,
trivial inertia there, and compatible arithmetic dyadic data. These persist
under algebraic pullback. The required blocks on punctured lines have weight
zero, disjoint punctures, a smooth auxiliary section, spanning translates of
integral Hodge vectors and covectors, and compatible arithmetic lifts of the
vectors. Check these for the relative homology dual in §14 and for the scalar
lines separately.

**Unmatched.** The period-system language in
[`PeriodBounds/MarkedSystems/PeriodSystem` 1–36](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/NumberTheory/Transcendence/PeriodBounds/MarkedSystems/PeriodSystem.lean#L1-L36) and seed operations in
[`PeriodBounds/MarkedSystems/FormalFlags/InitialFlags` 23–57](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/NumberTheory/Transcendence/PeriodBounds/MarkedSystems/FormalFlags/InitialFlags.lean#L23-L57) do not by
themselves construct this degeneration for the family in the manuscript.
Search terms included `Mseed`, cusp realization, mixed Hodge, vanishing
cycles and specialization.

### M4 · Generation, spreading and specialization

**Source** [M 4399–4443](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/Monodromy-and-algebraic-relations-among-periods-December-11-2026/build/main.tex#L4399-L4443), [M 4828–4978](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/Monodromy-and-algebraic-relations-among-periods-December-11-2026/build/main.tex#L4828-L4978)

**Used at** [trmark 17](../manuscript/trmark.tex#L17), [trmark 56](../manuscript/trmark.tex#L56), [trmark 103](../manuscript/trmark.tex#L103), [trperiod 1131](../manuscript/trperiod.tex#L1131), [trperiod 1148](../manuscript/trperiod.tex#L1148), [trwindow 28](../manuscript/trwindow.tex#L28)

For a compatibly presented object in M's category, the flags generated at the
center by the specified finite operations are exactly the transverse flags
over $K$. For each finite construction one can spread and shrink in common,
extend the Laurent flags holomorphically through zero with algebraic
specializations, retain transversality including the arc direction and take
simultaneous adapted frames and inverses bounded by $O(|s|^{-a})$ on the
punctured neighborhood. Enlarge the band before choosing the grid. On the
circle the induction uses the moving flag with the central Hodge flag dormant.
Applying this to the particular family and its repeated summands is a separate
verification.

**Conditional.** [`PeriodBounds/MarkedSystems/FormalFlags/Generation` 36–53](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/NumberTheory/Transcendence/PeriodBounds/MarkedSystems/FormalFlags/Generation.lean#L36-L53)
states center generation and forced jets as a class. See
[`PeriodBounds/MarkedSystems/FormalFlags/SpreadGeneration` 35–66](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/NumberTheory/Transcendence/PeriodBounds/MarkedSystems/FormalFlags/SpreadGeneration.lean#L35-L66) for
generation on a spread and
[`PeriodBounds/MarkedSystems/FormalFlags/Shifts` 160–166](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/NumberTheory/Transcendence/PeriodBounds/MarkedSystems/FormalFlags/Shifts.lean#L160-L166) for the
additional seed and minimality hypotheses of one construction.
I found no unconditional proof of generation in this setting.

**A proved generation step.** [`ZP/FlagGeneration/Forcing/Generation` 26–40](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/AlgebraicGeometry/ZilberPink/FlagGeneration/Forcing/Generation.lean#L26-L40)
proves `FlagCategory.generates`. Its exact target in
[`ZP/FlagGeneration/Forcing/FlagSystems` 145–158](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/AlgebraicGeometry/ZilberPink/FlagGeneration/Forcing/FlagSystems.lean#L145-L158) assumes richness, finite
transcendence degree and scalar action of all compatible bounded-loss
operators on the object. See also
[`ZP/FlagGeneration/FlagRealization/Criterion` 78–81](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/AlgebraicGeometry/ZilberPink/FlagGeneration/FlagRealization/Criterion.lean#L78-L81) and the assembly
in [`ZP/Theorems` 39–56](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/AlgebraicGeometry/ZilberPink/Theorems.lean#L39-L56). Reuse the abstract implication if those
hypotheses can be discharged for the relative-period object.

### M5 · Two intermediate theorems used by the preceding construction

**Cusp extraction** at [M 2520–2536](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/Monodromy-and-algebraic-relations-among-periods-December-11-2026/build/main.tex#L2520-L2536) requires the monodromy-invariant
chain of limit substructures of M3 and trivial monodromy on the quotient.
The seed residue on the induced lattice agrees with its Hodge flag state to
$o(1)$ in signal distance on $|w|=e^{-Ck}$, uniformly in phase and local
continuation. Choose the band, then $C$, before thermal data and grids.

**Disk interpolation** at [M 2469–2485](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/Monodromy-and-algebraic-relations-among-periods-December-11-2026/build/main.tex#L2469-L2485) requires a holomorphic transverse
$F(s)$ in fixed Betti coordinates with uniform first derivative bound in a
compact flag chart and constant $G$. A capped $W$ disk on
$|s|\le e^{-4S/5}$ represents $L(V,F(s);G)$ uniformly to $o(1)$.
Both enter the disk argument in [trwindow 1–48](../manuscript/trwindow.tex#L1-L48)
and the construction of Appendix A.

**Conditional.** [`PeriodBounds/CuspComparison/Comparison` 39–50](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/NumberTheory/Transcendence/PeriodBounds/CuspComparison/Comparison.lean#L39-L50)
and [`PeriodBounds/CuspComparison/Comparison` 94–109](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/NumberTheory/Transcendence/PeriodBounds/CuspComparison/Comparison.lean#L94-L109) concern Hodge estimates
and cusp approximation under prerequisites. See
[`PeriodBounds/FlagInterpolation/DiskAssignment` 25–55](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/NumberTheory/Transcendence/PeriodBounds/FlagInterpolation/DiskAssignment.lean#L25-L55) and
[`PeriodBounds/FlagInterpolation/FlagTransport` 18–29](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/NumberTheory/Transcendence/PeriodBounds/FlagInterpolation/FlagTransport.lean#L18-L29) for the disk law.
The identification with M3–M4 must be established.

### M6 · Recentered residues and disk

**Source** [M 6820–6889](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/Monodromy-and-algebraic-relations-among-periods-December-11-2026/build/main.tex#L6820-L6889), [M 6914–6974](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/Monodromy-and-algebraic-relations-among-periods-December-11-2026/build/main.tex#L6914-L6974), [M 6986–7011](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/Monodromy-and-algebraic-relations-among-periods-December-11-2026/build/main.tex#L6986-L7011)

**Used at** [pojoin 45](../manuscript/pojoin.tex#L45), [pojoin 85](../manuscript/pojoin.tex#L85), [trcal 359](../manuscript/trcal.tex#L359), [trmark 303](../manuscript/trmark.tex#L303), [trwindow 49](../manuscript/trwindow.tex#L49), [trwindow 109](../manuscript/trwindow.tex#L109)

For the two label laws and common caps $[-J,U_*-J]$, recentered states
agree to $o(1)$ after the indicated label identification. For a state
capped in $[0,T]$ and any fixed tolerance, an arithmetic residue after
recentering can be approximated, with specified auxiliary templates, by a
bounded-depth expression of interpolations, tensor products, permutations
and finite-bottom templates with error at most the tolerance plus $o(1)$.
Its format is independent of $k$. The central translation, adjoining a
template and flow to the old negative end preserve disk interpolation.
Control of the actual cyclic sections and digit permutations remains local
to §§20–21.

**Source / conditional.** See [`PeriodBounds/RegistryProofs` 14–21](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/NumberTheory/Transcendence/PeriodBounds/RegistryProofs.lean#L14-L21),
[`PeriodBounds/ResidueLength/ResiduePreparation` 279–307](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/NumberTheory/Transcendence/PeriodBounds/ResidueLength/ResiduePreparation.lean#L279-L307) and
[`PeriodBounds/ResidueLength/Existence` 286–290](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/NumberTheory/Transcendence/PeriodBounds/ResidueLength/Existence.lean#L286-L290) with the scope of
[`PeriodBounds/ResidueLength/FiniteRealization` 24–50](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/NumberTheory/Transcendence/PeriodBounds/ResidueLength/FiniteRealization.lean#L24-L50).

### M7 · Paths, jet matrices and root charts

**Source** [M 7140–7181](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/Monodromy-and-algebraic-relations-among-periods-December-11-2026/build/main.tex#L7140-L7181), [M 7186–7279](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/Monodromy-and-algebraic-relations-among-periods-December-11-2026/build/main.tex#L7186-L7279), [M 7312–7352](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/Monodromy-and-algebraic-relations-among-periods-December-11-2026/build/main.tex#L7312-L7352), [M 7414–7440](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/Monodromy-and-algebraic-relations-among-periods-December-11-2026/build/main.tex#L7414-L7440)

**Used at** [basischange 46](../manuscript/basischange.tex#L46), [trmark 165](../manuscript/trmark.tex#L165), [trmark 190](../manuscript/trmark.tex#L190), [trmark 205](../manuscript/trmark.tex#L205), [trmark 273](../manuscript/trmark.tex#L273), [trmark 294](../manuscript/trmark.tex#L294), [trradius 30](../manuscript/trradius.tex#L30), [trradius 216](../manuscript/trradius.tex#L216), [trradius 297](../manuscript/trradius.tex#L297)

Choose a bounded list of paths whose transported auxiliary vectors span,
with a fixed short-step disk margin. At each level take equivariant rectangular
frame functions $F,F'$ with $FF'=1$. In $z=(x-p)/(q-p)$ the step on a jet $V$
of order $D$ is $T_{pq}V=[ [F[F'V]_{0,D}]_{1,C_1D}]_{0,D}$.
The forward and reverse products $A_+,A_-$ give a determinant-one doubled
operator by three shears and a quarter-turn, even if the truncated matrices
are singular. The ideal inverse pair gives the block diagonal.
After a root cover killing inertia the logarithmic norm of the operator and
its inverse is bounded by $(O(D)+O_k(1))(1+\log|w|^{-1})$.
Use a **fixed** bottom degree for initial splitting. The growing root
degree enters the mesh. See A8 for the additional radius estimates.

**Source.** [`PeriodBounds/HodgeBounds/Jet/FrameProofs` 8–10](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/NumberTheory/Transcendence/PeriodBounds/HodgeBounds/Jet/FrameProofs.lean#L8-L10),
[`PeriodBounds/HodgeBounds/Jet/LoopProofs` 8–10](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/NumberTheory/Transcendence/PeriodBounds/HodgeBounds/Jet/LoopProofs.lean#L8-L10) and
[`PeriodBounds/HodgeBounds/Jet/CoverGrowth` 284–290](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/NumberTheory/Transcendence/PeriodBounds/HodgeBounds/Jet/CoverGrowth.lean#L284-L290) give frame and
loop estimates. Match the regular group-algebra frames and cusp charts.
These estimates do not supply the coefficient accounting of §23.

### M8 · Realize a finite diagram and clip its disk

**Source** [M 7568–7704](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/Monodromy-and-algebraic-relations-among-periods-December-11-2026/build/main.tex#L7568-L7704), [M 7711–7882](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/Monodromy-and-algebraic-relations-among-periods-December-11-2026/build/main.tex#L7711-L7882)

**Used at** [arrayrot 36](../manuscript/arrayrot.tex#L36), [pojoin 53](../manuscript/pojoin.tex#L53), [trcal 178](../manuscript/trcal.tex#L178), [trcal 336](../manuscript/trcal.tex#L336), [trcal 365](../manuscript/trcal.tex#L365), [trsync 151](../manuscript/trsync.tex#L151), [trwindow 122](../manuscript/trwindow.tex#L122), [trwindow 193](../manuscript/trwindow.tex#L193)

Fix $k$, embeddings and thermal data. On compatible lifts to the compact
common root cover the post-cloud action is continuous in the phases,
uniformly in replica number for bounded prescriptions, including phases
converging along the cloud ultrafilter. For a fixed finite list of distances
and energies in the recentered space, realize them to any given tolerance
at **every** sufficiently large dyadic replica number. Construct the
Cauchy gates separately at the actual level. The two boundary cap tests
allow clipping to raw shifts $\pm LR$ of a common reference with $L$
depending only on format and allowance. A bound on second moments alone
would leave the required uniform tail estimate open.

**Conditional.** [`PeriodBounds/HodgeBounds/Jet/UniformContinuity` 281–290](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/NumberTheory/Transcendence/PeriodBounds/HodgeBounds/Jet/UniformContinuity.lean#L281-L290)
and [`PeriodBounds/HodgeBounds/Jet/LoopCalibration` 190–199](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/NumberTheory/Transcendence/PeriodBounds/HodgeBounds/Jet/LoopCalibration.lean#L190-L199) address
continuity. See [`PeriodBounds/DiagramBounds/ReplicaUniformity` 35–51](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/NumberTheory/Transcendence/PeriodBounds/DiagramBounds/ReplicaUniformity.lean#L35-L51),
[`PeriodBounds/ResidueLength/ClippingEstimates` 243–251](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/NumberTheory/Transcendence/PeriodBounds/ResidueLength/ClippingEstimates.lean#L243-L251) and
[`PeriodBounds/DiagramBounds/DiskClipping` 23–50](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/NumberTheory/Transcendence/PeriodBounds/DiagramBounds/DiskClipping.lean#L23-L50). Verify that one finite
diagram gives all the prescribed comparisons.

### M9 · Seed calibration

**Source** [M 7883–8368](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/Monodromy-and-algebraic-relations-among-periods-December-11-2026/build/main.tex#L7883-L8368)

**Used at** [pojoin 97](../manuscript/pojoin.tex#L97), [trcal 203](../manuscript/trcal.tex#L203), [trcal 237](../manuscript/trcal.tex#L237), [trcal 274](../manuscript/trcal.tex#L274), [trcal 275](../manuscript/trcal.tex#L275), [trcal 293](../manuscript/trcal.tex#L293), [trcal 335](../manuscript/trcal.tex#L335), [trwindow 65](../manuscript/trwindow.tex#L65), [trwindow 87](../manuscript/trwindow.tex#L87)

The anchor profile ([A 15129–15146](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/Adelic-comparison-for-tensors-and-Hodge-filtrations-December-11-2026/build/main.tex#L15129-L15146)) has size
$\lim d_0 m_+\log 2/r$ and the distances of the upper-digit step for
the indicated complex blocks. For the square of M, the doubled gate fixes
$o,P$ to vanishing first absolute moment, uniformly over the prescribed
phase pairs at sufficiently high dyadic levels, for leakage parameter
tending to zero sufficiently slowly. The annulus argument
([A 15785–15803](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/Adelic-comparison-for-tensors-and-Hodge-filtrations-December-11-2026/build/main.tex#L15785-L15803)) bounds the root mean square inner diagonal from
below by the ideal tangent distance minus $O(\eta)$, here with M's local
error parameter. Together with the side estimates this gives recovery error
$\le a/Z+o(1)$ in root mean square, including $a\to0$, for each fixed $Z$.
Sum the errors over the **fixed** occurrence list before choosing the
realization tolerance. The conjugacy under a change of marking and the
averaging measure of Appendix A must be checked separately.

**Source / conditional.** See
[`PeriodBounds/HodgeBounds/AnnularComparison/IdealProofs` 13–18](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/NumberTheory/Transcendence/PeriodBounds/HodgeBounds/AnnularComparison/IdealProofs.lean#L13-L18),
[`PeriodBounds/HodgeBounds/AnnularComparison/AnnularTestsProofs` 12–17](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/NumberTheory/Transcendence/PeriodBounds/HodgeBounds/AnnularComparison/AnnularTestsProofs.lean#L12-L17)
and [`PeriodBounds/HodgeBounds/AnnularComparison/TransverseSquaresProof` 404–410](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/NumberTheory/Transcendence/PeriodBounds/HodgeBounds/AnnularComparison/TransverseSquaresProof.lean#L404-L410).
The last result has prerequisites. No standalone statement for the
manuscript's moving family with its markings was located.

### M10 · Array and window inequalities

**Source** [M 8427–8515](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/Monodromy-and-algebraic-relations-among-periods-December-11-2026/build/main.tex#L8427-L8515), [M 8545–8584](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/Monodromy-and-algebraic-relations-among-periods-December-11-2026/build/main.tex#L8545-L8584)

**Used at** [arrayrot 52](../manuscript/arrayrot.tex#L52), [arrayrot 69](../manuscript/arrayrot.tex#L69), [trcal 418](../manuscript/trcal.tex#L418), [trwindow 249](../manuscript/trwindow.tex#L249)

At fixed $k,n$ on one cloud ultrafilter, a continuous family over a compact
parameter space gives a direct array whose normalized volume and squared
distance are the limiting means. A uniform bound along **every** choice
of block passes to the array under M's small-presentation size bounds.
Interchange retains a common passive factor. For windows with the preceding
Fourier coordinates constrained to vanish, $I_{p+1}\le I_p$ and the mean
of their directed tail integrals is bounded by the original one. Thus
$P^{-1}\sum_p d(I_p A,I_p C)^2\le d(A,C)^2$. For a common comparison
point the individual squared bound has factor
$\max(P/(P-p),P/(p+1))$. Only the mean is needed for the final readings.

**Source.** [`PeriodBounds/HodgeBounds/FourierGates/ArrayProof` 180–191](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/NumberTheory/Transcendence/PeriodBounds/HodgeBounds/FourierGates/ArrayProof.lean#L180-L191),
[`PeriodBounds/HodgeBounds/FourierGates/ArrayProof` 276–290](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/NumberTheory/Transcendence/PeriodBounds/HodgeBounds/FourierGates/ArrayProof.lean#L276-L290),
[`PeriodBounds/HodgeBounds/FourierGates/Actual` 109–118](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/NumberTheory/Transcendence/PeriodBounds/HodgeBounds/FourierGates/Actual.lean#L109-L118) and
[`PeriodBounds/HodgeBounds/FourierGates/InnovationProof` 228–248](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/NumberTheory/Transcendence/PeriodBounds/HodgeBounds/FourierGates/InnovationProof.lean#L228-L248).
In particular `windowInequalities` is proved, with the hypotheses on the
stock and the board specified in
[`PeriodBounds/HodgeBounds/FourierGates/Innovation` 71–122](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/NumberTheory/Transcendence/PeriodBounds/HodgeBounds/FourierGates/Innovation.lean#L71-L122).

### M11 · Recover the center

**Source** [M 8619–8650](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/Monodromy-and-algebraic-relations-among-periods-December-11-2026/build/main.tex#L8619-L8650)

**Used at** [trcal 420](../manuscript/trcal.tex#L420), [trwindow 203](../manuscript/trwindow.tex#L203), [trwindow 278](../manuscript/trwindow.tex#L278)

For a $W$ disk $G$ on $|s|\le e^{-4S/5}$ between shifts $\pm LR$
of one point, the root mean square window distance at $|s_1|=e^{-S}$
to the $m$-fold repeated center is bounded by the circular $L^2$
distance to the center at radius $e^{-C'k}$ plus $\epsilon$.
For fixed $L\ge1,C'>0,\epsilon>0$, choose $H$ large, $\theta$ small
and then $k$ large, uniformly in disk, phase and replica number. The
dyadic sizes are as in [M 8600–8618](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/Monodromy-and-algebraic-relations-among-periods-December-11-2026/build/main.tex#L8600-L8618), with $R=k\sqrt{\log k}$
in M's notation. Repeated central readings are an additional identification.

**Source.** [`PeriodBounds/HodgeBounds/FourierGates/Recovery` 71–81](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/NumberTheory/Transcendence/PeriodBounds/HodgeBounds/FourierGates/Recovery.lean#L71-L81)
and [`PeriodBounds/HodgeBounds/FourierGates/RecoveryProof` 66–85](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/NumberTheory/Transcendence/PeriodBounds/HodgeBounds/FourierGates/RecoveryProof.lean#L66-L85) use
`Whole.Sidecar`, supplied by
[`PeriodBounds/HodgeBounds/Lift/TransportLeakageProofs` 17–20](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/NumberTheory/Transcendence/PeriodBounds/HodgeBounds/Lift/TransportLeakageProofs.lean#L17-L20). The larger
[`PeriodBounds/HodgeBounds/FourierGates/ArrayRecoveryProof` 254–266](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/NumberTheory/Transcendence/PeriodBounds/HodgeBounds/FourierGates/ArrayRecoveryProof.lean#L254-L266)
has further prerequisites. Use the smaller recovery result when possible.

## S · The p-adic Schanuel conjecture

### S1 · Split sheets, height and choice of scale

**Source** [S 2945–3001](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/The-p-adic-Schanuel-conjecture-December-11-2026/build/main.tex#L2945-L3001), [S 3617–3637](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/The-p-adic-Schanuel-conjecture-December-11-2026/build/main.tex#L3617-L3637), [S 3717–3732](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/The-p-adic-Schanuel-conjecture-December-11-2026/build/main.tex#L3717-L3732)

**Used at** [trperiod 28](../manuscript/trperiod.tex#L28), [trperiod 135](../manuscript/trperiod.tex#L135), [trperiod 169](../manuscript/trperiod.tex#L169), [trperiod 242](../manuscript/trperiod.tex#L242), [trperiod 555](../manuscript/trperiod.tex#L555)

For the local algebraic locus with a designated transcendental coordinate,
choose coordinates and a sequence of dyadic $K$ with a sheet approximating
the point over the ball of radius $e^{-K}$. At each retained scale choose
$\rho$ **before** the field and auxiliary cover. On a geometrically integral
finite étale cover of degree $e$ of an open in affine space there is one
closed point off any prescribed proper closed subset, with
$1+h(A)\le K^{1-\gamma}\rho$ and embedding fraction $\ge c_0\rho/e$
above each admissible embedding and split sheet simultaneously.
The choices $k\asymp K^{1-\gamma/4}$, $\alpha=1-\gamma/4$,
$c=\gamma/8$ absorb subpower losses since
$(1-\gamma/4)\alpha>1-\gamma$ and $(1-\gamma/4)(1+c)<1$.
The grid $\{0,\ldots,D\}^r$ escapes a nonzero polynomial of degree $D$.

**Used.** [`PadicSchanuel/Approximation/AlgebraicApproximation` 545–551](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/NumberTheory/Transcendence/PadicSchanuel/Approximation/AlgebraicApproximation.lean#L545-L551)
in [FreeCoordinate 73–81](../SectionConjecture/LogBound/FreeCoordinate.lean#L73-L81) and the pinned
window and concentration results in
[PacketWindow 21–54](../SectionConjecture/LogBound/PacketWindow.lean#L21-L54) and
[Packets 43–60](../SectionConjecture/LogBound/Packets.lean#L43-L60).
See [the review of the former input](InputReviews.md#former-field-splitsheets-original-review-at-b614b84).
The abelian Kummer index in §11 and the density after conditioning in §12
are separate goals.

### S2 · Simultaneous laws

**Source** [S 4276–4339](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/The-p-adic-Schanuel-conjecture-December-11-2026/build/main.tex#L4276-L4339)

**Used at** [poobjects 15](../manuscript/poobjects.tex#L15), [resgrid 17](../manuscript/resgrid.tex#L17), [trsync 7](../manuscript/trsync.tex#L7)

For countably many parameters and placements over $\overline{\mathbb Q}$,
take joint laws conditional on the embedding, with a **single** homogeneous
geometric functional. The local inequalities hold almost surely on algebraic
tests with arbitrary finite spectators, then on completed coefficients by
continuity. Use the same parameter at all places within a bridge. In §23
the law at $n=1$ is dilated by $n^{-1/2}$ at all replica levels. Conditioning
on a sheet and the complex working event requires additional density bounds.

**Source.** [`PadicSchanuel/LocalWeights/JointWeights` 198–205](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/NumberTheory/Transcendence/PadicSchanuel/LocalWeights/JointWeights.lean#L198-L205) and
[`PadicSchanuel/PlaceComparison/ProductFormulaCouplings` 296–303](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/NumberTheory/Transcendence/PadicSchanuel/PlaceComparison/ProductFormulaCouplings.lean#L296-L303) feed
the private constructions [`PadicSchanuel/Theorem` 71–92](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/NumberTheory/Transcendence/PadicSchanuel/Theorem.lean#L71-L92). Verify the joint
countable choice and the common geometric component for repeated requests.

### S3 · The two local metrics and interchange

**Source** [S 4429–4498](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/The-p-adic-Schanuel-conjecture-December-11-2026/build/main.tex#L4429-L4498), [S 4553–4585](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/The-p-adic-Schanuel-conjecture-December-11-2026/build/main.tex#L4553-L4585), [S 4598–4684](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/The-p-adic-Schanuel-conjecture-December-11-2026/build/main.tex#L4598-L4684)

**Used at** [pogate 53](../manuscript/pogate.tex#L53), [poobjects 48](../manuscript/poobjects.tex#L48), [poobjects 67](../manuscript/poobjects.tex#L67), [trmean 19](../manuscript/trmean.tex#L19), [trwindow 7](../manuscript/trwindow.tex#L7), [trwindow 251](../manuscript/trwindow.tex#L251), [trwindow 264](../manuscript/trwindow.tex#L264)

On the origin component of the indicated presentations at either place,
take the equation-row volume difference before the cloud limit. The call
$F_{AC}(s)=v(A\vee C[-s])-v(A)$ is $\mathbb E(\xi_{AC}-s)_+$, the reverse
law is its reflection in the sense $\xi_{CA}\sim-\xi_{AC}$, and
$d_{\rm raw}^2=2\int_0^\infty(F_{AC}+F_{CA})=\mathbb E\xi_{AC}^2$.
The completion is CAT(0), small presentations give a convex subspace,
products preserve relative laws separately and centered products are
isometric for the Euclidean product metric. At $p$, polynomially many
integral cloud restrictions cost $O(\lambda\log B)$ in S's scaling. The
dual complementary-row identity with determinant correction yields small
interchange. The §21 application needs common passive factors at both places.

**Source.** [`Schanuel/Proof` 351–361](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/NumberTheory/Transcendence/Schanuel/Proof.lean#L351-L361),
[`PadicSchanuel/Lattices/VolumeComparison` 186–193](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/NumberTheory/Transcendence/PadicSchanuel/Lattices/VolumeComparison.lean#L186-L193) and
[`PadicSchanuel/Theorem` 136–150](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/NumberTheory/Transcendence/PadicSchanuel/Theorem.lean#L136-L150) give presentation and valued-lattice
results. Match normalization, origin component and small subquotients.

### S4 · Templates, speed and readings

**Source** [S 4713–4764](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/The-p-adic-Schanuel-conjecture-December-11-2026/build/main.tex#L4713-L4764), [S 4983–5044](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/The-p-adic-Schanuel-conjecture-December-11-2026/build/main.tex#L4983-L5044), [S 5801–5822](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/The-p-adic-Schanuel-conjecture-December-11-2026/build/main.tex#L5801-L5822), [S 7663–7695](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/The-p-adic-Schanuel-conjecture-December-11-2026/build/main.tex#L7663-L7695)

**Used at** [pogate 28](../manuscript/pogate.tex#L28), [pometric 18](../manuscript/pometric.tex#L18), [pometric 140](../manuscript/pometric.tex#L140), [pometric 179](../manuscript/pometric.tex#L179), [poobjects 83](../manuscript/poobjects.tex#L83), [poobjects 89](../manuscript/poobjects.tex#L89), [trmark 82](../manuscript/trmark.tex#L82)

See also [S 4765–4775](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/The-p-adic-Schanuel-conjecture-December-11-2026/build/main.tex#L4765-L4775). With alphabet $D=L^m$, prime $L\ne p$ and
$m=O(B)$ at fixed $k,n_*$, the centered templates are independent of
intermediate taps. With $c=\lim\log D/(n_*B)$ the wire law is centered
normal of variance $c(t-u)^2$. In a common adapted apartment the squared
raw displacement is $c/2$ times the sum of squares of endpoint changes.
A containing shared interval controls permutations on subintervals and
local linear isometries on interior wires. Thus the squared speed in
the working units is $\log|X|/r_*$. For one positive reading the excess
of $(d(x,r_S(t))^2-t^2L_S)/(2t)$ over its limiting height lies between
zero and $d(x,c_0)^2/(2t)$. A cyclic quotient with $m$ generators incurs
change-of-law error $\le2U\sqrt{m\log2/r_*}+o(1)$.
The nested flag version in §15 requires the successive grading and carry
argument there. The binary labels here use **odd** $p$.

**Source.** [`Schanuel/Proof` 299–307](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/NumberTheory/Transcendence/Schanuel/Proof.lean#L299-L307), [`Schanuel/Proof` 540–547](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/NumberTheory/Transcendence/Schanuel/Proof.lean#L540-L547) and
[`Schanuel/Proof` 636–649](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/NumberTheory/Transcendence/Schanuel/Proof.lean#L636-L649) address GHZ metrics, agreement and selection.
Check the tap and control laws for the actual finite-place labels. The
four-line auxiliary construction requires four distinct lines.

### S5 · Matched radii and Laurent coefficients

**Source** [S 6049–6113](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/The-p-adic-Schanuel-conjecture-December-11-2026/build/main.tex#L6049-L6113), [S 6224–6259](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/The-p-adic-Schanuel-conjecture-December-11-2026/build/main.tex#L6224-L6259), [S 13290–13310](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/The-p-adic-Schanuel-conjecture-December-11-2026/build/main.tex#L13290-L13310)

**Used at** [trchoice 90](../manuscript/trchoice.tex#L90), [trchoice 94](../manuscript/trchoice.tex#L94), [trchoice 126](../manuscript/trchoice.tex#L126), [trchoice 172](../manuscript/trchoice.tex#L172), [trchoice 197](../manuscript/trchoice.tex#L197)

Use [S 6164–6222](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/The-p-adic-Schanuel-conjecture-December-11-2026/build/main.tex#L6164-L6222) for the hypotheses. With $\beta=A\lambda$ the matched
negative log radius is $S_j/A$, so the score of a monomial includes
$-\lambda S\cdot I$ at both places. For coefficients in a number field
fixed at $k$, require $I\ge-m$, $\lambda S\cdot m=O(R_*)$ and
$\log^+\|C_I\|_v\le b_v+\sum_jh_{j,v}(I_j+m_j)$.
Use operator norms for Euclidean and sup norms respectively. Bounded
products and sums take summed offsets and pole bounds, maximum slopes,
with the archimedean summation loss of S. For
$\delta_{\rm row}=\sum_v n_v(\lambda b_v/R_*+\sum_j(h_{j,v}+\iota_v)/S_j)$,
$\iota_v=1$ at infinity and zero otherwise, the common tests require
$\mathcal D_i k^a(k^{-1}+\delta_{\rm row})=o(1)$ in the stated order of
limits. A large constant entering as a slope instead of an offset can break
this bound.

**Source.** [`PadicSchanuel/Sampling/CommonLaurentCost` 349–365](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/NumberTheory/Transcendence/PadicSchanuel/Sampling/CommonLaurentCost.lean#L349-L365) and
[`PadicSchanuel/Sampling/FiniteRowEstimates` 23–56](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/NumberTheory/Transcendence/PadicSchanuel/Sampling/FiniteRowEstimates.lean#L23-L56) use Laurent costs and
finite row models. The substitutions, denominators, pole mesh and the
factor for the number of windows must be checked in §§20 and 23.

### S6 · Scored row comparison

**Source** [S 6321–6426](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/The-p-adic-Schanuel-conjecture-December-11-2026/build/main.tex#L6321-L6426), [S 6485–6550](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/The-p-adic-Schanuel-conjecture-December-11-2026/build/main.tex#L6485-L6550), [S 6750–6813](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/The-p-adic-Schanuel-conjecture-December-11-2026/build/main.tex#L6750-L6813)

**Used at** [flagpivot 14](../manuscript/flagpivot.tex#L14), [trchoice 12](../manuscript/trchoice.tex#L12), [trchoice 159](../manuscript/trchoice.tex#L159), [trchoice 216](../manuscript/trchoice.tex#L216), [trsync 32](../manuscript/trsync.tex#L32)

For a bounded number of row blocks and synchronized column flags with one
identity pivot per row block, use the dimension and temperature bounds
of S, scores $O(R_*)$ and total rounding error $\le R_*e^{-k^2}$ per
column. With S5 and $\delta_{\rm row}=o(1)$ there is a common target
$E_\infty=O(R_*)$, obtained by maximizing scored coefficient values,
taking the tensor-power limsup, then the hub limit. A place is good if
$A(h_{j,v}+\iota_v)/S_j<1/2$ for every $j$. Bad mass plus the integral
over good places of $|V_\infty-E_\infty|/R_*$ is
$O(A/k+A\delta_{\rm row})+o_B(1)$ at infinity ($A=1$, uniform angles)
and at $p$ ($A=1$ or $k^a$, generic phases). Shared roots and rounding
are common to the tests. For specialized values at $p$ the conclusion
is the pointwise **upper** bound $V_\infty\le E_\infty+o(R_*)$,
under [S 6211–6222](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/The-p-adic-Schanuel-conjecture-December-11-2026/build/main.tex#L6211-L6222), in particular no error-coordinate pole and
$h_{t,v}\le T_*-c_*$. The signed mean of §22 needs an independent
argument. The comparison is applied to the rows after determinant
cancellation, never as a distance estimate for moving seeds.

**Source / unmatched scope.** [`PadicSchanuel/Sampling/TwoPlaceSamplingProof` 120–132](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/NumberTheory/Transcendence/PadicSchanuel/Sampling/TwoPlaceSamplingProof.lean#L120-L132),
[`PadicSchanuel/Lattices/Couplings/UniformBounds` 69–102](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/NumberTheory/Transcendence/PadicSchanuel/Lattices/Couplings/UniformBounds.lean#L69-L102) and
[`PadicSchanuel/Theorem` 123–135](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/NumberTheory/Transcendence/PadicSchanuel/Theorem.lean#L123-L135) prove two-place bounds. A matching
theorem for the full row format and pointwise specialization above
has not yet been identified. Check the common sector target and the
specialization direction before reusing the estimates.

### S7 · Compilation and pivots

**Source** [S 7025–7162](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/The-p-adic-Schanuel-conjecture-December-11-2026/build/main.tex#L7025-L7162), [S 7171–7185](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/The-p-adic-Schanuel-conjecture-December-11-2026/build/main.tex#L7171-L7185)

**Used at** [trchoice 221](../manuscript/trchoice.tex#L221), [trmean 53](../manuscript/trmean.tex#L53), [trmean 68](../manuscript/trmean.tex#L68)

For a bounded geodesic expression of gated template products with bounded
scaled log norms in both directions, use the four-line midpoint construction,
padding with origins, to approximate to fixed accuracy by joins, meets and
shifts over one common product of wires. Distribute a shift consistently to
all leaves, and a final common gate through both inputs. The equations
and output give block columns with synchronized scores. §22 verifies the
identity pivots, the repeated slots and that the error bound is on the full
operands before the last gate.

**Source / unmatched scope.** [`Schanuel/Proof` 251–261](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/NumberTheory/Transcendence/Schanuel/Proof.lean#L251-L261) and
[`PadicSchanuel/Theorem` 136–150](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/NumberTheory/Transcendence/PadicSchanuel/Theorem.lean#L136-L150) give related midpoint and expression
results. The conversion to these simultaneous identity-pivot rows with
the specified marking is still required.

### S8 · Fixed angles and simultaneous success

**Source** [S 7294–7373](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/The-p-adic-Schanuel-conjecture-December-11-2026/build/main.tex#L7294-L7373), [S 7540–7567](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/The-p-adic-Schanuel-conjecture-December-11-2026/build/main.tex#L7540-L7567)

**Used at** [choiceorbit 63](../manuscript/choiceorbit.tex#L63), [trchoice 402](../manuscript/trchoice.tex#L402), [trsync 59](../manuscript/trsync.tex#L59)

For a phase law with separable $L^1$, auxiliary data conditional on the
phase at each $B$, and measurable bits $X_{Bj}$ with a common positive
lower bound on $\liminf_B\Pr(X_{Bj}=1)$ for each fixed $j$, one can fix
a phase and one infinite string with infinitely many ones. At increasing
$B_l$, choices of the auxiliary data realize its first $l$ bits at that
same phase. The finite lists and template conditions may grow sufficiently
slowly after controlling each fixed list. §23 supplies the maximal
inequality for every initial orbit segment, the common ultrafilter and
the reuse of a single tuple at each receiver.

**Unmatched fixed-phase statement.** Compare
[`PadicSchanuel/Sampling/SampleSelection` 25–61](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/NumberTheory/Transcendence/PadicSchanuel/Sampling/SampleSelection.lean#L25-L61) and
[`PadicSchanuel/Sampling/SampleSelection` 132–145](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/NumberTheory/Transcendence/PadicSchanuel/Sampling/SampleSelection.lean#L132-L145). That selection
refines a macro ultrafilter and has choices indexed by cloud position.
It does not immediately give the fixed phase and recurrent string here.

### S9 · Splits at two exponents

**Source** [S 8022–8091](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/The-p-adic-Schanuel-conjecture-December-11-2026/build/main.tex#L8022-L8091)

**Used at** [trcal 118](../manuscript/trcal.tex#L118), [trperiod 1219](../manuscript/trperiod.tex#L1219), [trwindow 130](../manuscript/trwindow.tex#L130)

For the marked data of S at generic $a,s$ the three increments in
one orientation are $\eta_s,\eta_a-\eta_s,1-\eta_a$, with
$0<\eta_*(s_+)\le\eta_s\le\eta_a\le1$. The respective frame bounds are
$\exp(O(k^s)),\exp(O(k^a)),k^{o(1)}$, and perturbation scales are
$e^{-C_0 k}, e^{-c k^s}, e^{-c k^a}$ with the subpower conventions of S.
The induced assignment maps into the subgroup residue. Adapted frames give
equality. Repeating the last two flags recovers the two-flag assignment
at $s$ and repeating all three removes both splits. For odd weights the
manuscript uses M2 directly.

**Conditional.** See [`PeriodBounds/FlagInterpolation/FlagAssignment` 255–269](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/NumberTheory/Transcendence/PeriodBounds/FlagInterpolation/FlagAssignment.lean#L255-L269)
for compatibility and M2 for the lower bound. The scalar filtration
construction [`Schanuel/Proof` 690–705](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/NumberTheory/Transcendence/Schanuel/Proof.lean#L690-L705) is a further related result.

### S10 · Tate lines

**Source** [S 8260–8292](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/The-p-adic-Schanuel-conjecture-December-11-2026/build/main.tex#L8260-L8292), [S 8297–8407](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/The-p-adic-Schanuel-conjecture-December-11-2026/build/main.tex#L8297-L8407), [S 8409–8502](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/The-p-adic-Schanuel-conjecture-December-11-2026/build/main.tex#L8409-L8502)

**Used at** [fxstart 23](../manuscript/fxstart.tex#L23), [fxstart 29](../manuscript/fxstart.tex#L29), [fxstart 36](../manuscript/fxstart.tex#L36), [fxstart 62](../manuscript/fxstart.tex#L62), [pojoin 46](../manuscript/pojoin.tex#L46), [pojoin 83](../manuscript/pojoin.tex#L83), [pojoin 98](../manuscript/pojoin.tex#L98), [pojunction 148](../manuscript/pojunction.tex#L148), [trcal 108](../manuscript/trcal.tex#L108), [trperiod 1247](../manuscript/trperiod.tex#L1247)

For a fixed list of indexed Tate lines and markers on sufficiently wide
bands, with fixed ground embedding and arbitrary lifts, one can prescribe
seed expressions before sampling. At a separate cusp radius $e^{-Ck}$
they meet S's arithmetic bounds and realize the recentered single flag to
root mean square error $\le\epsilon+o(1)$ with auxiliary templates, at all
sufficiently large dyadic replicas after the choice of amplitude. The
construction uses the unit for $j=0$ and the twisted even symmetric powers
of the Legendre family for $j>0$. The vector and covector translates span,
the top limit line has type $(j,j)$ and character $\chi^{-j}$, and one
relabels the preimage band with endpoint $J-m+j$ to get marker $m$.
Appendix A puts the scalar blocks on the **same** disk as the moving blocks.

**Source / unmatched scope.** [`PadicSchanuel/KummerComparison/ChainConstruction` 32–41](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/NumberTheory/Transcendence/PadicSchanuel/KummerComparison/ChainConstruction.lean#L32-L41),
[`PadicSchanuel/KummerComparison/WeightDecomposition` 166–169](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/NumberTheory/Transcendence/PadicSchanuel/KummerComparison/WeightDecomposition.lean#L166-L169) and
[`PadicSchanuel/Theorem` 98–122](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/NumberTheory/Transcendence/PadicSchanuel/Theorem.lean#L98-L122) give a
construction of split Tate initialization. Check the interface against the
particular generator, cusp and translated bands. No full realization
of the mixed list follows from scalar initialization alone.

### S11 · Polynomial extension and markings

**Source** [S 8553–8699](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/The-p-adic-Schanuel-conjecture-December-11-2026/build/main.tex#L8553-L8699), [S 8831–8866](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/The-p-adic-Schanuel-conjecture-December-11-2026/build/main.tex#L8831-L8866)

**Used at** [pocode 265](../manuscript/pocode.tex#L265), [pocode 365](../manuscript/pocode.tex#L365), [trmark 418](../manuscript/trmark.tex#L418), [trperiod 1119](../manuscript/trperiod.tex#L1119), [trrank 141](../manuscript/trrank.tex#L141)

For the degree and order bounds of S use the centered frame with diagonal
$g_O,g_I$ and top-right block $-U_\ell g_I$, where $U_\ell P$ is the sum
of the products of the truncated germs with the prescribed input operators.
At index $j$ only output terms below degree $j$ affect input lifts. The
several-output rule stacks these rows. At level $N$ the change
$(\boldsymbol r,\zeta)\mapsto(\boldsymbol r\zeta^v,\zeta^\chi)$ gives
$S_\chi^{-1}T_v=T_{\chi^{-1}v}S_\chi^{-1}$. Labels transform
contragrediently and preserve the output partition. At fixed generator,
returning from $\boldsymbol r^{\rm spl}\zeta^c$ to split roots uses
$T_{-c}$ and reads the constant coefficient $P(c)$.
The moving relative-period transition in §20 is an additional identity.

**Source.** [`PadicSchanuel/Calibration/SimultaneousMarkingProof` 98–113](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/NumberTheory/Transcendence/PadicSchanuel/Calibration/SimultaneousMarkingProof.lean#L98-L113),
[`PadicSchanuel/Calibration/PadicMarking` 82–116](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/NumberTheory/Transcendence/PadicSchanuel/Calibration/PadicMarking.lean#L82-L116) and
[`PadicSchanuel/FourierFrames/MarkingCovariance` 155–180](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/NumberTheory/Transcendence/PadicSchanuel/FourierFrames/MarkingCovariance.lean#L155-L180) give scalar
root and transport calculations. Check the sign on labels and twists.

### S12 · Endpoint energy

**Source** [S 8896–8959](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/The-p-adic-Schanuel-conjecture-December-11-2026/build/main.tex#L8896-L8959), [S 9050–9197](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/The-p-adic-Schanuel-conjecture-December-11-2026/build/main.tex#L9050-L9197)

**Used at** [fxgrid 195](../manuscript/fxgrid.tex#L195), [pocode 237](../manuscript/pocode.tex#L237), [pocode 286](../manuscript/pocode.tex#L286), [trperiod 1256](../manuscript/trperiod.tex#L1256), [trrank 115](../manuscript/trrank.tex#L115)

Take marker $200j$ on outputs and $200j+E$ on inputs, choosing $E$ after
the polynomial complexity bounds. Under the rank, exponent, endpoint
and small-argument hypotheses of [S 8918–8935](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/The-p-adic-Schanuel-conjecture-December-11-2026/build/main.tex#L8918-L8935), with endpoint separation
at least $10e^{-k^4}$, the capped single-flag states have transport energy
$O(k^{-20})$ in squared signal units for holes of radius $e^{-k^4}$, also
after recentering. The estimate combines conjugate fields and cuts off
the cusps. The energy is normalized by cover degree. The manuscript must
justify the stationary shared terms on both extra steps of §19.

**Source / unmatched scope.** [`PadicSchanuel/FlagConstruction/BidirectionalTransport` 323–338](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/NumberTheory/Transcendence/PadicSchanuel/FlagConstruction/BidirectionalTransport.lean#L323-L338)
and [`PadicSchanuel/Theorem` 158–166](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/NumberTheory/Transcendence/PadicSchanuel/Theorem.lean#L158-L166) assemble disk and leakage results.
The quantitative energy estimate with these marker and endpoint choices
requires a separate match.

### S13 · Taylor transport

**Source** [S 9232–9315](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/The-p-adic-Schanuel-conjecture-December-11-2026/build/main.tex#L9232-L9315)

**Used at** [fxgrid 143](../manuscript/fxgrid.tex#L143), [fxgrid 189](../manuscript/fxgrid.tex#L189), [fxgrid 197](../manuscript/fxgrid.tex#L197), [pocode 239](../manuscript/pocode.tex#L239), [pocode 347](../manuscript/pocode.tex#L347), [pogate 124](../manuscript/pogate.tex#L124), [pojunction 172](../manuscript/pojunction.tex#L172), [trcal 179](../manuscript/trcal.tex#L179), [trcal 462](../manuscript/trcal.tex#L462), [trwindow 126](../manuscript/trwindow.tex#L126)

For nonzero endpoints on the specified marked cover take the first $D_*$
relative Taylor coefficients of $FP$ as $U_aP$ and $T_{ab}=U_bU_a^{-1}$.
Re-expansion has entries $\binom ji((b-a)/a)^{j-i}(b/a)^i$, with no
division by $b-a$. Compatible intermediate lifts, mode counts and frames
give $T_{bc}T_{ab}=T_{ac}$. The determinant is
$(\det F(b)/\det F(a))^{D_*}(b/a)^{fD_*(D_*-1)/2}$ for frame rank $f$.
Under S12 and S's frame and mode bounds, these gates carry recentered
endpoint states, the baseline and fixed positive-time monodromy-invariant
quotient readings to arbitrary signal accuracy. Keep the modes at the
origin, fix the finite test list and geometry, then take a sufficiently
large dyadic replica level, with cloud limit at that level.

**Source.** [`PadicSchanuel/FourierFrames/TransportComposition` 110–146](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/NumberTheory/Transcendence/PadicSchanuel/FourierFrames/TransportComposition.lean#L110-L146)
proves composition and inversion for the formalized frames.
[`PadicSchanuel/FourierFrames/CauchyBoundsProof` 340–349](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/NumberTheory/Transcendence/PadicSchanuel/FourierFrames/CauchyBoundsProof.lean#L340-L349) gives Cauchy
estimates. The metric calibration needs the energy bound as well.

### S14 · Finite frames and cancellation of denominators

**Source** [S 9552–9642](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/The-p-adic-Schanuel-conjecture-December-11-2026/build/main.tex#L9552-L9642), [S 9662–9769](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/The-p-adic-Schanuel-conjecture-December-11-2026/build/main.tex#L9662-L9769), [S 9893–9920](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/The-p-adic-Schanuel-conjecture-December-11-2026/build/main.tex#L9893-L9920), [S 9923–9965](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/The-p-adic-Schanuel-conjecture-December-11-2026/build/main.tex#L9923-L9965)

**Used at** [fxgrid 83](../manuscript/fxgrid.tex#L83), [fxgrid 107](../manuscript/fxgrid.tex#L107), [fxgrid 116](../manuscript/fxgrid.tex#L116), [fxgrid 179](../manuscript/fxgrid.tex#L179), [pocode 327](../manuscript/pocode.tex#L327), [pocode 356](../manuscript/pocode.tex#L356), [pocode 381](../manuscript/pocode.tex#L381), [pocode 421](../manuscript/pocode.tex#L421), [pogate 93](../manuscript/pogate.tex#L93), [pojunction 66](../manuscript/pojunction.tex#L66), [trchoice 77](../manuscript/trchoice.tex#L77)

Take $N=L^\nu$, $L\ne p$, $\log N=O(\log k)$, and write
$z^{[G]}=\sum_j P_j(G)(z^{1/N})^j$ for the spectral projectors
of $G^N=1$. Use the product over sheets of the commuting shear
frames $(1-\zeta^{-b}m^{1/N})^{[G_{m,b}]}$ with the translation frame
on the right. The frames and inverses are meromorphic on a finite
cover, the pole bounds independent of replica multiplicities, and the
gates are equivariant for changes of roots and generator.
For $\alpha_b\in N^{-1}\mathbb Z$ with $(d+1)$st cyclic difference integral,
the $h$th coefficient of $\prod_b(1-\zeta^{-b}v)^{\pm\alpha_b}$ has
$q$-adic valuation $\ge-(5d+2)v_q(N)h/N$. Long products use the same
local slopes with an offset at fixed $k$, and a bounded slope increase at
infinity. Re-expansion introduces only the endpoint poles of order
$O(D_*)$ allowed by the substitution.

**Source.** [`PadicSchanuel/Radicals/SmallDivisors` 362–368](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/NumberTheory/Transcendence/PadicSchanuel/Radicals/SmallDivisors.lean#L362-L368) proves an
estimate with constant $4(d+1)$ for the indicated difference order.
Only the $O_d(h/N)$ dependence multiplying $v_q(N)$ is needed here.
See [`PadicSchanuel/HeightBounds/ScalarGeneratorBounds` 309–316](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/NumberTheory/Transcendence/PadicSchanuel/HeightBounds/ScalarGeneratorBounds.lean#L309-L316),
[`PadicSchanuel/HeightBounds/RadicalSeries` 348–360](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/NumberTheory/Transcendence/PadicSchanuel/HeightBounds/RadicalSeries.lean#L348-L360) and S11 for the scalar
frame cost and equivariance.

### S15 · Start split and compare at the same values

**Source** [S 10051–10117](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/The-p-adic-Schanuel-conjecture-December-11-2026/build/main.tex#L10051-L10117), [S 10191–10214](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/The-p-adic-Schanuel-conjecture-December-11-2026/build/main.tex#L10191-L10214)

**Used at** [pojunction 179](../manuscript/pojunction.tex#L179), [trwindow 321](../manuscript/trwindow.tex#L321), [trwindow 326](../manuscript/trwindow.tex#L326)

At the nonzero deep starting value the extension and its required
derivatives are $O(k^C e^{-C_{\rm deep}k/2})$. With polynomially bounded
frame changes and $C_{\rm deep}>2C_0$, active stability identifies the
starting flag with its split product. Move to the ramp endpoint. At $p$,
for units in the open disk about one, $p\nmid N$ and $|m|_p<1$, use the
convergent binomial branches. With identical embedding, parameters,
roots, phases and stationary values the specialized matrices, including
relative Taylor coefficients, coincide before limits. The intermediate
changes of labels cancel. Sections 20–21 must additionally prove the
same cancellation for both copies of the moving system.

**Source / unmatched scope.** Compare the unit marking calculations in
[`PadicSchanuel/Calibration/PadicMarking` 42–91](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/NumberTheory/Transcendence/PadicSchanuel/Calibration/PadicMarking.lean#L42-L91) and scalar gate composition
and relabeling in S11 and S13. Check the exact equality on the specialized
parameter tuple before deriving any limiting distance equality.

### S16 · Finite digits and prescribed jets

**Source** [S 10574–10738](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/The-p-adic-Schanuel-conjecture-December-11-2026/build/main.tex#L10574-L10738), [S 10756–10785](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/The-p-adic-Schanuel-conjecture-December-11-2026/build/main.tex#L10756-L10785)

**Used at** [pocode 143](../manuscript/pocode.tex#L143), [pocode 160](../manuscript/pocode.tex#L160), [pocode 162](../manuscript/pocode.tex#L162)

For fixed $b_0\ge2,r_{\max}\ge1$ and $K_0\ge2$ one $U>0$ with
$\log U=O(K_0\log K_0)$ works for all $r\in[1,r_{\max}]$ and integers $a_0$.
An integral combination of $\operatorname{Li}_r(T^iB^j)$ equals $Ua_0T$
modulo $(T^{K_0+1},(B-b_0)^r)$, with $1\le i\le K_0$, coefficients
$K_0^{O(1)}$ and $0\le j\le Ci(\log(2+|a_0|)+K_0\log K_0)$.
Under [S 10739–10755](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/The-p-adic-Schanuel-conjecture-December-11-2026/build/main.tex#L10739-L10755), for $K_0=\lceil k^{4a_+}\rceil$ the resulting
common multiplier satisfies $\log M\le k^{5a_+}$. The truncated
logarithmic jets of $F-\tau^{-r} M u f$ are $O(e^{-Ck})$ for every
fixed $C$ on the specified evaluations, including variations of the
ramp and the digit coordinate. §19 applies the finite identity with
additional scalar changes and must verify its own exponent bounds.

**Source.** [`PadicSchanuel/Encoding/PolynomialEncoding` 650–661](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/NumberTheory/Transcendence/PadicSchanuel/Encoding/PolynomialEncoding.lean#L650-L661),
[`PadicSchanuel/Encoding/PolylogTruncation` 324–338](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/NumberTheory/Transcendence/PadicSchanuel/Encoding/PolylogTruncation.lean#L324-L338) and
[`PadicSchanuel/Encoding/JetRealizationProof` 409–422](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/NumberTheory/Transcendence/PadicSchanuel/Encoding/JetRealizationProof.lean#L409-L422) give scalar
encoding results. Compare the explicit denominator and degree hypotheses
in [`PadicSchanuel/Encoding/JetRealization` 29–53](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/NumberTheory/Transcendence/PadicSchanuel/Encoding/JetRealization.lean#L29-L53) to both lists.

### S17 · Changing lifts and recovering ranks

**Source** [S 11246–11310](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/The-p-adic-Schanuel-conjecture-December-11-2026/build/main.tex#L11246-L11310), [S 11313–11344](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/The-p-adic-Schanuel-conjecture-December-11-2026/build/main.tex#L11313-L11344), [S 11346–11447](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/The-p-adic-Schanuel-conjecture-December-11-2026/build/main.tex#L11346-L11447)

**Used at** [trrank 150](../manuscript/trrank.tex#L150), [trrank 231](../manuscript/trrank.tex#L231), [trrank 358](../manuscript/trrank.tex#L358)

Active Taylor lifts may be replaced within the exponential tolerance
in the degrees below the input index. On the dormant factors delete
extension entries. The same holds for products, multiple outputs and
the true arc jets within that tolerance. For coordinate subspaces or
equal-marker diagonals the induced flags give a lower bound for size.
Equality follows with simultaneous adapted frames. To construct such a
frame on the active factor in a bounded ambient frame, it is enough that
each $S_0\to H_0/\mathcal F^i$ admit a right inverse on its image of norm
$\exp(O(k^s))$. For ordinary columns the active step is the kernel of
the joint jet map. The rank cost is at most $w\sum_{i=1}^R r_i$,
with $r_i$ the span dimension of the order-below-$i$ jets, stacking
vector outputs. S's equality statement concerns its specified common
sublists. The manuscript supplies new minor estimates for the required
common equalities. No general equality on the arc is used.

**Source / unmatched scope.** [`PadicSchanuel/RankEstimates/RankRealization` 85–103](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/NumberTheory/Transcendence/PadicSchanuel/RankEstimates/RankRealization.lean#L85-L103)
constructs a program from scalar jet realization. To use it one must
identify the actual inputs, quotient norms, flags and rank costs.
The adapted-frame criterion and the particular uniform minor estimates
remain to be checked for the manuscript's subspaces.

## Direct Lean references in the manuscript

**Lean parallels** [`PadicSchanuel/MergeBounds/Midpoint` 106–159](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/NumberTheory/Transcendence/PadicSchanuel/MergeBounds/Midpoint.lean#L106-L159), [`PadicSchanuel/FilteredTests` 108–148](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/NumberTheory/Transcendence/PadicSchanuel/FilteredTests.lean#L108-L148), [`PadicSchanuel/FinalBounds/MeasurementInequality` 273–368](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/NumberTheory/Transcendence/PadicSchanuel/FinalBounds/MeasurementInequality.lean#L273-L368)

**Used at** [pometric 3](../manuscript/pometric.tex#L3), [poread 4](../manuscript/poread.tex#L4), [poread 5](../manuscript/poread.tex#L5)

The midpoint, list of scalar tests and deletion argument motivate §§15–16.
The manuscript needs the finite-time estimate for **whole flags** at an
arbitrary receiving point, and a deletion argument for the five readings
on the joint system. These are local proof obligations.

**Lean parallels** [`PadicSchanuel/Calibration/TorusCoordinates` 18–84](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/NumberTheory/Transcendence/PadicSchanuel/Calibration/TorusCoordinates.lean#L18-L84), [`PadicSchanuel/Encoding/JetRealization` 35–79](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/NumberTheory/Transcendence/PadicSchanuel/Encoding/JetRealization.lean#L35-L79)

**Used at** [pocode 4](../manuscript/pocode.tex#L4), [pocode 5](../manuscript/pocode.tex#L5)

The coordinate and jet specification files describe the scalar system
used as a model in §19. Verify both changes of the multipliers on each
duplicated input, including the extra rows used only on the arc.

## What must still be proved together

1. Fix the projection, smooth locus, uniform active-length floor and
   subsequent tests in the order of [fxgrid 1–36](../manuscript/fxgrid.tex#L1-L36).
   Realize the jet and rank data with the required frames on the common
   complex event.
2. Build the moving and scalar leaves on a single marked register.
   Verify coefficient bounds including Appendix C, consistent gates at
   both places, invariant partitions, and the evaluation at each requested
   shift on the short digits.
3. Calibrate the same finite geometric diagram, pass to arrays and recover
   the center. Preserve averaging over lifts, markings and windows.
   Commutation with a maximum over a growing family is not given by M10.
4. Prove the signed comparison of §22 using the fixed negative presentation.
   Take the positive part after averaging. Charge discarded mass and
   integrated errors with the correct conditioning and window factors.
5. Use §23 to fix the transport phases and cloud ultrafilter, retain
   arbitrarily high good replica numbers, and find one unit tuple per
   receiver for all its rows. Only then pass to the five readings.

None of these five requirements is proposed as an external hypothesis.
