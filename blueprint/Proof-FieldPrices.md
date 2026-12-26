# Retaining the price of the actual Hodge field

The [choice in §19](../manuscript/trcal.tex#L236-L275)
uses a common slowly decreasing amplitude. There are three different
quantities that must be small. They are the energy leaking through
the holes, the energy of the input on the punctured line, and the
rate in the scalar balance estimate. This note checks the input for
the second of these and gives one choice meeting all three
requirements. In particular it works for **each** usable amplitude
in the [measured version](../SectionConjecture/LogBound/CatalogueLevels/MeasuredLeaf.lean#L245-L255)
of the schedule.

## 1. Why the prescribed fields have a uniform estimate

Fix a thermal sequence, its free ultrafilter $\mathcal U$, the grid
and the original caps. The arithmetic height is $k_i=w_i^2$ for the
schedule scale $w_i$. No further change to the batch or the grid
is needed. Consider one variable block.

* [The seed hypothesis](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/Monodromy-and-algebraic-relations-among-periods-December-11-2026/build/main.tex#L2491-L2506) and
  [the spread](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/Adelic-comparison-for-tensors-and-Hodge-filtrations-December-11-2026/build/main.tex#L13811-L13841) specify a polarized integral
  variation of weight zero. In each block there is a smooth
  auxiliary section, and integral Hodge vectors and covectors
  spanning under monodromy. Use finitely many charts around
  compact subcharts. Include all the required conjugates,
  and use the chosen line coordinate with infinity removed.
  There are at least two finite punctures in a hyperbolic
  line of this kind. Shrinking the chart makes them disjoint
  sections. This gives [punctured lines](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/NumberTheory/Transcendence/PeriodBounds/HodgeBounds/MarkedLines.lean#L22-L53)
  satisfying [the family condition](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/NumberTheory/Transcendence/PeriodBounds/HodgeBounds/MarkedLines.lean#L75-L82).
* Use the covering of integral Betti frames as the marking space.
  In each fibre an integral frame trivializes the lattice. The
  changes compose as coordinate changes and are locally constant
  on the fibre product. At the auxiliary section the generator
  coordinates are locally constant. Lifting the generating
  loops based there proves [the two span requirements](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/NumberTheory/Transcendence/PeriodBounds/HodgeBounds/SectionGenerators.lean#L24-L54)
  at every marking. Generation at one Betti frame gives generation
  at every one by an invertible coordinate change. A finite
  congruence frame by itself would not trivialize the integral lattice.
* In these frames polarization is locally constant and the
  filtration transforms by the wire map. For a local analytic arc
  in a fibre, local triviality reduces horizontality to that of
  the original variation. The Hodge vectors and covectors at the
  auxiliary section have type $(0,0)$. Taking the range $N$ large
  enough for the Hodge indices gives the
  [chart assumptions](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/NumberTheory/Transcendence/PeriodBounds/HodgeBounds/ArchChart.lean#L45-L69).
  Finite dyadic markings at later scales change neither the
  range nor the variation.
* The [grid hypothesis](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/NumberTheory/Transcendence/PeriodBounds/HodgeBounds/GridBounds.lean#L22-L24)
  includes an actual step at the origin. To check it for an arbitrary
  [allowed layer](../SectionConjecture/LogBound/GridInputs/Assembly.lean#L119-L138), take an
  [activated seed on its sequence](../SectionConjecture/LogBound/SeedGrid/Seeds.lean#L40-L60).
  The layer marks this activation. The
  [marker equality](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/NumberTheory/Transcendence/PeriodBounds/HodgeGrids/Definition.lean#L122-L127)
  identifies $W(0,0)$ with the complex marker, which has the
  [two tails at zero](../SectionConjecture/LogBound/SeedGrid/Marker.lean#L27-L41).
  The core comes directly from the layer. Merely knowing a
  macroscopic length profile would leave the step hypothesis
  unchecked.

The bounded area follows from the fixed puncture count, or from
[the small-area lemma](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/NumberTheory/Transcendence/PeriodBounds/HodgeBounds/CalibrationTransfer.lean#L41-L52).
The frame and energy statements now apply to the **same** $W$.
In the notation of [the budget theorem](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/NumberTheory/Transcendence/PeriodBounds/HodgeBounds/ProfileCalibration.lean#L82-L95),
put $f=E.\mathrm{deposit}(W)$, $z=\mathrm{chime}(I,W)$.
The [field and external marker](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/NumberTheory/Transcendence/PeriodBounds/HodgeBounds/CostBounds.lean#L72-L77)
are determined before the precision. They are used both for
the [profile estimate](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/NumberTheory/Transcendence/PeriodBounds/HodgeBounds/HodgeEstimate.lean#L20-L27)
and in each loop. In particular, for all sufficiently large $D$,
$$
 \forall \xi>0,\quad
 \text{for }\mathcal U\text{-almost all }i,\quad
 \forall K,\quad
 \operatorname{CalibrationBudget}(k_i,f_{i,K},z_{i,K},D,\xi)
$$
where $K$ ranges over **all** bands. This is exactly the order
in `Solvent.often`. The quantifier over all fibre points and all
hyperbolic markings is inside
[the budget](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/NumberTheory/Transcendence/PeriodBounds/HodgeBounds/CostBounds.lean#L31-L42).
Hence one can take the maximum $D$ for the finite list of charts
without a union estimate over all lifts, points, or finite markings.
A constant block has zero transport energy.

## 2. A fixed condition at each integer depth

For a level $n\ge0$ put $\xi_n=2^{-2n}$. Use this value for all
the preceding chart budgets. Call their conjunction $P(i,n)$.
For every fixed $n$ it holds on a member of $\mathcal U$.
Take the [list of locations](../SectionConjecture/LogBound/ScheduleFields/Lists.lean#L31-L65)
for the hole estimate. Replace the scalar admissibility predicate by
$$
       \mathrm{ok}'(i,n)=\mathrm{ok}(i,n)\ \land\ P(i,n).
$$
Neither the locations nor their field values change. The fixed-depth
condition still holds by finite intersection. One can also include
$n\le\mathrm{depth}(i)$, since that depth goes to infinity. Now
[append the scalar tests](../SectionConjecture/LogBound/CalibratedSides/Selection.lean#L28-L43),
requiring each of the first $n$ balance rates to be at most $\xi_n$.
Their convergence to zero implies the fixed-depth condition again.

There is a common amplitude by
[dyadic selection](../SectionConjecture/LogBound/Flags/Dyadic.lean#L26-L53) and
[the field estimate on the same filter](../SectionConjecture/LogBound/Flags/Holes.lean#L164-L195).
For **any** choice meeting those conditions write
$m_i$ for the selected index and $\eta_i=2^{-m_i}$.
At every index where the mode is usable we have $P(i,m_i)$.
In particular the price of each marked line is at most
$$
                   \eta_i^2\,\frac{\log k_i}{k_i}.
$$
In the raw normalization of [the calibration lemma](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/Monodromy-and-algebraic-relations-among-periods-December-11-2026/build/main.tex#L7964-L7986)
the energy is at most $\frac12\eta_i^2 k_i\log k_i$.
The unscaled statement gives the [original field bound](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/NumberTheory/Transcendence/PeriodBounds/HodgeBounds/ShortTrails.lean#L76-L86),
with the uniform $e^{Dk_i}$ Lipschitz estimate and exact deck law.
In a product with a constant factor use the
[joint-slot isometry](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/NumberTheory/Transcendence/PeriodBounds/HodgeBounds/ChangeSlot.lean#L180-L196).
Use the external grid assignment itself at a shear. Its displacement
is bounded by $D$ times the gauge of the generator. The gauge is
invariant under change of marking and bounded on the chosen charts,
so this gives a constant bound before any change of units. One can
increase $D$ for the finitely many generators.

The same estimate does not follow just from small holes and small
balance rates. The former refer to specified locations and errors.
The latter give a statement about **any** loop meeting the price
hypothesis. Neither asserts the price hypothesis on the present line.

## 3. Why a retained subsequence and a later accuracy are allowed

Fix a retained sequence $s$. Its
[defining conditions](../SectionConjecture/LogBound/RetainedTests/Centres.lean#L21-L48)
give the scalar test at every chosen index, convergence of $\eta_{s(j)}$
to zero and divergence of $\eta_{s(j)}\log w_{s(j)}$. They also give
the hole estimate, with the uniform quotient of the leakage rate by
$\eta_{s(j)}$ tending to zero. This is the term divided by the
amplitude in [the paper](../manuscript/trcal.tex#L260-L271).

For the additional scalar demand of width $R$, step bound $D$,
length $L$ and the prescribed temperature, now request a positive
accuracy. The [rate application](../SectionConjecture/LogBound/CalibratedSides/Selection.lean#L62-L79)
gives a **fixed** $\delta>0$ and
[balance](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/NumberTheory/Transcendence/PeriodBounds/HodgeBounds/Balance.lean#L36-L55)
eventually along this sequence. Since $\eta_{s(j)}\to0$,
eventually $\eta_{s(j)}^2\le\delta\eta_{s(j)}$.
This is precisely the input price for the
[steps of the trail](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/NumberTheory/Transcendence/PeriodBounds/HodgeBounds/Lane.lean#L56-L74)
in [the paired loop](../SectionConjecture/LogBound/CalibratedSides/Loops.lean#L41-L57).
There is no second choice of amplitude after $\delta$. For several
fixed requirements take the minimum of the finitely many positive
$\delta$'s for the price comparison.

Some estimates are only eventual on $\mathcal U$ at each fixed
accuracy. A strictly increasing sequence need not preserve such a
statement. For example take a free ultrafilter containing the evens
and a subsequence of odds. For every $n$ include in the retained
condition `keep n i` the [profile](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/NumberTheory/Transcendence/PeriodBounds/HodgeBounds/ProfileBounds.lean#L48-L54)
and [external mark](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/NumberTheory/Transcendence/PeriodBounds/HodgeBounds/FixedScaleAccuracy.lean#L87-L91)
estimates at accuracy $1/(n+1)$, on the finitely many compact
charts, with the fixed normalized width and clearance bounds.
The clearance is available since the
[sampled vertices](../manuscript/trmark.tex#L163-L186) have
distance at least $e^{-O(k_i)}$ from the punctures. For fixed $n$
this is an allowed additional condition. At index $s(j)$ all
conditions for $n\le j$ hold. The chosen points may vary with $j$
because the compact-chart bounds are uniform. This gives the two
little-oh statements along the retained sequence without exchanging
the ultrafilter limit and the choice of a moving precision.

This verifies the compatibility of the prices and the choice of
amplitude. The coefficient identities for the actual loop gates,
the finite realizations, and the display and reading requirements
in [the open construction](../SectionConjecture/LogBound/TorusSelection/MeasuredLists.lean#L49-L94)
are further obligations.
