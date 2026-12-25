# A common choice of embeddings and phases

[The selection argument](../manuscript/trsync.tex#L1-L49)
starts with one adelic law for each fixed arithmetic stage. Its
application needs one sequence of data, arbitrarily high successful
replicas, and a private phase which may be chosen **after** the
geometric construction. There is a failure mode even for arbitrarily
small expected errors. We spell it out and check the order that
excludes it.

## 1. One geometric functional

Use the [field limit](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/The-p-adic-Schanuel-conjecture-December-11-2026/build/main.tex#L4276-L4339).
The arrays initially have algebraic coordinates. For a fixed nonzero
array, extraction at a nonzero entry and collapse of all legs to
one position bound the value uniformly over the conjugates. Take
rational positions, including positions subject to the prescribed
coincidences. For each array only finitely many rational primes
can contribute nonzero log norms outside the specified places.
The weights over each old place sum to its weight. Thus at fixed
array the [bridge](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/The-p-adic-Schanuel-conjecture-December-11-2026/build/main.tex#L4211-L4229) passes to the limit. The operations
with spectator legs follow by taking all finite spectator formats
in the countable list. The closed inequalities on the joint
embedding and array coordinates use exponentials at zero. Extend
by movement in the positions and by the exponential continuity
estimate at fixed format in the local coefficients.

This distinction matters for increasing dimensions. Apply the
result for **all** algebraic arrays to the array required at each
finite cloud index. Pointwise convergence along the field exhaustion
for a fixed array would give no estimate on a diagonal of growing
arrays. The deterministic geometric functional stays on algebraic
tensors. The local operations may have completed inputs. In particular
the prescribed rotations may enlarge the data field and permute the
sectors, as in [the product calculation](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/The-p-adic-Schanuel-conjecture-December-11-2026/build/main.tex#L6857-L6867).

For disintegration it suffices to have the local inequalities almost
everywhere under the original joint law. Restricting to an event of
positive probability preserves this. There is also an
[everywhere defined kernel](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/NumberTheory/Transcendence/PeriodBounds/FieldComparison/PlaceLimits.lean#L438-L471)
whose conditional supports stay in the joint support. In either
form include [the support condition](../SectionConjecture/LogBound/RowLaws/Support.lean#L74-L100)
among the successful tests. At infinity one may work with either
orientation of $i$ by conjugating the embedding and its functional
together. The fixed embedding on the ground field is imposed on
the correctly oriented part.

## 2. Coupling the laws

At fixed $k$ include in the base of
[the orbit lemma](../manuscript/choiceorbit.tex#L10-L35)
the alternative, the full embedding at infinity, a full embedding
for each receiver, and the ordinary angles, including $\Delta$.
Use the joint law of the manuscript with the working event already
imposed. Extending an embedding to the algebraic closure only refines
its finite cylinder. These are countably generated probability spaces
with separable $L^1$. For any given family of local laws the prices
at cloud index $B$ can now be sampled conditionally on this base,
using the [kernels of the required charges](../SectionConjecture/LogBound/RowLaws/Parameters.lean#L38-L80).
No independence across different $B$ is needed. This proves that even
the full embeddings can be fixed throughout the selected sequence.

Here is a stronger existence check if one is also free to choose the
family of local laws. Write $P_t(U;x)$ for a log price at charge $t$
and positions $x$. Take

$$
P_t(U;x)=tP_1(U;x/t).
$$

The movement, operation cost and upper bounds rescale. Apply the
unit bridge at gap $g/t$ and multiply by $t$. Homogeneity preserves
the same geometric functional and the last loss becomes
$t^2(\log 2)\log D/(2g)$, as required. This is an instance of
[scaling the conditional support](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/NumberTheory/Transcendence/PeriodBounds/ExactCosts/Charge.lean#L59-L104)
and [the bridge](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/NumberTheory/Transcendence/PeriodBounds/ExactCosts/Charge.lean#L108-L142).
Include the unit samples in the base, one at infinity and one for
each pair of receiver and retained charge index, conditionally
independent given the embeddings. Use them for every $B$ at charges
$B^{-1/2}$ and $k^a B^{-1/2}$, respectively, and dilate positions
and values by $n^{-1/2}$ for replica $n$. Each one-index law is the
desired one. In any **one** use of the bridge all places use the
same charge. Comparing different charges with the common geometric
target is a further step. The prescribed family case in the preceding
paragraph needs no such choice of the family.

## 3. Scope of the exceptional sets

* Fix the [algebraic rows and the full list of markings](../manuscript/trchoice.tex#L378-L421)
  before the samples. A mean bound for each of $m$ tests cannot be
  asserted for an adaptive choice at the same cost. On $m$ equal
  cells take the indicators of the individual cells. Each mean is
  $1/m$ and the maximum has mean one. Here the full-fibre tests
  average over markings in the prescribed indexing. A permutation
  of this indexing is harmless.
* For a nonnegative loss at one receiver integrate out all other
  conditional kernels first. This is the
  [receiver projection](../SectionConjecture/LogBound/RowLaws/Original.lean#L30-L47).
  The density cost is the reciprocal of the probability of that
  receiver's event at the given alternative. It is finite for this
  fixed $k$ and uniform in the alternative by the
  [density bound](../manuscript/trperiod.tex#L532-L569).
  In particular it does not shrink with the adjoining of higher roots.
  For the working event at infinity divide by its **joint** probability.
  Retain the original average over the alternative and $\Delta$ in
  the trace calculation. A lower bound on the mass of the working
  event conditional on each alternative is unnecessary.
* The [finite-hub suprema](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/The-p-adic-Schanuel-conjecture-December-11-2026/build/main.tex#L6791-L6812) are measurable by countable
  dense sets, approximation of local coordinates, and convergence of
  the series. Use the algebraic product of all prescribed sectors in
  the preceding expectation. The [ordinary units](../manuscript/resgrid.tex#L220-L242)
  are actual choices for the finite lists at a successful index,
  after this probabilistic step. All rows at the same receiver use
  its one tuple. The pointwise upper bound applies to the remaining
  admissible specializations. Count undefined evaluations as failures.
* For each fixed replica the
  [template probabilities](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/NumberTheory/Transcendence/PeriodBounds/FlagTests/TemplateSelection.lean#L50-L75)
  tend to one. At fixed $k$ the ratio of charge to step is bounded,
  and the preceding conditioning costs are finite. For countably
  many such tests one can retain increasingly many on an ordinary
  subsequence by the finite intersection property, with total error
  for the first $b$ tests and replicas below $1/b$ at step $b$.
  This also works from convergence on the same free ultrafilter.

Consequently the [estimate needed](../manuscript/trsync.tex#L51-L98)
from the row bounds is a bound on $\sup_j\limsup_B$ of the failure
probabilities. It gives the orbit lemma for all sufficiently large
$k$. There is no use of $\limsup_B\sup_j$, which could be one even
if the former vanishes, as seen from $1_{j\ge B}$.

## 4. Why the subsequence precedes the final ultrafilter

On a circle enumerate the finite unions of rational open arcs of
measure below $\varepsilon$, repeating each infinitely often.
For any finite set of points infinitely many events contain them all.
Thus some free ultrafilter makes **every point** belong to the failure
event on an ultrafilter set. Small integrals alone would allow total
failure for fixed phases.

The [proof in the manuscript](../manuscript/choiceorbit.tex#L38-L89)
records a stronger event. For the irrational translation $T$ on the
private torus and a uniform initial point $\omega$, record a one
at replica $j$ if every prefix of the orbit has failure frequency
at most $\tau$. With $f=1_F-\tau$ and $M_N$ the largest sum on a
prefix of length at most $N$, including the empty prefix,

$$
 f1_{\{M_N>0\}}\ \ge\ M_N-M_N\circ T.
$$

On the indicated set use $M_N=f+M_{N-1}\circ T$, and outside it
use $M_N=0$. Integration bounds the probability of any bad prefix
by $m(F)/\tau$. Each fixed bit therefore has limiting lower success
probability at least $1/2$.

Take simultaneous weak-star subsequential limits of the countably
many conditional string-cylinder probabilities on the enlarged base
times $\omega$. This is possible by $L^1$ separability. On removal
of a single null set they are consistent probabilities and determine
a measure on strings. For each cylinder and each integer $N$, test
its limit against the indicator of the measurable set on which the
cylinder has probability zero at all indices past $N$. The limit is
zero almost everywhere there. Therefore every positive cylinder at
almost every base point can actually be realized at arbitrarily late
indices. The mixture assigns mass at least $1/2$ to each tail union
of successes, hence also to their decreasing intersection. Select
a base point, an initial phase, and a conditional support string
with infinitely many ones. Realize successively longer prefixes at
strictly increasing indices.

Now take **any** free ultrafilter on this subsequence. For a successful
bit, the orbit iterates failing on an ultrafilter set have frequency
at most $\tau$ on every prefix, by finite intersection on that prefix.
Equidistribution gives lower frequency at least $m(G_j)$ in any open
$G_j$. Thus if $m(G_j)>\tau$ one fixed iterate in it succeeds on an
ultrafilter set. No measurability of a limiting failure set is needed.

Finally the whole-torus failures are excluded by any one successful
bit. This fixes the thermal data before forming the grids. Choose
the common generic limits across the sequence of grids, then the
finite meshes and realization thresholds. The bit set is unbounded.
Choose a bit above the thresholds and use the
[open set of geometric successes](../manuscript/trsync.tex#L133-L164)
at that bit. The private phase thus obtained can be used for both
comparisons. In particular the nonprivate angles in the later geometric
instructions were already fixed with the base. The
[thermal cloud and price identifications](../SectionConjecture/LogBound/ThermalSamples/Grid.lean#L74-L87)
respect this order. This verifies the selection step conditional on
the stated row and geometric estimates.
