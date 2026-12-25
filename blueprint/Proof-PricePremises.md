# Three qualifications to the row comparison

The estimates here are for the expressions and the places in the proof.
There are problems with taking the shorter explanations in the addendum
as implications about arbitrary expressions or arbitrary majorants. We
give tests for those implications, then the hypotheses actually available
and the resulting bounds. The [row estimates](Proof-RowEstimates.md)
record the other entries in the calculation.

## 1. Which parameter multiplies the determinant?

In [the addendum's row reduction](../manuscript/Addendum-Sections-covers-and-abelian-logarithms.tex#L1244-L1266)
the change for an invertible left multiplication by $g$ on $d$ rows is
$$
              \frac{\beta}{d}\log|\det g|_v .
$$
Here $\beta$ is the **local** functional parameter. It is
$\lambda$ at infinity and $\lambda_p=k^a\lambda$ at the
receiver, even though the cloud **positions** use $\lambda$ at
both places. See [the parameter convention](../manuscript/trmark.tex#L68-L83),
[the scalar rule](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/The-p-adic-Schanuel-conjecture-December-11-2026/build/main.tex#L4507-L4516) and
[the row rule](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/The-p-adic-Schanuel-conjecture-December-11-2026/build/main.tex#L6053-L6064). For instance $g=pI$ with
$|p|_p=1/p$ has change $-\lambda_p\log p$ at the receiver.

Write $g_\epsilon=V_J^{-1}(C_J^{-1}\otimes 1)H^{-1}G_\epsilon^{-1}$
in the addendum's notation. Only the shear changes and its
determinant is one. Thus the two changes are **equal at each
finite index**, including in the receiver units. The coefficient
in front of the difference remains $q_0P_0$. It counts the
equations and two output rows, and the windows. There is no
division by the number of equations. A pair of single leaves
already has $q_0=2$, before any clipping.

## 2. Bounding the individual scores, including discarded columns

The [lower estimate on the pivot block](../manuscript/Addendum-Sections-covers-and-abelian-logarithms.tex#L1368-L1377)
requires a bound on the scores of the actual columns. The order
interval containing the output is insufficient. For $B>0$ the
expression $X\vee X[-B]=X$ has a presentation with scalar row
$[1\ 1]$. Either column is an allowed pivot. The second has
score $-B$, even for $X$ the baseline and the output in a fixed
strip. The point of this example is the inference about pivots.
The volume of the join still has the asserted lower bound.

For [the actual discretization](../manuscript/trmean.tex#L90-L108)
use units of $R_*$. Write $H=C_2$, $d'$ for the maximum number
of chord nodes on a branch, $M$ for the largest absolute strike.
The shift of a child on the mesh is either $ux$ or $(u-1)x$,
where $0\le u\le1$ and $|x|\le2H$. A clipping guard keeps
the previous expression and adds copies of the baseline with
scores $\pm H$. A new baseline has no shifts inherited from
inside the guard. Every occurrence of a leaf therefore has
absolute score at most
$$
                         H+2d'H+M .
$$
This also bounds either fill. It holds before removing any
redundancy and before choosing a pivot. Changing the order of
operands puts the single strike on the new second operand.

For [the recursive compiler](../SectionConjecture/LogBound/SignalTerms/Tree.lean#L29-L54)
the node widths are $H$ and $M_1+M_2+\delta$ with $M_1,M_2$
the widths of the two children. The
[mesh and guard](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/NumberTheory/Transcendence/Schanuel/Pairing/Evaluation.lean#L51-L85)
use shifts of magnitude at most the parent width since
$\delta\lceil(M_1+M_2)/\delta\rceil\le M_1+M_2+\delta$.
Use the sum of node widths on a path and the strike in place
of the preceding bound. The tree size is bounded before the
analytic choices, so this gives the same $O(R_*)$ in raw units.

It now follows from projection to the identity pivots that
$v(T)\ge -C R_*$. For the upper estimate the same score bound
applies to **every** block, as required by
[the operator norm calculation](../manuscript/trmean.tex#L276-L307).
There is no dependence of the estimate on how many high level
markings were used in the mean.

## 3. The receiver needs local estimates in addition to the sum

In [the verification of §23.4](../manuscript/Addendum-Sections-covers-and-abelian-logarithms.tex#L1416-L1434)
the four aggregate bounds are shorthand for the estimates
from the construction. The sums alone cannot give all three
conclusions. For instance a nonnegative slope $k$ supported at a
place of weight $1/k$ has weighted sum one. At this particular
place the ratio to depth $k^s$ is $k^{1-s}$. This does not give
a pointwise small error. Similarly the common bound involving
$h_b$ does not imply the smaller bound needed for the arc at
infinity. One must also separate the shallower time variable
from the other directions before dividing slopes by depths.

Here is the extra information used in the proof.

* For ordinary rows use the integrated bound and pay the
  reciprocal record mass once. For the arc the moving centre
  is fixed before the sample. The expansion for the truncated
  designated inverse replaces the moving height term by a
  polylogarithmic loss. At the specified prime its constant term
  is the origin in the chart and its positive-degree coefficients
  are small enough for the fixed inverse disk. This gives zero
  slope in time. See [the substitution estimate](../manuscript/trchoice.tex#L52-L60)
  and [the origin calculation](https://github.com/AnabLab/section-conjecture/blob/59f8325850eddb4ba3609cb444ef83b4210ebd7e/blueprint/Proof-RootCharts.md).
* At other places the relative expansions require the
  [centre bounds](../manuscript/fxgrid.tex#L70-L107) and
  [the logarithmic and Taylor estimates](../manuscript/fxgrid.tex#L118-L170).
  In the middle step a factor $(1-t/(1+\theta))^{1/N}$ may
  incur a slope where $1+\theta$ is small, including at an odd
  prime. The weighted cost of the denominator is at most
  $h(1+\theta)$ by the product formula. It is fixed before this
  limit. At the selected prime $|\theta|_p<1$, so this
  denominator is a unit there.
* The digit and centre costs in the two final gates belong to
  the ramp. The exponents of time are nonnegative in the
  monomials. At the receiver the units and the local estimates
  of [the two transports](../manuscript/trchoice.tex#L73-L88)
  give zero additional time slope, only nonnegative error powers
  and pole order $O(D_{\rm Tay})$ in ordinary time. For rooted
  time this last bound is on $m_t/e_t$. The pole multiplies the
  extra depth in an **upper** estimate. Since
  $\lambda D_{\rm Tay}/R_*\asymp k^{-9}$ and $T_*-c_*$ is bounded,
  its normalized cost is $O(k^{a-9})$.
  [The radial cutoff](../manuscript/trchoice.tex#L274-L282)
  for the remaining terms therefore gives a pointwise bound at
  the marked place. It does not require conditioning again.

This supplies the hypotheses used in
[the three comparisons](../manuscript/trchoice.tex#L254-L282).
In particular the high ramp slope at infinity contributes
$k^{1-a_-/2-s+o(1)}$, and the time slope contributes
$k^{-a_-+o(1)}$. The specialized error at $p$ is at most a
constant times $k^{a-s+6a_++o(1)}+k^{a-1+o(1)}$.

## 4. How much margin survives?

Set $\delta=\lambda_0/16$ as in
[the exponent choices](../manuscript/trperiod.tex#L432-L442).
They imply $2\lambda_0<a_-/2$ because $\tau_1=a_-/10$
and $(1+C_1)\lambda_0<\tau_1/4$. Even charging twice the
window exponent in [the combined estimate](../manuscript/trchoice.tex#L284-L315)
leaves
$$
   3\delta-\min(a_-/2,2\lambda_0)=-29\lambda_0/16.
$$
At each fixed list depth $m$ this allows a bound $D_m k^{-\lambda_0}$
for all sufficiently large scales. Include the entire finite
program count and inverse box bound in $D_m$, then impose
$D_m k^{-\lambda_0}<(m+2)^{-3}$ by delaying this depth.
[Eventual admissibility per list](../SectionConjecture/LogBound/RowAssembly/Levels.lean#L104-L112)
permits this. The
[selection estimate](../manuscript/trsync.tex#L68-L110)
takes the cloud limit at the fixed scale.
No uniform assertion along arbitrary simultaneous growth of the
list depth and scale follows from the exponent computation.
