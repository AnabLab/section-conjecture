# One family for the five comparisons

This checks the passage from the local bounds to
[Theorem 19.1](../manuscript/trlist.tex#L13-L38).
In particular, there are two exact identities at different stages and
a third comparison with an error. The determinant corrections cancel
at a finite cloud index. The factor $q_0P$ and the four preserved
distances are identities in the cloud limit. The comparison between
places has an arbitrarily small fixed error and an error tending to
zero with the arithmetic scale.

## 1. Common data before specialization

Fix reading time $t$, the requested tolerance $\tau_0$, and the
depth interval given by the simultaneous depth estimate. Use
$K$ for the arithmetic scale here to distinguish it from the cloud
index $B$. Write $R_*=K\sqrt{\log K}$. At paired replica $n$ the
position unit is $\lambda=(nB)^{-1/2}$ at both places. Changing
the local parameter at the receiver to $K^a\lambda$ has **no**
effect on this position. In [the paper units](../manuscript/trmark.tex#L68-L83)
the distance is $\sqrt2\,d_{\rm raw}/(T_{\rm cap}R_*)$ with
$T_{\rm cap}=1/2$. If the $\sqrt n$ dilation is undone the divisor
becomes $\sqrt{n/2}\,T_{\rm cap}R_*$. In particular for $n=2^{m+3}$
it is $2^{m/2}R_*$. The
[real-copy form](Proof-ReceiverUnits.md) uses $w=\sqrt K$, parameter
$w/2$ in the raw count and exponent $m+4$. It gives the same divisor
and physical temperatures.

For each centre $e$ use the entire population
$\mathcal I_e$ of [lifts, markings and windows](../manuscript/trlist.tex#L45-L94).
The fibre degrees are constant. Every geometric reading at a lift
therefore has the prescribed weight when repeated over its markings
and windows. Use one fixed law at infinity and one receiver law
per request. The common geometric family, including the weights,
must agree across all requests. The bijection from common to arc
at the receiver may depend on the request.

Retain the [finite menus](../manuscript/trchoice.tex#L378-L421)
with both orders of each test. Include the full set of geometric
comparisons on the same representatives, including all relevant
mutual distances. By [selection](Proof-OrbitLaw.md) the thermal data
and ordinary angles precede the grid, and there is a successful
replica above the resulting finite thresholds. This use needs
success at arbitrarily large replicas. Pointwise success for each
test with a separate replica would be too weak.

## 2. Geometry at infinity

For a temporary vertex change $b_j$ an edge becomes
$b_{j+1}T_jb_j^{-1}$. Apply the changes to the inserted operators
and the reverse route as well. Internal factors cancel in the product.
The [joint marking convention](../manuscript/basischange.tex#L35-L107)
leaves the main relabeling acting also on the references. Keep
the actual cyclotomic generator and dual convention throughout.
A word with an intervening shear need not be the inverse pair
of the two bare routes. The [calibration](../manuscript/trcal.tex#L130-L189)
uses the actual representatives at this stage. For the subsequent
change of subtraction coordinates the bounded borrow estimate
concerns the complex measurement. It gives no exact relabeling
through a nonadditive digit split.

Attach the stationary scalar preparation before sampling. In a
product evaluate the factors at the **same** sample index and
angle. Products of independently sampled arrays need not give the
array of a product. Include the passive coordinates in the register,
except for the fixed external factor carried through the
[window operation](../manuscript/trwindow.tex#L229-L265).
In detail:

* For finite presentations, when passing to a subquotient of the
  join, the two earlier parts may be killed separately. This gives
  containment in the direction that bounds the sum of the directed
  increments on the subquotients by the total increment. Reverse
  the operands and integrate. Thus the mean squared cost over the
  $P$ windows is at most the squared cost on the full register.
* Processing one tensor slot last gives the window of a product
  with a fixed spectator. Use [product interchange](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/Adelic-comparison-for-tensors-and-Hodge-filtrations-December-11-2026/build/main.tex#L2869-L2887)
  and [the corresponding extension at the receiver](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/The-p-adic-Schanuel-conjecture-December-11-2026/build/main.tex#L4650-L4684).
  At fixed $K,n$, $P$ is bounded through the cloud limit, so
  contraction with the fixed dimension ratio permits passage to the
  completion. Operators acting identically at each frequency commute
  with windowing by preservation of its two defining subspaces.
* Use separate isometry and the triangle inequality to replace factors
  one at a time. A scalar shift by $a$ in each slot produces a shift by
  $2a$ in the product. Adding squared replacement costs would require
  additional centering information. The argument here allows an
  arbitrary joint state in each register.

For a private phase let $b(\omega)$ be the boundary error in root
mean square over the population and sampling circle. The
[array comparison](../manuscript/arrayrot.tex#L20-L75),
contraction and [disk recovery](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/Monodromy-and-algebraic-relations-among-periods-December-11-2026/build/main.tex#L8619-L8650) give a window error
bounded by
$b(\omega)+\epsilon_1+\epsilon_1+\epsilon_2+o(1)$.
The two terms with $\epsilon_1$ account for the inner oscillation and
the centre. For a fixed finite list of $N$ groups and boundary
allowance $\epsilon_1$, requiring each integrated root mean square
below $\epsilon_1/(2\sqrt{N+1})$ makes the union of boundary failures
have measure below $1/4$ by Markov. One can first reserve this slack
when selecting the preparation accuracy. The count here is of groups
whose errors already average over all markings. There is no factor
equal to the number of lifts, markings or windows. Continuity gives
the required open set, and the fixed orbit iterate supplied by the
selection is available in it.

Apply the last gates to both entries of the window estimate.
On the geometric product the
[scalar endpoint comparison](../manuscript/trwindow.tex#L310-L356)
costs at most $\epsilon_3+o(1)$. Thus
$3\epsilon_1+\epsilon_2+\epsilon_3+o(1)$ suffices in root mean
square for the actual windows with the prescribed passive factors.
These factors cancel in a comparison between two arithmetic operands
by separate isometry. No product structure of an individual window
has entered.

## 3. Exact matching at the receiver

For the matched tests on the retained cloud indices choose
[one unit tuple per receiver](../manuscript/resgrid.tex#L212-L242)
within $1/B$ of the required values for the whole finite list.
This includes the common versions of the negative internal rows.
The positive upper estimate on the arc permits the subsequent
specialization of time and errors. For a prescribed qualifying
tuple the same argument uses its stated tolerance.

The [identification on the perturbation disk](Proof-InternalSpecialization.md)
gives a bijection $\phi_\nu$ from common to arc, extended by the
identity on windows. Its applicability to one tuple for all the
rows matters here. Before the two final steps in $w_0$, including
$w_0=2$, the scalar parameters coincide. Changes of roots at
intermediate steps cancel. Shared roots and the same unit on the
duplicated sublist give the graph identity. On the polynomial
wire the change is on the entire polynomial, with the prescribed
twist. The translated evaluation condition becomes a constant
condition at the chosen levels. Indeed changing an evaluation
vector by a multiple of $2^{\ell'-\ell}$ cannot change the value of
$2^\ell Q$ modulo $2^{\ell'}$ for integral $Q$. See
[the flag checks](../manuscript/trwindow.tex#L359-L390) and
[the polynomial basis conversion](Proof-PolynomialCoordinates.md).

At the middle endpoint change the root to that at the final endpoint.
The [two steps](../manuscript/pocode.tex#L316-L361)
become $LT_1$ and $T_2L^{-1}$ in this order, with the same $L$
on the two lists because no input involves $\log w_0$.
On the expanded register the changes act identically on the
spectator modes. The second step now has identical endpoints and
germs, hence is exactly the identity. For the first step the operator
and its inverse have integral coefficients in the group algebra of
the indicated joint label permutations. The reexpansion factors are
integral in both directions since the endpoints are units. The
[generator check](../manuscript/pogate.tex#L63-L128)
uses joint action on the graph. Acting independently on the two
copies there could fail to preserve it.

For each of $\Lambda,E,F,V$ use the
[tapped generator](../manuscript/pogate.tex#L8-L60).
The mode matrix in one summand transposes to the origin, and the
inverse permutations act on the taps. Adding the identity branch
bounds the directed increase at zero by the cost of a shared cloud
tag, $O_{K,n}(\lambda)\log(1+\#\Gamma)=o_B(1)$, where here $\Gamma$
is the permutation group. The inverse operator gives the reverse
increase. Both vanish in the cloud, so the two first moments of
opposite signs force zero distance. By isometry the distance
**to** each of the four references is unchanged for every point.
No assertion that the gate fixes the moving point is needed.
The preceding identification carries $V_\nu$ to $V$.
Accordingly one can read all five distances at the full arc point
for this $\nu$ and use the bijection for the four common ones.

## 4. Both signs in both orders

Take the finite approximations on the full registers, using
[the wire presentations](Proof-TemplateProducts.md).
For each ordered comparison keep the same trees and last gates
at every strike. At strike $q$ lower every leaf of the second tree
and its upper fill by $q$. In reverse order first swap the operands
and invert the identification of present registers. Use fresh
columns for occurrences, but the same prescribed gate data.
The split upper bounds are needed before the last gates. Acting
by the same last gate on the bound preserves the upper inequality
and the frequency splitting.

Let $C$ be the scalar equation and output matrix, $V$ the diagonal
matrix of leaf gates, and $H$ the last gates on the two outputs
extended by the identity on equations. Write $G_\epsilon$ for the
output shear adding $\epsilon Q$ times the second present to the
first. The unscored matrix is
$[G_\epsilon H(C\otimes 1)V\mid HD]$.
In particular the independent fills $D$ are **outside** the shear.
The scalar equations and output are jointly onto by induction on
the trees. At a meet one can prescribe the two branch outputs by
their difference and the retained output. At a join choose one
output zero. Thus [the same pivot positions](../manuscript/flagpivot.tex#L28-L111)
work for both signs. Invert those columns before inserting the
scores. The change on rows has determinant independent of $\epsilon$.
For the correction use the local parameter $\beta$ at that place.
It cancels in the difference already at fixed $B$ in the hub limit.
In the negative matrix $H^{-1}G_0^{-1}HD=D$, so neither last gates
nor the identification occur.

In the cloud the [flag calculation](../manuscript/trmean.tex#L137-L184)
keeps the joint past unchanged, modifies the first present, and
leaves the entire remainder equal to the fills. Indeed the independent
fill inputs alone give one containment and the split upper bounds give
the other. The modified fraction is $1/(2P)$ of the output. The
equations cancel, and the ratio of all rows to output rows is
$q_0/2$. Thus for the directed increment
$F(q)=q_0P(v_+-v_-)$. At fixed $K,n$ one can retain constant $P$
on the cloud. For a given comparison the program and hence $q_0$
are shared in the population. If using distinct formats, first
separate them into the bounded list of comparisons with fixed format.

For the $H$ reading copy the **internal** negative program to the
common chart, including the scalar preparation, scores, pivots and
fill instructions. It can be a different test from any of the four
original common tests. At the receiver an arc index $x$ must use
the common negative value at $\phi_\nu^{-1}(x)$. Merely pairing
array positions after a nontrivial permutation could fail even for
two entries. This gives $u^-_{\mathrm a,p}=u^-_{\mathrm b,p}$
for the two population means in units of $R_*$.
At infinity [continuation permutes the entire list](../manuscript/trmean.tex#L205-L276).
Consequently the finite mean, with the common negative instructions,
is a single plurisubharmonic function. The
[trace estimate](../manuscript/fulltracebody.tex#L13-L28) applies
to the positive part **after** this average. Integrate over the choice
of label and $\Delta$ before fixing the ordinary angles.

Write $E^+$ for the shared numerical target of the arc positive
row. Expanding the difference of directed increments before restoring
$q_0P$ gives

$$
\begin{aligned}
&(u^+_{\mathrm a,p}-u^-_{\mathrm a,p})-
 (u^+_{\mathrm a,\infty}-u^-_{\mathrm a,\infty})\\
&=(u^+_{\mathrm a,p}-E^+)+(E^+-u^+_{\mathrm a,\infty})\\
&\qquad +(u^-_{\mathrm a,\infty}-u^-_{\mathrm b,\infty})
 +(u^-_{\mathrm b,\infty}-u^-_{\mathrm b,p}).
\end{aligned}
$$

Use the positive part on the first and third terms and absolute
values on the others. The third term has precisely the sign required
for the trace. Reversing the operands changes the directed program
and leaves these signs unchanged. For the other four tests use the
absolute errors at both places for both signs. The
[row bounds](Proof-RowEstimates.md) allow the factor $q_0P$
on the resulting mean. There is no second sum over windows.

## 5. Integral, tails and allocation

Set $x=q/R_*$ and $f(x)=F(xR_*)/R_*$. By
[the relative law](../manuscript/trmean.tex#L5-L19) and the distance
divisor in §1,

$$
\int_0^\infty(f_{12}+f_{21})\,dx
=\frac{d_{\rm raw}^2}{2R_*^2}
=\frac{T_{\rm cap}^2}{4}\,d^2=\frac{d^2}{16}.
$$

With both strikes and increments instead in units of the **distance
divisor**, the integral is $d^2/2$. This explains the change of
constant. A finite population mean commutes with the integrals.

At fixed presentation accuracy choose $M$ by the
[quadratic tails after the last gates](../manuscript/trmean.tex#L112-L133).
Suppose each direction has mean discrepancy at most $\eta$ at
mesh points, in the required sense, and every point of $[0,M]$ lies
within $\eta$ of a mesh point. Each normalized function is
1-Lipschitz, so the discrepancy is at most $3\eta$ throughout,
also for a one-sided comparison. The integral error over both
directions is at most $6M\eta$. Add the two places' tail allowances,
multiply by 16 in the paper units, and take a square root using
$(\sqrt a-\sqrt b)_+^2\le(a-b)_+$. The cutoff precedes the final
mesh tolerance. There is no need for a cutoff uniform in the
presentation accuracy.

With $\sigma_0=\tau_0/100$, take the final root mean square error
from this integration at most $\sigma_0$. Contraction of the full
approximations followed by replacement of two operands at each
place costs another $4\sigma_0$. Representation and geometric
measurement at infinity cost at most $2\sigma_0$ together, with
the earlier individual allowances chosen correspondingly small.
This gives [the stated total](../manuscript/trchoice.tex#L425-L452)
of $7\sigma_0+o(1)$. The order is the hub limit, then the cloud
limit at fixed stage and replica, then the arithmetic scale limit.
The comparison of $H$ is an upper bound at the receiver. The four
others are absolute comparisons on the common family and admit
the exact receiver identification from §3.

This argument uses the local price, trace, tail and calibration
estimates on their stated domains. It checks their simultaneous use
in the natural-language proof. In Lean the
[measured leaf](../SectionConjecture/LogBound/RecoveredTables/Registered.lean#L62-L75)
still needs actual registers, prices at the chosen phases, the
identifications and quantitative estimates in the specified order.
