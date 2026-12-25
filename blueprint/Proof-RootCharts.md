# What continues across the cusp and which costs stay uniform?

This supplements [the fibre calculation](Proof-MarkedFibres.md) and
[the displacement calculation](Proof-Displacement.md). There are three
different assertions to verify in [Appendix C](../manuscript/trradius.tex)
and [§23](../manuscript/trchoice.tex#L30-L106).

- The *markings* at two centres correspond even over the normalized origin.
- A growing Taylor order multiplies only controlled losses.
- A time slope of zero at the selected prime survives the substitutions and both
  scalar corrections.

All three follow with the choices in the manuscript. The estimates below
use the pinned inputs. In particular, treating the entire moving system as
a dyadic Kummer calculation would give an unjustified integrality claim.

## 1. The origin of the normalized cover

Use [the fixed spread and paths](../manuscript/trmark.tex#L93-L218).
The sampling variable is ordinary for the frame torsor. The system exists
[over its lifted zero section](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/Monodromy-and-algebraic-relations-among-periods-December-11-2026/build/main.tex#L4399-L4408). The
[Laurent calculation with the flags](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/Monodromy-and-algebraic-relations-among-periods-December-11-2026/build/main.tex#L4828-L4867) is a different
operation. In the line coordinate at each vertex, exclude the other
punctures in advance. At the cusp take roots of order divisible by the
inertia orders. The base with its ordinary parameters is regular. The
[normalization after this operation](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/Monodromy-and-algebraic-relations-among-periods-December-11-2026/build/main.tex#L7312-L7326) is finite étale
through the boundary by the characteristic-zero root calculation and
purity. This makes no assertion about good reduction at a residue
prime dividing the order.

Use the finite product of full frame covers and write the integral maps
in those frames. A fixed change between commensurable lattices can use
a fixed number of further digits. This avoids requiring every change
of quotient basis to lift to an automorphism of the whole diagram.
The maps are locally constant in flat frames. Write $e_0$ for a fixed
initial root order, $e$ for the full order and $E=e/e_0$.

Here are details about the domain of continuation in
[the one-variable argument](../manuscript/trradius.tex#L36-L108)
and [the line restriction](../manuscript/trradius.tex#L112-L206).

1. Above a bottom marking the successive groups for binary digits are
   elementary abelian and central in the residual quotient. Indeed
   $1+2^i X$ multiplies by addition of $X$ modulo the next level,
   and conjugation by a matrix congruent to 1 modulo 2 fixes this
   class for $i\ge1$. Use the maximum depth on the product.
   Given the quotient comparison, its equivariant lifts form a torsor
   under the central layer. In local trivializations differences of
   lifts lie in the layer and agree on overlaps by centrality. It is
   **this** torsor which the initial section glues to the trivial one
   over zero, as in [the pinned one-variable proof](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/Adelic-comparison-for-tensors-and-Hodge-filtrations-December-11-2026/build/main.tex#L15517-L15589).
   On a smaller closed disk use a closed inner disk and a closed outer
   annulus with overlap in the initial section.
2. The pushouts by a basis of characters recover the central torsor by
   their fibre product, as can be checked in a trivialization. On a
   rescaled closed unit disk each is a square root of a unit because
   the one-variable Tate algebra is principal. Normalize the unit to
   have constant 1. The nonconstant part has norm strictly less than 1,
   hence on radius $|4|_v$ has norm strictly less than $|4|_v$.
   The binomial series converges there, including at 2, since
   $|\binom{1/2}{j}|_v\le |4|_v^{-j}$. The root at zero picks the
   branch. This costs one radius factor per digit across all characters.
   Exhaustion gives the open bound.
3. Above the initial roots $\zeta_j$ with $z_j=\zeta_j^{e_0}$,
   take $u_i=\xi_i t$ and $\zeta_j=\eta_j^E t$. First continue
   on the $t$-disk, then take $t=s^E$ and $w_j=\eta_j s$.
   For a fixed Laurent degree $q$ the coefficient
   $$
   \sum_{E|I|+\sum J_j=q}a_{I,J}\xi^I\eta^J
   $$
   is finite because the negative powers have a common lower bound.
   Its Cauchy bound is uniform over the units by finiteness over the
   base torus. Dividing by a largest coefficient and reducing detects
   the maximum on some unit tuple. The residue field is infinite and
   these are distinct monomials in $\xi,\eta$, even if taking the
   $E$-th power on residues is inseparable. One may choose a different
   tuple for each $q$. Thus the generators on the punctured base
   continue, after clearing poles, by geometric decay on smaller disks.

There is a further step from this calculation to
[the comparison at zero](../manuscript/trradius.tex#L361-L385).
Take algebra generators of the **normalization** over the affine
root chart. Off the boundary its algebra is the pullback of the
original étale algebra, since the latter pullback is normal there.
Consequently each generator there is a finite combination of
continued generators, regular base coefficients and Laurent powers
of the roots. It has an expansion with exponents bounded below.
On the initial small disk its value on the chosen normalized branch
is regular through zero. By uniqueness of the Laurent expansion all
terms having any negative exponent vanish. The remaining power series
converges through zero with the same open radii, by Cauchy on the
smaller tori. The algebra equations, root actions and restriction maps
continue by the same identities.

The diagonal of the finite étale normalization is open and closed.
The whole root polydisk is connected in the rigid analytic sense
by exhaustion by nested affinoid polydisks with integral Tate algebras.
Distinct sections therefore stay disjoint even at the boundary, and
their number equals the degree. Every shifted lift belongs to one
section. Compatibility in towers follows by uniqueness, and the argument
uses one section for each repeated vertex. Meromorphic frame functions
can still have poles at zero.

For bottom radius $a\le1$ and $b$ further digits we can use
$r=(a|4|_v^b)^{e_0}$ in the original variables. Above $|z|<r$ the
condition is $|z^{1/e}|<r^{1/e}$. At a fixed odd prime $r=a^{e_0}$
works at all levels. The root itself can approach the unit circle.
At a nonzero point the jets only need a local branch on some nonempty
neighbourhood. The finite Taylor reexpansion between endpoints is a
polynomial operation.

## 2. Separating the Taylor losses from the offsets

In [the common height bound](../manuscript/trradius.tex#L231-L359)
take the maximum $M_v\ge1$ for the fixed bottom charts, including the
normalized equations for vertex coordinates, inverse Jacobians and
required units. The normalized weighted sum of $\log M_v$ is
$O(1+h(q))$ for the centre $q$ under consideration. The list here has
bounded length. The contraction proof uses radius $<M_v^{-4}$ at finite
places, with a fixed further power if needed for the units. The complex
implicit-function estimate uses a fixed constant and power. Above the
bottom level, §1 costs at most $e_0 b\log|4|_v^{-1}$ and at infinity
the normalized polydisk is simply connected. Thus the additional finite
sum is at most $e_0 b\log4=O(1+\log k)$.

At fixed $k,q$ the high charts, finitely many generators with poles
cleared and all necessary inverse Jacobians are integral outside a
finite set of places. Formal recursion there gives integrality at
every order. At the exceptional places use strictly interior radii,
with bounded total additional log loss by density, and Cauchy on
those radii. One can take a maximum over the full marking sets **in
the offset**. This gives a potentially large number at fixed $k$.
The cloud limit kills that number multiplied by $\lambda$. In particular
it is important that it is independent of all growing Taylor orders.

Two checks ensure this independence.

- A fixed vertex difference can be raised to a power of order $D_*$.
  At a finite place the normalized recursion for a fixed function
  vanishing at zero gives $M_v^{2d-1}$ in degree $d\ge1$. A term
  with $i$ direct inputs and $j$ unknowns of positive degrees summing
  to $d-i$ has bound $M_v^{1+2(d-i)-j}$. The linear term in the
  unknown has been removed, so $2i+j\ge2$. Include constant terms
  in the fixed bottom bounds. At infinity count weak compositions,
  costing $O(D_*+d)$ in log norm for fixed input dimension. This is
  applied to the [powers in the vertex change](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/Monodromy-and-algebraic-relations-among-periods-December-11-2026/build/main.tex#L7226-L7279) and
  [jet translation](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/Monodromy-and-algebraic-relations-among-periods-December-11-2026/build/main.tex#L7524-L7541). No high-level frame norm is
  exponentiated by $D_*$.
- For a divided derivative of order $i$ at the cusp, $z^j$ contributes
  $\binom ji z^{j-i}$, $j\in e^{-1}\mathbb Z$. At a finite place over
  $q_0\nmid e$ approximate $j$ by nonnegative integers in $\mathbb Z_{q_0}$.
  For $q_0\mid e$ the numerator bound and factorial valuation give
  $$
  \log^+|\tbinom ji|_v
     \le i\log |e|_v^{-1}+i\log(q_0)/(q_0-1)
     \le 2i\log |e|_v^{-1}.
  $$
  The weighted loss is at most $2i\log e$. At infinity use Cauchy on
  the relative circle of radius $1/2$ for a cost $O(i+|j|)$,
  with the negative part of $j$ bounded at fixed $k$. As
  $j_+\le(j-i)_++i$, all $i\le D_*$ fit one bound. The pole increases
  by at most $D_*$. The example $z^{1/p}$ shows why integrality of
  arbitrary moving jets at the selected odd prime cannot be assumed.

This gives the stated $O(D_*(1+h(q)+\log k))$ increase of the weighted
offset, besides the log of the mode counts at infinity. The base
slopes at the fixed odd place over $T$ are bounded independently of
$k$. The hypothesis on the centre is essential. Globally one sums
over places for **each** choice of translated centre and then uses the
uniform bound in the choice.

## 3. A substitution paying a positive old slope at time depth zero

Fix a common upper bound $r_0$ on those old base slopes at the selected
prime. For a moved coordinate use the analytic increment $f(Y,\Delta)$
of the fixed chart at the lift over $T$. Here $Y$ is the designated
group-coordinate increment. Also include relative increments of the
nonzero scalar functions. We have $f(0,0)=0$ and one coefficient bound
$\exp(Cd)$ in total degree $d\ge1$. Use the fixed scaling of
[the digit arc](../manuscript/trperiod.tex#L779-L855) before taking
the sufficiently divisible multiple. For any fixed $\eta>0$ we can
make **every** coefficient of its designated nonconstant part $b_k(t)$
at most $\exp(-C-r_0-2\eta)$ in norm. The factor $p^{c_1 d}$ in input
degree $d$ absorbs even the denominator $d$ of radial integration.
Truncation preserves the bound.

Put $Y=b_k(t)+\mathbf e_{\rm grp}$. Give the errors and $\Delta$ depth
$C+r_0+2\eta$ and $t$ depth zero. Each old degree-$d$ term of $f$
then has weighted norm at most $\exp(-d(r_0+2\eta))$. This pays
$\exp(r_0)$ for **every occurrence** of the old variable. The sums cost
nothing extra at a finite place, and each coefficient uses finitely many
terms because all increments have zero constant. A bound of 1 alone on
the new coefficients would not have paid the old slope. This proves
the time-slope assertion of [§23](../manuscript/trchoice.tex#L45-L60).
Convergence and analytic equality hold at the actual strictly positive
time depth and deep errors, by substitution on smaller closed disks.
The sampling and cusp variables are separate throughout.

At other places a slope $b_v$ controlling each new input in positive
degree and a fixed-chart bound $\exp(C_vd)$ allow depth
$b_v+C_v+r_v$ for old slope $r_v$. At infinity increase it by a
fixed $a$ with $\sum_{I\ne0}e^{-a|I|}\le 1/(2m)$ for $m$ substituted
inputs. Summing absolute values now costs at most
$\sum_{d\ge1}2^{-d}e^{-r_v d}\le e^{-r_v}$. The new input dimensions
are fixed. At finite places over $q_0$ the positive-degree arc
denominators up to degree $k^2$ admit the slope
$\sum_{j\le k^2}v_{q_0}(j)\log(q_0)/j$, because denominator $j$
first occurs in degree at least $j$. Its global sum is
$O((1+\log k)^2)$ by [the denominator estimate](../manuscript/trperiod.tex#L935-L948).

## 4. Which scalar estimate applies?

The large digit exponents and centres with nonunit constants go
beyond the hypotheses of [the general list of substitutions](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/The-p-adic-Schanuel-conjecture-December-11-2026/build/main.tex#L9791-L9834).
The needed input is the [cyclic-difference lemma](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/The-p-adic-Schanuel-conjecture-December-11-2026/build/main.tex#L9662-L9685) with
[its application to a monomial](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/The-p-adic-Schanuel-conjecture-December-11-2026/build/main.tex#L9745-L9769). Here is the check
for [the two lists together](../manuscript/pocode.tex#L363-L429).

For one monomial, the shear into the two output blocks is an additive
matrix with entries polynomial in the sheet index modulo $N_0$, of
bounded degree $d_0$. Zeros in unused positions and repetition in
separate positions preserve this property. A character of the shear
subgroup extends to the full additive group by divisibility of
$\mathbb Q/\mathbb Z$. Its values on the matrices are polynomial modulo
one of degree at most $d_0$. Thus the $(d_0+1)$-st cyclic difference
of *any* representatives is integral. For either sign the coefficient
of degree $h$ in $m^{1/N_0}$ has valuation at least
$-(5d_0+2)v_{q_0}(N_0)h/N_0$ on that eigenspace. Use the joint
projector, costing at most the log norm of the reciprocal group order
at fixed level. It is independent of replica multiplicity. At infinity
Cauchy on radius $e^{-1/N_0}$ gives slope $1/N_0$ besides a fixed-level
offset. At 2 this estimate controls the **product over sheets** without
requiring convergence of each individual radical on the enlarged disk.

If the ramp degree of $m$ is $l>0$, the ramp degree of that term is
$lh/N_0$. A nonzero constant $x$ with exponent $b$ in $m$ thus costs
at most $|b|\,|\log|x|_v|/l$ per ramp degree. Its weighted sum is
$2|b|h(x)/l$ by the product formula. For a series unit with constant 1,
a power with denominator dividing $N_0$ adds at most $\log N_0+\log2$
per order at 2 and zero at odd primes. At infinity take the relative
increments of modulus at most $1/2$. The log cost is bounded by a fixed
multiple of the absolute exponent. For a long product use the common
slopes at finite places and a smaller fixed polydisk with Cauchy on the
whole product at infinity. When taking a Taylor coefficient of a
monomial product, take the binomial of the total exponent. The order
cost is then paid once. The total $w_0$ exponent is bounded by a
constant times the ramp degree, up to the translation factors of
bounded exponent. [Reexpansion](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/The-p-adic-Schanuel-conjecture-December-11-2026/build/main.tex#L9234-L9267) uses powers of the
endpoint ratio of degree $O(D_{\rm Tay})$, with no inverse of the
difference of the endpoints. See also [the order bounds](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/The-p-adic-Schanuel-conjecture-December-11-2026/build/main.tex#L9930-L9947).

For the [actual digit terms](../manuscript/pocode.tex#L121-L189)
this recovers [the new costs](../manuscript/fxgrid.tex#L96-L171).
On the shared list $c=1/D_k$ enters a pure transport, with offset
$O((1+D_{\rm Tay})(1+\log D_k))$. In the final two steps the powers
of $c,w_0$ are $O(l)$, the digit exponent divided by $l$ is at most
$k^{1-a_-/2+o(1)}$, and the high powers of $t$ are nonnegative.
For the midpoint series factor out $1+\theta$ in
$1+\theta-t$. It is a unit at the selected prime. Its cost at any
other prime, including other primes above $p$, is included in the
global slope estimate.

At the selected receiver a shared argument has log norm at most
$-l k^{s-a}+O(l(1+k^{\tau_1}))<0$ eventually, with the deeper
bound at the initial ramp. This includes the nonunit shared constants
and the rounding error. The new large powers are on units or are
nonnegative powers of elements of norm at most 1. Hence the arguments
remain strictly small on relative $w_0$-increments of norm less than 1.
The modulus of an $N_0$-th root need only be strictly less than 1.
The dyadic scalar binomials and projector coefficients are integral
at this odd prime.

Finally [the two corrections](../manuscript/pocode.tex#L313-L361)
use one root at their junction. At $t=\theta$ the root continued from
$1+\theta$ can differ from the final root of 1. Change the junction
marking, giving $(L T_1,T_2 L^{-1})$ by
[the marking law](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/The-p-adic-Schanuel-conjecture-December-11-2026/build/main.tex#L9591-L9642). The change is the same on both
lists because no input polynomial involves $\log w_0$ and the two
output translations agree. On the full mode space the two inserted
operators cancel. The second operator now compares identical germs
of its own frame, with the same cutoff, hence is exactly the identity.
The relative correction left over and its inverse are integral sums
of label permutations on modes, as their endpoint ratios are units.
This last conclusion is specific to those operators. It does not
require equality of derivatives in the independent time variable.

With natural logarithms and $|p|_p=p^{-1}$ the additive depths in
[the reindexing proof](../manuscript/Addendum-Sections-covers-and-abelian-logarithms.tex#L251-L261)
are $(\log p)\mathbb Q$. Density and division by a positive integer
are the only properties used there. Reindex **after** the Taylor
operations. The new denominator in a formal radial exponent is then
never fed into the divided-derivative estimate of §2.
