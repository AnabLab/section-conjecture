# Nonzero arc directions and one admissible point for all labels

In the actual counterassumption one can check the nonzero time direction
without choosing a special representative for the zero residue in the
digit alphabet. The distinction is between the projected **local**
point, the generic point on a changing sheet, and the translated
algebraic points at the final sample. This note also checks that
requiring chart denominators to be nonzero at all the latter points
is compatible with the simultaneous sheet estimate.

## 1. Why the local point generates the quotient

Before [renaming the projection](../manuscript/trperiod.tex#L354-L383)
let $\bar y=\pi y$, where $y$ is the original local point.
On the retained subsequence the generic projected point $\pi y_L$
on each approximation [generates the quotient $A$](../manuscript/trperiod.tex#L196-L228).
The identity component of the cyclic closure of $\bar y$ must
also be $A$. Otherwise $\bar y$ belongs to a proper torsion translate
defined over $\overline{\mathbb Q}$. Indeed its connected subgroup
descends by rigidity, and the quotient class is torsion. Lift a torsion
class to torsion by subtracting a division in the connected subgroup.
The preimage of the resulting coset under $\pi$ is a closed algebraic
condition on the [original local locus](../manuscript/trperiod.tex#L123-L132).
It holds identically there. This persists on adjoining a free
coordinate and on the approximation sheets, contrary to the
generation by $\pi y_L$.

Since $\dim A\ge m>0$, $P=[M_0]\bar y$ is nonzero for every positive
multiple. Use [the small group](../manuscript/trperiod.tex#L449-L462)
and the genuine small $D$-division $Q_D$ of $P$, with $D$ a power
of two. In the designated étale parameters $q$ centred at the origin,
$$
 0<\|\log_A P\|_p=\|\log_A Q_D\|_p\le C\|q(Q_D)\|_p .
$$
The equality uses $|D|_p=1$, the positivity uses the small logarithm
chart, and the upper bound follows from the convergent power series
on a smaller disk. There is no corresponding generation assumption
on every algebraic specialization.

## 2. A uniform bound for the first nonzero vector coefficient

Use [the manuscript digit series](../manuscript/trperiod.tex#L818-L855)
in the designated coordinates. Its value at $\theta$ is $q(Q_D)$.
Write $j_D$ for the first positive degree with a nonzero coefficient
vector. The digits are integral, whence
$$
 C^{-1}\|\log_A P\|_p
 \le |A_1p^{c_1}|_p\,|\theta|_p^{j_D}.
$$
Thus $1\le j_D\le J$ for this fixed multiple, regardless of the
division depth. The leading component may change with the division.
By the fixed finite alphabet and the finitely many embeddings of
its field there are uniform constants $c>0$ and $C'>0$ such that
in a component with nonzero leading term the leading coefficient
has modulus at least $c$ and every coefficient has modulus at most
$C'$.

For that component $q_i(t)$, set $a=[t^{j_D}]q_i(t)$. At every
complex embedding on $0<|t|\le r<1$ both
$$
 |q_i(t)/t^{j_D}-a|,\qquad
 |q_i'(t)/(j_D t^{j_D-1})-a|
$$
are at most $C'((1-r)^{-2}-1)$, since
$(j_D+h)/j_D\le1+h$. Take a fixed smaller $r$ making this less
than $c/2$. The displacement and the time derivative are nonzero
throughout the resulting punctured disk, also for truncations
retaining the leading coefficient. The inverse chart has invertible
differential. In the local logarithm chart the projected logarithm
is therefore nonzero there. One centred coordinate has nonzero first
derivative at the complex time, and its positive powers of degrees
$1,\ldots,i-1$ give a triangular basis of the positive time jets
below order $i$. At $|t|=\exp(-c_* k^a)$ the log losses from the two
leading powers are $O_{M_0}(1+k^a)$. This calculation is [before
the independent displacements](../manuscript/trperiod.tex#L1018-L1033).
It leaves the prescribed **constant** jet at the chosen finite
place intact.

For the zero target in a general interpolation problem this reasoning
would fail. The [nonzero digit version](Proof-LiftRanks.md#3-a-uniform-punctured-complex-disk)
works there too. The finite alphabet is important in both proofs.
For instance let $\theta=p$ and let the zero class modulo $p^b$
have representative $p^b M_k$ with $M_k>\exp(k^2)$. Start from
the zero target. Such a choice still permits repeated division in
the jet ring, since $p^b$ is divisible by $p+\epsilon$ modulo
$\epsilon^b$. With the other representatives bounded, all digits
are bounded by a fixed multiple of that first digit. The first
term dominates the complex tail for small $|t|$, and diverges at
the working depths $|t|=\exp(-c_* k^a)$, $a<1$. Interpolation
alone gives no uniform complex chart.

## 3. Open conditions for all labels before taking the point

Use a common affine chart of $A$ through zero containing the required
smaller neighbourhood, and the [fixed spread over the lifts](../manuscript/trmark.tex#L93-L120).
The map $Q\mapsto T+l(Q)$ takes 0 to $T$. The inverse image of
every required open containing $T$ is open through 0, even though
the image of the map has smaller dimension than the ambient
extension. Retain all components of each finite étale pullback.
An open upstairs containing the whole fibre can be imposed by
removing the closed image of its complement. For a finite family
over a finite normal extension of the chosen ground field, take
a regular function vanishing on the union of bad loci and equal to
1 at zero. Multiplication over the finite Galois group gives one
ground-field function with the same properties. Use this principal
open at the origin. Take the small group after the finite choices.

At a given scale the [full marking torsor](../manuscript/trperiod.tex#L501-L553)
uses the regular abelian map on the original approximation. On
the chosen component $Y$ over its relative constants, for each
label $\varpi$ require that the translated $Q_\varpi$ belong to the
principal open, that the intermediate doubling formulas and inverses
be defined, and that the undivided coordinate lie in the smooth
open used in [the equations](../manuscript/trperiod.tex#L665-L700).
These conditions are algebraic opens. To see nonemptiness for one
label, take a [split lift with the prescribed record](../manuscript/trperiod.tex#L571-L590)
$-\widehat\varpi+D\nu$. There the translated point is the small
division. Its intermediate doublings and those of its chosen small
lift in the extension stay in the required charts. Smoothness and
the fixed nonvanishings follow by proximity to the actual generic
tuple. If different labels require different embeddings of the
relative constants to exhibit such a point, each still proves
nonemptiness of its specified algebraic open.

$Y$ is geometrically integral over its relative constants. The
intersection is dense because there are finitely many labels at
this scale. Exclude its complement **in choosing the closed point**
by [the simultaneous approximation input](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/The-p-adic-Schanuel-conjecture-December-11-2026/build/main.tex#L2981-L2998). For
a finite further definition field use the intersection with its
conjugates before descent. This leaves the original parameter
domain containing the designated ball, as required by that input.
There is no degree cost for the exclusion and no union over labels
in the probability estimate. The one point still satisfies every
record mass bound.

The conditions just obtained are algebraic. At infinity only a
positive fraction of the translated grid needs to be in the small
complex box. An interior cube of side $b_0>0$ in period coordinates
contains at least $(b_0 D_{\rm red}-2)^h$ points of each translated
grid for large $D_{\rm red}$. This is uniform in the translation.
It does not give one label lying in the small box at every embedding.
The [conditioned receiver calculation](Proof-DivisionPoints.md)
uses the separately chosen records for that label.
