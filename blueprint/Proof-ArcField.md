# At which primes does the constant arc jet pay for division?

In [the choice of field](../manuscript/trperiod.tex#L769-L777),
$\theta$ generates a power of **one prime of that field**. No such
uniqueness follows in an arbitrary later extension. The following
checks the use in [the denominator lemma](../manuscript/trperiod.tex#L858-L933)
including the stronger order of choices in
[`measured_lists`](../SectionConjecture/LogBound/TorusSelection/MeasuredLists.lean#L61-L94).

## 1. The small field and the actual division

Take a fixed number field $F_0$ containing the coefficients of the
original equations, the group laws, the affine charts, the section,
the projection, the torus presentation and the fixed algebraic
functions used to make the arc. These can precede the multiple.
Multiplication by an integer uses the fixed group law. The closure
of each rational image can be taken over the original field since
the kernel describing the closure on affine charts commutes with
extension of the coefficient field by flatness. Below we also check
this point without having to choose the particular equations of
every later model.

Make the completion at the chosen embedding contain the finite
extension of $\mathbb Q_p$ used by the actual local tuple. Indeed,
approximate a minimal polynomial of a local primitive element by
a polynomial over $\mathbb Q$, take a nearby simple root by Hensel,
and use Krasner's lemma. Adjoin that algebraic root and take the
compositum with the already fixed data. This places the local
coordinates in the **completion** even if they are transcendental
over $\mathbb Q$. With this choice made, take
$(\theta)=\mathfrak p^m$ in $F_0$, $m>0$, by finiteness of the
ideal class group.

The small group can be chosen inside the charts and within the
logarithm and exponential disks, with the required fixed scaling
from [the arc construction](../manuscript/trperiod.tex#L779-L855).
A sufficiently divisible multiple lies in this group. Since $p$ is
odd, division of Lie coordinates by $D=2^r$ is isometric and gives
the unique small division over the same completion. If $[D]Q=P$,
the vertical component of the divided data is
$$
 Z_Q=(Z_0+[D]l(Q)-l(P))/D
$$
using the vector kernel to interpret the difference. This agrees
with the genuine logarithm on the actual tuple. At algebraic samples
it is an algebraic formula on the stored entries. The equation used
for division below vanishes at the genuine tuple by
[the division equations](../manuscript/trperiod.tex#L875-L889).
Neither the arc nor its choice of digits may depend on the later
translation record.

Put $b=2R-1$ and $T=\theta+\epsilon$ in
$\mathcal O_{F_{0,\mathfrak p}}[\epsilon]/\epsilon^b$. We have
$$
 \theta^b/T=\sum_{j=0}^{b-1}\theta^{b-1-j}(-\epsilon)^j,
 \qquad
 \mathcal O_{F_{0,\mathfrak p}}[\epsilon]/(\epsilon^b,T)
 =\mathcal O_{F_{0,\mathfrak p}}/(\theta^b).
$$
The formula on the left is the integral element whose product
with $T$ is $\theta^b$. After the prescribed scaling, make the
designated coordinates divisible by $\theta^b$. Divide by $T$,
then subtract a digit and divide by $T$ repeatedly using a fixed
finite set of representatives in $\mathcal O_{F_0}$. The remainders
times $T^j$ tend to zero, since $T$ is topologically nilpotent.
Substitution in the scaled charts gives the full constant jet
$X(\theta+\epsilon)=X_Q$. The rule and alphabet are uniform. The
digits themselves depend on the genuine division, as explained in
[the order of choices](Proof-Bands.md#1-the-papers-order).

## 2. What if the later certificate field is arbitrarily large?

In the following argument `F` in the Lean statement denotes a
presentation. The number field used for the arc is $F_0$.

1. [The preparation](../SectionConjecture/LogBound/MarkedJets/Preparation.lean#L34-L56)
   fixes a finite field `e.A.field`. Include it and the coefficients
   of the [one presentation](../SectionConjecture/LogBound/TorusCharts/Values.lean#L25-L61)
   in $F_0$. In the quantified statement a finite local extension
   specified by `J` may also be accommodated before `N`. Only the
   fixed local data are needed for the actual small divisions.
   The field `E₁` may require inclusion of the chosen constants at
   the later comparison stage.
2. For every permitted `Hl`, [`ListOnOpen.ground`](../SectionConjecture/LogBound/Specialization/Model.lean#L45-L57)
   imposes the same original coefficient field. Take cutoff 1 and
   the [zero multi-index](../SectionConjecture/LogBound/Equations/Translation.lean#L78-L89).
   By [the multiples and coefficients identities](../SectionConjecture/LogBound/Complexity/Rows.lean#L44-L62)
   the cleared row is exactly the corresponding
   [core equation](../SectionConjecture/LogBound/RationalRows/Tower.lean#L22-L36) times a
   nonzero rational integer. Indeed the
   [denominator is positive](../SectionConjecture/LogBound/Complexity/Integral.lean#L58-L65)
   and [clearing](../SectionConjecture/LogBound/Complexity/Integral.lean#L95-L108) is multiplication
   by its prescribed power. Dividing in the field gives the asserted
   descent for each core coefficient at every depth. This applies
   even to a list other than the one used to specify the marked plan.
3. The later [`ListBound`](../SectionConjecture/LogBound/RationalRows/Centres.lean#L41-L51)
   is a [bound on a specified family](../SectionConjecture/LogBound/RationalRows/Bound.lean#L22-L39).
   Its polynomial argument is the graph of the fixed presentation
   on **that same core**. The added graph equations use only the
   fixed presentation. [Clearing again](../SectionConjecture/LogBound/RationalRows/Clearing.lean#L25-L71)
   multiplies these polynomials by monomials and a rational integer.
   Thus every actual row belongs to $F_0$ even when `L.ground.field`
   has unrelated extra generators. The bound on degree in variables
   of weight 1 is $R+\mathrm{size}(L)$, independent of dyadic depth.
   The threshold in the depth may depend on this particular certificate.
4. The inclusion and agreement hypotheses in
   [the marked plan](../SectionConjecture/LogBound/MarkedAgreement/Plan.lean#L42-L78)
   and [coefficient comparison](../SectionConjecture/LogBound/MarkedAgreement/Coefficients.lean#L54-L66)
   are still needed to identify the evaluations at a selected
   receiver. Descent of the rows does not identify arbitrary
   embeddings on an arbitrary larger field.

In particular, extending the field in the *bound* never permits a
new coefficient in the numerator of the quotient below.

## 3. Division and the integral basis

Use the same clearing for the bounded-degree monomials on the
two sides. [The clearing of the group constants](../manuscript/trperiod.tex#L858-L873)
also allows fixed constants to powers $O(D^{C_1})$ in the equations,
costing $O(D^{C_1})$ in log height. For an equation $f$ the numerator
$f(X(t))$ lies in $F_0[[t]]$. The quotient by $(t-\theta)^b$ exists
there since the constant coefficient of the divisor is nonzero.

At $\mathfrak p$ the numerator has integral coefficients. Divide by the
monic polynomial with remainder of degree $<b$, first modulo the
uniformizer where it is division by $t^b$, then lift successively
by dividing the error at the next precision. Completeness gives an
integral series quotient and polynomial remainder. Evaluation at
$\theta+\epsilon$ in the jet algebra is legitimate by topological
nilpotence. The remainder evaluates to zero by the constant jet and
$f(X_Q)=0$. The map on polynomials of degree $<b$ is injective by
translation, so the remainder vanishes. The integral quotient equals
the formal quotient already defined over $F_0$ by uniqueness. At
every other prime above $p$ in $F_0$ the divisor has unit constant
term. Thus **every** prime over $p$ in any larger field inherits
integrality, including all those lying over $\mathfrak p$.

At $v\mid q$ with $q\ne p$, radial integration up to degree $i$
introduces at most $\lfloor\log_q\max(1,i)\rfloor$ in the denominator
valuation per Lie factor. Division by the same polynomial preserves
the bound as it has unit constant there. If $D_v$ denotes the
uniform degree bound in the Lie variables, one may therefore clear
all coefficients through $n_c=\lfloor k^{1-a_-/2}\rfloor$ by the
$p$-free part of
$\operatorname{lcm}(1,\ldots,n_c)^{D_v}$. This uses the local
lattice identity
$$
 \mathcal O_{F_0}\otimes\mathbb Z_q
   =\prod_{\mathfrak q\mid q}\mathcal O_{F_{0,\mathfrak q}}
$$
to pass to rational components in an integral basis, including at
ramified primes. The log of this denominator is at most
$D_v n_c\log(2n_c)\le k^{1-a_-/2+o(1)}$.
The fixed denominators for inserting algebraic constants can be
cleared in the separate common multiplier, as in
[the coding calculation](../manuscript/pocode.tex#L121-L170) and
[the one-coordinate version](Proof-Bands.md#3-one-constant-coordinate-suffices).
The cutoff here concerns the quotient coefficients. The arc
coordinates used for the local displacement have the distinct
cutoff $\lfloor k^2\rfloor$.

## 4. A failure test for the field order

Take $p=\theta=5$ over $\mathbb Q$ and then adjoin $i=\sqrt{-1}$.
Choose $\alpha\in\mathbb Z_5$ with $\alpha^2=-1$ and
$\alpha\equiv2\bmod5$. For any $b\ge1$ the digit construction
of §1 gives $X(t)\in t\mathbb Z[[t]]$ with
$$
 X(5+\epsilon)=5^b\alpha
       \quad\text{in }\mathbb Z_5[\epsilon]/\epsilon^b .
$$
In fact $5^b/(5+\epsilon)$ is integral in that jet ring in the
sense above, and one can take ordinary integer representatives
modulo $5^b$. Now introduce the new numerator $X(t)-5^b i$.
It vanishes to order at least $b$ at 5 under $i\mapsto\alpha$,
but under $i\mapsto-\alpha$ its value is $2\cdot5^b\alpha\ne0$.
An integral quotient at the second prime would converge at 5
and force that value to be zero.

This test explains why a jet at one place by itself would be
insufficient if new coefficients entered the numerator. In the
actual argument §2 fixes that numerator's field before the prime
power is chosen, and §3 extends the already integral quotient.
