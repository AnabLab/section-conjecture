# One tuple for all finite hub positions and their limit

The [last choice at a receiver](../manuscript/resgrid.tex#L212-L242) is made after the comparisons of suprema. We need one tuple of ordinary units for **all** the matched rows at that receiver, even though the rows have different prices, dimensions and hub positions. This note checks Lemmas 23.3 and 23.4 and Corollary 23.5. It also bounds the fraction of a grid that works simultaneously. In particular, no compactness of the unit group of $\mathbb C_p$ is needed.

## 1. Multiplicities and tensor powers

Use $b\ge1$ variables. Take $L\ge1$ units with distinct residues on each axis, giving a product grid $\mathcal Z$. A finite-position price $P$ satisfies
$$
 P(aT)=P(T)+\theta\log|a|,\qquad
 \exp(P(\sum T_i)/\kappa)\le\sum_i\exp(P(T_i)/\kappa).
$$
The constants $\theta,\kappa$ are positive. The same $\kappa$ must work for all powers at that position. Indeed at a nonarchimedean place summation is obtained from a direct sum by pointwise integral maps. By [the direct sum rule](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/Adelic-comparison-for-tensors-and-Hodge-filtrations-December-11-2026/build/main.tex#L386-L413) we can take the placement width if positive and any $\kappa>0$ at width zero. Tensor powering keeps the placement. [The completion argument](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/The-p-adic-Schanuel-conjecture-December-11-2026/build/main.tex#L4276-L4316) retains these rules. Normalized values use $P(0)=-\infty$ with exponential zero.

For a nonzero polynomial tensor $F$ of total degree at most $D$, let $M$ be its supremal price on the unit torus and $M_z$ the supremal price on the small product of circles $|x_i-z_i|=\rho_z$, with $0<\rho_z<1$ in the value group. These sets support nonzero evaluations since each coordinate has infinitely many choices. The claim is
$$
 \sum_{z\in\mathcal Z}\frac{M-M_z}{\theta\log(1/\rho_z)}\le D L^{b-1}.
$$

For the [integral recovery step](../manuscript/resdisk.tex#L41-L73), a scalar polynomial of degree $\le d$ over the residue field has sum of orders at most $d L^{b-1}$ unless it vanishes identically. In the last variable let its leading coefficient have order $s$ at the first $b-1$ coordinates. A translated coefficient of total degree $s$ in those coordinates then gives a polynomial of the full last-variable degree $r$. At any last coordinate the original order is bounded by $s$ plus this polynomial's order. Summation gives $rL^{b-1}$ plus $L$ times the induction bound $(d-r)L^{b-2}$. The one-variable case counts roots. These are translated coefficients, with no factorial division. Consequently, if $\sum_z m_z>dL^{b-1}$, the matrix of all translated coefficients of orders $<m_z$ has full column rank modulo the maximal ideal. Choose a square minor of full size and invert it integrally. There are at most $(d+1)^b$ selected rows, even with arbitrarily large $m_z$.

If the claim failed, decrease the positive deficits by a small fixed $\epsilon>0$, truncating at zero while preserving strict failure. For $F^{\otimes l}$ use $d=lD$ and
$$
 m_z=\left\lfloor\frac{l(M-M_z-\epsilon)_+}{\theta\log(1/\rho_z)}\right\rfloor.
$$
Floor errors cost at most $L^b$, fixed before $l\to\infty$, so the rank condition holds eventually. Use an element of absolute value $\rho_z$ and translate and scale to the ordinary unit torus. A product of $d+1$ distinct residue units on each axis has integral inverse Vandermonde matrices. Undoing the scale at a selected translated coefficient of order $j<m_z$ gives price at most
$$
 lM_z+\theta j\log(1/\rho_z)+b\kappa\log(d+1)
 \le l(M-\epsilon)+b\kappa\log(d+1).
$$
The selected coefficients reproduce any evaluation on the big torus integrally. A second sum costs at most $b\kappa\log(d+1)$, contradicting $lM$ after division by $l$. This proves [Lemma 23.3](../manuscript/resdisk.tex#L30-L40) including the Laurent version by clearing with one monomial of unit norm on all the sets.

## 2. The fixed-position bound is uniform in the position

Use the [hypotheses of Lemma 23.4](../manuscript/resgrid.tex#L16-L61). Write $d,m$ for the row and column counts of $T$, $W\le C\theta$ for the cloud diameter and $L_h=P_h-h\log d$. The price of an identity after collapsing the columns to the origin is $h\log d$. Collapsing the cloud or reversing this movement costs at most $W\log m$. Scaling a matrix operation by its largest entry makes it integral at the origin. Thus
$$
 L_h(F)\le W\log m+\theta\log\|F\|,
 \qquad L_h(F)\ge -W\log m-\theta\log\|R\|\quad(FR=1).
$$
The second inequality only needs the inverse where it is used. The matrix norm here is the maximum entry norm.

Take $a=\log(1/\rho)$ between $(6+4C)(A+\log(2L))$ and that number plus one, possible since the log value group is dense. On the closed polydisk about $z$ of radius $\rho$, all Laurent monomials are 1-Lipschitz. Thus $\|T(x)-T(z)\|\le e^A\rho$. For $\|R\|\le e^A$ a right inverse at $z$, $T(x)R$ has an integral inverse, giving the same right inverse bound at $x$. On those disks $|L_h(T(x))|\le B=(C+1)\theta A$, and the upper bound holds everywhere.

Put $E=R(T(x)-T(z))$. The matrix $1+E$ acts on the cloud alone and $T(z)(1+E)=T(x)$. Each matrix unit factors over the cloud positions. Adjoin a diagonal tensor with one branch for the identity and one scored branch for each matrix unit. Restrict by the local branch maps and fold by integral maps. By multiplicativity the cost when $W>0$ is at most
$$
 W\log(1+m^2e^{(2A-a)\theta/W})\le C\theta L^{-2}.
$$
Indeed $2A-a<0$ and $2A+(2A-a)/C\le -2\log L$. If $W=0$ the entire operation is integral at one position. This proves [the disk to centre estimate](../manuscript/resgrid.tex#L94-L114) without a factor involving the distance to the hub.

Now fix a finite $h$ and truncate $T^{\otimes l}$ at Laurent norm $D_l=\lceil(5+2C)Al/c\rceil$. The ultrametric inequality bounds the coefficient of exponent $I$ by $\exp(lA-c|I|_1)$, since each convolution splitting has total length at least $|I|_1$ and the series converge. The discarded tail has normalized price at most $-(C+4)\theta A l$. On every small torus and on the whole torus, the supremum for the power is at least $-Bl$ in those same units. By the exponential sum inequality in both directions the suprema of exponentials for the truncation and the power differ by at most the supremum of the tail exponential. Their relative error is at most $e^{-3\theta Al/\kappa_h}$ relative to the power. In particular the truncation is eventually nonzero and the logarithmic loss is $o(1)$ at fixed $h$. The number of disks is fixed here.

Clear negative exponents with $(x_1\cdots x_b)^{D_l}$. The resulting total degree is at most $(b+1)D_l$. Apply §1, divide by $lL^b$ and take $l\to\infty$. With $M(h)=\sup_x L_h(T(x))$ the result is
$$
 0\le M(h)-\mathbb E_z L_h(T(z))\le
 \eta_L:=\frac{(b+1)(5+2C)A\theta a}{cL}+\frac{C\theta}{L^2}.
$$
This implies the claimed rate. The $\kappa_h$ in the argument could grow arbitrarily fast with $h$. It has disappeared before the hub limit.

## 3. One finite grid and all positions

The [movement bound](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/Adelic-comparison-for-tensors-and-Hodge-filtrations-December-11-2026/build/main.tex#L403-L405) makes $L_h$ decreasing in the weak sense for $h\ge0$. Its change where finite is at most $2\log d$ times the change of $h$. The same holds for $M$. For this finite grid the values lie between $-B$ and $B$ and
$$
 0\le \lim_h M(h)-\mathbb E_z\lim_h L_h(T(z))\le\eta_L .
$$
The supremum of the limits on the whole torus is between these two quantities before subtraction. Therefore arbitrarily large grids at the same $A,c$ give the equality between the limit of the suprema and the supremum of the limits. This is an inequality argument, without interchanging the two operations by compactness.

For [Corollary 23.5](../manuscript/resgrid.tex#L164-L209), normalize one nonzero maximal minor per row by a coefficient of largest absolute value. Such a coefficient exists and reduction on the torus is a nonzero Laurent polynomial, by decay. For any $L$ give each axis $L$ independent variables. Take the product of the reductions at all the cells and multiply by all within-axis differences. Every factor is a nonzero Laurent polynomial, since variables from different axes stay independent even at the same list index. The product stays nonzero. Over the infinite residue field a tuple of nonzero residues avoids its zero set. The Teichmüller lifts give a grid of roots of unity of order prime to $p$. Each indicated minor has its full coefficient norm there. Cofactor bounds then give, for each tensor, one right inverse bound independent of $L$. Enlarge $A$ once per tensor. On the resulting grids $\eta_L\to0$ for each of finitely many tensors.

Here is also a quantitative version of the last selection. For each tensor choose $\alpha>0$. The fraction of grid points with deficit strictly larger than $2\alpha$ at some nonnegative hub position, including the limit, is at most
$$
 \left(1+\left\lfloor\frac{2B}{\alpha}\right\rfloor\right)\frac{\eta_L}{\alpha}.
$$
Indeed, take one finite witnessing position for each such point, using convergence for a strict failure at infinity. Group witnesses by $\lfloor(M(h)+B)/\alpha\rfloor$. At the largest witnessing position in each group, every failing point of that group still has deficit greater than $\alpha$. Its value could only decrease, and the target changed by at most $\alpha$. Apply the mean bound there and sum over the groups. This uses only finitely many witnesses on a finite grid. It is the selection principle of [Reading.select](../SectionConjecture/LogBound/Hubs/Range.lean#L21-L92). Taking $\alpha=\epsilon/2$ and summing these fractions over the list gives a common successful cell. The manuscript instead partitions by the continuous decreasing supremum and tests right endpoints, giving the same existence result.

## 4. Application and scope of the formal statements

Fix $k,n$, cloud index and receiver. Absorb the radii, marks and score roundings before choosing units. The strict margins and finite negative exponents give an exponential bound $\log\|C_I\|\le A-c|I|_1$ at this index. Indeed the positive directions pay their minimum strictly positive margin and the bounded negative part is included in $A$. A finite number of sums and products preserves this property with adjusted constants by the ultrametric inequality. The pivots are scored identity blocks, giving right inverses uniformly on the entire torus. Thus there is no need to find a special minor just at the grid in this application.

In the formalization the [row interface](../SectionConjecture/LogBound/Hubs/Rows.lean#L27-L49) uses this stronger right inverse hypothesis and the weaker tail requirement of [Laurent.Expansion](../SectionConjecture/LogBound/Hubs/Series.lean#L48-L95). The [scored pivot calculation](../SectionConjecture/LogBound/ReceiverRows/Row.lean#L186-L263) and [simultaneous choice](../SectionConjecture/LogBound/Hubs/Simultaneous.lean#L51-L105) fit those hypotheses. The conclusion needed is one successful cell. The general theorem for inverses available only at grid points has a separate paper proof above.

For a [lower row on a common cover](../SectionConjecture/LogBound/Hubs/RootCover.lean#L24-L59) use $z_i=u_i x_{\sigma(i)}^{e_i}$ with $|u_i|=1$, $e_i>0$ and $\sigma$ injective *within that row*. This is surjective by algebraic closedness, and all chosen roots have norm one. It preserves the full supremum of that row. It need not carry one particular grid bijectively to another. Choose the grid after pulling all rows back. Reusing axes across rows is permitted. Within a row the restriction matters, as identifying the two variables would kill $x_1-x_2$ on the diagonal. The [receiver price identification](../SectionConjecture/LogBound/ReceiverRows/Frost.lean#L41-L52) explicitly requires injectivity.

The tolerance and grid size may depend on the fixed cloud index. Even the finite list size may grow with this index. For instance, when $\theta=O(\widehat c^{-1/2})$, $A=O(\widehat c)$ and $c$ bounded below, $L=\widehat c^4$ gives $O(\widehat c^{-5/2})$ mean error for an individual row as in [the application](../manuscript/resgrid.tex#L221-L242). The proof can increase $L$ further for the finite family. At a receiver the joint choice is made after all probability estimates on the suprema. The unmatched rows need their upper bound at every admissible specialization. They require no second choice of the shared units.
