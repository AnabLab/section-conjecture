# What happens to torsion in the regular pairing?

The distinction between integral trace and rational perfection in [§5](../manuscript/splitglobal.tex#L297-L384) is essential. On the actual tower the integral regular pairing has a radical of **unbounded exponent**. This does not obstruct the deduction of Theorem 5.1. Here are the computation, a finite example, and the order in which the estimates are used.

## 1. The obstruction on the regular quotients

Use the manuscript's notation. Put $n=u+j$, $k=L_{j,w}$ for $w$ over the chosen $v\mid p$, $J=J_X$, $J_n=J_{C_n}$ and $D=T_pJ_n$. Since $H$ acts trivially modulo $p^{u+1}$, taking a $p$-th power increases the congruence exponent by at least one by the binomial formula. Thus $H^{p^j}$ acts trivially modulo $p^{n+1}$ and $J[p^{n+1}]$ is rational over $k$.

Use [the pointed description](../manuscript/splitglobal.tex#L14-L20) over $K_v$. In the pullback of $[p^n]$ along the based Abel map let $u_n:C_n\to J$ be the **division coordinate**. The geometric fundamental group maps onto $p^nT_pJ$ under the old Abel coordinate, by surjectivity for $X$ and the definition of this connected cover. That homomorphism is $p^n$ times the one for $u_n$. Since $T_pJ$ is torsion free, the latter is onto $T_pJ$. Consequently pullback by $u_n$ injects geometric $H^1(-,\mu_{p^a})$ for every $a$. Kummer and the principal polarization give a $G_{K_v}$-equivariant inclusion

$$
 J[p^a]\simeq J^\vee[p^a]\hookrightarrow J_n[p^a].
$$

Using the map $C_n\to X$ on the Jacobian instead would kill $J[p^n]$. The division coordinate gives $(\mathbb Z/p^{n+1})^{2g}\subseteq J_n(k)$.

Write $(-)^*$ for Pontryagin dual. By [finite local duality, Milne I.2.3](https://www.jmilne.org/math/Books/ADTnot.pdf#page=36) in the inverse limit, and the sequence for $D\subset D[1/p]$,

$$
 H^2(k,D)=J_n^\vee(k)[p^\infty]^*,\qquad
 H^1(k,D)_{\rm tors}=J_n(k)[p^\infty].
$$

For the first identity the dual transition is the inclusion of torsion points. Finite cohomology at each order removes the derived limit as in [the finite localization calculation](Proof-FiniteLocalization.md#3-the-loss-in-lifting-classes-is-bounded-for-this-cover). For the second, local torsion is finite, so $H^0(k,D[1/p])=0$. Exactness for multiplication by $p^m$ now gives

$$
 \operatorname{coker}\big(H^1(k,D)/p^m\longrightarrow H^1(k,J_n[p^m])\big)
   =H^2(k,D)[p^m].
$$

For $m\ge n+1$ the right side has exponent at least $p^{n+1}$. No single power of $p$ clears this local lifting problem for every $j$.

The torsion also occurs in degree two with integral regular coefficients. Shapiro decomposes the latter group over $K_v$ into the summands of the covers over the various $L_{j,w}$. In the summand under consideration the arithmetic filtration gives

$$
 0\longrightarrow H^2(k,\mathbb Z_p(1))
   \longrightarrow F^1H^2(\Pi_{C_n/k},\mathbb Z_p(1))
   \longrightarrow H^1(k,D)\longrightarrow 0.
$$

Indeed the middle edge has neither an incoming differential nor a target in arithmetic degree three. Inflation on the left is split by the local point above the origin, so it survives and subtracting the retraction splits the sequence. The same calculation works with pro-$p$ geometric kernel. Thus the integral regular group contains torsion of exponent at least $p^{n+1}$. Cup followed by an integral trace into $\mathbb Z_p$ kills every such class.

This exponent estimate is for the full group. Even on a nonzero retained abelian subvariety $F_n$ one cannot simply assume absence of local $p$-torsion. The geometric pro-$p$ group $\Delta$ of $X$ has trivial action modulo its Frattini subgroup by the local point section over $k$, since $J[p]$ is rational. The kernel of the action of $\operatorname{Aut}(\Delta)$ on the Frattini quotient is pro-$p$. On each finite characteristic quotient its image acts freely on lifts of a fixed Frattini basis, which generate and form a set of $p$-power cardinality. Pass to the inverse limit using finite generation. The cover subgroup is characteristic, so the resulting action on its abelianization modulo $p$, hence on $J_n[p]$, has $p$-group image. Orbit counting on $F_n[p]$ gives a nonzero fixed vector. This last argument gives no growing exponent on $F_n$.

## 2. Checks at small primes

Consider the genus-two smooth completion of $y^2=x^5+(x^2+1)^2$ over $\mathbb Q$ with section at infinity. The divisor of $y-(x^2+1)$ is $5(0,1)-5\infty$, by multiplying by $y+(x^2+1)$. A function with just a simple pole would force genus zero. The point difference therefore has exact order five.

* At $5$ the polynomial is coprime to its derivative $4x(x^2+1)$. The counts over $\mathbb F_5,\mathbb F_{25}$ are $4,34$. To reproduce the second, write $x=a+b\sqrt 2$, apply the quadratic character of $\mathbb F_5$ to the norm of the right hand side and sum over $a$. For $b=0,1,2,3,4$ the sums are $4,2,0,0,2$. The resulting Frobenius polynomial is $T^4-2T^3+6T^2-10T+25$, giving $\#J(\mathbb F_5)=20$. The kernel of reduction over $\mathbb Q_5$ is torsion free by the logarithm on the $5$-ball. Thus $J(\mathbb Q_5)[5^\infty]$ has order exactly five. By duality and [the local Euler characteristic, Milne I.2.8](https://www.jmilne.org/math/Books/ADTnot.pdf#page=39), $\dim H^1(\mathbb Q_5,J[5])=1+4+1=6$. Integral classes reduce to a subspace of dimension five.
* The place restriction in [the lower bound](../manuscript/splitglobal.tex#L348-L376) is necessary. At any $v\nmid p$ of finite residue characteristic, local torsion is finite and rational first cohomology of the Tate module vanishes by duality and Euler characteristic. The regular degree-two dimension there is at most $2[L_j:K]=o(d_j)$ even though the rational pairing is perfect. In the example at $3$ with coefficient $5$, the integral first cohomology still contains the rational point of order five.
* Good reduction and $p>2g$ do not give the [last-layer rank estimate](../manuscript/layer.tex#L38-L47) without positive $p$-rank. For $y^2=x^5-1$ at $7$, the fifth power permutes both $\mathbb F_7$ and $\mathbb F_{49}$. The counts $8,50$ give $T^4+49$. The Jacobian has order prime to seven over every finite residue extension, since every Frobenius root reduces to zero. Here $f=0$ and $L=T$. Projection after any affine action factors through level $b$ and kills the new kernel for $n>b$. The [prime selection](../manuscript/splitglobal.tex#L22-L40) excludes this case.
* The restriction to odd primes in [the formal logarithm argument](../manuscript/splitlocal.tex#L256-L261) matters too. The elliptic curve $y^2+xy=x^3+4225$ has odd discriminant $-4225(1+432\cdot4225)$ and the point $(-65/4,65/8)$ of order two has parameter $-x/y=2$. The logarithm on that $2$-ball has a kernel. This example tests the abelian scheme assertion. The chosen tower prime is at least five.

## 3. Where each coefficient system is used

1. [Finite lifting](../SectionConjecture/PartI/LevelOrthogonal.lean#L434-L448) fixes a **global** quotient first and bounds the loss uniformly in $m$ for that quotient. The preceding local calculation concerns a different map. The proof of the rank bound takes $m$ to infinity before varying $j$.
2. [Local perfection](../SectionConjecture/PartI/LocalPairing.lean#L321-L348) is over $\mathbb Q_p$. As in [the regular approximation](../SectionConjecture/PartI/RegularPairingApprox.lean#L434-L454), the rank losses are $o(d_j)$, so one may choose **one** large $j_*$ with nonzero specialized pairing of integral classes. The top trace exists integrally. Its value can be highly divisible. Nonvanishing gives the nonzero measure by [the identity coefficient](../manuscript/splitglobal.tex#L378-L425).
3. The finite right differences act on the completed measure. They need not preserve its witness at $j_*$. Fix the valuation $h_0$ of the resulting nonzero measure and then $b$. In [the final calculation](../manuscript/splitglobal.tex#L500-L593), $n$ now runs independently of $j_*$. The local field is $K_v$, the projector costs $p^f$, and precision $h_0+f+2$ suffices. The global isogeny can be cleared separately at each $n$ since only rational rank enters the [Kummer codimension](../SectionConjecture/PartI/KummerCost.lean#L57-L96). The **quotient** by the integral local Kummer image is torsion free by injection into the Tate module of first cohomology. This is what gives saturation for [the final subtraction](../SectionConjecture/PartI/DefectCounting.lean#L209-L249).

In [the proof sketch for `rank_kummerCost_le`](../SectionConjecture/Standard/KummerDefect.lean#L607-L624) interpret the local tensor as $A(k)^\wedge_p\otimes_{\mathbb Z_p}\mathbb Q_p$. The algebraic tensor over $\mathbb Z$ would give a false identification. For a positive-dimensional $A$ and $k$ over $\mathbb Q_p$ take a logarithm lattice line $i:\mathbb Z_p\hookrightarrow A(k)$. For $a\in\mathbb Z_p\setminus\mathbb Q$, the element $i(a)\otimes 1-i(1)\otimes a$ survives the algebraic tensor by flatness and $\mathbb Q$-linear independence of $1,a$, yet maps to zero under logarithm and Kummer. The [actual calculation](../manuscript/splitglobal.tex#L471-L498) uses local completions and the global rational points.
