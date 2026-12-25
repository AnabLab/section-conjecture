# Uniform Kummer translations, one point and a fixed jet dimension

[All mathematical checks](ProofChecks.md) · [Errata](../manuscript/ERRATA.md)

25 December 2026 · §§10–12 · trperiod.tex 1–765 and fxgrid.tex 1–47 on 9a3613d1. The approximation input is [S] 2945–3000 at OpenAI/math 25d68c07.

**Verdict.** The choice of a fixed projection and a single closed point for the different requests works. The bounds depend on the degree of the constants of the original approximation, which is subpower. The larger field of constants of the marking cover cancels out. The field of the auxiliary height witness is allowed to have large degree.

## Starting the approximation

Suppose the logarithm bound fails. Necessarily $m>0$. On a principal affine neighbourhood lift $y$ by a fixed algebraic section into the universal vector extension and take its logarithm. Such a section exists on an affine open by vanishing of first cohomology for the additive vector kernel. A multiple of the point maps near zero on the proper abelian quotient. A small exponential lift there differs by a vector, and powers of $p$ shrink both, giving the functorial logarithm. Its restriction to the kernel is the identity.

Take the affine locus of the whole tuple with required inverses included. Its coordinates lie in a finite local extension. If necessary add a free coordinate with transcendental value in $\mathbb Q_p$ and discard it after approximation. This meets the designated-coordinate requirement of [S]. The tuple remains on the actual algebraic locus everywhere the fixed formulas are regular. Only parts (i) and (iii) of the split-sheet input are needed here. In (iii) the proportion $\rho$ is chosen before the further number field and cover, and the closed point works simultaneously for every admissible embedding and every split sheet.

With $\alpha=1-\gamma/4,\ c=\gamma/8$, the stated factorial rounding gives $k\sim K^\alpha$ since $d_KK^{-\alpha/d_K}\to0$. The factorial eventually contains each fixed denominator. A finite list of scale-dependent rational exponents must still use denominators dividing it. The two strict inequalities $\alpha^2>1-\gamma$, $\alpha(1+c)<1$, together with $\rho K^{1-\gamma}>2$, absorb all subpower losses and the additive $\log k$ in the relative height bound. The proximity bound remains $\exp(-k^{1+c})$ after fixed regular coordinate changes.

## Why a finite list of projections suffices

Let $D$ be the connected cyclic closure of the generic abelian coordinate on a sheet. Some multiple belongs to $D$. Geometric abelian subvarieties descend to the algebraic closure of the ground field by rigidity, and the components of its inverse image under multiplication are torsion translates. The component containing this generic coordinate meets the original locally closed condition, hence contains an algebraic point there. That point's connected cyclic closure lies in $D$, so $\dim D=a_0\ge m$.

In a fixed isogeny decomposition of $G$, each isotypic inclusion of a factor of $D$ has independent columns over the endomorphism division algebra of the simple factor. Row reduction over a division ring selects a square invertible row submatrix. Projecting onto those copies and clearing only the denominators of the **fixed projection** gives a map $\pi:G\to A$ isogenous on $D$. There are finitely many such choices. Pass to one subsequence. The resulting point $P=\pi y_L$ generates $A$, so evaluating an endomorphism on $P$ modulo torsion is injective.

For $h=2a_0$, the projected lifted point is algebraic over the field of the original $y$. The projected logarithm lies over $d\pi\,z$ with at most $a_0$ further coordinates. Thus their joint locus has dimension at most $m-1+a_0\le h-1$. Neither the subvarieties $D$ nor their defining equations need stabilize. See trperiod 194–228 and 354–383.

## The integral index in the varying field

Use the function field $L_1$ of the image graph. The graph is a component of the finite root equations on the specified open because it dominates the base with the same dimension. Bézout in fixed ambient dimension gives subpower degree. A grid of side one larger than the exclusion degree has a point off the excluded hypersurface by interpolation. The height bound in [S] gives an image point of subpower height. Its degree is irrelevant.

The quadratic form in trperiod 245–280 on maps $Q$ into $A$ is the sum of the intersection degree with a fixed symmetric ample bundle on a general complete-intersection curve and the canonical height at this chosen point of the resolution. The bundle identity for addition and subtraction gives the parallelogram law. Nonconstant maps contribute at least 1 to the first term since a general divisor meets the isomorphism open of the resolution, where the hyperplane class measures positive degree. A constant map defined over $L_1$ is defined over $E_0$ by regularity. Masser's bound for the fixed abelian variety gives at least $k^{-o(1)}$ for a nontorsion constant, since $[E_0:\mathbb Q]=k^{o(1)}$. It is here that using the field of the height witness in place of $E_0$ would fail.

On the saturation of $\operatorname{End}(A)P$ modulo torsion the rank is bounded by the fixed endomorphism rank. A null direction in its real span would yield a subgroup of larger rank than the dimension of a Euclidean quotient with positive minimum separation, impossible by packing. A parallelepiped of the fixed basis images has subpower diameter by the degree and height estimates. Packing distinct saturation cosets in it gives subpower index.

## Controlling every direction of the dyadic image

Let $H_0,H_1$ be the torsion images of the fixed field defining all geometric endomorphisms and of $L_1$. Regularity gives index $\le b_1=[E_0:F]$. By the cited semisimplicity and endomorphism theorem the rational span $\mathcal A$ of every open subgroup of $H_0$ has the same commutant and hence is the same algebra. Choose a basis $h_i$ in the subgroup congruent to 1 modulo 4. For $2^t\ge b_1$, all $h_i^{2^t}$ lie in $H_1$ by intersecting the individual procyclic groups. No normality of $H_1$ is needed. The determinant of the columns $h_i^z$ in lattice coordinates is analytic on $\mathbb Z_2$, nonzero at 1. At $2^t$ its valuation is $O(1+t)$ by the first nonzero Taylor term for large $t$. The adjugate yields the first inclusion of trperiod 296–300 with $c_1=O(1+\log b_1)$. The same powering argument applied to a fixed nonidentity homothety $1\bmod4$ supplied by Bogomolov gives $c_2$ of this order.

If a primitive row $\lambda$ reads the translation subgroup $U_2$ in $2^m\mathbb Z_2$, stability gives that $\lambda a$ reads it in $2^{m-c_1}\mathbb Z_2$ for every integral $a$ in $\mathcal A$. Project $v\lambda$, $\lambda(v)=1$, onto the rational endomorphism algebra using the trace pairing. After splitting the faithful semisimple representation the pairing is a sum of nondegenerate matrix pairings with positive multiplicities. Projection is trace preserving and an endomorphism-bimodule map. Its tensor expression is a fixed sum $X\mapsto\sum a_iXb_i$ with both factors in the commutant $\mathcal A$. Clear fixed denominators. The projected trace was 1, so its integral multiple has bounded common divisibility. This yields a primitive endomorphism in the completed order taking $U_2$ into $2^{l}T_2A$, $l=m-c_1-O(1)$.

For $l>0$ lift it modulo $2^l$ to an actual endomorphism $\varphi$. Its Kummer class vanishes on the torsion kernel and inflates from $H_1$. Comparing the cocycle on $ug$ and $gu$ for the central homothety gives $(u-1)c(g)=(g-1)c(u)$. Thus $2^{c_2}\varphi P$ is divisible by $2^l$ in $A(L_1)$. If $l>c_2$, primitivity forces a saturation coset of order at least $2^{l-c_2}$. The preceding index bound gives $m=o(\log k)$ uniformly in the row. A missing rational direction would give arbitrarily large $m$, and Smith normal form detects the largest elementary divisor by a primitive row. Restriction to $L$ loses at most the subpower extension degree. This proves the asserted ball. Fixed multiples and fixed extensions cost only $O(1)$ additional bits.

## One closed point

Write $D$ now for the extra dyadic level, $N$ for the short level and $n_0=ND$. For large $k$, $2^{s_k}\mid D$. Choose the arithmetic component of the full marking torsor containing the split lift. Its right stabilizer $H$ acts simply transitively on each fibre of that component, because any right translation carrying two points of the component into one another stabilizes it. It contains the translations $2^{s_k}(\mathbb Z/n_0)^h$ by the generic calculation. The full torsion field fixes the roots of unity by the Weil pairing, using the polarization on all $2$-power torsion. The subgroup of translations is invariant under changing the reference.

The record $z=b^{-1}(r-r_{\rm spl})$ transforms by $z\mapsto M^{-1}(z+u)$. All records in its orbit occur $|H|/|\mathcal O|$ times. Pass to the relative constant field $F_0$, so the cover is geometrically integral of degree $e_0$ with $[F_0:E_0]e_0=(\deg\mathcal Z)|H|$. Each split lift fixes its own embedding of $F_0$. Applying [S] (iii) **once** and summing the disjoint events for a record gives mass at least
$$
 \frac{|H|}{|\mathcal O|}\frac{c_0\rho}{[F_0:\mathbb Q]e_0}
 =\frac{c_0\rho}{[E_0:\mathbb Q]\deg\mathcal Z\,|\mathcal O|}.
$$
Use $|\mathcal O|\le n_0^h$. No bound on $[F_0:E_0]$ remains. Passing to larger fields for subsequent finite markings preserves the masses.

For uniform $\varpi\in2^{s_k}(\mathbb Z/D)^h$, the shifts $Nb_{n_0}\widehat\varpi$ run exactly once through the $D/2^{s_k}$-torsion. At infinity this gives a translated full grid, with mass bounded below in a fixed interior box. At the receiver request the record $-\widehat\varpi+D\nu$. It belongs to the translation subgroup. Then $r_\varpi=r_{\rm spl}+b_N\nu$ and $Q_\varpi=[N]r_{\rm spl}$. The same algebraic choice supports every request with separate embeddings. No intersection of distinct receiver events and no union bound over every $\varpi$ is used. See trperiod 476–612.

## Ordinary jets and the constant in the dimension bound

At the actual point the relift is $Y=l(Q)$, $DZ=Z_0+[D]Y-l([D]Q)$. Applying the logarithm checks the sign. The fixed locus of $(P,1+Z_0)$ is smooth on an open containing its generic point. A fixed nonvanishing there persists on the approximating sheet by proximity. Its value at the algebraic point remains nonzero under every embedding. The same argument separately on each good receiver event ensures the denominators of the doubling chain at each $Q_\varpi$ are nonzero everywhere. Nonvanishing is the only assertion transferred this way.

The division pullback has diagonal differential blocks $d[D]$ and $D\,1$. It is étale. After clearing only these unit denominators and including the chart equations, the completed local quotient is a power series ring in the same $r=\dim V\le h-1$ variables at every common centre. For order below $i$, the dimension is $\binom{r+i-1}{r}\le i^{h-1}$, since each exponent is less than $i$. This includes $r=0$. Multiples by monomials of degree below $R$ of the ideal generators suffice by translation of the monomial basis. All lifts have the **same** dimensions. The bound has coefficient 1 independently of $R,d$.

At each duplication the degree and one plus the logarithm of the coefficient norm grow by at most a fixed factor. The number of duplications is $\log_2 D$. Fixed expressions in the original inputs or outputs, derivatives and fixed-size minors cost a fixed further factor, and $Z$ enters affinely with denominators depending only on $Q$. Thus the exponent of $D$ can be fixed before $R,d,M_0$. These are precisely the bounds used later, without a smoothness assumption on the entire approximation variety.
