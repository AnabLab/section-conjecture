# One local Abel comparison suffices at the last step

**Scope.** This is a weakening of the sufficient hypothesis in [the pointed-cover argument](https://github.com/AnabLab/section-conjecture/blob/8d223339c720adde60599be82140225d8260afe2/blueprint/Proof-PointedCovers.md). It concerns the full group over a number field. It says nothing about recovering the intermediate point from the weak comparison alone. It leaves the hypotheses used to *prove* that comparison unchanged.

## 1. The finite ambiguity

Fix one finite place $v\mid\ell$ of $K$ and a prolongation $V$. For every smooth proper geometrically connected curve $X/K$ of genus at least two with a continuous **full** section $s$, assume there exists $x\in X(K)$ such that on $D_V$ the geometrically abelian $\ell$-adic difference of $s$ and the point section $t_x$ vanishes in $H^1(K_v,V_\ell J_X)$.

Here the integral difference is the class of $s(g)t_x(g)^{-1}$ in $T_\ell J_X$ after projecting the geometric group. Changing paths adds a coboundary. Restriction to $D_V$ uses its identification with $G_{K_v}$. For $\ell=3$ this hypothesis follows from [the intermediate conclusion](../SectionConjecture/PartI/Main.lean#L9879-L9895) applied separately to every curve, under its listed inputs. A new curve can have a different auxiliary tower prime, tower depth, and list of exceptional loci.

Let $A=J_X(K_v)$. Choose an open subgroup $L$ in a logarithm chart isomorphic to a finite-rank $\mathbb Z_\ell$-lattice, and put $M=[A:L]$. Then

$$
 \bigcap_{a\ge1}\ell^a A\subseteq A[M].
$$

Indeed $M$ carries the intersection into $\bigcap_a\ell^a L=0$. If the image of a point $P\in A$ in $H^1(K_v,V_\ell J_X)$ vanishes, multiply a rational bounding cochain by $\ell^d$ to make it integral. For each $a$, finite Kummer exactness puts $\ell^dP$ in $\ell^a A$. Thus $M\ell^dP=0$, so $P$ is torsion. Since $MP\in L$ and $L$ is torsion free, **the same $M$ kills $P$ independently of $d$**. When testing full abelianization integrally one can instead use $M\ell^a$ at each level to obtain $P=0$.

## 2. Recover the global point

Write $\Pi=\pi_1(X)$ and $\Delta$ for the geometric kernel. For each open normal $U\lhd\Pi$ put

$$
 D_U=\Delta\cap U,\qquad B_U=D_U s(G_K).
$$

The cover $f_U:Y_U\to X$ for $B_U$ is geometrically connected since $\Pi=\Delta B_U$. Its genus is $1+(g_X-1)[\Delta:D_U]$. The full section corestricts to $B_U$, so the hypothesis gives $y_U\in Y_U(K)$. Work in one algebraic closure, so the comparison is at the same $V$ on every cover. By functoriality of the geometric abelianization the image section of $f_U(y_U)$ and the section of $x$ have the same rational Kummer class there. In detail, map the difference upstairs along $T_\ell J_{Y_U}\to T_\ell J_X$, then subtract the difference for $x$. For two point sections the result is the Kummer class of their Abel difference, as is seen by pulling $[\ell^a]$ back along the Abel map at $x$.

Therefore every image lies in the fixed finite set

$$
 S=\{z\in X(K):[z-x]\in J_X(K)[M]\}.
$$

Vanishing of the multiple can be checked after embedding into $K_v$. Finiteness follows from the finite group scheme $J_X[M]$ and injectivity of the based Abel map. For the latter, a nonzero principal difference of two points would give a map of degree one to the projective line.

For $U'\subseteq U$ we have $B_{U'}\subseteq B_U$. Hence $S\cap f_U(Y_U(K))$ are nonempty subsets of a finite set whose every finite intersection is nonempty, by taking the intersection of the corresponding open normals. Take $x_*$ in their intersection. This argument needs no finiteness theorem for $X(K)$ and allows $x_*\ne x$.

For each $U$ take a rational lift of $x_*$ to $Y_U$. The corresponding global point section has image in $B_U$ and is geometrically conjugate in $\Pi$ to $t_{x_*}$. In the function-field formulation one conjugates the two prolongations and corrects the action on constants in the decomposition group of the rational point. Thus there is $a_U\in\Delta$ with
$$
 a_Ut_{x_*}(g)a_U^{-1}s(g)^{-1}\in D_U\subseteq U
 \qquad(g\in G_K).
$$
These congruences are global since the lift is rational over $K$. The closed subsets of $\Delta$ defined by the congruences modulo $U$ have the finite intersection property. [Compactness](../SectionConjecture/PartI/Main.lean#L10500-L10537) gives one conjugator. Full conjugacy of two point sections implies equality by the all-orders argument in §1. Together these statements give bijectivity subject to the universal intermediate hypothesis.

## 3. Why different local tests cannot be substituted

* A single pro-$\ell$ comparison can miss torsion even in the best case of equality of integral classes. For the completion of $y^2=x^5-1$ over $\mathbb Q$, $Q=(1,0)$ and $O=\infty$ give $\operatorname{div}(x-1)=2Q-2O$. The nonzero class has compatible divisions by every odd prime. Also $\operatorname{div}(dx/y)=2O$, so an arbitrary mixture of these two points at the finite places passes the canonical Abel test $[2x-K_X]=0$. This does not give the first test of [§6](../manuscript/cuttest.tex#L12-L44) or the tests on covers.
* The local lattice in §1 needs $v\mid\ell$. In another residue characteristic multiplication by $\ell$ is an automorphism on a small formal subgroup, so the intersection can contain an open subgroup.
* Containment of the Abel image of a local point in the closure of the global Mordell–Weil group at one good split prime of positive reduction rank can be very weak. For example consider
$$
 y^2=x^5-18645x^2+193238x+1
$$
over $\mathbb Q$. Modulo 11 the right side is $x^5+x+1$. A common root with its derivative would satisfy $4x+5=0$, but $7$ is not a root. This gives a smooth genus-two completion with good reduction. Counting over $0,1,3,9$ gives $2,2,2,1$ affine points respectively and there is one point at infinity. The trace is $4$, so the reduction has positive $11$-rank by [the determinant argument](../manuscript/splitglobal.tex#L29-L40).

The points $P=(11,-175)$ and $Q=(22,617)$ lie in the disk of $O=(0,1)$. Pull back the formal logarithm via the Abel map at $O$, with differentials $dx/y$ and $x\,dx/y$. On this disk $1/y$ has integral coefficients and constant term one. At $t=11,22$ the two columns are $(t+O(11^2),t^2/2+O(11^3))^{\mathsf T}$ in valuation notation. Integration of the term of degree $j-1$ costs at most $v_{11}(j)$. The determinant is $11^3$ modulo $11^4$. Hence the closure of $J(\mathbb Q)$ is open in $J(\mathbb Q_{11})$ by taking a common multiple in the logarithm subgroup and using density of $\mathbb Z^2$ in $\mathbb Z_{11}^2$. Its Abel preimage contains a disk of uncountably many points. Thus single-place closure gives no such finite set $S$.

The [simultaneous logarithm test](../SectionConjecture/PartI/LogTest.lean#L41-L62) used *before* this final step obtains one coefficient family at all the required places and uses it on the pointed towers. None of the three examples violates that entire system of hypotheses.
