# Which ranks can be fixed across the lifts?

[Proof checks](ProofChecks.md) · [The arc and the two flags](Proof-ArcFlags.md) · [Column counts](Proof-Bands.md) · [The rank table](Proof-RankTable.md)

25 December 2026 · §§12–14 and 17 · [common Hodge data, #2116](https://github.com/AnabLab/section-conjecture/issues/2116) · [proposed interface, #2331](https://github.com/AnabLab/section-conjecture/pull/2331)

**Result.** Use the actual smooth neighbourhood at the ordinary points. In one étale coordinate choose a nonzero representative of the zero digit in the interpolation of §13. Then at every order $1\le i\le R$ the ranks in [`SameRanks`](https://github.com/AnabLab/section-conjecture/blob/1ac4fb5a65255d3a431ef6ca35549afe75f9df72/SectionConjecture/LogBound/JointPlan/Centres/Lift.lean#L29-L35) are

$$
\binom{n+i-1}{n},\qquad
\binom{n+i-1}{n}-\binom{r+i-1}{r},\qquad i-1 .
$$

Here $n$ counts point variables and $r$ is the dimension of the smooth locus used for the equations. The omitted untwisted Hodge index in [`LiftGeometry`](https://github.com/AnabLab/section-conjecture/blob/1ac4fb5a65255d3a431ef6ca35549afe75f9df72/SectionConjecture/LogBound/JointPlan/Centres/Lift.lean#L102-L127) is $d$. These conclusions apply to the unperturbed complex frames, uniformly over all sufficiently large scales, retained lifts and choices of complex embedding. The calculation of the actual length and the bounds on nonzero minors are separate.

## 1. What the text needs

Write $g=\dim A>0$ and $h=2g$. In [trperiod 628–708](../manuscript/trperiod.tex#L628-L708) the required deficiency is at most $i^{h-1}$. For the arc hyperplane the [argument at 1312–1326](../manuscript/trperiod.tex#L1312-L1326) uses only that the omitted line has weight zero and Hodge index in $[0,d]$. This suffices for the lower length bound. Equality of that index across a family is stronger. The [reference-lift construction](https://github.com/AnabLab/section-conjecture/blob/1ac4fb5a65255d3a431ef6ca35549afe75f9df72/SectionConjecture/LogBound/JointPlan/Centres/Lift.lean#L176-L186) also uses equality of the three ranks to identify the abstract jet spaces and transport the dimensions. We verify both additions.

Use the fixed affine embedding, with the translated étale coordinates of $A$, the $h$ torus entries $y'(T+l(Q))$ and the $h$ entries $1+Z$. All these are independent **ambient variables**. In the actual graph the first two lists are functions of the group point. Include the graph equations there. Use all the prescribed monomial multiples and all output monomials of degree $<2R-1$, with the point and time variables among the output variables. A fixed format can have redundant or zero equation generators as in [the column calculation](Proof-Bands.md). These add input columns to be counted in the lengths. Choose the ordinary point and polynomials over the field of the lift with its actual embedding. This is needed for [`PairAt.place`](../SectionConjecture/LogBound/JointPlan/Centres/Pair.lean#L87-L103).

## 2. The equation rank at an ordinary point

In characteristic zero the map

$$
 (Q,Z)\longmapsto ([D]Q,\ DZ+l([D]Q)-[D]l(Q))
$$

is étale on the indicated open. Its base is étale, and over it the linear part on the vector fibre is $D$ times the identity. At every selected algebraic point the denominators are units in the local ring. The nonvanishing conditions verified at a chosen finite-place embedding persist under every other embedding. Consequently the pulled-back ideal, together with the affine embedding equations, defines a smooth germ of the same dimension $r<h$ at every lift. This uses generators of the defining ideal on the smooth open. Set-theoretic vanishing by itself would be inadequate, for instance with squared equations.

Put $P_i=\mathbb C[\delta x]/(\delta x)^i$, and let $E_i$ be the span of the Taylor rows at the ordinary point. Every multiplier modulo the $i$th power of the maximal ideal is represented by a polynomial of degree $<i$. Translation expresses the centered multipliers by the original monomials of degree $<R$. Thus $E_i$ is the full truncated ideal, by [`Ambient.ideal`](../SectionConjecture/LogBound/Equations/Ambient.lean#L74-L90). Completion identifies $P_i/E_i$ with jets in $r$ parameters. The monomial count gives the first two ranks and

$$
 \dim(P_i/E_i)=\binom{r+i-1}{r}\le i^r\le i^{h-1}.
$$

For [`LiftChart.change`](https://github.com/AnabLab/section-conjecture/blob/1ac4fb5a65255d3a431ef6ca35549afe75f9df72/SectionConjecture/LogBound/JointPlan/Centres/Lift/Jets.lean#L25-L42) one only needs [first-order recovery](../SectionConjecture/LogBound/Equations/Pullback.lean#L21-L31). Pick $r$ ambient displacements whose images form a basis of the cotangent space of the smooth germ. Use $r$ auxiliary variables, all free, centered at zero. This [auxiliary system](../SectionConjecture/LogBound/Equations/Jacobian.lean#L26-L40) has no dependent equations. Send the variables to the chosen displacements. Each ambient displacement is a linear combination of them modulo the actual equations and the square of the maximal ideal. Reduction to $P_i$ gives the required recovery, also for $i=1$ or $r=0$. The ordinary equation list used to form $E_i$ is unchanged. This construction separates the deficiency bound from the equality of ranks, for which we used smoothness.

## 3. A uniform punctured complex disk

Use [the digit algebra](../manuscript/trperiod.tex#L824-L855) with $b=2R-1$ and $T_0=\theta+\epsilon$ in $\mathcal O_{F_{\mathfrak p}}[\epsilon]/(\epsilon^b)$. Its quotient by $T_0$ is $\mathcal O_{F_{\mathfrak p}}/(\theta^b)$. In the first étale coordinate take $\theta^b$ to represent the zero class. Subtracting a representative still leaves a multiple of $T_0$. Multiplication by $T_0$ has determinant $\theta^b\ne0$, so division on its image is unambiguous. Its powers tend to zero in the local topology. This proves the same interpolation identity for the entire jet at the selected finite place, even for the zero target. It uses one fixed finite alphabet.

Write the resulting first coordinate displacement as $q(t)=\sum_{j\ge1}a_jt^j$, including the fixed scaling $A_1p^{c_1}$. The nonzero digits and the finite number of embeddings of their field give $|a_1|\ge c>0$ and $|a_j|\le C$, uniformly over every choice of the small division. For $0<|t|\le s<1$,

$$
 |q(t)/t-a_1|,\quad |q'(t)-a_1|
 \ \le\ C\big((1-s)^{-2}-1\big).
$$

Choose $s$ in the common chart disks with this bound $<c/2$. Then $Q_k(t)\ne0$ and $Q'_k(t)\ne0$. The complex times $|t|=\exp(-c_* k^a)$ are eventually in this punctured disk uniformly for $a\ge a_->0$ and fixed $c_*>0$. The series may depend on the division at scale $k$, before the record is selected. The estimate requires no common series across $k$.

The digit choice is an explicit supplement to [the construction as written](Proof-ArcFlags.md#the-diagonal-and-the-omitted-dimension). With zero digits throughout one could get the constant arc for the zero target. Also the prescribed jet at the **finite** time $\theta$ has zero linear part for $b\ge2$. Neither is the derivative used in the next calculation. Work at the complex time before imposing the small displacements, as in [trperiod 1018–1033](../manuscript/trperiod.tex#L1018-L1033).

## 4. Two independent comparisons of jets

Recenter the point entries at their values at that complex time. Their displacements have zero constant, and one has nonzero linear coefficient by §3. The first $i-1$ positive powers of this displacement have a triangular matrix in the positive time powers of degrees $<i$, with nonzero diagonal. This proves the third rank for [`subst`](https://github.com/AnabLab/section-conjecture/blob/1ac4fb5a65255d3a431ef6ca35549afe75f9df72/SectionConjecture/LogBound/JointPlan/Centres/Lift/Jets.lean#L145-L153), including $i=1$ when the target is zero.

Write $P_i^+$ for the kernel of the constant coefficient, $T_i^+$ for the positive time powers, and $P_i\oplus T_i^+$ for the joint space. The time subspace is $\mathbb C1\oplus T_i^+$. For the ordinary comparison, match bases of $E_i$ and extend to bases of $P_i^+$. Fix constants and positive time powers. For the arc comparison, match bases of the kernels of substitution on $P_i^+$ and adjoin lifts of the same basis of $T_i^+$. Again fix constants and time powers. This gives the substitution identity on the whole joint space. There is no requirement to carry the equation space by this second map. These are the two comparisons in [`SameRanks.nonempty_coordinates`](https://github.com/AnabLab/section-conjecture/blob/1ac4fb5a65255d3a431ef6ca35549afe75f9df72/SectionConjecture/LogBound/JointPlan/Centres/Lift.lean#L57-L96). No size bound on the basis changes follows from this argument.

## 5. The omitted Hodge index

In [trperiod 1037–1071](../manuscript/trperiod.tex#L1037-L1071) put $Y'=T+l(Q)$ and work before the twist. Relative cohomology gives

$$
0\longrightarrow\mathbb C(0)\longrightarrow
 H^1(B',\{0,Y'\})\longrightarrow H^1(A)\longrightarrow0.
$$

The vector kernel has contractible fibres. The left generator is the boundary coordinate. Invariant holomorphic forms of $A$ pull back to relative classes in $F^1$ with zero boundary correction. They span $F^1$ by strictness, since the line has type $(0,0)$. Complete this list by lifts of the conjugate basis on the weight-one quotient.

Use a rational path and a real cycle basis. In the slice $t_0=1$ these $h$ classes are affine polynomials. Their linear parts give an invertible period matrix, since the absolute classes form a basis. The conjugate of each linear part is the linear part of its paired class. This verifies the two conditions on [`PeriodMarking`](https://github.com/AnabLab/section-conjecture/blob/1ac4fb5a65255d3a431ef6ca35549afe75f9df72/SectionConjecture/LogBound/JointPlan/Centres/Lift/Marking.lean#L112-L124). One can take complex linear combinations of the invariant rows of the comparison to obtain these classes. The original de Rham rows need not already come in conjugate pairs. Changes of the real path add constants.

In the symmetric power, complete each monomial to degree $d$ with boundary factors. The induced weight is the number of weight-one factors. The Hodge index counts factors in the first list. Conjugation on the graded pieces exchanges the lists, since terms involving the extra constants have lower weight. This gives [the required bidegrees](../SectionConjecture/LogBound/JointPlan/Centres/Hodge.lean#L148-L182).

On the arc use the torsion splitting at $T$ and transport it locally. Choose a logarithm of $T$ represented in the cycle basis by a rational vector $x_T$ with $\Omega x_T=\log_{B'} T$. Such a vector is obtained by dividing an integral period by the order of $T$. The constant term in this marking evaluates on the transported path at $x'=x_T$. By the sign of [the period row](../manuscript/trperiod.tex#L1049-L1059), for $\omega$ pulled back from $A$ this gives

$$
 \langle\omega,\Omega x_T-\log_{B'}(T+l(Q_k(t)))\rangle
   =-\langle\omega,\log_A Q_k(t)\rangle.
$$

The right side is nonzero for some $\omega$ by §3, local invertibility of the logarithm and duality with invariant forms. Its $d$th power is the evaluation of a class in $F^d$. This hits the one-dimensional quotient, and $F^{d+1}=0$. Hence the omitted index is $d$ at every one of these lifts. At the limiting torsion point itself all the first-list constant terms vanish, so every class in $F^1$ evaluates to zero there and the index is zero. Passing to the limiting point before taking the rank could give the wrong answer.

## 6. What remains for the application

Use a reference lift of the sample, the common column sizes, and the five actual lengths. The argument supplies the rank and omitted-index equalities of §1. Further identifications still have to implement the arithmetic coefficient basis, the two flags on the saturated restriction and the length formulas. A change from monomial coefficients to falling factorials, if used on the finite labels, has to respect the meaning of the geometric polynomial in this calculation.

The inverse costs at the **ordinary** point use [the minor test](../SectionConjecture/LogBound/JointPlan/Centres/Minors.lean#L103-L125) at $u_i=w_i^2$. The height argument [trrank 209–220](../manuscript/trrank.tex#L209-L220) discards mass $O(k^{-10a_++\tau_1/2})=O(k^{-9a_+})$ before conditioning. One must include this test in [the actual selection](../manuscript/trsync.tex#L51-L68). Conditioning on an event of probability bounded below loses at most a fixed factor here. Rank equality gives no such estimate on a small minor or on an arbitrarily conditioned set.
