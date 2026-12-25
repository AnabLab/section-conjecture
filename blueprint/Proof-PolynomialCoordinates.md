# Which polynomial coefficients enter the path substitution?

[Proof checks](ProofChecks.md) · [Integral rank charts](Proof-RankTable.md) · [Frame samples, #2113](https://github.com/AnabLab/section-conjecture/issues/2113) · [Measured lists, #2098](https://github.com/AnabLab/section-conjecture/issues/2098)

25 December 2026 · §§14–17 · Checked at [a7b4040f](https://github.com/AnabLab/section-conjecture/commit/a7b4040fe01dfd9d7526d395fc319dbebce2b293).

**Finding.** The affine polynomial substitution of the manuscript works over the entire digit ring. There is a mismatch in a proposed identification of its input vector. The complex calculation uses ordinary monomial coefficients. The arithmetic routine takes falling-factorial coefficients. For degree at least two, passing the former directly to the latter, as in [`Presentation.polynomial`](https://github.com/AnabLab/section-conjecture/blob/a7b4040fe01dfd9d7526d395fc319dbebce2b293/SectionConjecture/LogBound/JointPlan/Centres/Source.lean#L30-L46), changes the polynomial. Insert the integral conversion **before** the frame action. Below are the proof and the exact consequences for the ten rows and the varying probe.

## 1. The mathematical operation

Put $A_b=\mathbb Z/2^b$ and let $\mathcal P_d$ be the free module of formal polynomials of total degree at most $d$ in $h$ variables. Changing the path and the cycle basis acts as

$$
  F(P)(Z)=uP(UZ+c),\qquad U\in\operatorname{GL}_h(A_b),\quad
  u=\chi^R\in A_b^\times .
$$

In [the path convention](../manuscript/relativepaths.tex#L1-L21), $c=-v_0$. This follows by writing the new path and basis in the old ones, then applying the Tate factor. The inverse rescales by $u^{-1}$ and substitutes $U^{-1}(Z-c)$. This is valid over rings with zero divisors. The [relative period rows](../manuscript/trperiod.tex#L1049-L1071) evaluate a polynomial in the path coordinates. The [loss calculation](../manuscript/trrank.tex#L514-L526) is free to compute a determinant in the falling-factorial basis. Passage between these two descriptions needs no division by a factorial.

## 2. The literal input at the checked commit

Write $\mu$ for a multi-index of total degree at most $d$. On two copies of the same array type put

$$
 M(x)=\sum_\mu x_\mu Z^\mu,\qquad
 W(y)=\sum_\mu y_\mu\prod_{j=1}^h\prod_{0\le r<\mu_j}(Z_j-r).
$$

* [`Centres.polynomial`](https://github.com/AnabLab/section-conjecture/blob/a7b4040fe01dfd9d7526d395fc319dbebce2b293/SectionConjecture/LogBound/JointPlan/Centres/Effects.lean#L19-L24) uses $M$ over $\mathbb C$. The same vector $P$ goes into [the relative row constraint](https://github.com/AnabLab/section-conjecture/blob/a7b4040fe01dfd9d7526d395fc319dbebce2b293/SectionConjecture/LogBound/JointPlan/Centres/Extension.lean#L70-L79) and [the ambient matrix](https://github.com/AnabLab/section-conjecture/blob/a7b4040fe01dfd9d7526d395fc319dbebce2b293/SectionConjecture/LogBound/JointPlan/Centres/Source.lean#L75-L80).
* [`ShortTranslations.term`](https://github.com/AnabLab/section-conjecture/blob/a7b4040fe01dfd9d7526d395fc319dbebce2b293/SectionConjecture/LogBound/ShortTranslations/Evaluation.lean#L19-L30) and [`write`](https://github.com/AnabLab/section-conjecture/blob/a7b4040fe01dfd9d7526d395fc319dbebce2b293/SectionConjecture/LogBound/ShortTranslations/Basis.lean#L19-L28) give $W$ over $A_b$. The proved [`Frame.identity`](https://github.com/AnabLab/section-conjecture/blob/a7b4040fe01dfd9d7526d395fc319dbebce2b293/SectionConjecture/LogBound/ShortTranslations/Frame.lean#L32-L44) says $W(\operatorname{act}_F y)=F(W(y))$.
* Thus if the source columns are the geometric monomial columns, the direct assignment $y=x$ in the projection gives $F(W(x))$. The required answer is $F(M(x))$.

For $h\ge1,d\ge2,b\ge1$ take the unit column at $2e_1$. For the identity frame the answer would be $Z_1(Z_1-1)$ in place of $Z_1^2$. At the request $e_1$ their values are $0$ and $1$. This works already at one bit. Even allowing a different affine frame cannot realize the required identity on all columns. The constant column forces the unit and the linear columns force the affine substitution. The quadratic discrepancy then survives by invertibility of $F$. For $d\le1$ the two assignments coincide.

This is an obstruction to the **literal geometric realization** of that field with these two conventions. The rank lemmas deduced under the field's hypothesis are consistent. The calculation does not disprove the manuscript or the existence assertion of `measured_lists`.

## 3. Integral conversion and where to put it

There is a unique integral matrix $B$ such that $WB=M$. Each product defining $W$ has leading monomial $Z^\mu$ with coefficient one and all other terms of strictly smaller total degree. Subtract top terms and descend on degree. This constructs $B$ and its inverse over $\mathbb Z$. Explicitly, the column at $\mu$ has entry $\prod_j S(\mu_j,\lambda_j)$ at $\lambda$, where $S(n,k)$ are Stirling numbers of the second kind. The recurrence follows from $Z(Z)_k=(Z)_{k+1}+k(Z)_k$ for the falling power $(Z)_k$.

This one fixed conversion works on every digit band. Reduction commutes with it. One may also define its reduction by [`ShortTranslations.basis`](../SectionConjecture/LogBound/ShortTranslations/Basis.lean#L32-L54) inverted on the formal monomial sum. Uniqueness uses the polynomial identity in the coefficient ring. For instance $Z^2-Z$ over $\mathbb F_2$ vanishes as a function on the field but has nonzero coefficients.

For $x_P(\mu)=x(\mathrm{inr}(\mathrm{inl}\,\mu))$, the direct formulation is

$$
 a.\mathrm{poly}(e.\mathrm{basis}(x))=\operatorname{act}_F(Bx_P),
 \qquad\text{equivalently}\qquad
 W(a.\mathrm{poly}(e.\mathrm{basis}(x)))=F(M(x_P)).
$$

Use the conversion once on going from the integral geometric columns to the arithmetic coefficient block. Thereafter [`Reads.path`](../SectionConjecture/LogBound/NominatedFrames/Readings.lean#L34-L45) compares two $W$-readings, and [`Transition.polynomial`](../SectionConjecture/LogBound/NominatedFrames/Transition.lean#L41-L58) acts directly on those arrays. In fact $W^{-1}F_2M=(W^{-1}F_2F_1^{-1}W)(W^{-1}F_1M)$. Inserting another $B$ on changing from one nominated frame to another would count the conversion twice.

Keep the geometric flag matrices and the $D$ columns as they are. The scalar torus copies use [`read`](../SectionConjecture/LogBound/TorusActions/Cast.lean#L26-L40) with [ordinary `fromCoeffs`](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/NumberTheory/Transcendence/Shared/PolyAction/Coords.lean#L111-L125), followed by variable renaming. They do not need this conversion.

## 4. Three uses in the rank charts

The following checks suffice for [the chart calculations](https://github.com/AnabLab/section-conjecture/blob/a7b4040fe01dfd9d7526d395fc319dbebce2b293/SectionConjecture/LogBound/JointPlan/Centres/Charts.lean#L469-L508) with the corrected projection.

| Test | Check on the coefficient block |
|---|---|
| [`poly_eq_zero_iff`](https://github.com/AnabLab/section-conjecture/blob/a7b4040fe01dfd9d7526d395fc319dbebce2b293/SectionConjecture/LogBound/JointPlan/Centres/Source.lean#L58-L64) | Both $B$ and the frame act by automorphisms, so the kernel is unchanged. This applies to every $2^j$ divisibility cut as well. |
| [`poly_origin`](https://github.com/AnabLab/section-conjecture/blob/a7b4040fe01dfd9d7526d395fc319dbebce2b293/SectionConjecture/LogBound/JointPlan/Centres/Source.lean#L65-L73) | When $c=0$, the constant coefficient is $u x_P(0)$. Every nonconstant falling product vanishes at zero. |
| [`pc_core`](https://github.com/AnabLab/section-conjecture/blob/a7b4040fe01dfd9d7526d395fc319dbebce2b293/SectionConjecture/LogBound/JointPlan/Centres/Charts.lean#L702-L708) | $B$ carries the constant line onto itself, as do the affine substitution and its inverse. The equation input must still be zero. |

In [`TestsAt`](../SectionConjecture/LogBound/JointPlan/Tables.lean#L31-L55), $PI$ uses the whole polynomial block, the equation row uses its kernel, $P_c$ and $P_c C$ use its constant line, and the top row is unrestricted. The $G$ row uses the arc hyperplane at the origin, with the arc frame centered at torsion so that $c=0$. Its opposite graph $N=-X$ is unchanged. The other four rows are on the scalar list. The raw graph itself depends on the duplicate projection, which is unchanged by [the construction of `central`](../SectionConjecture/LogBound/MarkedWires/Diagonal.lean#L50-L79).

The three displayed checks give a second way to reuse the rank calculations. Build the **charts only** with an auxiliary polynomial projection on the identical raw subgroup which reads the geometric array directly. The ten restricted subgroups just listed are equal to the actual ones, so every chart assertion about the image can be transported along those equalities with the same integer matrix. The complex calculation, the kernel shifts and the bounds on the columns then stay literally the same. This route requires separating the chart calculation from the observations in [`FromCentres` and `Frame.Samples`](../SectionConjecture/LogBound/JointPlan/Centres.lean#L49-L78). It does not automatically construct a sample or [`Probes`](../SectionConjecture/LogBound/MeasuredFlags/Probes.lean#L76-L89) on the auxiliary diagram.

The direct formulation in §3 avoids this separation. Even if recording the conversion on a filtered quotient, both $B$ and $B^{-1}$ preserve degree cutoffs because all extra terms have smaller degree. In particular they respect the order of the markers $m_0+j/2$. Their integer entries depend only on $h,d$. No estimate here treats a nonorthogonal change of basis as a finite isometry or moves a digit carry through two different temperatures.

## 5. The varying probe still reads the actual polynomial

At a translated point $\nu$, the desired row is $\operatorname{ev}_\nu W$ on the arithmetic block. In the common nominated frame its pullback to the geometric coefficients is

$$
  x_P\longmapsto u\,M(x_P)(U\nu+c).
$$

This follows from the corrected projection. For a transition between two nominated frames, use the transition's own unit and displacement in [`Frame.entry` and `preimage`](../SectionConjecture/LogBound/ShortTranslations/Frame.lean#L45-L62). If the input is divisible by $2^\ell$ and the displacement agrees with $\nu$ modulo $2^m$, the two untwisted evaluations agree modulo $2^{\ell+m}$ by polynomial substitution over the integers. This is enough for the cut to $n\le\ell+m$. The unit does not affect divisibility. The interpolation determinant is unchanged since the conversion has determinant one.

This distinction matters for [`Steps.V`](../SectionConjecture/LogBound/MeasuredFlags/Steps.lean#L69-L81). The example at $e_1$ in §2 has identical zero, constant-line and origin tests in both conventions, yet its translated evaluations differ. The same physical readings must supply every request. Keep the true projection for all of them.
