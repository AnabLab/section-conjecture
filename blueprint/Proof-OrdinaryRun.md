# Which coordinates and modes belong to the shared scalar transport?

[All mathematical checks](ProofChecks.md) · [Last gates](Proof-LastGates.md) · [Column types and marked roots](Proof-Bands.md) · [Scalar junction](Proof-ScalarJunction.md)

25 December 2026 · §§17–18, 21–23 and Appendix B

**Conclusion.** Count a pure logarithmic step for each independent torus coordinate. Count one mode register for that step, even if its complex estimate uses a separated intermediate point. Repeating a variable in the representation of polynomial inputs does not create another torus coordinate. The time coordinate on the arc needs a monomial root in the series calculation.

## 1. Which products are compared?

Start with [trrank 14–42 and 84–115](../manuscript/trrank.tex), [pocode 12–25 and 363–395](../manuscript/pocode.tex), [trwindow 316–335 and 361–382](../manuscript/trwindow.tex) and [pojunction 119–164](../manuscript/pojunction.tex). The construction follows the [transport from the split flag in the pinned Schanuel paper](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/The-p-adic-Schanuel-conjecture-December-11-2026/build/main.tex#L10056-L10114).

* At the identity the roots are one. Choose a common generator at the receiver. Fix an ordering of the independent torus coordinates for both calculations. Move them one at a time to the deep starting tuple, using the translation frame. This includes the point coordinates $x$ (among them $y'$ and $1+Z$), time, the fixed algebraic constants in the prescription, the digit base, the ramp, $c$ and $w_0$. Use $2$ for the digit base, $u_0$ for the ramp, $1/D_k$ for $c$ and $2$ for $w_0$. Equal numerical values do not identify the digit base and $w_0$. The [single constant coordinate](Proof-Bands.md#3-one-constant-coordinate-suffices) is an optional way of representing the constants.
* Move the ramp once from $u_0$ to $u$ with the shared code, holding the other coordinates fixed. This finishes $J_e$. In the arc calculation alone, follow it by the two motions of $w_0$ through $1+\theta-t$ to $1$. Those form $D_{\rm a}$.
* The two lists of inputs and outputs within each calculation use a joint frame. For each monomial and sheet combine all the operations, including those with zero effect on the shorter list. The identity $g_A f=f g_B$ of pocode 383–395 uses the same output variables, translation and shared coefficients on the two lists. One step on the two lists uses a single new mode register.
* To compare $J_{\rm a}$ with $J_{\rm b}$, use the moving operands of the **positive** arc and common calculations, for the same request and paired lifts. The common family supplies the other four readings. The additional common test for the negative term of $H$ carries only the internal program. It has no last gate at all. See [trmean 260–274 and 329–343](../manuscript/trmean.tex) and [trchoice 328–330](../manuscript/trchoice.tex). Thus a condition demanding a common positive product in that internal test would address the wrong row.

The order and cutoffs may be chosen alike. Use the same initial label action and code under the identifications, with the previous modes carried passively. The endpoints as series may differ. Equality of the underlying torus values is required after specialization at the receiver. Use the same embedding and shared phases, the actual correction of the arc endpoint and the binomial branches on the small monomials. Then the [relative Taylor coefficients at matched points](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/The-p-adic-Schanuel-conjecture-December-11-2026/build/main.tex#L10192-L10210) agree in common markings, since the other coordinates are held fixed in the Taylor expansion.

In arbitrary compatible markings the change at the target of one step is extended by the identity on the next mode and cancels the inverse change at the source of that step. The remaining change in $J_{\rm a}=C J_{\rm b}$ is taken at $w_0=2$. This is the endpoint distinction in [the report on Proposition B1(b)](https://github.com/AnabLab/section-conjecture/issues/1838). Use the same marked roots of $y'$ and generator on $D_M$ and $D_S$ within each calculation. The two induced changes then agree on their common coefficient vectors. Equality of the powers of the roots alone would allow a shift on one copy.

## 2. An auxiliary point has no additional mode register

For relative jets the [transition formula](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/The-p-adic-Schanuel-conjecture-December-11-2026/build/main.tex#L9238-L9258) is $T_{ab}=U_b U_a^{-1}$. When separation is needed at infinity choose the [intermediate lift](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/The-p-adic-Schanuel-conjecture-December-11-2026/build/main.tex#L9509-L9513) once. With one Taylor space and the same frame and lift at $b$,
$$
 (U_c U_b^{-1})(U_b U_a^{-1})=U_c U_a^{-1}.
$$
Count both estimates when allocating the complex tolerance. The arithmetic gate goes directly from $a$ to $c$.

Here is a test that distinguishes the two conventions even with the same cutoff. Take the constant scalar frame, cutoff two and $a=c=1$, $b=-1$. In the relative coordinate the matrix has rows $(1,b/a-1)$ and $(0,b/a)$. Both legs have the same matrix
$$
 A=\begin{pmatrix}1&-2\\0&-1\end{pmatrix}.
$$
We have $A^2=1$. Putting the legs on separately fresh slots instead gives $A\otimes A$ of trace zero, whereas the identity with one passive slot has trace four. No simultaneous relabelling of the ports removes this discrepancy. In contrast the two final motions in $D_{\rm a}$ use different codes and successive fresh slots, even when their cutoffs coincide. Their justification is [the two-step calculation](Proof-LastGates.md#3-how-the-two-steps-occupy-one-scalar-register).

## 3. Time is stationary during the ramp

Let $N$ be the root order, $e_t=N k_t$ with $k_t>0$, and $z_t$ the root variable, so the arithmetic time is $t=z_t^{e_t}$. At the common centre mark the nonzero constant $\theta$. On the arc the time root is $z_t^{k_t}$. Its value at the chosen point is a root of $\theta$, subject to the marking comparison above. Its constant term in the formal time variable is zero. Thus $c_t(1+f_t)^{1/N}$ with $c_t\ne0$ and $f_t(0)=0$ cannot describe the arc time. The inverse has negative exponent, precluding [an ArcCentre with both support conditions](../SectionConjecture/LogBound/ArcGates/Gate.lean).

Use the [pure variable gate](../SectionConjecture/LogBound/ScalarGates/PureVar.lean) for the initial motion of time on the arc and for the initial motion to $u_0$ when that endpoint is an independent variable. Its inverse has a pole allowance $N k_t+2D e_t$ for Taylor cutoff $D$, equal to $1+2D$ in original time units. This is compatible with [trchoice 79–88](../manuscript/trchoice.tex). The point coordinates that are units still use their displaced series, with their constant roots fixed first.

For the subsequent ramp let $i$ be the ramp coordinate and $a$ an active monomial exponent vector. Apply the [perturbed-root formula](../SectionConjecture/LogBound/ScalarGates/Perturbed.lean) first with the time entry set to one, using constant root one and perturbation zero. Write $\widehat r$ for that tuple and replace just the time root to obtain $r$. On either endpoint the [marked monomial](../SectionConjecture/LogBound/ScalarGates/Sheets.lean) is
$$
 \prod_j r_j^{a_j}
   = z_t^{k_t a_t}\prod_j \widehat r_j^{a_j}.
$$
The same factor occurs in the stationary part with $i$ removed. In these polynomial prescriptions $a_t\ge0$. For the shared list see the polynomial inputs and the positive powers of time in trrank 14–42 and 66–93. For the extra terms see pocode 180–195. The argument would need a new pole estimate for a negative power.

The factor has coefficient one and nonnegative exponent. At nonnegative slopes [bill_monomial](../SectionConjecture/LogBound/ScalarGates/Ramp.lean) gives pole and offset zero. Multiplication preserves the previous upper bound for the stationary part. The time variable is distinct from both ramp axes, so the factor is independent of each axis and has nonnegative support. This proves the additional estimate needed to combine the two types of root. Applying [shapeGate_basic_of_bill](../SectionConjecture/LogBound/ScalarGates/ArcEval.lean) still requires its original inequalities, strict radii and the evaluation identities for the actual marked roots. In particular the pure time step and the stationary time factor must use the same marking.

The [mixed-root estimate](https://github.com/AnabLab/section-conjecture/blob/a43ccb26818c1d8af1759525aa5ad1acfb2bb19f/SectionConjecture/LogBound/ScalarGates/MixedRoots.lean#L238-L337) separates these requirements. Its bound on the gate takes the same integer exponent at the two ramp endpoints. Use a common multiple for their root order. The bound on the stationary time factor needs only nonnegativity of the time exponent. For evaluation as the prescribed time root also impose $N k_t=e_t$. Taking $k_t=0$ would satisfy the cost test and give the wrong root.

## 4. Which variables are repeated?

[RegisterMatch.Parameters](../SectionConjecture/LogBound/RegisterMatch/Parameters.lean) gives the original scalar shape $S$. Its torus variables are $S.Q$. Its polynomial inputs use the subset of variables $Y$ corresponding to $y'$, selected by $S.\mathrm{sel}$. A single block has offset $R>1$ and degree bound $R-1$. Write $L=2R-1$. The [layout](../SectionConjecture/LogBound/RegisterMatch/Layout.lean) uses an [enlarged model](../SectionConjecture/LogBound/PolynomialCopies/Shape.lean) for several such blocks. The [pinned definition](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/NumberTheory/Transcendence/PadicSchanuel/Polylogarithm/PolynomialFlags.lean#L154-L199) permits a selector with repetitions.

Here is a reduction to the [polynomial blocks in the paper](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/The-p-adic-Schanuel-conjecture-December-11-2026/build/main.tex#L8578-L8648), whose variables are subsets. It also checks the extra degrees in the enlarged polynomial representation.

Let $I$ index the copies and fix an anchor $Y_*$ among the original polynomial variables. Introduce a polynomial variable $V_i$ for each $i\in I$, selecting the same argument as $Y_*$. Keep the torus variables unchanged. The enlarged input has degree bound $R$ and offset $R-1$. Make the integral linear substitution
$$
 Z_i=V_i-Y_*,\qquad V_i=Z_i+Y_* .
$$
The change is homogeneous with integral inverse in each degree. It respects the markers and is invertible modulo every power of two. Every input has a unique expansion
$$
 P(Y,V)=\sum_{|\alpha|\le R} Z^\alpha P_\alpha(Y),\qquad
 \deg P_\alpha\le R-|\alpha|.
$$

**Flags.** Centering translates $Y_*$ and each $V_i$ by the same amount. Their difference is fixed. In centered degree $j$ of $P_\alpha$, the full index is $R-1+|\alpha|+j$. The summand is therefore a polynomial block in the original variables of offset $R-1+|\alpha|$ and degree bound $R-|\alpha|$. Their sum is $L$. Its ordinary degree $j$ has marker $200(R-1+|\alpha|+j)+E$ as required in trrank 110–115. This argument works for each flag separately, with its own center.

**Operations.** Take the first Hasse derivative in $V_i$ and then set all $V_j=Y_*$. These operations in this order give exactly $P_{\mathbf e_i}(Y)$. Indeed differentiating in $V_i$ at fixed $Y$ differentiates in $Z_i$, and evaluation kills every remaining positive degree in $Z$. The desired inclusion sends $(D_i)_i$ to $\sum_i Z_i D_i(Y)$. Thus the single derivative on the larger input implements the identity on a block of offset $R$ and degree at most $R-1$, with no division. The other summands have zero multiplier. See [extraction](../SectionConjecture/LogBound/PolynomialCopies/Variables.lean), [the support of the code](../SectionConjecture/LogBound/PolynomialCopies/Code.lean) and [the complex and sheet formulas](../SectionConjecture/LogBound/PolynomialCopies/Effects.lean). A scalar input of degree zero stays in its own slot.

**Marking changes.** The root shift on $V_i$ is the shift on $Y_*$, including when it is nonzero. In the substitution $Y\mapsto\chi Y-v$, each $Z_i$ goes to $\chi Z_i$. Together with the factor $\chi^{R-1}$ this gives $\chi^R$ on each selected block, exactly the change in pojunction 134–141. Independent shifts on the repetitions would introduce a constant term into $Z_i$ and spoil the inclusion. Use an ordering of $S.Q$ for the logarithmic steps and the folded selector on the enlarged polynomial variables. In particular the extra variables do not require extra endpoint roots.

## 5. Removing the extra output degree

The enlarged ambient wire representation admits output degree $L$. The two outputs of trrank 94 have degree strictly below $L$. Here the smaller space is stable. Translation cannot raise degree. On a block of offset $D$ and degree bound $d$, the lift has degree at most $D+d-1$ by the degree estimate in the pinned paper, lines 8627–8636. This is at most $L-1$ for every summand above. The same bound follows directly for a sheet from the factor of degree at most $R-1$ times $D_i$ of degree at most $R-1$. See [the output calculation](../SectionConjecture/LogBound/PolynomialCopies/Output.lean). The degree-$L$ complement by itself need not be stable, since even $(X-v)^L$ can have a nonzero constant term.

To restrict the geometric flags to the desired inputs and outputs, use the changed homogeneous input basis. At either center, take the centered bases of the lower outputs and the lifted wanted inputs. Complete them by the unused input blocks and the centered degree-$L$ output vectors. The first set spans the desired subspace, since all its lift terms are in the lower outputs. The whole basis is flag adapted by the extension formula. The change to the $Z$ variables costs a fixed constant in each direction. For an added centered output column of degree $L$, its degree-$r$ part has ordinary norm $O(k^{2(L-r)})$ from the logarithm bound of trrank 150–154. In moving coordinates the [marker ratio](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/The-p-adic-Schanuel-conjecture-December-11-2026/build/main.tex#L8896-L8916) contributes $O(k^{-200(L-r)})$. The same estimate holds for inverse centering. The unused inputs have the same within-block ratios. The old bounds for the wanted lifted inputs and their inverse block therefore suffice for the enlarged frame as well. This verifies the added part of the [simultaneous frame criterion](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/The-p-adic-Schanuel-conjecture-December-11-2026/build/main.tex#L11312-L11319). Apply the ambient flag corrections of trrank 146–162 before a zero-output condition.

Allow the extra columns in the ambient counts and marker bounds, including marker $200L$ for the output. On finite labels keep the [full action](../SectionConjecture/LogBound/EndpointFlags/Modes.lean) on the enlarged scalar strings, leaving the moving strings passive. At the restriction use [Layout.read](../SectionConjecture/LogBound/RegisterMatch/Labels.lean), which pulls back the characters at each position and is onto. Surjectivity does not make this pullback an equivalence. Neither the flag calculation nor this map authorizes cancelling a tensor factor of an arbitrary joint state.

**Checks and scope.** As a finite check take two original variables, two extra variables, $R=2,3,4,5$ and moduli $2,4,8$. For each monomial of degree at most $R$ in four variables, expand the substitutions and their inverses in both orders. There are $3\sum_{R=2}^5\binom{R+4}4=738$ basis cases. Both extractions agreed in all 1,476 cases. For every pair of residues $(a,b)$ the translation by $(a,b,a,a)$ before the change gave the translation by $(a,b,0,0)$ afterwards, in all 20,664 tests. The symbolic identities above work in every degree.

The argument checks how to represent the prescribed transport. An implementation must still realize the actual codes, fields, common mode counts, radius and cost bounds, and the marked comparison for all paired lifts. A declaration taking those as hypotheses leaves them to the construction of the family.

## 6. From the ramp budget to the two evaluated endpoints

The [pinned construction](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/The-p-adic-Schanuel-conjecture-December-11-2026/build/main.tex#L10104-L10114) uses small monomials near the two endpoints. At the receiver it also uses the same stationary coordinates on the two sides of a Taylor expansion. The following deduction checks the estimates when one implements those steps with the [separate endpoint and stationary bounds](../SectionConjecture/LogBound/ScalarGates/ArcEval.lean). A bound on their product alone would not imply separate bounds on its factors.

### 6.1. Splitting the estimate

Fix one place and coefficient embedding $\sigma$. Use $I_v=1$ at infinity and $0$ at the finite places. Write $r$ for [rootCost](../SectionConjecture/LogBound/ScalarGates/Frame.lean), so $r\le0$, with $r=0$ at a finite place prime to $N$ and $r=-2/N$ at infinity. Let $a,b$ be the two distinct series axes for the ramp endpoints, $i$ the moving torus coordinate, and $k_r>0$ the integer root exponent, with $e_a=e_b=Nk_r$. Use the same stationary data at both ends. For the arc use the time placeholder of §3, so $x_t=1$ and the perturbation at that slot is zero in the following sums.

For each active monomial $m$, let $l=m_i\ge1$ and assume $m_j\le l B_j$ for $j\ne i$, with $B_j\ge0$. Write $x_j$ for the marked constant roots. Put
$$
 C=\sum_{j\ne i}B_j\left(\left|\log\|\sigma x_j\|\right|+I_v/N\right),
 \qquad \beta_m=lC .
$$
The original stationary coordinate series have the bounds required by [bill_pertUnit](../SectionConjecture/LogBound/ScalarGates/Perturbed.lean) at nonnegative slopes $\rho$. The absolute value of the product of the constant roots is bounded by $\exp(l\sum_{j\ne i}B_j|\log\|\sigma x_j\||)$ by [norm_constCoef_le](../SectionConjecture/LogBound/ScalarGates/RootSlope.lean). The product of the unit radicals adds at most $l\sum_{j\ne i}B_j I_v/N$ to the logarithmic offset. In the arc case reinsert the time factor by §3. Thus the stationary part has offset $\beta_m$ and pole zero, at any slopes $h\ge\rho$.

At the axis $a$ the [root slope](../SectionConjecture/LogBound/ScalarGates/RootSlope.lean) contributes $(e_a/k_r)(|r|+C)$. The [full ramp budget](../SectionConjecture/LogBound/ScalarGates/Stored.lean) adds $I_v$ on this axis. The depth of its single exponent $k_r$ is therefore bounded below by
$$
 \frac{k_r h_a}{e_a}\ \ge\ |r|+C+\frac{I_v}{N}.
$$
The coefficient is one. The moving root admits the negative offset $b_a=-(|r|+C+I_v/N)$, since the depth cancels that entire amount. The calculation at $b$ is identical. For both endpoints this gives the required inequality
$$
 \beta_m+l(b_a+I_v/N)=\beta_m+l(b_b+I_v/N)=-l|r|\le r .
$$

For example, take a pure ramp monomial with $l=1$ at infinity, $N=2$, $C=0$ and zero auxiliary slopes. The root slope alone allows depth $1$ and gives $-1+1/2>-1$ in the test. The added unit in the slope gives depth $3/2$ and equality. Thus the use of the full budget matters even for a degree-one monomial. At the tame finite receiver this extra term is zero. There the two offsets are simply $-C$ and the endpoint inequalities are equalities.

### 6.2. Identifying the evaluated roots

Assume strict radii for the chosen slopes, nonzero ramp endpoints, and the local Taylor-variable slope required by the root estimates. The latter is independent of the series axes. Keep the stationary roots free of both ramp axes. Individual units have absolutely convergent radicals by their original bounds. The stationary time monomial on the arc has finite support. For either endpoint, evaluation on the ring of absolutely convergent series gives
$$
 \iota\!\left(\operatorname{ev}\prod_{j\ne i} r_j^{m_j}\right)
   =\prod_{j\ne i}\big(\iota(\operatorname{ev} r_j)\big)^{m_j}.
$$
Here $\iota$ is the norm-compatible embedding at the receiver or the identity at infinity. Only finite products and nonnegative powers occur. If these individual values are the roots in the source marking, the right side is precisely the marked monomial with the moving entry replaced by one. The target gives the same expression because the route keeps every other marked coordinate fixed. At time one must check $(z_t^{k_t})^N=z_t^{e_t}$ and use the same $z_t^{k_t}$ in the initial motion. The power equation alone does not select this root.

At a tame finite place the [principal branch argument](../SectionConjecture/LogBound/ArcGates/Principal.lean) applies to each based perturbation of offset zero. On the marked monomial the full ramp factor has positive degree. Hence the product is based even if the stationary factor has nonzero constant term. Strict interior evaluation gives norm less than one for the sheet argument. With the primitive generator, individual markings and powers aligned, these checks give the hypotheses of *shapeGate_basic_of_bill*. The relative matrix is obtained by *eq_relPort_of_basic*, retaining the endpoint diagonal factors.

### 6.3. The complex sheet branch

At infinity one cannot require the inverse of a moving monomial root to have nonnegative support. For the Taylor coefficients of the inverse root use the factorization in [arcRootsConverge_ramp](../SectionConjecture/LogBound/ScalarGates/ArcEval.lean). Its Laurent monomial is absolutely evaluable at a nonzero endpoint and its remaining factor is the inverse binomial series in the local Taylor variable. For the sheet and its inverse use the two inequalities in §6.1 with the [based product after displacement](../SectionConjecture/LogBound/ScalarGates/ArcForm.lean) and [bill_radical_arch](../SectionConjecture/LogBound/ArcGates/Converge.lean) at powers $1,-1$. This gives absolute convergence of every required Taylor slice. It uses no assumption that the stationary part by itself vanishes at zero.

For the branch, use also the geometric smallness of the monomial at the chosen endpoints, from pocode 189–204 on the retained embeddings and the deep starting estimate. Write $v$ for its marked root at one endpoint, so $|v|<1$. Hold the other axes fixed and multiply this endpoint root variable $z_a$ by $\lambda\in[0,1]$. The marked monomial becomes $\lambda^{k_r l}v$. For sheet $s$, let $w(\lambda)$ be the evaluated constant Taylor coefficient of its radical. The series has nonnegative exponents in this axis and is absolutely convergent at the original radius. The absolute sum there dominates the whole segment term by term. Thus $w$ is continuous. Its value at zero is one since every nonconstant term of the radical contains a positive power of $z_a$. Evaluation of its formal power identity gives
$$
 w(\lambda)^N=1-\zeta^{-s}\lambda^{k_r l}v .
$$
The right side stays in the open right half-plane. Divide $w(\lambda)$ by $\exp(\log(1-\zeta^{-s}\lambda^{k_r l}v)/N)$ using the principal logarithm. The quotient is continuous, takes values in the finite group of $N$-th roots of unity and starts at one. It is identically one. This is exactly the [complex branch convention](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/NumberTheory/Transcendence/PadicSchanuel/Radicals/Branches.lean#L24-L35). At $\lambda=0$ we evaluated only the sheet series. Neither the Laurent inverse nor a gate at the zero endpoint is used. Apply the same proof to the second axis.

This supplies the sheet identification for the [transition on unit roots](../SectionConjecture/LogBound/ArcGates/Transition.lean) under the stated hypotheses. It leaves the actual endpoint data, common fibre identification, admissible slopes and strict radii to be provided by the construction. In particular the estimate does not establish that a separately chosen abstract chart is the marking used in an evaluated gate.

## 7. Can the specialization realize the prescribed time marking?

In [pojunction 119–144](../manuscript/pojunction.tex) the underlying coordinates of the shared steps agree at the receiver. The identity is one of marked transports, with a final change of labels. Fix the generator as in §1. The [mixed evaluation theorem](https://github.com/AnabLab/section-conjecture/blob/3d9b3e8133c046db020a68b9b506ee3e34ea07e9/SectionConjecture/LogBound/ScalarGates/MixedEval.lean#L226-L248) asks for
$$
 \iota(z_t^{k_t})=r_{j_t}
$$
at the start of the common ramp, where $j_t$ is the stationary time coordinate, $t$ its series axis and $r$ the source marking. Nonnegativity of $k_t$ suffices for a cost estimate. For the geometric time coordinate impose $N k_t=e_t$ and $z_t^{e_t}=\theta_p$ as well. The latter conditions determine only the $N$-th power of the left side. At $N=2$ the roots $c$ and $-c$ of the same nonzero value already differ by a translation of one on the two labels.

**One compatible choice.** At fixed arithmetic scale the finite levels for the nominated wires can be fixed before sampling by [trmark 340–363](../manuscript/trmark.tex). The scalar root orders are powers of two by [fxgrid 115–127](../manuscript/fxgrid.tex). For the time coordinate take the largest required order $N_{\max}$ and a root $c_{\max}^{N_{\max}}=\theta$ in the algebraic coefficient field, enlarging the field first. Set $c_N=c_{\max}^{N_{\max}/N}$ at every retained order. These choices and the primitive generators are compatible under taking powers. The sampling embedding for a request sends them to a compatible system in $\mathbb C_p$. Write $c_{\max,p}$ for the image of the largest root, using the [specified field embedding](Proof-Bands.md#14-does-the-correction-depend-on-the-representative).

Use a common time mesh of order $e_t$ divisible by $N_{\max}$ as in [trchoice 199–207](../manuscript/trchoice.tex). Choose $z_t$ in $\mathbb C_p$ with $z_t^{e_t/N_{\max}}=c_{\max,p}$. For example the image of an algebraic root in the algebraic closure suffices. Then simultaneously
$$
 z_t^{e_t}=\theta_p,\qquad
 z_t^{e_t/N}=c_{\max,p}^{N_{\max}/N}=c_{N,p}.
$$
The norm is forced and gives the [actual depth](Proof-InternalSpecialization.md#8-the-actual-tuple-and-the-positive-cap). The common pure time step from one to $\theta$ uses $c_N$. Its arc counterpart from one to the time variable uses the monomial whose evaluation is $z_t^{e_t/N}$. Use this very value for the stationary entry of the ramp. This proves the displayed marking hypothesis after applying $\iota$. The root choice at the receiver is independent of the subsequent shared units. It changes neither the complex sampling law nor the powers or budgets of the formal gates.

**When the markings have already been chosen.** With a single $e_t$-th root required to realize specified roots $r_N$ of $\theta_p$ at nested orders, a necessary condition is $r_M^{M/N}=r_N$ for $N\mid M$. The preceding construction proves sufficiency for the finite dyadic family. If the two lists have different nominated markings, one may keep the relative change of root in the endpoint permutation of [trwindow 325–334](../manuscript/trwindow.tex). The marking at the endpoint of the pure step must still be used at the start of the ramp within each list. The time root does not prescribe the branch of the middle root of $1+\theta-t$. The latter has power one after specialization and is shared by the two adjacent arc steps as in [§9 of the band check](Proof-Bands.md#9-which-roots-agree-at-the-two-arc-steps).

This supplies the time entry of the evaluation theorem. The other stationary roots, the two ramp roots, the marked action and the strict polydisk conditions in §6 are separate inputs.

## 8. Does the cost itself identify the complex sheet?

**Yes, for the full scalar estimate.** In [fxgrid 78–108](../manuscript/fxgrid.tex) the small series units are treated on a reduced polydisk. [Pocode 180–205](../manuscript/pocode.tex) also supplies geometric smallness at the retained endpoints. Section 6.3 uses that smallness. Here is a second deduction for the formalization. The estimates in [mixed_pricing](https://github.com/AnabLab/section-conjecture/blob/17cb64dcd917bc79f915eb7fa1290679f16131dc/SectionConjecture/LogBound/ScalarGates/MixedEval.lean#L149-L218) themselves suffice to identify the complex sheet for a mixed ramp. The proof applies to arbitrary root orders $N\ge1$. It also explains which part of the estimate must be kept.

### 8.1. Use the sum of absolute values

Work with one complex coefficient embedding $\sigma$ and a series $F$ with a pole-zero [Bill](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/NumberTheory/Transcendence/VolumeComparison/Puiseux/PoleCost.lean#L123-L137) at slopes $h$ and offset $b$. Set $R_j=\exp(-h_j/e_j)$ for mesh orders $e_j$. All exponents on the support are nonnegative. By [Bulk.range](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/NumberTheory/Transcendence/VolumeComparison/Puiseux/Growth.lean#L89-L95) and [fiberCost_box](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/NumberTheory/Transcendence/VolumeComparison/Puiseux/PoleCost.lean#L174-L192), every finite set $S$ of exponents satisfies
$$
 \sum_{\alpha\in S}|\sigma(F_\alpha)|R^\alpha\le e^b .
$$
This gives absolute and uniform convergence on the **closed** polydisk $|z_j|\le R_j$ and $|F(z)|\le e^b$ there. Indeed the sum of the nonnegative majorants is the supremum of those finite sums. The corresponding evaluation lemmas are [Bulk.absolute_arch and Bulk.op_le_arch](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/NumberTheory/Transcendence/VolumeComparison/ArithmeticTests/ValidEvaluation.lean#L73-L102), with depth $h$ itself and zero pole. In particular there is no loss from summing a geometric majorant separately in each variable.

Individual coefficient bounds do not give the same conclusion. Take mesh order one, $h=0$, $b=-3/4$ and $F(X)=-(X+\cdots+X^8)/3$. Every coefficient has norm at most $e^b$. But $F(9/10)=-170859837/100000000$, so $1+F$ vanishes somewhere between $0$ and $9/10$. Its weighted sum at radius one is $8/3$, which fails the hypothesis just used.

### 8.2. From the two offsets to the branch

For an active monomial of ramp degree $l\ge1$, let $F$ be its marked root at either endpoint before introducing the Taylor variable. At infinity its stationary part has offset $lC$ and its moving root has offset $-(C+3/N)$ by §6.1. Multiply the two estimates with the moving root taken to the power $l$. There is no Taylor-variable charge in this product. Thus
$$
 b_F=lC-l(C+3/N)=-3l/N,\qquad
 |F(z)|\le e^{-3l/N},\qquad |F(z)^N|\le e^{-3l}<1 .
$$
When the evaluated arguments are the prescribed coordinate roots, $F(z)^N$ is exactly the monomial on the original torus. This proves [Small](../SectionConjecture/LogBound/TorusCovariance/Branch.lean) for each endpoint. In the Taylor estimate the extra $l/N$ leaves $-2l/N\le-2/N$ as required.

For a sheet $s$ let $g=-\zeta^{-s} F$ for the chosen primitive root. The factor has modulus one. The positive ramp exponent and nonnegative stationary exponents make $g$ based, meaning its support is nonnegative and omits zero. Use the pinned [Bill.radical_fee](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/NumberTheory/Transcendence/VolumeComparison/Puiseux/Radical.lean#L382-L388) for powers $1$ and $-1$. At infinity any offset $b<0$ of $g$ allows $a=-b$ in that lemma. Its finite-place premise is vacuous. This gives pole-zero estimates for $W=(1+g)^{1/N}$ defined by formal binomial substitution and its inverse, with offset $1/(Na)$. Here the offset is $1/(3l)$, or $1/2$ if only the coarser input bound $-2/N$ is retained. The [single-sheet estimate from the cyclic product](../SectionConjecture/LogBound/ArcGates/Converge.lean) also suffices for convergence at that coarser input bound.

By §8.1 both evaluations are continuous on the polydisk. The [formal identities](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/NumberTheory/Transcendence/VolumeComparison/Puiseux/Radical.lean#L275-L297) and absolutely convergent multiplication give
$$
 W(0)=1,\qquad W(z)^N=1+g(z).
$$
Throughout the polydisk $|g(z)|<1$. Hence $1+g(z)$ lies in the open right half-plane. The quotient
$$
 W(z)\exp\!\left(-\frac{\log(1+g(z))}{N}\right)
$$
with the principal logarithm is continuous, takes values in the finite set of $N$-th roots of unity and is one at the origin. Restrict to the segment $\lambda z$ for $0\le\lambda\le1$ to conclude it is one everywhere. This gives exactly [Branch.of_arch](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/NumberTheory/Transcendence/PadicSchanuel/Radicals/Branches.lean#L123-L127). The proof contracts all axes of the two pole-free series $g,W$. No motion of a Laurent inverse through its pole is involved.

### 8.3. Scope at the other steps

The same proof works whenever the marked monomial is based and has offset at most $-2/N$. For example if the moving vertex has a nonzero constant and the stationary part is based, the [frame bounds](../SectionConjecture/LogBound/ArcGates/Converge.lean) give the required estimate at Taylor variable zero. This covers the sheet calculation at the two extra motions under those hypotheses. For a based ordinary perturbation $f$ at offset $-10$ use the identical argument with $1+f$ and the usual radical bound. The resulting root near one is multiplied by the chosen constant root. There is no requirement that this marked constant itself be a principal root.

This proves a branch identity. It gives no identification between independently chosen coordinate markings or between lifts. The endpoint changes in [pojunction 110–117 and 146–164](../manuscript/pojunction.tex) still apply. The exponential decay in the arithmetic scale in pocode remains necessary for the approximation estimates. Also, the use of a closed disk here concerns the pole-free scalar series. The transition with a Laurent inverse still needs nonzero endpoint coordinates and the convergence hypotheses of §6.

## 9. From one pure step to the two ordered products

The shared-step argument of [trwindow 316–335](../manuscript/trwindow.tex) and [pojunction 110–144](../manuscript/pojunction.tex) needs the same marked endpoint twice in each calculation. First it is the target of a pure step. Later it is an input to the shared ramp. There are two distinct checks, one on the formal Taylor expansion and one on the evaluated roots.

### 9.1. When does a series stay fixed?

Write $a,b$ for the two series axes giving $u_0,u$ and $e_a,e_b$ for their positive mesh orders. They represent two values of **one** moving torus coordinate. The time axis is separate. For a Puiseux series $F$ over a field of characteristic zero, write $F_d$ for its coefficient at integral exponent vector $d$ in the mesh variables. The [coefficient formula for the relative substitution](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/NumberTheory/Transcendence/VolumeComparison/Puiseux/Transport.lean#L77-L102) gives
$$
 [Y^r X^d]\,\mathrm{slide}_{e_a,a}(F)=\binom{d_a/e_a}{r} F_d .
$$
It follows that the substitution is constant in $Y$ if and only if every exponent in the support satisfies $d_a=0$. Sufficiency holds term by term. For necessity take $r=1$ and use $F_d\ne0$. This is precisely [freeOf](../SectionConjecture/LogBound/ScalarGates/ArcForm.lean) at $a$. Apply the same test at $b$.

For example $f=X_a^{e_a}$ has nonnegative support and zero constant term. Yet $1+f$ becomes $1+X_a^{e_a}+Y X_a^{e_a}$. The value at $Y=0$ would pass a test of the endpoint alone. Already the first derivative detects the error. This example concerns the stationary series itself. An individual gate might discard that coefficient by truncation or have no dependence on that series.

The prescribed coordinates pass both tests. In [trperiod 981–997](../manuscript/trperiod.tex) the perturbation of $y'$ uses $\Delta$ and the point $Q$, recovered on the arc from $t$ and the errors. The remaining point coordinates use the specified values or their truncations with errors. The fixed constants of §1 involve neither ramp axis. [Trsync 37–45](../manuscript/trsync.tex) and [fxgrid 61–76](../manuscript/fxgrid.tex) distinguish the deep starting value from the ramp. Construct the stationary series, including the inversions of units, on the axes excluding $a,b$. Rename them into the full set of variables. The [support of the renaming](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/NumberTheory/Transcendence/VolumeComparison/Puiseux/Rename.lean#L73-L84) has zero entries on both omitted axes. Constants, products and the [formal binomial roots](https://github.com/AnabLab/section-conjecture/blob/a43ccb26818c1d8af1759525aa5ad1acfb2bb19f/SectionConjecture/LogBound/ScalarGates/MixedRoots.lean#L62-L78) retain this property. So does the arc time monomial because its axis is distinct. This supplies the two support conditions of [mixedGate_eq_relPort](https://github.com/AnabLab/section-conjecture/blob/17cb64dcd917bc79f915eb7fa1290679f16131dc/SectionConjecture/LogBound/ScalarGates/MixedEval.lean#L322-L354).

### 9.2. Choosing all intermediate vertices

Fix a successful receiver specialization with the corrected point, common embedding, compatible generators, nonzero torus coordinates and the strict bounds of §6. Use the same order of the independent coordinates and the same positive mode counts on both sides. In each calculation take the final marked roots for the deep starting tuple from its **one** evaluation tuple. Beginning with all roots one, replace the root at the next coordinate by its assigned value and leave every other root unchanged. This constructs a [Route](../SectionConjecture/LogBound/TorusCovariance/Stationary.lean) at every step. Induction gives the assigned roots on the visited coordinates and one on the rest. The underlying powers agree between the two calculations at each vertex by equality of the specialized coordinates. A choice of labels can still differ between the two calculations.

Use the empty active set for each pure step. Smallness of all active monomials then holds vacuously. For arc time and for the move to $u_0$ on each list, use the [pure-variable evaluation and its inverse](https://github.com/AnabLab/section-conjecture/blob/f982f8329687b0eb7823627cf012ea0f8fb74d72/SectionConjecture/LogBound/ScalarGates/PureVarEval.lean#L99-L139). With $N k_j=e_j$ the endpoint root is $\iota(z_j^{k_j})$ and its power is $\iota(z_j^{e_j})$. The inverse uses the exchanged endpoints. For common time and other constant or series units use the [pure centre evaluation](https://github.com/AnabLab/section-conjecture/blob/f982f8329687b0eb7823627cf012ea0f8fb74d72/SectionConjecture/LogBound/ScalarGates/PureVarEval.lean#L141-L170) with absolute convergence of both roots and both inverses. Use the generator $\iota(\sigma\zeta)$ throughout.

At the ramp the source root is exactly the one just constructed at $u_0$. Change it to the root at $u$. Every intervening pure step preserved the time root from §7 and the other stationary markings. Thus the root hypotheses of the mixed evaluation on the arc and the [ordinary evaluation](../SectionConjecture/LogBound/ScalarGates/ArcEval.lean) on the common list use the same choices as the pure steps. The two copies of $y'$ must also use these roots within each list. No equality of the two complex centres is used.

### 9.3. Order, inverses and passive labels

In mode-first order let $B$ be the basic transition with the route's own markings. For a step moving coordinate $i$ from $y_i$ to $z_i$, put $S(c)=\operatorname{diag}(c^j)_{0\le j<D}\otimes 1$. These are the coordinate **values**. The [relative port and ordered product](../SectionConjecture/LogBound/ScalarGates/RelativeRun.lean) give
$$
 M=S(z_i)B S(y_i)^{-1},\qquad M^{-1}=S(y_i)B^{-1} S(z_i)^{-1},
$$
$$
 J_{r+1}=M(1_D\otimes J_r),\qquad J_{r+1}^{-1}=(1_D\otimes J_r^{-1})M^{-1}.
$$
Evaluation preserves these products on the ring of absolutely convergent entries, including the inverse entries. If the change at vertex $r$ is $C_r$, covariance says $M_{\rm a}=C_{r+1}M_{\rm b}(1_D\otimes C_r)^{-1}$. Multiplication cancels the adjacent factors. Starting from $C_0=1$ gives $J_{\rm a}=C J_{\rm b}$ and $J_{\rm a}^{-1}=J_{\rm b}^{-1}C^{-1}$ at $w_0=2$. This uses commutation of label changes with fresh mode scalings. Successive gates need not commute.

Finally suppose a larger label set is identified with $P\times\Lambda$ so each group action fixes $P$ and uses the given action on $\Lambda$ independently of $P$. After adding a mode, use $(j,(p,x))\mapsto(p,(j,x))$ on both rows and columns. The extended actions still intertwine. The [transport calculation](../SectionConjecture/LogBound/FrequencySlots/Taylor.lean) gives entries $\delta_{pp'}B_{jx,j'x'}$ in these coordinates. Both diagonal factors have the same block form, as does the extension of the preceding product by the identity. [Block multiplication](../SectionConjecture/LogBound/FrequencySlots/Blocks.lean) retains the single Kronecker delta. Induction therefore gives $1_P\otimes J_r$ at every prefix and inversion gives $1_P\otimes J_r^{-1}$. There is no factor of $|P|$. To apply the [receiver square](../SectionConjecture/LogBound/EndpointFlags/RelativeSquare.lean) one still needs the actual wire identifications, including the mode order and the action on the chosen labels. Equality of dimensions alone supplies none of these identifications.

## 10. Does a passive factor require a product state?

**No.** [Pogate 8–44 and 62–89](../manuscript/pogate.tex) puts the mode register at the origin in the *reference* and asserts the distance identity for every tested point. [Trwindow 360–389](../manuscript/trwindow.tex) uses the full scanned point. Restricting the identity to products of an active point with an origin would leave a gap. Here is a way to retain the whole point through the receiver comparison.

### 10.1. A stationary step with the required labels

Work at the finite place of odd residue characteristic. Let $X$ be the labels after the shared run, including all its Taylor modes. Suppose §9.3 supplies, in simultaneous coordinates on both lists, the block form $1_R\otimes J$ on $R\times X$. The action fixes the $R$ coordinate. Choose one bijection $R\simeq\mathrm{Fin}(d)$ for the nonempty finite passive set. It can be chosen at each cloud index. Use the same bijection for the two products and both reference changes at that index.

At the shared endpoint $w_0=2$ append to the **comparison** a step of width $d$ from this vertex to itself. Keep the endpoint marking on each list separately. The first terminal code satisfies the smallness condition at this vertex by hypothesis. By [FrequencySlots.trivial_port](../SectionConjecture/LogBound/FrequencySlots/Still.lean) the port is the identity. Its [relative version](../SectionConjecture/LogBound/ScalarGates/RelativeRun.lean) is also the identity since $S(2)1S(2)^{-1}=1$. Thus the new run products are exactly $1_d\otimes J_{\rm b}$ and $1_d\otimes J_{\rm a}$. Its action fixes this first coordinate. This introduces no arithmetic operation. The block identity identifies the existing operators in the new coordinates.

The cost of this step vanishes since $|2|_p=1$. Use [total_eq, read and move for the extended run](../SectionConjecture/LogBound/FrequencySlots/Marked.lean) directly. The sum of the cutoffs in the [coarser majorant](../SectionConjecture/LogBound/OrderedBounds/Sum.lean) increases by $d$ and need not give the desired estimate. The original space still has to satisfy the dimension bound in pogate. This argument uses a factor already present. One may repeat it for the retained frequencies, preserving the paths by [PhysicalWindows.family and paths](../SectionConjecture/LogBound/PhysicalWindows/Cloud.lean).

### 10.2. The site at zero and the site at the heating offset

In the generator of pogate the zero leg sees the whole label and all modes. The heated leg at $M$ sees the underlying character. These are different tests. In [TapCoordinates.window](../SectionConjecture/LogBound/TapCoordinates/Schedule.lean) the base is zero. The offset appears at *level* zero of the flag through the site $(m+0u)z$, in the notation of that file. Each [reference chain](../SectionConjecture/LogBound/Flags/Registers.lean) starts at the full group. Restricting the [character](../SectionConjecture/LogBound/EndpointFlags/Read.lean) to that group retains the full character while ignoring all mode indices.

Write $Z$ for the two terminal slots and $F$ for a tap on $X$. On $R\times(X\times Z)$ the tests for an origin on $R$ and the tapped reference at site $t$ are
$$
 (t=0\Rightarrow r=r')\ \land\
 (t=0\Rightarrow (x,z)=(x',z'))\ \land\
 \bigwedge_{j:\,t=t_j}\pi_j(x)=\pi_j(x').
$$
Under the associator this is precisely the test on $(R\times X)\times Z$ from the extended run. Indeed, the two conditions at zero combine into equality of the entire label. At each tap the [quotient](../SectionConjecture/LogBound/EndpointFlags/Flag.lean) depends on the old character alone. This also proves agreement when several sites coincide. [TapWindows.repeated](../SectionConjecture/LogBound/TapWindows/Labels.lean) and [measured](../SectionConjecture/LogBound/TapWindows/Rename.lean) identify the centred points. For the scanned reference use [PhysicalWindows.second](../SectionConjecture/LogBound/PhysicalWindows/Reference.lean) with the stipulated centring, base and realization hypotheses.

A nonzero base on the extended labels could fail. Take $R$ of size two, take distinct $r,r'$ with identical $x,z$, and test at the nonzero base. The repeated origin imposes no equality on $r,r'$ there. A base leg that reads $(r,x)$ at that site would distinguish them.

### 10.3. The two terminal slots and the four distances

Apply the terminal correction on the extended labels. For first and second cutoffs $D,E$, the arithmetic order and the comparison order are related by
$$
 (((r,x),j),l)\longmapsto ((r,x),(l,j)),
 \qquad j\in\mathrm{Fin}(D),\quad l\in\mathrm{Fin}(E).
$$
Under the endpoint, code, smallness and convergence hypotheses of [collected_evaluated_arcPairUnit](../SectionConjecture/LogBound/ArcGates/CompositeEval.lean), the evaluated operator and its inverse have the required integral expansions on these labels. For an initial label equivalence as in §9.3, both basic steps intertwine by the same transport calculation, applied a second time with the first Taylor slot retained. The right diagonal $2^{-j}$ on the first slot commutes with the passive relabelling. Keep it in the [actual operation](../SectionConjecture/LogBound/EndpointFlags/ActualGate.lean). This is why the stationary identity above does not imply that the operation from $2$ to $1$ is the identity.

In these coordinates let $P,Q$ be the arc and common relative products extended by the identity on $Z$, and let $M,C$ denote the input and output changes. The [relative square](../SectionConjecture/LogBound/EndpointFlags/RelativeSquare.lean) gives $PM=CQ$. Let $G$ be the actual terminal operation. For any of the four common readings let $x_{\rm b},x_{\rm a}$ be the compatible centred references with the same volume shift. Assume the first terminal code is the tape of the indicated output action, with its independence and degree bounds as in [ActualGate](../SectionConjecture/LogBound/EndpointFlags/ActualGate.lean). The matched paths give $Cx_{\rm b}=x_{\rm a}$ and the two integral expansions give $Gx_{\rm a}=x_{\rm a}$ by the partition argument. For every point $v$ of the enlarged origin component,
$$
 d(GPMv,x_{\rm a})=d(CQv,x_{\rm a})=d(Qv,x_{\rm b}).
$$
This is [compare_of_collected](../SectionConjecture/LogBound/EndpointFlags/Actual.lean) on the enlarged family. The result uses both isometries on the whole component. It neither discards the passive dimension nor uses a factorization of $v$. The fifth reading $H$ keeps its terminal operation. The arithmetic construction must still supply the same coordinate identifications at the initial point, the gates and the tapped references, as well as the actual endpoint and price hypotheses.

## 11. Does the arc estimate cover the common time coordinate?

The [calculation at infinity for the mixed step](https://github.com/AnabLab/section-conjecture/blob/fbe6538a6a26666f49dc6047f8c6e8dae755e889/SectionConjecture/LogBound/ScalarGates/MixedArch.lean#L266-L333) applies to the **arc** row in §3. Under its hypotheses the offset at Taylor degree zero is at most $-3l/N$ for a moving exponent $l\ge 1$. In the [frame estimate](https://github.com/AnabLab/section-conjecture/blob/fbe6538a6a26666f49dc6047f8c6e8dae755e889/SectionConjecture/LogBound/ScalarGates/MixedArch.lean#L54-L111) the Taylor shift consumes $l/N$, so $-2/N$ suffices for the based sheet arguments. This gives the principal branch by §8. The Laurent inverse of each moving root is evaluated only at a nonzero coordinate. In addition to this estimate require $N k_t=e_t$ and retain the marked time root of the previous pure move. The inequality $k_t\ge0$ in the estimate does not enforce its power.

On the **common** row the stationary time coordinate is the constant $\theta$. Its chosen root $c_t$ satisfies $c_t^N=\theta$. In the [definition of the mixed roots](https://github.com/AnabLab/section-conjecture/blob/fbe6538a6a26666f49dc6047f8c6e8dae755e889/SectionConjecture/LogBound/ScalarGates/MixedRoots.lean#L85-L87), setting $k_t=0$ would replace that root by $1$. This fails even for a monomial with time exponent one, since $0<|\theta|_p<1$.

Use the ordinary tuple of perturbed roots instead. Set $x_t=c_t$ and $f_t=0$ and keep these data in the envelope $C$ of §6. The zero series satisfies the support, independence and offset conditions. The [stationary part estimate](https://github.com/AnabLab/section-conjecture/blob/fbe6538a6a26666f49dc6047f8c6e8dae755e889/SectionConjecture/LogBound/ScalarGates/MixedEval.lean#L97-L118) now gives cost $lC$ directly. At infinity each moving endpoint has offset $-(C+3/N)$ under the corresponding slope bound. The sum is again at most $-3l/N$. At a tame finite place the endpoint offset $-C$ gives the required bound zero. In neither case should the envelope omit $c_t$. The stationary part can be evaluated by multiplication with the constant root, since the chosen perturbation radical at zero is one. The ordinary entry satisfies the stationary hypotheses of [the shape calculation at infinity](https://github.com/AnabLab/section-conjecture/blob/fbe6538a6a26666f49dc6047f8c6e8dae755e889/SectionConjecture/LogBound/ScalarGates/MixedArch.lean#L178-L209) and of [the finite calculation](../SectionConjecture/LogBound/ScalarGates/ArcEval.lean), subject to the other coordinates and both moving endpoints meeting their respective hypotheses.

The [ordinary pricing and evaluation lemmas](https://github.com/AnabLab/section-conjecture/blob/53a17e83a14ee3d6e40fdde3da387a8c1ec88d3c/SectionConjecture/LogBound/ScalarGates/PertEval.lean#L107-L273) implement these implications with the marked endpoints as hypotheses. At the receiver the two time coordinates coincide after specialization. Their marked roots need only agree up to the specified change of marking at the joint endpoint. At infinity the two inputs have different time coordinates, and no step here equates them.

## 12. Can the second correction remove a monomial of the first?

**No, for the prescribed columns.** In [pocode 88–103, 135–175 and 222–236](../manuscript/pocode.tex) the first change is on the $N$ inputs and the second retains it and adds a change on the equation inputs $I$. The distinction between *where the coefficients act* and *which exponents occur* matters here.

### 12.1. Support and cancellation

Use the [pinned definitions of support and activity](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/NumberTheory/Transcendence/PadicSchanuel/Polylogarithm/PolynomialFlags.lean#L231-L250). At a monomial $a$ a code $c$ gives an **integer matrix** $C(a)_{oj}=[X^a]c(o,j)$ indexed by output and input. Its active set in the direction $i=w_0$ consists of the $a$ with $a_i>0$ and $C(a)\ne 0$. Take this support before any reduction of coefficients modulo the band order.

Write $C_0$ for the shared code, $A$ for the first addition and $B$ for the second. In $C_0$ the exponent of $w_0$ is always zero. Indeed the shared multipliers are independent of that coordinate, and the digit prescription uses the ramp and digit base as separate variables. The [polynomial copies](../SectionConjecture/LogBound/PolynomialCopies/Code.lean) leave the support unchanged. In $A$ and $B$ every exponent in the support has positive $w_0$ degree. The switch has a factor $w_0$, the coefficient substitutions preserve that factor, and the digit prescription raises each resulting monomial to a strictly positive power and multiplies it by a power of the digit variable. Collect equal terms within each entry.

For $a_i>0$ the first matrix is therefore $A(a)$, and the second is $A(a)+B(a)$. By [the distinction between equation and copied scalar slots](../SectionConjecture/LogBound/RegisterMatch/Layout.lean), $B(a)$ is zero on all columns where $A(a)$ can be nonzero and conversely. Restriction to each column set recovers the corresponding summand. Consequently
$$
 \operatorname{active}_i(c_1)=\operatorname{supp} A,\qquad
 \operatorname{active}_i(c_2)=\operatorname{supp} A\ \cup\ \operatorname{supp} B .
$$
No assertion of disjoint *monomial* supports is needed. Merely adding a code would not suffice. On one input the two terms $u w_0$ and $-u w_0$ cancel. On distinct inputs they give the nonzero row $(1,-1)$ at the same exponent.

As a check of the column argument, allow two arbitrary outputs, one column of each kind, and coefficients in $\{-1,0,1\}$. At degree zero allow only the shared matrix. At degrees one and two allow only the two added columns. In the $3\cdot 3^4=243$ cases the support identities held throughout, including 128 cases with both added columns nonzero. In 16 of those 128 cases adding the two columns into one would wrongly give zero. This tests the linear algebra with fewer constraints than the actual layout.

### 12.2. Which data are inherited?

For an exponent present in both steps take the same stationary monomial root and the same $w_0$ degree, using the marked coordinate roots at the junction. These depend only on the exponent. In a presentation of the larger set as a sum, the second summand should index the **set difference** of the active sets. The first summand still needs the coefficients of the *second* code when forming its second-step action.

Indeed the [residue and combined shear](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/NumberTheory/Transcendence/PadicSchanuel/Polylogarithm/PolynomialFlags.lean#L461-L481) use the whole coefficient matrix at $a$ for each sheet. Even if both active sets coincide, the two [sheet actions](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/NumberTheory/Transcendence/PadicSchanuel/FourierFrames/FrameConstruction.lean#L70-L83) can differ. The translation action uses the same coordinate and the same representation. These are precisely the two sheet actions and one translation in [the composite](../SectionConjecture/LogBound/ArcGates/Composite.lean). At $p$ step two cancels by coincidence of its own marked endpoints after the junction change, as in [pocode 316–350](../manuscript/pocode.tex). It is only the first code whose return group must preserve the four partitions.

### 12.3. What must stay fixed on the cloud?

At a fixed arithmetic scale and fixed prescription, choose the first code as [the shared code with the $N$ correction](../SectionConjecture/LogBound/FinalReturns/Weights.lean). The equations, truncated multipliers, denominator and digit expansion have already been chosen at that scale. The truncation of the multipliers in pocode 88–103 is indexed by the arithmetic scale. It is independent of the growing Taylor mode counts. Neither the evaluation tuple nor the number of repeated label positions changes any coefficient of this integer matrix. Keep one layout, band, first code and $w_0$ coordinate for [the cloud](../SectionConjecture/LogBound/EndpointFlags/Cloud.lean), as allowed by [pojunction 155–170](../manuscript/pojunction.tex). The two positive mode counts and the label sets can vary.

The [return calculation](../SectionConjecture/LogBound/FinalReturns/Returns.lean) uses independence from $w_0$ of the shared scalar and polynomial terms, exclusion of $w_0$ from the selected polynomial variables, and $R-1\le 2R-2$. These follow from §4 and [pocode 227–236 and 264–281](../manuscript/pocode.tex). When using the [ordered product under a passive label factor](https://github.com/AnabLab/section-conjecture/blob/94e75559c8dcdda733f2e4067243c12cd71373c2/SectionConjecture/LogBound/ScalarGates/RelativeBlocksRun.lean#L146-L214), choose the stationary extension of §10.1 with this first code. If the split of the ordinary labels sends $\lambda$ to $(r,x)$ and $\rho$ numbers the passive factor, the arithmetic order for the last operation becomes
$$
 ((\lambda,j),l)\longmapsto ((\rho(r),x),(l,j)).
$$
The right identity in the [relative square](../SectionConjecture/LogBound/EndpointFlags/RelativeSquare.lean) acts on $(l,j)$. The index $\rho(r)$ already belongs to the extended labels.

An existence assertion allowing a different first code at every cloud index does not supply this fixed family by itself. For the actual construction one must realize the prescribed matrices, their common label action and the initial and final identifications of §10.3. Support inclusion alone gives none of the convergence or cost bounds.

## 13. How do the actual products give one transport for all five tests?

[Trwindow 359–390](../manuscript/trwindow.tex) uses the **full arc point** at every matched index. Here is the construction of [the transport](../SectionConjecture/LogBound/Flags/Receiver.lean), including its action on arbitrary inputs. This extra requirement matters because its field *strip* quantifies over all points.

### 13.1. Align the two products

At a matched index, use the same seed $z$ before the final operations. Write $M$ for the moving change, $U$ for the joint output change, $P,Q$ for the relative products on the arc and common lists respectively, and $D$ for the two final arc steps. The operators here include their identity factors. First use the order of §12.3. For an intertwiner $e$ on the old labels, the first gate is transported by $1_{d_1}\times e$ and the second by $1_{d_2}\times(1_{d_1}\times e)$. This is simultaneous permutation of rows and columns, so it preserves the product, the inverse and the rescaling on the first slot. In the final order the labels come first, then slot two, then slot one. The common and arc products before $D$ each have the identity on this same pair of slots.

By [pojunction 119–144](../manuscript/pojunction.tex) after specialization the shared steps have identical coordinates and generator, with the required change of marking at each end. The [relative square](../SectionConjecture/LogBound/EndpointFlags/RelativeSquare.lean) gives
$$
 PM=UQ .
$$
In detail, $M$ acts on moving labels alone, so it commutes with the original scalar action. Repeating it across a new slot preserves commutation with that step and its rescaling. Induction gives passivity through the entire list. Cancellation of the intermediate markings then leaves the scalar output change times the moving change, namely $U$. Equality of the matrices on an eventual set suffices for equality of actions in the limit.

### 13.2. Construct the transport

Let $i\mapsto e_0(i)$ be the full-fibre matching of indices, common to arc. At index $i$ use the given isometry from the placed register to the space of the sample, conjugating all operators below by that isometry. In its coordinates put
$$
 X_i=Qz,\qquad Z_{e_0(i)}=DPMz,\qquad
 \mathrm{shared}_i=U,\qquad \mathrm{terminal}_i=D .
$$
Then $DUX_i=Z_{e_0(i)}$. This construction retains the point used at $H$ even if $D$ moves it.

For $j\ne H$ pull back the given arc reference $y_j$ at $e_0(i)$ to $U^{-1}y_j$. The [tap change](../SectionConjecture/LogBound/EndpointFlags/Pull.lean) identifies this with the desired common reference, including the same shift after centering. The graph test uses identical roots on both output copies. The [partition condition](../SectionConjecture/LogBound/EndpointFlags/Finish.lean) holds at these four references. The [actual correction and its inverse](../SectionConjecture/LogBound/EndpointFlags/ActualGate.lean) are collected over the first return group under the alignment and endpoint hypotheses. Hence [stabilization](../SectionConjecture/LogBound/TerminalFrames/Actual.lean) gives $Dy_j=y_j$. Isometry now yields
$$
 d(Dx,y_j)=d(x,y_j)\quad\text{for all }x,\qquad
 d(Z_{e_0(i)},y_j)=d(X_i,U^{-1}y_j).
$$
Thus one gets every field of the transport, taking the reference field at $H$ arbitrarily since that reading uses the arc atlas directly. Reindex the arc points by $e_0^{-1}$ in the definition of the sample. The same permutation then works in the four equalities. The matching can depend on the request.

**Failure test.** On the four-point discrete metric space take $D=(2\ 3)$, fixing the two allowed reference values $0,1$. For all permutations $M,U,Q$ put $P=UQM^{-1}$. The two equations hold for all four choices of $z$ and both reference values, giving 110,592 distance checks. If one omits $D$ at $H$ with reference $2$, the distance changes in 27,648 of the 55,296 cases. The four distance identities alone cannot justify that omission.

When using [the earlier receiver construction](../SectionConjecture/LogBound/EndpointFlags/Receiver.lean), check the definitions of its [points](../SectionConjecture/LogBound/EndpointFlags/Pair.lean). Its installed ordinary products and terminal gate have their own normalization. Use the actual relative $P,Q,D$ above for evaluated rows. It remains necessary to supply the bounded gates, the full matching, the actual endpoint and marking data, the same seed after moving identification, and the tapped atlas values for the selected register.

## 14. Which reset puts the receiver readings in the compiled windows?

**Use the common reset once at the receiver when the relative calculation includes the moving change.** This gives both the actual transport of §13 and the comparison with the two compiled operands. It is a consequence of [trmark 306–334](../manuscript/trmark.tex), [trlist 45–94](../manuscript/trlist.tex), [trwindow 224–252 and 359–390](../manuscript/trwindow.tex) and [trmean 23–42 and 68–88](../manuscript/trmean.tex).

### The seed and the two last gates

Fix a request and match a common marking $\gamma$ to an arc marking $\gamma'$. Use the same internal coordinates by continuation, before the reset to the nominated coordinates. At the receiving place the two internal arrays then agree. Denote the array by $\mathcal A$. This step uses equality of the internal constructions at the chosen arguments. Equality of two observed volumes alone would not imply equality of the arrays.

Write $b$ and $a$ for the common and arc resets, extending by the identity on the remaining slots. The moving change is $M=ab^{-1}$. Use $z=b\mathcal A$ as the full seed of [the row](../SectionConjecture/LogBound/MarkedWindows/Row.lean). Suppress identity factors on frequencies. With the notation of §13, the two calculations **on the seed** are
$$
 L_j=Q\quad(j\ne H),\qquad L_H=DPM.
$$
The left operand before the last gate in the [program](../SectionConjecture/LogBound/MarkedWindows/Program.lean) is $b^{-1}z=\mathcal A$. Its program gate is $L_j b$. Consequently
$$
 L_j b=Q b\quad(j\ne H),\qquad L_H b=DPM b=DPa.
$$
These are exactly the two last gates on the **internal array**. Using $a$ as the program reset as well as including $M$ in $L_H$ would apply the change twice. For instance, with $b=P=D=1$, $M$ a transposition and $\mathcal A$ a point moved by $M$, the correct result is $M\mathcal A$ and the repeated change gives $\mathcal A$. At infinity keep the two original arrays with their respective resets. No matching at infinity is used.

### Going from a single position to the population

Let $p_0$ be the number of windows. In the register of a retained window require the matrix of the relative calculation, in the order of [PhysicalWindows.place](../SectionConjecture/LogBound/PhysicalWindows/Active.lean), to be $1_{\rm rack}\otimes L_j$ eventually. This follows for a product if it holds for the factors, by multiplication of Kronecker products. It must be checked for the actual gates, including $D$ at $H$. The earlier [window calculation](../SectionConjecture/LogBound/PhysicalWindows/Sample.lean) uses its own installed gates. The identification in §13 on the active register alone does not prove this additional condition.

Under this condition the relative calculation on the window of $z$ is
$$
 (1_{\rm rack}\otimes L_j)I_i z
 =I_i((1_{\rm belt}\otimes L_j)z)
 =I_i((1_{\rm belt}\otimes (L_j b))\mathcal A).
$$
The first equality uses the preservation of the frequency flag. The second uses the [action of products](../SectionConjecture/LogBound/WindowReindex/Product.lean). The same argument works for a seed entangled across frequencies. Nothing here commutes an individual frequency-dependent leaf with a window.

For the second operand let $y$ be the repeated reference on the full array, $B$ its last gate and $U$ the frequency-independent transfer. The input is $B^{-1}U^{-1}y$. Applying $B$, scanning and then applying $U$ gives $I_i y$. This is the second-operand identity in [Program.second](../SectionConjecture/LogBound/MarkedWindows/Program.lean) at an unshifted tap. If the transfer has already been absorbed, take $B$ equal to the combined gate and $U=1$.

Let $o_{\rm b}$ and $o_{\rm a}$ enumerate the lists by marking and window. Include any uniform repetitions in the marking sets and extend the full-fibre bijection $\gamma\mapsto\gamma'$ to those copies. Then
$$
 e_0=o_{\rm a}^{-1}\circ\big((\gamma\mapsto\gamma')\times 1\big)\circ o_{\rm b}
$$
where the middle map sends $(\gamma,i)$ to $(\gamma',i)$. Thus for an arc index $k$ take **both** operands at common position $e_0^{-1}(k)$. This is the order of [the marked population](../SectionConjecture/LogBound/MarkedWindows/Order.lean). Use the common order for the four other tests. A formal numbering of the two fibres before specialization need not itself agree with this geometric matching.

### The cost survives the same identification

Take $r$ markings including any repetitions and $n=rp_0$. For each operand separately write $d_\gamma$ for its full-array approximation error before the last gate, and $d_{\gamma i}$ for the resulting error in a window. The same gates act on the true and approximating points. Isometry and the window inequality give
$$
 \sum_{\gamma,i}d_{\gamma i}^2\le p_0\sum_\gamma d_\gamma^2
 \le p_0r(\sigma R)^2=n(\sigma R)^2.
$$
The second inequality is the full-array cost hypothesis. Reindexing by $e_0^{-1}$ preserves this sum. This proves both bounds of [Points.Close](../SectionConjecture/LogBound/OperandTests/Endpoints.lean), exactly as in [Local.first](../SectionConjecture/LogBound/WindowErrors/First.lean). The same atlas that gave the displayed points must give the references and squared ray sizes in [the measured comparison](../SectionConjecture/LogBound/RecoveredTables/Measured.lean). This deduction does not supply the full-array costs, the arithmetic identification of the gates, or the estimates for the source operands.

## 15. Which matrix is repeated across the retained frequencies?

[Trwindow 360–389](../manuscript/trwindow.tex) uses frequency independence to commute the identifications with windows. The [relative receiver](https://github.com/AnabLab/section-conjecture/blob/73c60a68ebe7b259e016e1f6f0a3750f30990ff1/SectionConjecture/LogBound/MarkedWindows/Relative.lean#L97-L138) requires a particular repeated matrix for each of two operators. Here is a derivation under the endpoint hypotheses of §13.

Fix a cloud index where the two runs, their relative products and the actual terminal steps have the prescribed evaluations. Use the **same** routes, codes, markings and centres for the active calculation and for its extension to $m$ retained frequencies. In [the extended data](../SectionConjecture/LogBound/FrequencySlots/Marked.lean) the final correction is unchanged. Write $X$ for the labels of the shared run including its earlier modes, and $d,e$ for the first and second terminal cutoffs. The [physical order](../SectionConjecture/LogBound/PhysicalWindows/Cloud.lean) is
$$
 ((r,x),(\ell,j))\longmapsto (r,(x,(\ell,j))),
 \qquad r<m,\quad x\in X,\quad \ell<e,\quad j<d .
$$
Here $G$ denotes the terminal operator called $D$ in §14. A tilde denotes the extended operator. We need $\widetilde Q=1_m\otimes Q$ and $\widetilde G\widetilde P\widetilde M=1_m\otimes(GPM)$ in this order.

**Relative products.** The stationary step of §10.1 preserves the original products with a new identity on the frequency, by [the relative extension identities](https://github.com/AnabLab/section-conjecture/blob/94e75559c8dcdda733f2e4067243c12cd71373c2/SectionConjecture/LogBound/ScalarGates/RelativeBlocksRun.lean#L82-L96). Tensor with the identity on the *pair* of terminal modes. Apply [tail and perm](../SectionConjecture/LogBound/WindowReindex/Tail.lean) to the two products and the input permutation respectively. This proves the required identities for $Q,P,M$ separately.

**Actual terminal operator.** Let $B$ be the basic matrix of the reference route, indexed by $(j,x)$. The [aligned actual calculation](../SectionConjecture/LogBound/TerminalFrames/Aligned.lean) uses the [two-step identity](../SectionConjecture/LogBound/ArcGates/Terminal.lean) at $t=\theta$. The inputs here are tameness, smallness for the first code at both endpoints and the second code at the final endpoint, matching of the four endpoints, and the two evaluation identities with the initial rescaling on the right of the first matrix. The middle and final values of $w_0$ are one. Thus before moving the Taylor indices to the right of the labels the product is
$$
 (1_e\otimes B)\big(1_e\otimes(\operatorname{diag}(2^{-j})\otimes1_X)\big).
$$
The identical calculation with labels $(r,x)$ has basic matrix $\widetilde B$. [Transport on a passive factor](../SectionConjecture/LogBound/FrequencySlots/Taylor.lean) gives
$$
 \widetilde B_{(j,r,x),(j',r',x')}=[r=r']B_{(j,x),(j',x')}.
$$
Here brackets denote indicators. After the [slot permutation](../SectionConjecture/LogBound/TerminalFrames/Unit.lean) the extended entry is exactly
$$
 \widetilde G_{((r,x),(\ell,j)),((r',x'),(\ell',j'))}
 =[r=r'][\ell=\ell'] B_{(j,x),(j',x')}2^{-j'} .
$$
In particular the scaling uses the **input index of the first slot**. The entry without $[r=r']$ is the actual active matrix entry. Neither an identification of the two slots nor a factor of $m$ occurs. Multiplying the [block identities](../SectionConjecture/LogBound/FrequencySlots/Blocks.lean) proves the assertion for $GPM$. The intersection of the finitely many eventual hypotheses is enough. The same calculation on units gives the inverse identity by uniqueness of inverses.

A [collected expansion](../SectionConjecture/LogBound/LocalTaylor/Data.lean) with the frequency fixed in every permutation already implies that *some* matrix repeats. It cannot identify that matrix. Even the identity and its negative admit such expansions with integral inverses, by using just the identity permutation. Those two expansions say nothing about which sign came from the evaluation. Likewise the four distance equalities after stripping $G$ cannot replace the entry calculation at $H$.

Finally [product](../SectionConjecture/LogBound/WindowReindex/Product.lean) acts by its right factor first. With the reset $b$ of §14 the implemented left gate is $L_j b$. The [calculation on the full seed](https://github.com/AnabLab/section-conjecture/blob/73c60a68ebe7b259e016e1f6f0a3750f30990ff1/SectionConjecture/LogBound/MarkedWindows/Relative.lean#L199-L219) therefore applies $b$ to $b^{-1}z$ before applying $L_j$. This resolves the order independently of the wording of the comment there. The derivation still requires the actual evaluated routes, bounded gates on the two registers, and the operand costs in §14.

**Index check.** Take $m,|X|,d$ independently from one through four and $e$ from one through three. Number the rows and columns of $B$ from zero in $(j,x)$ order and use $B_{uv}=[u=v]+(u+1)(v+2)$. Repeat over $m$, change to $(j,r,x)$ order, scale columns, repeat over $e$ and apply the slot permutation. After multiplying through by $2^{d-1}$ all 378,000 entries over 192 layouts agreed with the formula. Scaling by $2^{-j}$ instead changed 36,000 entries. Scaling by $2^{-\ell'}$ changed 37,500. This checks index conventions independently of the analytic hypotheses.
