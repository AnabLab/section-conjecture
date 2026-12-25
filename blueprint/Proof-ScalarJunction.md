# Why the two scalar changes have the right effect at both places

[All mathematical checks](ProofChecks.md) · [Errata](../manuscript/ERRATA.md)

25 December 2026 · §18, §21 and Appendix B · pocode, fxgrid, pojunction, pogate, trlist, erratum A-2

**Result.** The first correction survives at the receiver. Its inverse and the correction itself are integral over a group preserving four of the reference flags. The second disappears exactly after a change of the middle root. The same two corrections at infinity supply the ambient jets in the rank calculation. These statements require a single action on the two lists.

## A collision of two endpoints

Write $X=w_0-1$, use $u$ temporarily for the endpoint difference, and put $b=2R-1$. Modulo $X^R$ the inverse of $(u+X)^R$ over the Laurent series field is

$$
\sum_{j<R}(-1)^j\binom{R+j-1}{j}X^j u^{-R-j}.
$$

Multiplying by $u^b$ clears all negative powers. The last term forces that order of vanishing in characteristic zero, since its integer binomial coefficient is nonzero. Multiply the truncated inverse after clearing by $(u+X)^R(1-(-X)^R)$. The result $C_R$ has integral coefficients, is a multiple of $w_0(w_0-1+u)^R$ and is congruent to $u^b$ modulo $X^R$. The congruence descends before inverting $u$ by freeness of the truncated ring. This explains the [length of the arc jet](Proof-ArcFlags.md).

Use the two motions $2\to1+\theta-t\to1$ and $n=\lfloor k^{1-a_-/2}\rfloor$. In step one add $-C_R(w_0,-1)[a^\circ]_n$ on $N_a$. In step two retain it and add $-C_R(w_0,t-\theta)[f^\circ/(t-\theta)^b]_n$ on $I_f$. Brackets mean truncation at zero. The first addition lies in $(w_0-2)^R$ at the start. The new addition lies in $(w_0-1+t-\theta)^R$ at the middle. A product with $R$ copies of this vanishing factor has zero derivatives of **total** order below $R$, also in directions normal to the middle graph. At the final point the two changes are $+[a^\circ]_n$ and $-(t-\theta)^b[f^\circ/(t-\theta)^b]_n$ to that order. The plus sign uses oddness of $b$. No reciprocal of the distance between the endpoints occurs.

## Why the short truncation suffices

At infinity the coefficient bounds from §13 are $\log^+|a_j|\ll k^{\tau_1/2}+j+1$. On $|t|=\exp(-c_* k^a)$ the first omitted degree costs a negative term of order $k^{1+a_-/2}$ or larger. A fixed number of derivatives loses $O(k^a+\log(k+1))$ in the logarithm near that degree. The rest is a geometrically decreasing tail up to fixed powers of the degree. This supplies the error in pocode 121–135. The endpoint itself still uses the **long** truncation through $\lfloor k^2\rfloor$ and the actual errors at $p$. The short truncation is used only to get the geometric multipliers at infinity.

The denominators through $n$ divide a fixed multiple of a bounded power of the least common multiple of the integers through $n$. The integral-basis components are integral over $p$, so take $D_k$ prime to $p$ and $\log D_k\le k^{1-a_-/2+o(1)}$. For numerator $m$ use
$(m/D_k)(1-(1-D_k c)^R)$.
The constant term cancels on expansion, and every surviving coefficient is integral. At $c=1/D_k$ this is the desired constant through order $R-1$. Prescribe the fixed algebraic constants at their conjugates as in §13. Expand in $w_0$ before encoding coefficients, preserving positive $w_0$-degree. The denominator $D'_k$ of the shared columns and fixed scalar prescriptions can stay fixed.

Return to $u$ for the ramp. Apply the finite identity of [S] 10585–10599 at base 2 with $K_0=\lceil k^{4a_+}\rceil$ and the fixed lattice factorial. Its integer multiplier is independent of the integer being encoded. With the fixed common factors the same $M_k$ works on both lists and both changes, with $\log M_k=O(k^{5a_+})$. The individual coefficients are polynomially bounded. For the arguments $(uz)^l B_{\rm dig}^e$ the bound on $e/l$ is linear in the bit length plus $O(K_0\log K_0)$. This gives $O(k^{6a_+})$ on shared rows and $k^{1-a_-/2+o(1)}$ on the extra rows. The latter estimate uses the finite identity directly, since the more restrictive simultaneous prescription in [S] does not cover those heights.

At the complex endpoints the added $t$-powers are nonnegative, $c$ has modulus at most one and the moving centres are bounded away from zero. The log modulus is at most $-lk^s+lk^{1-a_-/2+o(1)}\le-lk^s/2$. The good-embedding estimates give the corresponding bound on the shared rows. With fixed-order derivatives the discarded polylogarithm tail is at most $k^{O(1)}\exp(-K_0 k^s/3)$. Ordinary derivatives can cost $\exp(o(k))$, including powers of $D_k$. Since $4a_++s>1$, the error beats any fixed $\exp(-Ck)$. A multiplier remainder of order $R$ applied to centred degree $j$ starts at $R+j$. Make these replacements on ambient flags before imposing the diagonal or any zero output.

## The actual transport in the complex calculation

In uncentred polynomial coordinates each shared Taylor shear $U_{\rm sh}$ is constant in $w_0$ and its output is independent of $\log w_0$. For the genuine polylogarithm frames write $g=H g_+$ with $H$ the shear by $-U_{\rm sh}$. Then $g^{-1}d_{w_0}g=g_+^{-1}d_{w_0}g_+$. Translations in $\log w_0$ fix its image, and shears from inputs to outputs commute. Hence the integral monodromy matrices are unchanged. This does not require integrality of $H$. Conjugate the same identity in the second orientation. The cutoff derivative terms in the energy estimate are unchanged. An input of index $j$ lands in degree at most $j-1$. Choose the offset $E$ after the polynomial bounds on the coefficients, so the gap at least $200+E$ bounds the rescaled shear and inverse at the ends.

The moving terms have positive moving degree. The bound persists on the small endpoint holes, and the three limiting values are distinct and nonzero. For a pure logarithm motion with endpoints too close one may use a separated auxiliary centre, with exactly the same frame, intermediate lift and mode count on the two segments. The product telescopes. The energy estimate of fxgrid 174–203 and [S] 8896–8959 gives $O(k^{-20})$. With $\lambda D_{\rm Tay}\asymp R_* k^{-9}$, the two transport errors from [S] 9268–9312 are $O(k^{-11})$ and $O(k^{-5})$. Use a fixed bound on the number of steps, include the endpoint comparisons and all lifts of the holes in the same realization, and take one successful replica above the resulting thresholds. At fixed $k$ the frames are sums over a fixed permutation group, acting by repetition on the labels. The estimates do not require a compatible tower of finite representatives. Final scalar gates are independent of the private starting phase.

## The marked junction at the odd prime

Fix one embedding per request and one generator system compatible under powering down on both lists. Use the same roots on every shared coordinate at the same endpoint. End the ordinary transport $J_a$ in the starting marking of the correction $D$. The moving $y'$ entries include the displacement. They do not occur in the active monomials of $D$, whose brackets use the already computed functions of $t$. Carry their roots as stationary data from $J_a$.

At $t=\theta$, $1+\theta$ is a unit and the chosen middle root evaluates to an $N_0$-th root of 1, which can differ from the final one. In the frame formula of pojunction 37–115, changing a marked coordinate root reindexes the sheets, conjugates the simultaneous shears and contributes the translation in that coordinate. With a change of generator use $L_{\chi j}(g^\chi)=L_j(g)$ with the original generator. The projector indices change, while the actual powers use the same representatives. The local endpoint jet maps transform by a left label change and a right factor common to the two ends. In their quotient the right factor cancels. Thus the junction changes the step operators to $LT_1,T_2 L^{-1}$. Here $L$ translates the output polynomial in $\log w_0$. It depends on the wire action and root change, independent of which additions are in the code. On fresh mode registers insert identities on the other register.

Now the second motion has identical endpoints, roots, generator and Taylor cutoff in its own code. All new monomials are small because the ramp degree is positive, the time powers nonnegative, the digit base and $1/D_k$ units, and the remaining fixed costs per ramp degree bounded. The analytic sheet roots are the branches near 1. Indeed $p\nmid N_0$, and roots of the same unit congruent to 1 have quotient an $N_0$-th root of unity congruent to 1, hence coincide. Thus both endpoint germs agree to all orders needed. This makes step two the identity exactly, including the terms on $I_f$. Neither equality of the original middle root with the final one nor equality of the two codes was necessary.

The prescribed Taylor variable at $a$ is $(w_0-a)/a$ ([S] 9238–9266). If using additive jets in code, set $S_a=\operatorname{diag}(a^j)$ on modes. The relative operator is $S_b T^{\rm add}_{ab} S_a^{-1}$. In particular a right factor $\operatorname{diag}(2^{-j})$ remains on the first input after cancellation. It and its inverse are integral at the receiver. Retain this factor in the arithmetic operator at **both** places.

## Why four readings survive

For each monomial and sheet use the projector of the joint action $g_A\otimes g_B$, with $g_A f=f g_B$ on the copied sublist. Independent projectors can break the graph of $f$. The surviving generators are output translations and the simultaneous shears from the $N$ inputs. In each list and each level of $E,F,V$ the output is free or both it and $N$ vanish. In the latter case the remaining graph conditions concern unchanged coordinates. The graph $\Lambda$ is preserved by the intertwining identity. Pass to annihilators for the label partitions. This is the corrected argument of A-2. It makes no claim about arbitrary cosets or $H$.

At 2 and 1 as *centres* all powers of the moving root have integral relative Taylor coefficients at the odd receiver, by integrality of binomial coefficients for exponents in $\mathbb Z_p$. The small monomials give coefficientwise convergence of the outer series and inverse. Projectors have dyadic denominators. Both re-expansions have integral entries $\binom ji ((b-a)/a)^{j-i}(b/a)^i$. Consequently the operator and inverse each have the form $\sum_{g\in\Gamma}P_g\otimes B_g$ with integral mode matrices, even after the input rescaling. There is one mode factor per step, shared by the two lists. The group acts by diagonal repetition and its size is independent of the cloud index at fixed scale and replica.

Insert the taps of pogate 20–58. Move a permutation to the zero leg and to its induced permutations at all taps, transposing the mode matrix onto the zero leg. The join with its image costs at most the cloud width times $\log(1+\#\Gamma)$. This tends to zero in the cloud limit. Projection to the original branch supplies the opposite bound. Repeat with the inverse. Both first moments of the relative law vanish and hence so does the distance. Thus $D$ drops out of these four reference distances in the cloud limit. This is weaker than asserting equality of finite volumes at each cloud index.

For the earlier ordinary steps the arc and common endpoints at $p$ coincide. The common right factors cancel as above and each intermediate label change cancels against the next. Roots at the identity are 1 and the chosen generator is common. The surviving map on $D_S$ is $P(Z)\mapsto\chi^R P(\chi Z-v)$. The identical $y'$ roots and generator give the same map on $D_M$ by the [marked fibre argument](Proof-MarkedFibres.md). This preserves the coefficient diagonal and carries the short evaluation condition to the requested one. The last gates $D_e J_e b_{e,\gamma}$ appear only on the positive row. The internal negative comparison requires the reindexed markings directly. The positive $H$ comparison uses the separate pointwise estimate, since $H$ need not be fixed.

## Pure logarithm steps at variable endpoints

Here are two useful checks for the unmarked steps in trchoice 61–88 and pocode 433–452. Take $N$ a power of two, $D=D_{\rm Tay}$. The endpoint one uses the root 1. There are two different cases at the other end.

* For a variable $X_a$ with root order $e_a$, choose $N\mid e_a$ and use the Laurent monomial of index $r=e_a/N$ in its root coordinate. Its $N$-th power is $X_a$. Both this monomial and its inverse converge off zero. The inverse has a negative exponent. One cannot use a lemma requiring nonnegative exponents for both. A pole allowance $Nr+2De_a$ in root indices is $1+2D$ in the original variable. This is before the change of variables of trchoice 166–207. After that change the numerator of the same root index is unchanged and the denominator is $d_a e_a$.
* For $u-t$ with $u=1+\theta\ne0$, take $\rho^N=u$. The root $\rho(1-t/u)^{1/N}$ and its inverse have nonnegative exponents. See [midCentre](../SectionConjecture/LogBound/ArcGates/Final.lean) for the two support assertions and [bill_wMidRoot](../SectionConjecture/LogBound/ArcGates/Mid.lean) for the coefficient bounds. At the chosen prime the binomial series and its inverse converge at $t=\theta$, since $|\theta|<1$, $|u|=1$ and $p\nmid N$. At infinity take $|t|<|u|$, available eventually for all conjugates of the fixed data.

**Convergence criterion.** Suppose there are no marked monomials. For a unit $\gamma$ in the Laurent series ring, [ArcRootsConverge](../SectionConjecture/LogBound/ArcGates/FrameEval.lean) is equivalent to absolute convergence of $\gamma$ and $\gamma^{-1}$ in the base variables at the given tuple. Necessity is [evaluation of the constant slices](../SectionConjecture/LogBound/ArcGates/Transition.lean). For sufficiency, the expanded root and its inverse are

$$
 \gamma(1+y)^{1/N},\qquad \gamma^{-1}(1+y)^{-1/N}.
$$

For every nonnegative order in the formal Taylor variable $y$, a slice is a constant times one of the two base series. All negative slices are zero. The sheet and marked-monomial conditions have empty domains. Equivalently, use the unit-centre case for the two binomials and multiply in the ring of series with absolutely convergent slices using [zAt_val and zAt_inv_val](../SectionConjecture/LogBound/ArcGates/Centre.lean). No evaluation of the entire Taylor series at a nonzero displacement is required. This argument would leave genuine sheet conditions for a nonempty code.

**One bound for both directions of the series-unit step.** For a place and embedding $\sigma$, write $I=\mathbf{1}_{v=\infty}$, $w=\operatorname{wild}(v,N)$, $x=\log\|\sigma u\|$, and $L=|x|$. Here $w=1$ at infinity and $w=-\log|N|_v$ at finite places. Use slope $10w+L$ in $t$. The two offsets at the variable end are $b_\pm=(\pm x+I)/N$ and at the constant end they are zero. Choose the auxiliary slope $10w$ in $y$.

In [arcGateCost](../SectionConjecture/LogBound/ArcGates/Gate.lean) the empty frame costs zero. The two [zCost](../SectionConjecture/LogBound/ArcGates/Frame.lean) terms sum to at most $L+3I$, since $N\max(0,b_\pm+I/N)\le L+2I$. Each translation costs at most $w+I\log N$. The gap term uses $Nb_\pm$ and is at most $L+(1+\log 2)I$, since $\log(1+\exp a)\le\max(a,0)+\log 2$. The other positive part is at most $L+I$. Thus a single offset for the gate and its inverse is

$$
 (2+20D)w+(1+2D)L+\big(3+2\log N+(9+\log 2)D\big)I .
$$

In normalized sums over places and embeddings the respective totals for $w,L,I$ are $1+\log N,2h(u),1$ by the product formula. This proves the required $O((1+D)(1+\log N+h(u)))$ estimate uniformly after field extension. At the designated odd prime all three terms vanish. The paper uses this vanishing at the selected place. If a common zero slope for this factor at every place above $p$ is convenient, in trperiod 775–777 one can initially raise the generator of the principal ideal power to a multiple of the orders of the other residue-field unit groups above $p$. It still generates a power of the same prime ideal and now $1+\theta$ reduces to 2 at all the other places above $p$. Make any such choice before fixing the arc and its precision.
