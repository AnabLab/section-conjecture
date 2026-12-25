# Extending the exponent range and encoding the large coefficients

[Addendum §§2–3, Remarks 1 and 7, Propositions 2, 4 and 6, Lemmas 3 and 5 and Corollary 8](../manuscript/Addendum-Sections-covers-and-abelian-logarithms.tex#L118-L431) · [§18.3](../manuscript/pocode.tex#L146-L220) · [§23.5](../manuscript/trchoice.tex#L126-L228)

The large exponent $s$ in this argument is outside [the interval in S](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/The-p-adic-Schanuel-conjecture-December-11-2026/build/main.tex#L6047-L6054). Two different reductions are needed. Reindex the **finished row** for the volume comparison. For the scalar functions return to the **finite** digit identity and estimate the new tail. Neither step calls the simultaneous prescription of [S] with enlarged hypotheses.

## 1. Uniform inequalities before choosing exponents

Use [the constants](../manuscript/trperiod.tex#L431-L446) and write $a_+=\gamma/1600$, $a_-=a_+/2$, $\alpha=1-400a_+$, $\tau_1=a_+/20$. Then $\delta=\lambda_0/16<a_+/32$ even using only $h\ge2$ and $h\lambda_0<a_+$. In fact the separate $(1+C_1)\lambda_0$ bound is stronger. All exponents below may vary within the indicated closed intervals at each scale.

| Use | Bound available for the entire interval |
|---|---|
| R1–R3 | For $s\ge1-3a_+$ one has $s>\alpha+10a_+>a_+$, $a-s\le4a_+-1$, $6a_+-s\le9a_+-1$ and $4a_++s\ge1+a_+$. |
| R4–R6 | In the new interval take $\beta_-=1-2\delta$ and $\beta_+=1-\delta/4$. Then $\max(7/10,(1+\alpha)/2)<\beta_-<s<\beta_+<1$. Uniformly $k^s/k\le k^{-\delta/2}$ and $k^{1+\alpha-2\beta_-}\to0$. |
| R7–R8 | $s-(1-a_-/2)\ge a_+/4-\delta>0$ and $s-(\alpha+10a_++\tau_1)\ge390a_+-\delta-\tau_1>0$. |
| R9 | $1-s\le\delta<\lambda_0$ and $3\delta<\min(a_-/2,2\lambda_0)$. |

These are the restrictions required for the [specialization and concentration in M](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/Monodromy-and-algebraic-relations-among-periods-December-11-2026/build/main.tex#L6308-L6319), [including the probability estimate](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/Monodromy-and-algebraic-relations-among-periods-December-11-2026/build/main.tex#L9799-L9811). The [active lower bound](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/Monodromy-and-algebraic-relations-among-periods-December-11-2026/build/main.tex#L2312-L2324) can use the same upper endpoint for every $R,d$. For a dormant frame the smaller exponent $a$ is strictly below $\beta_-$. The two uses of $k^s=o(k)$ in [the ramp separation](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/The-p-adic-Schanuel-conjecture-December-11-2026/build/main.tex#L10095-L10112) and [the changes of frame](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/The-p-adic-Schanuel-conjecture-December-11-2026/build/main.tex#L11325-L11347) only need that strict gap from one. For example $e^{-Ck}e^{O(k^s)}\le e^{-Ck/2}$ eventually for every fixed $C>0$. The estimate $e^{-c k^s}$ used to split the dormant extension absorbs $e^{O(k^a)}$, while inversion with cost $e^{O(k^s)}$ is done on the active part. See [the grid calculation](Proof-GridProfiles.md). These uses concern the actual geometry.

Remark 1 identifies a limitation of the available **bounds**. In the old range $s\le1-2a_+$, a positive term $k^{1-a_-/2+o(1)}$ inside the upper bound for a log modulus need not be small compared with $k^s$. And the second contribution to the total mean after multiplication by the window count has bound $k^{2(1-s)-2\lambda_0+o(1)}$. Strict inequalities give convergence uniformly over the unspecified $o(1)$ terms. No lower bound on the actual error follows from these estimates.

## 2. Why the reindexed volume comparison is exact

Perform the operation of [§23.5](../manuscript/trchoice.tex#L157-L209) after differentiation, Fourier conjugation, formation of cyclic shifts and reduction by the pivots. For **every** sampling and ramp variable of depth $S_j=k^s$ set

$$
 d_j=k/S_j,\qquad W_j=Z_j^{d_j},\quad
 (e'_j,I'_j,m'_j,h'_{j,v},S'_j)
 =(d_je_j,I_j/d_j,m_j/d_j,d_jh_{j,v},k).
$$

Here $e_j$ is the original root order. The integrality of $d_j$ along varying rational choices uses [the delayed finite lists](../manuscript/trchoice.tex#L395-L402) and [the actual power construction](../manuscript/trperiod.tex#L167-L181). Eventual integrality for each fixed rational in isolation would not suffice for an arbitrary moving choice. Leave the remaining variables, in particular time and the error variables, unchanged. For a partial reindexing the algebraic identities still hold, but elimination of the ramp requires taking all of it.

In root coordinates $U_j$ the two functions are literally the same, with $Z_j=U_j^{e_j}$ and $W_j=U_j^{d_je_j}$. The root monomial exponent is $e_j I_j=e'_j I'_j$. In each tensor power, equality of sums of old indices is equivalent to equality of the new sums, so the *sums* of contributions to a coefficient agree even in the presence of cancellation. The sectors and their scores are unchanged. Each $S'_j I'_j=S_j I_j$, including negative terms. Thus the maxima, their power limits and their hub limits agree.

For a parameter $A\lambda$, at infinity use the same root circles and Haar angles. At $p$ choose a depth $r'_j\in(\log p)\mathbb Q$ within $e^{-k^2}$ of $k/A$ and take $r_j=r'_j/d_j$. This is within $e^{-k^2}/d_j$ of $S_j/A$ and the two root depths are equal. Choose once on the common mesh and specialize shared variables coherently. This is the [matched-root convention of S](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/The-p-adic-Schanuel-conjecture-December-11-2026/build/main.tex#L6084-L6109). There is no claim about independently rounded evaluations. The possible divisibility $p\mid d_j$ introduces no derivative cost, since no gate was differentiated in $W_j$.

For [the coefficient and specialized bounds](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/The-p-adic-Schanuel-conjecture-December-11-2026/build/main.tex#L6172-L6224) one has
$$
 S'_jm'_j=S_jm_j,\qquad h'_{j,v}(I'_j+m'_j)=h_{j,v}(I_j+m_j),\qquad
 \frac{h'_{j,v}+\iota_v}{S'_j}
    =\frac{h_{j,v}+\iota_v/d_j}{S_j}.
$$
A mesh pole stays a mesh pole. Rounding the pole up beforehand has the permitted vanishing cost at fixed $k$ and replica. The finite-place slope ratios are unchanged. The good set can expand at infinity. Restrict the error integral back to the old good set by nonnegativity and charge the old discarded mass directly by $2A\delta_{\rm row}$, since a failed slope test contributes at least $1/(2A)$ to the local majorant. This also explains the direction of the implication when the good sets differ. The change of mesh affects [the convolution offset](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/The-p-adic-Schanuel-conjecture-December-11-2026/build/main.tex#L6244-L6259) by at most $O(1+\log(d_je_j))$ per changed variable for a bounded number of factors, and the [summation over powers](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/The-p-adic-Schanuel-conjecture-December-11-2026/build/main.tex#L6520-L6534) takes its limit at fixed mesh. The full row now has no ramp and the unused exponent in [the original comparison](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/The-p-adic-Schanuel-conjecture-December-11-2026/build/main.tex#L6407-L6423) can be $1-5a_+/2$. This does not change the exponent in the geometric construction.

## 3. Integer inputs of arbitrary bit length

Keep $R$ fixed, $b=2R-1$, $K_0=\lceil k^{4a_+}\rceil$ and $d_{\rm lat}=b!$. The [finite identity in S](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/The-p-adic-Schanuel-conjecture-December-11-2026/build/main.tex#L10585-L10599) is uniform in the signed integer input and provides the same $U$ for all of them. This is stronger in the required direction than applying the [simultaneous analytic statement](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/The-p-adic-Schanuel-conjecture-December-11-2026/build/main.tex#L10742-L10774), whose degree and height hypotheses fail here.

For a coefficient $m/D_k$ use
$$
 E(c)=\frac{m}{D_k}\big(1-(1-D_kc)^R\big)
   =m\sum_{j=1}^R(-1)^{j+1}\binom RjD_k^{j-1}c^j.
$$
At $c=1/D_k$ this has the required constant jet through order $R-1$ even for derivatives transverse to the centre. It is integral and every term contains $c$. This extra coordinate is shared, has complex modulus at most one and is a unit at $p$ by [the division calculation](../manuscript/pocode.tex#L121-L144). First expand in $w_0$ so that this replacement cannot introduce a $w_0$-constant term. Multiply both kinds of rows by the same fixed denominator $D'_k$ and use $U$ on each resulting integer. Fixed algebraic factors are represented by their constant jets. The multiplier $M_k=d_{\rm lat}D'_k U$ has $\log M_k=O(k^{4a_+}\log k)=o(k^{5a_+})$ and contains no factor from clearing $D_k$. The addendum computes the unnormalized sum. Multiplying the result by the fixed $\tau^{-R}$, $\tau=2\pi\mathrm i$, gives [the convention for the actual flags](../manuscript/pocode.tex#L158-L175).

For completeness, at a term $T=ux^\nu$ with integer coefficient $a_\nu$ put $\Lambda'=\max\log(2+|a_\nu|)+K_0\log K_0$ and $W=\max(1,\max\|\nu\|_1,C_d\Lambda')$. For the zero polynomial take the empty sum. The digit lemma gives $|c_{ij}|\le K_0^{C_c}$ and $j\le C_d i\Lambda'$. If $S=k^s-1$, $\log|x^\nu|\le L$ and $L+C_d\Lambda'\log3\le S/2$, each argument $T^iB^j$ has log modulus below $-iS/2$ at $|u|=e^{-k^s}$ and $B=2$, with room in an open neighbourhood. The digit congruence states that in degrees $N\le K_0$ the coefficient of $T^N$ after subtraction of $Ua_\nu T$ is divisible by $(B-2)^R$. This kills all mixed logarithmic or ordinary derivatives of order $<R$. In the remaining degrees the contributing pairs have $i\mid N$, coefficient $c_{ij}(i/N)^R$, and all exponents bounded by $NW$. For $q$ logarithmic derivatives the contribution per $\nu$ is bounded by
$$
 d_{\rm lat} K_0^{C_c+1}(1+C_d K_0\Lambda') W^q
   \sum_{N>K_0} N^q e^{-NS/2}.
$$
The sum is at most $K_0^q e^{-K_0 S/2}\sum_{m\ge1}(1+m)^qe^{-m}$. This majorization also justifies differentiation. The smallness hypothesis cannot simply be omitted. Already the binary digits of $2(10^6+3)$ contain $2^{20}$, so at $T=10^{-3},B=2$ the corresponding power series for $\operatorname{Li}_1(TB^{20})$ diverges.

## 4. Applying both bounds at once

* In the shared rows $\Lambda'=O(k^{4a_+}\log k)$, and the degree estimate and good common embedding give $L=O(k^{\alpha+10a_++\tau_1})$. On the arc the other coordinates stay bounded above and away from zero by [their choice at the origin](../manuscript/trperiod.tex#L628-L643) and uniform convergence. Positive powers of $t$ only help. The [deep starting value](../manuscript/fxgrid.tex#L50-L76) makes the modulus smaller still.
* In the extra rows the degree in $w_0$ is between $1$ and $3R-1$ by [the switch polynomial](../manuscript/pocode.tex#L25-L50). The degree in $c$ is at most $R$ and $t$ occurs only with nonnegative powers. Thus $L=O(1)$ at all three endpoints. The bound on $m,D_k$ gives $\Lambda'\le k^{1-a_-/2+o(1)}$ even after encoding. The longer exponent of $B$ is paid per ramp degree, as in [the row estimates](Proof-RowEstimates.md).
* R7 and R8 give the required smallness in both cases. The number of monomials and the derivative prefactor are polynomial in $k$. Since $K_0S/2\ge k^{1+4a_+-\delta}/3$ eventually, the total error is at most $\exp(-k^{1+a_+})$ for large $k$. For ordinary derivatives at the reading endpoints the extra cost is $\exp(o(k))$ from the inverse coordinates, including $D_k$, $e^{c_*k^a}$ and $e^{k^s}$. Even an extra $\exp(O(k))$ at a deep starting value would still be absorbed. Multiplication by a centred homogeneous polynomial of degree $j$ postpones the first nonzero error from the exact congruence to degree at least $R+j$.
* The order $\lfloor k^{1-a_-/2}\rfloor$ concerns the **complex multiplier**, and the much longer order $\lfloor k^2\rfloor$ plus the correction concerns the **arithmetic endpoint**. The latter is the exact specialization at $p$. The former gives no such identity there.

These checks use the finite algebraic identity and the row comparison at their stated parameters, and the cited two-scale estimates with the explicit inequalities above. They do not replace the separate ambient frame or energy calculations.
