# Energies of the actual scalar endpoints

[All checks](ProofChecks.md) · [Scalar junction at both places](Proof-ScalarJunction.md) · [The estimate to verify](../manuscript/pojunction.tex#L146-L202) · [Taylor calibration in S](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/The-p-adic-Schanuel-conjecture-December-11-2026/build/main.tex#L9268-L9283)

25 December 2026 · §§18, 21 and Appendix B

**Result.** The Taylor gates can use the same starting state and replica as the prepared disk, with the required accuracy in complex distance. The proof needs two different tolerances. The energy is $O(k^{-20})$ on the actual hole representatives. The distances to other representatives of the same flags only need to tend to zero. Substituting an arbitrary representative into the small energy test on the strength of this distance bound would be unjustified.

Here the inputs are the cited comparison results in A, M and S and the prescribed torus and geometric flags. This note verifies the extra hypotheses on the changed scalar system and the simultaneous calibration, including the role of the stationary entries. The finite-place calculation uses different estimates.

## 1. Size of the list and holes

Fix the jet order $R$ and put $u_+=a_+$, $u_-=a_-$. We use $u$ for the ramp. The extra integer inputs to the digit identity need not satisfy the bound on the common denominator of [the joint prescription in S](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/The-p-adic-Schanuel-conjecture-December-11-2026/build/main.tex#L10742-L10753). Use [the finite identity](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/The-p-adic-Schanuel-conjecture-December-11-2026/build/main.tex#L10585-L10599) directly, with the fixed lattice factorial and fixed denominators after inserting the coordinate $c$. Its coefficients and their number are polynomial in $k$. In particular $D_k$ in the [polynomial insertion](../manuscript/pocode.tex#L121-L142) has entered through its **bit length**. For ramp degree $l\in[1,K_0]$ and digit exponent $e$ we obtain
$$
 K_0=\lceil k^{4u_+}\rceil,\qquad
 e/l=O(k^{6u_+})\quad\text{or}\quad e/l\le k^{1-u_-/2+o(1)}
$$
on the shared and extra rows respectively. These are [the two different allowances](../manuscript/pocode.tex#L146-L211). The order of differentiation, logarithmic polynomial degrees and number of input columns are fixed. The number of distinct terms, the absolute values of the integral exponents and the total absolute coefficients of the resulting connection forms are all bounded by a fixed power $k^q$, enlarging $q$ for each of the finitely many operations below. This bound precedes the choice of the input shift $E$ and of the dyadic level. The number of sheets used later for a finite realization does not enter $q$.

On the common working event the [shared log modulus](../manuscript/fxgrid.tex#L50-L76) is bounded above by
$$
 -l k^s+O(l k^{\alpha+10u_++\tau_1}+l k^{6u_+})\le-l k^s/2.
$$
Indeed $\alpha=1-400u_+$, $\tau_1=u_-/10$ and $s\ge1-\lambda_0/16$ with $(1+C_1)\lambda_0<\tau_1/4$. On the arc the positive powers of $t$ and $c=1/D_k$ can be suppressed in this upper bound. The remaining fixed centers are bounded, the degree in $w_0$ is $O(l)$ and $1-u_-/2<s$. This gives the same conclusion. At the deep ramp end replace $k^s$ by $C_{\rm deep}k$. At a point within half its modulus of either ramp endpoint the extra factor is at most $(3/2)^l$. On a small fixed disk about each limiting $w_0$ the factor is at most $\exp(O(l))$. Thus all moving monomials on the required endpoint disks have modulus at most $1/2$.

The endpoints meet [the separation and logarithm bounds in S](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/The-p-adic-Schanuel-conjecture-December-11-2026/build/main.tex#L8918-L8957).

* The ramp ends are separated by at least $\exp(-k^s)/2$ eventually. The limits $2,1+\theta,1$ of the last two steps are distinct and nonzero at every relevant embedding, since $\theta$ is nonzero and is a nonunit. There are finitely many such values of the fixed $\theta$.
* Every logarithm can be taken of size $O(k^2)$ using a bounded imaginary part. The nonzero ordinary centers on the arc vary within compact charts, by [their choice](../manuscript/trperiod.tex#L628-L643) and [the arc expansion](../manuscript/trperiod.tex#L810-L845). The good ordinary logarithms at the other center are bounded by $k^{\alpha+10u_+}$. The depth of $u$ is at most $C_{\rm deep}k$, that of $t$ is $c_*k^a$ and $\log D_k=o(k)$.
* If a pure logarithm step has endpoints less than $10\exp(-k^4)$ apart, choose an auxiliary point separated from both and zero. For example one of $1,-1$ is at distance at least one from the first endpoint, hence eventually at least $1/2$ from the second. Use the same frame, lift and mode at the intermediate point. The two gates multiply to exactly $U_bU_d^{-1}U_dU_a^{-1}=U_bU_a^{-1}$. This uses [the relative jet coordinate](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/The-p-adic-Schanuel-conjecture-December-11-2026/build/main.tex#L9238-L9266). These two segments simulate a **single** arithmetic step. Distinct genuine steps use fresh modes.
* A root $v$ of $m(z)=1$ for a moving monomial $m(z)=A z^d$ with $|m(a)|\le1/2$ satisfies $|v/a|\ge2^{1/d}$. For $|v|\le2|a|$ use $|v-a|\ge |a|\log(2)/d$, and otherwise use $|v-a|>|v|/2$. Thus even chordal depths at the endpoints are $O(k^2+\log k)$. The doubled holes of radius $2\exp(-k^4)$ fit and can use the same cutoffs independently of the separations among the punctures themselves.

## 2. The stationary part of the last two transports

On the $w_0$ line use genuine polylogarithms with the stationary branches held fixed. In **uncentered** polynomial coordinates let $U_{\rm sh}$ be the shared Taylor operation. The multiplier, its derivatives and every input polynomial to which it is applied are independent of $\log w_0$. The image is independent of this variable as well. This holds also for the original equation contribution on $I$. Put
$$
 H=\begin{pmatrix}1&-U_{\rm sh}\\0&1\end{pmatrix}.
$$
The [extension frame formula](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/The-p-adic-Schanuel-conjecture-December-11-2026/build/main.tex#L8627-L8648) gives $g=Hg_+$ with $g_+$ retaining the new terms and all centering, including that of the output. Consequently $g^{-1}d_{w_0}g=g_+^{-1}d_{w_0}g_+$. The output translation fixes the image of $U_{\rm sh}$, the input is unchanged by this translation, and both shears add into the same output and vanish there. Thus $H$ commutes with every moving monodromy generator. The same computation works for the conjugate orientation with $\bar H$. One obtains the same integral monodromy and both expressions of [the energy density](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/The-p-adic-Schanuel-conjecture-December-11-2026/build/main.tex#L9050-L9097) are unchanged. No integrality of $H$ is used.

At the endpoints the entry from an input of index $j$ has output degree at most $j-1$. Before the rescaling these entries are polynomially bounded. Indeed derivatives of fixed order on $|m|\le1/2$ are bounded by sums of a fixed power of the series index against a geometric sequence, with only polynomial factors from coefficients and exponents. Centering and its inverse use fixed powers of logarithms. The marker ratio costs $O(k^{-200-E})$ or less, and the inverse shear just changes the sign. Increasing $E$ after these bounds therefore gives the same endpoint estimates for the full frame. This checks [the stationary lemma](../manuscript/pocode.tex#L251-L308). Only the moving entries are needed in the finite frame on that line. Both shared and moving entries remain in the endpoint flags.

For clarity the estimate is on Dirichlet energy **plus its alternating term**. A small upper bound for that sum need not bound either term separately. Use the diagonal cutoff of [S](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/The-p-adic-Schanuel-conjecture-December-11-2026/build/main.tex#L9099-L9166) with $f_L(d)=(1+(d-k^3)_+/L)^{-1}$. On the cylinder take $L=k^{50}$ per ordinary step. For the extension apply a common input cutoff with $L=k^{q+50}$ at the maximum of the chordal depths. After factoring the logarithmic differentials, the number of punctures and the total absolute coefficients are at most $k^q$. The squared gradient cost of the latter cutoff is $O(k^q/L)$ by summing the radial integrals over possible maxima. Each logarithm form has squared integral $O(1+k^3+L)$ after cutoff, and the triangle inequality in $L^2$ introduces at most $k^{2q}$ after squaring. Thus the total is
$$
 O\left(k^{-50}+k^{-400}(k^3+k^{50})
   + k^{-400-2E+2q}(1+k^3+k^{q+50})\right).
$$
Choose $E\ge2q+1$, enlarged for the endpoint bound above. The local hole deformation costs $O(\exp(-2k^4+O(k^2)))$ by [S, restriction and filling](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/The-p-adic-Schanuel-conjecture-December-11-2026/build/main.tex#L9168-L9194). This proves the required $O(k^{-20})$ upper bound in squared signal units. Adding the second list only changes the constant.

## 3. Why the chosen determinations suffice

Two types of change occur. A torus coordinate root changes by $\zeta^{v_x}$ at $x$, and the common primitive generator changes by $\zeta\mapsto\zeta^\chi$. With the [wire convention of Appendix B](../manuscript/pojunction.tex#L34-L64),
$$
 T_vP(Z)=P(Z-v),\qquad S_\chi P(Z)=\chi^{-D_0}P(\chi^{-1}Z).
$$
The endpoint transition is $C_x=S_\chi^{-1}T_{v_x}$. The shear conjugations follow by substituting into the output term $(\alpha Z-b)^{R-1}P(Z)$. The factors from the input twist and the power of the linear form are $\chi^R$ and $\chi^{1-R}$. For the projector, $L_{\chi j}(g^\chi)=L_j(g)$ in the old generator, by the change of summation index $i\mapsto\chi i$ modulo the level. Keep the representative $0\le j<N$ in the exponent $j/N$ throughout. Reindexing the exponent as well would change the analytic germ.

With a common stationary marking $d$, the new finite frame at $x$ is $C_xF_x T_{-d}S_\chi$, where these matrices act on labels. Its Taylor map therefore has the constant $C_x$ on every output coefficient and the same right factor on the polynomial at both ends. That factor cancels in the gate. Intermediate changes of output marking cancel against the next input change, including when the mode just used is left untouched in the next step. This gives [the actual finite transport](../manuscript/pojunction.tex#L85-L143) for arbitrarily wound markings, with small logarithms used only in the geometric calculation. At a complex endpoint the modulus of a high root may approach one from below. The strict inequality at fixed $k$ suffices for the local frame. Uniform Cauchy constants over all growing levels are not required.

**Correction to the [addendum, polynomial coordinates](../manuscript/Addendum-Sections-covers-and-abelian-logarithms.tex#L1111-L1118).** The affine change of an evaluation point there should not be read as the action on an arbitrary label. On either polynomial copy the wire map at offset $R$ is
$$
 W P(Z)=\chi^R P(\chi Z-v).
$$
A [label in S](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/The-p-adic-Schanuel-conjecture-December-11-2026/build/main.tex#L8829-L8865) is a character of the coefficient module, so its map is $\lambda\mapsto\lambda\circ W^{-1}$. In coefficient pairing coordinates the map on an evaluation covector at $z$ gives $\chi^{-R}\operatorname{ev}_{\chi^{-1}(z+v)}$. For $P=a+bZ$, $v=\chi=1$, the wire map is $(a,b)\mapsto(a-b,b)$ and the label map is $(r,s)\mapsto(r,s+r)$. In particular zero is fixed. The formula $z\mapsto z+1$ describes the evaluation parameter on the slice $r=1$.

Use one root and generator for the two copies **at one marking**. A series unit with constant one has a unique root with constant one in characteristic zero. That assertion does not identify arbitrarily chosen roots of nonzero constants on the two sides of a comparison. The root difference between sides is allowed. It gives the same $v$ on both polynomial copies. The common wire map preserves the coefficient diagonal and its dual acts on the labels as required. This is the convention already in the manuscript.

## 4. A transport energy is tied to its endpoint tuple

Write $D=D_{\rm Tay}$ and $\lambda D\asymp R_* k^{-9}$ in the normalization of [S](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/The-p-adic-Schanuel-conjecture-December-11-2026/build/main.tex#L9336-L9395). At fixed $k$ the frame and inverse on the punctured chart are finite sums with permutation coefficients repeated on the labels. Consequently their compact norm bounds are independent of replica and page multiplicity. The meromorphic extension of the jet has form $(z-a)^{-D}F(z)P(z)$ with $\deg P<D$. No poles at infinity beyond those of the frame occur. The changes between relative modes and hole modes, translation and division at the other endpoint have log norm $O(k^4D)$. This uses the endpoint, separation and hole-radius bounds, and binomial coefficients through order $D-1$ bounded by $2^{2D}$. Apply the same argument to the inverse.

For each step put the actual field data at both holes on the finite realization list, including their lifted translates on the cover. Allow energy error $k^{-20}$ per degree in squared signal units, as in [the endpoint convention](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/The-p-adic-Schanuel-conjecture-December-11-2026/build/main.tex#L9064-L9081) and [the common replica construction](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/The-p-adic-Schanuel-conjecture-December-11-2026/build/main.tex#L9291-L9312). The total raw energy per degree is then $O(k^{-20}R_*^2)$. If $\lambda_0=\sqrt{n_*}\lambda$, the principal-part estimate bounds $\lambda_0\mathcal L/f$ by $n_*J_{\rm raw}/(2\pi)$ for total leak $\mathcal L$ and register dimension $f$ before modes. Division by $n_*\lambda D R_*$ gives the normalized leak term. The full bound in either direction is
$$
 O\left(\frac{k^{-20}R_*}{\lambda D}+
                 \frac{\lambda k^4D}{R_*}\right)=O(k^{-11}+k^{-5}).
$$
The second term also bounds the norm cost in moving the origin, including the mean log determinant, in the cloud limit. This argument does not assert that the Taylor gate has determinant one.

To get distance from the two gaps, put $I_h(x,y)=\int_h^\infty(F_{xy}+F_{yx})$ in the convention of [S](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/The-p-adic-Schanuel-conjecture-December-11-2026/build/main.tex#L9397-L9425), with thresholds and increments divided by $R_*$. Then $4I_0=d_S^2$ because $d_S=\sqrt2\,d_{\rm raw}/R_*$. For distance and threshold divided by the very same divisor the factor would be two. For a chain of $s$ links, division of the threshold into $s$ equal parts gives $I_h\le s\sum I_{h/s}$ over the links.

For a capped endpoint $x$ and the recentered lower anchor $c$, the [signed-swap tests](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/The-p-adic-Schanuel-conjecture-December-11-2026/build/main.tex#L9426-L9465) insert $m$ copies of $c$. A signed interchange is three shears. The lower and upper cap comparisons reduce its links to small displacements and changes of anchor, with a bounded number of links independent of $m$. The mean over the $m$ interchanges leaves the first slot at $c$ and every other slot at fraction $1/m$ toward $x$ from $c$. Its distance to the all-anchor tuple is $d(x,c)/\sqrt m$ in centered product geometry. Realize this test too. First choose $m$ large, then use uniform anchor tails and convexity in the chain inequality. This bounds $I_h(x,c)$ for large $h$ without a tail hypothesis on an arbitrary perturbed endpoint. The argument applies to both endpoints. For the gate $T$ the chain
$$
 Tx,\quad Tc,\quad c,\quad y
$$
then controls $I_h(Tx,y)$ by isometry, the origin estimate and the two endpoint estimates. The remaining integral on $[0,h]$ is at most $h$ times the sum of the two gaps. Thus one chooses the threshold for the tail first and only then $k$ for the bounded interval. The two gaps alone give no claimed power rate for the distance.

The conclusion is for the **actual pair** $x_i,y_i$ used in each hole energy. At a shared junction put the chosen common representative $z_i$ in the list as well. Include the distances from $y_i$ and $x_{i+1}$ to $z_i$. Likewise include the distances from the prescribed starting and finishing points to the first and last field representatives. By two applications of the triangle inequality and isometry,
$$
 d(T_l\cdots T_1 z_0,z_l)
 \le \sum_{i=1}^l \big(d(z_{i-1},x_i)+d(T_i x_i,y_i)+d(y_i,z_i)\big).
$$
This realizes [the common choice in Appendix A](../manuscript/trcal.tex#L449-L478) even if the field representatives of the two steps at a junction were constructed differently. The additional distances use the usual flag tolerances and are never divided by $k^{-9}$.


## 5. The junction distances and the final estimate

Here are the small quantities just used to bound the junction distances.

1. At the deep ramp the extension entries and every required logarithmic derivative are bounded by $k^{O(1)}\exp(-C_{\rm deep}k/2)$ from the convergent series. With $C_{\rm deep}>2C_0$ and slack this identifies the starting flag with the split one by [active stability](../manuscript/trperiod.tex#L1192-L1208).
2. For a monomial with ramp degree $l$, the first discarded series term of index $n$ has $ln>K_0$. Derivatives of fixed order introduce polynomial factors in $n,k$. Summing the geometric bound of §1 over these tails costs at most $k^{O(1)}\exp(-K_0 k^s/3)$. This beats $\exp(-Ck)$ for every fixed $C$ since $4u_++s>1$. The change from normalized logarithms at the final ramp to ordinary jet coordinates costs only $\exp(o(k))$, including at $c=1/D_k$.
3. At $w_0=2$ the first changes vanish to order $R$. At $w_0=1+\theta-t$ the new changes contain $(w_0-1+t-\theta)^R$. All partial derivatives of total order below $R$ vanish there, including transverse ones. At $1$ use the short truncations of degree $\lfloor k^{1-u_-/2}\rfloor$. The logarithmic size of their coefficients at order $j$ is $O(k^{\tau_1/2}+j+1)$, while $|t|=\exp(-c_*k^a)$. Summing the tail, including any fixed derivatives, gives $O(\exp(-c'k^{1+u_-/2}))$ with $c'>0$. These are [independent coordinate jets](../manuscript/pocode.tex#L72-L133). The endpoint specialization itself still uses the longer truncation.
4. For a centered input of degree $j$, errors of order $R$ enter in order $R+j$. They do not affect the required lift modulo its output step. The lower-order errors just estimated are multiplied by at most polynomial factors in the centered frames. For the dormant change the actual ramp smallness already suffices. A change to the unperturbed centers costs $\exp(-C_{\rm err}k+o(k))$ by [the derivative bound](../manuscript/trrank.tex#L165-L198). Every one of these changes is in the [ambient flags](../manuscript/trrank.tex#L128-L163), before restriction. Small norm of a change alone would not preserve a matrix rank after restriction.

All step endpoints use the nonprivate data. Include the cap tests, the lifted holes at their energy tolerances and all the distance comparisons on the **same** finite realization list as the seed tests. At fixed $k$ every sufficiently large dyadic replica level works. The actual scalar gates then act isometrically on the entire joint register and are independent of the private phases of the initial preparation. Assign a total error $\delta$ to the sum in §4 with slack for the fixed number of steps and junctions. Write $B_S=d(D_eJ_eY_{S,0},Y_S)$. This gives $B_S\le\delta+o(1)$.

For a joint window $W_i$, put $D_i=d(W_i\otimes P_{\rm aux},Y_M\otimes Y_{S,0})$. Then
$$
 d(D_eJ_e W_i\otimes P_{\rm aux},Y_M\otimes Y_S)
 \le D_i+B_S.
$$
The only product used to insert $B_S$ is on the geometric side. Add the reference comparison and cancel the common passive factor. The absolute error in each distance is at most $D_i+B_S+\delta+o(1)$. With [the window bound](../manuscript/trcal.tex#L395-L430), Minkowski gives at most $6\delta+o(1)$ after the window root mean square, the suprema and the private-phase $L^2$ norm, in that order. This is [the distance estimate](../manuscript/trcal.tex#L480-L508). A bound for the difference of two mean squares uses one further step, $|\|x\|_2^2-\|y\|_2^2|\le\|x-y\|_2(2\|y\|_2+\|x-y\|_2)$, with a uniform bound on the target norm.
