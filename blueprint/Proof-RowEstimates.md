# Are the errors still small after conditioning and windowing?

[All mathematical checks](ProofChecks.md) · [Errata](../manuscript/ERRATA.md)

25 December 2026 · §23 · trchoice 4–367, fxgrid, trperiod 430–494, trsync, resgrid

**Result.** Yes, with the depth and pole bounds attached to each operator in the paper. A coarse bound on total weighted pole order alone would be insufficient at the arc time. The slowest decay after the factor for the windows is $k^{-15\lambda_0/8+o(1)}$, from the internal trace estimate.

## What the row theorem takes as input

Use [S] 6321–6426 for the full rows after the [common pivot reduction](Proof-InternalTrace.md), and its pointwise argument 6485–6550 for the specialized upper bound. Write $R_*=k\sqrt{\log k}$, $\lambda=(n B_{\rm clk})^{-1/2}$, $A=1$ at infinity and $A=k^a$ at the receiver. The pole orders $m_j$ here are in **ordinary** degrees. Divide an integer order in the $e_j$-th root variable by $e_j$. With the full place weights the requirements are

$$
 I_j\ge-m_j,\quad
 \log^+\|C_I\|_v\le B_v+\sum_j h_{j,v}(I_j+m_j),\quad
 \lambda\sum_j m_j S_j=O(R_*),
$$

$$
 \delta_{\rm row}=\sum_v n_v\left(\lambda B_v/R_*+
  \sum_j(h_{j,v}+\mathbf1_{v\mid\infty})/S_j\right)=o(1).
$$

The matched loss before conditioning is $O(A/k+A\delta_{\rm row})+o_{\rm clk}(1)$, including the discarded mass. The pointwise bound for a specialized row uses only its local costs. Keep the variables of depths $k^s$, $C_j k$ and $c_* k^a$ distinct.

At fixed $k$ take a common field for the coefficients, including their algebraic roots and all marked lifts. Fourier conjugation of each term gives a cyclic permutation, with no growth of that field with the number of samples. The projections and label permutations have norm at most one. The finitely many terms in the reduced matrix are accounted for by convolution, including when factors reuse the same variable. Use common slope bounds for the markings and a common bound on the pole orders. The maximum of the remaining finitely many offsets is allowed to depend arbitrarily on $k$ only when multiplied by $\lambda$ at fixed $k$. A sum of the terms proportional to the growing mode count over all markings could invalidate the estimate. Keep their uniform bounds.

The permitted change to deep variables in trchoice 157–207 is made **after** the row and frequency shifts are formed. Put $d_j=k/S_j$ for each changed variable, $Z_j=W_j^{1/d_j}$. The chosen scales make $d_j$ integral. The new data are $I_j/d_j,m_j/d_j,d_j h_{j,v},k$. The weighted exponent, pole and coefficient-slope products are unchanged. The archimedean allowance divided by depth only decreases. This injective additive change preserves equality of indices in every tensor power. On the $d_j e_j$-th root of $W_j$ the old $e_j$-th root of $Z_j$ is literally available. Round the new depth and divide by $d_j$ to recover the old tolerance. No extra independent phase or supremum is introduced.

## Bounds on the operators

* **Moving gates.** Differentiation to order $i$ on a mesh of order $e$ costs at most $2i\log |e|_v^{-1}$ at a finite place and $O(i+|l|)$ at infinity for exponent $l$. At good primes use integrality of the binomial coefficients. The common slope sum is $O(k^{\tau_1}(1+h_b+\log k))$, and the offset apart from $C_k$ is bounded by this times $D_*$, plus $O(\log(2D_*))$. The cusp pole is $O(D_*)+O_k(1)$. On the arc use the polylogarithmic bound for the series substitution from [§13](Proof-ArcFlags.md). Its time slope is zero at the chosen prime by the uniform chart radii and the small nonconstant coefficients. At that prime use $O(1+\log k)$ in the mode-dependent offset.
* **Tate seeds.** Use the explicit cusp cost $O((1+\log k)/k)$ from [S] 13233–13238 and 13290–13310, before conditioning. Its final estimate in the other application has a different density factor. There is only one cusp slot per seed before inclusion in the joint variables.
* **Ordinary scalar transport.** Write a nonzero perturbed coordinate as its centre times a unit series. At root order $N_0$ the cyclic product estimate charges $O(r\log N_0/N_0)$ for degree $r$ in a monomial root besides offsets. The ramp degree is $lr/N_0$. A constant $x^b$ thus costs at most $(|b|/l)|\log|x|_v|$ per ramp degree. Use twice its height in the place sum. For a common bound take the coordinatewise exponent ratios over the list before summing over coordinates. There is no factor counting the monomials. Fractional powers of unit series are integral away from two, add $O(1+\log N_0)$ per order at two, and allow Cauchy bounds on a smaller polydisk at infinity. This gives the shared sum $O(k^{2\tau_1}(1+h_b+\log k)+k^{6a_+})$. The common terms do not involve $c=1/D_k$ except as a pure logarithm centre. The cost $O((1+D_{\rm Tay})(1+\log D_k))$ is an offset.
* **Extra arc columns.** By the [digit calculation](Proof-ScalarJunction.md), the ratio of digit exponent to ramp degree is at most $k^{1-a_-/2+o(1)}$. The ratio for $c$ is bounded. Hence this same large bound suffices for the extra weighted ramp slope. Nonnegative time powers need only polylogarithmic time cost. At the chosen prime the large powers on the digit base, $c$ and the moving endpoints add no slope. The shared arc constants may have nonzero local logarithms. These cost $O(k^{\tau_1})$ per ramp degree there.

The two orders satisfy $\lambda D_*\le2\sqrt{\log k}$ and $\lambda D_{\rm Tay}\asymp R_* k^{-9}$. In particular a cusp pole at depth $Ck$ meets the pole condition. A Taylor pole at depth $O(k)$ costs $O(k^{-8})$ in signal units. Terms $\lambda C_k$ and $\lambda\log(2D_*)$ vanish uniformly in $n$ as $B_{\rm clk}$ grows at fixed $k$, by $\lambda\le B_{\rm clk}^{-1/2}$ and the mode bound.

## The deeper value of the arc time

Take $T_*=-\log|\theta|_{\mathfrak p}>c_*$. Moving charts and deep errors have no negative time powers. The divided germ about zero and both switches are regular there. In the pure time transport a translation character contributes an exponent of absolute value less than one in ordinary degrees. The degree-$<D_{\rm Tay}$ Taylor re-expansion uses endpoint ratios and their differences from one, each to powers of order at most $D_{\rm Tay}$. For an endpoint equal to the time variable this costs at most $1+2D_{\rm Tay}$ in pole order, also in the inverse. Other time dependence through the nonzero middle unit $1+\theta-t$ and nonnegative powers does not create an additional pole. The bounded product of operators in each reduced block therefore has $m_t=O(D_{\rm Tay})$. Errors can vanish, since their poles are zero. Use the zero slope in time at the receiver. The normalized excess is at most

$$
 k^a\lambda (T_*-c_*)m_t/R_*=O(k^{a-9}).
$$

The full weighted pole condition only gives $O(1)$ here. The separate estimate is essential. It applies to the positive arc row, for which only an upper bound is required. The same reasoning gives the entry bounds for the inverse gates. At matched radii and strict slope margin the ultrametric bound is the maximum term bound, with no extra dimension factor. Discarding the exceptional slope and offset event costs its mean once for all the markings and windows.

## Which probability losses occur?

Write $a_-=a_+/2$, $\tau_1=a_-/10$, $\alpha=1-400a_+$, $e_0=h(\epsilon+\lambda_0)<a_+$, $\delta=\lambda_0/16$. Use $1-s\le\delta$, $a_-\le a\le a_+$, $(1+C_1)\lambda_0<\tau_1/4$. The inverse probability of a specified receiver event is at most $k^{e_0+o(1)}/\rho$. Apply $\mathbb E[X\mid E]\le\mathbb E[X]/\Pr(E)$ to nonnegative losses under the joint law of embeddings and functionals. The place sum over $p$ is bounded by the full place sum. No constancy within one place or Haar law on the full group of $p$-adic units is needed.

1. **Common row at the receiver.** Up to subpower factors the bound is

$$
 \frac{k^{a+e_0}}{\rho}
 \left(\frac1k+\frac{k^{2\tau_1}(1+h_b+\log k)+k^{6a_+}}{k^s}\right).
$$

Use $(1+h_b+\log k)/\rho\le k^\alpha$ once. The first exponent is at most $\alpha-1+2a_+$, the shared height exponent at most $\alpha-1+2a_++2\tau_1+\delta$, the digit exponent at most $\alpha-1+8a_++\delta$. The moving offset adds at most $\alpha-1+2a_++\tau_1$. All fit $\alpha-1+11a_+=-389a_+$. The same bound applies to the replacement internal row.
2. **Complex rows.** The shared calculation does not pay the inverse probability of the receiver. Include the bad-embedding loss $O(k^{-9a_+})$ and the exponentially small digit tails. On the arc the exponents are bounded by $9a_+-1,-a_-,1-a_-/2-s$ up to $o(1)$, using the shorter arc depth only for the time slope.
3. **Specialized positive arc at the receiver.** This is pointwise on the prescribed embeddings. On the radial cutoff of [S] the cost is bounded by a constant times the largest local slope ratio $k^a h_{j,v}/S_j$ and the scaled offset. Beyond the cutoff geometric decay suffices. The terms are $k^{a-s+6a_++o(1)}+k^{a-1+o(1)}$ and the smaller time excess above. There is no density penalty.
4. **Complex internal comparison.** The [trace estimate](Proof-InternalTrace.md) gives $O(k^{-s}+k^{1-s-2\lambda_0+o(1)})$ averaged on the working event. Requiring that event throughout divides by a fixed positive probability. No union over division records occurs.

For each directed threshold the positive arc row has shared numerical target $E^+$. Use the same rounding for the two negative rows at $p$. Since $u^-_{a,p}=u^-_{b,p}$, the receiver signed difference minus the complex signed difference is bounded above by

$$
 (u^+_{a,p}-E^+)_++|u^+_{a,\infty}-E^+|
 +(u^-_{a,\infty}-u^-_{b,\infty})_+
 +|u^-_{b,\infty}-u^-_{b,p}|.
$$

The terms use estimates 3, 2, 4, 1 respectively. The common rows use both absolute errors at both places. Repeat with the operands reversed. Integrating the absolute error of a finite mean costs at most the mean of the integrals. The same holds for positive parts. This explains why the number of markings never multiplies the loss.

## Final margin

The row mean is bounded by $k^{-a_-/2+\delta+o(1)}+k^{-2\lambda_0+\delta+o(1)}$. Multiply by $q_0P$ with $P=O(k^{1-s})$, and $q_0$ bounded at fixed accuracy. The final two exponents are bounded by $-a_-/2+2\delta$ and $-2\lambda_0+2\delta=-15\lambda_0/8$, both negative. The latter is closer to zero since $2\lambda_0<a_+/40<a_-/2$. A sum over the finitely many requests is allowed for fixed $R,d$.

Cut off the normalized threshold integral at $M$ using the two uniform tails. A mesh of spacing $\epsilon/(1+M)$ with error at most this spacing at its vertices gives integrated error $O(\epsilon)$ by unit Lipschitz continuity of each directed increment. Taking square roots costs $O(\sqrt\epsilon)$. Replacing the two approximations by the actual windows costs at most $2\zeta$ by Minkowski. The [selection check](Proof-Selection.md) explains why these estimates can be imposed on one family, and the [metric check](Proof-Metric.md) explains how it yields the obstruction.
