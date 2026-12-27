# Sharpness and order of averaging in Theorem 22.3

[The trace estimate](../manuscript/fulltracebody.tex#L3-L30) applies to one bounded plurisubharmonic function $f$ on $\{b<L\}$. In [Lemma 22.4](../manuscript/trmean.tex#L212-L344), $f$ is a mean over all the lifts, markings and windows at a finite cloud index. For a translated chart $\kappa_x$, independent unit-circle coordinates $\zeta_i$ and $\Delta=e^{-K}\zeta$, the inequality is
$$
 \frac1{m^{2g}}\sum_{x\in[m]^{-1}a\cap\mathcal K}
 \mathbb E_\Delta
 \big(\sup_{\mathcal C}f-f(\kappa_x(\Delta))\big)_+
 \ll \frac1L\left(1+\frac{(K-\log m)_+}{m^2}\right)
$$
when $|f|\le1$. The sets $\mathcal K,\mathcal C$ are fixed compact subsets of the divisor complement. [The proof for the actual test](Proof-InternalTrace.md) verifies these hypotheses after a fixed rescaling. The examples below show which strengthening of each hypothesis would require a new estimate.

## 1. A large cover with one function and a continuation between the fibres

Take $A=\mathbb C/(\mathbb Z+i\mathbb Z)$ and a point divisor $E$. Choose a metric so that $b\ge0$ and the ordinary real Laplacian of $b$ off $E$ is $2\pi$. To obtain it, start with any metric. The singularity $-\log|z|$ at the point contributes $-2\pi$ times the point mass, so the smooth remainder in the distributional Laplacian has integral $2\pi$. Subtract its deviation from the constant by solving the mean-zero Poisson equation on the square torus. Division of each nonzero Fourier coefficient by $-4\pi^2|n|^2$ gives a smooth solution. This changes the metric by a smooth factor. Finally add a constant.

Use the degree $N^2$ cover $[N]$ for even $N$ with $N^2\ge\pi L$. On the preimage of $\{b<L\}$ take
$$
 \widetilde f(z)=\tfrac14\cos(2\pi\operatorname{Re}z)+\frac{b(Nz)}{2L}.
$$
It has absolute value at most $3/4$ and Laplacian at least $-\pi^2+\pi N^2/L\ge0$. Its mean on the fibre of $u$ is exactly $b(u)/(2L)$.

Fix a small disk with closure away from $E$. Use $m=1$, $a=x$ in that disk, $K=\sqrt L$, Lie charts and a fixed nearby comparison point $y$. Put $u=\kappa_x(\Delta)$. Continue the sheets to $y$ by a path in the disk followed by $N/2$ turns around the real period. A fixed period loop based at $y$ avoiding $E$ stays in $\{b<L\}$ for all large $L$. With consistent local lifts the resulting permutation is
$$
 z\longmapsto z'=z+(\widehat y-\widehat u)/N+1/2.
$$
Uniformly in $\Delta$ the individual differences satisfy
$$
 \widetilde f(z')-\widetilde f(z)
 =-\tfrac12\cos(2\pi\operatorname{Re}z)+O(1/N+1/L).
$$
The mean of their positive parts tends to $1/(2\pi)$ by a Riemann sum. The positive part of the difference of the means is $O(1/L)$. The theorem's upper bound tends to zero. Thus even pairing every sheet by a genuine continuation does not authorize moving the positive part inside the mean.

## 2. The depth coefficient can be of order $m^{-2}$ in every dimension

Take $A$ a product of $g$ elliptic curves and $h$ a nonconstant elliptic function of the first coordinate with a zero of order $d>0$ at zero. One can invert a function with its only pole at zero, which exists by Riemann–Roch. Let $E$ be the polar divisor of $h$. On the complement, $\log|h|\le b+C$ for a fixed positive $C$ since $h\sigma_E$ is a regular section. Thus
$$
 f_L=\max\big(-1,\log|h|/(L+C)\big)
$$
is plurisubharmonic on $\{b<L\}$ and has $|f_L|\le1$.

Use Lie charts, $a=0$ and a fixed good compact containing a neighbourhood of the whole subtorus with first coordinate zero. A fixed comparison point can be chosen with $|h|=1$. Of the $m^{2g}$ division points, exactly $m^{2g-2}$ have first coordinate zero. On these the perturbed value has numerator $-dK+O(1)$ inside the logarithmic expression, uniformly on the product of circles. Take $L=m^3$ and $K=L/(2d)$. The deficit at every such centre tends to $1/2$. Their contribution is at least $(1/2-o(1))/m^2$. Replacing the coefficient of $(K-\log m)_+$ by $o(m^{-2})$ fails. This also rules out a bound tending to zero at every good centre.

For the reverse sign take the comparison point at the zero and a good compact with interior disjoint from the zeros and poles. A positive fraction of the grid is in this compact and the reversed deficit tends to one there. This explains why [the sign of the subtracted row](../manuscript/trmean.tex#L329-L344) is essential.

## 3. The phases and the common function

* In dimension two use the same construction for $h(z_1-z_2)$ on the square of one elliptic curve. Set $m=1$, $x=0$ and $K=\sqrt L$. Equal phases in the two coordinates give uniform marginals, but the displacement stays on the zero locus. Its deficit is one.
* In dimension one allow a different function for each division point $x$ in a fixed compact away from the poles with nonempty interior. Use $h-h(x)$ in place of $h$. One constant $C$ still works, and a fixed comparison point $y$ near a pole satisfies $|h(y)-h(x)|\ge1$ for every such $x$. At $L=m^3$, $K=2L$, a uniform derivative bound gives $|h(x+\Delta)-h(x)|\le C'e^{-2L}$. The deficit is at least one throughout the good set while the proposed bound tends to zero.

In [the selection](../manuscript/trsync.tex#L1-L49) the power map on each separate root circle preserves Haar measure. The other data and the archimedean functional are held fixed before summing over the complete division fibre and these independent displacements. The endpoint in $\mathcal C$ can still vary with $\Delta$ because of the supremum. Subsequent conditioning costs the reciprocal of the total probability of the working event.

## 4. Two endpoint details for the implementation

The [addendum's circular mean argument](../manuscript/Addendum-Sections-covers-and-abelian-logarithms.tex#L1304-L1328) needs the secant quotient only at $r<R_0$. To include $r=R_0$ directly use
$$
 M(r)\ge M(R_0)-\frac{\log(R_0/r)}{\log 2}\big(M(2R_0)-M(R_0)\big).
$$
The product Poisson estimate at $R_0$ covers equality. For bounded upper semicontinuous data one may approximate the boundary values from above by continuous functions and use the subharmonic maximum principle, followed by bounded convergence and iteration over the variables.

The [last sentence on sheet means](../manuscript/Addendum-Sections-covers-and-abelian-logarithms.tex#L1274-L1285) retains the normalization. A bound $B$ on the mean multiplies the right hand side by $B$ by homogeneity, with the zero case immediate. In the application the [uniform volume estimate](../manuscript/trmean.tex#L280-L323) supplies this $B$ before the trace is used. The allowed cloud threshold can depend on the arithmetic scale and the replica.
