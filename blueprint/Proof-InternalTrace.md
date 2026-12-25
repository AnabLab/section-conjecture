# Why the negative term can be compared on a fixed base

[All mathematical checks](ProofChecks.md) · [Errata](../manuscript/ERRATA.md)

25 December 2026 · §22 · trmean, flagpivot, fulltracebody, trmark 437–481, trchoice 280–367

**Result.** The comparison on the sole arc test needs an upper bound on a difference of two *means*. The required trace estimate is taken on the abelian variety after averaging over both finite covers. The degree of neither cover enters the constant. At the receiver one can identify the negative rows exactly before passing to the cloud limit.

## Which full rows compare a single window?

On a common initial product $G_{\rm b}$ consider the links through the origin $O$, its image $VO$ and $VG_{\rm b}$. The first and last relative laws have the template tails. The middle law is bounded in signal units by bounds for the operator and its inverse. Splitting the threshold among the links in the directed increment inequality and integrating controls the quadratic tails uniformly. This fixes the clipping range at the desired accuracy. For a clipped segment at fraction $u$, the scalar profile $\min(ux,\xi-(1-u)x)$ has maximum $u\xi$ at $x=\xi$. A fixed mesh of joins of meets therefore approximates it to within the mesh spacing. Clip after each operation and sum the errors over the fixed tree. The output permutation identifying two equally sized operands can be included in the last gates when it acts identically on all frequencies. The last gates are isometries, and the window inequality carries a full-array error $\zeta$ to a root mean square error at most $\zeta$.

Let $P$ be the number of windows. Shift the whole second operand by $-q$. Use independent fills on the first future and the second present plus future. Their scores are $C_1,C_2-q$ when the two respective upper bounds are $C_1,C_2$. The first present receives the second present by $Q\Pi_2$ only in the positive row. Both terms have the same past. With the past zero, the first present is the desired join or the first operand alone. After killing that present, the remaining outputs equal the split bounds. One direction uses the bounds on each operand, the other uses the two independent fills with original variables zero. Thus only one present out of the two full outputs changes. The directed increment is $2P$ times the normalized difference of the two output volumes.

To see why this yields the prescribed matrices, use a fresh variable for each leaf occurrence. Without gates and shifts the equations and outputs have matrix $C\otimes1$. Its rows are independent by induction. At a join one may set one output to zero and prescribe the other. At a meet prescribe the two outputs giving the requested difference and retained output. In particular the pivots can be chosen among the original columns, separately on the two operands, before analytic evaluation.

Write $V$ for the diagonal of leaf gates, $D$ for the two fill columns, $H$ for the last gates on the output blocks, and $G_\epsilon$ for the shear of the second present into the first, with $\epsilon=1,0$. These letters are local to flagpivot. With the scores temporarily omitted, the matrix is

$$
 [G_\epsilon H(C\otimes1)V\mid HD].
$$

The fills are added **after** the shear and carry the last gates. For a common scalar pivot set $J$ left multiplication gives

$$
 V_J^{-1}(C_J^{-1}\otimes1)
 [(C\otimes1)V\mid H^{-1}G_\epsilon^{-1}HD].
$$

The unscored pivots are identity blocks, and the column scores may be restored unchanged. The two row changes have the same determinant since the shear has determinant one. Their hub corrections therefore cancel before the cloud limit. The equations agree too. If there are $q_0$ stacked blocks including the two outputs, normalized stacked volume differences carry a further factor $q_0/2$. The final coefficient is $q_0P$, independent of the size of the register and the number of markings. The volume additivity for the window takes place in the cloud limit at fixed outer data.

At $\epsilon=0$ the last block inside the brackets is exactly $D$. Thus neither $Q$ nor $H$ occurs. The internal common row for the arc test must use the same program, thresholds, arguments of the stationary seeds, fills, pivots and window indices. A common row with only the same subgroup label would not suffice.

## A bounded function on the larger open

Let $b=-\log\|\sigma_E\|$ measure depth at the divisor and $L=c_4 k^s$. On $\{b<L\}$ fixed regular functions downstairs are at most $\exp(O(1+L))$ by clearing a fixed multiple of $E$. Upstairs use the monic equations of the fixed finite cover. For a principal cover $D(d_j)$, the identity $1=\sum a_j d_j$ gives some $|d_j|\ge\exp(-O(1+L))$ at every point. In the corresponding presentation the coefficients and inverse Jacobians have the same type of upper bound. Scaling to a contraction gives radii at least $\exp(-O(1+L))$. Choose $c_4$ small afterwards. At the moving cusp use a fixed fraction of the nonzero cusp distance. Unramified higher covers split over the simply connected smaller complex charts. At fixed $k$ the regular frame coefficients on closed smaller charts contribute a finite offset $C_k$. The string permutations have norm one. Thus both gate directions satisfy

$$
\lambda\log^+\|V^{\pm1}\|\le\lambda(C_k+O(kD_*+\log(2D_*)))=O(R_*).
$$

The constant after the cloud limit is uniform even though $C_k$ need not be polynomial in $k$.

For fixed parameters form $f(x)$ as the mean of the internal normalized volumes divided by $R_*$, over **all** lifts above $x$, then all markings and windows. A repeated moving point in the two operands uses the same lift and marking. Continuation permutes the whole fibre on overlaps. Apply the plurisubharmonic volume rule on each trivialization. The pivot calculation gives full rank and holomorphic matrices there, so the means glue to a single plurisubharmonic function. All dependence on the division record has been confined to the base argument. This uses one list size and the same initial split scalar lines for all records. The equations varying with that record enter through the last transports, absent from this row.

For the lower bound project to the scored pivots. For the upper bound move the cloud legs to $(R_*,0)$. With block size $D_0$, bounded leg and block counts and $d_*=q_0D_0$, the leading movement cost is $R_*\log D_0$. The matrix formula after hub normalization subtracts $R_*\log d_*$. The remaining cost is $O(R_*)$, since $(\lambda k)^2\log D_0/R_*=O(R_*)$ from $\lambda^2\log D_0=O(\log k)$. Thus a fixed rescaling makes $|f|\le1$ on the larger open. The geometric preparation theorem is only needed on the compact good set.

## The trace bound and where the square of the division degree enters

Use Lie coordinates $A=\mathbb C^g/\Gamma$. Extend $v=\max(f-8b/L,-3)$ by $-3$ where $b\ge L$. The two definitions already agree for $b>L/2$. The curvature of $b$ away from the divisor is bounded, so $v(z)+\varepsilon\|z\|^2$ is plurisubharmonic for $\varepsilon=C/L$. On the fixed compact sets $v=f+O(1/L)$. For a periodic bounded $w$ satisfying this condition with coefficient $\delta$, apply the volume submean inequality at a maximum on a fixed large polydisk containing a fundamental domain. The nonnegative deficit integrates there to $O(\delta)$, giving $\sup w-\bar w=O(\delta)$.

Average over the full fibre of multiplication by $m$ by setting

$$
 U(z)=m^{-2g}\sum_{\lambda\in\Gamma/m\Gamma}v((z+\lambda)/m).
$$

This is periodic, has Haar mean $\bar v$, and now the quadratic coefficient is $\delta=C/(Lm^2)$. We have $\sup v-\sup U=O(1/L)$. **Set this error aside.** Only the smaller coefficient is allowed to multiply the depth.

For a lift of $a$, let $\zeta$ be uniform on the product of unit circles. The function $M(r)=\mathbb E U(a+r\zeta)+\delta g r^2$ is convex in $\log r$, by circular means on complex lines followed by averaging directions. A fixed polydisk of radius $R_0/2$ contains a maximum of $U$. At that point the product Poisson kernel from radius $R_0$ is at least $3^{-g}$ relative to uniform measure. The mean deficit at $R_0$ is therefore $O(\delta)$. The upper bound at $2R_0$ and convexity give

$$
 \sup U-\mathbb E U(a+r\zeta)\ll\delta(1+\log(R_0/r)),\qquad 0<r\le R_0.
$$

Choose $r=\min(R_0,c m e^{-K})$. The points upstairs are $x+r\zeta/m$. For $x$ in the good compact they lie in the half-radius part of the translated chart of radius $e^{-K}$ for a sufficiently small fixed $c$. Apply the product Poisson inequality again in that chart, with quadratic correction $O(1/L)$ by the bounded derivative. Discard the nonnegative deficits at the other points and restore the difference of suprema once. For any fixed compact $\mathcal C\subset A^0$ the result is

$$
m^{-2g}\sum_{x\in[m]^{-1}a\cap\mathrm{good}}\mathbb E_\Delta
 \sup_{y\in\mathcal C}\big(f(y)-f(\kappa_x(\Delta))\big)_+
 \ll L^{-1}\left(1+(K-\log m)_+/m^2\right).
$$

The supremum permits the arc point to depend on $\Delta$. The cover degree is absent because the input was already the normalized mean. The positive part is taken after that mean.

## From this estimate to the chosen law

At a fixed complex embedding, the [division record](Proof-DivisionPoints.md) gives every point of the fibre once, with $m\ge k^{\lambda_0-o(1)}$. First take the product law with the record uniform and independent of the complex data, and integrate over all the $\Delta$ circles. Insert the indicator of the working event $Q_\varpi\in\mathrm{good}$. The estimate with $K=C_{\rm err} k$ is $O(k^{-s}+k^{1-s-2\lambda_0+o(1)})$. This also holds after integrating the other data. Conditioning on the working event divides by its total probability, bounded below. Neither independence after this conditioning nor a lower bound for each conditional record probability was used. The receiver embeddings sampled subsequently do not enter $f$.

At the finite place the [continuation bijection](Proof-MarkedFibres.md) identifies the negative tensors with identical shifts and fills at each matched pair and window. Consequently $u^-_{a,p}=u^-_{b,p}$. At infinity the trace estimate controls only the positive part of $u^-_{a,\infty}-u^-_{b,\infty}$. These are exactly the two facts needed when subtracting this row in the directed comparison.
