# Why the norms are divisible in the group, including torsion

[All mathematical checks](ProofChecks.md) · [Errata](../manuscript/ERRATA.md)

25 December 2026 · Part I, Theorem 2.1 · intnorms.tex on 9a3613d1

**Verdict.** The argument works with the stated quantifiers. There are two different mechanisms. A large different gives divisibility in the group of points. Bounded differents force the possible contributions modulo a fixed power of $p$ into the specified torsion packet. Neither mechanism requires a uniform bound on the ramification degree. The bounded-different subsequence by itself does not assert convergence to torsion without a condition on the unramified degree.

## Inputs and target

Take odd $p$, unramified local $k$, good reduction of the based curve $X$ of genus at least two, $A=J_X$, $M$ prime to $p$, and $C_n$ the pullback of multiplication by $Mp^n$ via the Abel embedding. Fix $b$ and a based morphism $f:C_b\to B$ with $B$ potentially good of $p$-rank zero. We need one $n_0$ for each $m$, valid for **all** extensions and all points above $n_0$. The proposed subgroup is the $\mathbb Z_p$-span $H_b$ of the orbit traces of $f(t)$ at prime-to-$p$ torsion coordinates at level $b$. There are $M^{2g}\#\mathcal T$ such points with $\mathcal T$ the torsion packet on $X$. Prime-to-$p$ division by $p$ is unique, and multiplication by $M$ has $M^{2g}$ geometric preimages on that torsion group.

## Large different, lines 74–231

Write $v(p)=1$. Enlarge to a fixed field $E$ giving good reduction. Reduction has order prime to $p$ over each finite residue extension, so multiplication by its order moves a point into the formal group. The dual special fibre also has $p$-rank zero. Its $p$-kernel is a connected finite group scheme killed by some power $F^D$ of relative Frobenius, $D\ge2$, by nilpotence of the augmentation ideal. Factoring through multiplication by $p$, dualizing, then using $V^DF^D=[p^D]$ gives a factorization of $[p^{D-1}]$ through $F^D$. The cancellation uses that a homomorphism from an abelian variety into a finite group scheme is zero. Iteration gives the asserted factorization through $F^{rD}$.

For the logarithm $\ell=\sum c_I X^I$ radial integration gives $v(c_I)\ge-v_p(|I|)$. Define $t$ to be the minimum exponent of $p$ in the positive entries of $I$. Choose $r=1+\lfloor t/D\rfloor$. A lift of the special-fibre expression for $[p^{r(D-1)}]$ uses only powers of $X_i^{p^{rD}}$, so its composite with $\ell$ has zero coefficient at $I$. The formal group difference of the true and lifted series has coefficients in the maximal ideal. Its logarithm has coefficient valuations bounded below by $\inf_{j\ge1}(j/e_E-v_p(j))$. Therefore
$$
 v(c_I)\ge -(1-1/D)t-O_{E,D}(1).
$$
The constants do not count monomials, coordinates or conjugates.

For $L/E$ and a formal parameter tuple $w$, take $w'=w^{I/p^t}$. The polynomial $\prod_\tau(1-\tau(w')T)$ has all nonconstant coefficients in the maximal ideal of $E$. Its negative logarithm at degree $p^t$ gives $v(\operatorname{Tr} w^I)\ge t-O_E(1)$. The inverse different gives the additional bound $\partial(L/E)-1/e_E$. Thus each traced logarithm term has valuation at least
$$
 \max(t,\partial)-(1-1/D)t-O(1)\ \ge\ \partial/D-O(1).
$$

Here the formal variable is essential. Let $S(T)$ be the formal **group sum** of $T\tau(w)$ over all embeddings. Its degree $j$ coefficient has valuation at least $j/e_L$, hence it converges at 1. The preceding bound holds coefficientwise in $\ell(S(T))$. If the lower bound is $s\ge1$, induction on degree shows the same bound on $S$. Its linear contribution at each degree is the unknown coefficient, and every nonlinear contribution of order $i$ has valuation at least $is-v_p(i)\ge s$ using earlier coefficients. Evaluation at 1 gives a point in the small formal ball. Taking only the logarithm at 1 would have lost torsion information.

For $L/k$ arbitrary, group embeddings into $G_E$-orbits. Each orbit has different over $E$ at least $\partial(L/k)-\partial(E/k)$ by transitivity. Multiply by the product of the reduction orders for these orbits. All summands now lie in the same ball, so the sum does too. In $B(k)$ a sufficiently small ball is logarithmically isomorphic to a lattice. Depth $m+C$ gives actual divisibility there. The prime-to-$p$ multiplier is invertible on completion. There is no division by $[E:k]$.

## Jets, lines 233–311

The square-zero kernel of $W_2(R)\to R$ has scalar action by $p$-th powers, also for nonperfect $R$. Hence the first jet space of the curve is a torsor for $F^*T_{X_0^{(p)}}$ of degree $-p(2g-2)$. A section would give a Frobenius lift mod $p^2$ by $r\mapsto r^p+p\widetilde{\delta r}$. Its differential divided by $p$ sends a separating parameter's differential to $s^{p-1}ds+du$. Cartier makes this nonzero, contradicting the degree inequality from $p(2g-2)$ to $2g-2$.

The pullback remains nontrivial under any finite map of smooth complete connected curves. Factor first on the target side by iterated relative Frobenius of twists, leaving a separable map. This order matters for the genus bound. The cokernel of $\mathcal O\to F_*\mathcal O$ injects by differentiation into $F_*\Omega^1$. After tensoring by the negative line bundle its global sections vanish since the new degree is at most $-p^2(2g-2)+(2g-2)<0$. Thus Frobenius pullback on $H^1$ is injective, with increasing slack on iteration. A section after the separable map would be unique on the Galois closure by negativity, hence descend rationally. A pole downstairs remains a pole after pullback in a local trivialization, so it descends regularly. A complete curve in the torsor would either be vertical in an affine line or supply precisely such a section. Both are impossible.

Multiplication by $p$ on the first jets of $A$ kills the vector kernel and therefore factors through the projective special fibre. Its image is proper. Intersection with the closed first jets of the curve is finite, possibly nonreduced. The single nilpotence bound for this **scheme** is the needed conclusion.

## Bounded different, lines 313–451

Let $e$ be the variable ramification degree and $P$ the Eisenstein polynomial over the unramified subring. For $G(\varpi)=0,\ G'\in p^n R[[t]]$, divide by powers of $P$ through $j_0=a+N$. The degree-below-$e$ remainder $H_0$ vanishes. At step $j$, the divided derivative costs $v_p(j)$, since $jG^{[j]}=(G')^{[j-1]}$. Earlier terms are already bounded, and dividing by $P'(\varpi)^j$ costs at most $jH$ for different bounded by $H$. In $H_j(\varpi)$ the valuations of the nonzero summands are distinct modulo 1, so passing to all coefficients loses less than one. For fixed $j_0$ these losses are independent of $e$. The final power lies in $(p^a,t^{Ne})$ since $P\in(p,t^e)$.

Lift $u_n$ to $U(t)$ over the unramified power series ring and put $V=[Mp^n]U$. The derivative condition holds on each equation of the Abel curve by the invariant differential formula. With $a=2$, both Witt coordinates of the equation vanish modulo $t^{Ne}$. In fact $\sigma(G)-G^p$ has coefficients divisible by $p^2$ below that degree, where $\sigma(t)=t^p$. Division by $p$ thus still gives zero on reduction. Apply the finite scheme bound to the jet of $V$, and pull back by the finite special-fibre morphism $[Mp^r]$ for **fixed** $r$. A nilpotence exponent $c_r$ forces order at least $Ne/c_r$ for every deviation from the residue point. Choose $N>c_r$ first. At $t=\varpi$ this gives congruence mod $p$ for $U_r=[p^{n-r}]U$. For precision $l+1$ take $r=b+l$, then multiply by $p^l$. The residue choices are finite at that $r$, and any two unramified lifts of one residue agree mod $p$. A diagonal subsequence gives the required completed unramified limit.

If $v_p([L_0:k])\le H'$, the orders of Frobenius modulo $p^j$ on the special fibre's étale Tate module have form $d p^{h_j}$ with fixed prime-to-$p$ part $d$. A point fixed by the residue-degree power is fixed by the power $dp^{H'}$, by taking the gcd of the two exponents. This bounds the $p$-part by a single finite group. After killing it, repeated multiplication by $p$ contracts the formal difference from the unramified prime-to-$p$ lift. All limiting points therefore belong to $\mathcal T_b$.

## Uniformity and the reverse inclusion, lines 453–525

A violating sequence modulo $p^m$ must have bounded differents. Choose a small Galois-stable open subgroup of $B(\mathbf C_p)$ whose $k$-points map into $p^m$ of the completion. By convergence the images in its quotient eventually equal one element $y$ of finite order and finite orbit, using any late term and compactness over its finite field. If $v_p([L:k])$ is unbounded take a subsequence tending to infinity. Each trace is the orbit sum with multiplicity $[L:k]/\#\mathcal O_y$. This kills its $p$-part eventually. Otherwise the limit is a packet point $t$, defined over each sufficiently late $L$ by uniqueness of its unramified torsion lift. The trace is congruent to $[L:k(t)]\operatorname{Tr}_{k(t)/k} f(t)$. Both cases contradict violation.

Rational divisor classes can be represented by divisors because of the rational base point. The traces hence control the completed Jacobian images by continuity. $H_b$ is closed as a finite sum of compact $\mathbb Z_p$-spans. For the reverse inclusion lift each packet point uniquely through the prime-to-$p$ torsion at every higher level. Its field stays unchanged. The orbit sums of these points minus the same degree at the base point give one compatible family of divisors per generator. This proves both norm equalities and stabilization modulo each fixed $p^m$.
