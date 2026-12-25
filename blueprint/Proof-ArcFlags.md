# How does one arc supply the two centres and the flags?

[All mathematical checks](ProofChecks.md) · [Errata](../manuscript/ERRATA.md)

25 December 2026 · §§13–14 and §20.1 · trperiod 766–1333, relativepaths, trmark 7–186, fxgrid

**Result.** The finite alphabet construction supplies the whole constant jet required for division. The matching at the distinguished place is exact after inserting the error variables. The comparison at infinity uses stability of the two ambient flags before any restriction. For the generated flag the important extension of [M] is from the generic point to all the lifts of one torsion point. This follows by checking the finite calculation in the proof of [M] on an open set.

## Why the jet has length $2R-1$

Keep the choices of §§10–12, including the fixed local field, the map $l$, the marked torsion point $T$ and the scale of dyadic division. Write $b=2R-1$, $\mathcal O=\mathcal O_{F_{\mathfrak p}}$. Choose $\theta$ as in §13 with principal ideal supported at $\mathfrak p$. In $\mathcal A=\mathcal O[\epsilon]/(\epsilon^b)$ set $T_0=\theta+\epsilon$. Then

$$
\mathcal A/(T_0)=\mathcal O/(\theta^b),\qquad
T_0^{-1}=\sum_{j=0}^{b-1}(-\epsilon)^j\theta^{-1-j}
\quad\text{over the fraction field}.
$$

Consequently a constant is divisible in $\mathcal A$ by $T_0$ exactly when it is divisible in $\mathcal O$ by $\theta^b$. It is the last coefficient of the inverse that imposes this condition. The argument uses Lemma arc a second time with its length parameter replaced by $b$. A jet of length $R$ would not justify division by the stated power.

Use the scaled étale parameter of trperiod 780–802. The implicit equations after scaling solve recursively over the integers, since the matrix on the new unknowns at zero is the identity. Pulling back the invariant differentials and integrating on the radial segment introduces a denominator $i$ in total degree $i>0$. A fixed factor $p^{c_1}$ on the input absorbs these losses at every place over $p$, since $i c_1-v_p(i)$ grows at least linearly for large $c_1$. Enlarge the initial multiple $M_0$ only after these choices. On a sufficiently small formal group multiplication by a power of two is an isometry at this odd prime. The divisibility condition on $q_Q/(A_1 p^{c_1})$ therefore holds uniformly for the small divisions in question.

Divide once by $T_0$. Subtract a representative from $\mathcal O_F$ of the residue modulo $T_0$, divide again, and iterate. The recursion stays in $\mathcal A$. Since $T_0^b$ lies in the maximal ideal of $\mathcal O$ times $\mathcal A$, the remainders multiplied by $T_0^n$ tend to zero. This proves

$$
q_Q(t)=A_1p^{c_1}t\sum_{j\ge0}d_jt^j,\qquad
q_Q(\theta+\epsilon)=q_Q\pmod{\epsilon^b}.
$$

Substitution in the convergent group and logarithm series preserves the equality. The alphabet is finite over a fixed number field, so one complex disk works for all choices of digits. This arc uses the actual small division and is independent of the record $\varpi$ at a given scale.

## Coefficients and receiver error

Clear the constant factors identically at both centres. Let $D_v$ bound the number of logarithm factors in a monomial, uniformly in the division parameter. For $\ell\ne p$ the product of at most $D_v$ denominators of degrees at most $i$ costs at most $D_v\lfloor\log_\ell\max(1,i)\rfloor$ in valuation. In particular the degree where a denominator first appears matters. For $f\in I_D$ divide $f(X(t))$ by $(t-\theta)^b$.

* Away from $\mathfrak p$ the inverse denominator has integral coefficients.
* At $\mathfrak p$, integral division gives a remainder of degree less than $b$. One can divide modulo a uniformizer by $t^b$ and lift successively. Substitution $t=\theta+\epsilon$ identifies the remainder uniquely, since translation is an invertible triangular change on polynomials of degree less than $b$. The remainder is $f(X_Q)=0$ by the full constant jet and the equations. The quotient is integral in every degree.
* At infinity take the complex disk smaller than all $|\sigma\theta|$. Cauchy's estimate gives $\log^+|\sigma a_i|=O(D_{\rm div}^{C_1}+i)$ for the coefficients. No analytic vanishing at the conjugates of $\theta$ is used.

After truncation at $N=\lfloor k^2\rfloor$, the sum of finite-place slopes is bounded by a constant times $\sum_{j\le N}(\log j)/j=O((1+\log k)^2)$. This follows by charging a factor $j$ only from degree $j$ onward, expanding $\log j$ by prime factors. For descent to rational coefficients use one integral basis and its fixed inverse embedding matrix. The polynomial with prescribed constant jets at the conjugates of a fixed algebraic scalar exists by the Chinese remainder theorem and is rational by uniqueness and Galois invariance.

At $t_*=\theta$ the tail is bounded by $|\theta|_{\mathfrak p}^{N+1}$. The [division-point comparison](Proof-DivisionPoints.md) supplies the estimate $\exp(-k^{1+c})$ up to fixed losses for the candidate before truncation. Small dyadic division, the relift by a unit and the chosen coordinate changes have uniform local Lipschitz bounds. For $0<c''<\min(c,1)$ the actual differences can therefore be used as the errors with norm at most $\exp(-k^{1+c''})$ eventually. Recover $Q$ by the same étale inverse. After this step both evaluations use exactly

$$
T+l\big(Q_\varpi+\xi_A(\Delta)\big).
$$

The differences in the chosen division roots remain the prescribed offsets by uniqueness of small division and the vector kernel. The scalar jet ring has independent $y'$ slots. The displacement $\Delta$ is used in their evaluation and never differentiated as another jet variable.

At infinity the unperturbed arc centre is at $|t|=\exp(-c_* k^a)$. The omitted tail is at most $\exp(-\Omega(k^{2+a}))$ after reducing the constant in the exponent. The displacement and errors are $O(\exp(-C_{\rm err}k))$. Multiplication by $\exp(o(k))$ from the scalar derivatives still beats both flag tolerances in trperiod 1190–1207 when $C_{\rm err}$ is large. Apply stability at this point. Angles of the displaced subspaces after intersection could behave quite differently.

## From relative rows to a fixed spread

The path pairing in trperiod 1037–1080 and relativepaths identifies the tuple of rows $c_\mu$ with the coefficients in $v$ of

$$
P\big(\Omega^{-1}(\log_{B'}Y'-v)\big).
$$

It is the pairing with the symmetric power of the de Rham vector $(1,-v)$. In particular the variable of the row is $P$. No algebraicity assertion about the numerical logarithm in a fixed Betti basis is required. The same calculation with period matrix $2\pi\mathrm i\,\mathrm{id}$ supplies the torus rows. The derivative rows are algebraic by the connection. At step $i-R$, the map from $D_\mu$ onto jets of order less than $i$ is onto for $i\le R$. In centred coordinates the leading linear map is the invertible logarithmic differential, so its associated graded maps are invertible in degrees below $i$. These separate blocks give constant joint rank. Differentiating the vanishing conditions through order $i-1$ leaves the conditions through $i-2$ on a covariant derivative. This proves transversality including the two endpoint steps.

The compatible presentation uses the relative pair, the torus pair pulled back by the étale chart, sums, symmetric powers and twists ([M] 3354–3390, 4399–4443). Apply generation over the generic base. There is a further point to check before specializing at torsion. The limit argument in [M] 4828–4904 works near a generic point. Its proof computes finitely many minors, leading Laurent coefficients, pivots and inverses for the lattices and flag maps. In a horizontal trivialization in the deformation variable the coefficients used in this finite calculation are algebraic on the base, by successive differentiation with the connection. Remove poles and zeros of the nonzero leading coefficients. Coefficients that vanish identically at the generic point stay zero. The same elimination now has the same orders and specializes to the same residual maps everywhere on this open. Equality with the prescribed flag extends on a common open by algebraicity. Include the induced ranks for the kernel and the finitely many cuts used below, étaleness along the zero section and disjointness of the punctures.

After making the cover finite étale, delete the image of every failure set downstairs. This keeps a nonempty open by finiteness and the dimension of the excluded loci. Choose $T$ there as in the [marked fibre check](Proof-MarkedFibres.md). Later shrinks retaining all its lifts can be made principal on an affine neighbourhood. On compact subcharts near the lifts the finitely many nonzero leading coefficients have positive lower bounds. The holomorphic germs have a common smaller radius by compactness and local existence along the zero section. This supplies uniform Laurent power bounds for matrices and inverses. The argument concerns the fixed finite diagram. The growing level covers are obtained from its local systems by reduction over the same open. Their analytic radii are a separate issue treated in the marked fibre check.

## The diagonal and the omitted dimension

Use the same grid and rounding throughout. During transport all flags in the repeated-flag rule are identical. Switch to the active and dormant flags at the endpoint. With $w=2\eta$ the length formula is

$$
2\sum_j(J_{\rm band}-m_j)+2\eta h(F_1)+2(1-\eta)h(F_2).
$$

The two coefficient spaces have the same underlying lattice, roots and twist. At degree $j$ their markers are $m_0+j$ and $m_0+200j$. On the active flag lift each $P$ by its unique matching Taylor polynomials through order $R-1$, complete by the centred monomials, then attach the same coefficients in the second copy. Completing by the second copy alone splits the diagonal. The fixed-degree Taylor change and inverse are bounded before marker changes and polynomial afterwards. On the dormant flag use the graph **from the second copy into the first**. Its blocks after rescaling are $O(k^{-199j})$, so the graph operation and its inverse stay bounded. Strictness on the weight-graded pieces supplies triangular frames including the constant line, normalized by their leading weights. These give the two separate frame bounds required for equality of lengths.

On $P=0$ the active index falls from $R+j$ to $j$ and the dormant index is unchanged. On the quotient every active index is $R$, while the untwisted dormant sum is $W_d/2$ by Hodge symmetry. Thus for $q=\dim P$ and $L=2(J_{\rm band}-m_0)+2R$,

$$
|O_D|=|D_S|-2\eta R\dim D,\quad
|J|=qL-\eta W_d,\quad |M_2|=|O_D|+|J|.
$$

For $P(0)=0$ in the torsion splitting the omitted line is hit by the constant, has input weight zero and has untwisted Hodge index in $[0,d]$. Its contribution is at most $L+2(1-\eta)d$. This lower bound on the remaining length uses only the induced assignment.

**Optional uniform index for formalization.** The text allows any digit representatives. Choose $\theta^b$ for the zero class. Since $\dim A>0$, the initial digit vector is nonzero, uniformly bounded away from zero under all embeddings by finiteness. For small nonzero complex $t$ the linear term dominates the uniformly bounded tail. Then $Q(t)\ne0$ and some invariant holomorphic differential pairs nontrivially with $\log_A Q(t)$ by local invertibility. In the transported torsion splitting this is the constant coefficient of the corresponding Hodge-one row. Its $d$-th power hits the omitted line in index $d$. Higher indices vanish. This gives one index for every good arc slot even when the local target is zero. The displayed bound in the paper holds without making this choice.
