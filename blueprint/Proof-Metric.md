# How the five readings give a contradiction

[All mathematical checks](ProofChecks.md) · [Errata](../manuscript/ERRATA.md)

25 December 2026 · §§15–17 · pometric, poread, trrank 422–527, trlist 1–64, errata A-2 and A-4

**Scope.** This proves the numerical implication of the five comparisons for the groups as presented, conditional on the comparisons and the [rank table](Proof-RankTable.md). It specifies which weights must be shared. The existence of the simultaneous two-place calculation is a separate input.

## The metric inequality has no centring hypothesis on the receiver

For descending flags $F,E$ append zeros and start each at the whole group $A$. Write $C_{ij}=F_i\cap E_j$ and $B_{ij}=C_{i+1,j}+C_{i,j+1}$. Restriction of characters of $C_{ij}$ to $B_{ij}$ is onto. Choose a set section. Subtracting the lift of the restricted character gives a coordinate on the dual of $C_{ij}/B_{ij}$. Working downwards, the rectangle $a\ge i,b\ge j$ recovers the entire character on $C_{ij}$. Its two smaller rectangles specify compatible characters on the two summands of $B_{ij}$, and the remaining coordinate supplies the difference. The product of the orders

$$
\frac{\# C_{ij}\,\# C_{i+1,j+1}}{\# C_{i+1,j}\,\# C_{i,j+1}}
$$

telescopes to $\# A$. Thus all these coordinates are independent as a set. No splitting as groups is required. The coordinates with $a+b\ge l$ describe exactly the restriction to $\sum_{i+j=l} C_{ij}$. Changes of the coordinates adapted to the same flag are triangular, controlled by the hotter coordinates.

Use the full apartment formula of [S] 4745–4770 for distances **between** two lists of tops. The central template is $c$. In this common flat the two lists $2ti,2tj$ average to $t(i+j)$, proving that the midpoint is $r_{F\star E}(t)$. The product formulas here concern templates. Additional identical passive factors preserve the flat isometrically. At the finite place this works in the cloud limit. At infinity the nested reading in the original law also uses the change of law in pometric 173–216. With $m'$ cyclic coordinates each subtraction has at most one original borrow per coordinate, so the two subtraction statistics determine each other up to at most $2^{m'}$ choices. Both conditional entropies are at most $m'\log 2$. At fixed format and fixed enlarged time interval, $m'$ is bounded, hence the resulting error tends to zero.

Set $f_z(y)=d(z,y)^2-d(c,y)^2$ and $b_z(F;t)=-f_z(r_F(t))/(2t)$. The CAT(0) quadratic correction is exact for $c$ on the flat and has the required inequality for $z$. Thus $f_z$ is convex there. For speed $a$ and distance $d_t$ from $z$, substitution of $d_v\le d_t+(v-t)a$ gives

$$
b_z(F;v)-b_z(F;t)\ge \frac{v-t}{2tv}(d_t-ta)^2,\qquad v>t>0 .
$$

Midpoint convexity with the negative sign first gives $b_z(F\star E;t)\ge b_z(F;2t)+b_z(E;2t)$, then monotonicity lowers the two times to $t$. All three applications below need the input rays only up to $2t$.

## Check the parentheses on the raw groups

Use the groups of poread 63–114. Write $\iota U=(U,0)$ in this calculation. The zero in this expression is literal. Positive groups named by conditions in the presentation include its whole kernel. Put $S=PICXN$, $U^+=PIC$, $U_j=(2^{l_j}P)I$, $U_{s_0}=I$. The condition defining $D_j$ is on $p'(0)$ at precision $l_{j+1}$. No $C$ is free in $U_j,D_j$.

For a single $Y$, level $l$ of $Y\star F$ is $F_l+(Y\cap F_{l-1})$. Apply this operation in the following order, writing $s$ for the shear.

1. $H\star F$ has entries $(S,B),(U^+,CXO),s(D_0,C),\iota D_1,\ldots,\iota D_{s_0-1}$. At the first level the free second slot supplies $f(N)$, separating the pair $N=-X$. At the second, $H\cap F_1$ is already in $F_2$. At the third intersect with $F_2$ and add $\iota U_1$. Later levels use $(G\cap U_j)+U_{j+1}=D_j$. Indeed the constant coefficient divisible by $2^{l_{j+1}}$ can be removed in $U_{j+1}$. The terminal $I$ is already in the intersection.
2. Combining with $E=(A,0)$ gives $A_*,(S,CXO),(U^+,C),\iota D_0,\ldots,\iota D_{s_0-1}$. To separate the first graph use $f(C)\subset U^+$. Its intersection with $E$ has second coordinate zero.
3. Combine with $\Lambda=s(0,B)$. Adding this graph to $(S,CXO)$ frees the full output, giving $(\mathrm{top},B)$. Its next two intersections are $s(0,CX)$ and $s(0,C)$. All intersections with $\iota D_j$ vanish. The list is now $V$, with one trailing literal zero to omit. For $s_0=1$ the lists starting at index 1 are empty. There is no shift in the earlier levels.

In particular top may be strictly smaller than $A$. Combining the complementary $E,\Lambda$ first would lose the second level. We obtain

$$
b_z(H;t)+b_z(F;t)+b_z(E;t)+b_z(\Lambda;t)\le b_z(V;t).
$$

This is affine in the squared distances, so it holds with the same finite mean on every term. No decomposition of $z$ or addition of squared distances on arbitrary products was used.

## Why the comparison directions are right

On geometric objects at infinity let $M_x(F)=\sum_{j>0}m_x(F_j)$. Then

$$
 b_x(F;t)\le M_x(F)\le b_x(F;t)+d(x,c)^2/(2t).
$$

For the right inequality combine the nested single-subgroup readings at large time. Their limits are the restriction lengths by [S] 5801–5822. Apply the squared-distance inequality at the fraction $t/T$ and send $T$ to infinity. For the left inequality grade successively as in [A] 8120–8202 and [M] 2084–2109. The template is already graded. Contraction can only increase $b$. On the piece dual to $F_j/F_{j+1}$ the linear term is $j(m_x(F_j)-m_x(F_{j+1}))$, and the remaining term is nonpositive, including at index zero. The graded geometric factors are centred, so the sum telescopes. This part uses the geometric hypotheses, unlike the receiver inequality.

Fix one request $\nu$. Use one receiver law for all five terms **in arc coordinates**, where the slot identity uses $p'(0)$. The family at the finite place may depend on $\nu$. Under the nominated change $V$ there reads $V_\nu$ at the common centre, and $\Lambda,E,F$ read their common counterparts. The arc $H$ needs only an upper bound on distance. No preservation of $H$ by the final arc transport is required.

The four upper bounds on distances give lower bounds on the four $b$'s, and the lower bound on the $V$ distance gives an upper bound on its $b$. Here the $c$-terms agree by the template formula. If the geometric distances are at most $D+C_s t$, a distance tolerance $\rho\le1$ costs at most $(D+C_s+1)\rho$ per entry for $t\ge1$, by expanding the square or using $(d-\rho)_+^2\ge d^2-2d\rho$. Four applications of the right geometric inequality cost at most $4D^2/(2t)$. The $V_\nu$ side uses the left one. The required ray lengths are bounded by $2(s_0+3)t$, within the recentering interval chosen for that time. The cap $D$ and the speed bound are fixed before sending $t$ to infinity. First take the large-scale limit for fixed time and accuracy, then make the comparison error small and the time large.

## Cancellation and the last exponent

At infinity remove the shear by the copied-sublist argument. Let $m=m_{\mathrm b}^A$, and use the other subscripts as in trrank. The terms $m(A)$ from $E$ and $m_{\mathrm b}^B(B)$ from $\Lambda$ cancel the first level of $V_\nu$. The copy of the latter from $F$ cancels the $B$ term on the second level, because both full scalar flags have the same counts. Cancel one $U^+$. The inequality is

$$
\begin{aligned}
m(U^+)-m(D_{0,\nu})+\sum_{0<j<s_0}(m(U_j)-m(D_{j,\nu}))
\le{}&m(\mathrm{top})+m_{\mathrm b}^B(CX)+m_{\mathrm b}^B(C)\\
 &-m_{\mathrm a}^A(G)-m_{\mathrm a}^B(CN)-m_{\mathrm b}^B(CXO)+\epsilon .
\end{aligned}
$$

On the right the uncharged lengths give $2L+e_d$ and the net rank at every step is $0+(x_i+i-1)+1-(x_i-1)-i-0=1$. Subtract $m(U^+)-m(U_0)\ge L$ on the left. Thus for each request the sum of losses over all intervals is at most $L+e_d-2\eta R+\epsilon$.

Sum over the same common family with the same weights. For subgroups in $U_j$, supermodularity and monotonicity imply that the sum of losses dominates the loss to the intersection. In the falling-factorial basis, evaluation at the points $\nu\ge0$, $|\nu|\le d$, ordered by total degree, is triangular with diagonal $\nu!=\prod_a\nu_a!$. The basis change is integral unimodular. At each interval divide the polynomial coefficients by $2^{l_j}$ and work modulo $2^{l_{j+1}-l_j}$. Smith form bounds the extra kernel over $U_{j+1}$ by $2^{v_2(\prod_\nu\nu!)}$, independent of $k$. Its normalized length vanishes by the hot bound. Use the preimage identity, then telescope, obtaining

$$
qL-\eta W_d-2\eta C_{\rm jet}R^h
\le m(PI)-m(I)\le q(L+e_d-2\eta R+\epsilon).
$$

The first bound uses $\sum_{i\le R}i^{h-1}\le R^h$. There are $q=\binom{h+d}h$ requests. Adding the slack variable $d-|\nu|$ gives a symmetric composition of $d$ into $h+1$ parts, so $W_d/q=hd/(h+1)$. Consequently

$$
2\eta R\le\eta hd/(h+1)+2(1-\eta)d+2C_{\rm jet}\eta R^h/q+\epsilon.
$$

For $d=\lfloor R^{h/(h+1)}\rfloor$, both $d$ and $R^h/q$ are $O_h(R^{h/(h+1)})$. The lower bound $\eta\ge\eta_*>0$ is fixed independently of $R,d$ by trperiod 1174–1184. Divide by $R$ and take $R$ large. All determinant and interval constants were used with these orders fixed before the large-scale limit. This proves the contradiction under the comparison hypotheses. Replacing $V_\nu$ by a request-independent $V$ at infinity would defeat the intersection argument. This is the role of erratum A-4.
