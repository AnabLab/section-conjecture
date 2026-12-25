# Which bounds hold on every successful draw?

[All checks](ProofChecks.md) · [Row estimates](Proof-RowEstimates.md) · [Internal trace](Proof-InternalTrace.md) · [Specialization](Proof-InternalSpecialization.md)

25 December 2026 · §§20–23 · [The list requirement](../SectionConjecture/LogBound/CatalogueLevels/Raw.lean#L63-L76) · [The price at an actual receiver](../SectionConjecture/LogBound/PriceBounds/Pointwise.lean#L46-L71)

**Conclusion.** For the prescribed arithmetic programs, the size and convergence bounds can be arranged on the original success event. There is no need to discard an additional null set. This uses the explicit coefficients and separate bounds on each gate and its inverse. Neither the final mean estimate nor the vanishing cloud error by itself would suffice.

This check starts with the marked programs, their fixed overlap identities on the full fibres, and the fixed-format compiler in the manuscript. It checks the estimates needed to pay for these objects and to evaluate them. The geometric identifications with the prescribed states, the comparison of distances and the ten rank witnesses require separate arguments.

## 1. Three pitfalls

* A null modification can change a selected value. On a uniform circle the functions $0$ and $1_{\{z_0\}}$ have the same integral on every measurable set. No restriction to a prescribed successful rotation follows.
* The matrices $\operatorname{diag}(e^B,e^{-B})$ and its inverse have product $1$ for all $B$. A small bound on a product alone does not buy bounds on its factors.
* $e^{\sqrt{\log k}}=k^{o(1)}$ exceeds every fixed power of $1+\log k$. Also a nonnegative function supported at one of $n$ embeddings can be $n$ there and have mean one. The [format bound](../SectionConjecture/LogBound/PriceBounds/Size.lean#L30-L44) needs a fixed power of the logarithm, and the [arc estimate](../SectionConjecture/LogBound/PriceBounds/Pointwise.lean#L53-L61) needs a pointwise bound at the recorded restrictions.

The remainder verifies the stronger conclusions from the construction.

## 2. Normalize once

Write $u=\gamma/1600$, $l=u/2$, $\tau=l/10$ and $\delta=\lambda_0/16$ in the notation of [the arithmetic band](../SectionConjecture/LogBound/Scales/Range.lean#L23-L63). This $\delta$ measures the width of an interval of exponents. The geometric tolerance in `measured_lists` is a separate parameter. We have

$$
   l\le a\le u,\qquad 1-\delta\le s\le 1-\delta/2,\qquad
   \delta<u/32,\qquad 3\delta<\min(l/2,2\lambda_0).
$$

Use the [scored-row units](../SectionConjecture/LogBound/PriceRows/Block.lean#L22-L32) $\lambda=\mathrm{tick}(b)$ and $R=\mathrm{signal}(k,j)=2^{j/2}k\sqrt{\log k}$. At infinity put $A=1$ and at the receiver put $A=k^a$. The price uses $\beta=A\lambda$. The physical positions still use $\lambda$ at both places, by [the normalization of the register](../manuscript/trmark.tex#L68-L86).

For the moving order $D$ and scalar Taylor order $T$ require, eventually for each fixed replica,

$$
       D,T\ge1,\qquad \lambda D\le 2R/k,\qquad
       \lambda T\le G R/k^9 ,
       \qquad 1\le G\le C(1+\log k)^m .
$$

These are [the order bounds](../SectionConjecture/LogBound/PriceBounds/Orders.lean#L23-L57). Constants and the integer $m$ can depend on the fixed list depth. With [paired physical replica exponent $j+3$](Proof-ReceiverUnits.md#compute-on-the-paired-alphabet-first), the dilated physical signal is $\sqrt 8 R$. Accordingly [the moving order inequality](../manuscript/trmark.tex#L290-L299) gives $\lambda D\le 2\sqrt8\,\epsilon_k R/k$. Restrict the dyadic amplitudes used here to $\epsilon_k\le1/4$ at the start. Their reciprocals still tend to infinity arbitrarily slowly as required by [the geometric choices](../manuscript/trsync.tex#L112-L131). The fixed factor in the Taylor order is absorbed in $G$. This check matters if invoking `Orders` with the actual moving order.

For an $e_i$-th root variable let $m_i$ be its pole in **original** degrees and $I_i$ an exponent in $e_i^{-1}\mathbb Z$. The [integer mesh budget](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/NumberTheory/Transcendence/VolumeComparison/Puiseux/Growth.lean#L266-L293) records $e_i m_i$. Use the coefficient inequality

$$
 I_i\ge-m_i,\qquad
 \log^+\|C_I\|_v\le B_v+\sum_i h_{i,v}(I_i+m_i)
$$

at every embedding, with place averages weighted by local degree. For $S_i=k^s$, set $d_i=k^{1-s}$ at retained rational exponents and replace $Z_i$ by $W_i^{1/d_i}$. The new depth, order, slope and pole are $d_iS_i,d_ie_i,d_ih_{i,v},m_i/d_i$. The mesh pole, radial exponent $S_iI_i$ and slope charge are exactly unchanged. Apply this [after forming the gates and cyclic shifts](../manuscript/trchoice.tex#L157-L207). No binomial is being computed on a new denominator divisible by $p$. The $d_ie_i$-th root has the very same radius and angle as the old $e_i$-th root if one rounds the new depth and divides back. Use shared roots for shared variables. Keep time and deep errors unchanged.

## 3. A fixed logarithmic power really suffices

Put $H=1+h_b+\log k$, $H_c=k^{2\tau}H+k^{6u}$, $H_a=k^{6u}$ and $W=k^{1-l/2}$. Bars denote full place sums with multiplicities. At fixed depth one can enlarge $G$ by a constant or fixed powers of $1+\log k$. Before the change of variables the estimates needed are

$$
 \overline B \le C_{k,j}+G(DH_x+\log(2D))+G(1+T)k,\qquad x=c\ \text{or}\ a,
$$

$$
 \begin{array}{c|c|c}
 \text{axis} &\text{upper bound on }\overline h_i+1&
                      \text{lower bound on } S_i\\ \hline
 \text{common} & G H_c & k^s/G\\
 \text{arc, ordinary outside time} & G H_a & k^s/G\\
 \text{arc, ramp} & G(H_a+W) & k^s/G\\
 \text{arc, time} & G & k^a/G
 \end{array}
$$

The offset $C_{k,j}$ can depend on the packet and all its centre choices after they are given. It is independent of the late cloud index. Here is the derivation.

**Moving matrices.** The [root chart estimates](../manuscript/trradius.tex#L319-L358) charge at most $2i\log e$ in total finite loss for $\binom{r}{i}$ with $r\in e^{-1}\mathbb Z$. Away from primes dividing $e$ the binomial is integral. At infinity use radius $1/2$ and logarithmic cost $O(i+|r|)$. The negative part of $r$ costs a fixed-level offset and the positive part is at most $\max(0,r-i)+D$ for $i\le D$. A fixed multiple of $D$ in the intermediate reexpansion only changes constants. The resulting cusp pole is $O(D)+O_k(1)$.

For a common centre the fixed-cover height is $O(k^{\tau/2}(1+h_b))$ by [the equation bound](../manuscript/trperiod.tex#L648-L663) and [the finite map argument](../manuscript/trchoice.tex#L33-L60). Substitute increments of zero constant term. For total new degree $m'$ only old degrees at most $m'$ contribute. Use the fixed chart estimates and a smaller complex polydisk. This yields $O(k^\tau H)$ for the slope sum and for the coefficient of $D$ in the offset. A maximum over the bounded number of bottom lifts can be bounded by their sum. For the growing covers the slope comes from the common bottom estimate. Only the fixed-level offset uses a maximum over the full set of markings.

On the arc, the initial centre is fixed. Radial integration gives for the degree-$\lfloor k^2\rfloor$ substitution a total denominator slope bounded by a constant times

$$
 \sum_{\ell\ {\rm prime}}\ \sum_{i\le k^2}v_\ell(i)\frac{\log\ell}{i}
   =\sum_{i\le k^2}\frac{\log i}{i}
   =O((1+\log k)^2).
$$

Use [the arc expansion](../manuscript/trperiod.tex#L935-L948) with the level-independent local radii. The stationary Tate seed has a separate cusp of depth proportional to $k$. The [explicit seed estimate](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/The-p-adic-Schanuel-conjecture-December-11-2026/build/main.tex#L13294-L13310) gives $O(1+\log k)$ there at the specified places. Do not use the much smaller time depth to pay this slope.

**Digit terms.** For $n=\lfloor W\rfloor$ the common denominator $D_k$ of the extra series through degree $n$ divides a fixed multiple of $\operatorname{lcm}(1,\ldots,n)^{D_v}$. Here $D_v$ bounds the number of logarithm factors independently of $k$. At the selected prime use [division by the full constant jet](../manuscript/trperiod.tex#L886-L921) before specializing the perturbed tuple. At other primes over $p$ the divisor has unit constant. Thus $p\nmid D_k$ and $\log D_k=O(W(1+\log k))$ already by $n!\le n^n$. The inverse matrix of the fixed integral basis gives log numerator size $O(k^{\tau/2}+n+1+\log D_k)$.

Expanding [the switch and the denominator polynomial](../manuscript/pocode.tex#L92-L144) adds $O_{R_0}(1+\log D_k)$ to log size, where $R_0$ is the fixed jet order. In [the finite digit identity](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/The-p-adic-Schanuel-conjecture-December-11-2026/build/main.tex#L10585-L10599) the digit exponent for ramp multiple $i$ is bounded by a fixed constant times $i(\log(2+|a_0|)+K_0\log K_0)$ for integer input $a_0$, with $K_0=\lceil k^{4u}\rceil$. Thus the digit exponent divided by ramp degree is $O(W(1+\log k))$ since $4u,\tau/2<1-l/2$. On the [shared columns](../manuscript/pocode.tex#L148-L189) it is $O(k^{6u})$. This replaces the bare $k^{o(1)}$ in this calculation by an explicit allowed factor.

**Monomial frames.** For a term of order $r$ in the $N_0$-th root of a monomial of ramp degree $i$, the true ramp exponent is $ir/N_0$. The necessary cancellation is [S, cyclic differences](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/The-p-adic-Schanuel-conjecture-December-11-2026/build/main.tex#L9671-L9685). Its hypothesis applies to the shear products because the character extends to the additive matrix group and takes the integral polynomial shear to a polynomial modulo one of bounded degree. The [projector estimate](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/The-p-adic-Schanuel-conjecture-December-11-2026/build/main.tex#L9745-L9768) then gives weighted slope $O((1+\log N_0)/N_0)$ in the root itself. The $1/N_0$ is essential. A scalar factor $x^b$ contributes at most $(|b|/i)|\log|x|_v|$ per ramp degree, with place sum $2(|b|/i)h(x)$. Use the **same** slopes on the entire product. At finite places take the maximum. At infinity shrink once for the full product and apply Cauchy. Its fixed-level supremum contributes to $C_{k,j}$. For the Taylor coefficients use [the total degree of the product](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/The-p-adic-Schanuel-conjecture-December-11-2026/build/main.tex#L9910-L9935).

For the common gates $c=1/D_k$ is used only as a pure logarithmic centre. The additional cost $O((1+T)(1+\log D_k))$ is an offset. For the arc the high digit powers and $c$ charge the ramp slope. The powers of time in the extra monomial arguments are nonnegative, while the middle unit $1+\theta-t$ has fixed nonzero constant. [The relative expansion](../manuscript/fxgrid.tex#L129-L170) adds $O(1+\log N_0)$ to the time slope and $O((1+T)(1+\log N_0))$ to the offset. The two endpoint changes allow poles of order $O(T)$ in the coordinate transports. Together with the [shared estimates](../manuscript/fxgrid.tex#L52-L127) this gives the table above.

**Assembly.** Use the Fourier-conjugated array. A single exponent gives a [cyclic shift with its original coefficient](../manuscript/trwindow.tex#L200-L220). This avoids a spurious cost at two from estimating the Fourier matrices separately. The summed archimedean bound [`Holds.swell`](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/NumberTheory/Transcendence/VolumeComparison/Puiseux/Growth.lean#L317-L334) adds one to each slope and an offset $\sum_i-\log(1-e^{-1/e_i})=O(\sum_i(1+\log e_i))$. The finer reindexed mesh is harmless here.

For the bounded number of gate factors in the compiled expression take one budget $s_0$ dominating each required matrix **and its inverse**, and a rational scalar budget $t_0$ with zero slope and pole. If at most $r$ row blocks are stacked, $r\ge1$, [the two signs](../SectionConjecture/LogBound/FullRows/Budget.lean#L13-L29) have offset

$$
   2\overline B(t_0)+5\overline B(s_0)+2\log r
$$

and pole and slope given by five times the gate pole and the maximum of the slopes, respectively. See [the offset calculation](../SectionConjecture/LogBound/MarkedCatalogue/CommonBudget.lean#L178-L215). Increase $G$ to absorb the fixed multiplier, keeping the $G/5$ convention if using that particular hypothesis. The pre-final internal H test has the common budget with both last gates absent.

The [bounded compiler](../manuscript/trmean.tex#L37-L108) uses only boundedly many temperatures, flags, score shifts and columns at fixed accuracy. The temperatures in position units are $O(\lambda k)$ and the scores are $O(R)$. The paired register has log dimension $O(2^{j+3}(b+1)\log k)$ and the auxiliary log dimension is $o(b+1)$ for fixed $k,j$. In particular the modes are whole auxiliary registers and are never tensored once per position. Thus $\lambda^2\log\dim=O((R/k)^2)$. Also $\lambda\sum_i m_iS_i=O(\lambda k(D+T+O_k(1)))=O(R)$ eventually. These are [the size and pole tests](../SectionConjecture/LogBound/FullRows/Suite.lean#L89-L121). A common majorant is chosen before passing to either sign.

## 4. Average prices and the individual receiver

Set

$$
  q_c=k^{-1}+H_c/k^s,\quad
  q_\infty=k^{-1}+H_a/k^s+k^{-a}+W/k^s,\quad
  q_p=k^a(k^{-1}+H_a/k^s).
$$

For a global estimate use [`Accepts.reindex`](../SectionConjecture/LogBound/PriceBounds/Slopes.lean#L23-L48). If $\overline h_i+1\le GX$ and $Y\le GS_i$, multiply both $X,Y$ by $d_i$ since $d_i\overline h_i+1\le d_i(\overline h_i+1)$. Thus $(\overline h_i+1)/S_i\le G^2X/Y$ is still valid with the new data. At fixed $k,j$ wait until $\lambda C_{k,j}\le R/k$. For $q=q_c$ or $q_\infty$, $\log(2D)\le2D$, $H_x\ge1$ and $H_x/k\le q$ give $\lambda(DH_x+\log(2D))/R\le6q$. Also $\lambda(1+T)k/R\le 2G/k^8$. Together the [offset bound](../SectionConjecture/LogBound/PriceBounds/Offsets.lean#L22-L67) is at most $9G^2q$ in units of $R$. This proves the growth hypotheses of [`Common` and `ComplexArc`](../SectionConjecture/LogBound/CostedLists/Heights.lean#L59-L85), with a bounded number of axes.

The [specialized inequality](../SectionConjecture/LogBound/PriceBounds/Pointwise.lean#L49-L67) asks for more. Fix **any** recorded embedding over the specified odd prime.

1. The small nonconstant time coefficients stay within the [level-independent chart radii](../manuscript/trradius.tex#L363-L389). Scale the other variables inside the chart. With slack in the choice of small coefficients, the Gauss bound on the time disk has no index-dependent factor. The remaining level-dependent supremum goes into the offset. The dyadic root denominators are units. The shared scalar constants can have nonzero valuations, but their losses are [at most $O(k^\tau)$ per ramp degree](../manuscript/fxgrid.tex#L118-L127). The other new factors use [nonnegative powers of integral basis constants](../manuscript/pocode.tex#L338-L346). The digit base, $c$ and $1+\theta$ are units. Thus the **time slope is zero**. All other slopes plus one are $O(G(1+k^\tau))$ here before reindexing. After multiplying by $d_i\le k^\delta$ they are still $\le GH_a$ with an enlarged constant since $\tau+\delta<6u$. This proves the actual bound at the new depth. A bound on the slope ratio alone would have been weaker.
2. The hypothesis on the pointwise offset omits the global $G(1+T)k$ term. Use $D'=2R/(\lambda k)$ as the upper bound on the moving order **in that numerical estimate**. It satisfies the same cutoff, dominates $D$, and $(1+T)k/D'\le G/k^7$. Absorb this into $G D'H_a$ by a fixed enlargement for late $k$, since $G$ grows at most polylogarithmically. No matrix or order of actual evaluation has changed.
3. The time depth is $T_*=-\log|\theta|_p>c_*=S_t/A$. At the other axes choose the [rounded boundary depths](../SectionConjecture/LogBound/RowMean/Depth.lean#L20-L29) within relative error $1/(2k)$. The actual errors can be deeper, including zero, since their pole allowances are exactly zero by [`Inside`](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/NumberTheory/Transcendence/VolumeComparison/Puiseux/Growth.lean#L184-L189). In original degrees $m_t=O(T)$ including the fixed program multiplier, so
   $$
      \frac{\beta}{R}(T_*-c_*)m_t=O(G k^{a-9}).
   $$
   The coarser $m_t\le kT$ used by `specialized` still gives $O(G k^{a-8})$. The aggregate pole bound by itself would only give $O(1)$.

For example the extra term in [the per-copy estimate of S](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/The-p-adic-Schanuel-conjecture-December-11-2026/build/main.tex#L6485-L6513) is $-(\beta/r)(T_*-c_*)I_t$ in tensor power $r$. The lower bound $I_t\ge-rm_t$ gives exactly step 3. A deeper value at a pole-free axis only improves the upper bound. Outside the radial cutoff a fixed positive fraction of the decay remains. The same argument bounds each inverse gate with its own pole allowance. Thus the pointwise price is a fixed format factor times $9G^2 q_p$ for late $k$. Register this [constant upper error](../SectionConjecture/LogBound/SignedSamples/Lead.lean#L77-L107) and use the [individual cap at the actual target](../SectionConjecture/LogBound/SignedSamples/Cap.lean#L27-L37). The choice of receiver units comes later. This constant comparison incurs no inverse probability of hitting a receiver restriction.

## 5. Pointwise observations and integrated witnesses

For a matched row take the event

$$
 A\left(\frac{\lambda B_v}{R}
       +\sum_i\frac{h_{i,v}+\mathbf1_{v\mid\infty}}{S_i}\right)<\frac14 .
$$

The single event covers the complete list of windows and markings at that label. Use [the original nonnegative cost](../SectionConjecture/LogBound/RowMean/Event.lean#L23-L33), equal to one outside the event, and inside equal to $Z$ times the absolute error in the mean, in signal units. [`RowMean.controlled`](../SectionConjecture/LogBound/RowMean/Good.lean#L28-L89) bounds the exception mass by $4A\delta_{\rm row}$ and prices the matched error. The [archimedean](../SectionConjecture/LogBound/PriceRows/Infinity.lean#L49-L63) and [receiver](../SectionConjecture/LogBound/PriceRows/Receiver.lean#L55-L72) rows use precisely this cost. On [success](../SectionConjecture/LogBound/MarkedCatalogue/Display.lean#L63-L80) every cost is strictly below one.

Using the dominating budget of §3 gives $\beta B_v/R<1/4$ and $Ah_{i,v}/S_i<1/4$ for **each constituent and its inverse**. For $S_i/(2A)\le W_i\le 3S_i/(2A)$, summation at infinity or the maximum bound at the receiver gives

$$
  \beta\log^+\|V^{\pm1}\|_v
       \le \beta\left(B_v+\sum_i W_i m_i\right)
       \le R(1/4+3N/2)
$$

when $\lambda\sum_i S_i m_i\le NR$. See [the frozen bound](../SectionConjecture/LogBound/FullRows/ReadingGates.lean#L249-L268) and [the archimedean operator bound](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/NumberTheory/Transcendence/VolumeComparison/ArithmeticTests/ValidEvaluation.lean#L97-L118). To avoid circular choices, take this pole bound first for the uncompiled gates. With that fixed bound choose clipping, finite meshes and the compiler. The larger size bound on the full rows does not change the first calculation. At the specialized receiver use the [interior estimate](../SectionConjecture/LogBound/FullRows/ReadingGates.lean#L185-L200) and the surplus of §4.

**Internal trace.** For the H comparison take as active the complex working event with its intended ground restriction and the safe events of both the positive arc and common internal complex comparisons. These are measurable conditions on finite restrictions of the embedding and the label. At active points define the common vector by the actual common internal `ArchTest.values`, the arc vector by the actual pre-final program at the arc. Off the set use zero vectors. For the query using this realization, success implies activity and gives the [pointwise common identity](../SectionConjecture/LogBound/SignedSamples/See.lean#L138-L153) by construction. For multiple realizations the table must read the matching program at the actual embedding.

For the **price proof** hold fixed all the outer coordinates, including the private angles. Keep the label and the $g$ displacement angles inside [the slice](../SectionConjecture/LogBound/ScoredTrace/Witness.lean#L62-L73). The actual map is [the perturbation by $\xi_A(\Delta)$](../manuscript/trperiod.tex#L981-L998). Its integer windings give the indicated translation of the chosen lift of the label in [`Aligned`](../SectionConjecture/LogBound/ScoredTrace/Charts.lean#L31-L42). The lift precedes the angles. The arc endpoint may vary with them but stays in a fixed compact. The scores, initial lines, seeds and the negative instruction after removal of the final transformations must be common to the labels. This uses the full atlas from [the internal trace check](Proof-InternalTrace.md).

On the larger open, the [complex norm bound](../manuscript/trmark.tex#L437-L483) is
$\lambda(C_k+O(kD+\log(2D)))=O(R)$ uniformly over markings at late clouds. With §3 this gives [`Control`](../SectionConjecture/LogBound/Scored/Control.lean#L33-L44) with a fixed $E$, and [the bound $3E+E^3$](../SectionConjecture/LogBound/ScoredTrace/Family.lean#L25-L52) for each sheet. For measurability choose a countable covering by local trivializations and the first chart containing the argument. A different ordering gives the same mean by the overlap permutations. Use finite truncations and a countable dense set in the coefficient field's completion, as in [S, measurability of the readings](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/The-p-adic-Schanuel-conjecture-December-11-2026/build/main.tex#L6791-L6812), then take the limit. For a generic receiver this uses a countable supremum. No maximizing element of a noncompact unit sphere is needed.

Take the positive part of the difference **after** taking the two full means. The restriction to safe events, even label-dependent ones, can only decrease the nonnegative function being integrated. The bound in [`TraceRows`](../SectionConjecture/LogBound/TraceRows/Fixed.lean#L39-L65) is therefore still available. The integral argument needs its identification only almost everywhere. The earlier assignment of values at every successful draw is what supplies the stronger pointwise requirement. It leaves the initial [empty exception](../SectionConjecture/LogBound/RowExtension/Start.lean#L62-L69) unchanged.

## 6. One family across clouds

For a receiver comparison integrate out all other conditional receiver laws first. For the trace integrate out all receivers. These kernels have mass one for each label. The cost of the working event is bounded by the fixed box constant. Only a matched receiver comparison pays the additional [conditional inverse probability](../SectionConjecture/LogBound/ReceiverCost/Parameters.lean#L31-L72). Use the full joint embedding and functional law. Before the fixed format and window fees, the bounds are as follows, up to logarithmic or indicated small exponent losses.

| Comparison | Bound |
|---|---|
| Common at either place, including the matched internal | $k^{h(\epsilon+\lambda_0)+a+o(1)}q_c/\rho$ |
| Arc at infinity | $q_\infty$ |
| Specialized positive receiver | $q_p$ |
| Internal subtraction | $k^{-s}+k^{1-s-2\lambda_0+o(1)}$ |

The [exponent calculation](Proof-RowEstimates.md#which-probability-losses-occur) uses $H/\rho\le k^\alpha$ once. With the conservative fee $Z\ll (k/k^s)^2$, the exponent is at most

$$
           3\delta-\min(l/2,2\lambda_0)+o(1)<0 .
$$

See [the original window allowance](../manuscript/trchoice.tex#L300-L316) and [the uniform estimate](../SectionConjecture/LogBound/RowCost/Uniform.lean#L54-L101). This bound pays for all combinations at a fixed list depth. Delay each larger finite list until its constants, cardinality and logarithmic powers are absorbed.

Finally fix a packet and replica. Choose $C_{k,j}$ by maxima over the finitely many offsets, including all its labels, lifts, markings and prescriptions. Take the maximum of the finitely many required cloud cutoffs. The coefficients of the terms *growing* with the cloud were bounded uniformly before this step. On each sufficiently late available mesh use these programs and the readings already defined. Empty program and table indices are possible where no readings are needed, including an initial segment. For exact scores [use the retained square meshes](Proof-ReceiverUnits.md#two-distinct-square-conditions) and choose each shared score once. The proof at all late available meshes implies both frequent assertions of [`Raw`](../SectionConjecture/LogBound/CatalogueLevels/Raw.lean#L65-L86) on any increasing subsequence admitting a program at each index. [The order of limits](../manuscript/trsync.tex#L68-L90) is a supremum over replicas of cloud upper limits. It does not require one common cloud cutoff before varying the replica.

This proves the price implication for a prescribed family meeting the geometric and finite-presentation hypotheses. It does not allow the replacement of a charged program after a successful phase has been chosen.
