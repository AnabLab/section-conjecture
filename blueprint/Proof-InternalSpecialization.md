# Which two negative rows agree at the receiver?

[All mathematical checks](ProofChecks.md) · [Full marking fibres](Proof-MarkedFibres.md) · [Complex mean](Proof-InternalTrace.md) · [Price estimates](Proof-RowEstimates.md)

25 December 2026 · §§20–23 · trmark 126–150, trmean 197–274, trchoice 43–88, 166–190 and 322–348

**Conclusion.** Use the common internal test for the negative receiver entry of $H$. The arc calculation gives its actual value after specialization, up to a permutation of the full list. The common test supplies the supremum. The two facts require different proofs. Copying the entire positive arc test into the common internal test would also copy an unaffordable depth in the estimates below.

## 1. The identity in the paper

Fix a request, an embedding giving its record, a cloud index, an order of the operands and a directed threshold. Write $z$ for the remaining shared variables, including the displacement $\Delta$. At the selected place the two base arguments are
$$
 x_b=Q_\varpi+\xi_A(\Delta),\qquad
 x_a=Q_a(t,\mathbf e)+\xi_A(\Delta).
$$
The choice of the small division and the deep errors gives $Q_a(t_*,\mathbf e_*)=Q_\varpi$ exactly. See [the arc calculation](Proof-ArcFlags.md). This choice precedes variation in $\Delta$. Consequently the two maps of the displacement disk agree, including their germs. In an implementation by series one can specialize the time and errors on the subring where evaluation converges. Substitution of nonzero constants into an unrestricted formal series ring would need a separate justification.

Over the split neighbourhood, match all lifts and then all vertex frames by continuation, using the same cusp root. On each component the lift is determined by its base map and its value at the centre. This gives a bijection $\rho$ on the full marking lists which can depend on the embedding. The assignment is constant as the remaining coordinates vary within the chosen charts. Extend it by the identity on the window index. Use the same matched frame in **every** occurrence of the moving point in a row.

In the negative row the last gates and the present permutation are absent. Expressing a shear in the matched frame gives the same matrix. Any prescribed cyclic choices use identical coordinates. The stationary seeds, reference instructions, pivot positions, projections, fills, shifts and rounding are common. Thus for every admissible shared tuple,
$$
 T^-_{a,i}(t_*,\mathbf e_*,z)=T^-_{b,\rho(i)}(z)
$$
in the matched coordinates. Apply the same price at the two entries and take the uniform mean over all lifts, markings and windows. This gives $u^-_{a,p}=u^-_{b,p}$. The argument also works in the reversed order with its own directed strike. It uses no equivariance of an arbitrary rule choosing representatives of a quotient.

## 2. What is maximized

The identity above holds throughout the *shared* parameter domain with the two specializations held fixed. For example, on a circle $|t|_p=r>|\theta|_p$ the function $t-\theta$ has constant norm $r$, although its value at $t=\theta$ is zero. Even the full rank row $(1,c(t-\theta))$ has max norm $1$ at $\theta$ and $|c|_p r>1$ on that circle if $|c|_p>1/r$. This example tests the logical inference from a slice to a whole circle. It makes no claim about the value of a particular volume functional.

[Five.tests and Five.Reads](../SectionConjecture/LogBound/SignedSamples/Five.lean) register the positive cap, positive complex test, trace loss, common internal complex test and common internal receiver test. There is exactly one negative receiver test. For that common row use the following two identities at the same hub address.

* The value in [Match.Reads](../SectionConjecture/LogBound/SignedSamples/Pair.lean) comes from [FrostTest.values](../SectionConjecture/LogBound/PriceRows/Receiver.lean). By [values_eq](../SectionConjecture/LogBound/ReceiverRows/Frost.lean) this is the limit of the best values at the hub.
* The actual entry is the limit for that row at the lowered tuple of selected units. Apply [compiled_minus_eq_marked](../SectionConjecture/LogBound/FullRows/CompiledMarked.lean) with the common frozen gate evaluations, exact scores and the actual port order. For the arc entry first apply the identity of §1. Use [throughPoint_lower](../SectionConjecture/LogBound/FullRows/HubRoot.lean) on the shared axes.

These are the two fields of [Signed.Matched](../SectionConjecture/LogBound/Signed/Hub.lean). The common unit selection makes the difference tend to zero along the cloud. Equality of the best and actual values at each cloud index is unnecessary. A second supremum varying $t$ and $\mathbf e$ independently would have no justification from §1.

## 3. Why the budgets must be computed separately

The positive arc calculation includes the two additional transports. Their ramp slope can be charged at $k^{1-a_-/2+o(1)}$ in trchoice 73–88. The time depth is $S_t=c_* k^a$ and remains so through trchoice 166–170. Simply replacing the last two matrices by identities leaves the old numerical budget in [blockBudget](../SectionConjecture/LogBound/FullRows/Suite.lean).

There is a test for this error even if the assigned slope $v$ in time is zero. [Growth.axes](../SectionConjecture/LogBound/PriceBounds/Caps.lean) requires [Accepts](../SectionConjecture/LogBound/PriceBounds/Slopes.lean). Its witnesses have $Y>0$, $v+1\le GX$, $Y\le GS_t$ and $X/Y\le q$. For positive depths this implies
$$
 \frac{v+1}{S_t}\le G^2 q .
$$
Here $G$ is at most polylogarithmic by [Size](../SectionConjecture/LogBound/PriceBounds/Size.lean). With the [common rate](../SectionConjecture/LogBound/CostedLists/Heights.lean), the expression in parentheses in the common bound of trchoice 258–263, the right hand side is $o(k^{-a})$. Indeed the conditioning factor there is at least one up to a fixed constant and $1-\alpha>100a_+$ by trchoice 175–176. Even the term $1/S_t$ is too large. The extra $1$ comes from convolution.

The common internal row depends on $Q_\varpi$ directly. Omit the arc time and error axes there. A fixed coefficient such as $\theta$ remains a coefficient. If an implementation uses an enlarged set of axes for typing, unused axes need independent admissible depths and a fresh cost calculation. Share the unstruck programs, scores, finite instructions, windows and identified leaf evaluations. Keep the analytic parameters and bounds for the common and arc calculations separate.

## 4. What is compared at infinity

Evaluate the arc negative row from the **arc** positive instructions with the last operations removed. Use the common negative row at the common point. The trace witness controls the positive part of the difference of the two *means*. It does not supply entrywise equality between those two complex calculations.

[Same](../SectionConjecture/LogBound/SignedSamples/Numbering.lean) divides the first list by its first argument and the second by its second argument. At a successful observation [Loss.Reads](../SectionConjecture/LogBound/SignedSamples/Loss.lean) requires activity and identifies the source minus and internal lists, in that order, with the arc and common readings after normalization. Match.Reads identifies the latter internal list with the common complex test. The almost-everywhere assertion in [Aligned](../SectionConjecture/LogBound/ScoredTrace/Charts.lean) pays for the integrated estimate. Supply the displayed list identifications on the actual retained observations as well.

Finally write $A=u^+_{a,p}$, $B=u^+_{a,\infty}$, $C=u^-_{a,\infty}$, $D=u^-_{b,\infty}$, $F=u^-_{b,p}$. Substitution from §1 gives
$$
 (A-F)-(B-C)
 = (A-E^+)+(E^+-B)+(C-D)+(D-F).
$$
Upper bound the first and third summands by their positive parts and the other two by their absolute values. This is precisely the direction needed in trchoice. The [positive receiver entry](../SectionConjecture/LogBound/SignedSamples/Lead.lean) is a cap. No positive receiver matching is invoked for $H$.

The remaining Lean construction must provide the actual disks, convergent specializations, continuation on the full fibres, and common scoring and placement data for the compiled programs. The row identities named above have hypotheses about these data.

## 5. Reversing the directed test

Read trmean 8–17, 67–88 and 135–180 together with flagpivot 43–109. The two directed increments in the squared distance compare the **same two objects** in opposite orders. The independent variable $q$ in both integrals runs from zero to infinity. Reversing an order exchanges the arguments of $F_{XY}(q)$ and keeps $q$ nonnegative.

For one order write the transfer as $Q$ from the second present to the first. The construction in trmean 78–88 identifies the remaining registers independently of frequency after padding. Write $U$ for the resulting extension to the whole belt, so $U\Pi_2=\Pi_1 U$ and similarly for the future projections. This extension is a hypothesis of the calculation. An arbitrary permutation chosen separately on each window would not provide it.

In forward order use last gates $(L_1,U L_2)$ and the identity transfer. In reverse order the original transfer is $Q^{-1}$. Use $(U L_2,L_1)$ with identity transfer. To verify both replacements, write $G_\epsilon(Q)$ for the triangular matrix of flagpivot 60–65, omitting its identity block on equations. In the appropriate ordered coordinates the two identities are
$$
 \begin{aligned}
 G_\epsilon(1)\operatorname{diag}(1,U)
   &=\operatorname{diag}(1,U)G_\epsilon(Q),\\
 G_\epsilon(1)\operatorname{diag}(U,1)
   &=\operatorname{diag}(U,1)G_\epsilon(Q^{-1}).
 \end{aligned}
$$
The first upper-right entry is $\epsilon\Pi_1 U=\epsilon Q\Pi_2$. The second is $\epsilon\Pi_1=\epsilon U Q^{-1}\Pi_1$. For either order write $B$ for the diagonal change, including the identity on equations. In the reduced matrix the fill block is $H^{-1}G_\epsilon(Q)^{-1}H D$ with the transfer appropriate to the order. Replacing $H$ by $BH$ and $G_\epsilon(Q)$ by $B G_\epsilon(Q)B^{-1}$ leaves that block exactly unchanged. The other block has already lost both matrices by pivot reduction. Thus the verification covers both signs and both fills without requiring invariance of the price under a free permutation of ports.

In the comparison with a fixed reference (trmean 23–34, 78–88), the moving object carries $D_e J_e b_{e,\gamma}$. The reference is repeated on all frequencies with the same auxiliary sizes. Its last gate can be the identity before the output identification, hence just a permutation after it. The reference templates still enter the leaf actions. In particular, for the positive $H$ test, attach the two arc steps to the moving object only. When it becomes the second argument those steps move with it. Requiring two arc transports, one on each operand, would ask for an extra identity on the reference that the argument never uses. For the negative test the last gates disappear on both objects.

For [lastGate_trans](../SectionConjecture/LogBound/FullRows/LastGateReindex.lean), compose **both** the placement and the final permutation with $U$. This puts $U$ on the left of the whole last gate. Modifying only the rightmost permutation need not give this order of multiplication.

Let $u,v$ be the unstruck programs, $C_1,C_2$ their upper bounds, $r$ the divisor at the given place and $q$ the normalized mesh point. Use the following data in [marked](../SectionConjecture/LogBound/FullRows/Marked.lean) and [canonicalScore](../SectionConjecture/LogBound/FullRows/ColumnScores.lean).

| Datum | Forward | Reverse |
|---|---|---|
| Terms in order | $u,v$ | $v,u$ |
| Adjusted last gates | $L_1,U L_2$ | $U L_2,L_1$ |
| Upper bounds | $C_1,C_2$ | $C_2,C_1$ |
| Term with all leaf scores decreased by $rq$ | $v$ | $u$ |
| Scores of the two fill columns | $C_1,C_2-rq$ | $C_2,C_1-rq$ |
| Projections on the fills | future, present plus future | future, present plus future |

The first fill always occupies the future of the current first operand. The second fills the present and future of the current second operand. Recompute the compiled matrices in that order and keep the same pivots on both signs of that order. The pivot rows split by operand. Their counts add, so swapping the two summands preserves the multiplier $\#\mathrm{Rows}\cdot P$.

This is the operation of [flipFinite and Local.backward](../SectionConjecture/LogBound/Reverse/Finite.lean) and [flipComplex and Arch.backward](../SectionConjecture/LogBound/Reverse/Complex.lean). The bank, leaf actions, sampled entry and window stay fixed. The original transfer is inverted in the general definitions. After absorption this inverts the identity. [Reverse.inverse](../SectionConjecture/LogBound/Reverse/Programs.lean) uses the two positive scale factors at the two places and *weight_swap*. The two [lookups](../SectionConjecture/LogBound/OperandTests/Phase.lean) share one mesh and one choice of receiver units. Each order requires its own pair of signed observations. No identity equates the forward and reverse prices.

## 6. From the actual units to the generic phase

There are two distinct ways to use §1. One evaluates the matched rows at the selected units. The other compares their values at the [generic phase](../SectionConjecture/LogBound/PriceRows/Receiver.lean) of the shared variables. Here is a proof of the second assertion. It explains exactly where the full disk identity is used.

Fix the successful receiver embedding, the time and error roots and the continuation bijection of §1. Fix any allowed rounded radii for which both evaluations converge, an injective list of phase slots, positive winding numbers $d_j$ and the same column scalars in matched order. With the actual roots in $\mathbb C_p$, let $x_j$ be the base of a shared root coordinate, of its prescribed norm. For arbitrary units $z_j$ the common arguments are $x_j z_j^{d_j}$. For the arc write $I$ for its coordinates and $I_0$ for those fixed by the specialization. Put $a_i$ equal to the chosen root on $I_0$ and to $x_{\ell(i)}$ on the remaining coordinates, where $\ell$ identifies the shared axes. Thus the arc argument is $a_i$ on $I_0$ and $a_i z_{\ell(i)}^{d_{\ell(i)}}$ elsewhere. This uses the same root conventions on both sides. A fixed coordinate may be zero only where there is no pole.

Consider one entry of the weighted matrix, using [Matched.entry](../SectionConjecture/LogBound/Matched/Expansion.lean) for the synchronized columns. Write its unweighted Laurent series as $F$, the coefficient embedding as $\sigma$ and its column scalar as $w$. Use the original index $n\in\mathbb Z^I$ even after evaluation of the fixed arguments. Its expansion is
$$
 \sum_n c_n z^{m(n)},\qquad
 c_n=w\,\sigma(F_n)\prod_{i\in I}a_i^{n_i},\qquad
 m(n)_j=d_j\sum_{\substack{i\notin I_0\\\ell(i)=j}}n_i.
$$
The exponent formula follows by multiplying the unit factors in a single term. All indices remain separate, including those with equal exponents after substitution. If a shared coordinate instead uses the $s_i$-th power of a common root, take the corresponding power in $a_i$ and replace $n_i$ by $s_i n_i$ in the inner sum. The common expansion uses the identity map and no fixed coordinates.

Apply *Matched.ringlet* to the **common** slots. This gives a single sequence of unit tuples $z(b)$ representing their generic phases. Both expansions use those same tuples, even though their series indices may have different types. By §1 the two resulting sequences of matrix entries are identical for every $b$. By the first clause of [GaussNorm.flow](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/NumberTheory/Transcendence/VolumeComparison/GaussNorm/LiftedSum.lean#L173), each lifted sum represents its sequence in the relation of the local ultralimit. This applies with $c_n,m(n)$ above. The term formula upstairs is the same because [glaze](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/NumberTheory/Transcendence/VolumeComparison/Tint.lean#L44) is a ring homomorphism preserving norms. In particular the fixed roots upstairs are the images of the actual roots. For the common calculation this is precisely the first conclusion of *Matched.attained*.

By [LocalUltralimit.unique](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/NumberTheory/Transcendence/PeriodBounds/OperatorBounds/ResidueField.lean#L74) the lifted entries agree. Thus the matrices give equal [ice values](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/NumberTheory/Transcendence/VolumeComparison/Volume/FinitePlaces.lean#L34) for every local price at this embedding, by applying the same function to equal matrices in the matched layout. The fees therefore agree at every height before taking the infimum. Time and errors remain fixed. Equality for just one selected unit tuple would not prove the assertion.

To cover every permitted rounding, check strict convergence throughout the allowed depth intervals. For example, [rounded_bounds](../SectionConjecture/LogBound/FullRows/ReadingGates.lean) gives a lower bound $S_j/(2A)$ at weight $A$. It suffices for each slope to be strictly below that bound on the shared axes, with the prescribed root orders. The fixed arguments need their own convergence check, as in §3. These checks belong to the construction of the two budgets.

## 7. Which data can be fixed before rounding the shared radii?

**Order in the manuscript.** In [trchoice 166–224 and 274–277](../manuscript/trchoice.tex) the root orders on the shared list are common. One rounds the depths in the value group and then works on the resulting circles. If the variable has been rewritten as a $d$-th root, dividing the rounded depth by $d$ gives the depth in the original variable. The root radius is unchanged, since $\exp(-W/(d e))=\exp(-(W/d)/e)$. Use the original units below. Keep the selected embedding, continuation bijection, time and error corrections fixed while varying the shared phases. For each permitted rounding use its own tuple of depths in the pointwise bound.

**Why a single tuple of depths for every rounding can fail.** Write $S_j$ for a prescribed depth, $A>0$ for the weight and $e_j$ for the root order. The [rounding condition](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/NumberTheory/Transcendence/VolumeComparison/Volume/Depth.lean#L23-L25) in [FrostTest](../SectionConjecture/LogBound/PriceRows/Receiver.lean) is
$$
 |W_j-S_j/A|\le (S_j/A)/(2k).
$$
Let $\ell$ carry the shared arc axes to the corresponding common test axes with equal orders and prescribed depths. Suppose the arc budget has $m_j>0$ at such an axis. The [Inside condition](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/NumberTheory/Transcendence/VolumeComparison/Puiseux/Growth.lean#L184-L189) requires the **exact** norm $\exp(-W_j/e_j)$ there. For the common test $g$, [swirl_norm](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/NumberTheory/Transcendence/VolumeComparison/TensorSeries/ColdLimit.lean#L47-L51) and the exact radius of its base point give the argument norm $\exp(-W^g_{\ell(j)}/e_j)$. Thus $W_j=W^g_{\ell(j)}$ is forced.

Starting with any such test, retain the same slots, winds and scored scalars. For $S_j>0$ and $k\ge2$ the interval contains two distinct rational multiples of $\log p$. Replace the depth on the common axis by each in turn and choose the corresponding [depthPoint](../SectionConjecture/LogBound/PriceRows/Frost.lean) there. The two choices still satisfy every field of the receiver test. For example, if $S_j/A=\log p$ one can take $\log p$ and $(1-1/(4k))\log p$. Their norms differ. Hence fixing $W$ and requiring *Inside* for every receiver test would be too strong whenever the shared pole is positive. A positive assigned pole suffices for the obstruction, even if evaluation happens to cancel it.

**Two valid formulations.**

1. Use the actual common receiver test, for example *FrostTest.ofScores*. On the shared axes fix $W_j=W^g_{\ell(j)}$ once. Quantify over unit changes of the chosen roots, which preserve norm. The same argument applies to tests with exactly those depths.
2. To cover all allowed roundings, retain the bijection and fixed roots from §6. For each $g$ define $W(g)_j=W^g_{\ell(j)}$ on the shared axes. On the fixed axes use the original specialized depths, independent of $g$. In particular the time power must equal the embedded $\theta$, and the error powers must equal the [actual corrections](Proof-Bands.md#12-which-division-point-determines-the-arc). Merely naming the powers of some existentially chosen tuple imposes neither identity.

In the second formulation the common *rounded* field proves the non-time inequality of [ArcDepth](../SectionConjecture/LogBound/RowMean/Depth.lean) on the shared axes by substitution. The same norm computation proves *Inside* there, including the equality for every positive pole. On the fixed axes check the time depth separately and the non-time inequalities for the errors. Each error axis has assigned pole zero, so the root norm need only be at most the assigned radius. This includes the case of zero correction. At time use the actual depth, with equality of the radius when the pole is positive.

The surplus $(W(g)_t-S_t/A)m_t/e_t$ is independent of $g$. Consequently the [pointwise cap](../SectionConjecture/LogBound/SignedSamples/Cap.lean) can remain fixed while the shared depths vary. Its other hypotheses, including the slope and pole estimates, must still be checked. Neither formulation permits changing the matched circle on one side alone or choosing a new marking bijection for each shared phase.
