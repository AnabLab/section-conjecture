# Which gates and mode registers occur in the five comparisons?

[All mathematical checks](ProofChecks.md) · [Scalar junction](Proof-ScalarJunction.md) · [Directed rows](Proof-InternalSpecialization.md) · [Errata](../manuscript/ERRATA.md)

25 December 2026 · §§17–18, 21–23 and Appendix B

**Conclusion.** A forward reading has one moving operand and one reference. On the moving operand of the arc reading, the two final Taylor steps act on the same labels and on successive fresh mode registers. Within each step the two scalar lists share one mode register. These rules follow from different parts of the argument. Confusing the two lists with the two steps would change the matrix.

## 1. The operands

Use the main comparison of trrank 427–448 and trlist 1–39. The alternative in trchoice 454–473 changes which comparison uses the trace argument. The following table is for the main comparison only. Write $b_e$ for the reset to the nominated marking, $J_e$ for the ordered scalar operations through the end of the shared ramp and $D_{\rm a}$ for the two additional steps. The subscripts $\rm a$ and $\rm b$ denote the arc and common calculations. The table gives the **positive** row in forward order before the output identification.

| Reading at the arc receiver | Family used in the arithmetic comparison | Last gate on the moving object | Reference repeated at all frequencies |
|---|---|---|---|
| $H$ | Arc | $D_{\rm a}J_{\rm a} b_{\rm a}$ | $H$ |
| $\Lambda$ | Common | $J_{\rm b} b_{\rm b}$ | $\Lambda$ |
| $E$ | Common | $J_{\rm b} b_{\rm b}$ | $E$ |
| $F$ | Common | $J_{\rm b} b_{\rm b}$ | $F$ |
| $V$ | Common | $J_{\rm b} b_{\rm b}$ | $V_\nu$ |

For the last four rows, transport of a distance to the common family at the receiver is a separate equality in the cloud limit. On the common side the reference in the last line depends on the request. In each line trmean 23–31 prescribes a repeated product of templates on the reference side. Keep the converting permutation in the identification of the presents and include the same passive factors as in trcal 153–169. This permits the reference last gate to be the identity before the identification. The template preparations still act on the reference leaves. Each negative row loses both last gates by flagpivot 55–65 and 100–109. For $H$ the comparison between the two **internal** rows is the [specialization and trace calculation](Proof-InternalSpecialization.md).

Here is the additional condition behind use of the identity transfer. After the padding in trmean 68–88 choose an identification $U_0$ of the two equally sized output registers, repeated independently of frequency. In the belt coordinates the matrix is $U=1_{\rm belt}\otimes U_0$. Every past, present or future projection has the form $P\otimes1$. Thus
$$
 (P\otimes1)U=P\otimes U_0=U(P\otimes1)
$$
with identities in the corresponding output spaces. The same $U$ works on every window. This proves the intertwining hypothesis of the [two conjugation identities](Proof-InternalSpecialization.md#5-reversing-the-directed-test). After absorption, the last gates are $(L_e,U)$ in forward order and $(U,L_e)$ in reverse, expressed in the common coordinates. This includes the identity factors on the belt. Strike the current second operand in either order.

The statement that $U$ is a permutation alone would be insufficient. On a belt of length two with a singleton output, swapping the two positions takes the first position out of its present window. Even preservation of the window sets does not give replication if a different output permutation is used at each position. The hypotheses on **both** last gates in [compiled_plus_eq_marked](../SectionConjecture/LogBound/FullRows/CompiledMarked.lean) ask for replicated matrices in the same plain wire coordinates. The frequency dependent sampled operator belongs in the point gate.

For an explicit test take window $i_0$ among $P$ windows of width $m_*$ and fix the very same plain wire identification $r$ as for its leaves. In those coordinates, for each last gate require
$$
 (r^*L)_{(i,x),(j,y)}=\mathbf 1_{i=j} T_{x,y}
 \qquad (0\le i,j<Pm_*),
$$
where $r^*L$ is simultaneous relabelling of rows and columns, and $T$ is the gate on the indicated output register. The identity passes through convergent entrywise evaluation. For the present use the range of the port map of $i_0$ in the first factor. For the future use the range of the seat map of $i_0$ minus that of its port map. Take the product with the entire second factor and push both sets through $r$, as in [WindowFills](../SectionConjecture/LogBound/FullRows/WindowFills.lean). This verifies the projection equations in the same coordinates as the replicated gates. Merely requiring some multiplicity $n$ with $L$ conjugate by a permutation to $1_n\otimes T$ loses this condition. Every $L$ passes with $n=1$ and $T=L$, including the position swap above. Even the correct multiplicity needs the identification with these actual belt coordinates.

## 2. What is shared by the two codes?

Use pocode 92–106, 160–175 and 222–242. Fix the same coefficient lattice, dyadic level, generator, stationary coordinates, output translations and label action. Keep both scalar lists and both outputs inside it. Along the $w_0$ line, the first active code contains the changes on the $N$ inputs. Retain those entries in the second code and add the changes on $I_f$. The original stationary terms still enter the ordinary operations.

Let $A$ and $A'$ be the active supports of these two codes, in the sense of [the definition of active support](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/NumberTheory/Transcendence/PadicSchanuel/Polylogarithm/PolynomialFlags.lean#L234-L250). An exponent belongs if it has positive moving degree and occurs in at least one output and input entry. Each old witness on $N$ is retained, because the new entries are on distinct input slots. Hence $A\subseteq A'$. Use $B'=A'\setminus A$ to enumerate $A'$ by $A\sqcup B'$. This argument does not require distinct exponent vectors for the contributions on $I_f$ and $N$.

An exponent already in $A$ can acquire further effects in the second step. Use the second code's full sheet action there. In each step combine **all** contributions to one exponent and sheet before projecting, as in pocode 379–415. In particular the projector for two simultaneous label permutations $g_1,g_2$ of orders dividing $n$ is
$$
 \frac1n\sum_{r=0}^{n-1}\zeta^{-jr}g_1^r\otimes g_2^r .
$$
The common exponent $r$ preserves the graph when the changes intertwine its defining map. Independent powers can fail even for the diagonal of a group with a nontrivial automorphism. This is where the single mode register for the two lists **in one step** matters. Use the subgroup conditions of erratum A-2 when applying the graph argument.

## 3. How the two steps occupy one scalar register

Use pocode 237–242, pojunction 119–132, trwindow 337–351 and [S] 9268–9282, 10109–10114. The Taylor comparison uses a mode register at the origin at both ends. Apply it twice, carrying the first mode register passively through the second step. At infinity the joins at the endpoints are in the ambient geometric flags, before imposing subgroup conditions. The [vanishing of the new jets](Proof-ScalarJunction.md#a-collision-of-two-endpoints) gives the required intermediate state. Tensoring with the other origin and acting by the later isometry preserve the first error. Thus the two errors add by the triangle inequality. The single-frame composition identity of [S] 9258–9262 does not establish this assertion across a change of code.

A different situation occurs when the endpoints of **one** pure logarithm step are too close for its two analytic holes. In pojunction 161–164 and [S] 9509–9513 the separated intermediate point is a factorization of the same step at infinity. Both factors use the very same mode slot, frame and intermediate lift. Indeed $(U_cU_b^{-1})(U_bU_a^{-1})=U_cU_a^{-1}$ on that slot. This analytical device contributes no extra arithmetic step. It does not apply to a change of code.

Let $L$ be the set of joint labels. Write $D,E$ for the two mode counts, allowing the same numerical cutoff. In this paragraph $E$ is unrelated to a marker offset. In the port order of [arcGateUnit](../SectionConjecture/LogBound/ArcGates/Final.lean), let $A_1$ act on $L\times [D]$ and $A_2$ on $L\times [E]$, where $[d]=\{0,\ldots,d-1\}$. Use the steps
$$
 2\longrightarrow 1+\theta-t\longrightarrow 1
$$
with a single chosen marked middle root, and with the start supplied by the last ordinary step. Let $R'$ collect the other passive slots. Take **one** identification of $L\times[E]\times[D]\times R'$ with the scalar register. Precompose it with the maps
$$
 \begin{aligned}
 ((\ell,d),(e,r))&\longmapsto(\ell,e,d,r),\\
 ((\ell,e),(d,r))&\longmapsto(\ell,e,d,r).
 \end{aligned}
$$
These place $A_1\otimes 1$ and $A_2\otimes 1$, respectively. For the two terminal steps the earlier ordinary modes are passive. One can put them in $R'$ or include them in $L$ with the identity action on them, as in [Run](../SectionConjecture/LogBound/TorusCovariance/Run.lean). Include each just once.

To verify the composite, drop the identity on $R'$ and order the indices as $(e,d,\ell)$. With row index $(e',d',\ell')$ and column index $(e,d,\ell)$, the entry of the second matrix times the first is
$$
 \sum_{x\in L}
    (A_2)_{(\ell',e'),(x,e)}
    (A_1)_{(x,d'),(\ell,d)} .
$$
Indeed the intermediate $E$ index must be $e$ and the intermediate $D$ index must be $d'$. Only the intermediate label is summed out. Thus the product is exactly
$$
 T_2(1_E\otimes T_1),\qquad
 T_2{}_{(e',d',\ell'),(e,d,x)}
       =\mathbf 1_{d'=d}(A_2)_{(\ell',e'),(x,e)}
$$
where $T_1$ is $A_1$ in mode-first order. This is one copy of each mode register with a **shared** label. Giving the two steps unrelated label copies would remove the intermediate-label contraction. Reusing a single mode slot would instead contract that slot and change the port count from $ED|L|$ to $D|L|$ when $E=D$.

[Stored arc gates](../SectionConjecture/LogBound/ArcGates/Monomials.lean) supplies separate estimates on the two small operators under the stated coefficient and slope bounds. Use the identity extensions and the two indicated reindexings, then [multiply the stored operators](../SectionConjecture/LogBound/FullRows/Combine.lean) in the indicated order with the merged budget. The two small-operator bounds alone impose no compatibility on their placements.

There are two elementary checks on this description. First, for root order $N$, require $c_2^N=2$ and $\rho^N=1+\theta$. These are extra hypotheses of *twoCentre_pow* and *midCentre_pow*. A nonzero constant suffices to define a centre unit but leaves its endpoint undetermined. Second, take $s:(L\times[E])\times[D]\to(L\times[D])\times[E]$ given by $s((\ell,e),d)=((\ell,d),e)$. If $s_*$ denotes simultaneous reindexing, the matrix to place once, with the other passive factors, is
$$
 s_*(A_2\otimes 1_D)(A_1\otimes 1_E).
$$
Its row and column relabelling to $(e,d,\ell)$ gives exactly the preceding formula. This determines the placement. It leaves the identification of the two sheet actions and the common translation action with those of the actual marked code to be proved. The second step must extend the first code on the same labels, including the stationary coordinates used in the marking.

## 4. Reaching the actual receiver identity

To identify $T_2$ with the action used by the receiver theorem, [extend the label action](../SectionConjecture/LogBound/TorusCovariance/Parallel.lean) by $g\mapsto 1_D\otimes g$. Every finite Fourier projector extends by the same formula, by distributing $1_D\otimes(-)$ through each sum and power. Consequently both [endpoint frames and their inverses](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/NumberTheory/Transcendence/PadicSchanuel/FourierFrames/FrameConstruction.lean#L71-L101) have the factor $\mathbf 1_{d'=d}$ in every series coefficient. Truncated multiplication preserves it, and the scalar jet translation leaves $d$ fixed. Multiplying these three factors gives the displayed entry of $T_2$, including its mode order. An inverse follows by reversing the endpoint roles.

There are two uses of the product formula in [the addendum](../manuscript/Addendum-Sections-covers-and-abelian-logarithms.tex), lines 883–906. In part (a) use all steps, including the arc correction. For the last sentence of part (b) stop at the end of the **shared** steps, as in pojunction 119–143. Indeed for any prefix of length $j$, adjacent changes cancel to give
$$
 T'_j\cdots T'_1=C_{x_j}(T_j\cdots T_1)C_{x_0}^{-1}.
$$
Take $j$ at the end of $J$ with $w_0=2$ on both sides and $C_{x_0}=1$. This is the change $C$ in $J_{\rm a}=C J_{\rm b}$. Extending the arc through its two additional steps compares a longer ordered product and does not justify replacing $C$ by a change at $w_0=1$.

At $t=\theta$ use the principal sheet branches, one embedding and the same marked intermediate endpoint. The two end **values** of the second step equal 1. The two marked roots there can differ. In pocode 316–349 the root change acts by $L_0$ on the labels at the first exit and by $L_0^{-1}$ at the second entrance. These cancel in the sum over $x$. With the final root in both positions, the second step has identical endpoint germs and hence is the identity. This cancellation uses the common translation action and needs no equality of the two sheet actions.

The relative-coordinate conversion of [arcGate_basic](../SectionConjecture/LogBound/ArcGates/Terminal.lean) leaves $\operatorname{diag}(2^{-j})$ on the **input** of the first mode register. The middle and final diagonal scalings are identities. The surviving diagonal has integral inverse at the odd receiver. With both endpoint alignments, the smallness conditions, common generator and the prescribed actions, [collected_actual](../SectionConjecture/LogBound/TerminalFrames/Aligned.lean) now applies to the matrix above in [the tapped order](../SectionConjecture/LogBound/TerminalFrames/Unit.lean). It gives expansions for the composite and its inverse. Passing to the four preserved reference distances uses the [cloud comparison](../SectionConjecture/LogBound/EndpointFlags/ActualGate.lean) with its compatibility and ordinary transport hypotheses. It asserts neither invariance of $H$ nor equality of the four finite-window distances.

**Remaining construction.** For each selected catalogue entry one must exhibit the joint codes, marked roots, common placements and replicated gates giving these actual matrices. An existence statement with two arbitrary Taylor units and a permutation would leave these identifications unproved.
