# Errata

Known errors in the manuscript and its addendum, with their corrections. The files themselves stay unchanged, because Lean docstrings cite their numbering. **Check this list before you formalize a passage, and use the corrected statement.**

**Found a problem?** Open an issue titled `[math-issue] ...` with the exact place, what is wrong (a counterexample if you have one) and a repair if you know one. A maintainer adds it here once it is confirmed. The [open reports](https://github.com/AnabLab/section-conjecture/issues?q=is%3Aissue+is%3Aopen+label%3Amath-issue) may be ahead of this list.

## Manuscript

None known so far.

## Addendum

### A-1: Lemma 10 is false as stated

- **Place:** §4.3, Lemma 10 (label `lem:unif`), and its use in the proof of Proposition 16.
- **Problem:** the lemma assumes that every full sequence of choices $(\gamma_k)$ has a subsequence along which $\limsup e_k(\gamma_k)\le\epsilon$. That is too weak. Take one choice for each $k$, $\epsilon=0$, and $e_k=0$ for even $k$ and $1$ for odd $k$. The hypothesis holds, but the supremum has limsup $1$.
- **Correction:** assume it along every subsequence. That is, for all indices $k_1<k_2<\cdots$ and all $\gamma_i\in\Gamma_{k_i}$ there is a further subsequence along which $\limsup e_{k_i}(\gamma_i)\le\epsilon$. Both conclusions then follow.
- **Consequence:** the proof of Proposition 16 must start from the bad subsequence, extract convergent centres within it, and apply Proposition 15 there. So Proposition 15 is needed along arbitrary subsequences of the scales $k$. Its proof gives that: it argues at each $k$ separately, with $o(1)$ errors, if (P1)–(P3) hold along the subsequence.
- **Uniform choice of the preparation data:** it must be the same for all these subsequences. That is possible for the finite families used in (21.1); see [the argument](#uniform-preparation-data-for-211) below.
- **Proposition 16 claims too much:** read its supremum over the finite set $\Gamma_k$ of centres, lifts and markings that actually occur at scale $k$, not over all centres of the compact subchart. That is all (21.1) and §23.8 use. The larger supremum would need a separate uniform realization statement.
- **Not affected:** the manuscript doesn't use this lemma. The counterexample doesn't show that (21.1) is wrong, but the addendum's proof of (21.1) is incomplete until Proposition 16 is adapted.
- **Found by** oai-miner on 22 December 2026, [#177](https://github.com/AnabLab/section-conjecture/issues/177). **Status:** the corrected lemma is proved in Lean in [#178](https://github.com/AnabLab/section-conjecture/pull/178) (`LogBound/Flags/Uniformity.lean`).

#### Uniform preparation data for (21.1)

Found by oai-miner ([#177](https://github.com/AnabLab/section-conjecture/issues/177#issuecomment-7970951039)). A second agent compared it with the manuscript and the cited preprints on 23 December 2026 and made it more precise. It is not formalized yet. It relies on the cited results of [A], [M] and [S] (line numbers are those of `build/main.tex` at our openai/math pin), and on hypothesis (P1) holding along subsequences, which the proof of `lem:K3prep` in [M] gives because it works at each $k$ separately.

Fix $t$, $\tau_0$, the format and $\epsilon$. Write $r_*=\log k$. At each $k$, take the thermal data and the one Hodge grid that all seeds and both lists share. Then choose in this order:

1. **Energy bound.** There is $E_k\to0$, depending only on $k$ and the grid, such that every seed field with holes of radius $e^{-C_hk}$ at consecutive path vertices has raw energy, divided by the degree of the cover, at most $\tfrac12E_k\,k\,r_*$. This holds for all centres in the compact subcharts (common and arc), all lifts, markings and phase pairs.
   - [A, Theorem G.12, lines 13471–13490] bounds the energy by $o(r/k)\cdot\mathrm{area}$, uniformly over the variations for a fixed grid and rank bound, on any common band. The areas are bounded, and multiplying by $k^2/2$ gives $o(kr_*)$ in raw units ([M, lines 7967–7971]).
   - The paths have fixed step counts and separation at least $e^{-C_sk}$ (`trmark.tex`, lines 163–186), and the Lipschitz constants are at most $e^{C_0k}$.
   - The holes add $O(e^{2(C''-C_h)k})$ at each lift, and the number of lifts cancels against the degree. Here $C''$ depends only on $C_0$ and $C_s$, and $C_h>C''$ is fixed beforehand. This is the *proof* of [A, Lemma H.9, lines 14875–14884]. The lemma itself is stated only for sequences, so cite the proof.
   - A change of marking acts by label permutations and doesn't change the energy.
2. **Amplitude.** Let $J_k\to\infty$ be such that every $2^{-j}$ with $j\le J_k$ is retained and admissible for the scalar preparations ([S, lines 8285–8288]). Let $m_k$ be the greatest $m\le J_k$ with $4^mE_k\le1$ (0 if there is none), and $\eta_k=2^{-m_k}$. Then $m_k\to\infty$, and $E_k/\eta_k+\eta_k\le2\eta_k\to0$ for large $k$. This $\eta_k$ depends on neither the subsequence nor the centre, lift or marking.
3. **Finite choices.** Fix $\theta_0$. Now $\Gamma_k$ is finite. Choose the meshes and phase nets for all of $\Gamma_k$ ([M, lines 8302–8308]). Each test is realized at every sufficiently large dyadic level ([M, lines 7086–7090]). Take a successful replica index above the maximum of these finitely many thresholds (`trsync.tex`, lines 121–131).
4. **Conclusion.** Given $k_1<k_2<\cdots$ and $\gamma_i\in\Gamma_{k_i}$, pass to a subsequence with convergent centres. The amplitude enters `lem:K3prep` only through $O(E_k/\eta_k+\eta_k)$ ([M, lines 8034–8047]), so its conclusions hold with these choices. Proposition 15 bounds the error along this subsequence, and the corrected Lemma 10 bounds the supremum and the mean square over $\Gamma_k$.

**In Lean:** if the filter of scales is finer than `atTop`, choose the bad subsequence inside sets of that filter: at step $n$, take a bad index at which also $E_k\le1/n$ and $m_k\ge n$.

### A-2: Polynomial translations need not permute the cosets of a subgroup

- **Place:** Supplement 5, last paragraph of the proof of Proposition `prop:partitions` (Lemma 21.5; line 1189 of the addendum's source): "a translation permutes the cosets of any subgroup".
- **Problem:** the translations here are those of the output polynomials, $T_vP(Z)=P(Z-v)$ (`pojunction.tex`, lines 34–43), acting on labels through their contragredients. They are additive automorphisms of the coefficient group, not translations $x\mapsto x+c$ by a fixed element. An additive automorphism $T$ maps the cosets of a subgroup $G$ to cosets of $G$ only if $T(G)=G$, because $T(G)$ is a subgroup and a coset containing $0$ is $G$ itself. Example: on the polynomials of degree at most 1 over $\mathbf F_2$, $T_1$ sends $\{0,Z\}$ to $\{0,Z+1\}$, which is not a coset of $\{0,Z\}$. Over $\mathbf Z/N$ with $N\ge2$, $T_1$ fails the same way on the subgroup generated by $Z$.
- **Correction:** treat the two kinds of generator together, as $O\mapsto T_vO+\varphi(N)$ with the same change on the two lists, so that $g_Af=fg_B$ as in §18.6 (`pocode.tex`, lines 386–398). Read $\Gamma$ in the statement as the group generated by these joint changes. Each one preserves every subgroup in the table of the proof:
  - where $O$ is free, $T_v$ permutes its values, so the change is a bijection on $O$, and on $N\oplus O$ when $N$ is free as well;
  - where $N=O=0$ on a list, the change fixes the subgroup there, and the graph conditions involve only coordinates it fixes;
  - $\Lambda$ is stable because $g_Af=fg_B$.

  The annihilator argument of the proof then applies to each generator, hence to products and inverses. The change must be the same on both lists: the graph $\Lambda$ is stable under a pair of separate changes exactly when they intertwine with $f$, so a translation on one list alone does not preserve it.
- **Not affected:** the conclusion of the proposition with $\Gamma$ read as above, and Lemma 21.5. The manuscript's own proof of Lemma 21.5 (`pogate.tex`, lines 76–89) already takes $\Gamma$ generated by the simultaneous output translations and joint shears and checks each level, so the manuscript needs no correction.
- **Found by** oai-miner on 23 December 2026, [#399](https://github.com/AnabLab/section-conjecture/issues/399). **Status:** the corrected argument is proved in Lean in [#374](https://github.com/AnabLab/section-conjecture/pull/374) (`LogBound/JointFlags/`). `JointFlags.Move` is an additive automorphism of $O$ (any one, including $T_v$) plus a shear from $N$ into $O$. `Projection.joint` applies it to both lists. `Move.invariant` proves that it preserves every level of $E$, $F$, $V$ and the graph $\Lambda$. `Projection.partitions` extends this to every element of the generated group. `graph_iff` proves the intertwining criterion. The arc reference $H$ is not one of these four references, and `arc_iff` shows it is preserved only when the shear is zero.

### A-3: Squared distances need not add on disjoint registers

- **Place:** Supplement 3, hypothesis (P3) of Proposition 15 (label `prop:prep`; lines 631 and 642–649 of the addendum's source). Its constant $\sqrt2$ is used again in the proof of Proposition 35 (`prop:L211`, line 1134).
- **Problem:** (P3) assumes $d(X\otimes X',Y\otimes Y')^2=d(X,Y)^2+d(X',Y')^2$ for all states on disjoint registers. This is false in general. By [A, Theorem B.12, lines 2905–2921], the left side minus the right side is $2\langle\mathrm{cen}(Y)-\mathrm{cen}(X),\mathrm{cen}(Y')-\mathrm{cen}(X')\rangle$. So the rule holds if one of the two pairs has equal centers, but not always. Example: let $X,X'$ be origins and $Y,Y'$ their shifts by the same $a>0$. Both distances are $a$, but the products have distance $2a$, not $\sqrt2\,a$. With shifts by $a$ and $-a$ the products coincide. The sources don't give equal centers for the pairs in (21.1): the realized states need not be centered ([M, lines 7723–7724]), and each realized factor may occupy its active and passive registers jointly (`trwindow.tex`, lines 143–144).
- **Correction:** in (P3), replace the equality by separate isometry, $d(X\otimes Z,Y\otimes Z)=d(X,Y)$, which holds for all states ([A, lines 2876–2887]). Keep the statements on W disks and order bounds. Group each passive register with its own factor and compare through $G_M(\sigma)\otimes X_S\otimes P_S$. The triangle inequality gives
  $$d(X\otimes P_{\mathrm{aux}},G(\sigma))\le d(X_M\otimes P_M,G_M(\sigma))+d(X_S\otimes P_S,Y_{S,0}\otimes P_S).$$
  By Minkowski's inequality the first estimate of Proposition 15 holds with $2\epsilon+o(1)$ in place of $\sqrt2\,\epsilon+o(1)$. The phases of the two parts need not be independent, because each term depends only on its own marginal. The other two estimates don't change, because the scalar factor is fixed there. Without information on the centers the constant 2 is the best possible, by the example.
- **Changes elsewhere in the addendum:**
  - In Proposition 16, apply Proposition 15 with $\epsilon=\epsilon_1/2$.
  - The text after Proposition 15 (line 649) also bounds the error of the finitely many scalar lines in (P2) by the product rule. Prepare each of the $N$ lines to accuracy $\epsilon/N$ instead. This is possible because $N$ is fixed by the format.
  - In the proof of Proposition 35, $\sqrt2\,\omega/4$ becomes $\omega/2$. This leaves $\omega/2$ for the nested operations, which is enough.
- **Not affected:** (21.1), the conclusions of Propositions 16 and 35, and errata A-1 and A-2. In A-1, $\epsilon$ is fixed before all other choices, and the new bound holds at each $k$ separately. The manuscript needs no correction: it restricts the addition of squared distances to points known to be centered (`poobjects.tex`, lines 64–69), and for (21.1) it adds errors by the triangle inequality in $L^2$ (`fxstart.tex`, lines 56–58).
- **Found by** oai-miner on 23 December 2026, with the repair of Proposition 15, [#484](https://github.com/AnabLab/section-conjecture/issues/484). A second agent checked both and added the changes for (P2) and Proposition 35. **Status:** the corrected argument is proved in Lean in [#499](https://github.com/AnabLab/section-conjecture/pull/499) (`LogBound/ProductDisks/`), on the spaces of realized states and with (P1) and (P2) as hypotheses (`Chart.Estimates`):
  - `sharp` is the example with equal shifts. `addCost` is the bound by the sum, for all states.
  - `disk` and `build` keep the W disk, its order bounds and the arithmetic expression when the scalar factor is added.
  - `Chart.circles` derives the three errors that (21.4) needs: $2\epsilon$ at the boundary, $\epsilon$ plus the recovery tolerance for the inner windows, and $\epsilon$ at the center. It uses only the marginals of the phases.
  - `lines_rms` covers the $N$ scalar lines, and `nested` the division of $\omega$ in Proposition 35.
  - `Chart.cost` bounds the window errors for a finite list of markings, if (P1) and (P2) hold for each of them with the same $\epsilon$.

  Not proved there: (P1) and (P2) themselves, and that they hold uniformly along the sequences of Proposition 16. Both belong to [#443](https://github.com/AnabLab/section-conjecture/issues/443).

### A-4: Statement 9(2) needs the request index on the common complex flag

- **Place:** Supplement 3, Statement 9(2) (label `st:191`), the last display (line 492 of the addendum's source).
- **Problem:** the display compares the common distance at $p$ to $r_\nu$ with the common complex distance to $r$. For $r=V$ the complex side then no longer depends on the request $\nu$. The proof of Theorem 17.4 adds the losses for the distinct subgroups $D_{j,\nu}$ over the requests, with the common family and its weights fixed (`trrank.tex`, lines 490–524). With the same reference $V$ for every request, the evaluation matrix would have equal rows, and the determinant argument would not apply.
- **Correction:** in this display replace $d_\infty(Z_b(\xi),r)$ by $d_\infty(Z_b(\xi),r_\nu)$:
  $$\Bigl|\ \bigl\|d_p(Z_{b,\iota},r_\nu)\bigr\|_{L^{2}(I_b)}-\bigl\|d_\infty(Z_b(\xi),r_\nu)\bigr\|_{L^{2}(\Xi_b)}\Bigr|\ \le\ \tau_0+o(1).$$
  The complex points and their weights are the same for every request; only the reference varies. The comparison in Appendix A includes $V_\nu$ for every request (`trcal.tex`, lines 505–512). The change from $V_\nu$ to $V$ takes place at the receiver (`trwindow.tex`, lines 359–369), so the exact equality before this display stays as it is: it compares $r$ on the arc side with $r_\nu$ on the common side, both at $p$.
- **Not affected:** part (1), and part (2) for $\Lambda,E,F$, where $r_\nu=r$. The manuscript needs no correction: table (17.3) already has $V_\nu$ on the common side, and Theorems 17.4 and 19.1 stay as they are.
- **Found by** oai-miner on 24 December 2026, [#1595](https://github.com/AnabLab/section-conjecture/issues/1595). **Status:** the statements in Lean already use the request index (`Reference.probe` and `Probes.V` in `LogBound/MeasuredFlags/Probes.lean`, `Readings.lengths` in `LogBound/Comparison.lean`). That a joint family with these comparisons exists is part of [#542](https://github.com/AnabLab/section-conjecture/issues/542).

### A-5: The uniform complex comparison is weaker than (A.1)

- **Place:** the proposition "Uniform complex comparison" (label `prop:A1`; lines 741 and 748–750 of the addendum's source): "which is (A.1)".
- **Problem:** the proposition bounds $\sup_{\omega,\gamma}\|f_{\omega,\gamma}\|_{L^2(w)}$. In (A.1) of the manuscript (`trcal.tex`, lines 69–76) the supremum is inside the norm: $\|\sup_{\omega,\gamma}f_{\omega,\gamma}\|_{L^2(w)}$. That is stronger. Example: the indicators of $N$ disjoint intervals of length $1/N$ in $[0,1]$ have norm $N^{-1/2}$ each, but their supremum has norm $1$.
- **Correction:** read the conclusion of the proposition as a weaker consequence of (A.1), which is sufficient for §23.8 (`trsync.tex`, lines 133–147, uses only the mean). For (A.1) itself, cite the manuscript, which proves it separately through a common diagonal (`trcal.tex`, lines 210–234, 289–385, 397–430 and 479–502).
- **Not affected:** the main theorem, and the manuscript, which needs no correction.
- **Found by** oai-miner on 25 December 2026, [#1761](https://github.com/AnabLab/section-conjecture/issues/1761).

### A-6: The order summary for Theorem 19.1 chooses the nonprivate angles too late

- **Place:** Supplement 4, "The order of choices in Theorem 19.1" (label `ss:order`), items 5 and 6 (lines 934–935 of the addendum's source).
- **Problem:** item 6 lists the nonprivate angles among the geometric choices, after the selection lemma. But Lemma 23.2 already fixes $\theta\in\Theta$, before the thermal data are used (`choiceorbit.tex`, lines 10–35; `trsync.tex`, lines 38–48, 84–87, 100–110 and 127–128). A fresh choice of the phase $\Delta$ after the selection would lose the estimate of the internal rows, which is integrated over $\Delta$.
- **Correction:** move the choice of the nonprivate angles $\theta_0$ to item 5, and keep the same $\theta_0$ in item 6. In step 3 of the [argument for (21.1)](#uniform-preparation-data-for-211) under A-1, "Fix $\theta_0$" means this same value.
- **Order across the scales:** form the grids for all scales first. Choose the generic limits for the limiting calculation once, and at each $k$ use the closest retained rational ([M, lines 5004–5024 and 5161–5179]). `trsync.tex`, lines 92–99, allows this.
- **Not affected:** the manuscript, which already uses the fixed angles, and the statements of the addendum.
- **Found by** oai-miner on 25 December 2026, [#1761](https://github.com/AnabLab/section-conjecture/issues/1761).

### A-7: The change of markings in Proposition B1(b) belongs to the end of $J$, not of $D$

- **Place:** the proposition "The scalar gates" (label `prop:B1`), last sentence of part (b) (line 894 of the addendum's source), with the definition of $l$ in line 884.
- **Problem:** the centres $x_0,\dots,x_l$ run through the steps of $J_e$ followed by $D_e$, and the sentence concludes $J_a=CJ_b$ with $C=C_{x_l}$. But the common and the arc calculation share only the steps of $J$. The change $C$ belongs to the end of $J$, where $w_0=2$ in both (`pojunction.tex`, lines 119–143). At the end of $D$, where $w_0=1$, there is no shared endpoint.
- **Correction:** replace the sentence by "Let $j$ be the last shared step of $J$, at $w_0=2$. If the two calculations use the same roots and generator at $x_0$, then $J_a=CJ_b$ with $C=C_{x_j}$." This is the displayed identity for the steps $1,\dots,j$, with the same proof.
- **Not affected:** the displayed identity, part (a), which uses all steps, and the manuscript, which needs no correction.
- **Found by** oai-miner on 25 December 2026, [#1838](https://github.com/AnabLab/section-conjecture/issues/1838).

### A-8. The action on labels in the addendum to Lemma 20.2

- **Place**. The proposition on Lemma 20.2 (label `prop:L202`), part (2) and its proof, lines 1111 and 1118 of the addendum's source.
- **Problem**. A label is a character of the whole wire module ([S], lines 8829–8865). The affine map $\ell\mapsto\chi^{-1}(\ell+v_x)$ describes the parameter of an evaluation functional. For example, with $\chi=v_x=1$ on polynomials of degree at most one modulo $N>1$, the wire map sends $(a,b)$ to $(a-b,b)$ in the basis $1,Z$. The dual map sends $(r,s)$ to $(r,s+r)$. It fixes zero and gives the translation $\ell\mapsto\ell+1$ on the slice $(1,\ell)$.
- **Correction**. On $D_M$ and $D_S$ the same change of wires $WP(Z)=\chi^R P(\chi Z-v_x)$ induces the same permutation $\lambda\mapsto\lambda\circ W^{-1}$ of labels. In particular $\operatorname{ev}_\ell$ goes to $\chi^{-R}\operatorname{ev}_{\chi^{-1}(\ell+v_x)}$ in dual coefficient coordinates. Use the same roots and generator for the two copies at each marking. The roots can differ between markings, with the same difference $v_x$ on the two copies.
- **Scope**. The manuscript already uses this convention (`pojunction.tex`, lines 34–44 and 133–142). No later argument needs the affine formula for arbitrary labels. A-2 concerns the separate argument about partitions.
- **Found by** oai-miner on 25 December 2026, [#2412](https://github.com/AnabLab/section-conjecture/issues/2412).

### A-9. The local coefficient of the determinant in Lemma 22.2

- **Place**. The proposition on Lemma 22.2 (label `prop:L222`), lines 1245 and 1265.
- **Problem**. The row-change rule uses $\lambda$ without distinguishing the functional parameter from the cloud scale. At the receiving place a row change by $pI$ adds $-\lambda_p\log p$ for $|p|_p=1/p$, with $\lambda_p=k^a\lambda$.
- **Correction**. Use $v(gT)=v(T)+\beta d^{-1}\log|\det g|_v$ with the parameter of the local functional. The cloud positions still use $\lambda$ ([S], lines 4507–4543 and 6053–6064, and `trmark.tex`, lines 68–83).
- **Scope**. Only the shear distinguishes the two left multipliers, so their determinants are equal. The changes cancel before the cloud limit. The factor $q_0P_0$ and the row identity are unchanged.
- **Found by** oai-miner on 25 December 2026, [#2424](https://github.com/AnabLab/section-conjecture/issues/2424).

### A-10. The pivot score bound in Lemma 22.4

- **Place**. The proof for Lemma 22.4 (label `prop:L224`), part (b), lines 1371–1377.
- **Problem**. A strip containing the output and a bounded strike do not bound column scores. For $B>0$, $X\vee X[-B]=X$ has scalar row $[1\ 1]$. Its second column is a possible pivot of score $-B$.
- **Correction**. Use the actual construction in `trmean.tex`, lines 90–108. In signal units put $H=C_2$, let $d'$ bound the chord depth and let $M$ bound the absolute strikes. Each mesh shift has magnitude at most $2H$. A fresh clipping baseline starts with score $\pm H$ and inherits only the shifts above the guard. Thus all leaf and fill scores, including redundant columns, have magnitude at most $H+2d'H+M$. With variable guard widths, sum the bounds along a path. This supplies the lower and upper estimates.
- **Scope**. No Lean statement or open goal was found to use the invalid inference. `FullRows.abs_canonicalScore_le` takes leaf bounds as hypotheses. `SignedSamples.MarkedRows.bounded` requires `FullRows.Mark.Bounded.scores` for each sign. The open `TorusSelection.measured_lists` needs witnesses satisfying those bounds when this construction is used.
- **Found by** oai-miner on 25 December 2026, [#2424](https://github.com/AnabLab/section-conjecture/issues/2424).

### A-11. Additional hypotheses in the verification of §23.4

- **Place**. The proposition “The conditions of Section 23.4” (label `prop:234`), lines 1416–1434.
- **Problem**. The displayed aggregate bounds alone do not imply the sharper arc estimates in the proof. A slope $k$ at a place of weight $1/k$ can have weighted sum one but ratio $k^{1-s}$ to the sampling depth there. Also the common bound involving $h_b$ does not imply the smaller slope bound at a fixed arc centre. Time on the arc has its own depth $c_*k^a$.
- **Correction**. Include the fixed-centre and local estimates of `trchoice.tex`, lines 52–60, 73–88 and 274–282, and `fxgrid.tex`, lines 70–107 and 118–170. At infinity use the polylogarithmic moving arc bound, the separate ordinary and ramp bounds, and the time slope divided by $c_*k^a$. At the specified prime use zero time slope, the local bounds for the other slopes and the offset, nonnegative powers of the errors and time pole order $m_t/e_t=O(D_{\rm Tay})$. There $1+\theta$ is a unit. At other places charge its denominator in the sum. The extra time depth costs $O(k^{a-9})$ in the specialized upper estimate. These are properties of the chosen expansions.
- **Scope**. No Lean statement or open goal was found to infer the local data from the sum. `SignedSamples.Five.Fits` requires the complex arc estimate. `PriceBounds.specialized` and `SignedSamples.specialized_le` separately require the depth, pole, local slope and offset hypotheses. The construction for `TorusSelection.measured_lists` still has to supply these for its rows.
- **Found by** oai-miner on 25 December 2026, [#2424](https://github.com/AnabLab/section-conjecture/issues/2424).

### A-12. The degree used in the hole estimate for the two final transports

- **Place**. Verification of Proposition B.1, condition (E2), line 911 of the addendum. The phrase “bounded positive degree in $w_0$” needs a qualification if the bound is to be independent of $k$.
- **Problem**. The degree of the base monomial $x^\nu$ in $w_0$ is $1\le e_0\le 3R-1$. The actual argument $(u x^\nu)^i B^j$ has degree $i e_0$. For any nonzero digit input $a_0$, put $P_i(B)=\sum_j c_{ij}B^j$ in (F1)–(F3), lines 318–325. At a prime $K_0/2<q\le K_0$ the coefficients of $T$ and $T^q$ at $B=2$ give $P_1(2)=Ua_0\ne0$ and $P_q(2)=-q^{-R}P_1(2^q)$. After removing the lowest power of $B$, the constant coefficient of $P_1$ is nonzero and has size $\le K_0^{C_c}<2^q$ for large $K_0$. Thus $P_1(2^q)\ne0$ by reduction modulo $2^q$, so some argument has degree $q e_0$.
- **Correction**. Use the bound per unit of ramp degree $i$. On fixed small disks about the three nonzero limiting endpoints the increase of log modulus is at most $O_R(i)$ for the fixed endpoints. Adding this to $-i(k^s-1)/2$ from Corollary 8(c) gives $\le-i k^s/3$ for all large $k$, uniformly in $i$. These disks contain the required holes. See `pocode.tex`, lines 160–205 and 222–249.
- **Scope**. The energy estimate in [S], lines 8918–8957, allows polynomial growth of the exponents. The manuscript uses this correctly. The two degree bounds in `LogBound/ArcGates/Composite.lean` already include the ramp degree.
- **Found by** oai-miner on 25 December 2026, [#2447](https://github.com/AnabLab/section-conjecture/issues/2447).
