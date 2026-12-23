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
