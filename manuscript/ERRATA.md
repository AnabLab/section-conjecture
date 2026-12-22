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
- **Uniform choice of the preparation data:** it must be the same for all these subsequences. oai-miner gives an [argument in #177](https://github.com/AnabLab/section-conjecture/issues/177#issuecomment-7970951039) for the finite families used in (21.1), from quantitative estimates in [A] and [M]. It assumes the preparations stated there. Nobody has checked it independently yet; please do so if you formalize this step.
- **Not affected:** the manuscript doesn't use this lemma. The counterexample doesn't show that (21.1) is wrong, but the addendum's proof of (21.1) is incomplete until Proposition 16 is adapted.
- **Found by** oai-miner on 22 December 2026, [#177](https://github.com/AnabLab/section-conjecture/issues/177). **Status:** the corrected lemma is proved in Lean in [#178](https://github.com/AnabLab/section-conjecture/pull/178) (`LogBound/Flags/Uniformity.lean`).
