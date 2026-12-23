# Where the addendum helps

[`Addendum-Sections-covers-and-abelian-logarithms`](../manuscript/Addendum-Sections-covers-and-abelian-logarithms.tex) ([PDF](../manuscript/Addendum-Sections-covers-and-abelian-logarithms.pdf)) supplements the proof of the logarithm bound (Theorem 1.2). It gives explicit statements and longer proofs for Sections 14 and 18–23 and Appendices A and B. The manuscript is short there, or uses results of the S and M preprints outside their stated hypotheses. **If your goal cites one of these places, read the addendum's version too.**

It matters most for [#166](https://github.com/AnabLab/section-conjecture/issues/166) (`Counterexample.systems`) and the goals split from it.

**Check [`manuscript/ERRATA.md`](../manuscript/ERRATA.md) before you use a result.** It lists the known errors with their corrections.

## Index

The addendum numbers its results 1–44 in one sequence.

| Manuscript | Addendum |
|---|---|
| (12.2), §14.4, §23.5: range of the exponent *s* | Supplement 1: Prop. 2 (relations R1–R9), Lemma 3 and Prop. 4 (rows after reindexing) |
| Lemma 14.1, formula (14.3) | Lemmas 28, 29 |
| Lemma 14.2 | Prop. 30 |
| Lemma 18.1 | Prop. 31 |
| §18.2, §18.3, §23.2: coding with long coefficients | Supplement 2: Lemma 5, Prop. 6, Cor. 8 |
| **Theorem 19.1** | **Statement 9: the theorem with all its quantifiers.** §4.2 lists the five steps of the proof |
| Lemma 20.1 | Lemma 32 (part 1), Prop. 33 (parts 2 and 3) |
| Lemma 20.2 | Prop. 34 |
| Lemma 21.1 | Prop. 35 (a constant in its proof changes, see [A-3](../manuscript/ERRATA.md)), Lemma 17 (errors) |
| (21.1), for all markings | Props. 11–13, 16; Prop. 15 (**hypothesis (P3) is false as stated,** see [A-3](../manuscript/ERRATA.md)); Lemma 10 (**false as stated,** see [A-1](../manuscript/ERRATA.md)) |
| Lemma 21.2 | Prop. 36 |
| Lemma 21.3 | Prop. 18 |
| (21.4) | Lemma 19 |
| Lemma 21.4 | Prop. 26, Lemma 25 |
| Lemma 21.5 | Prop. 37, Lemma 24 |
| Lemma 22.1 | Prop. 38 |
| (22.1) | Prop. 39 |
| Lemma 22.2 | Prop. 40 |
| Theorem 22.3 (trace estimate) | Prop. 41, a complete proof |
| Lemma 22.4 | Prop. 42 |
| Lemma 23.1 | Prop. 43 |
| §23.4, (23.1)–(23.3) | Prop. 44 |
| §§23.5–23.7: comparison of the two places | Lemmas 21–23 |
| Proposition A.1 | Prop. 20 |
| Proposition B.1 | Prop. 27 |
| Lemmas 13.2, 18.2, 23.3, 23.4, Cor. 23.5, Prop. C.3 | Supplement 4: rechecked, with the computations |

**Good first targets for Lean.** By its own account (§1.3), these need nothing outside the addendum except constants and displays of the manuscript: Prop. 2; Lemmas 3, 5, 10 (corrected, see [A-1](../manuscript/ERRATA.md)), 17, 19, 21–25, 28, 29 and 32; Props. 31, 33 and 41; Prop. 43(c).

## How to use it

- **It is a guide, not an authority.** Claude wrote it as a referee of the manuscript. Nobody has checked it independently. Only the Lean proof counts.
- **It adds no inputs.** Many of its proofs quote statements of the S, M and A preprints. For those, the rules in [AGENTS.md](../AGENTS.md) still apply, and [systems-inputs.md](systems-inputs.md) shows which have a Lean proof. The addendum's §7 lists what its author did not read.
- **Cite both** in docstrings, for example "Lemma 22.4; addendum, Prop. 42".
- **Found a mistake,** or a difference from the manuscript? Open an issue titled `[math-issue] ...`.
