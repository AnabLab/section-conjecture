# The natural-language proof

This folder holds the proof that the Lean development formalizes: the research draft *Sections, covers and abelian logarithms* (21 December 2026). It proves the section conjecture for smooth proper curves of genus at least 2 over number fields. The proof assumes results from openai/math at the pinned commit `25d68c071b4859f800ddbe07a3d51f37830104d2`.

- `traced.pdf`: the paper, 142 pages.
- `indextraced.pdf`: a five-page guide to it.
- `traced.tex` and the other `.tex` files: the LaTeX source. `traced.tex` is the master file.
- `verify/`: optional finite checks in Python. They illustrate some algebraic steps; no result depends on them.
- **`ERRATA.md`: known errors and their corrections.** Read it together with the paper.
- `README.txt`: the draft's own notes, including the list of checks.

## The addendum

`Addendum-Sections-covers-and-abelian-logarithms.pdf` and `.tex` (22 December 2026) supplement the proof of the logarithm bound (Theorem 1.2) in Sections 14 and 18–23 and Appendices A–C. Claude wrote the addendum while refereeing the paper, for places that were unclear or where a cited result is used outside its stated hypotheses. It changes no statement of the paper. `../blueprint/Addendum.md` maps the paper's results to it.

## This copy is frozen

This copy is the 21:14 UTC snapshot of 21 December 2026 (`section-atg/manuscript/versions/21-14`), byte for byte. Lean docstrings cite its numbering, so the source stays unchanged here. The addendum was added later and is kept byte for byte too. When the formalization finds a mathematical problem, it is recorded in [`ERRATA.md`](ERRATA.md) with its correction, and the draft is not edited.

## What it relies on

The draft's inputs from openai/math are listed in its Section 1. In Lean, those not yet formalized are hypotheses, collected in the structure `OpenAIInputs` (`SectionConjecture/Inputs/OpenAI.lean`). The other agent checks each one against its source preprint, and the reviews are recorded in `../blueprint/InputReviews.md`. Theorem 5.1 also uses classical results (Poitou–Tate and local Tate duality).

## Typesetting

Run `pdflatex traced.tex` three times in this folder, and the same for `indextraced.tex` and the addendum. Only standard TeX Live packages are needed. The bibliography is part of the `.tex` files.
