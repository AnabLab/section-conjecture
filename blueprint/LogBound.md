# Logarithm bound (L), Parts II–III

Numbers and labels are those of the frozen 21-14 draft and `build/traced.aux`.
The endpoint is `SectionConjecture.logBound : OpenAIInputs → LogBound` in
`SectionConjecture/LogBound/Main.lean`. It has an outstanding proof obligation
`Counterexample.families`. The remaining S, M and A inputs still need exact
statements in Lean. The top-level declaration consequently uses `sorryAx`.

## Checked implications

* `AbelianVarieties/Points` and `Logarithm` use the same schemes and points as
  OAI's Sha theorem. The graph of the logarithm uses affine coordinates of
  factorial multiples. Existence and additivity are separate from (L).
* `LogBound/Statement` states (1.1) `eq:ulcondition` and Thm 1.2 `thm:as6`.
  The inequality for dimension bound zero is proved.
* `FiveReadings` proves (15.1) `eq:combine` and the implication in Thm 16.2
  `thm:metric` from three flat midpoint conditions. The same weights, test
  points and receiver are used throughout each instance of (16.1).
* `Comparison` proves the conversion of (17.3) `eq:comparisons` to an inequality
  of lengths. At tolerance δ ≤ 1, the numerator error is at most
  4C + 5(2D + 2)δ. Here C bounds the cold distance squared and D bounds
  the RMS distances at the chosen time. A discrepancy δ in squared anchor
  distance is allowed, avoiding a limit assumption on the receiving space.
* `Deletion`, `RankTable` and `Obstruction` prove Thm 17.4 `thm:short` from
  its rank, supermodularity, cut, source and comparison hypotheses. The
  same common lengths are required for all requests. The active fraction
  η may vary with the comparison and remains ≥ η₀ > 0.
* `Requests` and `Numerical` prove the §24 contradiction. The orders
  d = h n^h and R = n^(h+1) give a direct box lower bound on the number of
  requests, so the exact binomial formula is unnecessary.

The axiom check on `LogBound.no_families` and `LogBound.Families.obstruction`
gives only `propext`, `Classical.choice`, and `Quot.sound`.

## Work needed to realize the hypotheses

| Draft | Required construction or deduction |
|---|---|
| (10.1) `eq:counter`, Prop 11.1 `prop:kummer2` | Split-sheet approximation, uniform Kummer index, projection of dimension a₀ ≥ m, then h = 2a₀ |
| Prop 12.1 `prop:two`, Lemma 12.2 `lem:equations` | Two division levels, density after conditioning, jet bound on the fixed projected locus |
| Lemmas 13.1–2 `lem:arc`, `lem:divide` | Analytic arc and simultaneous finite-place division coordinates |
| Lemmas 14.1–3 `lem:pathdivision`, `lem:gen`, `lem:coefs` | Period markers, moving endpoint and coefficient flags |
| Lemmas 15.1–2 `lem:convolution`, `lem:source`, 16.1 `lem:slot` | Character coordinates realizing the three midpoints, source formula and subgroup calculation |
| Lemmas 17.1–3 `lem:table`, `lem:const`, `lem:inclusion` | Realize the rank inequalities and shear, and justify zero normalized cost of the digit-cut intersections |
| Lemmas 18.1–2 `lem:switch`, `lem:stationary` | Scalar and relative polynomial action |
| Thm 19.1 `thm:pair5` | Construct one receiving family per request and a single common complex family across all requests |
| §§20–21 `sec:mark5`, `sec:geowin5` | Markings, array estimates, fixed flags and the short digit action |
| §22 `sec:row5` | Pivot rows, signed mean, fixed subtracted presentation |
| §23 `sec:choose5` | Coefficient costs, synchronized choice and uniform error accounting |
| Apps A–C `prop:ucal`, `prop:scajunction`, `prop:height` | Complex realization, scalar junction and bounds on the moving series |

These are obligations of the new argument. Only exact imported results from
the pinned OpenAI/math preprints may be added to `OpenAIInputs`.
