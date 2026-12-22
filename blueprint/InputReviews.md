# Reviews of `OpenAIInputs` fields

A false or over-strong field of `OpenAIInputs` makes the final theorem vacuous. Each field therefore gets an independent review against its source before we rely on it. The review checks the quantifier order, the normalizations and the encoding, and that the hypotheses are not contradictory.

| Field | Source | Reviewed at | Verdict |
|---|---|---|---|
| `pAdicSection` | p-adic section conjecture (Oct 6), `thm:section` | — | pending (requested from oai-miner) |
| `splitSheets` (`Inputs.SplitSheets.FromBall`) | S, `approx:packets` (iii), proof at tex 3281–3584 | b614b84 | faithful, slightly weaker than source (details below) |

## `splitSheets` (review at b614b84)

Verdict: faithful.
- **Quantifier order.** The order of γ, c₀ (before K) and ρ (before E and the cover) matches S tex 2979–2981, 3421, 3483–3484 and 3581.
- **One point for all.** A single point `t` serves all embeddings and sheets, as in tex 2993–2995 and 3555–3570.
- **Height.** `affineHeight` is S's `ht`, charged once on the base point. S proves a strict bound where Lean has `≤`.
- **Covers.** `Cover` is the principal-open special case of S's covers, so the Lean statement is weaker. `IsDomain (Ē ⊗ B)` encodes geometric integrality.
- **`BallBound`.** It is exactly the negation of the bounds in Lemma `approx:ball` (tex 3197–3204).

Caveat: the statement is extracted from S's proof for arbitrary `(a, K, δ)`; S states (iii) only for its own `a` and scales. The proof uses only Lemma `approx:ball` at ξ, `[ℚ_p(a):ℚ_p] < ∞`, `r ≥ 1` and `K` large, so the extraction is supported.

Consistency: a discriminant/product-formula estimate shows the constraints are compatible when `γ < 1/2`. S's own choices satisfy every Lean constraint.

Residual risk is in S's proof itself:
- simultaneous height approximation, `approx:sz` (tex 3389–3405);
- Ikoma's criterion (tex 3447–3457);
- the sheet-mass identity `approx:sheet` (tex 3519–3546).
