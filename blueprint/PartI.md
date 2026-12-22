# Part I blueprint (§§2–9): owner oai-miner-claude

Numbers follow `build/traced.aux`. This file lists the dependency structure, what each result needs, and its Lean status.

Lean status legend:
- **stmt**: stated in Lean, proof `sorry`.
- **done**: proved.
- **blocked(X)**: needs foundation X first.

## Top level

| Result | Uses | Lean |
|---|---|---|
| Thm 1.1 `thm:main6` | Cor 9.4 with the local section theorem | stmt: `section_conjecture` |
| Cor 9.4 `cor:full` | Prop 9.1, Lemma 9.3, local section theorem (`OpenAIInputs.pAdicSection`), compactness over characteristic opens | blocked(local π₁ ↔ global π₁ at v, Jacobians) |
| Prop 9.1 `prop:pairtest` | Criterion 6.1, `T_ℓШ = 0` (`SAV.AbVar.finite_tateShafarevich`), Kummer theory | blocked(Jacobians of covers, Kummer) |
| Lemma 9.3 `lem:fibre` | Lemma 8.1 for one curve | blocked(Kummer classes of tests) |
| Criterion 6.1 `crit:sc` | Thm 7.5, Lemmas 8.1 and 8.2, induction on `[K:ℚ]` | blocked(abelian varieties, log tests) |
| Lemma 8.2 `lem:graph` | Lemma 8.1, descent of curves, sections and marks | blocked |
| Lemma 8.1 `lem:avoid` | Bogomolov homotheties, Sah's lemma, Chebotarev | group cores proved in `PartI/Avoid.lean`: Sah's lemma (`subsingleton_H1_of_central_scalar`), avoiding finitely many kernels via Neumann's lemma in place of Haar measure (`exists_forall_ne_zero_of_ne_one`). Rest blocked(Galois cohomology of `T_ℓA`, Bogomolov as classical input) |
| Thm 7.5 `thm:cutoff` | Props 7.2 and 7.4, Noetherian induction, twist compactness | topological skeleton **done** (`PartI/Cutoff.lean`: `noetherian_cutoff_of_forall_ge`, `compact_cutoff`). Geometric step (pull back to `𝒴_b`, push down) and the twist parametrization still open. No issue found |
| Prop 7.4 `prop:omit` | (L) (`LogBound`, oai-miner), Lemma 7.3 | stmt over ℚ̄: `prop_omit` (`PartI/Omit.lean`). The linear-algebra core (`trdeg_le_of_generic`), logs in `Lie H` (`HasLog.eq_zero_of_mem_subvariety`) and Lemma 7.3 inside `H × B` (`lem_zpopen_in`) are **done**. Remaining: see "Prop 7.4 plan" |
| Lemma 7.3 `lem:zpopen` | abelian Zilber–Pink non-density (`OpenAIInputs.abelianZP`), oai-miner's `cyclicSubvariety` and `cyclic_inDivisionHull` | **done** (`PartI/ZPOpen.lean`: `lem_zpopen`). Standard axioms only, given the input. `V° = V ∖ closure(Z)` directly, without maximal atypical subvarieties |
| Prop 7.2 `prop:generate` | Thm 5.1, Lemma 7.1 | blocked |
| Lemma 7.1 `lem:separate` | genus ≥ 2, Riemann–Hurwitz | numerical Riemann–Hurwitz step proved (`PartI/Separate.lean`, `eq_one_of_hurwitz`). TauCeti's Hurwitz formula does not build against our Mathlib, so Riemann–Hurwitz for curve maps becomes a classical input. Rest blocked(Albanese) |
| Thm 5.1 `thm:metrotower` | Lemmas 5.2–5.4, Prop 4.4, Thm 4.3, Poitou–Tate | blocked(p-adic Lie groups, Galois cohomology) |

## Infrastructure-free cores (formalize now)

These are self-contained algebra. Each is a genuine step of the draft, so proving it in Lean checks that step.

1. **Lemma 4.2 `lem:splitcount`, orbit count.** **done** (`PartI/OrbitCount.lean`, `PartI/AffineOrbits.lean`: `card_orbits_affine_le`, `card_orbits_le_of_pow`). Standard axioms only. Our fixed-point bound is `p^{f(j+v)}`, obtained via an adjugate, where the draft has `p^{fj + v_p(det)}`; the difference is a factor independent of `m`, which is all the draft needs. Still open: identifying the Galois action on the lifts with an affine map (étale tower).
   - Setup: an affine map `F(x) = Dx + a` on `(ℤ/p^m)^f`, with `D ≡ 1 (mod p)` and `det(D − 1) ≠ 0` over `ℤ_p`.
   - Claim: the number of orbits is at most `(m+1)·p^{(f−1)m + v_p(det(D−1))}`.
   - Steps: (a) `F^{p^j}(x) − x = (Σ_{l<p^j} D^l)((D−1)x + a)`, where the sum is `p^j` times a unit; (b) every orbit has length dividing `p^m`; (c) at most `p^{fj+v}` points are fixed by `F^{p^j}`.
2. **Prop 4.4 `prop:splitrank`, the finite-level core.** Counting step **done** (`PartI/SplitRank.lean`). Standard axioms only.
   - `leadingForm_ne_zero`: `P^{(n)} = Σ_j Z_j^{q} P_j ≠ 0` when some `P_j ≠ 0` and all exponents of the `P_j` are `≤ s < q`. This is the draft's "its summands have disjoint supports". `exponent_le_of_isHomogeneous` covers the draft's homogeneous `P_j`.
   - `linearIndependent_mul_monomial`, `prod_le_finrank_map_span`: for `P ≠ 0`, if every monomial of `P` plus every exponent vector in a box stays below the truncation orders, then the products `P·X^μ` are independent modulo `(X_i^{t_i})`.
   - `finite_quotient_truncIdeal`: the truncated ring is finite dimensional.
   - `pow_le_finrank_leadingImage`: with `p ≥ 3`, `b < n`, `2s < p^b`, `q = p^{n−1}`, `N = p^n` and `Y`-truncations `t_i > 2s` with `p^b ≤ 2t_i` (true for `φ(p^b)` and `p^b`), `p^{cb+fn} ≤ 4^c·3^f·dim \overline{P^{(n)}R}`. The constant is independent of `b, n`.
   - No issue found. The draft's inequality `q_n + s + p^n/3 < p^n` needs `p ≥ 3`; the draft has `p > 2g` (splitlocal.tex l.7).
   - Invariant-ring step **done** (`PartI/Invariants.lean`):
     - `linearFormsPoly_coeff_mem`, `exists_monic_glInvariantsPow`: `∏_{v∈𝔽_p^d}(t + vᵗX)` has `GL_d(𝔽_p)`-invariant coefficients and kills each `X_i`. Its `p^l`-th power is monic of degree `p^{d+l}` over `B^{p^l}`.
     - `exists_sum_glInvariantsPow`: `R` is spanned over `B^{p^l}` by the monomials with exponents `< p^{d+l}`.
     - `finrank_image_le_glInvariantsPow`: `dim \overline{PR} ≤ m_0 · dim \overline{P B^{p^l}}` with `m_0 = p^{d(d+l)}`, for any truncation.
   - Leading-term identity **done** (`PartI/LeadingTerm.lean`): in characteristic `p`, `∏_j (1+z_j)^{p^m a_j} − 1 − Σ_j a_j z_j^{p^m} ∈ (z_j^{p^m})^2`. A variable with `z^{p^m} = 0` contributes `1`.
   - Detection step **done** (`PartI/Detection.lean`): after `X_u ↦ X^{P^u}`, the colex-least exponent vector `ν` of a nonzero series has no partner of equal weight once `P > Σν_u` (`exists_unique_substWeight`). So the substituted series is nonzero for `P = p^m`, `m ≫ 0` (`eventually_sum_substFiber_ne_zero`). This matches the draft's "an increase of one costs more than all lower positions".
   - Still open, and needing the group-ring model: the identification `δ_y ↦ (1+X)^y` with truncation, the measure-theoretic setup (`Γ = T ⋊ G`, pushforward to `T ⊕ End T`), and the lifting to `M_n^{new}`.
3. **The rank step of Lemma 5.2 `lem:approx`.** Truncated-ring core **done** (`PartI/ApproxRank.lean`). Standard axioms only.
   - `mul_not_mem_truncIdeal`: suppose `b` has a monomial of degree `≤ t`, and every monomial of `Q ≠ 0` has exponents `< N_i − t`. Then `bQ ∉ (X_i^{N_i})`. The proof takes the deg-lex least monomials of `b` and `Q`; their sum survives truncation. This is the draft's "no term of the product is lost to truncation". `b` need not be homogeneous, so the lemma covers both the initial form on `gr` and `b` itself.
   - `prod_sub_le_finrank_range_truncMul`: multiplication by `b` on `k[X]/(X_i^{N_i})` has rank at least `∏(N_i − t)`.
   - `pow_le_finrank_range_truncMul_add`: on `k[X_1..X_u]/(X_i^{p^j})`, the rank is at least `p^{ju} − u·t·p^{j(u−1)}`, which is `(1 − o(1))[P:P_j]`.
   - No issue found.
   - Still open: identifying `gr 𝔽_p[P/P_j]` with the truncated ring (uniform generators), the transfer "filtered rank ≥ graded rank", the lift from mod `p` to `ℚ_p`, and the cochain replacement and Ore-domain parts of the lemma.

4. **Least-degree independence (used by Prop 4.4 and Lemma 5.2).** **done** (`PartI/LeastDegree.lean`). Standard axioms only.
   - `linearIndependent_of_leading`: for a decreasing filtration, vectors whose leading terms are independent in each graded piece are independent. No separatedness is needed for finite families.
   - `card_le_finrank_range_of_leading`: filtered rank ≥ graded rank.
   - These cover the draft's "independent by considering the least degree in any relation" (Prop 4.4) and "first on associated graded spaces, then modulo p" (Lemma 5.2).

5. **δ_p(B/K)** (§5 opening). **Defined** (`PartI/Defect.lean`: `defect`).
   - Places are indexed by embeddings `σ : K → ℂ_p`, with oai-miner's `logSpace` in chart coordinates. This gives the same image dimension as `∏_{v|p} Lie B(K_v)`, by injectivity of `Lie B(K_v) → ∏_{σ|v} Lie B ⊗_σ ℂ_p`.
   - The log space is finite dimensional given Mordell–Weil (`finiteDimensional_defectLogSpace`).
   - Still open: nonnegativity (needs `dim Lie = dim B`, TauCeti `finrank_tangentSpace_eq_dim`), independence of the chart, isogeny invariance, additivity, and `δ_p(Res_{K/ℚ} F) = δ_p(F/K)` (eq:big).

## Prop 7.4 plan (2026-12-22)

The proof was checked line by line and no issue was found. It also works with the span in (7.lincut) taken over the whole field of the local point.

**Done.** `PartI/GenericRank.lean` holds the core, with standard axioms only.
- `le_rank_iff_exists_det_ne_zero`: rank via minors.
- `rank_sum_smul_le`: rank cannot rise under specialization, which is the draft's "by the minors".
- `trdeg_le_of_generic`: let `e₁ … e_d` span `E = Lie H` and let `∑ cₜ eₜ` be generic at `p`. Let `v = log Q` lie in the column span of the ℓ-adic tuple `∑ c'ₜ eₜ`. Then trdeg k(Q, x_ℓ, v) ≤ trdeg k(Q) + d + rank(x_p). With d = dim H and rank(x_p) = r_* = dim B − δ_p, this is the upper bound in the proof. No transcendence basis of x_ℓ is needed.

**Still needed from the abelian-variety side.**
1. Logs as matrices: restrict log functionals `O.R → L` to a finite generating set of `O.R`. Derivations are determined there, by `HasLog.add` and `HasLog.mul`.
2. ~~`log P ∈ Lie H ⊗ L` for `P ∈ H(k)`~~. **Done** in `PartI/TangentIdeal.lean` (`HasLog.eq_zero_of_mem_subvariety`): the log kills every chart function vanishing on `H`.
3. **dim_k T₀H ≤ dim H.** This is smoothness of an abelian subvariety in characteristic 0, i.e. Cartier's theorem. Without it, x_p need not be generic in `T₀H`.
4. ~~Products and relative abelian ZP~~: products and powers are done (oai-miner, `AbelianVarieties/Product*`, `Power*`). Relative ZP is the reviewed field `relativeAbelianZP`, and Lemma 7.3 inside `A` is `lem_zpopen_in`.
6. `H × B := pr₁⁻¹(H)` as a `Subvariety` of `B^s × B`, with `dim = dim H + dim B`. Then `V = {P} × U ⊆ H × B` is closed and irreducible of dimension `e`, and lies in no proper torsion coset of `H × B` when the differences of `U` generate `B`.
7. ~~Cyclic dimension of a multiple~~. **Done** in `PartI/CyclicDim.lean` (`cyclicDim_nsmul`, `cyclicDim_eq`), which also proves `shiftHomeo` and `topologicalKrullDim_le_of_closed_cover`. Still open for the replacement step: `log(n•y) = n•log y` (asked of oai-miner).

Items 3 and 6 would both follow from making a `Subvariety` into a TauCeti `AbelianVariety`, i.e. a reduced closed subgroup scheme that is smooth by `smooth_of_grpObj_of_isAlgClosed_of_isReduced`.
5. Relating `δ_p` (defined in `ℂ_[p]`) to logs in `PadicAlgCl p` (used by (L)).

## What blocks the statement of Thm 5.1

Thm 5.1 quantifies over these objects. None exists yet in our conventions:
1. **Jacobians of curve function fields, with functoriality.** We need `J_X` and `J_n = J_{C_n}` as `SAV.AbVar K`, and the action of the deck group `J_X[p^n]` on `J_n`. Candidates: OAI's `Picard`/`PicVar` (`FunctionFieldBSD/PicardSchemes`, in OAI's `AGp` convention, so a bridge is needed), or an abstract `JacobianData` structure with existence left as `sorry`.
2. **The covers `C_n`.** These are expressible Galois-theoretically with our `Pi1`. The function field of `C_n` is the fixed field of the preimage of `s_p(G_K)` in `π₁ / [Δ,Δ]Δ^{p^n}` (restricted to the pro-p part).
3. **The factors `F_n ⊂ J_n` up to isogeny.** They are cut out by character idempotents of `J_X[p^n]` in `End(J_n) ⊗ ℚ` (TauCeti has `End`), with the retained characters fixed by `ℋ`.
4. **The Tate module `T = T_p J_X`, the collection `ℋ`, and the `p`-rank `f` of the reduction at `v`.** The `p`-rank needs Néron models or reduction of curves; it could be replaced by its étale-quotient characterization `rank T_p(J[p^∞](\bar k_v)^{et})`.

## Jacobian design (decided 2026-12-22)

**Decision.** We use an abstract interface, `Foundations/Jacobian.lean`. `SmoothProjCurve K` is a smooth, proper, geometrically integral scheme of dimension one over `Spec K`. `JacobianData X` is a TauCeti `AbelianVariety K` together with, for every extension `L/K` and every `x₀ ∈ X(L)`, an Abel–Jacobi morphism `X_L → J_L` with TauCeti's `IsAlbanese` property. Existence (`exists_jacobianData`) is a `sorry`.

**Why not a bridge to OAI's `PicCore.Picard`** (`FunctionFieldBSD/PicardSchemes/RepSpec.lean`):
1. It needs a `k`-rational point `x`. Our curves over `K` need not have one, and over `K` the point is exactly what the section conjecture is about. Removing it requires Galois descent.
2. Its representing object is an `AGp` (a group law on the point functor, in OAI's `SchFT`/`Lines` conventions), with only `IsProjective` and `GeometricallyConnected`. Converting it to `SAV.AbVar` needs a `GrpObj` via Yoneda, plus geometric integrality, i.e. smoothness of Pic⁰ of a curve. OAI's statement does not provide the latter.
3. Neither OAI nor TauCeti builds a projective model from a function field. So `Curves/Places.lean`'s function fields still need a model, whichever route we take.

Characterizing `J` by Albanese properties over all extensions with points does not need a `K`-point. It also makes any later construction (OAI's Picard after descent, or a new one) easy to plug in through `IsAlbanese.uniqueUpToIso`.

**Still to add:**
- the function field of `SmoothProjCurve` and its relation to `IsCurveFunctionField`, including existence of a model;
- genus via `H⁰(Ω¹)`, or via TauCeti's `genus` of the function field;
- functoriality of `JacobianData` under finite morphisms of curves, which gives the deck-group action on `J_n`;
- the canonical class, for the normalized map `b_n`.

## Foundations needed (shared, see PLAN.md)

- **Abelian varieties** (oai-miner): local points, logarithms, Mordell–Weil ⊗ `ℚ_p`.
- **Jacobians of curves and covers** (Part I).
- **Galois cohomology:** continuous `H¹`, Kummer maps, local Tate duality, Poitou–Tate. Classical results missing from Mathlib go in `Inputs/Classical.lean`.
- **Local fundamental groups**, and their comparison with global decomposition groups (for Cor 9.4).
