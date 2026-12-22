# Foundations inventory (dependencies already in `.lake/packages`)

Surveyed 2026-12-22. Paths are relative to `.lake/packages/`. OAI requires TauCeti, AINTLIB and ClassFieldTheory, so all of them are importable. Directories with no `sorry`/`axiom`:
- TauCeti: ContCohomology, Chebotarev, AbelianVariety, FieldTheory, Profinite (no sorry, but much of TauCeti does **not build** against our Mathlib; only its 99 modules imported by our project are built. See the corrections in the table);
- OAI: ShaAV, FunctionFieldBSD, ZilberPink;
- pi1.

`elliptic-curves` has sorries and axioms; avoid it.

| Need (draft use) | Status | Where |
|---|---|---|
| Chebotarev (§§5, 8, 9) | exists | AINTLIB `projects/Chebotarev/CebotarevDensity/Main.lean` (`Chebotarev.chebotarev_density`: Dirichlet density, L/K number fields, plus `density_split_completely`); TauCeti `NumberTheory/Chebotarev/Density/Chebotarev.lean` (`hasDirichletDensity_frobeniusPrimeSet`) and a ψ-form for natural density |
| Continuous cohomology, inflation–restriction, Shapiro (§§5, 8, 9) | partial | **Correction (2026-12-22 survey):** TauCeti's checkout targets a newer Mathlib, and at least ~2000 of its modules do not build against ours. `shapiroIso`, `LongExact` and the whole `Topology/Algebra/Group/Profinite/**` tree are broken (chokepoint `Topology/Algebra/Group/Quotient/Basic.lean:162`). Unverified but unflagged: `ContCohomology.H1` (`LowDegree.lean:664`), `explicitInfRes_exact` (`Inflation/Basic.lean:350`). Mathlib's `ContCohomology` is only the definition, functoriality and H⁰ |
| Galois Kummer maps (§§8, 9) | partial | TauCeti `kummerIso` and `hilbert90` are **broken** against our Mathlib. Usable: Mathlib `KummerExtension.lean` and `GroupCohomology/Hilbert90.lean` (finite extensions); ClassFieldTheory `Lean4/GaloisCohomology/Kummer/*` (field-theoretic, no H¹) |
| Kummer, Selmer and Sha for abelian varieties (§9) | exists | OAI `ShaAV/Statement/Selmer.lean`, `ShaAV/Selmer/Finite.lean` (`kummerQuot_injective`), `ShaAV/Comparator.lean` (`finite_tateShafarevich`) |
| Mordell–Weil (§§5–9) | exists | OAI `ShaAV/Finiteness.lean` `SAV.mordellWeil` (`Module.Finite ℤ (A.Point K)` for number fields K/k) |
| Local Tate duality, Poitou–Tate, Euler characteristic, finiteness of H^i(G_{K,S}) (§5, Lemmas 5.2–5.3) | **absent** | only partial results: TauCeti `NumberTheory/ClassFieldTheory/FiniteCohomology.lean` (H⁰, H¹ finite, local), abstract duality maps in TauCeti `Cup/Duality`, local Brauer invariant. OAI's `PoitouTate/` directory contains only low-degree plumbing |
| Jacobians / Pic⁰ (§§5–9) | partial | OAI `FunctionFieldBSD/PicardSchemes/{RepSpec,Rep,Project}.lean`: `Picard` (Pic⁰ representable for smooth projective geometrically connected X), `JacobianRetract`, `PicVar`, all in OAI's `AGp` convention. TauCeti has `IsAlbanese` (universal property only) and a formal Abel–Jacobi map on divisor classes |
| Abelian varieties: dim, Hom, base change, isogeny, products, tangent space | exists | TauCeti `AlgebraicGeometry/AbelianVariety/` (same fields as `SAV.AbVar`; bridge in `SectionConjecture/Foundations/AbVarBridge.lean`) |
| Abelian subvarieties, torsion cosets (Lemma 7.3) | **absent** for `AbVar` | OAI `ShaAV/Poincare/Sub.lean` covers only the ℂ-coordinate model `SAV.AV` |
| Weil restriction (Prop 7.2, eq:big) | exists | OAI `FunctionFieldBSD/WeilRestriction/` (`WeilTheory`, `AGp` convention) |
| Tate modules | partial | OAI `ShaAV/Statement/SelmerAlgebra.lean` (`Tp`, `Vp` of an abelian group) |
| p-adic logarithm on abelian varieties (§§5–7) | **absent** | elliptic curves only, in the sorry-bearing `elliptic-curves` package; oai-miner's `HasLog` interface needs `exists_hasLog` |
| Genus, Riemann–Hurwitz (Lemma 7.1) | partial | TauCeti's function-field `genus` and `hurwitz_genus_formula` are **broken** against our Mathlib (chokepoint `FunctionField/ConstantField.lean:129`). Built and usable: TauCeti scheme genus `AlgebraicGeometry.Scheme.genus` (`Cohomology/Genus.lean:64`). belyi `Belyi.CurveField.Divisor.deg_canonicalDiv_algebraMap` (`Belyi/CurveField/Hurwitz.lean:188`, no sorry, our Mathlib pin) is Hurwitz in canonical-divisor form for curves over number fields, so a bridge is needed |
| Étale π₁ | partial | pi1 `FundamentalGroup/Galois.lean` (Galois category of finite étale covers), `Orbicurve/GaloisPi1.lean`. No homotopy exact sequence, no Galois sections, no smooth projective model of a function field |
| Iwasawa algebras, Ore localization (Lemma 5.2) | partial | TauCeti `.../Profinite/CompletedGroupAlgebra/Basic.lean`; Mathlib `RingTheory/OreLocalization` |
| p-adic Lie groups, uniform pro-p groups, Lazard (Lemma 5.2, Thm 5.1) | **absent** | — |
| Abelian Zilber–Pink (Lemma 7.3) | **absent** | OAI ZilberPink covers only complex mixed Shimura varieties (degree bounds). This must be an `OpenAIInputs` field |
| p-adic section conjecture (Cor 9.4) | **absent** (`OpenAIInputs.pAdicSection`) | OAI CONTENTS item 019 has no Lean |

## Largest gaps

In order of how much of Part I each blocks:
1. **Global duality (Poitou–Tate, local Tate duality, Euler characteristic).** Thm 5.1 (via Lemma 5.3) and §§8–9 depend on it.
2. **The p-adic logarithm on abelian varieties over finite extensions of ℚ_p.** This is `exists_hasLog`. Without it, (L) and δ_p are vacuous.
3. **p-adic Lie theory.** Lemma 5.2 needs uniform groups and the graded group ring.
4. **Torsion cosets for `AbVar`.** Needed to state the abelian ZP input.
5. **Jacobians in our conventions.** Needed for curves over number fields and the covers `C_n` with their Jacobians `J_n`, perhaps via OAI's `Picard`.
