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
| Jacobians / Pic⁰ (§§5–9) | partial: existence proved, Abel–Jacobi absent | OAI `FunctionFieldBSD/PicardSchemes/RepSpec.lean:16` `PicCore.Picard` (Pic⁰ of a smooth projective geometrically connected X over **any** field, with a point, is represented by a projective geometrically connected `AGp`). Its instance `PicCore.picard` (`Rep.lean:118`) is fully discharged (`FPQC.proof`, `WeilTheory`, `Resolution`). Missing: dim = genus, the Abel–Jacobi map, the Albanese property, and the bridge `AGp` ↔ `SAV.AbVar` (`AGp.covered`, `MixedTate/AV/CoverageProper.lean:46`; `abVar_iff_of_field`). So `ClassicalInputs.jacobians` should shrink to the missing part |
| Abelian varieties: dim, Hom, base change, isogeny, products, tangent space | exists | TauCeti `AlgebraicGeometry/AbelianVariety/` (same fields as `SAV.AbVar`; bridge in `SectionConjecture/Foundations/AbVarBridge.lean`) |
| Abelian subvarieties, torsion cosets (Lemma 7.3) | **done** in this project | `AbelianVarieties/Cosets.lean`, `Cyclic.lean`, `Subvariety/*` |
| Weil restriction (Prop 7.2, eq:big) | exists (bridge needed) | OAI `FunctionFieldBSD/WeilRestriction/`: `WeilTheory` with proved instance (`Representation.lean:149`), `WeilRes.proper`/`geo` (`Abelian.lean`), `WeilRes.smooth`, `bijective_pt` (`Point.lean:23`). Route: `AGp.covered` → restrict → `abVar_iff_of_field` |
| Tate modules | exists (small bridge) | OAI `AbelianScheme/TateComparison/Add.lean:87` `Tate.Module` (generic, functorial `Tate.map`), `schemeTateModule` (:117) applies to `A.sch`; finite freeness `FiniteGeneration.Tate.finite_of_finite_torsion` with inputs from `SAV.PowAPI`; rank 2g via `HasProjectiveModel` + `TorusKit` + `PowAPI.desc` (bridge). T_ℓШ = 0 follows from `finite_tateShafarevich` |
| p-adic logarithm on abelian varieties (§§5–7) | **done** in this project | oai-miner, `AbelianVarieties/Local/*` (`exists_hasLog`, `HasLog.add_point`, `HasLog.nsmul`) |
| Genus, Riemann–Hurwitz (Lemma 7.1) | **done** for function fields | `Curves/Hurwitz.lean`: `exists_two_mul_genus_sub_two_eq`, `genus_le_genus`, `two_le_genus_of_finite`, `finrank_eq_one_of_genus_le`, for `IsCurveFunctionField` and our `genus`, over any field of characteristic zero. It comes from weil-curves' `riemannHurwitz`, ported to `Ported/WeilCurves/`. belyi alone is not enough because it has no deg K = 2g − 2. Older notes: | TauCeti's function-field `genus` and `hurwitz_genus_formula` are **broken** against our Mathlib (chokepoint `FunctionField/ConstantField.lean:129`). Built and usable: TauCeti scheme genus `AlgebraicGeometry.Scheme.genus` (`Cohomology/Genus.lean:64`). belyi `Belyi.CurveField.Divisor.deg_canonicalDiv_algebraMap` (`Belyi/CurveField/Hurwitz.lean:188`, no sorry, our Mathlib pin) is Hurwitz in canonical-divisor form for curves over number fields, so a bridge is needed |
| Étale π₁ | partial | pi1 `FundamentalGroup/Galois.lean` (Galois category of finite étale covers), `Orbicurve/GaloisPi1.lean`. No homotopy exact sequence, no Galois sections, no smooth projective model of a function field |
| Iwasawa algebras, Ore localization (Lemma 5.2) | partial | TauCeti `.../Profinite/CompletedGroupAlgebra/Basic.lean`; Mathlib `RingTheory/OreLocalization` |
| p-adic Lie groups, uniform pro-p groups, Lazard (Lemma 5.2, Thm 5.1) | **absent** | — |
| Chebotarev (OAI) | exists | OAI `Transcendence/PeriodRelations/Frobenius/Chebotarev.lean:51` `Chebot` (natural density, conjugacy-stable subsets of finite quotients of `GK K`, K ⊂ ℂ), proved via `Chebot.of_hypotheses` with `CFT.Reciprocity.assembled`, `Thesis.LTheory.assembled`; absolute case `BSD.C04.ChebotarevFill.chebotarev` |
| Hermite–Minkowski with ramification in S | exists (small bridge) | Mathlib `NumberField.finite_of_discr_bdd`; OAI `ShaAV/Twist/Cost.lean` `SAV.rdLog_of_controlled`, `Twist/Splitting.lean:41` `SAV.exists_container` (one number field containing all fields of bounded degree ramified only over fixed primes) |
| Generic H¹/H² of topological G-modules | exists | OAI `Transcendence/PeriodRelations/PoitouTate/{FirstCohomology,SecondCohomology,CoefficientMaps}.lean` (no Poitou–Tate theorem despite the name); `NumberTheory/ShaCohomology.lean` bridges Mathlib's `continuousCohomology` to crossed homomorphisms |
| Riemann–Hurwitz (OAI, belyi) | partial | OAI `NumberTheory/Vojta/Unbounded/Four/FunctionField/` `FunctionFieldTheory.hurwitz` (maps to ℙ¹ over ℚ̄ only), proved by `finish` (`Hurwitz.lean:282`); belyi `deg_canonicalDiv_algebraMap` (general finite extensions over number fields, canonical-divisor form; needs deg K = 2g − 2) |
| Bogomolov homotheties | **absent** | OAI's Mumford–Tate theorem (next row) gives scalars in the Zariski closure of the Galois image, not an open group of scalars in the image itself |
| Faltings' theorems on Tate modules over number fields | derivable | not stated for Tate modules, but OAI `NumberTheory/Transcendence/MumfordTate/Spec/Claim.lean` `Theorem`, proved as `Theorem.assembled` in `Proofs/PeriodComparison.lean`, gives semisimplicity of the étale cohomology of smooth projective varieties over finitely generated fields, and the Mumford–Tate group. Goals in `SectionConjecture/Standard/Faltings.lean` |
| Galois sections of π₁, decomposition maps G_{K_v} → G_K | **absent** (OAI has `Arith/Local/Pointed.lean` `decompAt`, `inertiaAt` inside G_ℚ) | — |
| Abelian Zilber–Pink (Lemma 7.3) | **absent** | OAI ZilberPink covers only complex mixed Shimura varieties (degree bounds). This must be an `OpenAIInputs` field |
| p-adic section conjecture (Cor 9.4) | **absent** (`OpenAIInputs.pAdicSection`) | OAI CONTENTS item 019 has no Lean |

## Largest gaps (updated 2026-12-22 after the OAI and non-OAI surveys)

No dependency proves these. (This list is from the start of the project. The classical results that the proof ended up using are now proved in this project, and the main theorem no longer assumes any.)
1. **Global duality (Poitou–Tate, local Tate duality, local and global Euler characteristic).** Thm 5.1 (via Lemma 5.3) and §§8–9.
2. **p-adic Lie theory (Lazard, uniform groups).** Lemma 5.2, Thm 5.1.
3. **Bogomolov's homothety theorem.** Lemma 8.1.
4. **Abel–Jacobi and the Albanese property of the Jacobian.** Existence of Pic⁰ comes from OAI.
5. **Galois sections and decomposition groups for curves over number fields.** Our own `Curves/Pi1.lean` must grow; this is infrastructure, not an input.

Derivable with bridges, so not inputs: Kummer/Selmer/Sha/Mordell–Weil, Weil restriction, Chebotarev, Hermite–Minkowski, Tate modules, and Riemann–Hurwitz (done: `Curves/Hurwitz.lean`).
