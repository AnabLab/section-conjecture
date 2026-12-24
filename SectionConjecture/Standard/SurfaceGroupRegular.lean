import SectionConjecture.PartI.ArithmeticGroups
import TauCeti.Topology.Algebra.Group.TopologicalAbelianization

/-!
# Chevalley–Weil for the geometric pro-`p` fundamental group

A standard result for item B11 of the Theorem 5.1 work list (#557, #829). In §5 of the draft
(`splitglobal.tex` l.92–102): "A geometric pro-`p` surface group of genus at least two has
trivial center. Otherwise a nontrivial central element survives in a finite quotient, acting
trivially on the rational first homology of the open kernel. But this homology contains the
regular representation."

For an open normal subgroup `U` of `Δ = GeomProP K F p`, the finite group `Δ ⧸ U` acts on the
topological abelianization `U^ab` by conjugation. This is TauCeti's instance
`TopologicalAbelianization.instMulDistribMulActionQuotient`, with `(g : Δ ⧸ U) • [u] = [g u g⁻¹]`
(`TopologicalAbelianization.mk_smul_mk`). `U^ab` is the first homology with `ℤ_p` coefficients
of the étale cover of `X_{K̄}` with group `Δ ⧸ U`. For a curve of genus `g ≥ 1` the
Chevalley–Weil formula `ℚ_p ⊗ U^ab ≅ ℚ_p² ⊕ ℚ_p[Δ ⧸ U]^{2g−2}` holds.
`exists_linearIndependent_smul_geomProP` states its consequence that `U^ab` contains a free
`ℤ[Δ ⧸ U]`-module of rank `2g − 2`. For `g ≥ 2` it contains the regular representation, and so
`Δ` has trivial centre (`center_geomProP_eq_bot`).
-/

namespace SectionConjecture.Standard

variable {K F : Type} [Field K] [CharZero K] [Field F] [Algebra K F]

/-- **Standard result.** Chevalley–Weil for the geometric pro-`p` fundamental group. Let `F/K`
be the function field of a curve `X` of genus `g` over a field of characteristic zero, `p` a
prime and `Δ = GeomProP K F p` the maximal pro-`p` quotient of `Δ_X = π₁(X_{K̄})`. Let `U` be an
open normal subgroup of `Δ`, and let `Δ ⧸ U` act on `U^ab` by conjugation. Then there are
`x₁, …, x_{2g−2} ∈ U^ab` (none if `g ≤ 1`) whose translates `γ • xᵢ`, `γ ∈ Δ ⧸ U`, are linearly
independent over `ℤ`: `U^ab` contains a free `ℤ[Δ ⧸ U]`-module of rank `2g − 2`. So for `g ≥ 2`
the representation of `Δ ⧸ U` on `ℚ_p ⊗ U^ab` contains the regular representation.

For `g ≥ 1` this follows from the Chevalley–Weil formula
`ℚ_p ⊗ U^ab ≅ ℚ_p² ⊕ ℚ_p[Δ ⧸ U]^{2g−2}`: take for the `xᵢ` the generators of the regular
summands, multiplied by a power of `p` so that they lie in the lattice `U^ab` (which is torsion
free). The formula comes from the topological one.
* For a finite group `G` acting freely by automorphisms on a compact Riemann surface `Y` whose
  quotient has genus `g ≥ 1`, `H₁(Y, ℚ) ≅ ℚ² ⊕ ℚ[G]^{2g−2}`: `H₀` and `H₂` are trivial
  representations, and by the Lefschetz fixed point formula the character of `H₀ − H₁ + H₂` is
  `2 − 2g` times the regular character. C. Chevalley and A. Weil, *Über das Verhalten der
  Integrale 1. Gattung bei Automorphismen des Funktionenkörpers*, Abh. Math. Sem. Hamburg 10
  (1934), 358–361. For the surface group `Γ` of genus `g` and `N ◁ Γ` of finite index this says
  `ℚ ⊗ N^ab ≅ ℚ² ⊕ ℚ[Γ ⧸ N]^{2g−2}`. W. Gaschütz, *Über modulare Darstellungen endlicher
  Gruppen, die von freien Gruppen induziert werden*, Math. Z. 60 (1954), 274–286, proves the
  analogue for free groups; the surface-group version is classical.
* `Δ_X` is the profinite completion of `Γ`: A. Grothendieck, SGA 1, Exposé X, Corollaire 3.10
  (the fundamental group of a curve is the completion of a surface group). So `Δ` is the
  pro-`p` completion `Γ^(p)`, and `U` is the closure of the preimage `N` of `U` in `Γ`, a normal
  subgroup of `p`-power index with `Γ ⧸ N = Δ ⧸ U`.
* For `N ◁ Γ` of `p`-power index, the closure of `N` in `Γ^(p)` is `N^(p)` (a normal subgroup of
  `p`-power index of `N` contains one of `Γ`), and `(N^(p))^ab = N^ab ⊗ ℤ_p`, as `N^ab` is
  finitely generated. So `U^ab = N^ab ⊗ ℤ_p` as a module over `Γ ⧸ N = Δ ⧸ U`.

Searched Mathlib, TauCeti, openai/math (also `preprints/`), the other dependencies about
fundamental groups (`pi1`, `tempered-fundamental-groups`, `orbicurve-cores`, `belyi`, `iut`) and
this project for surface groups, Demushkin groups, Chevalley–Weil, Gaschütz's theorem and
regular representations. TauCeti has Demushkin groups and their open subgroups
(`TauCeti.IsDemushkin.openSubgroup`, `TauCeti.IsDemushkin.demushkinRank_openSubgroup`), the
relation module of a presentation (`TauCeti.MonoidAlgebra.relationModule`) and the action of
`Δ ⧸ U` on `U^ab` used here, but not the structure of `U^ab` as a module. No dependency has
surface groups or relates étale fundamental groups of curves to them. -/
theorem exists_linearIndependent_smul_geomProP (hF : IsCurveFunctionField K F) (p : ℕ)
    [Fact p.Prime] (U : Subgroup (GeomProP K F p)) [U.Normal]
    (hU : IsOpen (U : Set (GeomProP K F p))) :
    ∃ x : Fin (2 * genus K F - 2) → TopologicalAbelianization U,
      LinearIndependent ℤ fun i : Fin (2 * genus K F - 2) × (GeomProP K F p ⧸ U) ↦
        Additive.ofMul (i.2 • x i.1) := by
  sorry

end SectionConjecture.Standard
