import SectionConjecture.Standard.GeometricPi1.Assembly
import SectionConjecture.Standard.GeometricPi1.RiemannExistence
import SectionConjecture.Standard.GeometricPi1.RiemannSurface
import SectionConjecture.Standard.GeometricPi1.SurfaceQuotients
import SectionConjecture.Standard.PuncturedLineBaseChange
import SectionConjecture.Standard.SurfaceGroup
import SectionConjecture.PartI.MarkedTests

/-!
# The geometric fundamental group of a curve is a completed surface group

Used for `exists_linearIndependent_smul_geomProP` (item B11 of the Theorem 5.1 work list, #557,
#829; draft `splitglobal.tex` l.92–102), to compute the action of `Δ ⧸ U` on `U^ab` from the
Chevalley–Weil formula for the surface group (`exists_linearIndependent_conj_surfaceGroup`).
-/

namespace SectionConjecture.Standard

open AlgebraicGeometry OAI.NumberTheory.Transcendence

variable {K F : Type} [Field K] [Field F] [Algebra K F]

/-- **Standard result.** The geometric étale fundamental group of a curve of genus `g` over a
field of characteristic zero is the profinite completion of the surface group `Γ_g`: for
`F/K` the function field of a curve `X` of genus `g`, `Δ_X = ker (π₁(X) → G_K)` is isomorphic,
as a topological group, to `Γ̂_g`. Here `Δ_X = Gal(Ω_X / F·K̄)` is the étale fundamental group of
the smooth projective curve `X_{K̄}` (SGA 1, Exp. V, Prop. 8.2, as in `Pi1`), which has genus
`g` as `K` is algebraically closed in `F` and of characteristic zero.

A. Grothendieck, *Revêtements étales et groupe fondamental* (SGA 1), LNM 224, 1971, Exp. XII,
Cor. 5.2 (over `ℂ`, `π₁` of `X` is the profinite completion of the topological fundamental group
of the Riemann surface `X(ℂ)`, which is `Γ_g`), with Exp. X, Cor. 1.8 (invariance of `π₁` of a
proper curve under extension of algebraically closed base fields) for the passage from `K̄` to
`ℂ` through a finitely generated field of definition; see also Exp. XIII, Cor. 2.12.

Searched Mathlib, TauCeti, openai/math and the dependencies about fundamental groups (`pi1`,
`tempered-fundamental-groups`, `orbicurve-cores`, `belyi`, `iut`) for étale or Galois
fundamental groups of curves and for surface groups: none relates them. Mathlib has the
profinite completion (`ProfiniteGrp.completion`). -/
theorem nonempty_continuousMulEquiv_completion_surfaceGroup [CharZero K]
    (hF : IsCurveFunctionField K F) :
    Nonempty ((pi1Res K F).ker ≃ₜ*
      ProfiniteGrp.ProfiniteCompletion.completion (GrpCat.of (SurfaceGroup (genus K F)))) := by
  -- It is enough to compare finite quotients, for curves over countable constants `k ⊆ ℂ`. There the
  -- finite quotients of `Δ` are those of the fundamental group of `X(ℂ)` (Riemann existence), and
  -- a triangulation of `X(ℂ)` gives them by counting homomorphisms to finite groups.
  refine GeometricPi1.nonempty_continuousMulEquiv_of_countable hF fun k L _ _ _ _ _ _ hL ↦ ?_
  obtain ⟨σ⟩ := nonempty_ringHom_complex_of_countable k
  obtain ⟨X, ηX, hηX⟩ := hL.exists_smoothProjCurve_of_perfectField
  let s := Sp.pt σ
  have := Analytic.CManifold.slc ((GeometricPi1.sft X).pt s)
  have : CompactSpace ((GeometricPi1.sft X).pt s) := (GeometricPi1.sft X).π.compactSpace_an s
  have hdim : Analytic.PureDim ((GeometricPi1.sft X).pt s) 1 := by
    have := GeometricPi1.connectedSpace_sft (X := X)
    have h1 (x) : (GeometricPi1.sft X).π.rdim x = 1 := by
      exact_mod_cast ((GeometricPi1.sft X).π.rdim_eq_dim x).trans X.dim_eq_one
    exact fun x ↦ h1 _ ▸ (GeometricPi1.sft X).π.hasDim_an x
  obtain ⟨ι, _, m, P, h⟩ := GeometricPi1.exists_isTriangulation hdim
  obtain ⟨x⟩ : Nonempty ((GeometricPi1.sft X).pt s) := inferInstance
  have : Nonempty ι := ⟨(h.presents.surj x).choose⟩
  obtain ⟨g, hg⟩ := h.exists_surjective_iff x
  exact ⟨g, fun Q _ _ ↦
    (GeometricPi1.isUnramifiedQuotient_iff_fundamentalGroup hL X ηX hηX s x Q).trans (hg Q)⟩

end SectionConjecture.Standard
