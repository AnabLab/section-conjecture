import SectionConjecture.Standard.SurfaceGroup
import SectionConjecture.PartI.MarkedTests

/-!
# The geometric fundamental group of a curve is a completed surface group

Used for `exists_linearIndependent_smul_geomProP` (item B11 of the Theorem 5.1 work list, #557,
#829; draft `splitglobal.tex` l.92–102), to compute the action of `Δ ⧸ U` on `U^ab` from the
Chevalley–Weil formula for the surface group (`exists_linearIndependent_conj_surfaceGroup`).
-/

namespace SectionConjecture.Standard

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
  sorry

end SectionConjecture.Standard
