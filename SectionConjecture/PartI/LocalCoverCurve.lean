import SectionConjecture.PartI.LocalCoverDeck
import SectionConjecture.PartI.DiagonalCentre
import SectionConjecture.Standard.LocalCoverConnected
import OAI.NumberTheory.ShaAV.Pow.Etale
import OAI.ArithmeticGeometry.OrdinaryLocus.Openness.IntegralDimension
import OAI.AlgebraicGeometry.FormalGeometry.Completion.SmoothGeometricIntegrality

/-!
# The local covers are curves (#557, item L1)

Draft §2, `intnorms.tex` l.13–15: "These are geometrically connected curves. Indeed the Abel map
induces an isomorphism on geometric abelianized fundamental groups."

The projection `C_N → X_k` is the base change of `[N] : A → A`, which is finite étale and
surjective in characteristic zero (`SAV.AbVar.times_etale`, `SAV.AbVar.times_surj`). So `C_N` is
smooth and proper over `k`, of dimension one like `X_k`. Geometric connectedness is the standard
result `Standard.geometricallyConnected_pullback_mulBy`, for the Albanese property of the Abel
map; for a smooth proper scheme over a field it gives geometric integrality.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory Limits

namespace SectionConjecture.LocalCover

variable {K : Type} [Field K] {X : SmoothProjCurve K} (𝒥 : X.AbelJacobiSystem)
  {k : Type} [Field k] [Algebra K k] (z : X.Point k)

variable (k) in
/-- `[N]` is openai/math's multiplication by `N` on `A`. -/
theorem mulMap_eq_times (N : ℕ) : mulMap 𝒥 k N = (ofTC (jac 𝒥 k)).times N := by
  have h := comp_mulMap k 𝒥 (𝟙 (jac 𝒥 k).toOver) N
  rw [Category.id_comp] at h
  exact h

/-- The square `C_N → A`, `C_N → X_k`, `[N]`, `ι` of schemes is a pullback. -/
theorem isPullback_left (N : ℕ) :
    IsPullback (toJac 𝒥 z N).left (toCurve 𝒥 z N).left (mulMap 𝒥 k N).left
      (abelEmbedding 𝒥 z).left :=
  ((IsPullback.of_hasPullback (abelEmbedding 𝒥 z) (mulMap 𝒥 k N)).map (Over.forget _)).flip

/-- The structure map of `C_N` factors through `X_k`. -/
theorem toCurve_left_comp (N : ℕ) :
    (toCurve 𝒥 z N).left ≫ (X.baseChange k).hom = (cover 𝒥 z N).hom :=
  Over.w (toCurve 𝒥 z N)

/-- An étale morphism is locally quasi-finite. openai/math proves this as
`etale_locallyQuasiFinite` in
`OAI.AlgebraicGeometry.IntersectionTheory.ProjectionFormula.Proper.EtaleRestriction`, whose
imports include four openai/math modules that no dependency cache holds. -/
theorem locallyQuasiFinite_of_etale {X Y : Scheme} (f : X ⟶ Y)
    [Etale f] : LocallyQuasiFinite f := by
  refine ⟨fun {U} hU {V} hV e => ?_⟩
  let := (f.appLE U V e).hom.toAlgebra
  have := (Etale.etale_appLE (f := f) hU hV e).toAlgebra
  exact inferInstanceAs (Algebra.QuasiFinite Γ(Y, U) Γ(X, V))

section Finite

variable [CharZero k] {N : ℕ}

/-- In characteristic zero, `C_N → X_k` is étale for `N ≥ 1`: it is a base change of `[N]`. -/
theorem etale_toCurve (hN : 0 < N) : Etale (toCurve 𝒥 z N).left := by
  have : Etale (mulMap 𝒥 k N).left := by
    rw [mulMap_eq_times]
    exact SAV.AbVar.times_etale _ hN
  exact MorphismProperty.of_isPullback (isPullback_left 𝒥 z N) this

/-- In characteristic zero, `C_N → X_k` is finite for `N ≥ 1`: it is proper and étale. -/
theorem isFinite_toCurve (hN : 0 < N) : IsFinite (toCurve 𝒥 z N).left := by
  have : IsProper (mulMap 𝒥 k N).left := by
    rw [mulMap_eq_times]
    exact SAV.AbVar.times_proper _ N
  have : IsProper (toCurve 𝒥 z N).left :=
    MorphismProperty.of_isPullback (isPullback_left 𝒥 z N) this
  have : Etale (toCurve 𝒥 z N).left := etale_toCurve 𝒥 z hN
  have : LocallyQuasiFinite (toCurve 𝒥 z N).left := locallyQuasiFinite_of_etale _
  exact IsFinite.of_isProper_of_locallyQuasiFinite _

/-- `C_N → X_k` is surjective for `N ≥ 1`: it is a base change of `[N]`. -/
theorem surjective_toCurve (hN : 0 < N) : Surjective (toCurve 𝒥 z N).left := by
  have : Surjective (mulMap 𝒥 k N).left := by
    rw [mulMap_eq_times]
    exact SAV.AbVar.times_surj _ hN
  exact MorphismProperty.of_isPullback (isPullback_left 𝒥 z N) this

end Finite

open OAI.AlgebraicGeometry.FormalGeometry.Completion.SmoothGeometricIntegrality.Construction
  OAI.ArithmeticGeometry.OrdinaryLocus.Openness.IntegralDimension.Construction

/-- **`C_N` is a smooth projective geometrically integral curve** (draft §2 l.13–15), for
`char k = 0` and `N ≥ 1`. Here `X` is a curve over `K ⊆ k` and `C_N` covers `X_k`; the draft has
`K = k`. The projection `C_N → X_k` is the pullback of `[N] : A → A`, which is
finite étale of degree `N^{2g}` in characteristic zero, so `C_N` is smooth and proper of
dimension one. It is geometrically connected because the Abel map induces an isomorphism
`π₁(X_k̄)^{ab} ≅ π₁(A_k̄)`, so the `A[N]`-torsor `A → A` stays connected when pulled back to
`X_k̄`. For `g = 0`, `A` is trivial and `C_N = X_k`. -/
theorem exists_smoothProjCurve [CharZero k] {N : ℕ} (hN : 0 < N) :
    ∃ C : SmoothProjCurve k, Nonempty (C.toOver ≅ cover 𝒥 z N) := by
  let Y := X.baseChangeModel k
  have : Smooth (X.baseChange k).hom := Y.smooth
  have : IsProper (X.baseChange k).hom := Y.proper
  have : Etale (toCurve 𝒥 z N).left := etale_toCurve 𝒥 z hN
  have : IsFinite (toCurve 𝒥 z N).left := isFinite_toCurve 𝒥 z hN
  have : Surjective (toCurve 𝒥 z N).left := surjective_toCurve 𝒥 z hN
  have : Smooth (cover 𝒥 z N).hom := by
    rw [← toCurve_left_comp]
    infer_instance
  have : IsProper (cover 𝒥 z N).hom := by
    rw [← toCurve_left_comp]
    infer_instance
  have : GeometricallyConnected (cover 𝒥 z N).hom :=
    Standard.geometricallyConnected_pullback_mulBy Y z (jac 𝒥 k) (abelEmbedding 𝒥 z)
      (𝒥.isAlbanese k z) hN
  have : GeometricallyIntegral (cover 𝒥 z N).hom :=
    proper_smooth_geometricallyIntegral_of_geometricallyConnected _
  have hdim : topologicalKrullDim (cover 𝒥 z N).left = 1 :=
    (topologicalKrullDim_eq_of_integral_surjective (toCurve 𝒥 z N).left).trans Y.dim_eq_one
  exact ⟨{ toOver := cover 𝒥 z N, dim_eq_one := hdim }, ⟨Iso.refl _⟩⟩

end SectionConjecture.LocalCover
