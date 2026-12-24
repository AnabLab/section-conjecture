import SectionConjecture.PartI.LocalCovers

/-!
# The local covers are curves (#557, item L1)

Draft §2, `intnorms.tex` l.13–15: "These are geometrically connected curves. Indeed the Abel map
induces an isomorphism on geometric abelianized fundamental groups."
-/

noncomputable section

open AlgebraicGeometry CategoryTheory

namespace SectionConjecture.LocalCover

variable {k : Type} [Field k] {X : SmoothProjCurve k} (𝒥 : X.AbelJacobiSystem) (z : X.Point k)

/-- **`C_N` is a smooth projective geometrically integral curve** (draft §2 l.13–15), for
`char k = 0` and `N ≥ 1`. The projection `C_N → X` is the pullback of `[N] : A → A`, which is
finite étale of degree `N^{2g}` in characteristic zero, so `C_N` is smooth and proper of
dimension one. It is geometrically connected because the Abel map induces an isomorphism
`π₁(X_k̄)^{ab} ≅ π₁(A_k̄)`, so the `A[N]`-torsor `A → A` stays connected when pulled back to
`X_k̄`. For `g = 0`, `A` is trivial and `C_N = X`. -/
theorem exists_smoothProjCurve [CharZero k] {N : ℕ} (hN : 0 < N) :
    ∃ C : SmoothProjCurve k, Nonempty (C.toOver ≅ cover 𝒥 z N) := by
  sorry

end SectionConjecture.LocalCover
