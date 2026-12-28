import SectionConjecture.LogBound.GeneratingLine.OrderedFormula
import SectionConjecture.LogBound.GeneratingLine.LowerControl

/-!
# Ordering a simultaneous family of cusp directions

Lift the parameters by two coordinates, order the holes there and
return the formula in the original space. The two extra factors of
the denominator record exactly the extra exclusions away from zero.
-/

set_option autoImplicit false
noncomputable section
open Polynomial

namespace SectionConjecture.LogBound.SeedEstimates.GeneratingLine.TwoAxes

variable {ι F R : Type} [Field F] [Algebra F ℂ] [CommRing R]
local notation "σ₀" => (algebraMap F ℂ)
variable (z : ι → Bool)

def liftParameters (f : MvPolynomial ι F →+* R) :
    MvPolynomial (Bool ⊕ ι) F →+* R :=
  f.comp (MvPolynomial.aeval (up z (MvPolynomial.X (R := F)))).toRingHom

theorem specialize {π : R →+* ℂ} {f : MvPolynomial ι F →+* R} {x : ι → ℂ}
    (h : π.comp f = (MvPolynomial.aeval x).toRingHom) :
    π.comp (liftParameters z f) = (MvPolynomial.aeval (up z x)).toRingHom := by
  rw [liftParameters, ← RingHom.comp_assoc, h]
  have eq : (fun i => MvPolynomial.aeval x (up z (MvPolynomial.X (R := F)) i)) = up z x := by
    funext i
    cases i with
    | inl => exact map_zero _
    | inr i => cases hi : z i <;> simp [up, hi]
  apply RingHom.ext
  intro p
  change MvPolynomial.aeval x (MvPolynomial.aeval (up z (MvPolynomial.X (R := F))) p) = _
  rw [MvPolynomial.comp_aeval_apply, eq]
  rfl

variable [Fintype ι] [IsDomain R]

/-- The permitted positions and the comparison loops use a single formula,
including when the list of cusps is empty. -/
theorem ordered_many (dense : DenseRange σ₀)
    (c v : ι → F) (hv : ∀ i, z i = true → v i = 1)
    (K : Set (ι → ℂ)) (hK : IsCompact K) (h₀ : ∀ b ∈ K, ∀ i, z i = true → b i = 0)
    (x : ι → ℂ) (hx : ∀ i, z i = true → x i = 0)
    (p : MvPolynomial ι F) (face : MvPolynomial.aeval x p ≠ 0)
    (aux : (∀ i, z i = true → (σ₀ ∘ c) i ≠ 0) ∧ MvPolynomial.aeval (σ₀ ∘ c) p ≠ 0)
    {J : Type} [Finite J] (γ : J → Path (σ₀ ∘ c) (σ₀ ∘ c)) (ε : ℝ) (hε : 0 < ε)
    (f : MvPolynomial ι F →+* R) (π : R →+* ℂ)
    (hπ : π.comp f = (MvPolynomial.aeval x).toRingHom) :
    ∃ (Q : Formula c v) (d : R[X]) (o : Ordering π d), Shadows Q K γ ε ∧
      ∀ (s : o.T →+* ℂ) (b : ι → ℂ),
        (s.comp o.incl).comp f = (MvPolynomial.aeval b).toRingHom →
        (∀ i, z i = true → b i = 0) → ∀ w : ℂ, (∀ a ∈ o.line.holes, w ≠ s a) ↔
          w ≠ 0 ∧ aeval w Q.D ≠ 0 ∧ (∀ i, z i = true → Q.atPoint b w i ≠ 0) ∧
          MvPolynomial.aeval (Q.atPoint b w) p ≠ 0 := by
  obtain ⟨δ, hδ, close⟩ := collapse_control z γ hε
  have centre : chartOpen left right (test z p) (σ₀ ∘ center c) := by
    rw [test_open]
    have id : collapse z (σ₀ ∘ center c) = σ₀ ∘ c := by
      funext i
      cases h : z i <;> simp [collapse, h, left, center]
    rw [id]
    exact ⟨by simp [center, left], by simp [center, right], aux⟩
  obtain ⟨P, _, _, o, sh, -, -, -, -, -, eq⟩ :=
    ordered_formula dense (center c) (jet z v) _ ((hK.insert x).image (continuous_up z))
      (up z x) left right (by simp [left, right]) rfl rfl rfl rfl
      (test z p) ((test_up z p hx).mpr face) centre (track γ) δ hδ
      (liftParameters z f) π (specialize z hπ)
  refine ⟨lower z hv P, _, o, lower_shadows z hv P γ h₀ close sh, ?_⟩
  intro s b hs hb w
  rw [eq s _ (specialize z hs), Formula.onFace_eq (show up z b left = 0 from rfl)
    (show up z b right = 0 from rfl)]
  exact and_congr_right fun hw => lower_open z hv P p b hb w hw

end SectionConjecture.LogBound.SeedEstimates.GeneratingLine.TwoAxes
