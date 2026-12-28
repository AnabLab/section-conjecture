import SectionConjecture.LogBound.GeneratingLine.Reduced
import SectionConjecture.LogBound.GeneratingLine.LineExtension
import SectionConjecture.LogBound.GeneratingLine.LineHoles

/-! A reduced equation for the complement over the ground field. -/

set_option autoImplicit false

noncomputable section
open scoped unitInterval
open Polynomial

namespace SectionConjecture.LogBound.SeedEstimates.GeneratingLine

variable {E : Type} [Field E] [Algebra E ℂ] {ι : Type} [Fintype ι]

variable {c v : ι → E}

local notation "σ₀" => (algebraMap E ℂ)

def chartOpen (l r : ι) (p : MvPolynomial ι E) (y : ι → ℂ) : Prop :=
  y l ≠ 0 ∧ y r ≠ 0 ∧ MvPolynomial.aeval y p ≠ 0

/-- The prescribed tracks on the entire compact set, with simple holes at x. -/
theorem ground_formula (dense : DenseRange (algebraMap E ℂ))
    (c v : ι → E) (K : Set (ι → ℂ)) (hK : IsCompact K)
    (x : ι → ℂ) (l r : ι) (hlr : l ≠ r)
    (xl : x l = 0) (xr : x r = 0) (vl : v l = 1) (vr : v r = 1)
    (p : MvPolynomial ι E) (face : MvPolynomial.aeval x p ≠ 0)
    (aux : chartOpen l r p (σ₀ ∘ c))
    {J : Type} [Finite J] (γ : J → Path (σ₀ ∘ c) (σ₀ ∘ c)) (δ : ℝ) (hδ : 0 < δ) :
    ∃ (P : Formula c v) (g : MvPolynomial ι E),
      Shadows P K γ δ ∧ GoodHoles P (MvPolynomial.map σ₀ g) x ∧
      (∃ h, g = MvPolynomial.X l * MvPolynomial.X r * h) ∧
      ∀ y, MvPolynomial.eval y (MvPolynomial.map σ₀ g) ≠ 0 ↔ chartOpen l r p y := by
  let _ : CharZero E := (algebraMap E ℂ).charZero
  obtain ⟨q, n, _, hp, hq, sq⟩ := exists_reduced l r hlr p x xl xr face
  let g := MvPolynomial.X l * MvPolynomial.X r * q
  have same (y : ι → ℂ) :
      MvPolynomial.eval y (MvPolynomial.map σ₀ q) ≠ 0 ↔ MvPolynomial.aeval y p ≠ 0 := by
    rw [MvPolynomial.eval_map]
    change MvPolynomial.aeval y q ≠ 0 ↔ _
    refine ⟨fun hy => ne_zero_of_dvd_ne_zero (pow_ne_zero n hy) ?_,
      fun hy => ne_zero_of_dvd_ne_zero hy (_root_.map_dvd _ hp)⟩
    rw [← _root_.map_pow]
    exact _root_.map_dvd _ hq
  have eq (y : ι → ℂ) : MvPolynomial.eval y (MvPolynomial.map σ₀ g) ≠ 0 ↔ chartOpen l r p y := by
    simp only [chartOpen, g, _root_.map_mul, MvPolynomial.map_X, MvPolynomial.eval_X,
      mul_ne_zero_iff, same, and_assoc]
  have hface : ∃ h, MvPolynomial.map σ₀ g = MvPolynomial.X l * MvPolynomial.X r * h ∧
      MvPolynomial.eval x h ≠ 0 :=
    ⟨MvPolynomial.map σ₀ q, by simp [g], (same x).mpr face⟩
  obtain ⟨P, hP, hg⟩ := exists_good_formula dense c v K hK x l r hlr xl xr vl vr
    (MvPolynomial.map σ₀ g) (squarefree_extension _ g sq) hface ((eq _).mpr aux) γ δ hδ
  exact ⟨P, g, hP, hg, ⟨q, rfl⟩, eq⟩

end SectionConjecture.LogBound.SeedEstimates.GeneratingLine
