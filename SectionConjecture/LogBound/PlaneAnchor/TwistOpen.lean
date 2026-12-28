import SectionConjecture.LogBound.PlaneAnchor.DeformationOpen
import SectionConjecture.LogBound.PlaneAnchor.Fermat

/-!
# The access paths and the twist are in the chosen minor open

The two segments use nonnegative real parameters. Only the meridian
needs a radius restriction. The same open works for all three pieces.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.PlaneEquation

open MvPolynomial OAI.AlgebraicGeometry.ZilberPink

variable {d : ℕ} {E : IntermediateField ℚ ℂ}

/-- Coefficients of the deformed Fermat equation in the universal basis. -/
def twist (d : ℕ) (a t : ℂ) (m : Terms d) : ℂ :=
  (deformation d a t).coeff m.val

/-- The three ranges for the path from the Fermat point, down the positive
axis and around a small circle. Any smaller positive radius also works. -/
theorem twist_good (A : Plain E (Terms d)) (ht : A.poly = test d E) (hd : 3 ≤ d)
    {ρ : ℂ} (hρ : ρ ^ d = -1) :
    (∀ h : ℝ, 0 ≤ h → twist d (ρ * h) 1 ∈ A.good) ∧
    (∀ t : ℝ, 0 < t → twist d ρ t ∈ A.good) ∧
    ∃ ε : ℝ, 0 < ε ∧ ∀ s : ℝ, 0 < s → s ≤ ε → ∀ t : ℂ, ‖t‖ = s →
      twist d ρ t ∈ A.good := by
  obtain ⟨ε, hε, H⟩ := deformation_good A ht hd (a := ρ) (by simp [hρ]) (by simp [hρ])
  refine ⟨?_, fun t ht' => H _ (by exact_mod_cast ht'.ne') (.inl (by simpa using ht'.le)),
    ε, hε, fun s hs hs' t h => H t (norm_pos_iff.mp (h.symm ▸ hs : 0 < ‖t‖))
      (.inr (h.trans_le hs'))⟩
  intro h hh
  obtain ⟨_, _, H'⟩ := deformation_good A ht hd (a := ρ * h)
    (by simp [mul_pow, hρ, ← Complex.ofReal_pow])
    (by simp [mul_pow, hρ, ← Complex.ofReal_pow, pow_nonneg hh])
  exact H' 1 one_ne_zero (.inl (by simp))

/-- The chosen rotation in the branch construction is admissible. -/
theorem rot_pow (hd : 3 ≤ d) : Fermat.rot d ^ d = -1 := by
  have hc := (Fermat.angle_bounds hd).2.2
  rw [Fermat.rot, ← Complex.exp_nat_mul, ← mul_assoc, ← Complex.exp_pi_mul_I]
  congr 2
  exact_mod_cast hc

/-- Realize a path of the coefficients in the chart itself, with exactly
the same plane equation at every parameter. -/
theorem twist_path [FiniteDimensional ℚ E] (A : Plain E (Terms d)) (hd : 3 ≤ d)
    {T : Type} [TopologicalSpace T] {a t : T → ℂ}
    (ha : Continuous a) (ht : Continuous t)
    (h : ∀ u, twist d (a u) (t u) ∈ A.good) :
    ∃ f : C(T, A.H.Pt), ∀ u, form (A.coord (f u)) = deformation d (a u) (t u) := by
  let f := fun u => A.point (twist d (a u) (t u)) (h u)
  have hf : Continuous f := by
    apply A.continuous_of_coord
    simp only [f, A.coord_point]
    refine continuous_pi fun m => ?_
    simp only [twist, deformation, mul_assoc, AddMonoidAlgebra.coeff_add, Finsupp.add_apply,
      coeff_sub, coeff_C_mul]
    fun_prop
  refine ⟨⟨f, hf⟩, fun u => ?_⟩
  change form (A.coord (f u)) = _
  simp only [f, A.coord_point]
  exact form_coeff (deformation_partials hd _ _).1

end SectionConjecture.LogBound.PlaneAnchor.PlaneEquation
