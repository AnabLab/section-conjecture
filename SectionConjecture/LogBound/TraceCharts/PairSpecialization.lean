import SectionConjecture.LogBound.TraceCharts.SharedRead

/-!
# The pair point after a common specialization

Trmark 119–160 and trperiod 982–1013. The witnesses on the corrected
side can depend on the lift. Their restrictions to the pair chart
coincide, since one tuple was used for the whole arc fibre.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.TraceCharts

open OAI.NumberTheory.Transcendence VolumeComparison Puiseux
open MovingGates LocalSplitting.Receiver LocalSplitting.Receiver.Pullback Specialize
open scoped Classical

variable {k A D I Z Y J T K : Type} [Field k] [CommRing A] [Algebra k A] [CommRing D]
  (m : D →+* A) (E : Type) [CommRing E] [Algebra D E]
  (w : I → A) (he : (MvPolynomial.aeval (R := k) w).toRingHom.Etale)
  {p₁ p₂ q₁ q₂ : Cover m E →+* qbar} {η : I → Option Z} {η' : I → Option Y}
  [Fintype Z] [Fintype Y] [Fintype J] [Fintype T] [NormedField K]
  {d : Axes J} {d₀ : Axes (T ⊕ J)} {F F' : IntermediateField ℚ qbar}
  (u : Axes.Inputs d₀ F Z) (v : Axes.Inputs d F' Y)
  (ω : qbar →+* K) (z : T → K)

local notation "inc" => algebraMap A (Cover m E)

include he in
/-- Specialization at the same tuple carries equality on the pair
to equality of the corrected centres on that pair. -/
theorem same_pair_specialization (hp : p₁.comp inc = p₂.comp inc) :
    letI := coordinates (k := k) m E w
    ∀ (a₁ : Lift k p₁ η) (a₂ : Lift k p₂ η) (b₁ : Lift k q₁ η') (b₂ : Lift k q₂ η'),
      (∀ x, spec ω z (a₁.read u x) = up ω (b₁.read v x)) →
      (∀ x, spec ω z (a₂.read u x) = up ω (b₂.read v x)) →
      q₁.comp inc = q₂.comp inc := by
  let := coordinates (k := k) m E w
  intro a₁ a₂ b₁ b₂ h₁ h₂
  refine RingHom.ext fun x => ω.injective ?_
  have hr : a₁.read u (inc x) = a₂.read u (inc x) :=
    RingHom.congr_fun (read_on_pair m E w he hp u a₁ a₂) x
  have h := (h₁ (inc x)).symm.trans ((congrArg (spec ω z) hr).trans (h₂ (inc x)))
  have h₀ := congrArg (fun f : Puiseux J K => f.coeff 0) h
  simpa only [coeff_up, b₁.read_constant, b₂.read_constant, RingHom.comp_apply] using h₀

end SectionConjecture.LogBound.TraceCharts
