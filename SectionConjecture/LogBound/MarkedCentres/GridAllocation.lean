import SectionConjecture.LogBound.TorusLevels.IssuedDesign
import SectionConjecture.LogBound.TorusExpansion.Interpolation

/-!
# Dimension, growth and depth parameters for the two grid readings

The interpolation uses only the designated ordinary coordinates of the
given inverse chart. The exponent of the time variable can be smaller
than the sampling exponent. Use the lower endpoint of the band on all
slots for the Taylor comparison.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound

namespace TorusExpansion
open SAV Filter Topology AV AV.Local SmallDivision Division TorusCharts TorusSamples
open Counterexample Counterexample.Original.Charts Vertical.Coefficients Counterexample.Coordinates
open OAI.NumberTheory.Transcendence Arith PeriodBounds MovingGates.Radial
open InverseChart FormalExtension Vertical.Family

attribute [local instance] completedAlgebra

variable {k : Type} [Field k] [CharZero k] {p : ℕ} [Fact p.Prime] [Algebra k (PadicAlgCl p)]
  {G : AbVar k} {U : Set G.sch.left} {m : ℕ} {y : G.Point (PadicAlgCl p)}
  {x : Counterexample G U m y} {o : x.Original} {P : Projector G p} {l : o.Charts P}
  {σ τ ρ : Type} {u : σ → l.T.R} {T : Tower l.sectionAtZero u}
  {W : Patch T (PadicAlgCl p)} {z : ρ → l.T.R} {I : Finset (PadicAlgCl p)}
  {V : Values l.T τ} {B : Disk l.T ℂ_[p]}
  {K : IntermediateField ℚ k} (D : FixedField K I)

open OAI.NumberTheory.Transcendence.Groups
attribute [local instance] FixedField.number

variable [Finite σ] [Finite ρ] [Finite τ] {R c a : ℕ}
  {Q : ArcInput (Reserved.points (Slots σ ρ P.a) τ) K I R}
  {hv : V.Fits B} {hw : Nested W B} {b : Parameters l.T.origin u}
  (A : OnTower Q.ground hv hw z b a)

/-- The bound in the Taylor estimate can be chosen once on the tower.
It works both for the two copies of the mixed coordinates and for the
argument type of the digit interpolation. -/
theorem OnTower.grid_caps (e₀ : b.J ≃ Fin P.a) :
    0 ≤ A.growth + Q.rule.D ∧
    Fintype.card (b.J ⊕ b.J) ≤ 2 * P.a ∧ Fintype.card b.J ≤ 2 * P.a := by
  have hi := (Fintype.card_congr e₀).trans (Fintype.card_fin P.a)
  refine ⟨add_nonneg A.growth_nonneg Q.rule.nonneg, ?_, ?_⟩
  · simp [hi, two_mul]
  · omega

end TorusExpansion

namespace OperandSheets.HSlots

open Scales

variable {band : Band} {N : ℕ} (y : band.ProgramMode N) {κ B₂ : ℝ}

/-- A single positive lower power fits under both the sampling and linear
grades of every mode. -/
theorem grid_grades (hk : 1 ≤ κ) (hB : 0 ≤ B₂) :
    0 < band.lower ∧ B₂ * κ ^ band.lower ≤ B₂ * κ ^ y.exponent ∧
    B₂ * κ ^ band.lower ≤ B₂ * κ := by
  have ho := (band.admitted_common y.admitted).ordered
  have hs := y.admitted.1.1.trans ho.le
  have ht : band.lower ≤ 1 :=
    y.admitted.1.1.trans (y.admitted.1.2.trans (by
      unfold Band.upper
      linarith [band.gamma.2]))
  refine ⟨?_, mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hk hs) hB, ?_⟩
  · unfold Band.lower Band.upper
    have := band.gamma.1
    positivity
  · have := Real.rpow_le_rpow_of_exponent_le hk ht
    rw [Real.rpow_one] at this
    exact mul_le_mul_of_nonneg_left this hB

/-- The time grade follows from the issued charge and the lower endpoint,
without imposing the sampling exponent on the time. The other slots keep
their allocated depths. -/
theorem Allocation.grid_depth {o d m₀ : ℕ} {Λ : Type} {charge t₂ : ℝ}
    (a : Allocation o d Λ m₀ κ y.val.val.1 charge)
    (hk : 1 ≤ κ) (hB : 0 ≤ B₂) (hC : B₂ ≤ charge) (ht : t₂ ≤ band.lower)
    (err : ∀ i, B₂ * κ ^ t₂ ≤ a.axes.S (some i))
    (rest : ∀ i, B₂ * κ ^ t₂ ≤ a.slots.S i) :
    ∀ i, B₂ * κ ^ t₂ ≤ Sum.elim a.axes.S a.slots.S i := by
  rintro ((_ | j) | i)
  · change B₂ * κ ^ t₂ ≤ a.axes.S none
    rw [a.time]
    exact mul_le_mul hC (Real.rpow_le_rpow_of_exponent_le hk (ht.trans y.admitted.1.1))
      (Real.rpow_nonneg (zero_le_one.trans hk) _) (hB.trans hC)
  · exact err j
  · exact rest i

end OperandSheets.HSlots
end SectionConjecture.LogBound
