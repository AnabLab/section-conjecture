import SectionConjecture.LogBound.MarkedAgreement.Coefficients
import SectionConjecture.LogBound.MarkedJets.Uniform
import SectionConjecture.LogBound.MarkedPivots.Frames

/-!
# Height budget for the full ordinary test

Use the same closed tuple as in Lemma 12.2. The constant is uniform in the packets and stages.
-/

namespace SectionConjecture.LogBound.OrdinarySamples

noncomputable section

open SAV Filter Topology OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Transcendence.PeriodBounds.ReturnBounds
open AV SmallDivision Vertical Division Complexity Equations JetHeight
open Counterexample Counterexample.Coordinates Counterexample.Coordinates.Prepared
open Projection.Geometry
attribute [local instance] Counterexample.Coordinates.completedAlgebra

variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [CharZero k] [Algebra.IsAlgebraic ℚ k]
  [Algebra k (PadicAlgCl p)]
  {G : AbVar k} {U : Set G.sch.left} {m : ℕ} {y : G.Point (PadicAlgCl p)}
  {x : Counterexample G U m y} {c : x.Coordinates} {o : x.Original}
  {b : c.Prepared o.I.u} {f : b.Fixed} {C₁ : ℕ} {r : Stages f C₁}
  {E : IntermediateField f.π.F ℂ_[p]} {l : o.Charts f.π.toProjector}
  {s : l.Multiple} {D : s.Ring c}
  {σ ρ : Type} {u : σ → l.T.R} {z : ρ → l.T.R} {T : Tower l.sectionAtZero u}
  {α : Rate T.forms} {K : IntermediateField ℚ k} {e : ℕ}
  {H : D.ListOnOpen z α K e}
  {B : Disk l.T ℂ_[p]} {W : Set (D.S → ℂ_[p])} {t i : ℕ}
  {q : ℕ}

open OAI.NumberTheory.Transcendence PeriodBounds PeriodBounds.ExactCosts
open MarkedDraws
attribute [local instance] Packet.ground Packet.tower

open MarkedCentres MarkedAgreement PriceRows Scales
attribute [local instance] Minors.field Minors.number Minors.finite labels_finite
variable [Finite σ] [Finite ρ] {P : Packet r E D B W t i q} {a : P.Label}


/-- A single ordinary test at an alternative. All entries and all
nonzero minors through the requested order use the same embedding. -/
def ordinary (C : Centre P a H) (R : ℕ) : Minors :=
  MarkedPivots.test (MarkedJets.entries C.g (r.level i)) (H.list.rows (r.level i) R)
    C.ext.toQ R

/-- Sum the individual heights on the test of §17.3. The bound
applies also for a cutoff of zero, when only the centre is tested. -/
theorem cost (r : Stages f C₁) (he : e ≤ C₁) (H : D.ListOnOpen z α K e) (R : ℕ) :
    ∃ A : ℝ, 0 ≤ A ∧
      ∀ {E : IntermediateField f.π.F ℂ_[p]} {B : Disk l.T ℂ_[p]}
        {W : Set (D.S → ℂ_[p])} {t i q : ℕ} {P : Packet r E D B W t i q}
        {a : P.Label} (C : Centre P a H),
        ∑ j, height ((ordinary C R).val j) ≤
          A * (r.round.k i : ℝ) ^ (r.window.τ₁ / 2) *
            (1 + affineHeight (r.closedTuple E i P.point.Z.B P.point.C.sample.s) +
              Real.log (r.round.k i)) := by
  obtain ⟨L, hl, h⟩ := MarkedJets.uniform r he H R
  let J := Slots σ ρ f.π.a ⊕ MarkedPivots.Index (Slots σ ρ f.π.a) (Labels H R) R
  have hl₀ : 0 ≤ L := zero_le_one.trans hl
  refine ⟨(Nat.card J : ℝ) * L, by positivity, ?_⟩
  intro E B W t i q P a C
  have hk' : (1 : ℝ) ≤ r.round.k i := P.size.le
  have hk : 1 ≤ r.round.k i := by exact_mod_cast hk'
  have hz := (le_add_of_nonneg_right (affineHeight_nonneg _)).trans (h C.g 0 hk)
  have h₀ := (le_add_of_nonneg_left zero_le_one).trans hz
  refine (MarkedPivots.cost _ _ C.ext.toQ (R := R) (fun a => h C.g (a.val + 1) hk) h₀).trans ?_
  simp only [← mul_assoc]
  have ht : 0 ≤ r.window.τ₁ := by
    have hg := r.window.gamma.1
    unfold Band.τ₁ Band.lower Band.upper
    positivity
  have hb := affineHeight_nonneg (r.closedTuple E i P.point.Z.B P.point.C.sample.s)
  have hn := Real.log_nonneg hk'
  refine mul_le_mul ?_ (le_add_of_nonneg_right hn) (add_nonneg zero_le_one hb) (by positivity)
  exact mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le hk' (by linarith)) (by positivity)

end
end SectionConjecture.LogBound.OrdinarySamples
