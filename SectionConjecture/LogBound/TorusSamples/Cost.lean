import SectionConjecture.LogBound.TorusSamples.Test

/-!
# The scalar price of adjoining the torus values

Lemma 12.2 (`lem:equations`) and §17.3. The constant covers all
orders, embeddings and marked centres at this fixed cutoff.
-/

namespace SectionConjecture.LogBound.TorusSamples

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

open MarkedCentres PriceRows Scales TorusCharts
attribute [local instance] Minors.field Minors.number Minors.finite

variable {τ : Type} {V : TorusCharts.Values l.T τ} {F : V.Presentation u}
  (L : RationalRows.ListBound H (F.slots ρ f.π.a)) (hv : V.Fits B)
  [Finite σ] [Finite ρ] [Finite τ] {P : Packet r E D B W t i q} {a : P.Label}

attribute [local instance] finite

/-- Apply the height inequality on the enlarged presentation.
The same constant works across the entire marked system, including
the case of an empty order list. -/
theorem cost (r : Stages f C₁) (he : α.exponent + e ≤ C₁) (R : ℕ) :
    ∃ A : ℝ, 0 ≤ A ∧
      ∀ {E : IntermediateField f.π.F ℂ_[p]} {B : Disk l.T ℂ_[p]}
        {W : Set (D.S → ℂ_[p])} {t i q : ℕ} {P : Packet r E D B W t i q}
        {a : P.Label} (hv : V.Fits B) (C : Centre P a H),
        ∑ j, height ((test L hv C R).val j) ≤
          A * (r.round.k i : ℝ) ^ (r.window.τ₁ / 2) *
            (1 + affineHeight (r.closedTuple E i P.point.Z.B P.point.C.sample.s) +
              Real.log (r.round.k i)) := by
  obtain ⟨M, hm, bound⟩ := RationalRows.uniform r he H L R
  let J := (Slots σ ρ f.π.a ⊕ τ) ⊕ MarkedPivots.Index (Slots σ ρ f.π.a ⊕ τ) (Rows H τ R) R
  have hm₀ : 0 ≤ M := zero_le_one.trans hm
  refine ⟨(Nat.card J : ℝ) * M, by positivity, ?_⟩
  intro E B W t i q P a hv C
  have hk' : (1 : ℝ) ≤ r.round.k i := P.size.le
  have hk : 1 ≤ r.round.k i := by exact_mod_cast hk'
  have hg := marked_solution hv F C.g (r.level i)
  have h := fun t => bound C.g t hk _ hg.1 hg.2
  have hz := (le_add_of_nonneg_right (affineHeight_nonneg _)).trans (h 0)
  have h₀ := (le_add_of_nonneg_left zero_le_one).trans hz
  refine (MarkedPivots.cost (TorusCharts.entries hv C.g (r.level i)) (L.rows (r.level i) R)
    C.ext.toQ (R := R) (fun a => h (a.val + 1)) h₀).trans ?_
  simp only [← mul_assoc]
  have ht : 0 ≤ r.window.τ₁ := by
    have hγ := r.window.gamma.1
    unfold Band.τ₁ Band.lower Band.upper
    positivity
  have hb := affineHeight_nonneg (r.closedTuple E i P.point.Z.B P.point.C.sample.s)
  have hn := Real.log_nonneg hk'
  refine mul_le_mul ?_ (le_add_of_nonneg_right hn) (add_nonneg zero_le_one hb) (by positivity)
  exact mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le hk' (by linarith)) (by positivity)

end
end SectionConjecture.LogBound.TorusSamples
