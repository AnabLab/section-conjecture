import SectionConjecture.LogBound.TorusSamples.ReservedGeometry
import SectionConjecture.LogBound.JointPlan.Centres.FactorialColumns
import SectionConjecture.LogBound.MarkedJets.Uniform
import OAI.NumberTheory.Transcendence.Shared.MvPolynomial.Norm

/-!
# The degree and coefficient budget at the actual reserved chart

Trrank 184–191. The enlarged graph rows, even after a fixed rescaling,
have one logarithmic coefficient estimate at *every* embedding. Passing
to a retained reference or reserving extra zero columns preserves it.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.JointPlan.Centres

open OAI.NumberTheory.Transcendence.Groups Equations.Jet
open scoped OAI.NumberTheory.Transcendence.MvPolynomialNorm

/-- A single upper bound for the degree and the logarithmic coefficient sum. -/
def PolynomialSize {σ : Type} (Q : ℝ) (g : MvPolynomial σ ℂ) : Prop :=
  (g.totalDegree : ℝ) ≤ Q ∧ ‖g‖ ≤ Real.exp Q

theorem PolynomialSize.zero {σ : Type} {Q : ℝ} (h : 0 ≤ Q) :
    PolynomialSize Q (0 : MvPolynomial σ ℂ) := by
  simpa only [PolynomialSize, MvPolynomial.totalDegree_zero, Nat.cast_zero, norm_zero]
    using And.intro h (Real.exp_pos Q).le

theorem PolynomialSize.of_map {σ k : Type} [Field k] {Q : ℝ} (φ : k →+* ℂ)
    (g : MvPolynomial σ k) (hd : (g.totalDegree : ℝ) ≤ Q)
    (hc : Real.log (max 1 (Complexity.mass (NumberField.place φ) g)) ≤ Q) :
    PolynomialSize Q (MvPolynomial.map φ g) := by
  have eq : (MvPolynomial.map φ g).totalDegree = g.totalDegree := by
    unfold MvPolynomial.totalDegree
    rw [MvPolynomial.support_map_of_injective g φ.injective]
  refine ⟨by rw [eq]; exact hd, ?_⟩
  have hm : ‖MvPolynomial.map φ g‖ = Complexity.mass (NumberField.place φ) g := by
    rw [MvPolynomial.norm_eq_sum, MvPolynomial.support_map_of_injective g φ.injective]
    refine Finset.sum_congr rfl fun m _ => ?_
    exact congrArg (fun x : ℂ => ‖x‖) (MvPolynomial.coeff_map φ g m)
  rw [hm]
  exact (le_max_right _ _).trans ((Real.log_le_iff_le_exp
    (lt_of_lt_of_le zero_lt_one (le_max_left _ _))).mp hc)

variable {S : MarkedWires.Shape} {h d R : ℕ} {H : Ranks.Hodge h d R}
    {v w : Place} {ev : Even h} {Q : ℝ}
attribute [local instance] Place.field

def LiftChart.EquationSize (a : LiftChart S h R v) (Q : ℝ) : Prop :=
  ∀ j, PolynomialSize Q (MvPolynomial.map v.embedding
    (Equations.Jet.equations R a.generators j))

def JetData.EquationSize (a : JetData S H) (Q : ℝ) : Prop :=
  ∀ j, PolynomialSize Q (a.equationColumn j)

theorem LiftChart.EquationSize.toJetDataOf {a : LiftChart S h R v}
    (ha : a.EquationSize Q) (c : LiftChart.Coordinates H.jets a.slices) :
    (a.toJetDataOf H c).EquationSize Q := by
  intro j
  rw [← JetData.equationColumn_map]
  exact ha (a.equationColumns j)

theorem LiftGeometry.equationSize_data (a : LiftGeometry S ev R v)
    (b : LiftGeometry S ev R w) (d : ℕ) (l base eqs X out : ℝ)
    (r : a.chart.SameRanks b.chart) (ho : b.omitted d = a.omitted d) (hR : 0 < R)
    (hb : b.chart.EquationSize Q) :
    (a.data b d l base eqs X out r ho hR).jets.EquationSize Q :=
  hb.toJetDataOf (H := a.hodge d l base eqs X out) r.nonempty_coordinates.some

theorem FactorialColumns.equationSize_onColumns (T W : FI) (a : HodgeData S H)
    (ι : a.jets.equationGenerators.α ↪ T.α) (ha : a.jets.EquationSize Q) (hQ : 0 ≤ Q) :
    (FactorialColumns.onColumns T W a ι).jets.EquationSize Q := by
  intro j
  rw [← JetData.equationColumn_map]
  change PolynomialSize Q (MvPolynomial.map a.jets.embedding
    (Equations.Jet.equations R (pad ι a.jets.generators) j))
  by_cases hj : j ∈ Set.range (includeRows a.jets.pointVariables.α ι R)
  · obtain ⟨b, rfl⟩ := hj
    rw [equations_pad]
    have hs := ha (a.jets.equationColumns.symm b)
    rw [← JetData.equationColumn_map, JetData.ordinaryEquationColumn,
      Equiv.apply_symm_apply] at hs
    exact hs
  rw [equations_pad_zero ι a.jets.generators hj, map_zero]
  exact PolynomialSize.zero hQ

end SectionConjecture.LogBound.JointPlan.Centres

namespace SectionConjecture.LogBound.TorusSamples

open SAV Filter Topology OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Transcendence.PeriodBounds.ReturnBounds
open AV SmallDivision Vertical Division Complexity Equations
open Counterexample Counterexample.Coordinates Counterexample.Coordinates.Prepared
open Projection.Geometry JointPlan.Centres OAI.NumberTheory.Transcendence.Groups
attribute [local instance] Counterexample.Coordinates.completedAlgebra

variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [CharZero k]
  [Algebra k (PadicAlgCl p)]
  {G : AbVar k} {U : Set G.sch.left} {m : ℕ} {y : G.Point (PadicAlgCl p)}
  {x : Counterexample G U m y} {c : x.Coordinates} {o : x.Original}
  {b : c.Prepared o.I.u} {f : b.Fixed} {C₁ : ℕ} {r : Stages f C₁}
  {E : IntermediateField f.π.F ℂ_[p]} {l : o.Charts f.π.toProjector}
  {s : l.Multiple} {D : s.Ring c}
  {σ ρ : Type} {u : σ → l.T.R} {z : ρ → l.T.R} {T : Tower l.sectionAtZero u}
  {α : Rate T.forms} {K : IntermediateField ℚ k} {e : ℕ}
  {H : D.ListOnOpen z α K e}
  {τ : Type} {P : RationalJets.Data k (Slots σ ρ f.π.a) τ}
  [Finite σ] [Finite ρ] [Finite τ]

set_option maxHeartbeats 400000 in
/-- The level and cutoff determine a common bound before choosing any
centre, complex embedding, jet order, or coefficient system. -/
theorem eventually_reserved_size (r : Stages f C₁) (he : α.exponent ≤ C₁)
    (L : RationalRows.ListBound H P) (R : ℕ) :
    ∀ᶠ i in atTop, ∀ (φ : k →+* ℂ) (j),
      PolynomialSize ((r.round.k i : ℝ) ^ (r.window.τ₁ / 2))
        (MvPolynomial.map φ (reservedRows L (r.level i) R j)) := by
  obtain ⟨C, _, mass⟩ := L.archimedean
  have hk : Tendsto (fun i => (r.round.k i : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp r.round.increasing.tendsto_atTop
  have hp : 0 < r.window.τ₁ / 4 := by
    have := r.window.gamma.1
    unfold Scales.Band.τ₁ Scales.Band.lower Scales.Band.upper
    positivity
  filter_upwards [hk.eventually_ge_atTop 1, ((tendsto_rpow_atTop hp).comp hk).eventually_ge_atTop
    (((R : ℝ) + L.size) * max 1 C)] with i hi hc
  have hl := MarkedJets.absorb r he i (by exact_mod_cast hi)
  have cap : (L.order (r.level i) R : ℝ) * max 1 C ≤
      (r.round.k i : ℝ) ^ (r.window.τ₁ / 2) := by
    change ((R : ℝ) + L.size) * max 1 C ≤ (r.round.k i : ℝ) ^ (r.window.τ₁ / 4) at hc
    unfold RationalRows.Bound.order
    push_cast
    rw [mul_right_comm]
    refine (mul_le_mul hc hl (by positivity) (by positivity)).trans_eq ?_
    rw [← Real.rpow_add (zero_lt_one.trans_le hi)]
    congr 1
    ring
  intro φ j
  rcases reserved_cases L (r.level i) R j with hzero | ⟨y, hy⟩
  · rw [hzero, map_zero]
    exact PolynomialSize.zero (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  rw [hy]
  refine PolynomialSize.of_map φ _ ?_ ?_
  · exact (Nat.cast_le.mpr (L.degrees (r.level i) R y).1).trans
      ((le_mul_of_one_le_right (Nat.cast_nonneg _) (le_max_left _ _)).trans cap)
  exact (mass (r.level i) R y φ).trans
    ((mul_le_mul_of_nonneg_left (le_max_right _ _) (Nat.cast_nonneg _)).trans cap)

open OAI.NumberTheory.Transcendence PeriodBounds PeriodBounds.ExactCosts
open MarkedDraws MarkedCentres TorusCharts
attribute [local instance] Packet.ground Packet.tower

variable [Algebra.IsAlgebraic ℚ k] {B : Disk l.T ℂ_[p]} {W : Set (D.S → ℂ_[p])}
    {t i q : ℕ} {P₀ : Packet r E D B W t i q} {a : P₀.Label}
    {V : Values l.T τ} {F : V.Presentation u}

/-- The bound for the real chart is exactly the one for the padded
rows. It does not depend on the branch or the reference Hodge data. -/
theorem reservedChart_size (L : RationalRows.ListBound H (F.slots ρ f.π.a))
    (hv : V.Fits B) (graph : RationalJets.ExtendsChange) (smooth : H.Smooth)
    (C : Centre P₀ a H) (w : qbar →+* ℂ) (M : FI) (d R : ℕ)
    (η : Fin (2 * f.π.a) ↪ τ) (ι : Fin (2 * f.π.a) ↪ Slots σ ρ f.π.a)
    (δ : Slots σ ρ f.π.a ⊕ τ → PowerSeries ℂ)
    (δ₀ : ∀ j, PowerSeries.constantCoeff (δ j) = 0) {Q : ℝ}
    (hs : ∀ (φ : k →+* ℂ) j, PolynomialSize Q
      (MvPolynomial.map φ (reservedRows L (r.level i) R j))) :
    (reservedChart L hv graph smooth C w M d R η ι δ δ₀).EquationSize Q := by
  intro j
  change PolynomialSize Q (MvPolynomial.map (w.comp C.ext.toQ)
    (Jet.equations R (reservedGenerators L (r.level i) R) j))
  rw [equations_reservedGenerators]
  exact hs _ _

end SectionConjecture.LogBound.TorusSamples
