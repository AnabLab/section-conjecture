import SectionConjecture.LogBound.TorusSamples.TorusChange
import SectionConjecture.LogBound.JointPlan.Centres.Retention
import SectionConjecture.LogBound.TorusSamples.Outcome
import SectionConjecture.LogBound.TorusSamples.Reserved

/-!
# The ordinary certificate for the reserved torus generators

Lemma 12.2 and §17.3. Read the actual enlarged Taylor matrices at the
retained embedding. Reserving a slot for every possible equation in the
system changes neither the tested nonzero rows nor the clearing exponent.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.MarkedPivots

/-- D4. Insert any number of zero rows into the price test.
In particular the new list may admit larger square minors. -/
def StableUnderPadding : Prop :=
  ∀ {k σ τ ι : Type} [Field k] [Finite σ] [Finite τ] [Finite ι]
    (z : σ → k) (p : τ → MvPolynomial σ k) (q : ι → MvPolynomial σ k)
    (w : k →+* ℂ) (R : ℕ) (T : ℝ),
    0 < T → (∀ i, q i = 0 ∨ ∃ j, q i = p j) → Read z p w R T → Read z q w R T

end SectionConjecture.LogBound.MarkedPivots

namespace SectionConjecture.LogBound.TorusSamples

noncomputable section

open SAV Filter Topology OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Transcendence.PeriodBounds.ReturnBounds
open AV SmallDivision Vertical Division Complexity Equations JetHeight
open Counterexample Counterexample.Coordinates Counterexample.Coordinates.Prepared
open Projection.Geometry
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

open OAI.NumberTheory.Transcendence.Groups JointPlan.Centres

variable {τ : Type} {P : RationalJets.Data k (Slots σ ρ f.π.a) τ}

/-- The clearing scalar is common to the entire list, so it commutes
with forming the monomial multiples at the chosen cutoff. -/
theorem equations_reservedGenerators (L : RationalRows.ListBound H P) (n R : ℕ) :
    Jet.equations R (reservedGenerators L n R) = reservedRows L n R := by
  funext j
  simp only [reservedRows, reservedGenerators, Function.comp_apply, Jet.equations, Ground.clear]
  rw [mul_left_comm]

variable [Finite σ] [Finite ρ] [Finite τ]

/-- Each equation in the reserved register is either unoccupied or is a
row of the original scalar test at precisely this level and cutoff. -/
theorem reserved_cases (L : RationalRows.ListBound H P) (n R : ℕ) (j) :
    reservedRows L n R j = 0 ∨ ∃ y, reservedRows L n R j = L.rows n R y := by
  -- The shape of the equation block is independent of the other blocks.
  let W := Reserved.points (Slots σ ρ f.π.a) τ
  by_cases hj : j ∈ Set.range (position H τ W (2 * f.π.a) 0 R)
  · obtain ⟨y, rfl⟩ := hj
    exact Or.inr ⟨y, reserved_at L W (2 * f.π.a) 0 n R y⟩
  · exact Or.inl (reserved_zero L W (2 * f.π.a) 0 n R hj)

variable [Algebra.IsAlgebraic ℚ k]
  {B : Disk l.T ℂ_[p]} {W : Set (D.S → ℂ_[p])} {t i q : ℕ}

open OAI.NumberTheory.Transcendence PeriodBounds PeriodBounds.ExactCosts
open MarkedDraws
attribute [local instance] Packet.ground Packet.tower

open MarkedCentres PriceRows Scales TorusCharts
attribute [local instance] Minors.field Minors.number Minors.finite finite

variable {V : TorusCharts.Values l.T τ} {F : V.Presentation u}
  (L : RationalRows.ListBound H (F.slots ρ f.π.a)) (hv : V.Fits B)
  {Q : Packet r E D B W t i q} {a : Q.Label}

omit [Algebra.IsAlgebraic ℚ k] in
/-- The ordinary test for the generators used in a lift chart. At any
active order even the empty minor in the original catalogue forces a
positive threshold, regardless of the number of rows. -/
theorem ordinaryAt_reservedGenerators (pad : MarkedPivots.StableUnderPadding)
    (C : Centre Q a H) (R : ℕ) (w : qbar →+* ℂ) (hp : Passed L hv C R w) :
    OrdinaryAt r.window.toBand (r.round.k i) R (TorusCharts.entries hv C.g (r.level i))
      (Jet.equations R (reservedGenerators L (r.level i) R)) (w.comp C.ext.toQ) := by
  refine (congrArg (fun rows => OrdinaryAt r.window.toBand (r.round.k i) R
    (TorusCharts.entries hv C.g (r.level i)) rows (w.comp C.ext.toQ))
      (equations_reservedGenerators L (r.level i) R)).mpr ?_
  unfold Passed at hp
  by_cases hR : 0 < R
  · have hcut : 0 < Packet.cutoff r i := (abs_nonneg _).trans_lt
      (hp.logs ⟨⟨0, hR⟩, .inr ⟨⟨0, Nat.zero_lt_succ _⟩, Fin.elim0, Fin.elim0⟩⟩)
    have := Jet.labels_finite (σ := Slots σ ρ f.π.a ⊕ τ)
      (τ := (Fin T.chart.count ⊕ Slots σ ρ f.π.a) ⊕ τ) R
    exact pad _ (L.rows (r.level i) R) (reservedRows L (r.level i) R) _ R _
      hcut (reserved_cases L (r.level i) R) hp
  · exact ⟨hp.centre, fun j => (hR ((Nat.zero_le _).trans_lt j.1.isLt)).elim⟩

open MeasureTheory VolumeComparison ReceiverCost
open scoped EmbeddingLaw
open Marking Vertical AGp.Mark JointPlan PeriodBoxes Sampling
attribute [local instance] Packet.positive probability

variable [NumberField f.π.F] [Algebra f.π.F ℂ]
attribute [local instance] Model.space Model.prob Model.aux Model.markov
open RowLaws PadicSchanuel.LocalWeights VolumeComparison.PriceSelection
attribute [local instance] Observation.space JointPlan.Source.finite
open RowAssembly PriceBounds CostedLists MarkedSelection

variable {d : ℕ} {Y : Roof qbar Set.univ}

variable {Z : Prescription D} (v : Level r E B t d Y Z i)
  (C : ∀ a : v.pkt.Label, Centre v.pkt a H) (R : ℕ)

/-- Read the reserved equations at the common point of the retained
experiment, using the original torus test in the scalar catalogue. -/
theorem pass_reserved (pad : MarkedPivots.StableUnderPadding)
    (h : Present L hv v C R) (sel : ℕ → ℕ)
    (draw : (v.stage.T.retain sel).experiment.Outcome) :
    let c₀ := C (v.basePoint sel draw).2.1
    let w := (v.basePoint sel draw).2.2.1
    OrdinaryAt r.window.toBand (r.round.k i) R (TorusCharts.entries hv c₀.g (r.level i))
      (Jet.equations R (reservedGenerators L (r.level i) R)) (w.comp c₀.ext.toQ) :=
  ordinaryAt_reservedGenerators L hv pad _ R _ (pass L hv v C R h sel draw)

/-- A single threshold gives the original uniform frames and the ordinary
test of the padded lift at the same retained centre and embedding. -/
theorem uniform_reserved (pad : MarkedPivots.StableUnderPadding)
    (r : Stages f C₁) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i in atTop, ∀ {E : IntermediateField f.π.F ℂ_[p]} {B : Disk l.T ℂ_[p]}
      {t d : ℕ} {Y : Roof qbar Set.univ} {Z : Prescription D}
      (hv : V.Fits B) (v : Level r E B t d Y Z i) (C : ∀ a : v.pkt.Label, Centre v.pkt a H),
      Present L hv v C R → ∀ (sel : ℕ → ℕ) (draw : (v.stage.T.retain sel).experiment.Outcome),
        let c₀ := C (v.basePoint sel draw).2.1
        let w := (v.basePoint sel draw).2.2.1
        (∀ a s₀, r.window.admits a s₀ →
          Frames L hv c₀ R w (Real.exp (ε * (r.round.k i : ℝ) ^ s₀))) ∧
        OrdinaryAt r.window.toBand (r.round.k i) R (TorusCharts.entries hv c₀.g (r.level i))
          (Jet.equations R (reservedGenerators L (r.level i) R)) (w.comp c₀.ext.toQ) := by
  filter_upwards [uniform L R r hε] with i hi
  exact fun hv v C h sel draw =>
    ⟨hi hv v C h sel draw, pass_reserved L hv v C R pad h sel draw⟩

end
end SectionConjecture.LogBound.TorusSamples
