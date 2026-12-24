import SectionConjecture.LogBound.TorusSelection.Setup

/-!
# Sufficiency of realizations on a single normalized tower

Theorem 19.1 and Proposition 12.1. The order follows (12.2).
All local entries and the archimedean tests refer to the
original torus functions on this tower.
-/

namespace SectionConjecture.LogBound.TorusSelection

noncomputable section

open SAV IntermediateField Filter Topology
open OAI.NumberTheory.Transcendence.PeriodBounds.ReturnBounds
open AV Marking AffinePackets Fibres SmallDivision
open Counterexample.Coordinates.Prepared

attribute [local instance] Counterexample.Coordinates.completedAlgebra

variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [CharZero k] [IsAlgClosed k] [Algebra.IsAlgebraic ℚ k] [Algebra k (PadicAlgCl p)]
  {G : AbVar k} {U : Set G.sch.left} {m : ℕ} {y : G.Point (PadicAlgCl p)}
  {x : Counterexample G U m y} {c : x.Coordinates} {o : x.Original}
  {b : c.Prepared o.I.u} {f : b.Fixed} {C₁ : ℕ} {r : Stages f C₁}
  {E : IntermediateField f.π.F ℂ_[p]} {l : o.Charts f.π.toProjector}
  {s : l.Multiple} {D : s.Ring c}
  {B : Disk l.T ℂ_[p]} {W : Set (D.S → ℂ_[p])}
  {t i : ℕ}


open OAI.NumberTheory.Transcendence PeriodBounds PeriodBounds.ExactCosts
open Counterexample.Original.Charts

open AV.Local Vertical.Coefficients RowAssembly

open Counterexample Counterexample.Coordinates
open MarkedSelection TorusCharts MarkedTransfer Vertical Division

variable (l : o.Charts f.π.toProjector)

variable {l} (e : Setup l)

/-- The remaining geometric and metric data on a fixed normalized
tower. The two bands and the actual torus functions must work for
every later reference time and tolerance. -/
def Realizations : Prop :=
  ∀ r : Stages f e.exponent, ∀ ha : r.Affine,
    ∀ d R₀ : ℕ, 0 < d → d < R₀ → ∃ (bands : Realization.Bands)
      (V : TorusCharts.Values l.T (Fin (2 * f.π.a))),
      ∀ F : V.Presentation (fun a : e.Y => a.val),
      ∀ t₀ : ℕ, 1 ≤ t₀ → ∀ δ : ℝ, 0 < δ → δ ≤ 1 →
        Nearby ha e.g e.pair bands r.window.lambda₀ d R₀ t₀ δ
          (A := e.A) le_rfl F

/-- Use a single setup and the finite constructions on its
graphs to supply the inputs of Theorem 19.1. The only exponent
chosen before the degree parameters comes from the fixed tower. -/
theorem inputs (hm : m ≤ f.π.a) (hs : Realizations e) :
    ∃ C₁ : ℕ, ∀ r : Stages f C₁, ∀ ha : r.Affine,
      ∀ d R₀ : ℕ, 0 < d → d < R₀ → ∃ (bands : Realization.Bands) (ε : ℝ),
        0 < ε ∧ ∀ t₀ : ℕ, 1 ≤ t₀ → ∀ δ : ℝ, 0 < δ → δ ≤ 1 →
          JointInputs.Inputs l ha bands ε d R₀ t₀ δ := by
  refine ⟨e.exponent, fun r ha d R₀ hd hR => ?_⟩
  obtain ⟨bands, V, use⟩ := hs r ha d R₀ hd hR
  obtain ⟨F⟩ := V.presentation e.gen
  refine ⟨bands, r.window.lambda₀, r.window.positive, fun t₀ ht δ hδ hu => ?_⟩
  exact use_requirements e.T ha e.g bands _ d R₀ t₀ δ hm
    (requirements ha e.g e.pair bands _ d R₀ t₀ δ (A := e.A) le_rfl F (use F t₀ ht δ hδ hu))

end
end SectionConjecture.LogBound.TorusSelection
