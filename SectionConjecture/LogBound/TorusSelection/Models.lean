import SectionConjecture.LogBound.TorusLevels.Joint
import SectionConjecture.LogBound.TorusCharts.LocalField
import SectionConjecture.LogBound.TorusCharts.Ground
import SectionConjecture.LogBound.TorusCharts.Generators
import SectionConjecture.LogBound.MarkedSelection.Systems

/-!
# One enlargement before specialization on the torus graph

Proposition 12.1 and Lemma 12.2. Include the original agreement
plan and the torus graph at the same step of the field tower.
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
variable {σ : Type} [Finite σ] {u : σ → l.T.R}
  {Z : Finset l.T.R} {T : Division.Tower l.sectionAtZero u}
  {A : MarkedJets.Preparation T (fun z : Z => z.val)}
  {τ : Type} [Finite τ] {V : TorusCharts.Values l.T τ}
  {F : V.Presentation u}

open OAI.NumberTheory.Transcendence.Arith
variable [NumberField f.π.F] [Algebra f.π.F ℂ]
  (ha : r.Affine) (place : Reverse.Place p) {Y : Roof qbar Set.univ}
  (pair : ThermalSamples.Pair p Y)
  (bands : Realization.Bands) (ε : ℝ) (d R₀ t₀ : ℕ) (δ : ℝ)
  (he : A.rate.exponent + A.exponent ≤ C₁) (F : V.Presentation u)

/-- The remaining geometric task after fixing the multiple.
One preliminary extension may still be prescribed. The plan
and all graph coefficients are already included when the
construction is requested. -/
def OnExtensions (hv : V.Fits B) (s : l.Multiple) : Prop :=
  ∀ X : MarkedAgreement.Plan s c A,
    ∃ E₁ : IntermediateField f.π.F ℂ_[p], FiniteDimensional f.π.F E₁ ∧
      ∀ (D : s.Ring c) (E : IntermediateField f.π.F ℂ_[p]) (t : ℕ),
        FiniteDimensional f.π.F E → E₁ ≤ E → RowAssembly.Ready r E B t D → X.Included E →
        ∀ (H : D.ListOnOpen (fun z : Z => z.val) A.rate A.field A.exponent)
          (L : RationalRows.ListBound H (F.slots Z f.π.a)),
          Contains E L.ground.field →
          TorusLevels.ConstructionAt ha place pair bands ε d R₀ t₀ δ X L he E B hv t

/-- Fix one finite field over the original ground, allowing
arbitrary enlargement and subsequent choice of the affine model.
The two sets of equations come from the same marked plan. -/
theorem models {hv : V.Fits B}
    (hs : A.patch.ball.s ⊆ B.s) (hr : B.r ≤ A.patch.ball.r)
    (h : OnExtensions ha place pair bands ε d R₀ t₀ δ he F hv s) :
    ∃ E₀ : IntermediateField f.π.F ℂ_[p], FiniteDimensional f.π.F E₀ ∧
      ∀ (D : s.Ring c) (E : IntermediateField f.π.F ℂ_[p]) (t : ℕ),
        FiniteDimensional f.π.F E → E₀ ≤ E → RowAssembly.Ready r E B t D →
          Conditions ha place bands ε d R₀ t₀ δ E B D t Y := by
  obtain ⟨X⟩ := MarkedAgreement.plan s c A
  obtain ⟨P⟩ := RationalRows.Extra.exists_for (F.slots Z f.π.a)
  obtain ⟨E₁, h₁, use⟩ := h X
  obtain ⟨E₀, h₀, hle, all⟩ := TorusCharts.enlarge A P X E₁
  refine ⟨E₀, h₀, fun D E t hE hi ready => ?_⟩
  obtain ⟨hiX, hx⟩ := all E hi
  obtain ⟨H⟩ := A.model c s D
  obtain ⟨L, hL⟩ := TorusCharts.on_model A P H hx
  exact TorusLevels.conditions ha place pair bands ε d R₀ t₀ δ X L he hs hr
    (use D E t hE (hle.trans hi) ready hiX H L hL)

end
end SectionConjecture.LogBound.TorusSelection
