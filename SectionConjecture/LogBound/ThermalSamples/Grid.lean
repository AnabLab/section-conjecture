import SectionConjecture.LogBound.ThermalSamples.Series
import SectionConjecture.LogBound.GridInputs.Assembly
import OAI.NumberTheory.Transcendence.PeriodBounds.FlagTests.TemplateSelectionProofs

/-!
# A marked thermal input to the grid construction

Section 23.8 and addendum Propositions 15–16. The outer
limit retains the full arithmetic height and every inner
ultrafilter, with the same temperatures as in the price lists.
-/

namespace SectionConjecture.LogBound.ThermalSamples

noncomputable section

open SAV AV SmallDivision Counterexample.Coordinates.Prepared
open OAI.NumberTheory.Transcendence PeriodBounds PeriodBounds.ExactCosts
open Filter Topology Flags JointPlan Realization RowAssembly.Lists

attribute [local instance] Counterexample.Coordinates.completedAlgebra

variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [Algebra k (PadicAlgCl p)]
  {G : AbVar k} {U : Set G.sch.left} {m : ℕ} {y : G.Point (PadicAlgCl p)}
  {x : Counterexample G U m y} {c : x.Coordinates} {o : x.Original}
  {b : c.Prepared o.I.u} {f : b.Fixed} {C₁ : ℕ} {r : Stages f C₁}
  {E : IntermediateField f.π.F ℂ_[p]} {l : o.Charts f.π.toProjector}
  {s : l.Multiple} {D : s.Ring c}
  {B : Disk l.T ℂ_[p]} {t : ℕ}

variable [NumberField f.π.F] [Algebra f.π.F ℂ]
  {d : ℕ} {R : Roof qbar Set.univ}

local instance : OriginalSpaceLaws := OriginalSpaceLaws.holds
local instance : Digit := ⟨2, Nat.prime_two⟩

variable {a : RowAssembly.Lists r E D B t d R} {place : Reverse.Place p}
  {ha : r.Affine} {hc : a.Costs place} {z : Construction.Regime} {sel : ℕ → ℕ → ℕ → ℕ}
  (u : ((RowAssembly.Lists.design ha hc z).plan.experiments sel).s.Schedule)

open HodgeBounds.DiagramBounds

/-- The marked levels support both leases simultaneously,
even if some receivers have very small fixed weights. -/
theorem pair (p : ℕ) [Fact p.Prime] (R : Roof qbar Set.univ) :
    Nonempty (Pair p R) := by
  have := FlagTests.Optics.holds
  obtain ⟨a⟩ := FlagTests.Optics.select R none trivial
  obtain ⟨b⟩ := FlagTests.Optics.select R (VolumeComparison.JointSampling.prime p) trivial
  exact ⟨a, b⟩

/-- The grid uses the actual price sequence and the scale
of the original marked packets. Only the outer ultrafilter is
still free to choose. -/
def input (V : Series u) {L : Ultrafilter ℕ} (hl : L.toFilter ≤ atTop) :
    GridInputs.Input (Register.schedule u r.round) where
  Z := {
    chosen := .inl rfl
    U := L
    fuel := fun j => (V j).c.fuel
    large := fun j => (V j).c.large
    grows := by
      let w := Register.schedule u r.round
      have h : Tendsto (fun i => w.scale i ^ 2) atTop atTop :=
        tendsto_atTop_mono (fun i => Nat.le_self_pow (by decide : 2 ≠ 0) (w.scale i))
          w.strictMono.tendsto_atTop
      exact (tendsto_natCast_atTop_atTop.comp h).mono_left hl
    policy := fun j => (V j).c.fuel.regular
    matchedTemperature := fun j => (V j).matched
    flagTemplateLaws := fun j => (V j).laws }
  free := hl
  height _ := rfl

/-- This is the original cloud in the unthinned numbering. -/
theorem filter_eq (V : Series u) {L : Ultrafilter ℕ} (hl : L.toFilter ≤ atTop) (j : ℕ) :
    ((input u V hl).Z.fuel j).b.U =
      (result u j).cloud.map (thin u j ∘ (result u j).index) :=
  (V j).filter

/-- Agreement with the complex price of each retained point,
for every private shift. The equality is heterogeneous because
of the conversion from the day parameter to the temperature. -/
theorem price_eq (V : Series u) {L : Ultrafilter ℕ} (hl : L.toFilter ≤ atTop)
    (j i a : ℕ) :
    HEq (((input u V hl).Z.fuel j).price (thin u j ((result u j).index i)))
      (RowLaws.decode _ ((retained u j).point (thin u j) (result u j) i a).1.2.1) :=
  (V j).value i

end
end SectionConjecture.LogBound.ThermalSamples
