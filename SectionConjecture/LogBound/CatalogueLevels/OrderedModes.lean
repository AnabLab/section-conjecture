import SectionConjecture.LogBound.PriceRows.ProgramModes
import SectionConjecture.LogBound.CatalogueLevels.PhysicalLayer
import SectionConjecture.LogBound.TorusLevels.RetainedPrices

/-!
# The physical amplitude chooses a mode on the actual retained packet

Proof-PrescribedRows §§1 and 5.4, Proof-Selection §4 and erratum A-1.
At each retained level the finite packet, including its common
starting index, is fixed before the choice of a limiting exponent
or dyadic amplitude. On the measured layer the active exponent
and the receiver exponent can both vary with the scale.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.CatalogueLevels

noncomputable section

open SAV AV SmallDivision Counterexample.Coordinates.Prepared
open OAI.NumberTheory.Transcendence PeriodBounds PeriodBounds.ExactCosts
open Filter Topology Flags JointPlan Realization RowAssembly.Lists JointInputs RetainedTests
open CalibratedSides ThermalSamples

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

local instance orderedModesLaws : OriginalSpaceLaws := OriginalSpaceLaws.holds
local instance orderedModesDigit : Digit := ⟨2, Nat.prime_two⟩

variable {a : RowAssembly.Lists r E D B t d R} {place : Reverse.Place p}
  {ha : r.Affine} {hc : a.Costs place} {z : Construction.Regime} {sel : ℕ → ℕ → ℕ → ℕ}
  (u : ((RowAssembly.Lists.design ha hc z).plan.experiments sel).s.Schedule)

open PeriodBounds
local instance orderedModesArena : Arena.Facts := Arena.Facts.holds

open ChosenModes

open PriceRows

namespace PhysicalLayer

variable {N l₀ : ℕ} {u} (y : PhysicalLayer u N l₀)
  (depth : ℕ → ℕ)
  (modes : ∀ i, ProgramModes (retained u i).params r.window.toBand (depth i)
    ((Register.schedule u r.round).scale i ^ 2))

/-- From the second mode through the actual amplitude, the physical
choices occur on the prescribed power list with the same cutoffs.
Keep both usability conditions, all additional availability tests
and the logarithmic growth at the arithmetic scale. -/
theorem ordered {a₁ s₁ : ℝ} {ready : ℕ → ℚ → ℚ → ℕ → Prop}
    (v : (Register.retained u r.round).RetainedPair r.window.toBand y.L
      (fun i a s m =>
        (retained u i).params.HasMode r.window.toBand (depth i)
          ((Register.schedule u r.round).scale i ^ 2) a s m ∧ ready i a s m) a₁ s₁)
    {a₀ c₀ : ℝ} (ha₀ : 0 ≤ a₀) (M : y.budget.Radii c₀) (T : y.budget.ListAt a₀ c₀)
    (π : ℕ → Demand) :
    let P := y.region ha₀ M T
    ∃ A : P.fields.E.calibration.Amplitudes,
      (∀ᶠ i in y.L.toFilter, 2 ≤ A.m i ∧
        ∀ n ≤ A.m i, ready i (v.α i) (v.σ i) n ∧
          (2 ≤ n → (modes i).Uses (v.α i) (v.σ i) n)) ∧
      (∀ᶠ i in y.L.toFilter,
        Calibration.Usable (r := Register.schedule u r.round) P.fields.ok i (A.m i)) ∧
      (∀ᶠ i in y.L.toFilter,
        Calibration.Usable (r := Register.schedule u r.round) (impose P π).fields.ok i (A.m i)) ∧
      Tendsto (fun i => Amplitude.dyadic (A.m i) * Real.log ((Register.retained u r.round).k i))
        y.L.toFilter atTop := by
  obtain ⟨A, hm, hp, hπ, ht⟩ := y.amplitude v ha₀ M T π
  refine ⟨A, ?_, hp, hπ, ht⟩
  have ha : ∀ᶠ i in y.L.toFilter, 2 ≤ A.m i := A.grows.eventually_ge_atTop 2
  filter_upwards [ha, hm] with i hi hi'
  exact ⟨hi, fun n hn => ⟨(hi' n hn).2, (modes i).selected (hi' n hn).1⟩⟩

end PhysicalLayer

end
end SectionConjecture.LogBound.CatalogueLevels
