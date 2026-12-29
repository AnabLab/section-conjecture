import SectionConjecture.LogBound.SeedEstimates.PreparedInputs
import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.Jet.ActionContinuity

/-!
# Phase continuity at a fixed preparation

Proof-SeedSquare and addendum Proposition 15. Pass the uniform
gate estimate through the actual recipe and change units from
signal to macro. The bound on its format is chosen before the
scale, the plan, the sample product and the replica.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.SeedEstimates

noncomputable section

open OAI.Analysis.Harmonic
open OAI.NumberTheory.Transcendence PeriodBounds Schanuel
open Presentation CAT Filter VolumeComparison
open HodgeBounds HodgeBounds.DiagramBounds HodgeBounds.FourierGates
open Seating Arena SeedCompilation Jet
open scoped Alphabet

variable [Digit] [OriginalSpaceLaws]
    {P : SeedTable} {Y : Type} [PeriodBounds.Alphabet Y] [AddCommGroup Y]
    {k : ℝ} {c : GateScale k}
    [Fact (FlagTests.FlagTemplateLaws c.fuel.C)]
    {K : Type} [Field K] {ℓ : PrescribedBranch K} {σ : K →+* ℂ} {M : ℕ → Reg ℕ}
    {g : ∀ n, (counter k M n).GateEvaluation P (Fleet Bool K)}
    {d : SeedPreparation P Y} {q : Probe Y} {J t : ℝ}

/-- A uniform modulus on the gates of the job, with no restriction
on the number of colours, gives continuity at the normalized scale. -/
theorem scaled_of_reverb {D : ℕ} {F : ℕ → ∀ X : Reg ℕ, Fleet Bool K X → Prop}
    (hg : ∀ n z, F n _ (g n z))
    (form : ∀ n, (job ℓ g d q J t n).Form k n D)
    (h : ∀ ε : ℝ, 0 < ε → ∃ ρ : ℝ, 0 < ρ ∧
      ∀ n, Reverb D ε ρ (signal k n) ℓ σ c.pod (F n)) :
    ScaledContinuity c ℓ σ g d q J t := by
  have hk : 1 < k := one_lt_two.trans_le c.large
  have gates (n) : (job ℓ g d q J t n).A.All (F n) := (render_all (hg n)).1
  constructor
  · obtain ⟨_, _, ht⟩ := h 1 one_pos
    exact fun n => ((ht n).fluid _ (gates n)).continuous
  intro ε he
  obtain ⟨ρ, hρ, hb⟩ := h (ε / √2) (by positivity)
  refine ⟨ρ, hρ, fun θ θ' hθ n => ?_⟩
  have v := form n
  obtain ⟨l, hl, ha, _⟩ := v.tepid
  have hu := (hb n).bound _ (gates n) (zero_lt_one.trans hk)
    (by rw [c.step]; exact v.crew.narrow c.free)
    v.depthA (ha.narrow c.free) hl (Fact.out : FlagTests.FlagTemplateLaws c.fuel.C)
    (fun _ => θ) (fun _ => θ') (.of_forall fun _ => hθ)
  apply (div_le_iff₀ (uMac_pos hk n)).mpr
  rw [uMac, ← mul_div_assoc, mul_div_right_comm]
  exact hu

namespace Budget

variable {B : Type} [Fintype B] {ι : B → Type} [∀ z, Finite (ι z)]
    {N : ℕ} {T A ε : ℝ} (v : Budget ι N T J A ε)

/-- The same depth bound works for all preparations on this
invoice, including at all replica numbers. -/
theorem format (t : ℝ) :
    ∀ᶠ D : ℕ in atTop, ∀ {k : ℝ} {M : ℕ → Reg ℕ} {R : B → ℕ → Type} {p : Plan R N}
      {Y : Type} [PeriodBounds.Alphabet Y] [AddCommGroup Y] {m : SampleProduct ι R Y},
      Ready k m p → (∀ n, Capacity (counter k M n) n) →
      ∀ {K : Type} [Field K] (ℓ : PrescribedBranch K)
        (g : ∀ n, (counter k M n).GateEvaluation (p.inputsOf ι) (Fleet Bool K))
        (q : Probe Y) (n : ℕ), (job ℓ g (v.invoice.order k m p) q J t n).Form k n D := by
  filter_upwards [DiagramBounds.eventually_large v.invoice.recipe J t v.invoice.budget]
    with D hd
  intro k M R p Y _ _ m hr hc K _ ℓ g q n
  obtain ⟨hr', hw⟩ := v.issued.sign _ _ _ hr
  rw [← hr'] at hd
  exact render_form (zero_lt_one.trans_le hr.one) (hc n) hd hw

end Budget
end
end SectionConjecture.LogBound.SeedEstimates
