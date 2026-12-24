import SectionConjecture.LogBound.ThermalSamples.Grid

/-!
# The charged receiver price at a retained cloud

Sections 17 and 23. Use the valuation and lift of the arithmetic
rows. Keep the actual cloud ultrafilter in the charged system.
-/

namespace SectionConjecture.LogBound.TestedSelection

noncomputable section

open Filter Topology MeasureTheory OAI.NumberTheory.Transcendence
open PeriodBounds PeriodBounds.ExactCosts VolumeComparison Arith
open PadicSchanuel.LocalWeights Schanuel.ThermalPrice FlagTests Schanuel.Presentation
open scoped EmbeddingLaw

local instance : OriginalSpaceLaws := OriginalSpaceLaws.holds

variable {p : ℕ} [Fact p.Prime] {R : Roof qbar Set.univ}
  {U : Ultrafilter ℕ} {τ : ℕ → ℕ} {a : ℝ}

/-- One retained charge on the original cloud. The charge can
be either larger or smaller than the placement step. -/
def burn (hu : U.toFilter ≤ atTop) (ht : StrictMono τ) (ha : 0 < a) : ChargeScale ℕ where
  U := U
  eps i := max 1 a * tick (τ i)
  eps_pos i := mul_pos (lt_max_of_lt_left one_pos) (tick_pos _)
  eps_zero := by simpa using
    ((tick_tendsto.comp ht.tendsto_atTop).mono_left hu).const_mul (max 1 a)
  step i := tick (τ i)
  step_pos _ := tick_pos _
  step_le _ := le_mul_of_one_le_left (tick_pos _).le (le_max_left _ _)
  t i := a * tick (τ i)
  t_pos _ := mul_pos ha (tick_pos _)
  t_le _ := mul_le_mul_of_nonneg_right (le_max_right _ _) (tick_pos _).le
  bounded := ⟨max 1 a, fun _ => le_rfl⟩

variable (w : ChargeScale ℕ) [HasFullValueGroup] (g : PriceSelection.Fountain p)
  (v : ∀ i, Warm (JointSampling.prime p) (w.t i))

/-- Use the lift that occurs in the price of a finite-place
row. The cloud may be evaluated from either side. -/
def system (side : ℕ → Side) : PriceSystem ℕ :=
  PriceSystem.frost w .full side (fun i => g.deluge.lift.up (v i))

/-- The price system and the original observation agree on
every rational tensor, including those outside the tests. -/
theorem agree (side : ℕ → Side) (i : ℕ) :
    Matches (system w g v side).fire ((system w g v side).price i) (v i) :=
  Matches.lift g.deluge.lift .full (v i)

/-- The ceiling and the full template laws use the same lift
as the actual charge in the arithmetic tests. -/
theorem laws (L : Lease R (JointSampling.prime p) trivial) (side : ℕ → Side)
    (h : ∀ᶠ i in w.U, v i ∈ L.good (w.step i) (w.t i)) :
    Ceiling R (JointSampling.prime p) (system w g v side) ∧
      FlagTemplateLaws (system w g v side) := by
  have hm : ∀ᶠ i in (system w g v side).U,
      ∃ Q ∈ L.good ((system w g v side).step i) ((system w g v side).t i),
        Matches (system w g v side).fire ((system w g v side).price i) Q :=
    h.mono fun i hi => ⟨v i, hi, agree w g v side i⟩
  exact ⟨L.ceiling _ hm, L.flagTemplateLaws _ (fun _ _ => trivial) hm⟩

/-- The finite-place environment under the gate programs uses
the original indices, the given charges and these very prices. -/
def environment (side : ℕ → Side) : ValuedEnvironment ℕ :=
  w.envₚ side (fun i => g.deluge.lift.up (v i))

end
end SectionConjecture.LogBound.TestedSelection
