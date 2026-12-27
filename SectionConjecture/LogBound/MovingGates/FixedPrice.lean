import SectionConjecture.LogBound.FullRows.Uniform
import OAI.NumberTheory.Transcendence.VolumeComparison.Volume.Delta

/-!
# A fixed offset for the moving contribution to a marked block

§23.4, trchoice 34–55 and addendum Proposition 44. Once the markings and the
base substitution have been fixed, the same global offset applies at all
cloud indices. The order and the label set may still vary. Only the cusp pole
uses the moving order. The global slope is bounded before choosing a field.
-/

namespace SectionConjecture.LogBound.MovingGates

noncomputable section

open OAI.NumberTheory.Transcendence
open PeriodBounds MarkedSystems HodgeBounds PuiseuxBounds VolumeComparison Puiseux Arith
open CompositeHeights (Airy Fare)
open MarkedCharts

section

variable {J K : Type} [DecidableEq J] [Field K] [NumberField K]
  (w : Ink J) (φ : K →+* qbar) (b : Option Nat.Primes → ℝ)
  (nn : ∀ p, 0 ≤ b p) (sm : Summable b) (e : J → ℕ+) (j₀ : J) (m : ℕ)

/-- The archimedean and finite offsets together, independent of the field and
of the order used for the cusp pole. -/
theorem paid_offset : (paid (mint w φ b nn sm) e j₀ m).offset = ∑' p, b p := by
  simp [GrowthBudget.offset, paid, mint, Finset.expect_const Finset.univ_nonempty]

/-- Pressing to the chosen number field cannot increase the mean slope. -/
theorem paid_slope (j : J) :
    (paid (mint w φ b nn sm) e j₀ m).slope j ≤ Emb.mean qbar w.s.val :=
  minted_total (b := b) (nn := nn) (sm := sm)

/-- The estimate still holds when the prescribed local slopes are set to zero. -/
theorem paidZero_slope (T : Option Nat.Primes → Finset J) (j : J) :
    (paidZero (mint w φ b nn sm) e j₀ m T).slope j ≤ Emb.mean qbar w.s.val := by
  let s := paidZero (mint w φ b nn sm) e j₀ m T
  let t := paid (mint w φ b nn sm) e j₀ m
  refine le_trans ?_ (paid_slope w φ b nn sm e j₀ m j)
  refine (s.h_summable j).tsum_le_tsum (fun v => Finset.expect_le_expect ?_) (t.h_summable j)
  intro σ _
  change zeroOn (T v) (t.h v σ j) j ≤ t.h v σ j
  unfold zeroOn
  split
  · exact t.h_nonneg _ _ _
  · exact le_rfl

end

variable {J J' : Type} [Fintype J] [DecidableEq J] [Fintype J'] [DecidableEq J']
  {s : Subst J J' qbar} {S : Bottom} {M : MarkedChart S} {n : ℕ}
  {ι : Type} [Finite ι] {γ : ι → Fin (n + 1) → (M.F.A →+* Puiseux J qbar)}
  {e : J → ℕ+} {e' : J' → ℕ+} {j₀ : J} {w : Ink J} {w' : Ink J'}

/-- A single offset and a single constant part of the pole order. For fixed
order and field, even the whole budget is chosen before the labels, their
action and the permutations of the shear factors. -/
theorem stored_gate_subst_fixed (hγ : ∀ a, Lights w e j₀ (γ a)) (hs : s.Fits e e' j₀ w w')
    (C₁ : ℕ) (T : Option Nat.Primes → Finset J')
    (hz : ∀ v : Emb qbar, ∀ j ∈ T v.base, w'.h v j = 0) (h₀ : ∀ p, s.ι j₀ ∉ T p) :
    ∃ (C : ℝ) (m₀ : ℕ), ∀ (D : ℕ) {K : Type} [Field K] [NumberField K] (φ : K →+* qbar),
      (∀ a i y j, (γ a i y).coeff j ∈ Set.range φ) →
      (∀ j ∈ s.moved, ∀ a, (s.U j).coeff a ∈ Set.range φ) →
      ∃ t : GrowthBudget K e', t.offset = C ∧ (∀ j, t.slope j ≤ Emb.mean qbar w'.s.val) ∧
        (∀ v σ, ∀ j ∈ T v, t.h v σ j = 0) ∧
        t.m = pin e' (s.ι j₀) (2 * (30 * n * ((C₁ + 1) * D)) + m₀) ∧
        ∀ {L : Type} [Fintype L] [DecidableEq L] (ρ : M.G → Equiv.Perm L)
          (shear : ι → Fin (n + 1) → Equiv.Perm L) (a : ι),
          FullRows.Stored φ t (gate HahnSeries.C ρ D (C₁ * D) (shear a)
            fun i => substMarking s (γ a i) ((hγ a i).2.rooted s hs.kept)) := by
  obtain ⟨f, hf⟩ := FullRows.stored_gate_subst_zero_uniform hγ hs C₁ T hz h₀
  obtain ⟨b, nn, sm, top⟩ := f.2.envelope
  refine ⟨∑' p, b p, f.1, fun D {K} _ _ φ hφ hU => ?_⟩
  let m := 2 * (30 * n * ((C₁ + 1) * D)) + f.1
  refine ⟨paidZero (mint w' φ b nn sm) e' (s.ι j₀) m T,
    paid_offset w' φ b nn sm e' (s.ι j₀) m, paidZero_slope w' φ b nn sm e' (s.ι j₀) m T,
    fun v σ j hj => ite_eq_left hj, rfl, ?_⟩
  exact fun ρ shear => hf ρ shear D φ hφ hU b nn sm top

end
end SectionConjecture.LogBound.MovingGates
