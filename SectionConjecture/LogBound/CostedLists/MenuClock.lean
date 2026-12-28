import SectionConjecture.LogBound.CostedLists.WireMenu
import SectionConjecture.LogBound.CostedLists.ClockRates

/-!
# The measured clock on the issued menu

Pay for the whole substitution at the origin on one menu and at height
one. Use the coefficient fixed before applying the slope bound at k².
-/
set_option autoImplicit false
noncomputable section
namespace SectionConjecture.LogBound.CostedLists.PacketTable

open OAI.AlgebraicGeometry.ZilberPink OAI.NumberTheory.Transcendence
open PeriodBounds Arith HodgeBounds VolumeComparison Puiseux
open MarkedSystems PuiseuxBounds MovingGates Transport Adapter SeedEstimates

variable (p : Nat.Primes) (c : ℕ) (L : ℝ) (hL : 0 ≤ L)
open PadicSchanuel.Polylogarithm Real

variable {J Λ Z : Type} [Fintype J] [Fintype Λ] [Fintype Z]
    (s : J → Shape) (r : J → ℕ) (W : J → Type) [∀ j, Fintype (W j)]
    (C : Z → ℝ) (C₀ δ time : ℝ) (h₀ : 0 < C₀) (hδ : 0 < δ) (ht : 0 < time)
    (r₀ : ℕ) (bands : ℝ) (pool : ℕ) (inv geo₀ : ℝ)
    (lead : Bool → ℝ) (ld : Bool → ℕ) (other : Λ → ℝ) (od : Λ → ℕ)


local notation "tab" => wireMenu p c L s r W C C₀ δ time h₀ hδ ht r₀ bands pool inv geo₀ lead ld other od


include hL in
/-- Each ordered seed uses its own chart at each lift. The inverse
majorant and the scalar pool are shared within the bank. -/
theorem wire_clock {k : ℕ} (hk : 0 < k) (hg : 0 ≤ geo₀) (hi : 0 ≤ inv)
    (B : CompositeHeights.Airy qbar) (hb : Emb.Budget B.val inv)
    (P : Pool) (depth : ℕ) (charged : P.Charged depth (1 + log k) pool) :
    ∃ A : CompositeHeights.Airy qbar, (tab).rates.Covers k ((Emb.mean qbar A.val + 1) / 1) ∧
      ∀ {X Y : Type} [Fintype Y] (w : Ink X) (U D : CompositeHeights.Airy qbar),
        geo (fun _ : Y => 1) (fun _ => 1) ≤ geo₀ →
        (∀ v, U v ≤ B v) → (∀ v, w.s v ≤ P.w.z v) →
        (∀ v, D v ≤ Radial.slope p c hL (k ^ 2) v) →
        ∀ v, newRate Y w U D (k ^ 2) v ≤ A v := by
  have hk' : 1 ≤ (k : ℝ) := by exact_mod_cast hk
  have ha : 0 ≤ Radial.archRate p c L + 4 := by unfold Radial.archRate; positivity
  obtain ⟨A, pay, bound⟩ := (tab).covered_clock (some (.inr none)) hk' hg hi ha
    B _ P le_rfl le_rfl hb (arc_square p c L hL k) charged
  refine ⟨A, pay, fun {X Y} _ w U D hgeo hU hw hD => ?_⟩
  exact bound w U D (k ^ 2) hgeo (by rw [Nat.cast_pow]) hU hw hD

end SectionConjecture.LogBound.CostedLists.PacketTable
