import SectionConjecture.LogBound.CostedLists.MenuClock

/-!
# One moving bound on the common list

Trchoice 89–104. Only the inverse estimate varies over the fixed
family of lifts. Use the scalar pool on the full seed product and the
same truncation bound as on the arc. Neither the number of frames on
a lift nor the number of windows occurs in the estimate.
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


open CompositeHeights (Airy)
open SeedEstimates.ArchSlice (Wire)

local notation "menu₀" => rows p c L s C₀ δ time h₀ hδ ht r₀ bands pool inv geo₀ lead ld other od
local notation "tab" =>
  wireMenu p c L s r W C C₀ δ time h₀ hδ ht r₀ bands pool inv geo₀ lead ld other od


private theorem common_amount {X H U R A d c : ℝ}
    (hx : 1 ≤ X) (hH : 1 ≤ H) (hU : 0 ≤ U) (hR : 0 ≤ R) (hA : 0 ≤ A) (hd : 0 ≤ d)
    (hc : U + R + A + d + 4 ≤ c) :
    U * X * H + (A * X ^ 2 + (0 + 1 + (d + R * X) + 2 * X)) ≤ c * X ^ 2 * H := by
  have hh := zero_le_one.trans hH
  have hx' : X ≤ X ^ 2 := le_self_pow₀ hx (by decide)
  have h₁ : X ≤ X ^ 2 * H :=
    hx'.trans (le_mul_of_one_le_right (sq_nonneg X) hH)
  have h₂ := hx.trans h₁
  have h₃ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hx' hU) hh
  have h₄ := mul_le_mul_of_nonneg_left h₁ hR
  have h₅ := mul_le_mul_of_nonneg_left h₂ hd
  have h₆ := mul_le_mul_of_nonneg_left (le_mul_of_one_le_right (sq_nonneg X) hH) hA
  have h₇ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc (sq_nonneg X)) hh
  linarith only [h₁, h₂, h₃, h₄, h₅, h₆, h₇]

include hL in
/-- The finite lift priced by a wire can depend on the issued row.
The majorant itself is fixed before reading any of those rows. -/
theorem wire_common {k : ℕ} (hk : 0 < k) (hg : 0 ≤ geo₀)
    {H : ℝ} (hH : 1 ≤ H) (U : Z → ℝ) (hU : ∀ z, 0 ≤ U z)
    (cost : ∀ z, U z + pool + (Radial.archRate p c L + 4) + geo₀ + 4 ≤ C z)
    (B : Z → Airy qbar)
    (hb : ∀ z, Emb.Budget (B z).val (U z * (1 + log k) * H))
    (P : Pool) (depth : ℕ) (charged : P.Charged depth (1 + log k) pool) :
    ∃ A : Airy qbar, (tab).rates.Covers k ((Emb.mean qbar A.val + 1) / H) ∧
      ∀ {X Y : Type} [Fintype Y] (w : Ink X) (V D : Airy qbar) (n : ℕ) (z : Z),
        geo (fun _ : Y => 1) (fun _ => 1) ≤ geo₀ → (n : ℝ) ≤ (k : ℝ) ^ 2 →
        (∀ v, V v ≤ B z v) → (∀ v, w.s v ≤ P.w.z v) →
        (∀ v, D v ≤ Radial.slope p c hL (k ^ 2) v) →
        ∀ v, newRate Y w V D n v ≤ A v := by
  have hk' : 1 ≤ (k : ℝ) := by exact_mod_cast hk
  have hA : 0 ≤ Radial.archRate p c L + 4 := by unfold Radial.archRate; positivity
  have hc : ∀ z, 0 ≤ C z := fun z => le_trans (by have := hU z; positivity) (cost z)
  let arc := Radial.slope p c hL (k ^ 2)
  let frame := Wire.allowance P.w.s (Airy.arch 0 le_rfl) arc hk' hg
  have hw : Emb.Budget P.w.s.val (pool * (1 + log k)) :=
    ⟨P.w.s.light, P.w.s.nonneg, charged.low⟩
  have hf := Wire.allowance_budget P.w.s (Airy.arch 0 le_rfl) arc hk' hg hw
    (Emb.budget_arch (le_refl (0 : ℝ))) (arc_square p c L hL k)
  obtain ⟨A, dom, pay, _⟩ :=
    (menu₀).displaced_axes s r W C (fun _ => 2) hk' hH hc B (fun _ => frame)
      (fun z => (add_le_add (hb z).cost hf.cost).trans
        (common_amount charged.budget hH (hU z) (Nat.cast_nonneg pool) hA hg (cost z)))
  refine ⟨A, pay, ?_⟩
  intro X Y _ w V D n z hgeo hn hV hw' hD v
  refine le_trans ?_ (dom z v)
  change D v + (V v + v.arch 1 + (v.arch _ + w.s v) + v.arch (log _)) ≤
    B z v + (arc v + (v.arch 0 + v.arch 1 + (v.arch geo₀ + P.w.s v) +
      v.arch (2 * (1 + log k))))
  rw [v.arch_zero]
  linarith only [hV v, (hw' v).trans (P.w.zs v), v.arch_mono hgeo, hD v,
    v.arch_mono (LocalPrice.truncation n hk' hn)]

end SectionConjecture.LogBound.CostedLists.PacketTable
end
