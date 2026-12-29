import SectionConjecture.LogBound.CostedLists.MenuClock
import SectionConjecture.LogBound.PriceChange.DisplacementRates

/-!
# One price for the displacement on the original arc

Trchoice 34–107. The inverse covers the whole origin fibre. A single
reserved entry pays for that total, the pool and the full substitution
at the unit height used by the clock. The sum of the displacements uses
the size of the fixed register, independently of the marking.
-/

set_option autoImplicit false
noncomputable section
namespace SectionConjecture.LogBound.CostedLists.PacketTable

open OAI.AlgebraicGeometry.ZilberPink OAI.NumberTheory.Transcendence
open PeriodBounds Arith HodgeBounds VolumeComparison Puiseux
open MarkedSystems PuiseuxBounds MovingGates Transport Adapter SeedEstimates
open PadicSchanuel.Polylogarithm Real
open CompositeHeights (Airy)

private theorem arc_amount {X U R A d c : ℝ}
    (hx : 1 ≤ X) (hU : 0 ≤ U) (hR : 0 ≤ R) (hd : 0 ≤ d)
    (hc : U + R + A + d + 4 ≤ c) :
    A * X ^ 2 + (U + R * X + 1 + d + 2 * X) + 1 ≤ c * X ^ 2 := by
  have hx' : X ≤ X ^ 2 := le_self_pow₀ hx (by decide)
  have h₁ := hx.trans hx'
  have h₂ := le_mul_of_one_le_right hU h₁
  have h₃ := mul_le_mul_of_nonneg_left hx' hR
  have h₄ := le_mul_of_one_le_right hd h₁
  have h₅ := mul_le_mul_of_nonneg_right hc (sq_nonneg X)
  linarith only [h₁, hx', h₂, h₃, h₄, h₅]

/-- The first conclusion is the numerical input to
`Wire.displacement_charge` at height one. The second is the arc
majorant on the same pool, for every wire and marked point. -/
theorem arc_motion {Z : Type} [Fintype Z] (C : Z → ℝ) (hc : ∀ z, 0 ≤ C z)
    (p : Nat.Primes) (c : ℕ) (L : ℝ) (hL : 0 ≤ L)
    {k : ℕ} (hk : 0 < k) {d U : ℝ} (hd : 0 ≤ d) (hU : 0 ≤ U)
    (B : Airy qbar) (hb : Emb.Budget B.val U)
    (P : Pool) {pool depth : ℕ} (charged : P.Charged depth (1 + log k) pool)
    (origin : ∃ z, U + (pool : ℝ) + (Radial.archRate p c L + 4) + d + 4 ≤ C z) :
    ∃ A : Airy qbar, (Emb.mean qbar A.val + 1) / 1 ≤
        ((∑ z, C z) + 1) * (1 + log k) ^ (Finset.univ.sup (fun _ : Z => (2 : ℕ))) ∧
      ∀ {X Y : Type} [Fintype Y] (w : Ink X) (V D : Airy qbar),
        geo (fun _ : Y => 1) (fun _ => 1) ≤ d →
        (∀ v, V v ≤ B v) → (∀ v, w.s v ≤ P.w.z v) →
        (∀ v, D v ≤ Radial.slope p c hL (k ^ 2) v) →
        ∀ v, newRate Y w V D (k ^ 2) v ≤ A v := by
  obtain ⟨z, hz⟩ := origin
  have hk' : 1 ≤ (k : ℝ) := by exact_mod_cast hk
  have hp : Emb.Budget P.w.s.val (pool * (1 + log k)) :=
    ⟨P.w.s.light, P.w.s.nonneg, charged.low⟩
  obtain ⟨A, ha, use⟩ := ArchSlice.Wire.joint_allowance (B + P.w.s)
    (Radial.slope p c hL (k ^ 2)) hk' hd (hb.add hp) (arc_square p c L hL k)
  refine ⟨A, ?_, fun {X Y} _ w V D hg hv hw hD => ?_⟩
  · haveI : Nonempty Z := ⟨z⟩
    rw [div_one, Finset.sup_const Finset.univ_nonempty]
    have hsum : C z ≤ ∑ i, C i :=
      Finset.single_le_sum (f := C) (fun i _ => hc i) (Finset.mem_univ z)
    exact (add_le_add ha.cost (le_refl 1)).trans
      (arc_amount (le_add_of_nonneg_right (log_nonneg hk')) hU (Nat.cast_nonneg _) hd
        (hz.trans (hsum.trans (le_add_of_nonneg_right zero_le_one))))
  · exact use w V D (k ^ 2) hg (by rw [Nat.cast_pow])
      (fun v => add_le_add (hv v) ((hw v).trans (P.w.zs v))) hD

end SectionConjecture.LogBound.CostedLists.PacketTable
