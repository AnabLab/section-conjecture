import SectionConjecture.LogBound.TraceCharts.SeedOrbit
import OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice.Operator

/-!
# Operator bounds for the sampled Tate seed

Trchoice 89–114 and trmean 217–250. Evaluate the stored coefficient
budget on the cusp circle, including at the slope itself. Both the
unit and its inverse retain the same bound on every Fourier branch.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.TraceCharts

open OAI.NumberTheory.Transcendence VolumeComparison PeriodBounds Puiseux
open Schanuel.ThermalPrice InternalSheets FullRows PriceRows SignedSamples RowLaws
open scoped Classical Matrix.Norms.L2Operator

/-- The stored budget bounds both directions at any choice of phases. -/
theorem op_evalUnit_of_stored {J K X : Type} [Field K] [NumberField K] [Fintype J]
    [Fintype X] [DecidableEq X] {e : J → ℕ+} {φ : K →+* qbar}
    {s : GrowthBudget K e} {G : Air J qbar X}
    (hG : Stored φ s G) (τ : qbar →+* ℂ) {S : J → ℝ}
    (hS : ∀ j, s.h none (τ.comp φ) j ≤ S j) {z : J → ℂ}
    (hz : ∀ j, ‖z j‖ = rad e S j) :
    let b := Real.exp (s.b none (τ.comp φ) + depth e S s.m)
    let g := evalUnit τ z G (absoluteGate_of_stored hG τ hS hz)
    Op g.val b ∧ Op g⁻¹.val b := by
  intro b g
  have hi : Inside e s.m S z := ⟨fun j => (hz j).le, fun j _ => hz j⟩
  obtain ⟨ha, hb⟩ := hG.carries
  change Op (evalM τ z G.val) b ∧ Op (evalM τ z (G⁻¹).val) b
  rw [← hG.upU_downU, ← map_inv, upU_val, upU_val, evalM_up, evalM_up, op_iff, op_iff]
  exact ⟨(ha.bulk none (τ.comp φ)).op_le_arch rfl ha.pole hi hS,
    (hb.bulk none (τ.comp φ)).op_le_arch rfl hb.pole hi hS⟩

variable {κ : ℝ} {hk : 2 ≤ κ} {b j n : ℕ} {q : ℝ} {c : Parameters} {ι : Type}
  (m : MarkedRows hk b j n q (c.ordinary + c.privateDim)) (x : Arch c b ι)
  {X : Type} [Fintype X] [DecidableEq X]

attribute [local instance] MarkedRows.fintype MarkedRows.field MarkedRows.number

local notation "endpoint" => palette m x

variable {ψ : Unit ↪ m.L} {G : Air Unit qbar X} {price : GrowthBudget m.K (m.e ∘ ψ)}
  (hG : Stored m.ι price G)
  (hS : ∀ j, price.h none ((palette m x).1.1.comp m.ι) j ≤ m.S (ψ j))
  {N d : ℕ} {ζ : m.K} (h : IsPrimitiveRoot ζ d) {js jc : m.L} (hψ : ψ () = jc)

/-- The bound is independent of the cusp phase and the sigma sample. -/
theorem op_evalUnit_seed_cusp (k : Fin d) :
    let B := Real.exp (price.b none ((endpoint).1.1.comp m.ι) +
      depth (m.e ∘ ψ) (m.S ∘ ψ) price.m)
    let g := evalUnit (endpoint).1.1 _ G (absolute_seed_cusp m x hG hS h hψ k)
    Op g.val B ∧ Op g⁻¹.val B := by
  have hω : ‖(endpoint).1.1 (m.ι ζ)‖ = 1 :=
    FourierPump.norm_eq_one_of_pow_eq_one (Nat.ne_of_gt (Fin.pos k))
      (by rw [← map_pow, ← map_pow, h.pow_eq_one, map_one, map_one])
  refine op_evalUnit_of_stored hG (endpoint).1.1 (S := m.S ∘ ψ) hS
    (z := fun _ => tint m.e m.S (endpoint).2 jc * (endpoint).1.1 (m.ι ζ) ^ k.val) ?_
  rintro ⟨⟩
  simp only [norm_mul, norm_pow, hω, one_pow, mul_one, norm_tint, rad,
    Function.comp_apply, hψ]

/-- The same bound for the seed at the actual renamed Fourier argument. -/
theorem op_evalUnit_seed_read (hj : js ≠ jc) (l : Fin N) (k : Fin d) :
    let B := Real.exp (price.b none ((endpoint).1.1.comp m.ι) +
      depth (m.e ∘ ψ) (m.S ∘ ψ) price.m)
    let g := evalUnit (endpoint).1.1 _ G (absolute_seed_read m x hG hS h hψ hj l k)
    Op g.val B ∧ Op g⁻¹.val B := by
  rw [← evalUnit_seed_read m x hG hS h hψ hj l k]
  exact op_evalUnit_seed_cusp m x hG hS h hψ k

end SectionConjecture.LogBound.TraceCharts
