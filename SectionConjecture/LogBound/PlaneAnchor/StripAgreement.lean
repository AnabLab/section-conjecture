import SectionConjecture.LogBound.PlaneAnchor.StripPatch
import SectionConjecture.LogBound.PlaneAnchor.StripTurn

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.MarkedStrip

open OAI.NumberTheory.Transcendence PeriodBounds.MarkedSystems
open Filter Matrix
open scoped Topology Matrix.Norms.Elementwise

variable {H : Hall} {n : Type} [Fintype n] [DecidableEq n] {V : Panel 2 H n}
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {x : X} {w : X → ℂ} {x' : Y} {w' : Y → ℂ}

/-- Two charts computing the same untwisted limit with the same strip turn
have compatible residues and regular values at the face. Both comparisons
use the actual change between their markings through the strip. -/
theorem boundary_agreement (S : MarkedStrip V x w) (S' : MarkedStrip V x' w')
    {ι : Type*} {l : Filter ι} [NeBot l] {f : ι → Matrix n n ℂ} {B B' D : GL n ℚ}
    (hd : (1 + S.N) * B.val = B.val * D.val)
    (hf : Tendsto f l (𝓝 (B.inv.map (algebraMap ℚ ℂ) * S.U x)))
    (hd' : (1 + S'.N) * B'.val = B'.val * D.val)
    (hf' : Tendsto f l (𝓝 (B'.inv.map (algebraMap ℚ ℂ) * S'.U x'))) :
    S'.N * (B' * B⁻¹).val = (B' * B⁻¹).val * S.N ∧
    S'.U x' = (B' * B⁻¹).val.map (algebraMap ℚ ℂ) * S.U x ∧
    ∀ {m s t : H.Mark}, (∃ e, V.shift m s e = B) → (∃ e, V.shift m t e = B') →
      ∃ e, V.shift s t e = B' * B⁻¹ := by
  refine ⟨?_, ?_, ?_⟩
  · have h : (B' * B⁻¹).val * B.val = B'.val := by
      rw [← Units.val_mul, mul_assoc, inv_mul_cancel, mul_one]
    have eq : (1 + S'.N) * (B' * B⁻¹).val = (B' * B⁻¹).val * (1 + S.N) := by
      apply B.mul_left_inj.mp
      rw [Matrix.mul_assoc, h, hd', Matrix.mul_assoc, hd, ← Matrix.mul_assoc, h]
    rw [Matrix.add_mul, Matrix.one_mul, Matrix.mul_add, Matrix.mul_one] at eq
    exact add_left_cancel eq
  · rw [Units.val_mul, show (B⁻¹).val = B.inv from rfl, Matrix.map_mul,
      Matrix.mul_assoc, tendsto_nhds_unique hf hf',
      ← Matrix.mul_assoc, ← Matrix.map_mul, B'.val_inv,
      Matrix.map_one _ (map_zero _) (map_one _), Matrix.one_mul]
  · rintro m s t ⟨e, he⟩ ⟨d, hd''⟩
    refine ⟨e.symm.trans d, ?_⟩
    rw [V.shift_trans _ _ _ e.symm d, V.shift_symm m s e, he, hd'']

end SectionConjecture.LogBound.PlaneAnchor.MarkedStrip
