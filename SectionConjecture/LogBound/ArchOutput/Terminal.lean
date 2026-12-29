import SectionConjecture.LogBound.FullRows.EvaluatedInverse
import SectionConjecture.LogBound.FullRows.LeafSeries
import SectionConjecture.LogBound.ScanReading.Gates
import SectionConjecture.LogBound.ScanReading.Wires

/-!
# Reading the relative terminal gate on the frequency belt

Trmean 22–31, 190–222 and Proof-PrescribedRows §§3–4. Apply the inverse
of the second terminal action after each action. The second gate cancels
and the first reads the relative unit, with the inverse on the left.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.ArchOutput

noncomputable section

open Matrix OAI.NumberTheory.Transcendence PeriodBounds VolumeComparison Puiseux Groups
open Schanuel Presentation Circuit FullRows
open scoped Kronecker

variable {ι : Type} {W : Env ι} {X : ThermalReg W.thermalScale}
    {J K Y : Type} [Fintype J] [Field K] [Fintype Y] [DecidableEq Y]
    {k : ι} {n : ℕ} (p : Port J K .arch) (r : Fin n × X k ≃ Y)

/-- The last action of one operand at a single port, including both
directions of absolute convergence as required in the positive row. -/
abbrev LastAt (T : X ⇝ X) (L : (Matrix Y Y (Puiseux J K))ˣ) : Prop :=
  p.Absolute L.val ∧ p.Absolute L.inv ∧
    (ScanReading.replicate n (ScanReading.unit T k)).val = (p.evalM L.val).submatrix r r

/-- Both terminal gates of the internal copy read the identity for
any numbering of the ports. -/
theorem LastAt.one : LastAt p r idG 1 := by
  refine ⟨absoluteM_one, absoluteM_one, ?_⟩
  change (1 : Matrix (Fin n) (Fin n) ℂ) ⊗ₖ (1 : Matrix (X k) (X k) ℂ) = _
  rw [one_kronecker_one]
  exact (evalM_one_submatrix p r).symm

/-- Extend an active gate by identity on the passive belt. The
active port equivalence is the only numbering to be supplied. -/
theorem LastAt.pad (n : ℕ) (e : X k ≃ Y) {T : X ⇝ X}
    {L : (Matrix Y Y (Puiseux J K))ˣ} (h : AbsoluteGate p.σ p.z L)
    (ht : T.mat k = (p.evalM L.val).submatrix e e) :
    LastAt p ((Equiv.refl (Fin n)).prodCongr e) T (glTens (1, L)) := by
  have ha := AbsoluteGate.one (X := Fin n) (σ := p.σ) (z := p.z) |>.kron h
  refine ⟨ha.1, ha.2, ?_⟩
  change (1 : Matrix (Fin n) (Fin n) ℂ) ⊗ₖ T.mat k = _
  rw [glTens_val, Units.val_one, Port.evalM_kron (p := p) absoluteM_one h.1,
    Port.evalM_one, ht]
  rfl

/-- Read both relative terminal actions with one numbering. The
second action is literally the identity, so the transfer can also
be the identity. The evaluated inverse follows from the unit law. -/
theorem relative_last (T : Bool → X ⇝ X) (L : Bool → (Matrix Y Y (Puiseux J K))ˣ)
    (h : ∀ b, LastAt p r (T b) (L b)) :
    ∀ b : Bool, LastAt p r (if b then idG else T false ⨟ invG (T true))
      (if b then 1 else (L true)⁻¹ * L false) := by
  intro b
  cases b
  · obtain ⟨ha, ha', h₀⟩ := h false
    obtain ⟨hb, hb', h₁⟩ := h true
    have hi := eq_evalM_inv_of_mul_eq_one p r (L true) hb hb' h₁
      (ScanReading.replicate n (ScanReading.unit (T true) k)).val_inv
    change LastAt p r (T false ⨟ invG (T true)) ((L true)⁻¹ * L false)
    refine ⟨hb'.mul ha, ha'.mul hb, ?_⟩
    have hm : (ScanReading.replicate n (ScanReading.unit (T false ⨟ invG (T true)) k)).val =
        (ScanReading.replicate n (ScanReading.unit (T true) k)).inv *
        (ScanReading.replicate n (ScanReading.unit (T false) k)).val := by
      change (1 : Matrix (Fin n) (Fin n) ℂ) ⊗ₖ ((T true).back k * (T false).mat k) =
        (1 ⊗ₖ (T true).back k) * (1 ⊗ₖ (T false).mat k)
      rw [← mul_kronecker_mul, Matrix.one_mul]
    rw [hm, hi, h₀, submatrix_mul_equiv, ← Port.evalM_mul hb' ha]
    rfl
  · exact LastAt.one p r

end
end SectionConjecture.LogBound.ArchOutput
