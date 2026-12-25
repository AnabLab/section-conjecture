import SectionConjecture.LogBound.OperandTests.Means

/-!
# Replacing the actual operands of compiled windows

The three replacements of §23.8 on the actual metric
spaces of the finite presentations. The first two use the
full sums of squared distances and the third uses (21.4).
-/

namespace SectionConjecture.LogBound.OperandTests

noncomputable section

open Filter Topology Flags Volume Sampling Construction Planning JointPlan

variable {l n m d : ℕ} {C : ComplexList d} {w : UnitAddTorus (Fin d)}
  {σ : ℝ}

attribute [local instance] Operands.lattice Operands.book Operands.metric Operands.priced
variable (P : Operands.{1} n)

/-- The actual pair, in the local spaces of the compiled
window. A different ordering may be used at each place. -/
structure Points (P : Operands.{1} n) where
  x : ∀ i, P.X i
  y : ∀ i, P.X i

/-- The displayed operands of the compiled forward test. -/
def compiled : Points P := ⟨P.x, P.y⟩

namespace Points

variable {P} (u v : Points P)

/-- Signal-normalized distance of the two displayed points. -/
def distances (i : Fin n) : ℝ := dist (u.x i) (u.y i) / P.R

/-- Replace both endpoints of the displayed pair. -/
def move : Move u.distances v.distances where
  X := P.X
  R := P.R
  pos := P.positive
  x := u.x
  y := u.y
  x' := v.x
  y' := v.y
  before := rfl
  after := rfl

/-- Root mean square cost of each approximation, stated as
a sum of squared raw distances in the original lattice. -/
def Close (σ : ℝ) : Prop :=
  (∑ i, dist (u.x i) (v.x i) ^ 2) ≤ n * (σ * P.R) ^ 2 ∧
  (∑ i, dist (u.y i) (v.y i) ^ 2) ≤ n * (σ * P.R) ^ 2

/-- Normalize only after summing all the squared costs. -/
theorem allowance {f : Fin n → ℝ} (hσ : 0 ≤ σ)
    (h : (∑ i, f i ^ 2) ≤ n * (σ * P.R) ^ 2) :
    rms (fun i => f i / P.R) ≤ σ := by
  have hn : 0 < (n : ℝ) := by exact_mod_cast P.pos
  have hr := P.positive
  refine Real.sqrt_le_iff.mpr ⟨hσ, ?_⟩
  rw [meanSq, ← Finset.mul_sum]
  simp_rw [div_pow]
  rw [← Finset.sum_div, inv_mul_le_iff₀ hn, div_le_iff₀ (by positivity)]
  simpa only [mul_pow, mul_assoc] using h

/-- Both actual operands are checked against their own
approximating operands in the very same order. -/
theorem Close.check {u v : Points P} (h : u.Close v σ) (hσ : 0 ≤ σ) :
    (u.move v).Check (fun e => rms e ≤ σ) :=
  ⟨allowance (P := P) (f := fun i => dist (u.x i) (v.x i)) hσ h.1,
   allowance (P := P) (f := fun i => dist (u.y i) (v.y i)) hσ h.2⟩

/-- Actual analytic list membership for the last transport. -/
def Targets (C : ComplexList d) (w : UnitAddTorus (Fin d)) (σ : ℝ) : Prop :=
  Listed C w σ (fun i => dist (u.x i) (v.x i) / P.R) ∧
    Listed C w σ (fun i => dist (u.y i) (v.y i) / P.R)

/-- The two listed targets can be different tests on the
same phase, or either endpoint can be exact. -/
theorem Targets.check {u v : Points P} (h : u.Targets v C w σ) :
    (u.move v).Check (Planning.Reference C w σ) :=
  ⟨h.1.reference, h.2.reference⟩

/-- A point is a listed target of itself: both errors vanish (`Listed`, first case). So the
targets of `RecoveredTables.measured` can be the source points, with the window error paid in
the corrections (Appendix A, trcal.tex 65–82). -/
theorem Targets.refl (u : Points P) : u.Targets u C w σ :=
  ⟨Or.inl (funext fun _ => by simp), Or.inl (funext fun _ => by simp)⟩

end Points

end
end SectionConjecture.LogBound.OperandTests
