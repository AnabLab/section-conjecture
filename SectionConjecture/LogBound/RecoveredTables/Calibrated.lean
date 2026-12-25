import SectionConjecture.LogBound.TargetAccuracy.Calibration
import SectionConjecture.LogBound.SignalReadings.Packet

/-!
# The calibrated complex pair at one measured test

Appendix A (`eq:realucal`) in the comparison table of Theorem
19.1. Pass from a finite realization to an exactly prescribed
column. The measured registers need only one bound on the second
moment, even after the window enumeration is chosen.
-/

namespace SectionConjecture.LogBound.RecoveredTables

noncomputable section
open OAI.NumberTheory.Transcendence Schanuel Schanuel.Presentation Schanuel.Pairing
open PadicSchanuel.LocalWeights
open SignalReadings
open OperandTests JointPlan Flags Volume Hubs UnitGrid Planning Realization Construction
local instance : Presentation.Sound := Presentation.Sound.holds
local instance [HasFullValueGroup] : ValuedLatticeLaws :=
  PadicSchanuel.ValuedLatticeTheory.holds.sound

variable {l n p h d m i j : ℕ} [Fact p.Prime] {σ : ℝ} {a : Test}
  {w : Setup l} {s : ℕ → ℕ} {r : (w.T.retain s).experiment.Outcome}
  {c : Catalogue w} {C : ComplexList w.B.d}
  {L : Lists p h d r.cloud (r.ok m)} {u : ∀ i ν, Torus p (L.dim i ν)}
  {ν : Request h d}

attribute [local instance] Programs.localSize Programs.complexSize
variable [HasFullValueGroup]

open MeasuredFlags
open scoped Classical


attribute [local instance] Operands.lattice Operands.book Operands.metric Operands.priced
variable {g : Flags.Transport}

open OAI.NumberTheory.Transcendence.PeriodBounds
variable {Γ : ℕ → Type} [∀ i, Fintype (Γ i)]
    {P : ℕ → Flags.Presentation} {k : ℕ → ℕ} {t T : ℝ} {b' : ℕ}
    {ω : Population Γ} {G : ∀ i, Set (Γ i)}
    {x : ∀ i, Γ i → MeasuredFlags.Reference h d → ℝ}
    {pairs : ∀ a, JointPlan.Pair c s r m j a g.arc.n σ}

variable {β B ε : ℝ}

variable {q : Pair c s r m j a g.arc.n σ}

/-- One instance of a change, retaining the charged programs.
Neither the approximation nor the calibration error needs to be
bounded at any individual lift or window. -/
theorem corrected (hb : 0 ≤ β) (hσ : β < σ)
    (hε : ε * (ε + 2 * B) ≤ (σ - β) ^ 2)
    (T : OperandTests.Programs q L u ν)
    (z : OperandTests.Points T.receiver) (w₀ t : OperandTests.Points T.source)
    (h₀ : z.Close (compiled _) σ) (h₁ : (compiled _).Close w₀ β)
    (h₂ : w₀.Targets t C (Planning.angle w s r j) σ)
    (hz : Displays g a z)
    (D : Fin g.arc.n → ℝ) (hD : ∀ i, 0 ≤ D i) (hB : rms D ≤ B)
    (he : rms (t.distances - D) ≤ ε) :
    ∃ v : OperandTests.Change q C L u ν, Displays g a v.atP ∧
      ∀ i, dist (v.target.x i) (v.target.y i) = D i * q.Rc := by
  have hcat : ∀ i, CAT.Space (T.source.X i) := fun i =>
    inferInstanceAs (CAT.Space (Cell (T.src i).forward.W (T.src i).forward.T))
  have hm := TargetAccuracy.raw hε t D hB he
  obtain ⟨u', t', h₁', h₂', hd, _, _⟩ :=
    TargetAccuracy.replace (compiled _) w₀ t hb (sub_pos.mpr hσ).le (add_sub_cancel _ _).le
      h₁ h₂ (fun i => D i * T.source.R) (fun i => mul_nonneg (hD i) T.source.positive.le) hm
  exact ⟨⟨T, z, u', t', h₀, h₁', h₂'⟩, hz, hd⟩

end
end SectionConjecture.LogBound.RecoveredTables
