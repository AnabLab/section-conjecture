import SectionConjecture.LogBound.RecoveredTables.MarkedNative
import SectionConjecture.LogBound.OperandTests.Physical
import SectionConjecture.LogBound.PassiveWindows.CopiedSource
import SectionConjecture.LogBound.SignalReadings.CopiedTransport

/-!
# Comparing a physical alternative at the common table length

Proof-PrescribedRows §§8–9, Proof-NativePanel §4 and trlist 45–94.
The physical receiver and source calculations can both be done on
the shorter list. Use a single copy numbering on the receiver and
any earlier numbering at infinity. Keep all weights and both signal
divisors unchanged.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.RecoveredTables

noncomputable section

open OAI.NumberTheory.Transcendence PadicSchanuel.LocalWeights PeriodBounds
open SignalReadings OperandTests JointPlan Flags Volume Hubs UnitGrid
open Planning Realization Construction
open MeasuredFlags Filter

variable {l p h d m i j : ℕ} [Fact p.Prime] {σ : ℝ}
  {w : Setup l} {s : ℕ → ℕ} {r : (w.T.retain s).experiment.Outcome}
  {c : Catalogue w}
  {L : Lists p h d r.cloud (r.ok m)} {u : ∀ i ν, Torus p (L.dim i ν)}
  {ν : Request h d}

attribute [local instance] Programs.localSize Programs.complexSize
variable [HasFullValueGroup] {Γ : ℕ → Type}
  {P : ℕ → Flags.Presentation} {k : ℕ → ℕ} {t : ℝ}
  {G : ∀ i, Set (Γ i)}
  {x : ∀ i, Γ i → MeasuredFlags.Reference h d → ℝ} {g : Flags.Transport}
  {β ε ρ B : ℝ}

open ProductDisks PassiveWindows
open scoped Classical

variable {z₀ : Regime} {k₀ : ℝ} {d₀ : ℕ}
  {Q : Request h d × Test → Grouped z₀ k₀ d₀} {phase : UnitAddTorus (Fin d₀)}

variable {N : Request h d → ℕ}
  (b : ∀ ν a, WindowCopies (N ν) (Q (ν, a)).n)

omit [HasFullValueGroup] in
/-- Copy payment and the phase errors at once for the full book.
The original book has exactly the same set of good phases. -/
theorem copied_book {δ η : ℝ} (hc : ∀ ν a j, BoundaryCosts.Cost.Paid ((Q (ν, a)).v j) δ) :
    (∀ ν a j, BoundaryCosts.Cost.Paid (((Q (ν, a)).pad (b ν a)).v j) δ) ∧
    ((∀ ν a, rms (((Q (ν, a)).pad (b ν a)).read phase) < η) ↔
      ∀ ν a, rms ((Q (ν, a)).read phase) < η) := by
  refine ⟨fun ν a => (Q (ν, a)).paid_pad (b ν a) (hc ν a), ?_⟩
  simp only [Grouped.rms_pad]

set_option maxHeartbeats 500000 in
/-- Repeat the transport and both programs, with all tested
operands in the order of the signed reports. Only the original
physical lengths enter the estimates, multiplicities and displays.
At the issued length these are conclusions. -/
theorem MarkedTests.of_copies (e : WindowCopies (N ν) g.arc.n)
    (y : ∀ a, Pair c s r m j a (N ν) σ) (hu : L.Chosen j u)
    (pr : ∀ a, OperandTests.Physical e (y a) L u ν)
    (z : ∀ a, OperandTests.Points (pr a).receiver) (X : Test → Γ i → ℝ)
    (w : ∀ a, MarkedSource (Q (ν, a)) m phase (X a) (pr a).source β ε)
    (hz : ∀ a, (z a).Close (compiled _) σ) (hd : ∀ a, SignalReadings.Displays g a (z a))
    (hs : ∀ a yy, dist (g.arc.atlas yy).cold (g.arc.reference a yy) ^ 2 =
      RaySizes.raw (k i) ((k i : ℝ) / 2) t (m + 4) *
        RaySizes.energy ((P i).registers.reference a) (2 * ((P i).s + 4)))
    {c₀ c₁ : ℕ}
    (hc : ∀ b, (Finset.univ.filter ((w .F).lift · = b)).card = c₀)
    (ha : ∀ b, (Finset.univ.filter ((w .H).lift · = b)).card = c₁)
    (hi : ∀ a, a ≠ .H → ∀ l, (w a).index l = (w .F).index l)
    (hg : ∀ a b, b ∈ G i → |X a b - x i b (MeasuredFlags.Reference.probe ν a)| ≤ ρ)
    (hb : ∀ a b, |X a b| ≤ B) :
    MarkedTests P k t G x β ε ρ B i L u ν (g.pad e) y
      (fun v => (Q (v.1, v.2)).pad (b v.1 v.2)) phase := by
  refine ⟨fun a => (pr a).programs hu, fun a => e.points (z a), X,
    fun a => (w a).pad e (b ν a), (b ν .F).count * c₀, (b ν .H).count * c₁,
    fun a => e.close (P := (pr a).receiver) (u := z a) (v := compiled _) (hz a),
    fun a => (hd a).pad e,
    fun a l => hs a (e.index l), ?_, ?_, ?_, hg, hb⟩
  · intro γ
    exact ((Q (ν, .F)).card_original (b ν .F) (w .F).lift γ).trans
      (congrArg (_ * ·) (hc γ))
  · intro γ
    exact ((Q (ν, .H)).card_original (b ν .H) (w .H).lift γ).trans
      (congrArg (_ * ·) (ha γ))
  · intro a h l
    exact ((w a).pad_index e (b ν a) l).trans
      ((hi a h (e.index l)).trans ((w .F).pad_index e (b ν .F) l).symm)

end
end SectionConjecture.LogBound.RecoveredTables
