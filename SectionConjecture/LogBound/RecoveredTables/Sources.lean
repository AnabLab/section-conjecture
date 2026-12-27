import SectionConjecture.LogBound.RecoveredTables.Registered
import SectionConjecture.LogBound.RaySizes.Signal
import SectionConjecture.LogBound.OperandTests.Endpoints

/-!
# The measured data with the source points as targets

Theorem 19.1 (`thm:pair5`), trchoice.tex 425–442 and Appendix A (`eq:realucal`). In
`RecoveredTables.Measures` take the target points `z'` to be the source points `y`. Then the
targets at the angle hold with listed error zero (`OperandTests.Points.Targets.refl`): the error of
the window at the phase is paid inside the corrections instead. At the leaf the signal scale is
pinned: with `k = w`, `T = w / 2` and `b' = m + 4`, `uSig` is the receiver unit `signal (w ^ 2) m`
(`RaySizes.uSig_half`, trmark.tex 68–83). So `Measures` follows from:
- the repetitions, the programs, the receiver and source points with their two closeness
  conditions;
- reports with `Rp = signal (w ^ 2) m`;
- the displays, the ray sizes, and the corrections against the source points.
-/

namespace SectionConjecture.LogBound.RecoveredTables

noncomputable section
open OAI.NumberTheory.Transcendence Schanuel Schanuel.Presentation Schanuel.Pairing
open PadicSchanuel.LocalWeights
open SignalReadings
open OperandTests JointPlan Flags Volume Hubs UnitGrid Planning Realization Construction
local instance sourcesPresentation : Presentation.Sound := Presentation.Sound.holds
local instance sourcesValuedLatticeLaws [HasFullValueGroup] : ValuedLatticeLaws :=
  PadicSchanuel.ValuedLatticeTheory.holds.sound

variable {l n p h d m i j : ℕ} [Fact p.Prime] {σ : ℝ}
  {w : Setup l} {s : ℕ → ℕ} {r : (w.T.retain s).experiment.Outcome}
  {c : Catalogue w} {C : ComplexList w.B.d}
  {L : Lists p h d r.cloud (r.ok m)} {u : ∀ i ν, Torus p (L.dim i ν)}
  {ν : Request h d}

attribute [local instance] Programs.localSize Programs.complexSize
variable [HasFullValueGroup]

open MeasuredFlags
open scoped Classical

attribute [local instance] Operands.lattice Operands.book Operands.metric Operands.priced

open OAI.NumberTheory.Transcendence.PeriodBounds
variable {Γ : ℕ → Type} [∀ i, Fintype (Γ i)]
  {P : ℕ → Flags.Presentation} {k : ℕ → ℕ} {t T : ℝ} {b' : ℕ}
  {ω : Population Γ} {G : ∀ i, Set (Γ i)}
  {x : ∀ i, Γ i → MeasuredFlags.Reference h d → ℝ} {g : Flags.Transport}
  {pairs : ∀ a, Pair c s r m j a g.arc.n σ} {β ε : ℝ}

/-- **The measured data with the source points as targets.** At the leaf scales
`T = k i / 2` and `b' = q + 4`, reports with `Rp = signal ((k i) ^ 2) q` have the pinned signal
scale (`RaySizes.uSig_half`). With `z' := y` the targets hold with listed error zero
(`Points.Targets.refl`), so the corrections are measured against the source points. -/
theorem Measures.of_sources (q : ℕ) (hk : 0 < k i) (hT : T = (k i : ℝ) / 2)
    (hb : b' = q + 4) (b₀ b₁ : (lifts P k t ω G x).Repetition i g.arc.n)
    (pr : ∀ a, OperandTests.Programs (pairs a) L u ν)
    (z : ∀ a, OperandTests.Points (pr a).receiver)
    (y : ∀ a, OperandTests.Points (pr a).source)
    (hz : ∀ a, (z a).Close (compiled _) σ) (hy : ∀ a, (compiled _).Close (y a) β)
    (hR : ∀ a, (pairs a).Rp = signal ((k i : ℝ) ^ 2) q)
    (hd : ∀ a, SignalReadings.Displays g a (z a))
    (hs : ∀ a yy, dist (g.arc.atlas yy).cold (g.arc.reference a yy) ^ 2 =
      RaySizes.raw (k i) T t b' *
        RaySizes.energy ((P i).registers.reference a) (2 * ((P i).s + 4)))
    (hc : ∀ a, rms ((y a).distances - fun jj =>
      x i ((if a = Test.H then b₁ else b₀).index jj) (MeasuredFlags.Reference.probe ν a)) ≤ ε) :
    Measures P k t T b' ω G x β ε i C L u ν g pairs := by
  refine ⟨b₀, b₁, pr, z, y, y, hz, hy, fun a => Points.Targets.refl _, fun a => ?_, hd, hs, hc⟩
  rw [hR a, hT, hb, RaySizes.uSig_half (by exact_mod_cast hk) q]

end
end SectionConjecture.LogBound.RecoveredTables
