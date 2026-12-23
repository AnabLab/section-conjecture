import SectionConjecture.LogBound.OperandTests.Changes

/-!
# Recovering the five readings from the two charged lists

Theorem 19.1, §§21.7 and 23.8. Associate the anchor and
geometric tests to the same weighted lift, with one permutation
on the four common references.
-/

namespace SectionConjecture.LogBound.OperandTests

noncomputable section

open OAI.NumberTheory.Transcendence Schanuel Schanuel.Presentation Schanuel.Pairing
open PadicSchanuel.LocalWeights
open Output.Family (weight)
open JointPlan Flags Volume Hubs UnitGrid Planning Realization Construction
local instance : Presentation.Sound := Presentation.Sound.holds
local instance [HasFullValueGroup] : ValuedLatticeLaws :=
  PadicSchanuel.ValuedLatticeTheory.holds.sound

variable {l n p h d m i j : ℕ} [Fact p.Prime] {σ : ℝ} {a : Test}
  {w : Setup l} {s : ℕ → ℕ} {r : (w.T.retain s).experiment.Outcome}
  {c : Catalogue w} {b : Pair c s r m j a n σ} {C : ComplexList w.B.d}
  {L : Lists p h d r.cloud (r.ok m)} {u : ∀ i ν, Torus p (L.dim i ν)}
  {ν : Request h d} {z : Window n}

attribute [local instance] Programs.localSize Programs.complexSize
variable [HasFullValueGroup]

open MeasuredFlags
open scoped Classical

/-- One transport per request. The pointwise identities involve
only the actual endpoints, references and anchor. The approximating
columns will be filled by the programs. -/
structure Readings (D : Lifts h d) (i : ℕ) (C : ComplexList w.B.d)
    (L : Lists p h d r.cloud (r.ok m)) (u : ∀ i ν, Torus p (L.dim i ν))
    (ν : Request h d) (g : Flags.Transport)
    (pairs : ∀ a, Pair c s r m j a g.arc.n σ) where
  common : D.Repetition i g.arc.n
  arc : D.Repetition i g.arc.n
  change : ∀ a, Change (pairs a) C L u ν
  receiver : ∀ a k, (change a).atP.distances k = g.actual a k
  anchor : ∀ a k,
    let h := if a = Test.H then k else g.e k
    dist (g.arc.atlas h).cold (g.arc.reference a h) ^ 2 =
      D.x i ((if a = Test.H then arc else common).index k)
        (MeasuredFlags.Reference.probe ν a, .anchor)
  geometric : ∀ a k, ((change a).target.distances k) ^ 2 =
    D.x i ((if a = Test.H then arc else common).index k)
      (MeasuredFlags.Reference.probe ν a, .distance)

variable {D : Lifts h d} {g : Flags.Transport}
  {pairs : ∀ a, Pair c s r m j a g.arc.n σ}
  (e : Readings D i C L u ν g pairs)

/-- Fill all five columns in the actual table, using the
same permutation for the common references. -/
def Readings.table : Table D i ν where
  move := g
  common := e.common
  arc := e.arc
  data a := (e.change a).window

/-- Anchor and geometric identifications on the original
weighted population, without comparing individual lifts at
different places. -/
theorem Readings.exact : e.table.Exact := by
  refine ⟨fun a => funext (e.receiver a), fun a k => ?_, e.geometric⟩
  have he : e.table.order a k = (if a = Test.H then k else g.e k) := by
    change (if a = Test.H then Equiv.refl (Fin g.arc.n) else g.e) k = _
    by_cases h : a = Test.H <;> simp [h]
    rfl
  rw [he]
  exact e.anchor a k

/-- Recover all the comparisons, with no new arithmetic
choices even when the prescribed index size is only
propositionally equal to the number of windows. -/
theorem realize (pairs : ∀ a, Pair c s r m j a n σ)
    (h : ∃ (g : Flags.Transport) (h : g.arc.n = n),
      Nonempty (Readings D i C L u ν g (h.symm ▸ pairs))) :
    ∃ t : Table D i ν, t.Exact ∧ ∃ he : t.move.arc.n = n, ∀ a,
      Nonempty (Comparison (pairs a) C L u ν (he ▸ t.data a)) := by
  obtain ⟨g, h, e⟩ := h
  subst n
  obtain ⟨z⟩ := e
  exact ⟨z.table, z.exact, rfl, fun a => ⟨(z.change a).comparison⟩⟩

end
end SectionConjecture.LogBound.OperandTests
