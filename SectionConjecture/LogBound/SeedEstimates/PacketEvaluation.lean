import SectionConjecture.LogBound.SeedEstimates.OrderedAxes
import SectionConjecture.LogBound.SeedEstimates.RequestedEvaluation
import SectionConjecture.LogBound.SeedEstimates.TerminalPacket

/-!
# Ordered evaluation after one principal shrinking

For #2721 and #3672. On a principal refinement of a common marked
parent, lift the returns once. The detector data on both rays of every
requested pair are chosen before supplying the charts at the displaced
points. The exponent is chosen before the mark, the scale and the lifts.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree.Ordinary

open OAI.AlgebraicGeometry.ZilberPink Availability FlagGeneration GeometricDetection
open OAI.NumberTheory.Transcendence Groups PeriodBounds MarkedSystems FormalFlags
open Transport Period Nonstandard Grid SeedCategory FlagRealization
open scoped Classical LaurentSeries

universe z v

section
variable [Tangent.Current] {K : IntermediateField ℚ ℂ} {P : Desk K → Prop}
    {d E : Subtype P} {N : Generators d} {B : Tests N}

/-- Read only the comparison fields of a paired lift. No displaced
point is involved in these fields. PEmpty lets the same ordered request
evaluator run before choosing any displaced charts. -/
def PairRequest.Reference.atReference [M : World] [Arith M] [BandRules M] [AutWorld M] [IndexWorld M]
    {S : Transport.Scale} {u : Stage E.1.A (EmbeddingReturn E.1) S} {measured : Set S.Pick}
    {q : PairRequest B E} {w : S.Pick → Jump ☆q.X} (r : q.Reference u measured w) :
    q.Data u measured (PEmpty.elim : PEmpty.{z+1} → S.Pick) (fun _ => PEmpty.{v+1}) :=
  letI := r.finite
  r.data {
    depth := 0
    limited := Limited.zero
    step := fun c => PEmpty.elim c
    a := fun c => PEmpty.elim c
    b := fun c => PEmpty.elim c
    ready := fun c => PEmpty.elim c
    first_size := fun c => PEmpty.elim c
    second_size := fun c => PEmpty.elim c
    first_hit := fun c => PEmpty.elim c
    second_hit := fun c => PEmpty.elim c
    first := fun c => PEmpty.elim c
    second := fun c => PEmpty.elim c
    first_pin := fun c => PEmpty.elim c
    second_pin := fun c => PEmpty.elim c
    transport := fun c => PEmpty.elim c
    gauge := fun c => PEmpty.elim c
    dormant := fun c => PEmpty.elim c }

end

variable {K : IntermediateField ℚ ℂ} {Z : SystemData}
variable [Tangent.Current] {ι : Type} [Finite ι]
    {D₀ : Desk K} {d E : Subtype (principal D₀)} {N : Generators d} {B : Tests N}
    {j : Pass d.1 Z.X.H}
variable {n : FI} {Y : EmbeddingReturn E.1 → PointComparison n}
    {F : ∀ (A : Type) [Field A], (E.1.A →+* A) → ModuleFlag A⸨X⸩ n}

/-- One packet for the entire finite plan with the actual jumps, the
ordered references above them and the resulting evaluation. All picks
have the reference bounds. This does not assert any measurement law
or any transport comparison at a displaced centre. -/
theorem evaluation_after_shrinking (t : Plan (Plan.evaluations E.1) n Y F)
    (h : ∀ s ∈ t.inputs, admissible d B.selection E s)
    (nil : ∀ x, (Y x).N = 0)
    (good : Z.X.Good) (share : SharedReturns N Z j) (hj : j.Principal) (i : d ≤ E)
    (D : Bare E.1.A (EmbeddingReturn E.1) ι) (hφ : ∀ p, D.φ p = E.1.eval p.y)
    (T : Set E.1.A) (fin : T.Finite) :
    let q := requests.{z,v} t h
    let f := j.comp (Desk.arrow (show d.1 ≤ E.1 from i))
    ∃ (m : ℕ) (r : Z.X.H.A), f.Inlet r ∧
    ∀ᵂ M, ∀ [AutWorld M] [TwoAdic M] [BandRules M] [IndexWorld M]
      (s : Head ☆Z), ☆(Z.X.H.loc s r ≠ 0) →
      ∃ x : ★E.1.Mark, ☆(f.lift ⬡x = s) ∧
      ∀ {S : Transport.Scale} {v : S.Pick → Jump ☆Z}, Availability.Stage S ☆Z s v →
      ∃ (mark : S.Pick → ★(EmbeddingReturn E.1)) (ψ : E.1.A →+* S.K),
        (∀ p, ☆((⬡(mark p)).x = ⬡x)) ∧ (∀ p, ☆((⬡(mark p)).pass f = ⬡(v p))) ∧
        (∀ r ∈ T, S.K.subtype (ψ r) = ☆(E.1.eval ⬡x r)) ∧
        (∀ p, ∀ r ∈ T, S.twist p (ψ r) = ☆(E.1.eval (⬡(mark p)).y r)) ∧
        (Stage.mk ψ mark).entries t ∧
        ∀ measured : Set S.Pick, (∀ p ∈ measured, LowJump ☆Z S.k (v p)) →
        ∃ (w : ∀ c l, S.Pick → Jump ☆((q c).ask l).X)
          (a : ∀ c l, ((q c).ask l).Reference (Stage.mk ψ mark) measured (w c l)),
          (∀ c l p, ☆((((q c).ask l).chain.back ⬡(mark p)).pass ((q c).ask l).f = ⬡(w c l p))) ∧
          RealizedAt t (Stage.mk ψ mark) m
            (fun c => (q c).run (fun l => (a c l).atReference)) := by
  intro q f
  have : HodgeMetric.Rules := HodgeMetric.rules
  have orders (c) (l) : ((q c).ask l).Ordered := ordered_axes ((q c).ask l).Y
  obtain ⟨r, hr, refs⟩ := references_after_shrinking.{z,v} t h orders good share hj i D hφ T fin
  obtain ⟨m, apply_at⟩ := requested_evaluation.{z,v} t h nil
  refine ⟨m, r, hr, ?_⟩
  eventually M =>
  intro _ _ _ _ s hs
  obtain ⟨x, hx, at_x⟩ := ‡refs s hs
  refine ⟨x, hx, ?_⟩
  intro S v stage
  obtain ⟨mark, ψ, home, returns, here, there, entries, pairs⟩ := at_x stage
  refine ⟨mark, ψ, home, returns, here, there, entries, ?_⟩
  intro measured low
  choose w eq ref using pairs measured low
  let a := fun c l => Classical.choice (ref c l)
  refine ⟨w, a, eq, ?_⟩
  exact ‡apply_at (fun c l => (a c l).atReference) stage.good entries

end SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree.Ordinary
