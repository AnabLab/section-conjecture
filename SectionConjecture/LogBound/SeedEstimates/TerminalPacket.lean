import OAI.AlgebraicGeometry.ZilberPink.Availability.ScaleBounds
import SectionConjecture.LogBound.SeedEstimates.PrincipalMarks
import SectionConjecture.LogBound.SeedEstimates.PrincipalRequests

/-!
# The reference packet after shrinking

For the ordinary diagram in #2721, choose the home sheet above the
initial mark before reading the returns. A single nonvanishing condition
on that initial mark suffices for all ordered requests and picks.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree.Ordinary

open OAI.AlgebraicGeometry.ZilberPink Availability FlagGeneration GeometricDetection
open OAI.NumberTheory.Transcendence Groups PeriodBounds MarkedSystems FormalFlags
open Transport Period Nonstandard Grid SeedCategory FlagRealization
open scoped Classical LaurentSeries

private theorem upstairs {H : Hall} {Z : SystemData} (f : Pass H Z.X.H)
    {r : Z.X.H.A} (h : f.Inlet r) :
    ∀ᵂ M, ∀ s : Head ☆Z, ☆(Z.X.H.loc s r ≠ 0) →
      ∃ x : ★H.Mark, ☆(f.lift ⬡x = s) ∧
        ∀ {S : Transport.Scale} {v : S.Pick → Jump ☆Z}, Availability.Stage S ☆Z s v →
        ∃ mark : S.Pick → ★(EmbeddingReturn H),
          (∀ p, ☆((⬡(mark p)).x = ⬡x)) ∧ (∀ p, ☆((⬡(mark p)).pass f = ⬡(v p))) := by
  eventually M =>
  intro s hs
  obtain ⟨x, hx⟩ : ∃ x : ★H.Mark, ☆(f.lift ⬡x = s) := by
    transfer +merge [hs]
    obtain ⟨x,hx,-⟩ := principal_mark f h s hs
    exact ⟨x,hx⟩
  refine ⟨x,hx,?_⟩
  intro S v stage
  have each (p : S.Pick) :
      ∃ y : ★(EmbeddingReturn H), ☆((⬡y).x = ⬡x) ∧ ☆((⬡y).pass f = ⬡(v p)) := by
    have hop := stage.jump p
    unfold RightJump at hop
    transfer +merge [hop,hx]
    exact principal_return f h.principal _ _ (hx.trans hop.1.symm)
  choose mark first second using each
  exact ⟨mark,first,second⟩

universe z v

variable {K : IntermediateField ℚ ℂ} {Z : SystemData}
variable [Tangent.Current] [HodgeMetric.Rules] {ι : Type} [Finite ι]
    {D₀ : Desk K} {d E : Subtype (principal D₀)} {N : Generators d} {B : Tests N}
    {j : Pass d.1 Z.X.H}
variable {n : FI} {Y : EmbeddingReturn E.1 → PointComparison n}
    {F : ∀ (A : Type) [Field A], (E.1.A →+* A) → ModuleFlag A⸨X⸩ n}

/-- A reference packet for every permitted parent stage on the smaller
open. The selected home sheet is independent even of the list of returns.
No demand for nonvanishing at later picks remains. -/
theorem references_after_shrinking (t : Plan (Plan.evaluations E.1) n Y F)
    (h : ∀ s ∈ t.inputs, admissible d B.selection E s)
    (orders : ∀ c l, ((requests.{z,v} t h c).ask l).Ordered)
    (good : Z.X.Good) (share : SharedReturns N Z j) (hj : j.Principal) (i : d ≤ E)
    (D : Bare E.1.A (EmbeddingReturn E.1) ι) (hφ : ∀ p, D.φ p = E.1.eval p.y)
    (T : Set E.1.A) (fin : T.Finite) :
    let q := requests.{z,v} t h
    let f := j.comp (Desk.arrow (show d.1 ≤ E.1 from i))
    ∃ r : Z.X.H.A, f.Inlet r ∧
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
        ∀ c l, ∃ w : S.Pick → Jump ☆((q c).ask l).X,
          (∀ p, ☆((((q c).ask l).chain.back ⬡(mark p)).pass ((q c).ask l).f = ⬡(w p))) ∧
          Nonempty (((q c).ask l).Reference (Stage.mk ψ mark) measured w) := by
  intro q f
  have base : f.Principal := hj.comp (principal.transition d.property E.property i)
  obtain ⟨r, hr⟩ := base
  have refs := plan_references t h orders good share hj i D hφ T fin
  dsimp only at refs
  have cover := upstairs (Z := Z) f hr
  have homes := (Filter.eventually_all_finite fin).mpr fun a _ =>
    show ∀ᵂ M, ∀ (z : ★(EmbeddingReturn E.1)) (x : ★E.1.Mark), ☆((⬡z).x = ⬡x) →
        ☆(E.1.eval (⬡z).x a) = ☆(E.1.eval ⬡x a) from by
      eventually M =>
      intro z x e
      transfer +merge [e]
      rw [e]
  refine ⟨r,hr,?_⟩
  eventually M =>
  intro _ _ _ _ s hs
  obtain ⟨x,hx,above⟩ := ‡cover s hs
  refine ⟨x,hx,?_⟩
  intro S v stage
  obtain ⟨mark,first,second⟩ := above stage
  have hp := ‡Transport.Scale.Good.pick stage.good
  obtain ⟨ψ,values,entries,pairs⟩ := ‡refs hp mark stage second
  refine ⟨mark,ψ,first,second,?_,fun p a ha => (values p a ha).2,entries,pairs⟩
  obtain ⟨p⟩ := hp
  exact fun a ha => (values p a ha).1.trans (‡homes a ha _ _ (first p))

end SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree.Ordinary
