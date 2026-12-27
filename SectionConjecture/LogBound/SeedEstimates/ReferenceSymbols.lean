import SectionConjecture.LogBound.SeedEstimates.GeometricLeaves
import SectionConjecture.LogBound.SeedEstimates.InputOrigins
import OAI.AlgebraicGeometry.ZilberPink.Availability.PairedSymbols
import OAI.AlgebraicGeometry.ZilberPink.Availability.SymbolOps
import OAI.AlgebraicGeometry.ZilberPink.HodgeMetric.DeligneEstimate
import OAI.AlgebraicGeometry.ZilberPink.HodgeMetric.MovingCusp

/-!
# Reference symbols for the selected ordinary inputs

For #2721, trperiod 1145–1151. The sums in the ordinary diagram join
different occurrences. Inside a single occurrence only the paired rays,
the unit, duals and tensor products have to be evaluated. Use both arms
of the very same certified return in the paired case.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree

noncomputable section

open OAI.AlgebraicGeometry.ZilberPink Availability FlagGeneration GeometricDetection
open OAI.NumberTheory.Transcendence Groups PeriodBounds MarkedSystems FormalFlags
open Transport Period Nonstandard Grid
open scoped LaurentSeries

universe z v

variable [Tangent.Current] {K : IntermediateField ℚ ℂ} {P : Desk K → Prop}
    {d D : Subtype P} {A : Ordinary.RaySelection P}

/-- No sum inside this input. Sums are still allowed in the plan. -/
def Seed.withoutSum {R T : Type} [CommRing R] {n : FI} {B F}
    (s : Seed R T n B F) : Prop := by
  induction s with
  | pair | unit => exact True
  | plus => exact False
  | dual _ h => exact h
  | tensor _ _ h k => exact h ∧ k

theorem Seed.withoutSum.pull {H J : Desk K} {n : FI} {B F}
    {s : Seed H.A (EmbeddingReturn H) n B F} (h : s.withoutSum) (f : Pass J H) :
    (s.pullMarked f).withoutSum := by
  induction s with
  | pair | unit => trivial
  | plus => exact h.elim
  | dual _ ih => exact ih h
  | tensor _ _ ih jh => exact And.intro (ih h.1) (jh h.2)

theorem Ordinary.Derivation.withoutSum {s : Input D.1.A (EmbeddingReturn D.1)}
    (h : Derivation d A D s) : s.seed.withoutSum := by
  induction h with
  | pair | unit => trivial
  | pull i _ ih => exact ih.pull (Desk.arrow (show _ ≤ _ from i))
  | dual _ ih => exact ih
  | tensor _ _ ih jh => exact And.intro ih jh

/-- The original frame, weight zero and powered section at the reference
marks. No displaced sample or choice of a new gauge enters the proof. -/
theorem Supplies.powered :
    ∀ᵂ M, ∀ [BandRules M] [AutWorld M] [IndexWorld M]
      {S : Transport.Scale}, S.Good → ∀ {R T : Type} [CommRing R] {u : Stage R T S}
      {measured : Set S.Pick} {Ctr : Type z} {pk : Ctr → S.Pick} {L : Ctr → Type v}
      {n : FI} {B F} {s : Seed R T n B F} {a : LeafData S Ctr L},
      Supplies u measured pk L s a → s.withoutSum →
      ∃ x : S.PhaseSection (ixOf a.ν.J), S.Symbol a.ν.Y a.ν.G a.ν.E 0 x ∧ S.Powered x := by
  have : HodgeMetric.Rules := HodgeMetric.rules
  eventually M =>
  intro _ _ _ S good R T _ u measured Ctr pk L n B F s a h
  have := ‡TwoAdic.event
  induction h with
  | pair r t =>
    intro _
    obtain ⟨x,hx,sx⟩ := ‡(EstimateFamily.Cert.symbol HodgeMetric.settled) r.cert good r.left
    obtain ⟨y,hy,sy⟩ := ‡(EstimateFamily.Cert.symbol HodgeMetric.settled) r.cert good r.right
    have e := ‡Scale.Symbol.tensor good hx (‡Scale.Symbol.dual hy)
    rw [add_neg_cancel] at e
    exact ⟨_, e, .atom r.cert.rooted sx sy⟩
  | unit =>
    intro _
    exact ⟨_, ‡Scale.symbol_unit good, .unit _ (ixOf_finite _)⟩
  | plus => exact fun h => h.elim
  | dual _ ih =>
    intro h
    obtain ⟨x,hx,sx⟩ := ih h
    have e := ‡Scale.Symbol.dual hx
    rw [neg_zero] at e
    exact ⟨_,e,sx.dual⟩
  | tensor _ _ ih jh =>
    intro h
    obtain ⟨x,hx,sx⟩ := ih h.1
    obtain ⟨y,hy,sy⟩ := jh h.2
    have e := ‡Scale.Symbol.tensor good hx hy
    rw [add_zero] at e
    exact ⟨_,e,sx.tensor sy⟩

/-- Use the references supplied at the actual positions of the plan.
Comparison in the two prescribed bases is a separate input, at the same
positions and with the same leaves. -/
theorem Ordinary.reference_leaves
    {i : FI} {B : EmbeddingReturn D.1 → PointComparison i}
    {F : ∀ (T : Type) [Field T], (D.1.A →+* T) → ModuleFlag T⸨X⸩ i}
    (p : Plan (Plan.evaluations D.1) i B F)
    (h : ∀ s ∈ p.inputs, admissible d A D s) :
    ∀ᵂ M, ∀ [BandRules M] [AutWorld M] [IndexWorld M]
      {S : Transport.Scale}, S.Good → ∀ {u : Stage D.1.A (EmbeddingReturn D.1) S}
      {measured : Set S.Pick} {Ctr : Type z} {pk : Ctr → S.Pick} {L : Ctr → Type v}
      (a : p.tree.Code → LeafData S Ctr L),
      (∀ c, Supplies u measured pk L (p.tree.input c).2.seed (a c)) →
      (∀ c, let s := (p.tree.input c).2
            u.matches s.n s.shot s.flag (a c).ν.Y (a c).ν.G) →
      let ν := fun c => (a c).node c
      ∃ x : ∀ c, S.PhaseSection (ixOf (ν c).J), u.leaves p ν x := by
  obtain ⟨g⟩ := (origins_iff p).mp h
  eventually M =>
  intro _ _ _ S good u measured Ctr pk L a supplied matched ν
  choose x hx using fun c => ‡Supplies.powered good (supplied c) (g c).withoutSum
  exact ⟨x, fun c => ⟨rfl, matched c, hx c⟩⟩

end
end SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree
