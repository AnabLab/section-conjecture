import SectionConjecture.LogBound.SeedEstimates.LandingAssembly
import SectionConjecture.LogBound.SeedEstimates.FibreRelations

/-!
# A displaced measurement over the reference inputs

The input data may have been supplied with no centres. Use the same
chosen lifts and build only the landing charts at the stage of use.
-/

set_option autoImplicit false
noncomputable section
namespace SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree.Ordinary.Requests

open OAI.AlgebraicGeometry.ZilberPink Availability FlagGeneration GeometricDetection
open OAI.NumberTheory.Transcendence Groups Matrix PeriodBounds MarkedSystems FormalFlags
open Nonstandard Grid Transport OrdinaryTree

universe z v w

variable {K : IntermediateField ℚ ℂ} {P : Desk K → Prop} {d E : Subtype P}
    [Tangent.Current] {N : Generators d} {B : Tests N}
    {s : Input E.1.A (EmbeddingReturn E.1)} {q : Requests.{z,v} B E s} {a : q.Emission}

section

variable [M : World] [Arith M] [AutWorld M] [BandRules M] [IndexWorld M]
    {S : Transport.Scale} {A : Type w}

variable {u : Stage E.1.A (EmbeddingReturn E.1) S}
  {measured : Set S.Pick} {Ctr : Type z} {pk : Ctr → S.Pick} {L : Ctr → Type v}

/-- Compute the centre grading in the original ordered product. The
inputs are the two copies of the grading at each displaced landing.
There is no dependence on a choice of label or sampling angle. -/
def Assembly.centreGrading (f : Assembly q a) (b : ∀ i, (q.ask i).Data u measured pk L)
    {p : S.Pick} (t : ∀ i, LandingChart (b i).lift p A) : GL (q.run b).ν.J (★ℂ) := by
  induction f with
  | pair => exact (t ()).grading
  | unit => exact 1
  | dual _ ih => exact glDual (ih b t)
  | tensor _ _ ih jh =>
    exact glTens (ih (fun i => b (.inl i)) (fun i => t (.inl i)),
      jh (fun i => b (.inr i)) (fun i => t (.inr i)))

/-- The original ordered fuel node with the computed grading and normalized move. -/
theorem Assembly.over_reference (f : Assembly q a) (b : ∀ i, (q.ask i).Data u measured pk L)
    {p : S.Pick} (t : ∀ i, LandingChart (b i).lift p A) :
    (f.landed (fun i => (t i).data)).ν = diagonalNode (q.run b).ν (f.centreGrading b t) := by
  induction f with
  | pair => exact (t ()).reference (b ()).chart
  | unit => exact LeafData.atFibre_unit
  | dual _ ih => exact LeafData.atFibre_dual (ih b t)
  | tensor _ _ ih jh =>
    exact LeafData.atFibre_tensor (ih (fun i => b (.inl i)) (fun i => t (.inl i)))
      (jh (fun i => b (.inr i)) (fun i => t (.inr i)))

end

theorem Assembly.on_chart (f : Assembly q a) :
    ∀ᵂ M, ∀ [IndexWorld M] [AutWorld M] [BandRules M]
      {S : Transport.Scale} {u : Stage E.1.A (EmbeddingReturn E.1) S}
      {measured : Set S.Pick} {Ctr : Type z} {pk : Ctr → S.Pick} {L : Ctr → Type v}
      (b : ∀ i, (q.ask i).Data u measured pk L)
      {p : S.Pick} {A : Type w} (t : ∀ i, LandingChart (b i).lift p A)
      (l : A) {β : ★ℝ} (w : β ∈ Set.Icc S.b₀ S.b₁) (h : S.Phase β)
      {a : ★Arena} {d : ℕ} (_o : OrientationData S.k β a d),
      Limited S.C → 2 * ((d + 3 : ℕ) : ★ℝ) ≤ S.C →
      OnLanding p l d w h (f.landed (fun i => (t i).data)) q.exponent := by
  have costs := Filter.eventually_all.mpr (fun i : q.Slot =>
    LandingChart.costs (H := (q.ask i).Y) (j := (q.ask i).mark)
      (W := (q.ask i).active) (V := (q.ask i).idle) (L := Unit))
  have notes := Filter.eventually_all.mpr (fun i : q.Slot =>
    LandingChart.selected_at (H := (q.ask i).Y) (j := (q.ask i).mark)
      (W := (q.ask i).active) (V := (q.ask i).idle) (L := Unit)
      ((q.ask i).selected.cost + (q.ask i).selected.cost))
  eventually M =>
  intro _ _ _ S u measured Ctr pk L b p A t l β w h a d o limited depth
  have := o.giant
  have := o.giant'
  apply ‡f.selected_landed
  intro i
  have le := Nat.add_le_add (b i).bound (b i).bound
  obtain ⟨cast, bound⟩ := ‡costs i (b i).lift ((t i).single l) () le
  exact ⟨cast, bound, ‡notes i (b i).lift ((t i).single l) () h o limited depth le w⟩

end SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree.Ordinary.Requests
