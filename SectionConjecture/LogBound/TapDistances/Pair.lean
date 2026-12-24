import SectionConjecture.LogBound.TapDistances.Labels
import SectionConjecture.LogBound.TapDistances.Fibres
import SectionConjecture.LogBound.TapPrices.Realize

/-!
# Distances for the presentations at one receiving place

Sections 16 and 21. Use the same presentation for a prescribed
family of partitions in every chart. Both component memberships
are proved along with the distance formula.
-/

namespace SectionConjecture.LogBound.TapDistances

noncomputable section
open Matrix
open OAI.NumberTheory.Transcendence
open Tensor Schanuel Schanuel.Presentation
open PadicSchanuel.LocalWeights PadicSchanuel.LocalWeights.UltrametricAbsoluteValue
open PadicSchanuel.LatticeGeometry Schanuel.ShiftedLattice
open OAI.Analysis Filter
open scoped Classical ValuedScan
open ValuedCenter

open PeriodBounds Schanuel.Circuit FlagTests TapTemplates
open scoped Topology

open RaySizes JointFlags TapCoordinates TapPrices

variable [HasFullValueGroup] {ι : Type} {X : Reg ι}
    {A : Type} [AddCommGroup A] [Finite A] {cap : ℕ} {J : ι → Type}
    [∀ i, Fintype (J i)]

variable [OperatorBounds] {b : ChargeScale ι} {k : DenseValueField}
    (s : ι → Side) (p : ∀ i, NonarchimedeanPrice ℂ (b.t i))
    (Z : Reg ι) (read : ∀ i, X i → JointFlags.Labels A (J i))



omit [OperatorBounds] in
/-- Size of the actual heat step, against the common scale bound. -/
theorem step (i : ι) : |b.step i| ≤ (b.envₚ s p).eps i :=
  (abs_of_pos (b.step_pos i)).le.trans (b.step_le i)

/-- Tap all partitions on the full unmarked register. -/
def presentation (m u : ℝ) (t : RaySizes.Sites A cap) :=
  (TapCoordinates.family (b.envₚ s p) m u b.step (step s p) read t).tapped Z

variable {m u v : ℝ}
    (l : Laced (PriceSystem.frost b k s p))
    (w : FlagTemplateLaws (PriceSystem.frost b k s p))
    (hm : 0 ≤ m) (hu : 0 ≤ u)
    (hr : Tendsto (fun i => b.step i ^ 2 * Fintype.card (J i)) b.U (𝓝 v))
    (hN : (b.frost k).fire.Allows (Nat.card A))
    (h : ∀ i, ∃ (B : Type) (f : X i ≃ JointFlags.Labels A (J i) × B),
      ∀ x, (f x).1 = read i x)

include l w hm hu hr hN h

/-- The raw distance of the actual points. The two profiles
can have entirely different heights on the two alphabets. -/
theorem pair {n : ℕ} (c : Flags.Chart A n) {a d : Flags.Profile}
    (ha : a.Fits n cap) (hd : d.Fits n cap) :
    Here (presentation s p Z read m u (slots c a cap)) ∧
    Here (presentation s p Z read m u (slots c d cap)) ∧
    dist (realize (presentation s p Z read m u (slots c a cap)))
      (realize (presentation s p Z read m u (slots c d cap))) ^ 2 =
      v * u ^ 2 / 2 * ∑ j ∈ Finset.range n, TapCharts.square c a d j := by
  obtain ⟨B, f, hf⟩ := fibres Z read h
  have hq := TapCharts.extra (X := (X.prod Z).safe (b.frost k))
    (B := B.safe (b.frost k)) c l w hm hu hr hN ha hd
    (fun i x => read i x.1) f hf
  exact measured s p hq
    (represents _ Z m u _ (step s p) read _) (represents _ Z m u _ (step s p) read _)

end
end SectionConjecture.LogBound.TapDistances
