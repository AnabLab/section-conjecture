import SectionConjecture.LogBound.TapDistances.Pair
import SectionConjecture.LogBound.RaySizes.Apartments
import SectionConjecture.LogBound.RaySizes.Five

/-!
# A common apartment for the five actual rays

Sections 15–16. Place the centered presentation in the ambient
space by the specified isometry. The distance law holds for all
profiles used by a chart. Membership in the component is recorded
separately so that the same ray can be used for the change of marking.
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



variable {Y : Type} [MetricSpace Y]
    (place : ValuedOriginComponent (b.envₚ s p) (X.prod Z) ≃ᵢ Y)

/-- A single point function on the partitions at all sites. -/
def image (m u : ℝ) (t : RaySizes.Sites A cap) : Y :=
  place (realize (presentation s p Z read m u t))

variable {m u v : ℝ}
    (l : Laced (PriceSystem.frost b k s p))
    (w : FlagTemplateLaws (PriceSystem.frost b k s p))
    (hm : 0 ≤ m) (hu : 0 ≤ u)
    (hr : Tendsto (fun i => b.step i ^ 2 * Fintype.card (J i)) b.U (𝓝 v))
    (hN : (b.frost k).fire.Allows (Nat.card A))
    (h : ∀ i, ∃ (B : Type) (f : X i ≃ JointFlags.Labels A (J i) × B),
      ∀ x, (f x).1 = read i x)

include l w hm hu hr hN h

/-- No chart-dependent relabelling is applied to the result. -/
theorem apartment :
    Apartment (image (cap := cap) s p Z read place m u) (v * u ^ 2 / 2) := by
  intro n _ c a d ha hd
  rw [image, image, place.dist_eq]
  exact (pair s p Z read l w hm hu hr hN h c ha hd).2.2

/-- The inverse isometry sends an adapted ray back to the
centered, full tapped lattice, with no residual translation. -/
theorem reference {D : Flags.Chain A} {n : ℕ} {c : Flags.Chart A n} {a : Flags.Profile}
    (e : c.Reads D a) (ha : a.Fits n cap) :
    (place.symm (image s p Z read place m u (levels D cap))).val =
      center (presentation s p Z read m u (levels D cap)).lat := by
  rw [image, place.symm_apply_apply, ← RaySizes.same e]
  exact (pair s p Z read l w hm hu hr hN h c ha ha).1.realized

end
end SectionConjecture.LogBound.TapDistances
