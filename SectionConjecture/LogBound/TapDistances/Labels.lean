import SectionConjecture.LogBound.TapCharts.Extra
import SectionConjecture.LogBound.TapTemplates.Ports
import SectionConjecture.LogBound.TapCoordinates.Schedule

/-!
# The tests of a tapped presentation

Sections 16 and 20. Keep the Taylor modes in the label at zero.
For higher levels each replica records a quotient of its
character. The assertion also holds for coincident sites.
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

open TapTemplates

open RaySizes JointFlags TapCoordinates

variable [HasFullValueGroup] {ι : Type} {X : Reg ι}
    {A : Type} [AddCommGroup A] [Finite A] {cap : ℕ} {J : ι → Type}
    [∀ i, Fintype (J i)]

omit [HasFullValueGroup] in
/-- Read the actual label in the probe matrix, before applying any gate. -/
theorem labels {D Z I : Type} [Fintype D] [Nonempty D] [Fintype Z] [Nonempty Z]
    [Fintype I] (m u z : ℝ) (t : Sites A cap) (read : D → Labels A I) :
    Reads (Taps.gen ((flag read t 0 (fun j => (m + j.val * u) * z)).label Z))
      (TapCharts.test m u z t (fun x => read x.1)) := by
  refine ⟨fun x => (x, (flag read t 0 (fun j => (m + j.val * u) * z)).label Z x), rfl, ?_⟩
  intro a x y
  change ((a = 0 → x = y) ∧ (a = 0 → x.1 = y.1) ∧
    ∀ i : Fin (cap+1), a = (m + i.val * u) * z →
      (fun j => Quotient.mk (t i) (read x.1 j)) = (fun j => Quotient.mk (t i) (read y.1 j))) ↔ _
  constructor
  · rintro ⟨h, _, q⟩
    exact ⟨h, fun i e j => Quotient.exact (congrFun (q i e) j)⟩
  · rintro ⟨h,q⟩
    exact ⟨h, fun e => congrArg Prod.fst (h e), fun i e => funext fun j =>
      Quotient.sound (q i e j)⟩

/-- The full family including its otherwise unused Taylor register. -/
theorem represents (W : ValuedEnvironment ι) (Z : Reg ι) (m u : ℝ)
    (z : ι → ℝ) (hz : ∀ i, |z i| ≤ W.eps i)
    (read : ∀ i, X i → Labels A (J i)) (t : Sites A cap) :
    TapTemplates.Represents ((family W m u z hz read t).tapped Z)
      (fun i => TapCharts.test m u (z i) t (fun x => read i x.1)) :=
  fun i => ⟨_, rfl, labels m u (z i) t (read i)⟩

end
end SectionConjecture.LogBound.TapDistances
