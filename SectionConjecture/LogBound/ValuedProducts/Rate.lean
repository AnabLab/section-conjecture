import SectionConjecture.LogBound.ValuedProducts.Wires
import SectionConjecture.LogBound.ArchDecay.Product

/-!
# Exponential bounds at the chart temperature

Lemma 22.1 (`lem:compile5`), Addendum (W6). Transfer the
diagonal template estimate to the exact unshifted wire. This
keeps the charge step and the normalization of the local price
separate even on a cloud where the two scales differ.
-/

namespace SectionConjecture.LogBound.ValuedProducts

noncomputable section

open OAI.NumberTheory.Transcendence
open Tensor Schanuel Schanuel.Presentation
open PadicSchanuel.LocalWeights PadicSchanuel.LatticeGeometry Schanuel.ShiftedLattice
open OAI.Analysis Filter
open scoped Classical ValuedScan
open PeriodBounds Schanuel.Circuit FlagTests
open ValuedReading ValuedCenter

variable [OperatorBounds] [HasFullValueGroup] {ι : Type} {b : ChargeScale ι}
    {k : DenseValueField} (s : ι → Side) (p : ∀ i, NonarchimedeanPrice ℂ (b.t i))
    {X Y : Safe (b.frost k)}

local notation "C₀" => PriceSystem.frost b k s p
local notation "W₀" => b.envₚ s p

variable {d : ℝ}

/-- Use the same temperature-rate relation as at infinity.
The estimate is on the unshifted product of the compiled term. -/
theorem rate (w : FlagTemplateLaws C₀) (hx : X.Warm) (t : ℝ)
    (hd : 0 < d) (h : X.rate * t ^ 2 ≤ d ^ 2) :
    WireDecay.Rate (wire s p X t) d := by
  have ha := diagonal s p w hx t
  have ht : dist ((C₀).ghz X t t) ((C₀).ghz X 0 0) ≤ d := by
    apply le_of_sq_le_sq _ hd.le
    rw [w.dist_ghz_sq hx le_rfl le_rfl]
    linarith
  refine ⟨hd, Presents.plays s p ha, ?_, ?_⟩
  · rw [Presents.point s p ha]
    intro r hr
    change call (hallO C₀ X) ((C₀).ghz X t t) r ≤ _
    rw [← w.ghz_zero]
    exact (w.decay_ghz hx _ _ _ _ hr).trans
      (ArchDecay.widen hr dist_nonneg ((dist_comm ..).trans_le ht))
  · rw [Presents.point s p ha]
    intro r hr
    change call ((C₀).ghz X t t) (hallO C₀ X) r ≤ _
    rw [← w.ghz_zero]
    exact (w.decay_ghz hx _ _ _ _ hr).trans (ArchDecay.widen hr dist_nonneg ht)

end
end SectionConjecture.LogBound.ValuedProducts
