import SectionConjecture.LogBound.FullRows.ReadingGates
import SectionConjecture.LogBound.ReceiverRows.Actual
import SectionConjecture.LogBound.SignedSamples.Cap

/-!
# The cap on the positive receiver row at the chosen tuple

Equation (23.3) and Addendum, Proposition 44. Embed the tuple with its
units in the field of the local price. The unit powers do not change even
the exceptional radius at which a pole may occur.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.SignedSamples

noncomputable section

open Filter Topology OAI.NumberTheory.Transcendence
open VolumeComparison VolumeComparison.Puiseux
open Schanuel.ThermalPrice PeriodBounds PeriodBounds.ExactCosts Arith
open PadicSchanuel.LocalWeights Schanuel.Presentation
open scoped EmbeddingLaw OAI.Analysis.Harmonic
open PriceRows RowMean Scales Volume PriceBounds

attribute [local instance] primes_fact Suite.field Suite.number Suite.finite
  Suite.rows Suite.cols Suite.inhabited

variable {k G D T C : ℝ} {hk : 2 ≤ k} {b j N : ℕ}
  {v : Suite hk b j} {B : Band} {a s : ℝ} {t : v.J} {W : v.J → ℝ}
  [HasFullValueGroup] [CompleteSpace SpreadDescent] {p : Nat.Primes}

/-- Specialize a single mark in the positive suite. Its row is evaluated at
the actual units of the entire receiver list, on the slots of this mark.
The score bound of the compiled window is exact. -/
theorem receiver_le_cap (r : Roof qbar Set.univ) (box : DenseValueField)
    (L : LocalPriceExtension p.val) (ha : B.admits a s)
    (h : Orders k b j D T G) (hf : tick b * C ≤ k⁻¹ * signal k j)
    (hs : 2 * tolerance B k a s G < 1)
    (z : Slip qbar p (k ^ a * tick b)) (hz : PeriodBounds.ExactCosts.PriceBounds r.bench p z.1 z.2)
    (hd : ArcDepth (units hk b j) v.S W t (k ^ a))
    (hw : W t - v.S t / k ^ a ≤ G)
    (hm : (v.s.m t : ℝ) / (v.e t : ℕ) ≤ k * T)
    (ht : v.s.h p (z.1.comp v.ι) t = 0)
    (hg : ∀ i, i ≠ t →
      Axis G (ordinary B k) (k ^ s) (v.s.h p (z.1.comp v.ι) i) (v.S i))
    (hb : v.s.b p (z.1.comp v.ι) ≤ C + G * (D * ordinary B k + Real.log (2 * D)))
    {q : ℝ} (hq : RowMean.factor v.N * tolerance B k a s G ≤ q) (i : Fin v.n)
    [Nonempty (v.Q i)] (y : v.Y i) (x : v.J → ℂ_[p.val]) (hx : ∀ l, ‖x l‖ = rad v.e W l)
    (wind : v.J → ℕ) (slot : v.J → Fin N) (u : UnitGrid.Torus p.val N)
    (w : v.C i → ℂ_[p.val]) (hn : ∀ c, w c ≠ 0)
    (hc : (v.T i).Scored (.frost box) (k ^ a * tick b) 0 (L.ι ∘ w)) :
    (ReceiverRows.row (v.T i) y (z.1.comp v.ι) w x wind slot hn z.2).limit u ≤ cap v r q i := by
  have hk₀ : 0 < k := lt_of_lt_of_le (by norm_num) hk
  have hR : 0 < signal k j := (units hk b j).R_pos
  rw [← ReceiverRows.vol_actual _ _ _ _ _ _ _ _ _ box L u]
  refine specialized_le r box L ha h hf hs z hz hd hw hm ht hg hb hq i ?_
    ⟨hc.nonzero, fun c => (hc.bound c).trans (by positivity)⟩
  apply FullRows.inside_of_eq_rad
  intro l
  rw [norm_glaze, FullRows.norm_swirl, hx]

end
end SectionConjecture.LogBound.SignedSamples
