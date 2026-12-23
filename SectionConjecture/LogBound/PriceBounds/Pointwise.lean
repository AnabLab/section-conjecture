import SectionConjecture.LogBound.PriceBounds.Receiver
import SectionConjecture.LogBound.RowMean.Arc

/-!
# The specialized weighted score at the receiver

§23.5, (23.3) and Supplement 5, Proposition 44. The lack of
slope in the arc argument keeps the constant independent of
its original depth, up to the explicit pole payment.
-/

namespace SectionConjecture.LogBound.PriceBounds

noncomputable section

open Filter Topology OAI.NumberTheory.Transcendence
open VolumeComparison VolumeComparison.Puiseux
open Schanuel.ThermalPrice PeriodBounds PeriodBounds.ExactCosts Arith
open PadicSchanuel.LocalWeights Schanuel.Presentation
open scoped EmbeddingLaw OAI.Analysis.Harmonic
open PriceRows RowMean Scales Volume

attribute [local instance] primes_fact Suite.field Suite.number Suite.finite
  Suite.rows Suite.cols Suite.inhabited

variable {k G D T C : ℝ} {hk : 2 ≤ k} {b j : ℕ}
  {v : Suite hk b j} {B : Band} {a s : ℝ} {t : v.J} {W : v.J → ℝ}

/-- The only additional pole payment is in the arc parameter.
The excess depth is bounded in the original units. The factor
k multiplying T is more than sufficient at a fixed list depth. -/
theorem pole (h : Orders k b j D T G) (hd : ArcDepth (units hk b j) v.S W t (k ^ a))
    (hw : W t - v.S t / k ^ a ≤ G)
    (hm : (v.s.m t : ℝ) / (v.e t : ℕ) ≤ k * T) :
    RowMean.surplus v.s v.S W t (k ^ a) ≤ G * ((1 + T) * k) := by
  have hg := h.factor
  have ht := h.degree
  have hd' := sub_nonneg.mpr hd.later
  have hn : 0 ≤ (v.s.m t : ℝ) := by exact_mod_cast (show 0 ≤ v.s.m t from v.s.m_nonneg t)
  rw [RowMean.surplus, div_mul_eq_mul_div, mul_div_assoc]
  refine (mul_le_mul hw hm (by positivity) (by positivity)).trans ?_
  exact mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)

variable [HasFullValueGroup] [CompleteSpace SpreadDescent] {p : Nat.Primes}

/-- The actual positive part is bounded by the exact quantity
registered on the constant channel of (23.3). The geometric
target is that of the same marked suite at infinity. -/
theorem specialized (r : Roof qbar Set.univ) (box : DenseValueField)
    (L : LocalPriceExtension p.val) (ha : B.admits a s)
    (h : Orders k b j D T G) (hf : tick b * C ≤ k⁻¹ * signal k j)
    (hs : 2 * tolerance B k a s G < 1)
    (z : Slip qbar p (k ^ a * tick b)) (hz : PriceBounds r.bench p z.1 z.2)
    (hd : ArcDepth (units hk b j) v.S W t (k ^ a))
    (hw : W t - v.S t / k ^ a ≤ G)
    (hm : (v.s.m t : ℝ) / (v.e t : ℕ) ≤ k * T)
    (ht : v.s.h p (z.1.comp v.ι) t = 0)
    (hg : ∀ i, i ≠ t →
      Axis G (ordinary B k) (k ^ s) (v.s.h p (z.1.comp v.ι) i) (v.S i))
    (hb : v.s.b p (z.1.comp v.ι) ≤ C + G * (D * ordinary B k + Real.log (2 * D)))
    {x : Fin v.n → v.J → SpreadDescent} (hx : ∀ i, Inside v.e v.s.m W (x i))
    {w : ∀ i, v.C i → ℂ}
    (hc : ∀ i, (v.T i).Scored (.frost box) (k ^ a * tick b)
      (k ^ a * (signal k j / k)) (w i)) :
    max (score (signal k j) (fun i => (v.T i).vol (.frozen box L (z.1.comp v.ι) (x i))
      (w i) (L.up z.2)) - v.target r) 0 ≤
      RowMean.factor v.N * tolerance B k a s G := by
  refine RowMean.arc v.ι r v.T v.pos v.bounded box L
    (weight hk ha) (step hk h.factor ha) hs z hz hd ?_
    (receiver hk ha h hf hb (pole h hd hw hm)) hx hc
  intro i
  apply slope hk h.factor ha ((v.bounded ⟨0, v.pos⟩).depth i)
  by_cases he : i = t
  · exact Or.inl (he.symm ▸ ht)
  · exact Or.inr ⟨_, _, hg i he, le_add_of_nonneg_left (by positivity)⟩

end
end SectionConjecture.LogBound.PriceBounds
