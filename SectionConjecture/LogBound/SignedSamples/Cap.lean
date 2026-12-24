import SectionConjecture.LogBound.PriceBounds.Pointwise

/-!
# A finite upper list independent of the future receiver tuple

Lemma 22.4, (23.3) and Supplement 5, Proposition 44. Use the pinned
single-row estimate before averaging and before selecting units.
-/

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

variable {k G D T C : ℝ} {hk : 2 ≤ k} {b j : ℕ}
  {v : Suite hk b j} {B : Band} {a s : ℝ} {t : v.J} {W : v.J → ℝ}

/-- Positive receiver entries for the arc, before choosing
*any* unit tuple. Each finite target is enlarged separately
by the same error in signal units. -/
def cap (v : Suite hk b j) (r : Roof qbar Set.univ) (q : ℝ) (i : Fin v.n) :=
  (v.T i).target r.bench v.ι v.e (tick b) v.S + q * signal k j

/-- The error of the whole positive mean fits one pointwise
charge. There is no multiplication by the number of terms. -/
theorem cap_le (v : Suite hk b j) (r : Roof qbar Set.univ) {q : ℝ} (hq : 0 ≤ q) :
    max (score (signal k j) (cap v r q) - v.target r) 0 ≤ q :=
  RowMean.upper (units hk b j).R_pos v.pos hq (fun _ => le_rfl)

variable [HasFullValueGroup] [CompleteSpace SpreadDescent] {p : Nat.Primes}

/-- Equation (23.3) before averaging. The same predetermined
upper list bounds *every* subsequent specialization, with
possible poles accounted for in the arc coordinate. -/
theorem specialized_le (r : Roof qbar Set.univ) (box : DenseValueField)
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
    {x : v.J → SpreadDescent} (hx : Inside v.e v.s.m W x)
    {w : v.C i → ℂ} (hc : (v.T i).Scored (.frost box) (k ^ a * tick b)
      (k ^ a * (signal k j / k)) w) :
    (v.T i).vol (.frozen box L (z.1.comp v.ι) x) w (L.up z.2) ≤ cap v r q i := by
  have hw₀ := weight hk ha
  have hq₀ := step hk h.factor ha
  have h₀ := v.bounded i
  have hsl : ∀ u, k ^ a * v.s.h p (z.1.comp v.ι) u ≤ tolerance B k a s G * v.S u := by
    intro u
    apply slope hk h.factor ha (h₀.depth u)
    by_cases he : u = t
    · exact Or.inl (he.symm ▸ ht)
    · exact Or.inr ⟨_, _, hg u he, le_add_of_nonneg_left (by positivity)⟩
  have hdep := hd.margin h₀.depth hw₀ hq₀ hs hsl
  have hs' := receiver hk ha h hf hb (pole h hd hw hm)
  have he := hd.total h₀.depth hw₀ hq₀ h₀.one h₀.pit hs'
  have hv := ScoreVariables.special v.ι h₀ r p box L _ (zero_lt_one.trans_le hw₀) z hz W
    _ hdep x hx _ _ hc
  refine hv.trans ?_
  have hprice := he.trans (mul_le_mul_of_nonneg_right hq (units hk b j).R_pos.le)
  simpa only [cap, units, add_assoc] using
    add_le_add_right hprice ((v.T i).target r.bench v.ι v.e (tick b) v.S)

end
end SectionConjecture.LogBound.SignedSamples
