import SectionConjecture.LogBound.RowMean.Event
import SectionConjecture.LogBound.RowMean.Depth
import OAI.NumberTheory.Transcendence.VolumeComparison.ScoreVariables.Height

/-!
# Positive part of the receiver error on the arc

Equation (23.3) (`eq:rp5`), [S] lines 6485–6550 and addendum
`prop:234`. At p this is a pointwise upper estimate, including
specializations at which some of the error coordinates vanish.
-/

namespace SectionConjecture.LogBound.RowMean

noncomputable section

open OAI.NumberTheory.Transcendence
open VolumeComparison MeasureTheory
open Filter Topology
open SectionConjecture.LogBound.Volume

open Schanuel.ThermalPrice PeriodBounds PeriodBounds.ExactCosts Arith
open VolumeComparison.Puiseux
open scoped EmbeddingLaw

open Schanuel.Presentation
open scoped OAI.Analysis.Harmonic

open PadicSchanuel.LocalWeights
attribute [local instance] primes_fact

variable {J K F : Type} [Fintype J] [Field K] [NumberField K]
  {e : J → ℕ+} {s : GrowthBudget K e} {d : Level} {N Z : ℝ} {S : J → ℝ}
  [Field F] [CharZero F] [Algebra.IsAlgebraic ℚ F] {V : Set RPlace}
  (i : K →+* F) (r : Roof F V)
  {n : ℕ} {M : Fin n → PortLayout} {Y : Fin n → Finset ℝ} {Q C : Fin n → Type}
  [∀ j, Fintype (Q j)] [∀ j, Fintype (C j)] [∀ j, Nonempty (C j)]
  (T : ∀ j, VolumeComparison.Test (M j) (Y j) (Q j) (C j) J K)

variable [HasFullValueGroup] [CompleteSpace SpreadDescent]
  {p : Nat.Primes} {t : J} {A q : ℝ} {W : J → ℝ}

/-- The specialized positive volume is controlled before
specifying any error variables. Norm equality is needed on the
coordinates with poles only. No measurability or conditioning
factor is required. The same target occurs in the complex mean. -/
theorem arc (hn : 0 < n) (hr : ∀ j, (T j).TestBound d N S s)
    (box : DenseValueField) (L : LocalPriceExtension p.val)
    (ha : 1 ≤ A) (hq : A / d.k ≤ q) (hs : 2 * q < 1)
    (z : Slip F p (A * d.lam)) (hz : PriceBounds r.bench p z.1 z.2)
    (hd : ArcDepth d S W t A)
    (hg : ∀ j, A * s.h p (z.1.comp i) j ≤ q * S j)
    (ho : A * d.lam * (s.b p (z.1.comp i) + surplus s S W t A) ≤ d.R * q)
    {x : Fin n → J → SpreadDescent} (hx : ∀ j, Inside e s.m W (x j))
    {w : ∀ j, C j → ℂ}
    (hw : ∀ j, (T j).Scored (.frost box) (A * d.lam) (A * (d.R / d.k)) (w j)) :
    max (score d.R (fun j => (T j).vol (.frozen box L (z.1.comp i) (x j))
      (w j) (L.up z.2)) - score d.R (fun j => (T j).target r.bench i e d.lam S)) 0 ≤
      factor N * q := by
  have ha' := zero_lt_one.trans_le ha
  have hq' := (div_pos ha' d.k_pos).trans_le hq
  have hb := hr ⟨0, hn⟩
  have hm := hd.margin hb.depth ha hq hs hg
  have ht := hd.total hb.depth ha hq hb.one hb.pit ho
  have hN := zero_lt_one.trans_le hb.one
  refine upper d.R_pos hn (by unfold factor; have := invoice_pos N; positivity) ?_
  intro j
  have hv := ScoreVariables.special i (hr j) r p box L A ha' z hz W (2 * q) hm
    (x j) (hx j) _ _ (hw j)
  refine hv.trans ?_
  simpa only [add_assoc] using add_le_add_right ht ((T j).target r.bench i e d.lam S)


end
end SectionConjecture.LogBound.RowMean
