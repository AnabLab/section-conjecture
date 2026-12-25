import SectionConjecture.LogBound.MarkedPivots.Frames
import SectionConjecture.LogBound.RowTests.Minor

/-!
# Ordinary minors at the common centre

Section 17.3 (`sec:ordinary6`) and Lemma 17.1 (`lem:table`).
The test uses the algebraic point coordinates and the polynomial
rows through order R. The bounded lift is computed in the ordinary
Taylor coordinates before the logarithmic change and the ramp.
-/

namespace SectionConjecture.LogBound.JointPlan.Centres

noncomputable section

open Filter JetHeight MarkedPivots
open OAI.NumberTheory.Transcendence

variable {K σ ι : Type} [Field K]

/-- The arithmetic test on a common centre at scale k. The same
embedding reads the coordinates, Taylor entries and all their minors. -/
def OrdinaryAt (B : Scales.Band) (k : ℝ) (R : ℕ)
    (x : σ → K) (f : ι → MvPolynomial σ K) (e : K →+* ℂ) : Prop :=
  MarkedPivots.Read x f e R (k ^ (B.α + 10 * B.upper))

variable {B : Scales.Band} {k : ℝ} {R : ℕ}
  {x : σ → K} {f : ι → MvPolynomial σ K} {e : K →+* ℂ}

/-- The algebraic chart coordinates and their reciprocals are
bounded at the selected embedding. The chart supplies nonvanishing. -/
theorem OrdinaryAt.coordinates (h : OrdinaryAt B k R x f e) (j : σ) (hj : x j ≠ 0) :
    ‖e (x j)‖ ≤ Real.exp (k ^ (B.α + 10 * B.upper)) ∧
      ‖(e (x j))⁻¹‖ ≤ Real.exp (k ^ (B.α + 10 * B.upper)) := by
  have hn := norm_pos_iff.mpr ((map_ne_zero e).mpr hj)
  have hl := (Real.lt_log_iff_exp_lt hn).mp (abs_lt.mp (h.centre j)).1
  refine ⟨norm_upper (h.centre j), ?_⟩
  rw [norm_inv, ← inv_inv (Real.exp (k ^ (B.α + 10 * B.upper))), ← Real.exp_neg]
  exact (inv_le_inv₀ hn (Real.exp_pos _)).mpr hl.le

/-- The ordinary Taylor matrix at the actual embedding inherits
the entry and minor bounds at every active order. -/
theorem OrdinaryAt.small (h : OrdinaryAt B k R x f e) (a : Fin R) :
    MarkedPivots.Small (matrix (a.val + 1) e (e ∘ x) f) (k ^ (B.α + 10 * B.upper)) :=
  MarkedPivots.small h.logs a

/-- At each active order a nonzero ordinary minor has the
Cramer inverse bound, including the cofactor contribution. -/
theorem OrdinaryAt.minor_inverse (h : OrdinaryAt B k R x f e) (a : Fin R)
    (j : Minor ι (Column σ (a.val + 1)))
    (hj : determinants (matrix (a.val + 1) e (e ∘ x) f) j ≠ 0)
    (r s : Fin j.1.val) :
    ‖((matrix (a.val + 1) e (e ∘ x) f).submatrix j.2.1 j.2.2)⁻¹ r s‖ ≤
      Real.exp (2 * k ^ (B.α + 10 * B.upper)) :=
  (h.small a).inv j hj r s

/-- The image on which the ordinary inverse is defined is the
span of the actual Taylor images in displacement coordinates. -/
theorem ordinary_range [Fintype σ] [Fintype ι] (d : ℕ) [Fintype (Column σ d)] :
    LinearMap.range (matrix d e (e ∘ x) f).transpose.mulVecLin =
      (Equations.Jet.images d e x f).map (coordinates (d := d)).toLinearMap := by
  rw [Matrix.range_mulVecLin, Matrix.col_transpose, Equations.Jet.images, Submodule.map_span,
    ← Set.range_comp]
  congr 2
  funext j
  simpa only [Algebra.algebraMap_self, RingHom.comp_id, Function.comp_apply,
    LinearEquiv.coe_coe] using JetHeight.row (d := d) e (e ∘ x) f j

/-- At a retained embedding the maximal algebraic minor gives
a right inverse onto the ordinary image at this scale. -/
theorem OrdinaryAt.inverse [Finite σ] [Finite ι] (h : OrdinaryAt B k R x f e)
    (j : Fin R) : MarkedPivots.RightInverse (matrix (j.val + 1) e (e ∘ x) f)
      (Nat.card (Column σ (j.val + 1)) * (Nat.card ι : ℝ) ^ 2 *
        Real.exp (2 * k ^ (B.α + 10 * B.upper))) := by
  obtain ⟨P, _⟩ := JetHeight.pivot (k := K) (j.val + 1) x f
  exact MarkedPivots.Read.inverse h j P le_rfl

/-- Uniform subexponential inverse bounds onto the images of
the ordinary jet equations at retained complex embeddings. The scale
threshold precedes the choice of centre, equations, embedding and
receiver and grid exponents. -/
theorem ordinary_inverses [Finite σ] [Finite ι] (B : Scales.Band) (R : ℕ)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ k : ℝ in atTop, ∀ a s, B.admits a s →
      ∀ (x : σ → K) (f : ι → MvPolynomial σ K) (e : K →+* ℂ),
        OrdinaryAt B k R x f e → ∀ j : Fin R,
          MarkedPivots.RightInverse (matrix (j.val + 1) e (e ∘ x) f) (Real.exp (ε * k ^ s)) := by
  filter_upwards [MarkedPivots.frames (k := K) σ ι R B hε] with k hk
  intro a s hs x f e he j
  obtain ⟨P, _⟩ := JetHeight.pivot (k := K) (j.val + 1) x f
  exact hk a s hs x f e he j P

section

open MeasureTheory PeriodBounds PeriodBounds.ExactCosts Arith VolumeComparison
open scoped EmbeddingLaw

attribute [local instance] PriceRows.Minors.field PriceRows.Minors.number PriceRows.Minors.finite

/-- Failure of the arithmetic test has small mass in its fixed
joint number field before conditioning on the working event. -/
theorem ordinary_bad_mass [CharZero K] [Algebra.IsAlgebraic ℚ K] [Finite σ] [Finite ι]
    (incl : K →+* qbar) {u P : ℝ} {cost : RowCost.Input B k u}
    (hk : 1 ≤ k) (hρ : cost.ρ ≤ 1) (hP : 0 ≤ P)
    (hh : let t := MarkedPivots.test x f incl R
      ∑ j, height (t.val j) ≤ P * k ^ (B.τ₁ / 2) * cost.H) :
    let t := MarkedPivots.test x f incl R
    (sky t.K none).real (RowTests.ordinary t.val (k ^ (B.α + 10 * B.upper)))ᶜ ≤
      2 * P * k ^ (-9 * B.upper) := by
  let t := MarkedPivots.test x f incl R
  let bad := (RowTests.ordinary t.val (k ^ (B.α + 10 * B.upper)))ᶜ
  change (sky t.K none).real bad ≤ _
  have hm := (Set.toFinite bad).measurableSet
  have hb := (RowTests.minors t.val hk hρ hP hh).mean
  change (∫ z, bad.indicator (fun _ => (1 : ℝ)) z ∂sky t.K none) ≤ _ at hb
  rwa [integral_indicator hm, setIntegral_const, smul_eq_mul, mul_one] at hb

/-- Retention by the arithmetic test on the joint field reads
this same centre and polynomial list in the receiving embedding. -/
theorem OrdinaryAt.of_retained [CharZero K] [Algebra.IsAlgebraic ℚ K] [Finite σ] [Finite ι]
    (incl : K →+* qbar) (w : qbar →+* ℂ)
    (h : let t := MarkedPivots.test x f incl R
      w.comp t.ι ∈ RowTests.ordinary t.val (k ^ (B.α + 10 * B.upper))) :
    OrdinaryAt B k R x f (w.comp incl) :=
  MarkedPivots.success x f incl w h

end
end
end SectionConjecture.LogBound.JointPlan.Centres
