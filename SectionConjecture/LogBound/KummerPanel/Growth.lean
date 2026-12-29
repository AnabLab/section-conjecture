import SectionConjecture.LogBound.KummerPanel.Panel
import OAI.AlgebraicGeometry.ZilberPink.Coefficients.ModerateGrowth
import OAI.NumberTheory.Transcendence.Geo.SA.Arithmetic
import OAI.NumberTheory.Transcendence.Geo.SA.TopologyStep
import OAI.NumberTheory.Transcendence.Geo.SA.Quantifier
import OAI.NumberTheory.Transcendence.Eff.QE

/-!
# Moderate growth of a Kummer period matrix

For a continuous logarithm on a semialgebraic family of marks, the imaginary part
is bounded. On each connected piece above a slit plane the logarithm differs from
the principal branch by a single period. For the real part it suffices to control
the values of the unit and its inverse.
-/

set_option autoImplicit false

noncomputable section

namespace SectionConjecture.LogBound.KummerPanel

open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems Geo
open OAI.AlgebraicGeometry.ZilberPink Coefficients
open Real Matrix

private lemma im_on_slit {T : Type} [TopologicalSpace T] [PreconnectedSpace T]
    {w : T → ℂ} (hw : Continuous w) (hs : ∀ t, Complex.exp (w t) ∈ Complex.slitPlane)
    (t₀ : T) : ∃ K : ℝ, ∀ t, |(w t).im| ≤ K := by
  let d (t : T) := w t - Complex.log (Complex.exp (w t))
  have hd : Continuous d := hw.sub (hw.cexp.clog hs)
  have h (t : T) : Complex.exp (d t) = 1 := by
    unfold d
    rw [Complex.exp_sub, Complex.exp_log (Complex.exp_ne_zero _),
      div_self (Complex.exp_ne_zero _)]
  have hd' := Complex.isCoveringMap_exp.const_of_comp hd
    (fun a b => Subtype.ext ((h a).trans (h b).symm))
  refine ⟨|(d t₀).im| + π, fun t => ?_⟩
  have he : w t = d t₀ + Complex.log (Complex.exp (w t)) :=
    sub_eq_iff_eq_add.mp (hd' t t₀)
  conv_lhs => rw [he, Complex.add_im, Complex.log_im]
  exact (abs_add_le _ _).trans (add_le_add le_rfl (Complex.abs_arg_le_pi _))

variable {X : Type} [SACoord X] [TopologicalSpace X] [SASpace Set.univ X]

private lemma im_on_piece {p : X → Prop} (s : SA Set.univ p)
    {w : X → ℂ} (hw : Continuous w)
    (hs : ∀ t, p t → Complex.exp (w t) ∈ Complex.slitPlane) :
    ∃ K : ℝ, ∀ t, p t → |(w t).im| ≤ K := by
  have : SA.QE := @Effective.DNF.assemblyStepQE Effective.EffQE.assemblyStep
  have := SATopology.assemblyStep
  have := SASpace.subtype s
  obtain ⟨n, U, c⟩ := SATopology.exists_good_cover Set.univ (Subtype p)
  have h (i : Fin n) : ∃ K : ℝ, ∀ t : U i, |(w t.val.val).im| ≤ K := by
    by_cases a : (U i).Nonempty
    · have := (c.contractible i a).space
      exact im_on_slit (hw.comp (continuous_subtype_val.comp continuous_subtype_val))
        (fun t => hs _ t.val.property) ⟨a.choose, a.choose_spec⟩
    · exact ⟨0, fun t => (a ⟨_, t.property⟩).elim⟩
  choose K hK using h
  obtain ⟨B, hB⟩ := (Set.finite_range K).bddAbove
  refine ⟨B, fun t ht => ?_⟩
  obtain ⟨i, hi⟩ := c.cover ⟨t, ht⟩
  exact (hK i ⟨_, hi⟩).trans (hB (Set.mem_range_self i))

/-- A continuous logarithm of a semialgebraic map has bounded imaginary part,
even when the parameter space is disconnected. -/
lemma bounded_im {w : X → ℂ} (hw : Continuous w)
    (sa : SA Set.univ (fun t => Complex.exp (w t))) :
    ∃ K : ℝ, ∀ t, |(w t).im| ≤ K := by
  have s : SA Set.univ (fun t => Complex.exp (w t) ∈ Complex.slitPlane) := by
    simp only [Complex.mem_slitPlane_iff]
    exact (SA.const_univ.lt sa.re).or (sa.im.eq SA.const_univ).not
  obtain ⟨A, ha⟩ := im_on_piece s hw (fun _ h => h)
  obtain ⟨B, hb⟩ := im_on_piece s.not (w := fun t => w t + π * Complex.I)
    (hw.add continuous_const)
    (fun t ht => by
      simp only [Complex.exp_add, Complex.exp_pi_mul_I, mul_neg_one]
      exact (Complex.mem_slitPlane_or_neg_mem_slitPlane (Complex.exp_ne_zero _)).resolve_left ht)
  refine ⟨max A (B + π), fun t => ?_⟩
  by_cases ht : Complex.exp (w t) ∈ Complex.slitPlane
  · exact (ha t ht).trans (le_max_left _ _)
  · have ht' := hb t ht
    simp only [Complex.add_im, Complex.mul_I_im, Complex.ofReal_re] at ht'
    apply le_max_of_le_right
    rw [abs_le] at ht' ⊢
    constructor <;> linarith [Real.pi_pos]

variable {H : Hall} {y : H.Aˣ} {z : C(H.Mark, ℂ)}
  (hz : ∀ s, Complex.exp (z s) = H.eval s y)
include hz

/-- Polynomial growth of the chosen logarithm in every allowed family of marks. -/
lemma log_bound (x : X → H.Mark) (hx : Continuous x) (sa : SemialgebraicMark x)
    (g : Growth X) (hg : g.marks x) : g.Bound (fun t => z (x t)) := by
  obtain ⟨K, hK⟩ := bounded_im (w := fun t => z (x t)) (z.continuous.comp hx)
    (by simp only [hz]; exact sa y)
  have hb (a : H.A) : g.Bound (fun t => ‖H.eval (x t) a‖) := by
    obtain ⟨j, hj⟩ := hg a
    exact ⟨j, fun t => by simpa using hj t⟩
  obtain ⟨j, hj⟩ := ((hb y).add (hb (↑y⁻¹))).add (Growth.const K)
  refine ⟨j, fun t => (Complex.norm_le_abs_re_add_abs_im _).trans ?_⟩
  apply le_trans _ (hj t)
  apply le_trans _ (Real.le_norm_self _)
  refine add_le_add ?_ (hK t)
  rw [map_units_inv, ← hz, norm_inv, Complex.norm_exp, ← Real.exp_neg]
  rw [abs_le]
  constructor <;> linarith [Real.add_one_le_exp (z (x t)).re,
    Real.add_one_le_exp (-(z (x t)).re), Real.exp_pos (z (x t)).re,
    Real.exp_pos (-(z (x t)).re)]

/-- The period matrix and its inverse have moderate growth for any fixed
nonzero loop period, in particular after rescaling the Betti loop. -/
theorem moderate_lower (a : ℂˣ) :
    Moderate (H := H) (fun s => lowerUnit a (z s)) := by
  intro X _ _ _ x hx sa g hg
  have h := log_bound hz x hx sa g hg
  constructor
  · intro i j
    fin_cases i <;> fin_cases j
    · exact Growth.const (a : ℂ)
    · exact Growth.const (0 : ℂ)
    · exact h
    · exact Growth.const (1 : ℂ)
  · intro i j
    fin_cases i <;> fin_cases j
    · exact Growth.const (↑a⁻¹ : ℂ)
    · exact Growth.const (0 : ℂ)
    · exact (Growth.const (-(↑a⁻¹ : ℂ))).mul h
    · exact Growth.const (1 : ℂ)

/-- Both directions of the unscaled Kummer comparison have moderate growth. -/
theorem moderate : Moderate (H := H) (kummerPanel hz).P :=
  moderate_lower hz tatePeriodUnit

end SectionConjecture.LogBound.KummerPanel
