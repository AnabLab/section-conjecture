import SectionConjecture.LogBound.TraceCharts.WindowBounds
import Mathlib.Analysis.Polynomial.CauchyBound

/-!
# Uniform bounds for the regular frame functions

Trmark 465–475. At fixed level, bound all sheets above all the smaller
line discs at once. The factor two in the radius keeps each inverse
hole function bounded on the entire disc. Then clear powers of the
line divisor and use the monic equation for each frame coefficient.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.TraceCharts

noncomputable section

open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems HodgeBounds Polynomial

variable {A G : Type} [CommRing A] [Group G] {D : PuncturedLineData A} {F : Torsor D.B G}

private theorem finite_bound {I : Type} [Finite I] (f : I → ℝ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ i, f i ≤ M := by
  obtain ⟨M, hM⟩ := (Set.finite_range f).bddAbove
  exact ⟨max 0 M, le_max_left _ _, fun i => le_max_of_le_right (hM (Set.mem_range_self i))⟩

private theorem finite_algebra_bound {R T : Type} [CommRing R] [CommRing T]
    [Algebra R T] [Module.Finite R T] (P : Set (T →+* ℂ))
    (h : ∀ a, ∃ M : ℝ, ∀ p ∈ P, ‖p (algebraMap R T a)‖ ≤ M) (a : T) :
    ∃ M : ℝ, ∀ p ∈ P, ‖p a‖ ≤ M := by
  obtain ⟨q, hm, hq⟩ := Algebra.IsIntegral.isIntegral (R := R) a
  choose b hb using fun i : Fin q.natDegree => h (q.coeff i.val)
  obtain ⟨B, hB, hle⟩ := finite_bound b
  refine ⟨B + 1, fun p hp => ?_⟩
  have hr : (q.map (p.comp (algebraMap R T))).IsRoot (p a) := by
    rw [IsRoot.def, eval_map, ← hom_eval₂, hq, map_zero]
  have hc := hr.norm_lt_cauchyBound (hm.map _).ne_zero
  rw [cauchyBound, (hm.map _).leadingCoeff, nnnorm_one, div_one, hm.natDegree_map] at hc
  have hs : (Finset.range q.natDegree).sup
      (fun i => ‖(q.map (p.comp (algebraMap R T))).coeff i‖₊) ≤ (⟨B, hB⟩ : NNReal) := by
    apply Finset.sup_le
    intro i hi
    rw [coeff_map]
    exact NNReal.coe_le_coe.mp ((hb ⟨i, Finset.mem_range.mp hi⟩ p hp).trans (hle _))
  exact NNReal.coe_le_coe.mpr (hc.le.trans (add_le_add_left hs _))

private theorem line_bound (P : Set (F →+* ℂ)) {W r : ℝ} (hr : 0 < r)
    (hb : ∀ a, ∃ M : ℝ, ∀ p ∈ P, ‖p (Jet.origin D F a)‖ ≤ M)
    (hw : ∀ p ∈ P, ‖p (Jet.coord D F)‖ ≤ W)
    (hi : ∀ p ∈ P, ∀ i ∈ D.holes, r ≤ ‖p (Jet.coord D F) - p (Jet.origin D F i)‖)
    (a : D.B) : ∃ M : ℝ, ∀ p ∈ P, ‖p (algebraMap D.B F a)‖ ≤ M := by
  obtain ⟨n, q, hq⟩ := IsLocalization.Away.surj D.divisor a
  choose b h using hb
  refine ⟨(∑ i ∈ Finset.range (q.natDegree + 1), b (q.coeff i) * W ^ i) /
    (r ^ D.holes.card) ^ n, fun p hp => ?_⟩
  let f := p.comp (algebraMap D.B F)
  let x := p.comp (Jet.origin D F)
  let w := p (Jet.coord D F)
  have ev (t : A[X]) : f (algebraMap A[X] D.B t) = eval₂ x w t := by
    have eq : eval₂ (algebraMap A D.B) D.w t =
        algebraMap A[X] D.B t := eval₂_algebraMap_X _ (IsScalarTower.toAlgHom ..)
    rw [← eq, hom_eval₂]
    rfl
  have hd : r ^ D.holes.card ≤ ‖f (algebraMap A[X] D.B D.divisor)‖ := by
    rw [ev, PuncturedLineData.divisor, eval₂_finsetProd, norm_prod]
    simpa only [Finset.prod_const, eval₂_sub, eval₂_X, eval₂_C] using
      (Finset.prod_le_prod₀ (s := D.holes) (f := fun _ => r)
        (g := fun i => ‖w - x i‖) (fun _ _ => hr.le) (hi p hp))
  apply (le_div_iff₀ (by positivity : 0 < (r ^ D.holes.card) ^ n)).mpr
  change ‖f a‖ * _ ≤ _
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hd n)
    (norm_nonneg _)).trans ?_
  rw [← norm_pow, ← norm_mul, ← map_pow, ← map_mul, hq, ev, eval₂_eq_sum_range]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [norm_mul, norm_pow]
  exact mul_le_mul (h _ p hp) (pow_le_pow_left₀ (norm_nonneg _) (hw p hp) _)
    (by positivity) ((norm_nonneg _).trans (h _ p hp))

private theorem list_bound (P : Set (F →+* ℂ))
    (hb : ∀ a, ∃ M : ℝ, ∀ p ∈ P, ‖p a‖ ≤ M)
    {I : Type} [Finite I] [Fintype G] (v : I → G → List (qbar × F)) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ p ∈ P, ∀ i g, ∀ c ∈ v i g, ‖p c.2‖ ≤ M := by
  choose b h using hb
  have (i : I) (g : G) : Finite {c // c ∈ v i g} := (v i g).finite_toSet.to_subtype
  obtain ⟨M, hM, hle⟩ := finite_bound
    (fun t : (i : I) × (g : G) × {c // c ∈ v i g} => b t.2.2.val.2)
  exact ⟨M, hM, fun p hp i g c hc => (h _ p hp).trans (hle ⟨i, g, c, hc⟩)⟩

/-- A single bound for both frames on every sheet above every smaller
disc. This is chosen before the representation on the label set. -/
theorem uniform_frames [Fintype G] (fr : Jet.Kit D F) (P : Set (F →+* ℂ)) {E : ℝ}
    (hE : 1 ≤ E)
    (hb : ∀ a, ∃ M : ℝ, ∀ p ∈ P, ‖p (Jet.origin D F a)‖ ≤ M)
    (hw : ∀ p ∈ P, ‖p (Jet.coord D F)‖ ≤ E)
    (hi : ∀ p ∈ P, ∀ i (h : i ∈ D.holes), ‖p (holeInv (F := F) i h)‖ ≤ E) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ p ∈ P, ∀ φ : F →+* ℂ,
      (∀ a, φ (Jet.origin D F a) = p (Jet.origin D F a)) →
      ‖φ (Jet.coord D F) - p (Jet.coord D F)‖ < (2 * E)⁻¹ →
      (∀ i g, ∀ c ∈ fr.F i g, ‖φ c.2‖ ≤ M) ∧
      (∀ i g, ∀ c ∈ fr.F' i g, ‖φ c.2‖ ≤ M) := by
  have hE' : 0 < E := by linarith
  let r := (2 * E)⁻¹
  have hr : 0 < r := by unfold r; positivity
  have hr' : r + r = E⁻¹ := by unfold r; field_simp; ring
  let V : Set (F →+* ℂ) := {φ | ∃ p ∈ P, (∀ a, φ (Jet.origin D F a) = p (Jet.origin D F a)) ∧
    ‖φ (Jet.coord D F) - p (Jet.coord D F)‖ < r}
  have hbase (a : A) : ∃ M : ℝ, ∀ φ ∈ V, ‖φ (Jet.origin D F a)‖ ≤ M := by
    obtain ⟨M, hM⟩ := hb a
    refine ⟨M, ?_⟩
    rintro φ ⟨p, hp, heq, -⟩
    rw [heq]
    exact hM p hp
  have hcoord : ∀ φ ∈ V, ‖φ (Jet.coord D F)‖ ≤ r + E := by
    rintro φ ⟨p, hp, -, hnear⟩
    exact (sub_le_iff_le_add.mp (norm_sub_norm_le _ _)).trans (add_le_add hnear.le (hw p hp))
  have hdist : ∀ φ ∈ V, ∀ i ∈ D.holes, r ≤ ‖φ (Jet.coord D F) - φ (Jet.origin D F i)‖ := by
    rintro φ ⟨p, hp, heq, hnear⟩ i hi'
    rw [heq]
    have hd := inv_le_dist_hole p hE' hi' (hi p hp i hi')
    have ht := dist_triangle (p (Jet.coord D F)) (φ (Jet.coord D F)) (p (Jet.origin D F i))
    simp only [dist_eq_norm] at ht
    rw [norm_sub_rev (p (Jet.coord D F)) (φ (Jet.coord D F))] at ht
    linarith
  have hrings := finite_algebra_bound V (line_bound V hr hbase hcoord hdist)
  obtain ⟨B, hB, h⟩ := list_bound V hrings fr.F
  obtain ⟨B', _, h'⟩ := list_bound V hrings fr.F'
  refine ⟨max B B', hB.trans (le_max_left _ _), fun p hp φ heq hnear => ?_⟩
  have hv : φ ∈ V := ⟨p, hp, heq, hnear⟩
  exact ⟨fun i g c hc => le_max_of_le_left (h φ hv i g c hc),
    fun i g c hc => le_max_of_le_right (h' φ hv i g c hc)⟩

open Schanuel.ThermalPrice VolumeComparison Groups FourierGates

/-- The same frame constant works for every pair of endpoints and
every representation on labels, in both directions and at every order. -/
theorem uniform_steps [Fintype G] [IsDomain A] (fr : Jet.Kit D F) (P : Set (F →+* ℂ)) {E : ℝ}
    (hE : 1 ≤ E)
    (hb : ∀ a, ∃ M : ℝ, ∀ p ∈ P, ‖p (Jet.origin D F a)‖ ≤ M)
    (hw : ∀ p ∈ P, ‖p (Jet.coord D F)‖ ≤ E)
    (hi : ∀ p ∈ P, ∀ i (h : i ∈ D.holes), ‖p (holeInv (F := F) i h)‖ ≤ E) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ (σ : qbar →+* ℂ) {U : Type} [Fintype U] [DecidableEq U]
        (ρ : G → Equiv.Perm U) (d m : ℕ), ∀ p ∈ P, ∀ q ∈ P,
      Op (Jet.step D F fr σ ρ p q true d m)
        (stepBound d m (max (frameWeight D F σ fr.F) (frameWeight D F σ fr.F')) M (2 * E)) := by
  obtain ⟨M, hM, h⟩ := uniform_frames fr P hE hb hw hi
  have he : E ≤ 2 * E := by linarith
  refine ⟨M, hM, fun σ U _ _ ρ d m p hp q hq => ?_⟩
  exact op_step_le fr σ ρ p q d m (hE.trans he) (le_max_left _ _) (le_max_right _ _) hM
    (fun i hi' => (hi p hp i hi').trans he) (fun i hi' => (hi q hq i hi').trans he)
    ((hw p hp).trans he) ((hw q hq).trans he)
    (fun φ heq hnear => (h p hp φ heq hnear).2)
    (fun φ heq hnear => (h q hq φ heq hnear).1)

end

end SectionConjecture.LogBound.TraceCharts
