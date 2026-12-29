import Mathlib.Analysis.Polynomial.CauchyBound
import SectionConjecture.LogBound.PeriodBoxes.DivisorMetric

/-!
# Exponential bound on the whole finite cover

Trmark 443–448. Clear the poles of the coefficients of a monic
equation on the affine cut, and apply Cauchy's bound at every lift.
The bound holds for all complex points of the finite cover above the
trace domain, including all components of a disconnected cover.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.PeriodBoxes.Cut

noncomputable section

open SAV AlgebraicGeometry OAI.NumberTheory.Transcendence
open Vertical Trace TraceRows Polynomial

private theorem root_le {R S : Type} [CommRing R] [CommRing S] {f : R →+* S}
    {a : S} {P : R[X]} (hm : P.Monic) (he : P.eval₂ f a = 0) (φ : S →+* ℂ)
    {b : ℝ} (hb : 0 ≤ b) (hc : ∀ j < P.natDegree, ‖φ (f (P.coeff j))‖ ≤ b) :
    ‖φ a‖ ≤ b + 1 := by
  have hr : (P.map (φ.comp f)).IsRoot (φ a) := by
    rw [IsRoot.def, eval_map, ← hom_eval₂, he, map_zero]
  have h := hr.norm_lt_cauchyBound (hm.map _).ne_zero
  rw [cauchyBound, (hm.map _).leadingCoeff, nnnorm_one, div_one, hm.natDegree_map] at h
  let y : NNReal := ⟨b, hb⟩
  have hs : (Finset.range P.natDegree).sup (fun i => ‖(P.map (φ.comp f)).coeff i‖₊) ≤ y := by
    apply Finset.sup_le
    intro i hi
    rw [coeff_map]
    exact NNReal.coe_le_coe.mp (hc i (Finset.mem_range.mp hi))
  exact NNReal.coe_le_coe.mpr (h.le.trans (add_le_add_left hs _))

private theorem absorb {C L : ℝ} (hc : 0 ≤ C) (hl : 0 ≤ L) :
    Real.exp (C * (1 + L)) + 1 ≤ Real.exp ((C + 1) * (1 + L)) := by
  rw [add_mul, one_mul, Real.exp_add]
  have h₁ : 1 ≤ Real.exp (C * (1 + L)) := Real.one_le_exp (by positivity)
  have h₂ : 2 ≤ Real.exp (1 + L) := by linarith [Real.add_one_le_exp (1 + L)]
  nlinarith

variable {F : Type} [Field F] [Algebra F ℂ] {A : AbVar F} {g : ℕ}
  (q : Origin A g) {ι : Type*} [Fintype ι] (V : ι → Cut A)
  (hg : 0 < g) (i : ι)

/-- For any finite algebra on the affine cut, a single bound works
at every specialization of every sheet. -/
theorem algebra_le {S : Type} [CommRing S]
    {f : Γ((model A).alg.X, (V i).locus) →+* S} (hf : f.Finite) (a : S) :
    ∃ C > (0 : ℝ), ∀ (c : Coordinates A (2 * g)) (L : ℝ), 0 ≤ L →
      ∀ z ∈ ((divisors q V hg).sections c).region.domain L,
      ∀ φ : S →+* ℂ, (∀ t, φ (f t) = ((model A).exp (base F ℂ) (q.lie z)).val.eval
        ((model A).alg.X.rawOf (V i).locus t)) → ‖φ a‖ ≤ Real.exp (C * (1 + L)) := by
  obtain ⟨P, hm, he⟩ := hf.to_isIntegral a
  choose B hb h using fun j : Fin P.natDegree =>
    domain_le q V hg i le_rfl ((model A).alg.X.regOn_rawOf (V i).locus (P.coeff j.val))
  let D := ∑ j, B j
  have hD : 0 ≤ D := Finset.sum_nonneg fun j _ => (hb j).le
  refine ⟨D + 1, by positivity, fun c L hL z hz φ hφ => ?_⟩
  refine le_trans (root_le hm he φ (Real.exp_pos _).le ?_) (absorb hD hL)
  intro j hj
  rw [hφ]
  refine (h ⟨j, hj⟩ c L hL z hz).trans (Real.exp_le_exp.mpr ?_)
  exact mul_le_mul_of_nonneg_right
    (Finset.single_le_sum (f := B) (fun k _ => (hb k).le)
      (Finset.mem_univ (⟨j, hj⟩ : Fin P.natDegree)))
    (by positivity)

/-- The morphism only needs to be finite over the chosen affine
open. A global regular function on its preimage satisfies the bound
without a choice of any local inverse. -/
theorem upstairs {Y : Scheme.{0}} (π : Y ⟶ (model A).alg.X)
    (hπ : (π.app (V i).locus).hom.Finite)
    {w : Y.Raw} (hw : Y.RegOn (π ⁻¹ᵁ (V i).locus) w) :
    ∃ C > (0 : ℝ), ∀ (c : Coordinates A (2 * g)) (L : ℝ), 0 ≤ L →
      ∀ z ∈ ((divisors q V hg).sections c).region.domain L,
      ∀ y : Y.pt ℂ, π.pt y = ((model A).exp (base F ℂ) (q.lie z)).val →
        ‖y.eval w‖ ≤ Real.exp (C * (1 + L)) := by
  obtain ⟨C, hC, h⟩ := algebra_le q V hg i hπ hw.sectionOf
  refine ⟨C, hC, fun c L hL z hz y hy => ?_⟩
  have hx : (π.pt y).support ∈ (V i).locus := hy.symm ▸ inside q V hg c hz i
  have hv : y.support ∈ π ⁻¹ᵁ (V i).locus := hx
  let φ := y.evalOs.comp (Y.germOs (π ⁻¹ᵁ (V i).locus) y.support hv)
  have he : φ hw.sectionOf = y.eval w := by
    rw [RingHom.comp_apply, hw.germOs_sectionOf, y.eval_def]
  rw [← he]
  refine h c L hL z hz φ (fun t => ?_)
  rw [← hy, Scheme.pt.eval_def, Scheme.rawOf_apply _ _ hx, Scheme.pt.evalOs_pt]
  exact congrArg y.evalOs (π.mapOs_germOs _ y.support hx t).symm

/-- A finite family of covers, each finite on its own neighbourhood
of zero. Choose common cuts and one constant before the period
coordinates and the trace depth. In the globally finite case the
finiteness assumption follows from `Scheme.Hom.finite_app`. -/
theorem simultaneous (U : ι → (model A).alg.X.Opens)
    (hU : ∀ i, (0 : (model A).ratPt).val.support ∈ U i)
    {Y : ι → Scheme.{0}} (π : ∀ i, Y i ⟶ (model A).alg.X)
    (hπ : ∀ i W, IsAffineOpen W → W ≤ U i → ((π i).app W).hom.Finite)
    (w : ∀ i, (Y i).Raw) (hw : ∀ i, (Y i).RegOn (π i ⁻¹ᵁ U i) (w i)) :
    ∃ (V : ι → Cut A), (∀ i, (V i).locus ≤ U i) ∧
      ∃ C > (0 : ℝ), ∀ (c : Coordinates A (2 * g)) (L : ℝ), 0 ≤ L →
        ∀ z ∈ ((divisors q V hg).sections c).region.domain L,
        ∀ i (y : (Y i).pt ℂ), (π i).pt y = ((model A).exp (base F ℂ) (q.lie z)).val →
          ‖y.eval (w i)‖ ≤ Real.exp (C * (1 + L)) := by
  choose V hV using fun i => exists_le (hU i)
  choose B hb h using fun i => upstairs q V hg i (π i) (hπ i _ (V i).affine (hV i))
    (w := w i) (fun y hy => hw i y (hV i hy))
  have hs : 0 ≤ ∑ i, B i := Finset.sum_nonneg fun i _ => (hb i).le
  refine ⟨V, hV, 1 + ∑ i, B i, by positivity, fun c L hL z hz i y hy => ?_⟩
  refine (h i c L hL z hz y hy).trans (Real.exp_le_exp.mpr ?_)
  exact mul_le_mul_of_nonneg_right
    ((Finset.single_le_sum (f := B) (fun j _ => (hb j).le) (Finset.mem_univ i)).trans
      (le_add_of_nonneg_left zero_le_one)) (by positivity)

end
end SectionConjecture.LogBound.PeriodBoxes.Cut
