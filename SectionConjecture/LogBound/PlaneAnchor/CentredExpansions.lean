import SectionConjecture.LogBound.PlaneAnchor.LocalIntegrals

/-!
# Crossing and waist expansions at any point of a parameter space

Only the parameter is translated to the origin and expressed in linear
coordinates. The integrals retain the original parameter, the chosen plane
coordinates and the same logarithm in every column.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.Node

open Filter Topology

/-- A choice of finite coordinates for the parameters, independent of the centre. -/
def parameterEquiv (Y : Type*) [NormedAddCommGroup Y] [NormedSpace ℂ Y] [FiniteDimensional ℂ Y] :
    Y ≃L[ℂ] (Fin (Module.finrank ℂ Y) → ℂ) :=
  (Module.finBasis ℂ Y).equivFunL

variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℂ Y] {ι : Type} [Fintype ι]

/-- Express a plane density in parameter coordinates centred at p. -/
def pulled (e : Y ≃L[ℂ] (ι → ℂ)) (p : Y) (f : Y × ℂ × ℂ → ℂ)
    (z : (ι → ℂ) × ℂ × ℂ) : ℂ :=
  f (p + e.symm z.1, z.2)

omit [Fintype ι] in
/-- Inserting the coordinates of y recovers the original density at y. -/
@[simp] lemma pulled_apply (e : Y ≃L[ℂ] (ι → ℂ)) (p : Y) (f : Y × ℂ × ℂ → ℂ)
    (y : Y) (z : ℂ × ℂ) : pulled e p f (e (y - p), z) = f (y, z) := by
  simp [pulled]

/-- The centred density is analytic at the origin of the box. -/
lemma analyticAt_pulled (e : Y ≃L[ℂ] (ι → ℂ)) {p : Y} {f : Y × ℂ × ℂ → ℂ}
    (hf : AnalyticAt ℂ f (p, 0)) : AnalyticAt ℂ (pulled e p f) 0 := by
  have h : AnalyticAt ℂ (fun z : (ι → ℂ) × ℂ × ℂ => p + e.symm z.1) 0 :=
    analyticAt_const.add ((e.symm.toContinuousLinearMap.analyticAt _).comp analyticAt_fst)
  exact hf.comp_of_eq (h.prod analyticAt_snd) (by simp)

/-- Choose the box radius simultaneously for all columns. For any cuts in the box,
one chosen logarithm at p extends to a common logarithm. In every column the slope
of the crossing is the positive waist integral in the original parameters. -/
theorem centred_expansions (e : Y ≃L[ℂ] (ι → ℂ)) {p : Y} {n : Type} [Fintype n]
    {f : n → Y × ℂ × ℂ → ℂ} (hf : ∀ j, AnalyticAt ℂ (f j) (p, 0))
    {w h : Y → ℂ} (hw : AnalyticAt ℂ w p) (hw0 : w p = 0) (hh : AnalyticAt ℂ h p) :
    let P := fun y => e (y - p)
    ∃ (D : ∀ j, Split (pulled e p (f j))) (r : ℝ), 0 < r ∧ (∀ j, r < (D j).r) ∧
      ∀ a b : ℂ, ‖a‖ < r → ‖b‖ < r → ∀ c, Complex.exp c = h p / (a * b) →
        ∃ l : Y → ℂ, AnalyticAt ℂ l p ∧ l p = c ∧
          (∀ᶠ y in 𝓝 p, Complex.exp (l y) = h y / (a * b)) ∧ ∀ j,
          let q := fun y => w y * (h y / (a * b))
          let B := fun y => (D j).slope (P y) (a * b * q y)
          Expansion p w (fun y τ t =>
            (spin * τ + l y) * f j (y, traverse a b (spin * τ + l y) t))
            (fun y => (D j).finitePart (P y) a b (q y) (l y)) B ∧
          Expansion p w (fun y _ t => spin * f j (y, traverse a (b * q y) spin t)) B 0 := by
  intro P
  have hP : AnalyticAt ℂ P p :=
    (e.toContinuousLinearMap.analyticAt _).comp (analyticAt_id.sub analyticAt_const)
  let D : ∀ j, Split (pulled e p (f j)) := fun j =>
    Classical.choice (exists_split (analyticAt_pulled e (hf j)))
  have hr : ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ j, r < (D j).r :=
    eventually_all.mpr fun j => mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (D j).pos)
  have pos : ∀ᶠ r in 𝓝[>] (0 : ℝ), 0 < r := self_mem_nhdsWithin
  obtain ⟨r, hr₀, hD⟩ := (pos.and hr).exists
  refine ⟨D, r, hr₀, hD, ?_⟩
  intro a b ha hb c hc
  obtain ⟨l, hl, hlp, hl'⟩ := log_unit (hh.div_const (c := a * b)) hc
  refine ⟨l, hl, hlp, hl', fun j => ?_⟩
  have hp : ‖P p‖ < (D j).r := by simpa [P] using (D j).pos
  simpa only [P, pulled_apply] using (D j).expansions hP hp
    (ha.trans (hD j)) (hb.trans (hD j)) hw hw0 hh hl hl'

end SectionConjecture.LogBound.PlaneAnchor.Node
