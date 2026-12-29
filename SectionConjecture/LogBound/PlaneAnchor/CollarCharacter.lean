import OAI.NumberTheory.Transcendence.Geo.Betti.Path
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Topology.Homotopy.Lifting

/-!
# The integral intersection character of one test circle

C2 step 5 of the plan on issue #2721. Let `e : I × Circle → X` be an embedded compact collar in a
Hausdorff space and let `B` be its closed exterior, which includes both boundary circles. We
produce one integral singular 1-cocycle on `X` that vanishes on every path in `B` and whose value
on a path of the collar between boundary points is the difference of the interval coordinates of
its endpoints.

The collar coordinate, wrapped once around the circle and extended by `1` over `B`, is a continuous
map `h : X → Circle` (`CollarCharacter.collapse`). The cocycle is the pullback of the winding
cocycle of the circle: choose a real angle of `h` at every point, zero on `B`, and assign to a path
the integer by which a continuous lift of `h` along the path differs from the chosen angles
(`CollarCharacter.exists_winding_cocycle`).
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.Smoothing

open OAI.NumberTheory.Transcendence.Betti
open scoped unitInterval

namespace CollarCharacter

variable {X : Type} [TopologicalSpace X]

/-- Every path lifts through `Circle.exp ∘ Γ = h ∘ p`, starting at any angle of `h x`. -/
lemma exists_lift (h : C(X, Circle)) {x y : X} (p : Path x y) (a : ℝ)
    (ha : Circle.exp a = h x) :
    ∃ Γ : C(I, ℝ), (∀ t, Circle.exp (Γ t) = h (p t)) ∧ Γ 0 = a := by
  obtain ⟨Γ, hΓ, h0⟩ := Circle.isCoveringMap_exp.exists_path_lifts
    (h.comp p.toContinuousMap) a (by simp [ha])
  exact ⟨Γ, fun t => congrFun hΓ t, h0⟩

/-- Two lifts of the same path in the circle have the same total increment. -/
lemma increment_eq {Γ Δ : C(I, ℝ)} (H : ∀ t, Circle.exp (Γ t) = Circle.exp (Δ t)) :
    Γ 1 - Γ 0 = Δ 1 - Δ 0 := by
  obtain ⟨m, hm⟩ := Circle.exp_eq_exp.mp (H 0)
  have key := Circle.isCoveringMap_exp.eq_of_comp_eq (g₁ := Γ)
    (g₂ := fun t => Δ t + m * (2 * Real.pi)) Γ.continuous (by fun_prop)
    (funext fun t => (H t).trans (Circle.exp_eq_exp.mpr ⟨-m, by push_cast; ring⟩)) 0 hm
  have h1 := congrFun key 1
  linarith

/-- The winding cocycle of a map to the circle, relative to a choice `α` of angles at the points.
Its value on a path is the increment of any continuous angle along the path, corrected by the
chosen angles of the endpoints and divided by `2π`. -/
theorem exists_winding_cocycle (h : C(X, Circle)) (α : X → ℝ)
    (hα : ∀ x, Circle.exp (α x) = h x) :
    ∃ c : (cochain ℤ X).E 1, (cochain ℤ X).Cycle c ∧
      ∀ ⦃x y : X⦄ (p : Path x y) (Γ : C(I, ℝ)), (∀ t, Circle.exp (Γ t) = h (p t)) →
        ((pathEval p c : ℤ) : ℝ) * (2 * Real.pi) = (Γ 1 - Γ 0) - (α y - α x) := by
  have ex ⦃x y : X⦄ (p : Path x y) : ∃ k : ℤ, ∀ Γ : C(I, ℝ),
      (∀ t, Circle.exp (Γ t) = h (p t)) →
        (k : ℝ) * (2 * Real.pi) = (Γ 1 - Γ 0) - (α y - α x) := by
    obtain ⟨Δ, hΔ, h0⟩ := exists_lift h p (α x) (hα x)
    obtain ⟨k, hk⟩ := Circle.exp_eq_exp.mp
      (show Circle.exp (Δ 1) = Circle.exp (α y) by rw [hΔ, hα, p.target])
    refine ⟨k, fun Γ hΓ => ?_⟩
    rw [increment_eq fun t => (hΓ t).trans (hΔ t).symm, h0, hk]
    ring
  choose w hw using ex
  have pos : (2 * Real.pi) ≠ 0 := by positivity
  refine ⟨ofPath w, cycle_of_pathEval ?_ ?_, fun x y p Γ hΓ => ?_⟩
  · intro x y z p q
    simp only [pathEval_ofPath]
    obtain ⟨Γ, hΓ, h0⟩ := exists_lift h p (α x) (hα x)
    obtain ⟨Δ, hΔ, h1⟩ := exists_lift h q (Γ 1) (by rw [hΓ, p.target])
    let P : Path (Γ 0) (Γ 1) := ⟨Γ, rfl, rfl⟩
    let Q : Path (Γ 1) (Δ 1) := ⟨Δ, h1, rfl⟩
    have e := hw (p.trans q) (P.trans Q).toContinuousMap (fun t => by
      change Circle.exp (P.trans Q t) = h (p.trans q t)
      rw [Path.trans_apply, Path.trans_apply]
      split_ifs
      · exact hΓ _
      · exact hΔ _)
    have e0 : (P.trans Q).toContinuousMap 0 = Γ 0 := (P.trans Q).source
    have e1 : (P.trans Q).toContinuousMap 1 = Δ 1 := (P.trans Q).target
    rw [e0, e1] at e
    have : ((w (p.trans q) : ℤ) : ℝ) = ((w p + w q : ℤ) : ℝ) := by
      apply mul_right_cancel₀ pos
      push_cast
      rw [add_mul, e, hw p Γ hΓ, hw q Δ hΔ, h1]
      ring
    exact_mod_cast this
  · intro x y p q hpq
    simp only [pathEval_ofPath]
    have hp : (h.comp p.toContinuousMap) 0 = Circle.exp (α x) := by simp [hα]
    have hq : (h.comp q.toContinuousMap) 0 = Circle.exp (α x) := by simp [hα]
    have cov := Circle.isCoveringMap_exp
    have e := cov.liftPath_apply_one_eq_of_homotopicRel
      (ContinuousMap.HomotopicRel.comp_continuousMap hpq h) (α x) hp hq
    have : ((w p : ℤ) : ℝ) = ((w q : ℤ) : ℝ) := by
      apply mul_right_cancel₀ pos
      rw [hw p (cov.liftPath _ _ hp) (fun t => congrFun (cov.liftPath_lifts _ _ hp) t),
        hw q (cov.liftPath _ _ hq) (fun t => congrFun (cov.liftPath_lifts _ _ hq) t),
        cov.liftPath_zero, cov.liftPath_zero, e]
    exact_mod_cast this
  · rw [pathEval_ofPath]
    exact hw p Γ hΓ

/-- Collapse the exterior of a collar: the collar coordinate wrapped once around the circle,
extended by `1` over the exterior `B`. -/
theorem collapse [T2Space X] (e : C(I × Circle, X)) (he : Function.Injective e)
    (B : Set X) (hc : IsClosed B) (cover : ∀ x, x ∈ B ∨ x ∈ Set.range e)
    (edge : ∀ r, e r ∈ B → r.1 = 0 ∨ r.1 = 1) :
    ∃ h : C(X, Circle), (∀ x ∈ B, h x = 1) ∧
      ∀ r, h (e r) = Circle.exp (2 * Real.pi * (r.1 : ℝ)) := by
  let g : I × Circle → Circle := fun r => Circle.exp (2 * Real.pi * (r.1 : ℝ))
  have hg : Continuous g := by fun_prop
  let h : X → Circle := Function.extend e g 1
  have hcollar (r) : h (e r) = g r := he.extend_apply g (1 : X → Circle) r
  have hB (x) (hx : x ∈ B) : h x = 1 := by
    by_cases hr : ∃ r, e r = x
    · obtain ⟨r, rfl⟩ := hr
      rw [hcollar]
      rcases edge r hx with h0 | h1
      · simp [g, h0]
      · simp [g, h1]
    · exact Function.extend_apply' g (1 : X → Circle) x hr
  refine ⟨⟨h, continuous_iff_isClosed.mpr fun C hC => ?_⟩, hB, hcollar⟩
  have split : h ⁻¹' C = (B ∩ {_x | (1 : Circle) ∈ C}) ∪ e '' (g ⁻¹' C) := by
    ext x
    constructor
    · intro hx
      rcases cover x with hb | ⟨r, rfl⟩
      · exact .inl ⟨hb, by simpa [hB x hb] using hx⟩
      · exact .inr ⟨r, by simpa [hcollar] using hx, rfl⟩
    · rintro (⟨hb, h1⟩ | ⟨r, hr, rfl⟩)
      · simpa [hB x hb] using h1
      · simpa [hcollar] using hr
  rw [split]
  exact (hc.inter isClosed_const).union (e.continuous.isClosedMap _ (hC.preimage hg))

end CollarCharacter

/-- Signed intersection with the core of an oriented embedded collar.
The exterior B includes both boundary circles. There is no condition
on paths which travel inside the collar between visits to the boundary. -/
theorem collar_character {X : Type} [TopologicalSpace X] [T2Space X]
    (e : C(I × Circle, X)) (he : Function.Injective e)
    (B : Set X) (hc : IsClosed B) (cover : ∀ x, x ∈ B ∨ x ∈ Set.range e)
    (edge : ∀ r, e r ∈ B ↔ r.1 = 0 ∨ r.1 = 1) :
    ∃ c : (cochain ℤ X).E 1, (cochain ℤ X).Cycle c ∧
      (∀ ⦃x y : X⦄ (p : Path x y), (∀ t, p t ∈ B) → pathEval p c = 0) ∧
      ∀ ⦃x y : X⦄ (p : Path x y), x ∈ B → y ∈ B →
        ∀ r : C(I, I × Circle), (∀ t, e (r t) = p t) →
          ((pathEval p c : ℤ) : ℝ) = ((r 1).1 : ℝ) - ((r 0).1 : ℝ) := by
  classical
  obtain ⟨h, hB, hcollar⟩ := CollarCharacter.collapse e he B hc cover fun r => (edge r).mp
  have ex (x : X) : ∃ a : ℝ, Circle.exp a = h x ∧ (x ∈ B → a = 0) := by
    by_cases hx : x ∈ B
    · exact ⟨0, by rw [hB x hx, Circle.exp_zero], fun _ => rfl⟩
    · exact ⟨_, Circle.exp_arg _, fun hb => (hx hb).elim⟩
  choose α hα hα0 using ex
  obtain ⟨c, hcyc, hval⟩ := CollarCharacter.exists_winding_cocycle h α hα
  have pos : (2 * Real.pi) ≠ 0 := by positivity
  refine ⟨c, hcyc, fun x y p hp => ?_, fun x y p hx hy r hr => ?_⟩
  · have hx : x ∈ B := by simpa using hp 0
    have hy : y ∈ B := by simpa using hp 1
    have key := hval p (.const I 0) fun t => by simp [hB _ (hp t)]
    simpa [hα0 x hx, hα0 y hy, Real.pi_ne_zero] using key
  · have key := hval p ⟨fun t => 2 * Real.pi * ((r t).1 : ℝ), by fun_prop⟩ fun t => by
      rw [← hr t, hcollar]
      rfl
    apply mul_right_cancel₀ pos
    rw [key, hα0 x hx, hα0 y hy]
    simp only [ContinuousMap.coe_mk]
    ring

end SectionConjecture.LogBound.PlaneAnchor.Smoothing
