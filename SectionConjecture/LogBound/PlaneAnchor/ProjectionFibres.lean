import SectionConjecture.LogBound.PlaneAnchor.ProjectionRows

/-!
# Fibres of the plane morphism

Proportional projective coordinates rule out collisions involving a joining
point. This leaves only collisions of the two regular functions on the chart.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.JoiningSection

open AlgebraicGeometry RowSelection

variable {C : SchFT ℂ} {P Q : C.ratPt} {n : ℕ}
  {J : JoiningSection C P Q n} [Fintype J.ι]
  {c d : (Fin n → J.ι) → ℂ}
  (h : (J.L ^ n).Generates (J.planeTriple c d))
  (T : Tests J c d) {x y : C.ratPt}

abbrev collisions {α β : Type} (f : α → β) :=
  {p : α × α | p.1 ≠ p.2 ∧ f p.1 = f p.2}

include T

/-- A fibre meeting the joining divisor consists of just that one geometric point. -/
theorem eq_of_joining (hx : x.val.eval J.coord = 0)
    (e : (planeMap h).pt x = (planeMap h).pt y) : x = y := by
  have a := planeMap_values h x
  rw [e] at a
  have b := planeMap_values h y
  have z : (c ⬝ᵥ J.values x) * y.val.eval J.coord =
      x.val.eval J.coord * (c ⬝ᵥ J.values y) := a.cross b 1 0
  rw [hx, zero_mul] at z
  have hy := (mul_eq_zero.mp z).resolve_left (T.unit x hx)
  by_contra ne
  apply T.separate x y hx hy ne
  have q : (c ⬝ᵥ J.values x) * (d ⬝ᵥ J.values y) =
      (d ⬝ᵥ J.values x) * (c ⬝ᵥ J.values y) := a.cross b 1 2
  exact q.trans (mul_comm _ _)

theorem chart_of_collision (hne : x ≠ y)
    (e : (planeMap h).pt x = (planeMap h).pt y) : x.val.support ∈ J.chart := by
  apply J.regular.mem_unitOpen.mpr
  rw [← isUnit_map_iff x.val.evalOs, ← Scheme.pt.eval_def, isUnit_iff_ne_zero]
  exact fun hx => hne (eq_of_joining h T hx e)

omit T in
theorem same_iff_affine (hx : x.val.support ∈ J.chart) (hy : y.val.support ∈ J.chart) :
    (planeMap h).pt x = (planeMap h).pt y ↔
      value (J.affineRow c) (J.affineRow d) x = value (J.affineRow c) (J.affineRow d) y := by
  have a := planeMap_ratios h hx
  have b := planeMap_ratios h hy
  simp only [← affineRow_eval] at a b
  let f := J.affineRow c
  let g := J.affineRow d
  constructor
  · intro e
    rw [e] at a
    have cx : 1 * y.val.eval f = x.val.eval f * 1 := a.cross b 0 1
    have cy : 1 * y.val.eval g = x.val.eval g * 1 := a.cross b 0 2
    rw [one_mul, mul_one] at cx cy
    exact Prod.ext cx.symm cy.symm
  · intro e
    have cx : x.val.eval (J.affineRow c) = y.val.eval (J.affineRow c) := congrArg Prod.fst e
    have cy : x.val.eval (J.affineRow d) = y.val.eval (J.affineRow d) := congrArg Prod.snd e
    rw [cx, cy] at a
    exact PSpace.relPt_injective (a.unique b)

/-- Every geometric fibre contains at most two distinct points. -/
theorem no_triples {z : C.ratPt}
    (e : (planeMap h).pt x = (planeMap h).pt y)
    (e' : (planeMap h).pt x = (planeMap h).pt z) : x = y ∨ x = z ∨ y = z := by
  by_cases hxy : x = y
  · exact Or.inl hxy
  by_cases hxz : x = z
  · exact Or.inr (Or.inl hxz)
  have hx := chart_of_collision h T hxy e
  have hy := chart_of_collision h T (Ne.symm hxy) e.symm
  have hz := chart_of_collision h T (Ne.symm hxz) e'.symm
  obtain ⟨_, hv⟩ := T.away
  exact hv.triple x hx y hy z hz ((same_iff_affine h hx hy).mp e)
    ((same_iff_affine h hx hz).mp e')

/-- Reduce finiteness of the exceptional pairs to isolated transverse
collisions on a smooth affine chart. The input is independent of projection. -/
theorem finite_collisions
    (fin : ∀ (U : C.X.Opens) (f g : C.X.Raw), C.X.RegOn U f → C.X.RegOn U g →
      ∀ v : ∀ x : C.ratPt, C.π.Tangent x.val, (∀ x, v x ≠ 0) →
        (∀ x y : C.ratPt, x.val.support ∈ U → y.val.support ∈ U → x ≠ y →
          x.val.eval f = y.val.eval f → x.val.eval g = y.val.eval g →
          (v x).raw f * (v y).raw g ≠ (v y).raw f * (v x).raw g) →
        Set.Finite {p : C.ratPt × C.ratPt |
          p.1.val.support ∈ U ∧ p.2.val.support ∈ U ∧ p.1 ≠ p.2 ∧
          p.1.val.eval f = p.2.val.eval f ∧ p.1.val.eval g = p.2.val.eval g}) :
    Set.Finite (collisions ((planeMap h).pt : C.ratPt → _)) := by
  obtain ⟨v, hv⟩ := T.away
  refine (fin _ _ _ hv.first hv.second v hv.nonzero ?_).subset ?_
  · exact fun x y hx hy ne hx' hy' => hv.double x hx y hy ne (Prod.ext hx' hy')
  · rintro ⟨x, y⟩ ⟨ne, e⟩
    have hx := chart_of_collision h T ne e
    have hy := chart_of_collision h T ne.symm e.symm
    have hv' := (same_iff_affine h hx hy).mp e
    exact ⟨hx, hy, ne, congrArg Prod.fst hv', congrArg Prod.snd hv'⟩

end SectionConjecture.LogBound.PlaneAnchor.JoiningSection
