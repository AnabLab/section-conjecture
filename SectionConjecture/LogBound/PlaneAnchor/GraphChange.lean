import SectionConjecture.LogBound.PlaneAnchor.GraphReturns
import SectionConjecture.LogBound.PlaneAnchor.LoopSquare
import SectionConjecture.LogBound.PlaneAnchor.PinchPieces

/-!
# Signed change of the physical graph loops

C2 step 5. Each forward crossing gains its own positive waist. A joining
edge also traverses the tree backwards, so the graph increment subtracts
the tree waist once. Read both waists at the same latitude and with the
same phases used for the tree relation.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.Smoothing.Necks

open OAI.NumberTheory.Transcendence Betti
open scoped unitInterval

variable {Y A : Type} [TopologicalSpace Y] [AddCommGroup A]
    {G : Type} [TopologicalSpace (Option G)]
    {neck : C(Option G × I × Circle, Y)}

/-- The crossing comparison on closed cochains, as supplied by
`Node.neck_paths` for the starting waist or `Node.twist_value` for
the terminal waist. The crossing itself need not be closed. -/
def AddsLoop (A : Type) [AddCommGroup A] {x y z : Y}
    (p q : Path x y) (w : Path z z) : Prop :=
  ∀ ⦃c : (cochain A Y).E 1⦄, (cochain A Y).Cycle c →
    pathEval q c = pathEval p c + pathEval w c

/-- Slide an oriented angular loop from either seam to the marked
waist. The starting phase can differ from the one used on the seam. -/
theorem angular_reading (e : Option G) (s t : I)
    (k : C(Option G × Circle, Y)) (hk : ∀ i a, k (i, a) = neck (i, t, a))
    {x : Y} (w : Path x x) (a : Circle)
    (hw : ∀ r : I, w r = neck (e, s, a * Circle.exp (2 * Real.pi * (r : ℝ))))
    {b : Circle} (u : Path b b)
    (hu : ∀ r : I, u r = b * Circle.exp (2 * Real.pi * (r : ℝ)))
    (v : cohom A Y 1) :
    loopValue w v = loopValue ((u.map (waistIn e).continuous).map k.continuous) v := by
  let : ContractibleSpace I := contractible_interval
  let l := PathConnectedSpace.somePath s t
  let d := PathConnectedSpace.somePath a b
  let F : C(I × I, Y) :=
    ⟨fun r => neck (e, l r.1, d r.1 * (b⁻¹ * u r.2)), by fun_prop⟩
  refine loopValue_swept _ _ F ?_ ?_ ?_ v
  · intro r
    change neck (e, l 0, d 0 * (b⁻¹ * u r)) = w r
    rw [l.source, d.source, hu, inv_mul_cancel_left, hw]
  · intro r
    change neck (e, l 1, d 1 * (b⁻¹ * u r)) = k (e, u r)
    rw [l.target, d.target, mul_inv_cancel_left, hk]
  · intro r
    change neck (e, l r, d r * (b⁻¹ * u 1)) = neck (e, l r, d r * (b⁻¹ * u 0))
    rw [u.source, u.target]

/-- Move the added loop into the chosen slice without changing the crossing comparison. -/
theorem AddsLoop.slide {x y z : Y} {p q : Path x y} {w : Path z z}
    (h : AddsLoop A p q w) (e : Option G) (s t : I)
    (k : C(Option G × Circle, Y)) (hk : ∀ i a, k (i, a) = neck (i, t, a))
    (a : Circle) (hw : ∀ r : I, w r = neck (e, s, a * Circle.exp (2 * Real.pi * (r : ℝ))))
    {b : Circle} (u : Path b b)
    (hu : ∀ r : I, u r = b * Circle.exp (2 * Real.pi * (r : ℝ))) :
    AddsLoop A p q ((u.map (waistIn e).continuous).map k.continuous) := by
  intro c hc
  have hv := angular_reading e s t k hk w a hw u hu ((cochain A Y).cl c)
  rw [loopValue_cl _ hc, loopValue_cl _ hc] at hv
  rw [h hc, hv]

/-- A continuous angular profile adds one waist to an arbitrary initial
crossing whose radial parameter is the interval coordinate. -/
theorem addsLoop_twist (e : Option G) {a b : Circle}
    (p q : Path ((0 : I), a) ((1 : I), b)) (z : C(I, Circle))
    (ρ : C(I, ℝ)) (h₀ : ρ 0 = 0) (h₁ : ρ 1 = 1)
    (hp : ∀ r, p r = (r, z r))
    (hq : ∀ r, q r = (r, z r * Circle.exp (2 * Real.pi * ρ r)))
    (t : I) (k : C(Option G × Circle, Y)) (hk : ∀ i d, k (i, d) = neck (i, t, d))
    {d : Circle} (u : Path d d)
    (hu : ∀ r : I, u r = d * Circle.exp (2 * Real.pi * (r : ℝ))) :
    AddsLoop A (p.map (collar neck e).continuous) (q.map (collar neck e).continuous)
      ((u.map (waistIn e).continuous).map k.continuous) := by
  let f : C(I × Circle, Y) := ⟨fun r => neck (e, r.1, z r.1 * r.2), by fun_prop⟩
  have hz : z 1 = b := congrArg Prod.snd ((hp 1).symm.trans p.target)
  let w : Path (collar neck e (1, b)) (collar neck e (1, b)) :=
    ⟨⟨fun r => neck (e, 1, b * Circle.exp (2 * Real.pi * (r : ℝ))), by fun_prop⟩,
      by simp [collar], by simp [collar]⟩
  have h : AddsLoop A (p.map (collar neck e).continuous) (q.map (collar neck e).continuous) w := by
    intro c hc
    refine Node.twist_value hc f ρ h₀ h₁ (p.map (collar neck e).continuous)
      (q.map (collar neck e).continuous) w ?_ ?_ ?_
    · intro r
      change neck (e, p r) = neck (e, r, z r * 1)
      rw [hp, mul_one]
    · intro r
      change neck (e, q r) = neck (e, r, z r * Circle.exp (2 * Real.pi * ρ r))
      rw [hq]
    · intro r
      change neck (e, 1, b * Circle.exp (2 * Real.pi * (r : ℝ))) =
        neck (e, 1, z 1 * Circle.exp (2 * Real.pi * (r : ℝ)))
      rw [hz]
  exact h.slide e 1 t k hk b (fun _ => rfl) u hu

variable {O OC OJ : Type} [TopologicalSpace O] [TopologicalSpace OC] [TopologicalSpace OJ]
    {near : C(O, Y)} {c : C(OC, O)} {j : C(OJ, O)} {join : G → Prop} [DecidablePred join]
    {i : G} {u v a b : Circle} {p p' : Path ((0 : I), u) ((1 : I), v)}
    {r r' : Path ((0 : I), a) ((1 : I), b)}
    {x y : Y} {w : Path x x} {tree : Path y y}

namespace ReturnLegs

/-- The very loop of `Test.graph`, before conjugating to a common point. -/
def graph (D : ReturnLegs near neck c j join i u v a b)
    (p : Path ((0 : I), u) ((1 : I), v)) (r : Path ((0 : I), a) ((1 : I), b)) :
    Path (collar neck (some i) (0, u)) (collar neck (some i) (0, u)) :=
  (p.map (collar neck (some i)).continuous).trans (D.back r)

/-- Keep both exterior legs fixed and change the two forward crossings.
The formula also holds for integral and finite coefficients. -/
theorem graph_change (D : ReturnLegs near neck c j join i u v a b)
    (hp : AddsLoop A (p.map (collar neck (some i)).continuous)
      (p'.map (collar neck (some i)).continuous) w)
    (hr : AddsLoop A (r.map (collar neck none).continuous)
      (r'.map (collar neck none).continuous) tree)
    (h : cohom A Y 1) :
    loopValue (D.graph p' r') h = loopValue (D.graph p r) h + loopValue w h -
      (if join i then 1 else 0 : ℤ) • loopValue tree h := by
  obtain ⟨d, hd, rfl⟩ := Cx.cl_surj h
  simp only [graph, loopValue_cl _ hd, pathEval_trans hd, hp hd]
  cases D with
  | self h l =>
    simp only [back, ite_eq_right h, zero_smul, sub_zero]
    abel
  | joining h l k =>
    simp only [back, pathEval_trans hd, pathEval_symm hd, hr hd, ite_eq_left h, one_smul]
    abel

/-- Rational graph-row change in arbitrary basings, in the convention
of the tree relation. Each connector may be chosen independently. -/
theorem based_change (D : ReturnLegs near neck c j join i u v a b)
    (hp : AddsLoop ℚ (p.map (collar neck (some i)).continuous)
      (p'.map (collar neck (some i)).continuous) w)
    (hr : AddsLoop ℚ (r.map (collar neck none).continuous)
      (r'.map (collar neck none).continuous) tree)
    {z z' zw zt : Y} (α : Path z (collar neck (some i) (0, u)))
    (α' : Path z' (collar neck (some i) (0, u))) (β : Path zw x) (γ : Path zt y)
    (h : cohom ℚ Y 1) :
    loopValue ((α'.trans (D.graph p' r')).trans α'.symm) h =
      loopValue ((α.trans (D.graph p r)).trans α.symm) h +
      loopValue ((β.trans w).trans β.symm) h -
      ((if join i then 1 else 0 : ℤ) : ℚ) * loopValue ((γ.trans tree).trans γ.symm) h := by
  simp only [loopValue_conj]
  rw [← smul_eq_mul, Int.cast_smul_eq_zsmul]
  exact D.graph_change hp hr h

end ReturnLegs
end SectionConjecture.LogBound.PlaneAnchor.Smoothing.Necks
