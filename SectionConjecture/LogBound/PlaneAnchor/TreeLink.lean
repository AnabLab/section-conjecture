import SectionConjecture.LogBound.PlaneAnchor.TreeChart
import SectionConjecture.LogBound.PlaneAnchor.TreeExterior
import SectionConjecture.LogBound.PlaneAnchor.LoopSquare
import SectionConjecture.LogBound.PlaneAnchor.WaistExtension

/-!
# The signed tree relation on the smoothing

Orient joining necks from the line towards the other component. Use
the position on the line as the angular coordinate at the first seam.
Sliding each boundary loop out to its waist preserves the reading.
The resulting relation has coefficient minus one for every other
joining neck and coefficient zero for every self-node.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.Smoothing.Tree

open Set OAI.NumberTheory.Transcendence Betti Analytic
open scoped unitInterval

variable {J : Type} [TopologicalSpace J] [Plots J] {S O : Set J}

/-- The parametrization of a boundary loop in the closed exterior. -/
def Rim.boundary {i : S} {D : Disk i} (A : Rim D O) :
    Path (⟨D.chart (axis 1).val, A.outer _ (by simpa using norm_positive 0)⟩ : O)
      ⟨D.chart (axis 1).val, A.outer _ (by simpa using norm_positive 0)⟩ where
  toFun t := ⟨D.chart (positive t).val, A.outer _ (norm_positive t)⟩
  continuous_toFun := by fun_prop
  source' := by simp
  target' := by simp

variable {G Y : Type} [TopologicalSpace (Option G)] [TopologicalSpace Y]
    {z : Option G → Circle}

/-- The angular conventions for the singular boundary and the cylinder agree. -/
theorem positive_apply (r : I) :
    (positive r).val 0 = (Circle.exp (2 * Real.pi * (r : ℝ)) : ℂ) := by
  change (genLoop r : ℂ) = _
  rw [genLoop_apply, coe_cexp, Circle.coe_exp]
  congr 1
  push_cast
  ring

/-- Check a seam in a single branch coordinate. At the beginning of the neck
the coordinate has the form supplied by `Cylinder.place_start`. The disk
coordinate on the line incorporates the chosen initial phase. -/
theorem Rim.seam_of_coordinate {i : S} {D : Disk i} (A : Rim D O)
    (near : C(O, Y)) (neck : C(Option G × I × Circle, Y)) (e : Option G)
    (u : Path (z e) (z e))
    (hu : ∀ r : I, u r = z e * Circle.exp (2 * Real.pi * (r : ℝ)))
    (b : Y → ℂ) (a : ℂ) (L : Set Y) (hinj : InjOn b L)
    (hl : ∀ r : I, near (A.boundary r) ∈ L ∧
      b (near (A.boundary r)) = a * (z e : ℂ) * (positive r).val 0)
    (hr : ∀ s : Circle, neck (e, 0, s) ∈ L ∧ b (neck (e, 0, s)) = a * s) (r : I) :
    near (A.boundary r) = neck (e, 0, u r) := by
  apply hinj (hl r).1 (hr _).1
  rw [(hl r).2, (hr _).2, hu, Circle.coe_mul, positive_apply, mul_assoc]

omit [Plots J] in
/-- Slide a meridian from the line-side seam to an arbitrary latitude of
the annulus. The base point travels along the same longitude on both sides. -/
theorem slide {x : O} (p : Path x x) (near : C(O, Y))
    (neck : C(Option G × I × Circle, Y)) (t : I)
    (j : C(Option G × Circle, Y)) (hj : ∀ e a, j (e, a) = neck (e, t, a))
    (e : Option G) (u : Path (z e) (z e))
    (seam : ∀ r, near (p r) = neck (e, 0, u r))
    (y : cohom ℚ Y 1) :
    loopValue p ((pull ℚ near).H 1 y) =
      loopValue ((u.map (waistIn e).continuous).map j.continuous) y := by
  rw [loopValue_pull]
  let F : C(I × I, Y) := ⟨fun r => neck (e, r.1 * t, u r.2), by fun_prop⟩
  refine loopValue_swept _ _ F ?_ ?_ ?_ y
  · intro r
    change neck (e, 0 * t, u r) = near (p r)
    rw [zero_mul, seam]
  · intro r
    change neck (e, 1 * t, u r) = j (e, u r)
    rw [one_mul, hj]
  · intro r
    change neck (e, r * t, u 1) = neck (e, r * t, u 0)
    rw [u.target, u.source]

/-- The input to `prescribe_waists`. The label equivalence lists precisely
the nodes on the line. The map `near` is the restriction of the common
exterior map to the part coming from that component. -/
theorem signed_relation [Fintype S] [Fintype G] [CompactSpace J] [TracePurity] [Purity]
    (hJ : BettiRegular J) (dim : PureDim J 1) (D : ∀ i : S, Disk i)
    (A : ∀ i, Rim (D i) O) (ho : IsClosed O)
    (cover : ∀ x : (Sᶜ : Set J), x.val ∈ O ∨ ∃ i, x ∈ (A i).patch)
    (apart : ∀ i j, i ≠ j → Disjoint (A i).patch (A j).patch)
    (join : G → Prop) [DecidablePred join] (label : Option {i // join i} ≃ S)
    (near : C(O, Y)) (neck : C(Option G × I × Circle, Y)) (t : I)
    (j : C(Option G × Circle, Y)) (hj : ∀ e a, j (e, a) = neck (e, t, a))
    (u : ∀ e, Path (z e) (z e))
    (seam : ∀ k r, near ((A (label k)).boundary r) =
      neck (k.map Subtype.val, 0, u (k.map Subtype.val) r))
    (y : cohom ℚ Y 1) :
    loopValue (((u none).map (waistIn none).continuous).map j.continuous) y =
      -∑ k, ((if join k then 1 else 0 : ℤ) : ℚ) * loopValue
        (((u (some k)).map (waistIn (some k)).continuous).map j.continuous) y := by
  have h := sum_boundary hJ dim D A ho cover apart (fun i => (A i).boundary)
    (fun _ _ => rfl) ((pull ℚ near).H 1 y)
  have eq (k) := slide (A (label k)).boundary near neck t j hj (k.map Subtype.val)
    (u (k.map Subtype.val)) (seam k) y
  exact tree_reading join label _
    (fun e => loopValue (((u e).map (waistIn e).continuous).map j.continuous) y)
    h (eq none) (fun i => eq (some i))

end SectionConjecture.LogBound.PlaneAnchor.Smoothing.Tree
