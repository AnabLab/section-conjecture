import SectionConjecture.LogBound.PlaneAnchor.CutProduct
import SectionConjecture.LogBound.PlaneAnchor.RadialUnit

/-!
# Placing the moving node box over a closed ray

Use the inverse chart on the closed cuts. Retaining the interval coordinate
keeps the map injective even when the base path revisits a parameter.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.Node.Chart.Cuts

open scoped unitInterval

variable {S G E X : Type} [NormedAddCommGroup S] [NormedAddCommGroup G]

/-- A straight segment, including the nodal fibre at time zero. -/
def rayParameter (p : S) (g : G) (w : ℂ) : C(I, S × G × ℂ) :=
  ⟨fun t => (p, g, (t : ℂ) * w), by fun_prop⟩

variable [NormedSpace ℂ S] [NormedSpace ℂ G] [TopologicalSpace X]
    {F : Pencil S G} {A : E → Chart S G} {U K : Set (S × G × ℂ)} {r : ℝ}
    {u v : E → ℂ} {π : X → S × G × ℂ} {j : C(F.locus U, X)}
    (H : Cuts F A U K r u v) (e : E) {p : S} {g : G} {w : ℂ} {h : C(I, ℂ)}
    (hk : ∀ t, rayParameter p g w t ∈ K)
    (hh : ∀ t, h t = (A e).h (rayParameter p g w t))

include H in
private theorem model_bound (z : radialUnit w 1 ‖u e‖ ‖v e‖ h) :
    ‖(z.val.1, z.val.2.1)‖ ≤ r := by
  rw [Prod.norm_def]
  exact max_le (z.property.1.trans (H.below e).le) (z.property.2.1.trans (H.above e).le)

/-- Interpret the equation of the box in the original affine family. -/
def modelAffine : C(radialUnit w 1 ‖u e‖ ‖v e‖ h, F.locus U) where
  toFun z := ⟨(rayParameter p g w z.val.2.2,
    (A e).xy (rayParameter p g w z.val.2.2, z.val.1, z.val.2.1)), H.sub (hk z.val.2.2), by
      have W := H.windows.window e _ (H.sub (hk z.val.2.2))
      rw [W.equation _ (H.model_bound e z)]
      apply sub_eq_zero.mpr
      rw [← hh]
      exact z.property.2.2.trans (by
        change w * (z.val.2.2 : ℂ) ^ 1 * h z.val.2.2 =
          (z.val.2.2 : ℂ) * w * h z.val.2.2
        rw [pow_one, mul_comm w])⟩
  continuous_toFun := by
    let b := fun z : radialUnit w 1 ‖u e‖ ‖v e‖ h =>
      (rayParameter p g w z.val.2.2, z.val.1, z.val.2.1)
    have ct : Continuous (fun z : radialUnit w 1 ‖u e‖ ‖v e‖ h => z.val) :=
      continuous_subtype_val
    have cb : Continuous b :=
      ((rayParameter p g w).continuous.comp ct.snd.snd).prodMk (ct.fst.prodMk ct.snd.fst)
    have cx : Continuous ((A e).xy ∘ b) := by
      apply continuous_iff_continuousAt.mpr
      intro z
      have W := H.windows.window e _ (H.sub (hk z.val.2.2))
      exact (W.inverse _ (H.model_bound e z)).continuousAt.comp (f := b) cb.continuousAt
    exact (cb.fst.prodMk cx).subtype_mk _

variable (base : ∀ a, π (j a) = a.val.1)

/-- Place a single closed node box in the family pulled back along the ray. -/
def modelMap :
    C(radialUnit w 1 ‖u e‖ ‖v e‖ h, {q : X × I // π q.1 = rayParameter p g w q.2}) :=
  ⟨fun z => ⟨(j (H.modelAffine e hk hh z), z.val.2.2), base (H.modelAffine e hk hh z)⟩, by
    have ct : Continuous (fun z : radialUnit w 1 ‖u e‖ ‖v e‖ h => z.val) :=
      continuous_subtype_val
    exact ((j.continuous.comp (H.modelAffine e hk hh).continuous).prodMk ct.snd.snd).subtype_mk _⟩

/-- The time and the inverse chart recover every model coordinate. -/
theorem modelMap_injective (hj : Function.Injective j) :
    Function.Injective (H.modelMap e hk hh base) := by
  have coord (z : radialUnit w 1 ‖u e‖ ‖v e‖ h) :
      (A e).uv (H.modelAffine e hk hh z).val = (z.val.1, z.val.2.1) :=
    (H.windows.window e _ (H.sub (hk z.val.2.2))).right _ (H.model_bound e z)
  intro z z' he
  have hval := congrArg Subtype.val he
  have ht : z.val.2.2 = z'.val.2.2 := congrArg (fun q : X × I => q.2) hval
  have ha : H.modelAffine e hk hh z = H.modelAffine e hk hh z' :=
    hj (congrArg Prod.fst hval)
  have hc := (coord z).symm.trans
    ((congrArg (fun a : F.locus U => (A e).uv a.val) ha).trans (coord z'))
  exact Subtype.ext (Prod.ext (congrArg (fun t : ℂ × ℂ => t.1) hc) (Prod.ext (congrArg (fun t : ℂ × ℂ => t.2) hc) ht))

end SectionConjecture.LogBound.PlaneAnchor.Node.Chart.Cuts
