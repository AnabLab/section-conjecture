import SectionConjecture.LogBound.PlaneAnchor.CutCoordinates
import SectionConjecture.LogBound.PlaneAnchor.OpenPatch
import SectionConjecture.LogBound.PlaneAnchor.CompactPatch

/-!
# The open node chart and its normalized coordinates in the whole curve

Use two sizes of box. The strict part of the larger one is an open chart.
The smaller cuts inside it determine the closed annulus and the exterior.
All coordinates outside the chart are immaterial.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.Node.Chart

open Set Topology

variable {S G X : Type} [NormedAddCommGroup S] [NormedSpace ℂ S]
    [NormedAddCommGroup G] [NormedSpace ℂ G] [TopologicalSpace X]
    {F : Pencil S G} {U : Set (S × G × ℂ)} {A : Chart S G} {r : ℝ} {u v : ℂ}
    {j : C(F.locus U, X)} {p : X → S × G × ℂ}

/-- Open patch in the total space supplied by the affine inclusion. -/
def region (A : Chart S G) (j : C(F.locus U, X)) (r : ℝ) : Set X :=
  j '' A.strictLocus F U r r

/-- Read both coordinates by inverting the affine inclusion on its image. -/
def coordinates (A : Chart S G) (j : C(F.locus U, X)) (u v : ℂ) : X → ℂ × ℂ :=
  Function.extend j (fun z => scaled u v (A.uv z.val)) 0

variable (hj : IsOpenEmbedding j) (base : ∀ z, p (j z) = z.val.1)
    (W : ∀ y ∈ U, A.Window F y r) (H : ∀ y ∈ U, A.BoxGerms F y r)
    (hr : 0 < r) (hu : u ≠ 0) (hv : v ≠ 0)

omit [NormedSpace ℂ S] [NormedSpace ℂ G] in
/-- Evaluation on the affine chart. -/
theorem coordinates_apply (hj : Function.Injective j) (A : Chart S G) (u v : ℂ)
    (z : F.locus U) : A.coordinates j u v (j z) = scaled u v (A.uv z.val) :=
  hj.extend_apply _ _ z

include hj H hr in
/-- The reference chart is open in the total curve. -/
theorem open_region : IsOpen (A.region j r) := by
  have h : ‖(r : ℂ)‖ ≤ r := by simp [abs_of_pos hr]
  exact hj.isOpenMap _ (isOpen_strictLocus H h h)

include hj H hr in
/-- The scaled coordinates are continuous throughout the reference chart. -/
theorem continuous_coordinates (u v : ℂ) :
    ContinuousOn (A.coordinates j u v) (A.region j r) := by
  have h : ‖(r : ℂ)‖ ≤ r := by simp [abs_of_pos hr]
  rw [region, hj.isInducing.continuousOn_image_iff]
  have eq : A.coordinates j u v ∘ j = fun z => scaled u v (A.uv z.val) :=
    funext (coordinates_apply hj.injective _ _ _)
  rw [eq]
  have c : ContinuousOn (fun z : F.locus U => A.uv z.val) (A.strictLocus F U r r) :=
    fun z hz => (((H z.val.1 z.property.1).at_patch h h hz.1).1.continuousAt.comp (f := fun q : F.locus U => q.val)
      continuous_subtype_val.continuousAt).continuousWithinAt
  exact (c.fst.div_const u).prodMk (c.snd.div_const v)

include hj base W hr in
/-- Normalizing the two axes divides the smoothing parameter by both cuts. -/
theorem coordinates_product (u v : ℂ) (x : X) (hx : x ∈ A.region j r) :
    (A.coordinates j u v x).1 * (A.coordinates j u v x).2 =
      (p x).2.2 * A.h (p x) / (u * v) := by
  obtain ⟨z, hz, rfl⟩ := hx
  have h : ‖(r : ℂ)‖ ≤ r := by simp [abs_of_pos hr]
  rw [coordinates_apply hj.injective, base]
  have e : (A.uv z.val).1 * (A.uv z.val).2 = _ :=
    (W z.val.1 z.property.1).patch_product h h hz.1
  exact (div_mul_div_comm _ _ _ _).trans (congrArg (· / (u * v)) e)

omit [NormedSpace ℂ S] [NormedSpace ℂ G] in
include hj base hu hv in
/-- The base point together with the two normalized coordinates determines
a unique point of the chart. -/
theorem coordinates_inj (r : ℝ) (A : Chart S G) :
    InjOn (fun x => (p x, A.coordinates j u v x)) (A.region j r) := by
  rintro _ ⟨z, hz, rfl⟩ _ ⟨w, hw, rfl⟩ he
  simp only [base, coordinates_apply hj.injective, Prod.mk.injEq] at he
  have co : (z.val.1, A.uv z.val) = (w.val.1, A.uv w.val) :=
    Prod.ext he.1 (scaled_injective hu hv he.2)
  have eq : z.val.2 = w.val.2 := hz.1.2.1.symm.trans
    ((congrArg A.xy co).trans hw.1.2.1)
  exact congrArg j (Subtype.ext (Prod.ext he.1 eq))

end SectionConjecture.LogBound.PlaneAnchor.Node.Chart
