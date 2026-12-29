import Mathlib.Topology.Maps.Proper.Basic
import Mathlib.Topology.Compactness.Paracompact
import SectionConjecture.LogBound.PlaneAnchor.PencilMove
import SectionConjecture.LogBound.PlaneAnchor.EscapeCut

/-!
# A product chart at the node of the projective family

Use y,z,x as homogeneous coordinates and x,y as the affine pair.
In the product chart, projection onto the deformation parameter is
multiplication. This also identifies the exterior return in the
singular member of the projective family.
-/

set_option autoImplicit false
noncomputable section
namespace SectionConjecture.LogBound.PlaneAnchor.Fermat

open Filter Topology AlgebraicGeometry AlgebraicGeometry.PSpace
open OAI.NumberTheory.Transcendence Analytic Smoothing

/-- Unnormalize a pair of coordinates in the order x,y. -/
def planeVec (q : ℂ × ℂ) : Fin 3 → ℂ := ![q.2, 1, q.1]

theorem affine_rep (q : ℂ × ℂ) : Rep (CP.proj (planeVec q)) (planeVec q) := by
  apply CP.rep_proj
  intro he
  exact one_ne_zero (α := ℂ) (congrFun he 1)

theorem affine_in (q : ℂ × ℂ) : InChart (CP.proj (planeVec q)) 1 :=
  (affine_rep q).inChart_iff.mpr isUnit_one

theorem affine_norm (q : ℂ × ℂ) : normVec 1 (CP.proj (planeVec q)) = planeVec q := by
  simpa only [show planeVec q 1 = 1 from rfl, one_smul] using
    (affine_rep q).smul_normVec (affine_in q)

theorem continuous_planeVec : Continuous planeVec := by
  apply continuous_pi
  intro i
  fin_cases i
  · exact continuous_snd
  · exact continuous_const
  · exact continuous_fst

theorem continuous_planePoint : Continuous (fun q => CP.proj (planeVec q)) := by
  rw [continuous_iff_continuousAt]
  intro q
  exact (CP.regAt_proj (k := .hol)
    (CP.rep_ne_zero (affine_rep q))).continuousAt.comp continuous_planeVec.continuousAt

variable {d : ℕ} {a : ℂ}

def affinePair (x : Pencil d a) : ℂ × ℂ :=
  (normVec 1 x.val.2 2, normVec 1 x.val.2 0)

/-- The affine part in the total space has free coordinates x and y. -/
def inPencil (hd : 3 ≤ d) (a : ℂ) (q : ℂ × ℂ) : Pencil d a :=
  ⟨(deform d a q.1 + deform d a q.2, CP.proj (planeVec q)), by
    refine (mem_locus _ (pencil_hom hd a) (affine_rep q)).mpr ?_
    rw [pencil_affine (show planeVec q 1 = 1 from rfl)]
    exact sub_self _⟩

theorem continuous_inPencil (hd : 3 ≤ d) (a : ℂ) : Continuous (inPencil hd a) := by
  apply Continuous.subtype_mk
  refine Continuous.prodMk ?_ continuous_planePoint
  unfold deform
  fun_prop

theorem affine_time {x : Pencil d a} (hi : InChart x.val.2 1) :
    time x = deform d a (affinePair x).1 + deform d a (affinePair x).2 := by
  have h := x.property _ hi.rep
  rw [pencil_affine hi.normVec_self] at h
  exact (sub_eq_zero.mp h).symm

/-- The affine chart of the total space, including its central point. -/
def planeChart (hd : 3 ≤ d) (a : ℂ) : OpenPartialHomeomorph (Pencil d a) (ℂ × ℂ) where
  toFun := affinePair
  invFun := inPencil hd a
  source := {x | InChart x.val.2 1}
  target := Set.univ
  map_source' := Set.mapsTo_univ _ _
  map_target' := fun q _ => affine_in q
  left_inv' := by
    intro x hx
    change InChart x.val.2 1 at hx
    apply Subtype.ext
    apply Prod.ext
    · exact (affine_time hx).symm
    · change CP.proj (planeVec (affinePair x)) = x.val.2
      have eq : planeVec (affinePair x) = normVec 1 x.val.2 := by
        ext1 i
        fin_cases i
        · rfl
        · exact hx.normVec_self.symm
        · rfl
      rw [eq, CP.proj_of_rep hx.rep]
  right_inv' := by
    intro q _
    change (normVec 1 (CP.proj (planeVec q)) 2, normVec 1 (CP.proj (planeVec q)) 0) = q
    rw [affine_norm]
    rfl
  open_source := (CP.isOpen_inChart 1).preimage (continuous_snd.comp continuous_subtype_val)
  open_target := isOpen_univ
  continuousOn_toFun := by
    intro x hx
    change InChart x.val.2 1 at hx
    have h : ContinuousAt (fun y : Pencil d a => normVec 1 y.val.2) x :=
      (CP.regAt_normVec (k := .hol) hx).continuousAt.comp (f := fun y : Pencil d a => y.val.2)
        (continuous_snd.comp continuous_subtype_val).continuousAt
    exact (((continuous_apply 2).continuousAt.comp h).prodMk
      ((continuous_apply 0).continuousAt.comp h)).continuousWithinAt
  continuousOn_invFun := (continuous_inPencil hd a).continuousOn

/-- The node chart on the total space. -/
def productChart (hd : 3 ≤ d) (a : ℂ) (u : OpenPartialHomeomorph ℂ ℂ) :=
  (planeChart hd a).trans (neck u)

theorem productChart_time (hd : 3 ≤ d) (u : OpenPartialHomeomorph ℂ ℂ)
    (hu : ∀ x ∈ u.source, (u x) ^ 2 = deform d a x)
    {x : Pencil d a} (hx : x ∈ (productChart hd a u).source) :
    time x = (productChart hd a u x).1 * (productChart hd a u x).2 :=
  (affine_time hx.1).trans (neck_eq hu (z := affinePair x) hx.2).symm

/-- Compactness in the projective direction is needed to use one small
parameter disk on the entire exterior, including points at infinity. -/
theorem time_proper (hd : 3 ≤ d) (a : ℂ) : IsProperMap (time (d := d) (a := a)) := by
  have hc := closed_locus (pencil d a) (pencil_continuous d a) (pencil_hom hd a)
  exact isProperMap_fst_of_compactSpace.comp hc.isProperMap_subtypeVal

theorem pencil_t4 (hd : 3 ≤ d) (a : ℂ) : T4Space (Pencil d a) := by
  have hc := closed_locus (pencil d a) (pencil_continuous d a) (pencil_hom hd a)
  exact hc.isClosedEmbedding_subtypeVal.t4Space

/-- The exceptional point maps to the centre of the bidisk. -/
theorem vertex_zero (hd : 3 ≤ d) (u : OpenPartialHomeomorph ℂ ℂ)
    (hu : a ∈ u.source) (hz : u a = 0) {x : Pencil d a} (hv : x.val.2 = vertex a) :
    x ∈ (productChart hd a u).source ∧ productChart hd a u x = 0 := by
  have h : InChart x.val.2 1 := hv.symm ▸ affine_in (a, a)
  have he : affinePair x = (a, a) := by
    unfold affinePair
    rw [hv]
    change (normVec 1 (CP.proj (planeVec (a, a))) 2,
      normVec 1 (CP.proj (planeVec (a, a))) 0) = _
    rw [affine_norm]
    rfl
  refine ⟨⟨h, ?_⟩, ?_⟩
  · change affinePair x ∈ (neck u).source
    rw [he]
    exact ⟨hu, hu⟩
  · change neck u (affinePair x) = 0
    rw [he, neck_apply]
    simp [hz]

end SectionConjecture.LogBound.PlaneAnchor.Fermat
