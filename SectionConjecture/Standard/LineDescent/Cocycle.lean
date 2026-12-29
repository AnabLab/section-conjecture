import Mathlib.AlgebraicGeometry.AffineScheme
import OAI.AlgebraicGeometry.FunctionFieldBSD.CoherentSheaves.Pic

/-!
# Describing line bundles by transition functions

A choice of frames gives a cocycle of regular functions on the overlaps. Conversely the
cocycle determines the Picard class, and any such cocycle gives a line bundle. The functions
here are families of germs, with regularity required only on the indicated opens.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory OAI.NumberTheory.Transcendence
open Filter Topology

namespace SectionConjecture.RelPic.LineDescent

variable {X Y : Scheme.{0}} {ι : Type} {U : ι → X.Opens} {c : ι → ι → X.Raw}

/-- Transition functions for frames on a cover. -/
structure Cocycle (U : ι → X.Opens) (c : ι → ι → X.Raw) : Prop where
  cover (x : X) : ∃ i, x ∈ U i
  reg (i j) : X.RegOn (U i ⊓ U j : X.Opens) (c i j)
  self (i) (x : X) : x ∈ U i → c i i x = 1
  comp (i j k) (x : X) : x ∈ U i → x ∈ U j → x ∈ U k → c i j x * c j k x = c i k x

/-- Frames of a line bundle with given transition functions. -/
structure Frames (U : ι → X.Opens) (c : ι → ι → X.Raw) (L : X.Line) (u : ι → X.Rawˣ) : Prop where
  reg (i) : L.RegOn (U i) (u i).val
  ratio (i j) (x : X) : x ∈ U i → x ∈ U j → (u i).val x * c i j x = (u j).val x

private lemma inv_mul_apply (u : X.Rawˣ) (x : X) :
    (u⁻¹).val x * u.val x = 1 := congrFun (Units.inv_mul u) x

/-- Construct a line bundle by using one of the frames as a basis at each point. -/
theorem Cocycle.exists_frames (h : Cocycle U c) :
    ∃ (L : X.Line) (u : ι → X.Rawˣ), Frames U c L u := by
  choose a ha using h.cover
  let u (i : ι) : X.Rawˣ := LineBundle.unitize fun x ↦ c (a x) i x
  have hu (i) (x : X) (hi : x ∈ U i) : (u i).val x = c (a x) i x := by
    apply LineBundle.unitize_apply
    exact IsUnit.of_mul_eq_one _ ((h.comp _ _ _ x (ha x) hi (ha x)).trans (h.self _ x (ha x)))
  have hr (i j) (x : X) (hi : x ∈ U i) (hj : x ∈ U j) :
      (u i).val x * c i j x = (u j).val x := by
    rw [hu i x hi, hu j x hj, h.comp _ _ _ x (ha x) hi hj]
  let A : LineBundle.Atlas X.𝒪 :=
    { Frame := fun x v ↦ ∃ i, x ∈ U i ∧ u i = v
      eventually := by
        rintro x _ ⟨i, hi, rfl⟩
        exact ((U i).isOpen.eventually_mem hi).mono fun y hy ↦ ⟨i, hy, rfl⟩
      cover := fun x ↦ ⟨u (a x), a x, ha x, rfl⟩
      compat := by
        rintro x _ _ ⟨i, hi, rfl⟩ ⟨j, hj, rfl⟩
        refine X.regAt_𝒪.mpr ((h.reg i j x ⟨hi, hj⟩).congr ?_)
        filter_upwards [(U i).isOpen.eventually_mem hi, (U j).isOpen.eventually_mem hj]
          with y hy hy'
        change c i j y = ((u i)⁻¹).val y * (u j).val y
        rw [← hr i j y hy hy', ← mul_assoc, inv_mul_apply, one_mul] }
  exact ⟨A.line, u, fun i _ hi ↦ A.regAt_line ⟨i, hi, rfl⟩, hr⟩

/-- Two systems of frames with the same transition functions give the same Picard class. -/
theorem Frames.pic_eq {L M : X.Line} {u v : ι → X.Rawˣ}
    (hu : Frames U c L u) (hv : Frames U c M v) (cov : ∀ x, ∃ i, x ∈ U i) :
    X.pic L = X.pic M := by
  choose a ha using cov
  let w : X.Rawˣ :=
    { val := fun x ↦ ((u (a x))⁻¹ * v (a x)).val x
      inv := fun x ↦ ((v (a x))⁻¹ * u (a x)).val x
      val_inv := funext fun x ↦ congrFun (Units.mul_inv ((u (a x))⁻¹ * v (a x))) x
      inv_val := funext fun x ↦ congrFun (Units.inv_mul ((u (a x))⁻¹ * v (a x))) x }
  have hw (i) (x : X) (hi : x ∈ U i) : w.val x * (u i).val x = (v i).val x := by
    rw [← hu.ratio _ _ x (ha x) hi, ← hv.ratio _ _ x (ha x) hi, ← mul_assoc]
    change ((u (a x))⁻¹).val x * (v (a x)).val x * _ * _ = _
    rw [mul_right_comm _ _ ((u (a x)).val x), inv_mul_apply, one_mul]
  refine X.pic_eq.mpr ⟨w, LineBundle.ext_frame fun x ↦ ?_⟩
  let i := a x
  have hi : x ∈ U i := ha x
  exact ⟨w * u i, LineBundle.regAt_principal_mul.mpr (hu.reg i hi),
    (hv.reg i hi).congr (((U i).isOpen.eventually_mem hi).mono fun y hy ↦ (hw i y hy).symm)⟩

/-- It suffices to lift the transition functions to a cocycle on the target. -/
theorem Frames.exists_picMap {L : X.Line} {u : ι → X.Rawˣ} (h : Frames U c L u)
    (f : X ⟶ Y) {V : ι → Y.Opens} {d : ι → ι → Y.Raw} (hd : Cocycle V d)
    (hU : ∀ i, f ⁻¹ᵁ V i = U i)
    (he : ∀ i j (x : X), x ∈ U i → x ∈ U j → f.rawMap (d i j) x = c i j x) :
    ∃ P : Y.Pic, f.picMap P = X.pic L := by
  obtain ⟨M, v, hv⟩ := hd.exists_frames
  let w (i) := Units.map f.rawMap.toMonoidHom (v i)
  have mem (i) (x : X) : f x ∈ V i ↔ x ∈ U i := by rw [← hU]; rfl
  have hw : Frames U c (f.lineMap M) w := by
    constructor
    · intro i x hx
      exact LineBundle.RegAt.pull f x (hv.reg i ((mem i x).mpr hx))
    · intro i j x hi hj
      rw [← he i j x hi hj]
      exact (map_mul (f.mapOs x) _ _).symm.trans
        (congrArg (f.mapOs x) (hv.ratio i j _ ((mem i x).mpr hi) ((mem j x).mpr hj)))
  refine ⟨Y.pic M, hw.pic_eq h fun x ↦ ?_⟩
  obtain ⟨i, hi⟩ := hd.cover (f x)
  exact ⟨i, (mem i x).mp hi⟩

/-- Every line bundle has a presentation by a cocycle on a finite affine open cover. -/
theorem exists_cocycle [CompactSpace X] (L : X.Line) :
    ∃ (ι : Type) (_ : Finite ι) (U : ι → X.Opens) (c : ι → ι → X.Raw) (u : ι → X.Rawˣ),
      (∀ i, IsAffineOpen (U i)) ∧ Cocycle U c ∧ Frames U c L u := by
  have aux (x : X) : ∃ (U : X.Opens) (u : X.Rawˣ),
      x ∈ U ∧ IsAffineOpen U ∧ L.RegOn U u.val := by
    obtain ⟨u, hu⟩ := L.exists_frame' x
    obtain ⟨V, hx, hV⟩ := hu.exists_regOn
    obtain ⟨U, hU, hxU, hUV⟩ := exists_isAffineOpen_mem_and_subset hx
    exact ⟨U, u, hxU, hU, fun _ hy ↦ hV (hUV hy)⟩
  choose V v hmem ha hv using aux
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover
    (fun i ↦ (V i : Set X)) (fun i ↦ (V i).isOpen)
    (fun x _ ↦ Set.mem_iUnion.mpr ⟨x, hmem x⟩)
  let u : t → X.Rawˣ := fun i ↦ v i
  let c (i j : t) : X.Raw := ((u i)⁻¹).val * (u j).val
  refine ⟨t, inferInstance, fun i ↦ V i, c, u, fun i ↦ ha i, ⟨?_, ?_, ?_, ?_⟩,
    fun i ↦ hv i, ?_⟩
  · intro x
    obtain ⟨i, hi, hx⟩ := Set.mem_iUnion₂.mp (ht (Set.mem_univ x))
    exact ⟨⟨i, hi⟩, hx⟩
  · intro i j x hx
    exact (hv i hx.1).frame_iff'.mp (hv j hx.2)
  · intro i x _
    exact inv_mul_apply (u i) x
  · intro i j k x _ _ _
    exact congrFun (show c i j * c j k = c i k by
      unfold c
      rw [mul_assoc, Units.mul_inv_cancel_left]) x
  · intro i j x _ _
    exact congrFun (Units.mul_inv_cancel_left (u i) (u j).val) x

end SectionConjecture.RelPic.LineDescent
