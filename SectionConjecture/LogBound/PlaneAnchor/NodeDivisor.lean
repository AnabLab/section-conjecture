import SectionConjecture.LogBound.PlaneAnchor.NodeOrdinate
import OAI.NumberTheory.Transcendence.Geo.Ideal.Line

/-! # Cutting out the fibre above a node value

For a node of abscissa r, the equation s₂ − r s₁ cuts a divisor contained
in the affine chart. On that chart the same ideal has equation x − r.
This identifies the divisor on which the derivative test is used in the
degree count, including all points other than the labelled branches.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.JoiningSection.Nodes

open AlgebraicGeometry AlgebraicGeometry.Scheme.IdealSheafData RowSelection

variable {C : SchFT ℂ} {P Q : C.ratPt} {n : ℕ}
  {J : JoiningSection C P Q n} [Fintype J.ι]
  {c d : (Fin n → J.ι) → ℂ}
  (h : (J.L ^ n).Generates (J.planeTriple c d))

/-- The local parameter at every point of this fibre. -/
def parameter (e : Label h) := J.movingRatio c d - C.π.spCoord (coords h e 0)

theorem parameter_regular (e : Label h) :
    C.X.RegOn (J.movingChart c) (parameter h e) := by
  intro x hx
  exact ((J.planeSection_regular d x).mul_rinv (J.planeSection_regular c x)
    (Scheme.isUnit_of_mem_unitOpen hx)).sub (C.π.regAt_spCoord _ _)

theorem parameter_zero (e : Label h) (x : C.ratPt) :
    x.val.eval (parameter h e) = 0 ↔ x.val.eval (J.movingRatio c d) = coords h e 0 := by
  rw [parameter, map_sub, Scheme.Hom.eval_spCoord, x.property, Sp.toRingHom_pt,
    RingHom.id_apply, sub_eq_zero]

theorem parameter_raw (e : Label h) (x : C.ratPt) (v : C.π.Tangent x.val) :
    v.raw (parameter h e) = v.raw (J.movingRatio c d) := by
  rw [parameter, Scheme.Hom.Tangent.raw_sub, Scheme.Hom.spCoord_def,
    Scheme.Hom.Tangent.raw_base, sub_zero]

/-- The global equation and the local test on the affine chart. -/
structure Cut (e : Label h) (I : C.X.IdealSheafData) : Prop where
  inside : (I.support : Set C.X) ⊆ (J.movingChart c : Set C.X)
  stalk : ∀ x ∈ J.movingChart c, I.stalk x = Ideal.span {parameter h e x}

variable {h}

theorem Cut.mem {e : Label h} {I : C.X.IdealSheafData} (H : Cut h e I) (x : C.ratPt) :
    x.val.support ∈ I.support ↔ x.val.support ∈ J.movingChart c ∧
      x.val.eval (J.movingRatio c d) = coords h e 0 := by
  have iff (hx : x.val.support ∈ J.movingChart c) :
      x.val.support ∈ I.support ↔ x.val.eval (J.movingRatio c d) = coords h e 0 := by
    rw [← parameter_zero h e, mem_support_iff_stalk_ne_top, H.stalk _ hx, Ne,
      Ideal.span_singleton_eq_top, ← isUnit_map_iff x.val.evalOs, ← Scheme.pt.eval_def,
      isUnit_iff_ne_zero, not_ne_iff]
  exact ⟨fun hi => ⟨H.inside hi, (iff (H.inside hi)).mp hi⟩, fun ⟨hx, hy⟩ => (iff hx).mpr hy⟩

variable (h) (T : Tests J c d) (V : Vertical J c d)

include V in
theorem exists_cut (e : Label h) : ∃ I, Cut h e I := by
  let r := coords h e 0
  let s := J.planeSection d - C.π.spCoord r * J.planeSection c
  have hr : (J.L ^ n).Reg s := fun x =>
    (J.planeSection_regular d x).sub
      ((J.planeSection_regular c x).left_mul' (C.π.regAt_spCoord r x))
  obtain ⟨I, hI⟩ := exists_ideal_line hr
  refine ⟨I, ?_, ?_⟩
  · intro x hx
    by_contra hout
    obtain ⟨y, hy, hy'⟩ := SFT.exists_ratPt_mem (X := C)
      (show ((I.support : Set C.X) ∩ (J.movingChart c : Set C.X)ᶜ).Nonempty from
        ⟨x, hx, hout⟩)
      (I.support.isClosed.inter (J.movingChart c).isOpen.isClosed_compl).isLocallyClosed
    have hc : y.val.eval (J.planeSection c) = 0 := by
      change y.val.support ∉ C.X.unitOpen (J.planeSection c) at hy'
      rwa [(J.planeSection_regular c).mem_unitOpen, ← isUnit_map_iff y.val.evalOs,
        ← Scheme.pt.eval_def, isUnit_iff_ne_zero, not_ne_iff] at hy'
    change y.val.support ∈ I.support at hy
    rw [mem_support_iff_stalk_ne_top, hI, Ne, Ideal.span_singleton_eq_top,
      ← isUnit_map_iff y.val.evalOs, ← Scheme.pt.eval_def, isUnit_iff_ne_zero, not_ne_iff,
      show s = J.planeSection d - C.π.spCoord r * J.planeSection c from rfl,
      map_sub, map_mul, hc, mul_zero, sub_zero] at hy
    exact V.centre y hc hy
  · intro x hx
    have hu : IsUnit (J.planeSection c x) := Scheme.isUnit_of_mem_unitOpen hx
    have eq : s x = J.planeSection c x * parameter h e x := by
      change J.planeSection d x - C.π.spCoord r x * J.planeSection c x =
        J.planeSection c x *
          (J.planeSection d x * C.X.rinv (J.planeSection c) x - C.π.spCoord r x)
      rw [mul_sub, mul_left_comm, Scheme.mul_rinv hu, mul_one, mul_comm (C.π.spCoord r x)]
    rw [hI, eq, Ideal.span_singleton_mul_left_unit hu]

include T V in
theorem tangent_on_cut (e : Label h) {I : C.X.IdealSheafData} (H : Cut h e I)
    (x : C.ratPt) (hx : x.val.support ∈ I.support) :
    ∃ v : C.π.Tangent x.val, v.raw (parameter h e) ≠ 0 := by
  obtain ⟨v, hv⟩ := unramified h T V e ⟨x, (H.mem x).mp hx⟩
  exact ⟨v, by rw [parameter_raw]; exact hv⟩

end SectionConjecture.LogBound.PlaneAnchor.JoiningSection.Nodes
