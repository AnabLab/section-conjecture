import SectionConjecture.LogBound.PlaneAnchor.PlacedCylinder
import OAI.NumberTheory.Transcendence.Geo.An.CP

/-!
# A common neighbourhood inside the waist cylinders

For trperiod, Lemma `lem:gen`, C2.13 of #2721, the cuts are fixed first.
There is then a single open neighbourhood of the node in the projective
plane whose part on each nearby fibre lies in the cylinder.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.Node

open Filter Topology Set
open scoped unitInterval

variable {S G : Type} [NormedAddCommGroup S] [NormedSpace ℂ S]
  [NormedAddCommGroup G] [NormedSpace ℂ G]
  {F : Pencil S G} {p : S} {a : S → ℂ × ℂ} {C : Chart S G} {g : G}

/-- The same open neighbourhood of the node in the original plane works
on every nearby fibre, for any two prescribed nonzero cuts. -/
theorem Chart.At.rim_patch (hc : C.At F p a g) {u v : ℂ} (hu : u ≠ 0) (hv : v ≠ 0) :
    ∃ V : Set (ℂ × ℂ), IsOpen V ∧ a p ∈ V ∧
      ∀ᶠ y in 𝓝 (p, g, (0 : ℂ)), ∀ x : F.fibre y, x.val ∈ V → x.val ∈ C.patch F y u v := by
  have hnode : C.xy ((p, g, 0), 0) = a p := hc.face.self_of_nhds.1
  have h0 : C.uv ((p, g, 0), a p) = 0 := by
    rw [← hnode]
    exact hc.right.self_of_nhds
  have h₁ : ‖(C.uv ((p, g, 0), a p)).1‖ < ‖u‖ := by
    simpa [h0] using norm_pos_iff.mpr hu
  have h₂ : ‖(C.uv ((p, g, 0), a p)).2‖ < ‖v‖ := by
    simpa [h0] using norm_pos_iff.mpr hv
  have eu := hc.forward.continuousAt.fst.norm.eventually (gt_mem_nhds h₁)
  have ev := hc.forward.continuousAt.snd.norm.eventually (gt_mem_nhds h₂)
  obtain ⟨U, hU, W, hW, hw⟩ := mem_nhds_prod_iff.mp (hc.left.and (eu.and ev))
  obtain ⟨V, sub, ho, ha⟩ := mem_nhds_iff.mp hW
  refine ⟨V, ho, ha, ?_⟩
  filter_upwards [hU] with y hy x hx
  obtain ⟨hxy, hxu, hxv⟩ := hw (a := (y, x.val)) ⟨hy, sub hx⟩
  exact ⟨x.property, hxy, le_of_lt hxu, le_of_lt hxv⟩

/-- In particular any cylinder parametrizing the patch, on any sheet,
contains the entire nearby part of the affine zero locus. -/
theorem Chart.At.rim_lift (hc : C.At F p a g) {u v : ℂ} (hu : u ≠ 0) (hv : v ≠ 0) :
    ∃ V : Set (ℂ × ℂ), IsOpen V ∧ a p ∈ V ∧
      ∀ᶠ y in 𝓝 (p, g, (0 : ℂ)), ∀ {f : C(I × Circle, ℂ × ℂ)} (m : C.Cylinder F y u v f),
        ∀ x : F.fibre y, x.val ∈ V → x ∈ range m.lift := by
  obtain ⟨V, ho, ha, h⟩ := hc.rim_patch hu hv
  refine ⟨V, ho, ha, ?_⟩
  filter_upwards [h] with y hy f m x hx
  rw [m.lift_range]
  exact hy x hx

open AlgebraicGeometry OAI.NumberTheory.Transcendence.Analytic

/-- The affine coordinates of a projective point in the middle chart are
in the order X, Y, while its homogeneous vector is in the order Y, Z, X. -/
theorem projective_rim {V : Set (ℂ × ℂ)} {w : ℂ × ℂ} (ho : IsOpen V) (hw : w ∈ V) :
    ∃ O : Set ((PSpace (Fin 3)).pt ℂ), IsOpen O ∧
      (∀ z, PSpace.Rep z ![w.2, 1, w.1] → z ∈ O) ∧
      (∀ z ∈ O, PSpace.InChart z 1) ∧
      ∀ z ∈ O, ∀ x : ℂ × ℂ, PSpace.Rep z ![x.2, 1, x.1] → x ∈ V := by
  let affine (z : (PSpace (Fin 3)).pt ℂ) := (PSpace.normVec 1 z 2, PSpace.normVec 1 z 0)
  have read {z : (PSpace (Fin 3)).pt ℂ} {x : ℂ × ℂ} (h : PSpace.Rep z ![x.2, 1, x.1]) :
      PSpace.InChart z 1 ∧ affine z = x := by
    have hi : PSpace.InChart z 1 := h.inChart_iff.mpr isUnit_one
    have e : (1 : ℂ) • PSpace.normVec 1 z = ![x.2, 1, x.1] := h.smul_normVec hi
    rw [one_smul] at e
    exact ⟨hi, Prod.ext (congrFun e 2) (congrFun e 0)⟩
  refine ⟨{z | PSpace.InChart z 1 ∧ affine z ∈ V}, ?_, ?_, fun _ h => h.1, ?_⟩
  · rw [isOpen_iff_eventually]
    intro z hz
    have h := (CP.regAt_normVec (k := .hol) hz.1).continuousAt
    have ha : ContinuousAt affine z :=
      ((continuous_apply 2).continuousAt.comp h).prodMk
        ((continuous_apply 0).continuousAt.comp h)
    exact (CP.eventually_inChart hz.1).and (ha.eventually (ho.eventually_mem hz.2))
  · intro z h
    exact ⟨(read (x := w) h).1, (read (x := w) h).2.symm ▸ hw⟩
  · intro z hz x h
    rw [← (read (x := x) h).2]
    exact hz.2

end SectionConjecture.LogBound.PlaneAnchor.Node
