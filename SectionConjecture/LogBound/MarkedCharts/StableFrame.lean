import OAI.NumberTheory.Transcendence.Groups.Group.Localization
import OAI.NumberTheory.Transcendence.Modularity.Stable
import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.ClosingPaths
import Mathlib.Analysis.Normed.Ring.Units
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.NumberTheory.Padics.PadicIntegers
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.NhdsWithin

/-!
# One rational frame for all arithmetic transports

For #2720 and trmark 7–31. First conjugate the compact anchor image into
the dyadic integral group. Approximation in its open coset gives a rational
frame for the same lattice. Closing paths supply the result simultaneously
for all routes, independently of the later marking level.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.MarkedCharts

open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems Matrix

variable {I : Type} [Fintype I] [DecidableEq I]

/-- A dyadic basis can be replaced by a rational one spanning the same
lattice. The integral change of basis acts on the right. -/
theorem rational_frame (u : GL I ℚ_[2]) :
    ∃ b : GL I ℚ, ∃ k : GL I ℤ_[2],
      GeneralLinearGroup.map (algebraMap ℚ ℚ_[2]) b =
        u * GeneralLinearGroup.map (algebraMap ℤ_[2] ℚ_[2]) k := by
  let σ := algebraMap ℤ_[2] ℚ_[2]
  let τ := algebraMap ℚ ℚ_[2]
  have ho : IsOpen {C : Matrix I I ℤ_[2] | IsUnit C} := by
    simp only [Matrix.isUnit_iff_isUnit_det]
    exact (Units.isOpen (R := ℤ_[2])).preimage continuous_id.matrix_det
  have emb : Topology.IsOpenEmbedding (fun C : Matrix I I ℤ_[2] => C.map σ) :=
    (PadicInt.isOpenEmbedding_coe (p := 2)).matrix_map
  let V := (fun C : Matrix I I ℤ_[2] => C.map σ) '' {C | IsUnit C}
  have hv : IsOpen V := emb.isOpenMap _ ho
  let S := (fun A : Matrix I I ℚ_[2] => (u⁻¹).val * A) ⁻¹' V
  have hs : IsOpen S := hv.preimage (continuous_const.mul continuous_id)
  have hu : u.val ∈ S := by
    refine ⟨1, isUnit_one, ?_⟩
    change (1 : Matrix I I ℤ_[2]).map σ = (u⁻¹).val * u.val
    rw [Matrix.map_one _ (map_zero σ) (map_one σ), Units.inv_mul]
  have dense : DenseRange (fun B : Matrix I I ℚ => B.map τ) :=
    DenseRange.piMap (fun _ : I => DenseRange.piMap fun _ : I => Padic.denseRange_ratCast 2)
  obtain ⟨B, C, ⟨k, rfl⟩, hk⟩ := dense.exists_mem_open hs ⟨u.val, hu⟩
  have he : B.map τ = (u * GeneralLinearGroup.map σ k).val := by
    change k.val.map σ = (u⁻¹).val * B.map τ at hk
    change B.map τ = u.val * k.val.map σ
    rw [hk, ← Matrix.mul_assoc, Units.mul_inv, Matrix.one_mul]
  have hB : IsUnit B := by
    rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
    have hd : τ B.det ≠ 0 := by
      rw [RingHom.map_det, RingHom.mapMatrix_apply, he]
      exact (u * GeneralLinearGroup.map σ k).det_ne_zero
    exact fun h => hd (by rw [h, map_zero])
  obtain ⟨b, rfl⟩ := hB
  exact ⟨b, k, Units.ext he⟩

private theorem integral_unit (g : GL I ℚ_[2]) (h : ∀ i j, ‖g.val i j‖ ≤ 1)
    (hi : ∀ i j, ‖g⁻¹.val i j‖ ≤ 1) :
    ∃ a : GL I ℤ_[2], GeneralLinearGroup.map (algebraMap ℤ_[2] ℚ_[2]) a = g := by
  apply Groups.exists_GL_map _ Subtype.val_injective
  rintro (⟨(_|_), i, j⟩)
  · exact ⟨⟨_, h i j⟩, rfl⟩
  · exact ⟨⟨_, hi i j⟩, rfl⟩

private theorem stable_at_anchor {H : Hall} (X : ArithmeticSystem 2 H I) :
    ∃ u : GL I ℚ_[2], ∀ r : H.Anchor, ∃ a : GL I ℤ_[2],
      GeneralLinearGroup.map (algebraMap ℤ_[2] ℚ_[2]) a = u⁻¹ * X.onAnchor r * u := by
  let ρ := (Units.coeHom _).comp X.onAnchor
  have hc : IsCompact (Set.range ρ) :=
    isCompact_range (Units.continuous_val.comp (X.continuous_tr H.zero H.zero))
  obtain ⟨u, hu⟩ := Modularity.exists_small_conjugate ρ hc
  refine ⟨u, fun r => integral_unit _ (hu r) ?_⟩
  have inv : (u⁻¹ * X.onAnchor r * u)⁻¹ = u⁻¹ * X.onAnchor r⁻¹ * u := by
    rw [map_inv, _root_.mul_inv_rev, _root_.mul_inv_rev, inv_inv, mul_assoc]
  rw [inv]
  exact hu r⁻¹

/-- The ordered inputs can be placed in one rational frame in which every
arithmetic transport is dyadically integral. The frame is independent of
the two endpoints, the route and the reduction level. -/
theorem exists_stable_frame {H : Hall} (X : ArithmeticSystem 2 H I) :
    ∃ b : GL I ℚ, ∀ (s t : H.Mark) (r : H.Route (H.loc s) (H.loc t)),
      ∃ g : GL I ℤ_[2],
        GeneralLinearGroup.map (algebraMap ℚ ℚ_[2]) b *
          GeneralLinearGroup.map (algebraMap ℤ_[2] ℚ_[2]) g =
        X.tr s t r * GeneralLinearGroup.map (algebraMap ℚ ℚ_[2]) b := by
  obtain ⟨u, hu⟩ := stable_at_anchor X
  obtain ⟨b, k, hb⟩ := rational_frame u
  refine ⟨b, fun s t r => ?_⟩
  obtain ⟨a, ha⟩ := hu (H.moor s t r)
  rw [X.onAnchor_moor] at ha
  refine ⟨k⁻¹ * a * k, ?_⟩
  rw [hb, map_mul, map_mul, map_inv, ha]
  simp only [mul_assoc, mul_inv_cancel_left]

end SectionConjecture.LogBound.MarkedCharts
