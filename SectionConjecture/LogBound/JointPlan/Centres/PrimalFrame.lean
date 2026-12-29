import OAI.AlgebraicGeometry.ZilberPink.Transport.HodgeAssignment

/-!
# Character labels of a full dyadic frame

Trmark 343–404 and basischange, Lemma camaps. The coordinate of a
character in a primal frame is its pullback. The system acting on
the character columns therefore uses the dual frame, on the same
level and tuple. Take the relative frame before the two copies.
-/

set_option autoImplicit false

noncomputable section
namespace SectionConjecture.LogBound.JointPlan.ProbeProducts

open OAI.AlgebraicGeometry.ZilberPink Grid Transport
open OAI.NumberTheory.Transcendence PeriodBounds DigitWindows Matrix

variable {I : Type} [Fintype I] [DecidableEq I] (K : Region)

/-- Coordinates of a character in the basis with columns B.
A character pulls back along B, hence the inverse in the dual action. -/
def frameLabels (B : GL I (Word K)) : AddAut (Columns I K) :=
  contraAdd (Word K) B⁻¹

/-- Compute the change of label coordinates from the nominated
frame to the marked frame at the same level. -/
theorem frameLabels_change (A B : GL I (Word K)) :
    (frameLabels K A).symm.trans (frameLabels K B) = frameLabels K (A⁻¹ * B) := by
  apply AddEquiv.ext
  intro l
  obtain ⟨l, rfl⟩ := (frameLabels K A).surjective l
  rw [AddEquiv.trans_apply, AddEquiv.symm_apply_apply]
  simp only [frameLabels, contraAdd_apply, ← Equiv.Perm.mul_apply, ← map_mul,
    _root_.mul_inv_rev, inv_inv, _root_.mul_assoc, mul_inv_cancel, mul_one]

/-- On either real copy the frame change is exactly the relabelling
of the prepared moving sample, provided the relative matrix is the
integral comparison on this finite level. -/
theorem frameLabels_copy (A B : GL I (Word K)) (x : Smooth I)
    (h : A⁻¹ * B = reduceP K x.moveZ)
    (l : CTag I K) (b : Bool) (i : I) :
    ((frameLabels K A).symm.trans (frameLabels K B)) (fun j => l (j, b)) i =
      renameP K x.moveZ⁻¹ l (i,b) := by
  rw [frameLabels_change, h, frameLabels, contraAdd_apply,
    renameP, map_inv (reduceP K), ccontraAdd_apply, ccontra_eq, mv_dbl, contra_eq]

open Groups

/-- Turn the given coordinate map on the character module into the
primal frame. This uses the additive map on the whole raw module. -/
def primalFrame (e : AddAut (Columns I K)) : GL I (Word K) :=
  let g : LinearMap.GeneralLinearGroup (Word K) (I → Word K) :=
    ⟨e.toAddMonoidHom.toZModLinearMap _, e.symm.toAddMonoidHom.toZModLinearMap _,
      LinearMap.ext fun x => e.apply_symm_apply x,
      LinearMap.ext fun x => e.symm_apply_apply x⟩
  glDual (GeneralLinearGroup.toLin.symm g)⁻¹

/-- When a frame B is expressed on the character system, the
corresponding primal frame is its contragredient. -/
theorem dual_coordinates (B : GL I (Word K)) :
    frameLabels K (glDual B) =
      (GeneralLinearGroup.toLin B).toLinearEquiv.symm.toAddEquiv := by
  apply AddEquiv.ext
  intro v
  rw [frameLabels, contraAdd_apply, contra_eq, inv_inv, glDual_val, transpose_transpose,
    mv_eq_mulVec]
  change B⁻¹.val *ᵥ v = ((GeneralLinearGroup.toLin B)⁻¹).val v
  rw [← map_inv]
  rfl

/-- Recover the original coordinate map without making another
choice of a frame. -/
theorem frameLabels_primal (e : AddAut (Columns I K)) :
    frameLabels K (primalFrame K e) = e := by
  unfold primalFrame
  dsimp only
  rw [dual_coordinates, map_inv, MulEquiv.apply_symm_apply]
  rfl

/-- On the preselected moving module it suffices to compare the
primal level of the actual two coordinate maps. -/
theorem columns_copy (u v : AddAut (Columns I K)) (x : Smooth I)
    (h : (primalFrame K u)⁻¹ * primalFrame K v = reduceP K x.moveZ)
    (l : CTag I K) (b : Bool) (i : I) :
    (u.symm.trans v) (fun j => l (j, b)) i = renameP K x.moveZ⁻¹ l (i,b) := by
  simpa only [frameLabels_primal] using
    frameLabels_copy K (primalFrame K u) (primalFrame K v) x h l b i

/-- Compute the primal frame of a label system given in coordinates
as in `SystemNames.coordinates`. This works on the full dyadic level. -/
theorem primalFrame_coordinates (B : GL I (Word K)) :
    primalFrame K (GeneralLinearGroup.toLin B).toLinearEquiv.symm.toAddEquiv = glDual B := by
  unfold primalFrame
  dsimp only
  apply congrArg (glDual (n := I) (R := Word K))
  apply GeneralLinearGroup.toLin.injective
  rw [map_inv, MulEquiv.apply_symm_apply, inv_eq_iff_eq_inv]
  apply Units.ext
  rfl

/-- On a dual system one recovers the frame on the original
lattice, even when it is used at several named occurrences. -/
theorem primalFrame_dual (B : GL I (Word K)) :
    primalFrame K (GeneralLinearGroup.toLin (glDual B)).toLinearEquiv.symm.toAddEquiv = B := by
  rw [primalFrame_coordinates, glDual_glDual]

/-- The relative frame, in the actual order of the change on labels.
The input matrices F and G act on the character fibres. -/
theorem primalFrame_relative (F G : GL I (Word K)) :
    (primalFrame K (GeneralLinearGroup.toLin F).toLinearEquiv.symm.toAddEquiv)⁻¹ *
      primalFrame K (GeneralLinearGroup.toLin G).toLinearEquiv.symm.toAddEquiv =
      glDual (F⁻¹ * G) := by
  rw [primalFrame_coordinates, primalFrame_coordinates, map_mul, map_inv]

end SectionConjecture.LogBound.JointPlan.ProbeProducts
end
