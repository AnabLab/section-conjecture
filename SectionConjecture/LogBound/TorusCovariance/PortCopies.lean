import SectionConjecture.LogBound.TorusCovariance.Port
import SectionConjecture.LogBound.ScalarGates.RelativeBlocks

/-!
# Copying an ordinary port on the prepared registers

Pojunction 146–164. Put the passive labels first to apply the block
identities for the basic step and the two changes of marking, then
restore the order with the jet first.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.TorusCovariance

open OAI.NumberTheory.Transcendence.PadicSchanuel
open Polylogarithm TorusActions Matrix
open scoped Kronecker

variable {s : Shape} {n : ℕ} [NeZero n]
    {X Y Z : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    [Fintype Z] [DecidableEq Z]

/-- Extend the action on X over arbitrary passive labels Z, then
identify the product with the prescribed terminal alphabet Y. -/
theorem Route.port_copies
    (p : GL s.Wire (ZMod n) →* Equiv.Perm X)
    (q : GL s.Wire (ZMod n) →* Equiv.Perm Y)
    (e : X × Z ≃ Y) (he : ∀ g x z, q g (e (x, z)) = e (p g x, z))
    (v : AbsoluteValue ℂ ℝ) (c : s.Code) (D : ℕ)
    {i : s.Q} {y z : s.Q → ℂˣ} (A : Route n i y z) (a : Endpoint n y) (b : Endpoint n z) :
    let f := (Equiv.prodAssoc (Fin D) X Z).trans ((Equiv.refl (Fin D)).prodCongr e)
    (A.port q v c D a b).val =
      Matrix.reindex f f ((A.port p v c D a b).val ⊗ₖ (1 : Matrix Z Z ℂ)) := by
  intro f
  let d := e.symm.trans (Equiv.prodComm X Z)
  have act (g : GL s.Wire (ZMod n)) (u : Y) : d (q g u) = ((d u).1, p g (d u).2) := by
    obtain ⟨⟨x, t⟩, rfl⟩ := e.surjective u
    simp [he, d]
  have blocks : FrequencySlots.Blocks (FrequencySlots.Blocks.step d D)
      (A.port q v c D a b).val (A.port p v c D a b).val := by
    simp only [port, Units.val_mul]
    exact ((extra_blocks act D _ _).mul (basic_blocks v c D A act)).mul
      (extra_inv_blocks act D _ _)
  apply Matrix.ext
  intro u w
  obtain ⟨⟨x, r⟩, rfl⟩ := f.surjective u
  obtain ⟨⟨y, t⟩, rfl⟩ := f.surjective w
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply,
    Matrix.kronecker_apply, Matrix.one_apply, mul_ite, mul_one, mul_zero]
  exact blocks r t x y

end SectionConjecture.LogBound.TorusCovariance
