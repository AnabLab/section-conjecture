import SectionConjecture.LogBound.PeriodFlags.JetIntegral
import SectionConjecture.LogBound.PeriodFlags.MonomialStep
import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.ClosingPaths

/-!
# Arithmetic compatibility of signed multiplication

For #2720, trperiod 1139–1157. Lift the arithmetic square to the prescribed
integral matrices before changing coefficients to a digit ring.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PeriodFlags.ProductRelations

open OAI.NumberTheory.Transcendence Groups PeriodBounds MarkedSystems
open Matrix
open scoped Kronecker

/-- Entrywise specialization preserves both signs of the multiplication map. -/
theorem map_stepMatrix {S T : Type} [CommRing S] [CommRing T] (σ : S →+* T) (h m : ℕ) :
    (stepMatrix S h m).map σ = stepMatrix T h m := by
  apply Matrix.ext
  rintro ν ⟨μ, u | i⟩ <;> simp [stepMatrix, apply_ite σ]

/-- At the rational marking this is the prescribed Betti matrix. -/
theorem stepMatrix_rat (h m : ℕ) : stepMatrix ℚ h m = productMatrix h m := by
  apply Matrix.ext
  intro ν p
  have e : ν = step p ↔ ν.exp = (step p).exp :=
    ⟨fun a => congrArg Request.exp a, fun a => Request.ext (congrFun a)⟩
  simp only [stepMatrix, Matrix.of_apply]
  rw [if_congr e rfl rfl]
  rcases p with ⟨μ, u | i⟩
  · cases u
    by_cases he : ν.exp = μ.exp <;> simp [productMatrix, he]
  · by_cases he : ν.exp = μ.exp + Pi.single i 1 <;> simp [productMatrix, he]

variable {h m : ℕ}

/-- Mapping both sides of the square is the same as mapping the three
transport matrices. This works in both directions for the dyadic lift. -/
private theorem map_step_square_iff {S T : Type} [CommRing S] [CommRing T] (σ : S →+* T)
    (g : GL (Request h (m + 1)) S) (p : GL (Request h m) S) (a : GL (Unit ⊕ Fin h) S) :
    ((g.val * stepMatrix S h m).map σ =
      (stepMatrix S h m * (p.val ⊗ₖ a.val)).map σ) ↔
    (GeneralLinearGroup.map σ g).val * stepMatrix T h m =
      stepMatrix T h m * ((GeneralLinearGroup.map σ p).val ⊗ₖ
        (GeneralLinearGroup.map σ a).val) := by
  have tensor : (p.val ⊗ₖ a.val).map σ =
      (GeneralLinearGroup.map σ p).val ⊗ₖ (GeneralLinearGroup.map σ a).val :=
    congrArg Units.val (map_glTens σ p a)
  rw [Matrix.map_mul, Matrix.map_mul, map_stepMatrix, tensor,
    show g.val.map σ = (GeneralLinearGroup.map σ g).val from rfl]

variable {G H : Hall} {A : Panel 2 H (Unit ⊕ Fin h)}
    {P : Panel 2 H (Request h m)} {Q : Panel 2 H (Request h (m + 1))}
    (r : Pass G H) (f : (P.tensor A).Map Q) (hf : f.β = productMatrix h m)
    (hQ : (Q.pull r).toArithmeticSystem.Integral)
    (hP : (P.pull r).toArithmeticSystem.Integral)
    (hA : (A.pull r).toArithmeticSystem.Integral)
    (v w : G.Mark) (q : G.Route (G.loc v) (G.loc w))

include hf in
/-- The arithmetic square of one multiplication step descends to the
integral lattices on the chosen desk. -/
theorem step_trZ :
    (hQ.trZ v w q).val * stepMatrix ℤ_[2] h m =
      stepMatrix ℤ_[2] h m * ((hP.trZ v w q).val ⊗ₖ (hA.trZ v w q).val) := by
  apply Matrix.map_injective (f := algebraMap ℤ_[2] ℚ_[2]) Subtype.val_injective
  apply (map_step_square_iff (algebraMap ℤ_[2] ℚ_[2])
    (hQ.trZ v w q) (hP.trZ v w q) (hA.trZ v w q)).mpr
  rw [hQ.up_trZ, hP.up_trZ, hA.up_trZ]
  have sq := f.ar (r.lift v) (r.lift w) (r.sendLift v w q)
  rw [hf, ← stepMatrix_rat, map_stepMatrix] at sq
  exact sq

include hf in
/-- A single arithmetic route commutes with signed multiplication after
reduction, even when the coefficient ring has zero divisors. -/
theorem map_step_trZ {S : Type} [CommRing S] (σ : ℤ_[2] →+* S) :
    (GeneralLinearGroup.map σ (hQ.trZ v w q)).val * stepMatrix S h m =
      stepMatrix S h m * ((GeneralLinearGroup.map σ (hP.trZ v w q)).val ⊗ₖ
        (GeneralLinearGroup.map σ (hA.trZ v w q)).val) := by
  apply (map_step_square_iff σ (hQ.trZ v w q) (hP.trZ v w q) (hA.trZ v w q)).mp
  rw [step_trZ r f hf hQ hP hA v w q]

end SectionConjecture.LogBound.PeriodFlags.ProductRelations
