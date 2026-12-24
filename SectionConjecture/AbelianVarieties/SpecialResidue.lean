import SectionConjecture.AbelianVarieties.GoodReduction
import OAI.NumberTheory.Transcendence.Deep.Integral.Roots
import OAI.NumberTheory.Transcendence.Deep.RZ.Basic

/-!
# Residue fields of the geometric special fibre

In draft §4 (`splitlocal.tex`, lines 15–23), `U` is the Tate module of the geometric special
fibre. The map `residueMap hW` used for reduction factors through `specialGeometric O`, the
map used to define the p-rank.
-/

namespace SectionConjecture

open IsLocalRing

open OAI.NumberTheory.Transcendence

variable {k : Type} [Field k] {O : ValuationSubring k}
  {Ω : Type} [Field Ω] [Algebra k Ω] {W : ValuationSubring Ω}

/-- The residue map from `O` to `κ(W)` factors through the geometric special point of `O`. -/
theorem exists_residueMap_factor [IsAlgClosed Ω] (hW : W.comap (algebraMap k Ω) = O) :
    ∃ ι : AlgebraicClosure (ResidueField O) →+* ResidueField W,
      ι.comp (specialGeometric O) = residueMap hW := by
  have := (Deep.aic_val W).residueField
  have := (RZ.local_iff (algebraMap k Ω) (integralMap hW) (fun _ => rfl)).mpr hW
  let : Algebra (ResidueField O) (ResidueField W) :=
    (ResidueField.map (integralMap hW)).toAlgebra
  let ι : AlgebraicClosure (ResidueField O) →ₐ[ResidueField O] ResidueField W := IsAlgClosed.lift
  exact ⟨ι.toRingHom, RingHom.ext fun x => ι.commutes (residue O x)⟩

end SectionConjecture
