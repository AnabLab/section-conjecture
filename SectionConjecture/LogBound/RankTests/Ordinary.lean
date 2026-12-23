import SectionConjecture.LogBound.ScalarCopy.Internal

/-!
# Ordinary coordinates for restricted bands

Lemma 17.1. A group test with integral column coordinates becomes
the corresponding matrix on complex words after taking both copies.
The parametrization need only identify the tested subgroup.
-/

open OAI.AlgebraicGeometry.ZilberPink
open OAI.NumberTheory.Transcendence.PeriodBounds
open Nonstandard Grid ValuedLattice
open scoped Alphabet
open Filter Topology

namespace SectionConjecture.LogBound.RankTests

noncomputable section

open OAI.NumberTheory.Transcendence PeriodBounds Groups
open DigitWindows ScalarCopy Register Ranks

variable {A D T : Type} [AddCommGroup A] {K : Region}
variable {X : AddSubgroup A}

/-- Parametrize both copies of a restriction by the same ordinary
basis, with the two real parts in their original order. -/
def basis (g : Columns D K ≃+ X) : CTag D K ≃+ X.prod X :=
  (AddEquiv.ofBijective (stereo (AddMonoidHom.id (Columns D K)))
    (stereo_bij (AddEquiv.refl (Columns D K)))).symm.trans
    ((g.prodCongr g).trans (X.prodEquiv X).symm)

variable [Fintype D]

/-- The ordinary matrix square. No choice of basis of a complement
is required. -/
theorem square (p : A ≃+ Columns T K) (g : Columns D K ≃+ X)
    (F : Matrix T D ℤ) (h : ∀ x, p (g x).val = mv F x) :
    (stereo p.toAddMonoidHom).comp
      ((X.prod X).subtype.comp (basis g).toAddMonoidHom) = copZ K F := by
  apply AddMonoidHom.ext
  intro x
  obtain ⟨⟨y, z⟩, rfl⟩ := (stereo_bij (AddEquiv.refl (Columns D K))).2 x
  let a := AddEquiv.ofBijective (stereo (AddMonoidHom.id (Columns D K)))
      (stereo_bij (AddEquiv.refl (Columns D K)))
  have hb : basis g (a (y, z)) = (X.prodEquiv X).symm (g y, g z) := by
    change ((g.prodCongr g).trans (X.prodEquiv X).symm) (a.symm (a (y, z))) = _
    rw [a.symm_apply_apply]
    rfl
  funext ⟨j, b⟩
  rw [AddMonoidHom.comp_apply, AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom,
    show basis g (stereo (AddEquiv.refl (Columns D K)).toAddMonoidHom (y, z)) =
      _ from hb, copZ_apply, mv_dbl]
  cases b
  · exact congrFun (h y) j
  · exact congrFun (h z) j

end
end SectionConjecture.LogBound.RankTests
