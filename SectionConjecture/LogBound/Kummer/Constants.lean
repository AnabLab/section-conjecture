import OAI.NumberTheory.Transcendence.Fields.Automorphism
import Mathlib.FieldTheory.AlgebraicClosure
import Mathlib.RingTheory.AlgebraicIndependent.AlgebraicClosure
import SectionConjecture.AbelianVarieties.Tate
import SectionConjecture.LogBound.Kummer.Tate

/-!
# The constant Tate representation over an independent base, §11

An automorphism fixing the relative algebraic closure fixes every
finite torsion group pointwise. Conversely, independence lets us
correct any automorphism by such an automorphism so that it fixes the
parameters. Consequently the action on torsion is unchanged by
adjoining the parameters.
-/

open SAV TauCeti OAI.NumberTheory.Transcendence
open IntermediateField

namespace SectionConjecture.LogBound.Kummer

open Two

noncomputable section

variable {F K : Type} [Field F] [Field K] [Algebra F K]
  (A : AbVar F)

/-- Action of all field automorphisms over the fixed field of definition. -/
def absolute : (K ≃ₐ[F] K) →* AddMonoid.End (A.Point K) where
  toFun g := A.map g.toAlgHom
  map_one' := by ext x; exact A.map_id x
  map_mul' g h := by ext x; exact A.map_comp g.toAlgHom h.toAlgHom x

variable [CharZero F] [IsAlgClosed K]

/-- Torsion descends along the inclusion of the algebraically closed
field of constants by the Lean theorem `PowAPI.desc`. -/
theorem fix_torsion (g : K ≃ₐ[algebraicClosure F K] K) :
    InKernel (absolute A) (g.restrictScalars F) := by
  intro n P hP
  have : IsAlgClosed (algebraicClosure F K) := IsAlgClosure.isAlgClosed F
  let i := (algebraicClosure F K).val
  obtain ⟨Q, _, rfl⟩ := PowAPI.desc A (by positivity : 0 < (2 ^ n : ℕ)) i P hP
  have he : (g.restrictScalars F).toAlgHom.comp i = i :=
    AlgHom.ext fun z => g.commutes z
  change A.map (g.restrictScalars F).toAlgHom _ = _
  rw [← A.map_comp, he]

lemma fixed_parameters {ι : Type} [Finite ι] {a : ι → K} (ha : AlgebraicIndependent F a)
    (g : K ≃ₐ[F] K) :
    ∃ u : K ≃ₐ[adjoin F (Set.range a)] K,
      rep (absolute A) (u.restrictScalars F) = rep (absolute A) g := by
  let D := algebraicClosure F K
  obtain ⟨v, hv⟩ := Fields.exists_auto_ai
    ((ha.map' g.toAlgHom.injective).extendScalars D) (ha.extendScalars D)
  let w := v.restrictScalars F * g
  have hw (z : adjoin F (Set.range a)) : w z.val = z.val := by
    obtain ⟨z, hz⟩ := z
    change w z = z
    induction hz using adjoin_induction with
    | mem y hy => obtain ⟨i, rfl⟩ := hy; exact hv i
    | algebraMap r => exact w.commutes r
    | add _ _ _ _ h₁ h₂ => rw [map_add, h₁, h₂]
    | inv _ _ h => rw [map_inv₀, h]
    | mul _ _ _ _ h₁ h₂ => rw [map_mul, h₁, h₂]
  refine ⟨AlgEquiv.ofRingEquiv (f := w.toRingEquiv) hw, ?_⟩
  change rep (absolute A) (v.restrictScalars F * g) = _
  rw [map_mul]
  ext x n
  change level n (rep (absolute A) (v.restrictScalars F) (rep (absolute A) g x)) =
    level n (rep (absolute A) g x)
  rw [level_rep]
  exact fix_torsion A v n _ (level_killed _ _)

end
end SectionConjecture.LogBound.Kummer
