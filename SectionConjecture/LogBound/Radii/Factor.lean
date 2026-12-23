import SectionConjecture.LogBound.Radii.Characters
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.RingTheory.Etale.Descent
import Mathlib.RingTheory.Etale.Pi
import Mathlib.RingTheory.TensorProduct.Maps

/-!
# The degree of a coordinate cover

Lemma C.1 (`lem:onedisk`) passes from an elementary abelian torsor
to the two-element quotients given by the coordinate characters.
This file concerns a single quotient.
-/

namespace SectionConjecture.LogBound.Radii

noncomputable section

open scoped TensorProduct

variable {A B : Type} [CommRing A] [CommRing B] [Algebra A B] {n : ℕ}

private theorem coeff_map {ι X Y : Type} [DecidableEq ι] [CommRing X] [CommRing Y]
    [Algebra A X] [Algebra A Y] (b : Module.Basis ι A B) (f : X →ₐ[A] Y)
    (x : B ⊗[A] X) (j : ι) :
    TensorProduct.equivFinsuppOfBasisLeft b
      (Algebra.TensorProduct.map (AlgHom.id A B) f x) j =
      f (TensorProduct.equivFinsuppOfBasisLeft b x j) := by
  induction x with
  | tmul u v => simp
  | add x y hx hy => simp only [map_add, Finsupp.add_apply, hx, hy]

private theorem lift_fixed_tensor [Module.Free A B] [Module.Finite A B]
    (σ : Binary n →* (B ≃ₐ[A] B)) (i : Fin n) (x : B ⊗[A] B)
    (hx : ∀ g : Binary n, g i = 1 →
      Algebra.TensorProduct.map (AlgHom.id A B) (σ g).toAlgHom x = x) :
    ∃ y : B ⊗[A] (factor σ i),
      Algebra.TensorProduct.map (AlgHom.id A B) (factor σ i).val y = x := by
  classical
  -- In a basis of the first factor, the action fixes each coefficient separately.
  let b := Module.Free.chooseBasis A B
  have hc (j) : TensorProduct.equivFinsuppOfBasisLeft b x j ∈ factor σ i := by
    intro g hg
    exact (coeff_map b (σ g).toAlgHom x j).symm.trans (by rw [hx g hg])
  let c : Module.Free.ChooseBasisIndex A B →₀ factor σ i :=
    Finsupp.equivFunOnFinite.symm fun j => ⟨_, hc j⟩
  refine ⟨(TensorProduct.equivFinsuppOfBasisLeft b).symm c, ?_⟩
  apply (TensorProduct.equivFinsuppOfBasisLeft b).injective
  ext j
  rw [coeff_map, LinearEquiv.apply_symm_apply]
  rfl

/-- On the trivialized torsor of Lemma C.1, the subalgebra for a coordinate
character consists of the functions of that coordinate alone. The formula on
pure tensors identifies the inclusion with pullback by the coordinate projection. -/
theorem factor_split [Module.Free A B] [Module.Finite A B]
    (σ : Binary n →* (B ≃ₐ[A] B)) (hσ : Torsor σ) (i : Fin n) :
    ∃ e : (B ⊗[A] (factor σ i)) ≃ₐ[B] (Multiplicative (ZMod 2) → B),
      ∀ (x : B) (y : factor σ i) (g : Binary n), e (x ⊗ₜ[A] y) (g i) = x * σ g y.val := by
  obtain ⟨e, he⟩ := hσ
  let j := Algebra.TensorProduct.map (AlgHom.id A B) (factor σ i).val
  -- Constant tuples give a section of the coordinate projection.
  let f : (B ⊗[A] (factor σ i)) →ₐ[B] (Multiplicative (ZMod 2) → B) :=
    { toRingHom := (AlgHom.pi fun t =>
        (Pi.evalAlgHom A (fun _ : Binary n => B) (fun _ => t)).comp
          (e.toAlgHom.comp j)).toRingHom
      commutes' := by
        intro b
        funext t
        change e (j (b ⊗ₜ[A] 1)) (fun _ => t) = b
        simp [j, he] }
  have hf (x : B ⊗[A] (factor σ i)) (g : Binary n) : e (j x) g = f x (g i) := by
    change e (j x) g = e (j x) (fun _ => g i)
    induction x with
    | tmul b y =>
      let k : Binary n := fun _ => g i
      have hy : σ (k⁻¹ * g) y.val = y.val := y.property _ (by simp [k])
      have h := congrArg (σ k) hy
      rw [← AlgEquiv.mul_apply, ← map_mul, mul_inv_cancel_left] at h
      simp only [j, Algebra.TensorProduct.map_tmul, he]
      rw [show σ g ((factor σ i).val y) = σ k ((factor σ i).val y) from h]
    | add x y hx hy => simp only [map_add, Pi.add_apply, hx, hy]
  refine ⟨AlgEquiv.ofBijective f ⟨?_, ?_⟩,
    fun x y g => (hf (x ⊗ₜ[A] y) g).symm.trans (he x y.val g)⟩
  · intro x y h
    have hj : Function.Injective j :=
      Module.Flat.lTensor_preserves_injective_linearMap (M := B)
        (factor σ i).val.toLinearMap Subtype.val_injective
    apply hj
    apply e.injective
    funext g
    rw [hf, hf, h]
  · intro u
    obtain ⟨x, hx⟩ := e.surjective (fun g => u (g i))
    -- Right translation by the kernel preserves the pulled-back function.
    have hfixed (g : Binary n) (hg : g i = 1) :
        Algebra.TensorProduct.map (AlgHom.id A B) (σ g).toAlgHom x = x := by
      apply e.injective
      funext k
      have hshift (z : B ⊗[A] B) :
          e (Algebra.TensorProduct.map (AlgHom.id A B) (σ g).toAlgHom z) k =
            e z (k * g) := by
        induction z with
        | tmul a b => simp [he, AlgEquiv.mul_apply]
        | add a b ha hb => simp only [map_add, Pi.add_apply, ha, hb]
      rw [hshift, hx]
      simp [hg]
    obtain ⟨y, hy⟩ := lift_fixed_tensor σ i x hfixed
    refine ⟨y, ?_⟩
    funext t
    change e (j y) (fun _ => t) = u t
    rw [show j y = x from hy, hx]

variable [IsDomain A] [IsPrincipalIdealRing A] [Nontrivial B]
variable [Module.Finite A B] [Module.Free A B] [Algebra.Etale A B]

/-- Lemma C.1 (`lem:onedisk`), the quotient by one character kernel
is a finite étale double cover. After the given trivializing base
change the invariants are the functions on a two-element set.
The principal ideal assumption holds on the rescaled closed disk.
The splitting argument works even without invertibility of 2 or the
assumption that the original algebra is étale. -/
theorem factor_double (h₂ : IsUnit (2 : A)) (σ : Binary n →* (B ≃ₐ[A] B))
    (hσ : Torsor σ) (i : Fin n) : Double A (factor σ i) := by
  have hfin : Module.Finite A (factor σ i) :=
    Module.Finite.of_injective (factor σ i).val.toLinearMap Subtype.val_injective
  have hfree : Module.Free A (factor σ i) := by infer_instance
  obtain ⟨e, -⟩ := factor_split σ hσ i
  have : Algebra.Etale B (B ⊗[A] (factor σ i)) := Algebra.Etale.of_equiv e.symm
  refine ⟨hfin, hfree, Algebra.Etale.of_etale_tensorProduct_of_faithfullyFlat B, ?_⟩
  rw [← Module.finrank_baseChange (R := B), e.toLinearEquiv.finrank_eq,
    Module.finrank_pi, Fintype.card_multiplicative, ZMod.card]

end
end SectionConjecture.LogBound.Radii
