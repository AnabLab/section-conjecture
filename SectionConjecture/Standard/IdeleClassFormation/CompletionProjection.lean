import SectionConjecture.Standard.IdeleClassFormation.CompletionFactors

/-!
# The semilocal projection to a completion of the base

For a number field extension E/K and a place v of K over p, the p-component
of an S-adèle of E maps to the semilocal component of the adèle above v.
On tensors this is the map E ⊗ ℚ_p → K_v ⊗ E induced by ℚ_p → K_v.
-/

noncomputable section

namespace SectionConjecture.Standard

open NumberField IsDedekindDomain HeightOneSpectrum Semilocal TauCeti
open scoped TensorProduct AdicCompletionExtension

attribute [local instance] completionAlgebra

variable {K : Type} [Field K] [NumberField K] {p : ℕ} [Fact p.Prime]
  (v : placesOverPrime K p) (E : Type) [Field E] [NumberField E] [Algebra K E]

local notation "V" => v.val.adicCompletion K

/-- The map to the semilocal tensor product for the place v. -/
def completionProjection : E ⊗[ℚ] ℚ_[p] →ₐ[ℚ] V ⊗[K] E :=
  Algebra.TensorProduct.productMap
    (Algebra.TensorProduct.includeRight : E →ₐ[K] V ⊗[K] E).toRingHom.toRatAlgHom
    ((algebraMap V (V ⊗[K] E)).comp (padicToCompletion p K v)).toRatAlgHom

/-- On pure tensors the map switches the factors and applies ℚ_p → K_v. -/
theorem completionProjection_tmul (x : E) (a : ℚ_[p]) :
    completionProjection v E (x ⊗ₜ[ℚ] a) = padicToCompletion p K v a ⊗ₜ[K] x := by
  rw [completionProjection, Algebra.TensorProduct.productMap_apply_tmul]
  change ((1 : V) ⊗ₜ[K] x) * (padicToCompletion p K v a ⊗ₜ[K] (1 : E)) = _
  rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one]

private theorem completionProjection_place
    (w : {w : HeightOneSpectrum (𝓞 E) // w.asIdeal.LiesOver v.val.asIdeal})
    (x : (padicPrime p).adicCompletion ℚ ⊗[ℚ] E) :
    semilocalEquiv E v.val (completionProjection v E (finiteProjectionEquiv E p x)) w =
      semilocalEquiv E (padicPrime p) x
        ⟨w.val, Ideal.LiesOver.trans _ v.val.asIdeal _⟩ := by
  induction x using TensorProduct.inductionOn with
  | add _ _ hx hy =>
    simp only [map_add, Pi.add_apply, hx, hy]
  | tmul a b =>
    let e := (Padic.adicCompletionEquiv (𝓞 ℚ) (natPrime p)).toAlgEquiv
    change semilocalEquiv E v.val (completionProjection v E (b ⊗ₜ[ℚ] e.symm a)) w = _
    rw [completionProjection_tmul, semilocalEquiv_tmul, semilocalEquiv_tmul]
    apply congrArg (· * algebraMap E (w.val.adicCompletion E) b)
    change algebraMap V (w.val.adicCompletion E)
      (adicCompletionExtension ℚ K (padicPrime p) v.val (e (e.symm a))) = _
    rw [e.apply_symm_apply]
    exact DFunLike.congr_fun (completionAlgHom_comp (padicPrime p) v.val w.val) a

/-- Applying the projection to the p-component recovers the semilocal adèle at v. -/
theorem completionProjection_finiteAdeleProjection (a : FiniteAdeleRing (𝓞 E) E) :
    completionProjection v E (finiteAdeleProjection E p a) =
      finiteAdeleSemilocalHom E v.val a := by
  change completionProjection v E
    (finiteProjectionEquiv E p (finiteAdeleSemilocalHom E (padicPrime p) a)) = _
  apply (semilocalEquiv E v.val).injective
  funext w
  rw [completionProjection_place, semilocalEquiv_finiteAdeleSemilocalHom,
    semilocalEquiv_finiteAdeleSemilocalHom]

end SectionConjecture.Standard
