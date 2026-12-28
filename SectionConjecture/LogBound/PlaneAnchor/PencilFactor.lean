import SectionConjecture.LogBound.PlaneAnchor.FactorTest
import Mathlib.RingTheory.MvPolynomial.Tower

set_option autoImplicit false

namespace SectionConjecture.LogBound.PlaneAnchor

open MvPolynomial

/-- Translate a nonzero coefficient test to the central form. -/
theorem translate_ne {E A I : Type} [Field E] [CommRing A] [Nontrivial A] [Algebra E A]
    (a : I → A) (P : MvPolynomial I E) (hP : P ≠ 0) :
    aeval (fun i => C (a i) + X i) (MvPolynomial.map (algebraMap E A) P) ≠ 0 := by
  have hinv : (aeval fun i => X i - C (a i) : MvPolynomial I A →ₐ[A] MvPolynomial I A).comp
      (aeval fun i => C (a i) + X i) = AlgHom.id A _ := by
    rw [comp_aeval, ← aeval_X_left]
    congr 1
    funext i
    simp
  intro h
  apply hP
  have h' := congrArg (aeval fun i => X i - C (a i) : MvPolynomial I A →ₐ[A] _) h
  rw [← AlgHom.comp_apply, hinv, AlgHom.id_apply, map_zero] at h'
  exact (map_injective _ (algebraMap E A).injective) (by rw [h', map_zero])

/-- After shrinking the base, the chosen constant direction works on the
whole time-zero face. Retain the coefficient order of the plane pencil. -/
theorem pencil_factor {E A B I : Type} [Field E] [CommRing A] [CommRing B]
    [Algebra E A] [Algebra E B] (f : A →ₐ[E] B)
    (P : MvPolynomial I E) (a : I → A) (b : I → E)
    (R : MvPolynomial I A)
    (hR : R = aeval (fun i => C (a i) + X i) (MvPolynomial.map (algebraMap E A) P))
    (v : ℕ) (s : A) (hs : IsUnit (f s))
    (hord : ∀ m ∈ R.support, v ≤ m.degree)
    (hd : eval (fun i => algebraMap E A (b i)) (homogeneousComponent v R) ∣ s) :
    ∃ Q : MvPolynomial (Option I) B, IsUnit (face Q) ∧
      P.eval₂ (algebraMap E (MvPolynomial (Option I) B))
        (fun i => C (f (a i)) + X none * C (algebraMap E B (b i)) +
          X none ^ 2 * X (some i)) = X none ^ v * Q := by
  classical
  set b' : I → B := fun i => algebraMap E B (b i) with hb'
  set R' : MvPolynomial I B := MvPolynomial.map f.toRingHom R with hR'
  have hord' : ∀ m ∈ R'.support, v ≤ m.degree :=
    fun m hm => hord m (support_map_subset _ _ hm)
  have hhom : homogeneousComponent v R' = MvPolynomial.map f.toRingHom
      (homogeneousComponent v R) := by
    ext d
    simp only [hR', coeff_homogeneousComponent, coeff_map]
    split_ifs <;> simp
  have heval : eval b' (homogeneousComponent v R') =
      f (eval (fun i => algebraMap E A (b i)) (homogeneousComponent v R)) := by
    rw [hhom, eval_map]
    change _ = f.toRingHom (eval₂ (RingHom.id A) _ _)
    rw [eval₂_comp_left]
    congr 1
    funext i
    simp [hb']
  have hunit : IsUnit (eval b' (homogeneousComponent v R')) := by
    rw [heval]
    exact isUnit_of_dvd_unit (map_dvd f hd) hs
  obtain ⟨F, hF, -, hFu⟩ := factor_test R' b' v hord' hunit
  refine ⟨F, hFu, ?_⟩
  rw [← hF, hR', hR]
  rw [← coe_eval₂Hom]
  change _ = ((aeval (perturb b')).toRingHom.comp ((MvPolynomial.map f.toRingHom).comp
    ((aeval fun i => C (a i) + X i).toRingHom.comp (MvPolynomial.map (algebraMap E A))))) P
  congr 1
  apply MvPolynomial.ringHom_ext
  · intro r
    simp [MvPolynomial.algebraMap_eq]
  · intro i
    simp [perturb, hb', add_assoc]

end SectionConjecture.LogBound.PlaneAnchor
