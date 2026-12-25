import SectionConjecture.Standard.CoverSpecialization.FieldExtension

/-!
# Descent of finite étale covers by approximation

In the proof of the Stacks Project, Lemma 58.9.1 (Tag 0A48), a cover over a completion
descends to a finitely generated subalgebra. Approximating the inclusion of that subalgebra
by a map to the henselian ring preserves the prescribed cover on the closed fibre.
-/

namespace SectionConjecture.Standard.CoverSpecialization

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

/-- The approximation step for lifting covers in prime-to-residue-characteristic specialization
(manuscript §5, `splitglobal.tex` lines 103–108, Stacks Project, Tag 0A48).
If every finitely generated `R`-subalgebra of `S` maps to `A` over `R` with prescribed reduction
`ρ`, a cover of `T₀` extending to `X_S` also extends to `T` along the compatible maps below. -/
theorem extends_of_approximation {R S A : Type} [CommRing R] [CommRing S] [Algebra R S]
    [CommRing A] [IsLocalRing A] (φ : R →+* A) (ρ : S →+* IsLocalRing.ResidueField A)
    (happrox : ∀ B : Subalgebra R S, B.FG → ∃ ψ : B →+* A,
      ψ.comp (algebraMap R B) = φ ∧ (IsLocalRing.residue A).comp ψ = ρ.comp B.val.toRingHom)
    {X XS T T₀ P : Scheme.{0}} (f : X ⟶ Spec (.of R)) [QuasiCompact f] [QuasiSeparated f]
    {g : XS ⟶ X} {s : XS ⟶ Spec (.of S)}
    (hs : IsPullback g s f (Spec.map (CommRingCat.ofHom (algebraMap R S))))
    (t : T ⟶ Spec (.of A)) (b : T₀ ⟶ T) (t₀ : T₀ ⟶ Spec (.of (IsLocalRing.ResidueField A)))
    (hb : b ≫ t = t₀ ≫ Spec.map (CommRingCat.ofHom (IsLocalRing.residue A)))
    (a : T ⟶ X) (ha : a ≫ f = t ≫ Spec.map (CommRingCat.ofHom φ))
    (u : T₀ ⟶ XS) (hu : u ≫ g = b ≫ a) (huρ : u ≫ s = t₀ ≫ Spec.map (CommRingCat.ofHom ρ))
    {r : P ⟶ T₀} (hr : Extends u r) : Extends b r := by
  obtain ⟨YS, qS, _, _, jS, hjS⟩ := hr
  obtain ⟨B, hB, e, heX, heB, hqS⟩ := exists_finiteEtale_subalgebra f hs qS
  obtain ⟨ψ, hψ, hψρ⟩ := happrox B hB
  let XB := pullback f (Spec.map (CommRingCat.ofHom (algebraMap R B)))
  let v : T ⟶ XB := pullback.lift a (t ≫ Spec.map (CommRingCat.ofHom ψ)) (by
    rw [ha, Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp, hψ])
  have huv : u ≫ e = b ≫ v := by
    apply pullback.hom_ext
    · simp only [Category.assoc, heX, hu, v, pullback.lift_fst]
    · simp only [Category.assoc, heB, v, pullback.lift_snd]
      rw [← Category.assoc, huρ, ← Category.assoc b, hb]
      simp only [Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp, hψρ]
  have h := Extends.trans hjS hqS
  rw [huv] at h
  obtain ⟨YB, qB, _, _, jB, hjB⟩ := h
  exact ⟨_, pullback.snd qB v, inferInstance, inferInstance, _, isPullback_lift hjB⟩

end SectionConjecture.Standard.CoverSpecialization
