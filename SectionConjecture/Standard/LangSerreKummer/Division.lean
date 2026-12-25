import SectionConjecture.Standard.TorsionFinite

/-! # The residue field of a point dividing a generic point -/

open CategoryTheory AlgebraicGeometry SAV
open SAV.Infinitesimal

namespace SectionConjecture.Standard.KummerImage

private theorem residueEmbedding_of_lift {X Y : Scheme} (f : X ⟶ Y) {x : X}
    {Ω : Type} [Field Ω] (b : Y.residueField (f x) ⟶ CommRingCat.of Ω)
    (r : Spec (.of Ω) ⟶ X) (hrx : r (IsLocalRing.closedPoint Ω) = x)
    (hrf : r ≫ f = Spec.map b ≫ Y.fromSpecResidueField (f x)) :
    letI := (f.residueFieldMap x).hom.toAlgebra
    letI := b.hom.toAlgebra
    ∃ i : X.residueField x →ₐ[Y.residueField (f x)] Ω,
      r = Spec.map (CommRingCat.ofHom i.toRingHom) ≫ X.fromSpecResidueField x := by
  obtain ⟨⟨z, a⟩, rfl⟩ := (X.SpecToEquivOfField Ω).symm.surjective r
  have hzx : z = x := by
    change X.fromSpecResidueField z (Spec.map a (IsLocalRing.closedPoint Ω)) = x at hrx
    simpa only [Scheme.fromSpecResidueField_apply] using hrx
  subst z
  simp only [Scheme.SpecToEquivOfField_symm_apply, Category.assoc,
    ← f.SpecMap_residueFieldMap_fromSpecResidueField, ← Spec.map_comp_assoc, cancel_mono,
    Spec.map_inj] at hrf
  let : Algebra (Y.residueField (f x)) (X.residueField x) :=
    (f.residueFieldMap x).hom.toAlgebra
  let : Algebra (Y.residueField (f x)) Ω := b.hom.toAlgebra
  exact ⟨{ toRingHom := a.hom
           commutes' := fun c ↦ congrArg (fun v => v.hom c) hrf }, rfl⟩

private theorem residueEmbeddings_of_generic_lifts {X Y : Scheme} [IrreducibleSpace X]
    (f : X ⟶ Y) [LocallyQuasiFinite f] [LocallyOfFiniteType f] [FormallyUnramified f]
    {z : Y} (hz : IsGenericPoint z Set.univ) {Ω : Type} [Field Ω]
    (b : Y.residueField z ⟶ CommRingCat.of Ω) (r s : Spec (.of Ω) ⟶ X)
    (hr : r ≫ f = Spec.map b ≫ Y.fromSpecResidueField z)
    (hs : s ≫ f = Spec.map b ≫ Y.fromSpecResidueField z) :
    letI := b.hom.toAlgebra
    ∃ (E : Type) (_ : Field E) (_ : Algebra (Y.residueField z) E)
      (_ : Algebra.IsAlgebraic (Y.residueField z) E)
      (i j : E →ₐ[Y.residueField z] Ω) (g : Spec (.of E) ⟶ X),
      r = Spec.map (CommRingCat.ofHom i.toRingHom) ≫ g ∧
      s = Spec.map (CommRingCat.ofHom j.toRingHom) ≫ g := by
  let x := genericPoint X
  have hz' (t : Spec (.of Ω) ⟶ X)
      (ht : t ≫ f = Spec.map b ≫ Y.fromSpecResidueField z) :
      f (t (IsLocalRing.closedPoint Ω)) = z := by
    have h := congrArg (fun u : Spec (.of Ω) ⟶ Y => u (IsLocalRing.closedPoint Ω)) ht
    change f (t (IsLocalRing.closedPoint Ω)) =
      Y.fromSpecResidueField z (Spec.map b (IsLocalRing.closedPoint Ω)) at h
    simpa only [Scheme.fromSpecResidueField_apply] using h
  have hxz : f x = z := by
    apply (hz.eq _).symm
    have himage := (genericPoint_spec X).image f.continuous
    have hmem : z ∈ closure (f '' (Set.univ : Set X)) :=
      subset_closure ⟨_, Set.mem_univ _, hz' r hr⟩
    have huniv : closure (f '' (Set.univ : Set X)) = Set.univ :=
      Set.eq_univ_of_forall fun _ => (hz.specializes (Set.mem_univ _)).mem_closed
        isClosed_closure hmem
    rwa [huniv] at himage
  have htx (t : Spec (.of Ω) ⟶ X)
      (ht : t ≫ f = Spec.map b ≫ Y.fromSpecResidueField z) :
      t (IsLocalRing.closedPoint Ω) = x :=
    ((f.isDiscrete_preimage_singleton z).eq_of_specializes
      (genericPoint_specializes _) hxz (hz' t ht)).symm
  have hrx := htx r hr
  have hsx := htx s hs
  clear htx hz' hz
  subst z
  let := (f.residueFieldMap x).hom.toAlgebra
  have : Algebra.IsSeparable (Y.residueField (f x)) (X.residueField x) :=
    inferInstanceAs (Algebra.IsSeparable (Y.residueField (f x)) (X.residueField x))
  obtain ⟨i, hi⟩ := residueEmbedding_of_lift f b r hrx hr
  obtain ⟨j, hj⟩ := residueEmbedding_of_lift f b s hsx hs
  refine ⟨X.residueField x, inferInstance, inferInstance, ?_, i, j,
    X.fromSpecResidueField x, hi, hj⟩
  infer_instance

/-- Points dividing a generic point by a positive integer arise from embeddings of the same
algebraic extension of its residue field. -/
theorem exists_field_of_generic {k M : Type} [Field k] [CharZero k] [Field M] [Algebra k M]
    {A : AbVar k} (y : A.Point M) (hy : IsGenericPoint (AV.image y) Set.univ) :
    ∃ (K : Type) (_ : Field K) (_ : Algebra k K) (_ : Algebra K M) (_ : IsScalarTower k K M),
      ∀ (Ω : Type) [Field Ω] [Algebra k Ω] [Algebra M Ω] [IsScalarTower k M Ω]
        [Algebra K Ω] [IsScalarTower K M Ω] [IsScalarTower k K Ω] (n : ℕ), 0 < n →
        ∀ (R S : A.Point Ω),
          n • R = A.map (IsScalarTower.toAlgHom k M Ω) y →
          n • S = A.map (IsScalarTower.toAlgHom k M Ω) y →
          ∃ (E : Type) (_ : Field E) (_ : Algebra K E) (_ : Algebra.IsAlgebraic K E)
            (i j : E →ₐ[K] Ω), ∀ σ : Ω ≃ₐ[K] Ω, (∀ a, σ (i a) = j a) →
              A.map (σ.toAlgHom.restrictScalars k) R = S := by
  let X := A.sch.left
  let q := X.SpecToEquivOfField M (underlying A y)
  let z := q.1
  let K := X.residueField z
  let c := X.fromSpecResidueField z
  let a : K ⟶ CommRingCat.of M := q.2
  have ha : Spec.map a ≫ c = underlying A y :=
    (X.SpecToEquivOfField M).symm_apply_apply (underlying A y)
  let d := Spec.preimage (c ≫ A.sch.hom)
  let : Algebra k K := d.hom.toAlgebra
  let : Algebra K M := a.hom.toAlgebra
  have tower : IsScalarTower k K M := by
    apply IsScalarTower.of_algebraMap_eq
    intro l
    have h : Spec.map a ≫ Spec.map d = (spec k M).hom := by
      rw [Spec.map_preimage, ← Category.assoc, ha]
      exact (Additive.toMul y).w
    change Spec.map a ≫ Spec.map d = Spec.map (CommRingCat.ofHom (algebraMap k M)) at h
    rw [← Spec.map_comp, Spec.map_inj] at h
    exact congrArg (fun v => v.hom l) h.symm
  refine ⟨K, inferInstance, inferInstance, inferInstance, tower, ?_⟩
  intro Ω _ _ _ _ _ _ _ n hn R S hR hS
  have : IsIntegral X := GeometricallyIntegral.isIntegral_of_subsingleton A.sch.hom
  let f := (A.times n).left
  have : IsFinite f := isFinite_times A hn
  have : Etale f := A.times_etale hn
  let b : K ⟶ CommRingCat.of Ω := CommRingCat.ofHom (algebraMap K Ω)
  have hb : b = a ≫ CommRingCat.ofHom (algebraMap M Ω) :=
    CommRingCat.hom_ext (IsScalarTower.algebraMap_eq K M Ω)
  have h (T : A.Point Ω) (hT : n • T = A.map (IsScalarTower.toAlgHom k M Ω) y) :
      underlying A T ≫ f = Spec.map b ≫ c := by
    rw [← A.underlying_nsmul, hT, underlying_map, hb, Spec.map_comp, Category.assoc, ha]
    rfl
  have hz : IsGenericPoint z Set.univ := by
    change IsGenericPoint ((underlying A y) (IsLocalRing.closedPoint M)) Set.univ
    rwa [Subsingleton.elim (IsLocalRing.closedPoint M) (default : PrimeSpectrum M)]
  have hEmb := residueEmbeddings_of_generic_lifts f hz b (underlying A R) (underlying A S)
    (h R hR) (h S hS)
  have hAlgΩ : b.hom.toAlgebra = ‹Algebra K Ω› := toAlgebra_algebraMap
  rw [hAlgΩ] at hEmb
  obtain ⟨E, hField, hAlg, hAlgebraic, i, j, g, hi, hj⟩ := hEmb
  refine ⟨E, hField, hAlg, hAlgebraic, i, j, ?_⟩
  intro σ hσ
  apply underlying_inj
  rw [underlying_map, hi, hj, ← Spec.map_comp_assoc]
  congr 2
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro a
  change σ (i a) = j a
  exact hσ a

end SectionConjecture.Standard.KummerImage
