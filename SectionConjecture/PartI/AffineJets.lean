import SectionConjecture.PartI.JetPoints

/-!
# Affine models for first jets

In the coordinate construction of §2, Lemma 2.3, use a variable for every element of
the source algebra. Replace each variable by a pair of Witt coordinates, and each
relation by the two coefficients of its value on the universal Witt vectors.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory
open MvPolynomial

namespace SectionConjecture.LocalCover

variable (p : ℕ) [Fact p.Prime]

variable {O : Type} [CommRing O] (θ : O →+* WittVector p (AlgebraicClosure (ZMod p)))
variable (S : Type) [CommRing S] [Algebra O S]

private abbrev Templates := MvPolynomial (S × Fin 2) (AlgebraicClosure (ZMod p))

private def affineEval : MvPolynomial S O →+* S :=
  MvPolynomial.eval₂Hom (algebraMap O S) id

private theorem affineEval_surjective : Function.Surjective (affineEval (O := O) S) := by
  intro s
  exact ⟨X s, MvPolynomial.eval₂Hom_X' _ _ _⟩

private def affineTemplate : MvPolynomial S O →+* TruncatedWittVector p 2 (Templates p S) :=
  MvPolynomial.eval₂Hom (wittBase p θ (Templates p S))
    (fun s ↦ TruncatedWittVector.mk p (n := 2) (R := Templates p S)
      (fun i ↦ MvPolynomial.X (s, i)))

private def affineJetRelations : Ideal (Templates p S) :=
  Ideal.span {a | ∃ e : MvPolynomial S O, affineEval S e = 0 ∧
    ∃ i : Fin 2, TruncatedWittVector.coeff i (affineTemplate p θ S e) = a}

/-- The affine first-jet algebra, imposing the two Witt coefficients of each equation
in a polynomial presentation of the original affine algebra. -/
abbrev AffineJetRing :=
  Templates p S ⧸ (affineJetRelations p θ S : Ideal (Templates p S))

/-- Evaluation of an element of the affine source algebra at its universal first jet. -/
def affineJetUniversal : S →+* TruncatedWittVector p 2 (AffineJetRing p θ S) :=
  (affineEval S).liftOfSurjective (affineEval_surjective S)
    ⟨(truncatedWittMap p (Ideal.Quotient.mk _)).comp (affineTemplate p θ S), fun x hx ↦ by
      change truncatedWittMap p (Ideal.Quotient.mk (affineJetRelations p θ S))
        (affineTemplate p θ S x) = 0
      apply TruncatedWittVector.ext
      intro i
      rw [truncatedWittMap_coeff, TruncatedWittVector.coeff_zero]
      exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span ⟨x, hx, i, rfl⟩)⟩

private theorem affineJetUniversal_eval (e : MvPolynomial S O) :
    affineJetUniversal p θ S (affineEval S e) =
      truncatedWittMap p (Ideal.Quotient.mk (affineJetRelations p θ S))
        (affineTemplate p θ S e) :=
  RingHom.liftOfSurjective_comp_apply _ _ _ _

private theorem affineJetUniversal_coeff (s : S) (i : Fin 2) :
    (affineJetUniversal p θ S s).coeff i =
      Ideal.Quotient.mk (affineJetRelations p θ S) (X (s, i)) := by
  calc
    _ = (affineJetUniversal p θ S (affineEval S (X s))).coeff i := by
      rw [show affineEval (O := O) S (X s) = s from MvPolynomial.eval₂Hom_X' _ _ _]
    _ = _ := by
      rw [affineJetUniversal_eval, truncatedWittMap_coeff]
      unfold affineTemplate
      rw [MvPolynomial.eval₂Hom_X', TruncatedWittVector.coeff_mk]

private theorem affineJetUniversal_base (c : O) :
    affineJetUniversal p θ S (algebraMap O S c) = wittBase p θ (AffineJetRing p θ S) c := by
  calc
    _ = affineJetUniversal p θ S (affineEval S (C c)) := by
      rw [show affineEval S (C c) = algebraMap O S c from MvPolynomial.eval₂Hom_C _ _ _]
    _ = _ := by
      rw [affineJetUniversal_eval]
      unfold affineTemplate
      rw [MvPolynomial.eval₂Hom_C]
      exact RingHom.congr_fun
        (truncatedWittMap_comp_wittBase p θ (Ideal.Quotient.mkₐ (AlgebraicClosure (ZMod p)) (affineJetRelations p θ S))) c

/-- The (W_2(R))-valued points of an affine source as ring homomorphisms over the base. -/
abbrev AffineWittPoints (R : Type) [CommRing R] [Algebra (AlgebraicClosure (ZMod p)) R] :=
  {g : S →+* TruncatedWittVector p 2 R // g.comp (algebraMap O S) = wittBase p θ R}

variable (R : Type) [CommRing R] [Algebra (AlgebraicClosure (ZMod p)) R]

private def affineJetEval (φ : AffineJetRing p θ S →ₐ[(AlgebraicClosure (ZMod p))] R) : AffineWittPoints p θ S R :=
  ⟨(truncatedWittMap p φ.toRingHom).comp (affineJetUniversal p θ S), by
    apply RingHom.ext
    intro c
    simp only [RingHom.comp_apply, affineJetUniversal_base]
    exact RingHom.congr_fun (truncatedWittMap_comp_wittBase p θ φ) c⟩

private def affineJetLift (g : AffineWittPoints p θ S R) : AffineJetRing p θ S →ₐ[(AlgebraicClosure (ZMod p))] R := by
  let f := MvPolynomial.aeval (R := (AlgebraicClosure (ZMod p))) (fun si : S × Fin 2 ↦ (g.1 si.1).coeff si.2)
  have he : (truncatedWittMap p f.toRingHom).comp (affineTemplate p θ S) =
      g.1.comp (affineEval S) := by
    apply MvPolynomial.ringHom_ext
    · intro c
      change truncatedWittMap p f.toRingHom
        (affineTemplate p θ S (C c)) = g.1 (affineEval S (C c))
      rw [show affineEval S (C c) = algebraMap O S c from MvPolynomial.eval₂Hom_C _ _ _]
      unfold affineTemplate
      rw [MvPolynomial.eval₂Hom_C]
      exact (RingHom.congr_fun (truncatedWittMap_comp_wittBase p θ f) c).trans
        (RingHom.congr_fun g.2 c).symm
    · intro s
      change truncatedWittMap p f.toRingHom
        (affineTemplate p θ S (X s)) = g.1 (affineEval S (X s))
      rw [show affineEval (O := O) S (X s) = s from MvPolynomial.eval₂Hom_X' _ _ _]
      unfold affineTemplate
      rw [MvPolynomial.eval₂Hom_X']
      apply TruncatedWittVector.ext
      intro i
      rw [truncatedWittMap_coeff, TruncatedWittVector.coeff_mk]
      exact MvPolynomial.aeval_X _ _
  refine Ideal.Quotient.liftₐ _ f ?_
  have hI : affineJetRelations p θ S ≤ RingHom.ker f.toRingHom :=
    Ideal.span_le.mpr (by
      rintro a ⟨v, hv, i, rfl⟩
      have hh := congrArg (fun z : TruncatedWittVector p 2 R ↦ z.coeff i) (RingHom.congr_fun he v)
      change (truncatedWittMap p f.toRingHom (affineTemplate p θ S v)).coeff i =
        (g.1 (affineEval S v)).coeff i at hh
      rw [truncatedWittMap_coeff, hv, map_zero, TruncatedWittVector.coeff_zero] at hh
      exact hh)
  exact fun a ha ↦ hI ha

private theorem affineJetLift_mk_X (g : AffineWittPoints p θ S R) (s : S) (i : Fin 2) :
    affineJetLift p θ S R g (Ideal.Quotient.mk (affineJetRelations p θ S) (X (s, i))) =
      (g.1 s).coeff i := by
  exact MvPolynomial.aeval_X (fun si : S × Fin 2 ↦ (g.1 si.1).coeff si.2) (s, i)

/-- Homomorphisms from the affine first-jet algebra represent affine Witt points. -/
def affineJetAlgEquiv : (AffineJetRing p θ S →ₐ[(AlgebraicClosure (ZMod p))] R) ≃ AffineWittPoints p θ S R where
  toFun := affineJetEval p θ S R
  invFun := affineJetLift p θ S R
  left_inv φ := by
    have h : (affineJetLift p θ S R (affineJetEval p θ S R φ)).comp
        (Ideal.Quotient.mkₐ (AlgebraicClosure (ZMod p)) (affineJetRelations p θ S)) =
        φ.comp (Ideal.Quotient.mkₐ (AlgebraicClosure (ZMod p)) (affineJetRelations p θ S)) := by
      apply MvPolynomial.algHom_ext
      rintro ⟨s, i⟩
      change affineJetLift p θ S R (affineJetEval p θ S R φ)
        (Ideal.Quotient.mk (affineJetRelations p θ S) (X (s, i))) = _
      rw [affineJetLift_mk_X]
      change (truncatedWittMap p φ.toRingHom (affineJetUniversal p θ S s)).coeff i = _
      rw [truncatedWittMap_coeff, affineJetUniversal_coeff]
      rfl
    apply AlgHom.ext
    intro z
    obtain ⟨v, rfl⟩ := Ideal.Quotient.mk_surjective z
    exact AlgHom.congr_fun h v
  right_inv g := by
    apply Subtype.ext
    apply RingHom.ext
    intro s
    apply TruncatedWittVector.ext
    intro i
    change (truncatedWittMap p (affineJetLift p θ S R g).toRingHom
      (affineJetUniversal p θ S s)).coeff i = _
    rw [truncatedWittMap_coeff, affineJetUniversal_coeff]
    exact affineJetLift_mk_X p θ S R g s i

/-- Affine Witt points are natural in the coefficient algebra. -/
theorem affineJetAlgEquiv_naturality {R' : Type} [CommRing R'] [Algebra (AlgebraicClosure (ZMod p)) R']
    (φ : R →ₐ[(AlgebraicClosure (ZMod p))] R') (q : AffineJetRing p θ S →ₐ[(AlgebraicClosure (ZMod p))] R) :
    (affineJetAlgEquiv p θ S R' (φ.comp q)).val =
      (truncatedWittMap p φ.toRingHom).comp (affineJetAlgEquiv p θ S R q).val := by
  apply RingHom.ext
  intro s
  apply TruncatedWittVector.ext
  intro i
  change (truncatedWittMap p (φ.comp q).toRingHom
      (affineJetUniversal p θ S s)).coeff i =
    (truncatedWittMap p φ.toRingHom (truncatedWittMap p q.toRingHom
      (affineJetUniversal p θ S s))).coeff i
  rw [truncatedWittMap_coeff, truncatedWittMap_coeff, truncatedWittMap_coeff]
  rfl

/-- Affine morphisms over a fixed affine base are compatible ring maps in the other direction. -/
private def specOverRingEquiv {A B C : Type} [CommRing A] [CommRing B] [CommRing C]
    (a : A →+* B) (b : A →+* C) :
    (specOver b ⟶ specOver a) ≃ {g : B →+* C // g.comp a = b} where
  toFun x := ⟨(Spec.preimage x.left).hom, by
    have h := Over.w x
    change x.left ≫ Spec.map (CommRingCat.ofHom a) = Spec.map (CommRingCat.ofHom b) at h
    rw [← Spec.map_preimage x.left, ← Spec.map_comp] at h
    exact congrArg CommRingCat.Hom.hom (Spec.map_injective h)⟩
  invFun g := specOverMap g.val g.property
  left_inv x := Over.OverMorphism.ext (Spec.map_preimage x.left)
  right_inv g := by
    apply Subtype.ext
    change (Spec.preimage (Spec.map (CommRingCat.ofHom g.val))).hom = g.val
    rw [Spec.preimage_map]
    rfl

private theorem specOverRingEquiv_comp {A B C D : Type} [CommRing A] [CommRing B]
    [CommRing C] [CommRing D] {a : A →+* B} {b : A →+* C} {b' : A →+* D}
    (r : C →+* D) (hr : r.comp b = b') (x : specOver b ⟶ specOver a) :
    (specOverRingEquiv a b' (specOverMap r hr ≫ x)).val =
      r.comp (specOverRingEquiv a b x).val := by
  change (Spec.preimage (Spec.map (CommRingCat.ofHom r) ≫ x.left)).hom =
    r.comp (Spec.preimage x.left).hom
  rw [← Spec.map_preimage x.left, ← Spec.map_comp]
  simp only [Spec.preimage_map]
  rfl

private def specOverAlgEquiv {K A B : Type} [CommRing K] [CommRing A] [CommRing B]
    [Algebra K A] [Algebra K B] :
    (specOver (algebraMap K B) ⟶ specOver (algebraMap K A)) ≃ (A →ₐ[K] B) :=
  (specOverRingEquiv (algebraMap K A) (algebraMap K B)).trans <|
    { toFun := fun g ↦ ⟨g.val, RingHom.congr_fun g.property⟩
      invFun := fun g ↦ ⟨g.toRingHom, g.comp_algebraMap⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }

private theorem specOverAlgEquiv_comp {K A B C : Type} [CommRing K] [CommRing A] [CommRing B]
    [CommRing C] [Algebra K A] [Algebra K B] [Algebra K C] (f : B →ₐ[K] C)
    (x : specOver (algebraMap K B) ⟶ specOver (algebraMap K A)) :
    specOverAlgEquiv (specOverMap f.toRingHom f.comp_algebraMap ≫ x) =
      f.comp (specOverAlgEquiv x) :=
  AlgHom.coe_ringHom_injective (specOverRingEquiv_comp f.toRingHom f.comp_algebraMap x)

/-- A first-jet scheme for any affine algebra over the Witt base, obtained by imposing
the coefficients of the defining equations on universal truncated Witt vectors. -/
theorem JetScheme.exists_affine_specOver :
    ∃ J : JetScheme p θ (specOver (algebraMap O S)), IsAffine J.sch.left := by
  let e (R : Type) [CommRing R] [Algebra (AlgebraicClosure (ZMod p)) R] :
      (specOver (algebraMap (AlgebraicClosure (ZMod p)) R) ⟶ specOver (algebraMap (AlgebraicClosure (ZMod p)) (AffineJetRing p θ S))) ≃
        (specOver (wittBase p θ R) ⟶ specOver (algebraMap O S)) :=
    specOverAlgEquiv.trans ((affineJetAlgEquiv p θ S R).trans
      (specOverRingEquiv (algebraMap O S) (wittBase p θ R)).symm)
  refine ⟨⟨specOver (algebraMap (AlgebraicClosure (ZMod p)) (AffineJetRing p θ S)), e, ?_⟩, ?_⟩
  swap
  · change IsAffine (Spec (.of (AffineJetRing p θ S)))
    infer_instance
  intro R R' _ _ _ _ φ ξ
  apply (specOverRingEquiv (algebraMap O S) (wittBase p θ R')).injective
  apply Subtype.ext
  rw [specOverRingEquiv_comp]
  simp only [e, Equiv.trans_apply, Equiv.apply_symm_apply]
  rw [specOverAlgEquiv_comp, affineJetAlgEquiv_naturality]

/-- An affine scheme over the Witt base admits an affine first-jet scheme. -/
theorem JetScheme.exists_affine (Z : Over (Spec (.of O))) [IsAffine Z.left] :
    ∃ J : JetScheme p θ Z, IsAffine J.sch.left := by
  let A := Γ(Z.left, ⊤)
  let a := Spec.preimage (Z.left.isoSpec.inv ≫ Z.hom)
  let : Algebra O A := a.hom.toAlgebra
  let e : specOver (algebraMap O A) ≅ Z :=
    Over.isoMk Z.left.isoSpec.symm (Spec.map_preimage _).symm
  obtain ⟨J, hJ⟩ := JetScheme.exists_affine_specOver p θ A
  refine ⟨⟨J.sch, fun R _ _ ↦ (J.equiv R).trans ((Iso.homCongr (Iso.refl _) e)), ?_⟩, hJ⟩
  intro R R' _ _ _ _ φ ξ
  change J.equiv R' (specOverMap φ.toRingHom φ.comp_algebraMap ≫ ξ) ≫ e.hom =
    specOverMap (truncatedWittMap p φ.toRingHom) (truncatedWittMap_comp_wittBase p θ φ) ≫
      J.equiv R ξ ≫ e.hom
  rw [J.equiv_naturality, Category.assoc]

end SectionConjecture.LocalCover

end
