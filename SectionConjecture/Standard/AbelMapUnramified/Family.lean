import SectionConjecture.Standard.PicardAbelMap

/-!
# The diagonal family represents the Abel map on local test rings
-/

namespace SectionConjecture.AbelUnramified

open AlgebraicGeometry CategoryTheory Limits
open OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Transcendence.PeriodRelations.ModularPeriods
open OAI.AlgebraicGeometry.FunctionFieldBSD OAI.AlgebraicGeometry.FunctionFieldBSD.PicCore
open PicBaseChange

/-- A frame at the closed point of a local spectrum trivializes a line bundle everywhere. -/
private theorem pic_eq_zero_of_local {A : Type} [CommRing A] [IsLocalRing A]
    (p : (Sp A).Pic) : p = 0 := by
  obtain ⟨L, rfl⟩ := (Sp A).pic_surjective p
  obtain ⟨u, hu⟩ := L.exists_frame' (IsLocalRing.closedPoint A)
  obtain ⟨U, hU, hreg⟩ := hu.exists_regOn
  have h : L.Reg (u : (Sp A).Raw) := fun x ↦
    hreg ((IsLocalRing.specializes_closedPoint (R := A) x).mem_open U.isOpen hU)
  rw [h.eq_principalLine, Scheme.pic_principalLine]

/-- The diagonal family in the Abel tests of Lemma 9.3 of the draft has equal slices
at points over a local ring with equal Abel images. -/
theorem specialize_diagonal_eq {k : Type} [Field k] (X : SmoothProjCurve k)
    {q : star k ⟶ X.toSFT} {D : AGp (Sp k)} {M : Lines X.toSFT (PicCore.over D.alg)}
    (r : RepresentsZero X.toSFT q D M) {φ : PicCore.over X.toSFT ⟶ PicCore.over D.alg}
    (hφ : IsAbelMap r φ)
    (L : (pullback X.toSFT.π X.toSFT.π).Line) (s : (pullback X.toSFT.π X.toSFT.π).Raw)
    (hs : L.Reg s) (hΔ : (pullback.diagonal X.toSFT.π).IsHypersurface s)
    {A : Type} [CommRing A] [IsLocalRing A] {i : Sp A ⟶ Sp k}
    (t u : Over.mk i ⟶ PicCore.over X.toSFT) (e : t ≫ φ = u ≫ φ) :
    specializeLine X.toSFT t (Scheme.pic _ L) = specializeLine X.toSFT u (Scheme.pic _ L) := by
  classical
  have : IsIntegral X.toOver.left :=
    GeometricallyIntegral.isIntegral_of_subsingleton X.toOver.hom
  have : IsReduced (PicCore.over X.toSFT).left :=
    inferInstanceAs (IsReduced X.toOver.left)
  have : GeometricallyConnected X.toSFT.π := by
    refine ⟨fun K _ j Z p q hj ↦ ?_⟩
    have : IsIntegral Z := GeometricallyIntegral.geometrically_isIntegral j p q hj
    infer_instance
  let F : Lines X.toSFT (PicCore.over X.toSFT) := Scheme.pic _ L
  let cst := PicCore.toOver (X.toSFT.toBase ≫ q)
  let N := F - specializeLine X.toSFT cst F
  have hN : atRat q (normalize q N) = 0 := by
    rw [show atRat q (normalize q N) = atRat q N from
      fiber_normalize (SFT.Cart.id X.toSFT) q (PicCore.toOver q) N]
    unfold N cst
    rw [map_sub, atRat_specialize, ← Category.assoc,
      show q ≫ X.toSFT.toBase = 𝟙 _ from Subsingleton.elim _ _, Category.id_comp, sub_self]
  obtain ⟨ψ, hψ, -⟩ := r.universal (normalize q N)
    (neutral_of_conn (y := q) hN) (based_normalize q N)
  have heq : φ = ψ := by
    apply Over.OverMorphism.ext
    refine ext_of_fromSpecResidueField_eq φ.left ψ.left D.alg.π Set.univ dense_univ
      (fun x _ ↦ ?_) ((Over.w φ).trans (Over.w ψ).symm)
    let K := X.toSFT.X.residueField x
    let j := X.toSFT.X.fromSpecResidueField x ≫ X.toSFT.π
    let : Algebra k K := (Spec.preimage j).hom.toAlgebra
    let iK := (SAV.spec k K).hom
    have hj : iK = j := by
      change Spec.map (CommRingCat.ofHom (Spec.preimage j).hom) = j
      rw [CommRingCat.ofHom_hom, Spec.map_preimage]
    let y : Over.mk iK ⟶ PicCore.over X.toSFT :=
      Over.homMk (X.toSFT.X.fromSpecResidueField x) hj.symm
    let Y := X.baseChangeModel K
    let c : SFT.Cart iK Y.toSFT X.toSFT := X.toSFT.cart iK
    have : IsIntegral Y.toOver.left :=
      GeometricallyIntegral.isIntegral_of_subsingleton Y.toOver.hom
    have : AlgebraicGeometry.IsNoetherian Y.toOver.left := Y.toOver.hom.noetherian_dom
    let reg (z : Y.toSFT.X) : IsRegularLocalRing (Y.toSFT.X.Os z) :=
      (Y.toOver.hom.smoothAt z).isRegularLocalRing
    let p := cartLift c y
    let q' := cartBase c q
    obtain ⟨a, ha⟩ := Y.exists_primeDiv_of_section p.over
    obtain ⟨b, hb⟩ := Y.exists_primeDiv_of_section q'.over
    have hvφ := hφ c reg y q' (cartBase_hom c q) a b ha hb
    have htc : y ≫ cst = cartPoint c q' := by
      apply Over.OverMorphism.ext
      change y.left ≫ (X.toSFT.toBase ≫ q).hom = q'.hom ≫ c.hom
      rw [cartBase_hom c q, SFT.comp_hom, ← Category.assoc, SFT.toBase_hom,
        show y.left ≫ X.toSFT.π = iK from Over.w y]
    have hvψ : r.onField c ((secOver D (Over.mk iK)).symm (y ≫ ψ)) =
        Scheme.WeilDiv.toPic reg (Finsupp.single a 1 - Finsupp.single b 1) := by
      rw [onField_eq_fiber r ψ hψ, fiber_normalize]
      unfold N
      rw [map_sub, fiber_specialize, htc, ← cartPoint_cartLift c y,
        diagonal_slice_cart c p L s hs hΔ reg a ha,
        diagonal_slice_cart c q' L s hs hΔ reg b hb, map_sub]
    exact congrArg Over.Hom.left ((secOver D (Over.mk iK)).symm.injective
      (r.onField_injective c (hvφ.trans hvψ.symm)))
  have ht (v : Over.mk i ⟶ PicCore.over X.toSFT) :
      specializeLine X.toSFT (v ≫ ψ) M =
        specializeLine X.toSFT v F - specializeLine X.toSFT (v ≫ cst) F := by
    rw [← specializeLine_specializeLine, hψ, specialize_normalize, PicCore.normalize_apply,
      pic_eq_zero_of_local (atBase q (specializeLine X.toSFT v N)), map_zero, sub_zero]
    unfold N
    rw [map_sub, specializeLine_specializeLine]
  have hconst : t ≫ cst = u ≫ cst := by
    apply Over.OverMorphism.ext
    change t.left ≫ (X.toSFT.toBase ≫ q).hom = u.left ≫ (X.toSFT.toBase ≫ q).hom
    rw [SFT.comp_hom, ← Category.assoc, ← Category.assoc]
    change (t.left ≫ X.toSFT.π) ≫ q.hom = (u.left ≫ X.toSFT.π) ≫ q.hom
    rw [show t.left ≫ X.toSFT.π = i from Over.w t,
      show u.left ≫ X.toSFT.π = i from Over.w u]
  rw [heq] at e
  have htu := congrArg (fun v ↦ specializeLine X.toSFT v M) e
  rw [ht t, ht u, hconst] at htu
  exact sub_left_inj.mp htu

end SectionConjecture.AbelUnramified
