import SectionConjecture.Foundations.AbelJacobiBaseChange
import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Connected.ReducedCartesianRigidity

/-!
# Descent of abelian variety homomorphisms along a regular field extension

Suppose `Spec L ×ₖ Spec L` is integral. Pull an `L`-homomorphism back along both projections.
The two maps agree over the diagonal point and on the zero section. Applied to their difference,
rigidity for a proper family gives equality everywhere. This is the compatibility needed for
faithfully flat descent. See Conrad, *Chow's K/k-image and K/k-trace, and the Lang–Néron theorem*,
Theorem 3.19, and the application to Jacobians in §5 of the manuscript.
-/

noncomputable section

namespace SectionConjecture.Standard

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory
open TauCeti.AlgebraicGeometry
open scoped CategoryTheory.MonObj CategoryTheory.Obj
open OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Connected.ReducedCartesianRigidity

variable {K L : Type} [Field K] [Field L]

private theorem div_left_eq_one {X Y : Over (Spec (.of K))} (B : AbelianVariety K)
    (f g : X ⟶ B.toOver) (i : Y ⟶ X) (hi : i.left ≫ f.left = i.left ≫ g.left) :
    i.left ≫ (f / g).left = Y.hom ≫ η[B.toOver].left := by
  have he : i ≫ f = i ≫ g := Over.OverMorphism.ext hi
  have hd : i ≫ (f / g) = 1 := by
    rw [GrpObj.comp_div]
    exact div_eq_one.mpr he
  exact congrArg (fun r : Y ⟶ B.toOver ↦ r.left) hd

/-- Two maps to an abelian variety that agree on a section and one geometric or
field-valued fibre agree everywhere, by rigidity applied to their difference. -/
private theorem eq_of_eq_on_section_fiber {X S : Scheme.{0}} (B : AbelianVariety K)
    (q : S ⟶ Spec (.of K)) (p : X ⟶ S)
    [IsIntegral S] [GeometricallyConnected p] [GeometricallyReduced p]
    [Flat p] [UniversallyOpen p] [UniversallyClosed p]
    (σ : S ⟶ X) (hσ : σ ≫ p = 𝟙 _)
    (f g : Over.mk (p ≫ q) ⟶ B.toOver) (h₁ : σ ≫ f.left = σ ≫ g.left)
    (b : Spec (.of L) ⟶ S) (h₂ : pullback.fst p b ≫ f.left = pullback.fst p b ≫ g.left) :
    f.left = g.left := by
  have : Finite (irreducibleComponents S) := by
    rw [irreducibleComponents_eq_singleton]
    infer_instance
  have : IsReduced X := GeometricallyReduced.isReduced_of_flat_of_finite_irreducibleComponents p
  have : B.toOver.left.IsSeparated := by
    constructor
    rw [← terminal.comp_from B.toOver.hom]
    infer_instance
  have he : σ ≫ (f / g).left = q ≫ η[B.toOver].left :=
    div_left_eq_one (Y := Over.mk q) B f g (Over.homMk σ (by simp [← Category.assoc, hσ])) h₁
  have hb : pullback.fst p b ≫ (f / g).left =
      pullback.snd p b ≫ b ≫ q ≫ η[B.toOver].left := by
    have H := div_left_eq_one (Y := Over.mk (pullback.snd p b ≫ b ≫ q)) B f g
      (Over.homMk (pullback.fst p b) (by simp [pullback.condition_assoc])) h₂
    simpa only [Over.homMk_left, Over.mk_hom, Category.assoc] using H
  have hd := connectedReducedFamily_globalRigidity_of_fiberMap p p.isOpenMap σ hσ
    (f / g).left b (b ≫ q ≫ η[B.toOver].left) hb
  rw [he, ← Category.assoc] at hd
  have h : f / g = 1 := Over.OverMorphism.ext hd
  exact congrArg (fun r : Over.mk (p ≫ q) ⟶ B.toOver ↦ r.left) (div_eq_one.mp h)

variable [Algebra K L]

local notation "sL" => Spec.map (CommRingCat.ofHom (algebraMap K L))

/-- The two projections give the same map to the ground field variety. -/
private theorem eq_on_double_baseChange (A B : AbelianVariety K)
    (f : pullback A.toOver.hom sL ⟶ B.toOver.left)
    (hf : f ≫ B.toOver.hom = pullback.snd A.toOver.hom sL ≫ sL)
    (h₀ : η[(A.baseChange L).toOver].left ≫ f = sL ≫ η[B.toOver].left)
    {S : Scheme.{0}} [IsIntegral S] (q : S ⟶ Spec (.of K))
    (u v : S ⟶ Spec (.of L)) (hu : u ≫ sL = q) (hv : v ≫ sL = q)
    (b : Spec (.of L) ⟶ S) (he : b ≫ u = b ≫ v)
    (a a' : pullback A.toOver.hom q ⟶ pullback A.toOver.hom sL)
    (ha : a ≫ pullback.fst _ _ = pullback.fst _ _)
    (ha' : a' ≫ pullback.fst _ _ = pullback.fst _ _)
    (hu' : a ≫ pullback.snd _ _ = pullback.snd _ _ ≫ u)
    (hv' : a' ≫ pullback.snd _ _ = pullback.snd _ _ ≫ v) :
    a ≫ f = a' ≫ f := by
  let p := pullback.snd A.toOver.hom q
  have hunit : η[A.toOver].left ≫ A.toOver.hom = 𝟙 (Spec (.of K)) := Over.w _
  let σ : S ⟶ pullback A.toOver.hom q :=
    pullback.lift (q ≫ η[A.toOver].left) (𝟙 _)
      (by rw [Category.assoc, hunit, Category.id_comp, Category.comp_id])
  have hσ : σ ≫ p = 𝟙 _ := pullback.lift_snd _ _ _
  have horigin (r : S ⟶ Spec (.of L)) (hr : r ≫ sL = q)
      (z : pullback A.toOver.hom q ⟶ pullback A.toOver.hom sL)
      (hz : z ≫ pullback.fst _ _ = pullback.fst _ _)
      (hz' : z ≫ pullback.snd _ _ = p ≫ r) :
      σ ≫ z ≫ f = q ≫ η[B.toOver].left := by
    let zeroL : Spec (.of L) ⟶ pullback A.toOver.hom sL := η[(A.baseChange L).toOver].left
    change zeroL ≫ f = _ at h₀
    have hu₀ : zeroL ≫ pullback.fst A.toOver.hom sL =
        sL ≫ η[A.toOver].left := unit_left_fst A
    have hu₁ : zeroL ≫ pullback.snd A.toOver.hom sL = 𝟙 _ :=
      Over.w η[(A.baseChange L).toOver]
    have hz₀ : σ ≫ z = r ≫ zeroL := by
      apply pullback.hom_ext
      · rw [Category.assoc, hz, Category.assoc, hu₀, ← Category.assoc, hr]
        exact pullback.lift_fst _ _ _
      · rw [Category.assoc, hz', ← Category.assoc, hσ, Category.id_comp, Category.assoc,
          hu₁, Category.comp_id]
    rw [← Category.assoc, hz₀, Category.assoc, h₀, ← Category.assoc, hr]
  have hw : a ≫ f ≫ B.toOver.hom = p ≫ q := by
    rw [hf, ← Category.assoc, hu', Category.assoc, hu]
  have hw' : a' ≫ f ≫ B.toOver.hom = p ≫ q := by
    rw [hf, ← Category.assoc, hv', Category.assoc, hv]
  refine eq_of_eq_on_section_fiber B q p σ hσ
    (Over.homMk (a ≫ f) (by rw [Category.assoc, hw]; rfl))
    (Over.homMk (a' ≫ f) (by rw [Category.assoc, hw']; rfl))
    ((horigin u hu a ha hu').trans (horigin v hv a' ha' hv').symm) b ?_
  have h : pullback.fst p b ≫ a = pullback.fst p b ≫ a' := by
    apply pullback.hom_ext
    · rw [Category.assoc, ha, Category.assoc, ha']
    · rw [Category.assoc, hu', Category.assoc, hv']
      change pullback.fst p b ≫ p ≫ u = pullback.fst p b ≫ p ≫ v
      rw [pullback.condition_assoc, pullback.condition_assoc, he]
  exact (Category.assoc _ a f).symm.trans ((congrArg (· ≫ f) h).trans (Category.assoc _ a' f))

/-- For an integral self-product of fields, rigidity supplies the compatibility for
faithfully flat descent of a homomorphism of abelian varieties. -/
private theorem hom_kernel_compatible [IsIntegral (pullback sL sL)]
    {A B : AbelianVariety K} (φ : A.baseChange L ⟶ B.baseChange L)
    ⦃W : Scheme.{0}⦄ (x y : W ⟶ pullback A.toOver.hom sL)
    (hxy : x ≫ pullback.fst A.toOver.hom sL = y ≫ pullback.fst A.toOver.hom sL) :
    x ≫ (AbelianVariety.Hom.toOverHom φ).left ≫ pullback.fst B.toOver.hom sL =
    y ≫ (AbelianVariety.Hom.toOverHom φ).left ≫ pullback.fst B.toOver.hom sL := by
  let f : pullback A.toOver.hom sL ⟶ B.toOver.left :=
    (toBCHom φ).left ≫ pullback.fst B.toOver.hom sL
  have hf : f ≫ B.toOver.hom = pullback.snd A.toOver.hom sL ≫ sL :=
    left_baseChangeFst_hom (toBCHom φ)
  have h₀ : η[(A.baseChange L).toOver].left ≫ f = sL ≫ η[B.toOver].left := by
    change (unitBC A).left ≫ (toBCHom φ).left ≫ SmoothProjCurve.baseChangeFst B L = _
    rw [← Category.assoc, ← Over.comp_left, unitBC_toBCHom]
    exact unit_left_fst B
  let u := pullback.fst sL sL
  let v := pullback.snd sL sL
  let q := u ≫ sL
  have hv : v ≫ sL = q := pullback.condition.symm
  let a : pullback A.toOver.hom q ⟶ pullback A.toOver.hom sL :=
    pullback.lift (pullback.fst _ _) (pullback.snd _ _ ≫ u)
      (by rw [pullback.condition, Category.assoc])
  let a' : pullback A.toOver.hom q ⟶ pullback A.toOver.hom sL :=
    pullback.lift (pullback.fst _ _) (pullback.snd _ _ ≫ v)
      (by rw [pullback.condition, Category.assoc, hv])
  have he := eq_on_double_baseChange A B f hf h₀ q u v rfl hv (pullback.diagonal sL)
    (by simp [u, v]) a a' (pullback.lift_fst _ _ _) (pullback.lift_fst _ _ _)
    (pullback.lift_snd _ _ _) (pullback.lift_snd _ _ _)
  let t : W ⟶ pullback sL sL :=
    pullback.lift (x ≫ pullback.snd _ _) (y ≫ pullback.snd _ _) (by
      rw [Category.assoc, Category.assoc, ← pullback.condition, ← Category.assoc, hxy,
        Category.assoc])
  let w : W ⟶ pullback A.toOver.hom q :=
    pullback.lift (x ≫ pullback.fst _ _) t (by
      unfold q u t
      rw [pullback.lift_fst_assoc, Category.assoc, pullback.condition, Category.assoc])
  have hx : w ≫ a = x := by
    apply pullback.hom_ext <;>
      simp only [w, a, t, u, Category.assoc, pullback.lift_fst, pullback.lift_snd,
        pullback.lift_snd_assoc]
  have hy : w ≫ a' = y := by
    apply pullback.hom_ext <;>
      simp only [w, a', t, v, hxy, Category.assoc, pullback.lift_fst, pullback.lift_snd,
        pullback.lift_snd_assoc]
  change x ≫ f = y ≫ f
  rw [← hx, ← hy, Category.assoc, Category.assoc, he]

local notation "F" => Over.pullback sL

private theorem exists_overHom_of_kernel_compatible {S T : Scheme} (p : T ⟶ S)
    {X Y : Over S} [EffectiveEpi (pullback.fst X.hom p)]
    (f : (Over.pullback p).obj X ⟶ (Over.pullback p).obj Y)
    (hcomp : ∀ ⦃W : Scheme⦄ (a b : W ⟶ pullback X.hom p),
      a ≫ pullback.fst X.hom p = b ≫ pullback.fst X.hom p →
        a ≫ f.left ≫ pullback.fst Y.hom p = b ≫ f.left ≫ pullback.fst Y.hom p) :
    ∃ g : X ⟶ Y, (Over.pullback p).map g = f := by
  let g : X.left ⟶ Y.left :=
    EffectiveEpi.desc (pullback.fst X.hom p) (f.left ≫ pullback.fst Y.hom p) (@hcomp)
  have hg : pullback.fst X.hom p ≫ g = f.left ≫ pullback.fst Y.hom p :=
    EffectiveEpi.fac _ _ (@hcomp)
  have hf : f.left ≫ pullback.snd Y.hom p = pullback.snd X.hom p := Over.w f
  have hw : g ≫ Y.hom = X.hom := by
    rw [← cancel_epi (pullback.fst X.hom p), reassoc_of% hg, pullback.condition,
      reassoc_of% hf, ← pullback.condition]
  refine ⟨Over.homMk g hw, ?_⟩
  apply Over.OverMorphism.ext
  apply pullback.hom_ext
  · simp only [Over.pullback_map_left, pullback.lift_fst]
    exact hg
  · simpa only [Over.pullback_map_left, pullback.lift_snd] using hf.symm

variable (L)

/-- A homomorphism of abelian varieties descends along a field extension whose
self-product is integral (Chow's theorem for a regular extension). -/
theorem exists_baseChange_eq_of_integral [IsIntegral (pullback sL sL)]
    (A B : AbelianVariety K)
    (f : A.baseChange L ⟶ B.baseChange L) :
    ∃ g : A ⟶ B, AbelianVariety.Hom.baseChange g L = f := by
  have : Flat sL := inferInstance
  have : Surjective sL := inferInstance
  have : QuasiCompact sL := inferInstance
  obtain ⟨g, hg⟩ := exists_overHom_of_kernel_compatible sL
    (AbelianVariety.Hom.toOverHom f) (hom_kernel_compatible f)
  have hunit (C : AbelianVariety K) :
      η[(C.baseChange L).toOver] = Functor.LaxMonoidal.ε F ≫ (F).map η[C.toOver] := by
    exact unitBC_eq C
  have hpoint : η[A.toOver] ≫ g = η[B.toOver] := by
    apply (F).map_injective
    rw [Functor.map_comp, ← cancel_epi (Functor.LaxMonoidal.ε F), ← Category.assoc,
      ← hunit A, ← hunit B, hg]
    exact AbelianVariety.Hom.one_hom f
  refine ⟨(AbelianVariety.Hom.equivPointed A B).symm ⟨g, hpoint⟩,
    AbelianVariety.Hom.toOverHom_injective ?_⟩
  change toBCHom (AbelianVariety.Hom.baseChange _ L) = toBCHom f
  rw [toBCHom_baseChange, AbelianVariety.Hom.toOverHom_equivPointed_symm_apply, hg]

/-- Isomorphic abelian varieties after a regular field extension are already
isomorphic over the ground field. -/
theorem nonempty_iso_of_integral_baseChange [IsIntegral (pullback sL sL)]
    (A B : AbelianVariety K)
    (e : A.baseChange L ≅ B.baseChange L) : Nonempty (A ≅ B) := by
  obtain ⟨g, hg⟩ := exists_baseChange_eq_of_integral L A B e.hom
  obtain ⟨g', hg'⟩ := exists_baseChange_eq_of_integral L B A e.inv
  refine ⟨⟨g, g', AbelianVariety.baseChange_injective (L := L) ?_,
    AbelianVariety.baseChange_injective (L := L) ?_⟩⟩
  · simpa only [AbelianVariety.Hom.baseChange_comp, AbelianVariety.Hom.baseChange_id, hg, hg'] using
      e.hom_inv_id
  · simpa only [AbelianVariety.Hom.baseChange_comp, AbelianVariety.Hom.baseChange_id, hg, hg'] using
      e.inv_hom_id

end SectionConjecture.Standard
