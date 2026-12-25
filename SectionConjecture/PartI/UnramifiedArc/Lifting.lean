import SectionConjecture.PartI.SplitNear.SmoothLifting
import Mathlib.RingTheory.PowerSeries.Inverse
import SectionConjecture.PartI.UnramifiedArc.Specialization
import SectionConjecture.PartI.UnramifiedArc.Parameter

/-!
# Lifting points of good models to integral arcs

Draft §2, proof of Lemma 2.5 (`intnorms.tex`, lines 365–416).
-/

noncomputable section

open AlgebraicGeometry CategoryTheory

namespace SectionConjecture.LocalCover

/-- A point over a local quotient of the power series ring lifts to a power series point by
smoothness and completeness at the kernel (draft §2, `intnorms.tex` l.364–372). -/
theorem exists_arc_of_surjective {k : Type} [Field k] {A : SAV.AbVar k}
    {O : ValuationSubring k} (𝒜 : A.GoodModel O) {R S : Type} [CommRing R] [CommRing S]
    [IsLocalRing R] [IsLocalRing S] (f : O →+* R) (g : O →+* S) (v : PowerSeries R →+* S)
    (hv : Function.Surjective v) [IsAdicComplete (RingHom.ker v) (PowerSeries R)]
    (hc : v.comp (PowerSeries.C.comp f) = g) (P : 𝒜.PointOf g) :
    ∃ U : 𝒜.PointOf (PowerSeries.C.comp f), 𝒜.pointMap v hc U = P := by
  let I := RingHom.ker v
  let q : PowerSeries R →+* PowerSeries R ⧸ I := Ideal.Quotient.mk I
  let e : PowerSeries R ⧸ I ≃+* S := v.quotientKerEquivOfSurjective hv
  let : IsLocalRing (PowerSeries R ⧸ I) := e.symm.isLocalRing
  let x := Spec.map (CommRingCat.ofHom e.symm.toRingHom) ≫ (Additive.toMul P).left
  have he : e.symm.toRingHom.comp v = q := RingHom.quotientKerEquivOfSurjective_symm_comp hv
  have hx : x ≫ 𝒜.sch.hom =
      Spec.map (CommRingCat.ofHom (q.comp (PowerSeries.C.comp f))) := by
    dsimp only [x]
    rw [Category.assoc, Over.w (Additive.toMul P)]
    change Spec.map (CommRingCat.ofHom e.symm.toRingHom) ≫ Spec.map (CommRingCat.ofHom g) = _
    rw [← Spec.map_comp]
    have hbase : e.symm.toRingHom.comp g = q.comp (PowerSeries.C.comp f) := by
      rw [← hc, ← RingHom.comp_assoc, he]
    exact congrArg (fun h => Spec.map (CommRingCat.ofHom h)) hbase
  obtain ⟨y, hy, hyred⟩ :=
    SplitLocal.exists_lift_of_smooth_of_isAdicComplete (PowerSeries.C.comp f) I 𝒜.sch.hom x hx
  refine ⟨Additive.ofMul (Over.homMk y hy), ?_⟩
  apply Additive.toMul.injective
  apply Over.OverMorphism.ext
  change Spec.map (CommRingCat.ofHom v) ≫ y = (Additive.toMul P).left
  have hvcomp : e.toRingHom.comp q = v :=
    RingHom.ext fun r => RingHom.quotientKerEquivOfSurjective_apply_mk hv r
  have hvSpec : Spec.map (CommRingCat.ofHom v) =
      Spec.map (CommRingCat.ofHom e.toRingHom) ≫ Spec.map (CommRingCat.ofHom q) := by
    rw [← Spec.map_comp]
    exact congrArg (fun h => Spec.map (CommRingCat.ofHom h)) hvcomp.symm
  rw [hvSpec, Category.assoc]
  change Spec.map (CommRingCat.ofHom e.toRingHom) ≫
    (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I)) ≫ y) = _
  rw [hyred]
  dsimp only [x]
  rw [← Category.assoc, ← Spec.map_comp]
  have hinv : e.toRingHom.comp e.symm.toRingHom = RingHom.id S :=
    RingHom.ext e.apply_symm_apply
  change Spec.map (CommRingCat.ofHom (e.toRingHom.comp e.symm.toRingHom)) ≫ _ = _
  rw [hinv]
  change Spec.map (𝟙 (CommRingCat.of S)) ≫ _ = _
  rw [Spec.map_id, Category.id_comp]

end SectionConjecture.LocalCover

namespace SectionConjecture.LocalCover

open AlgebraicGeometry CategoryTheory CpExt
open scoped Polynomial

variable (p : ℕ) [Fact p.Prime] {k : Type} [Field k] [Algebra ℚ_[p] k]
  [FiniteDimensional ℚ_[p] k] [Algebra k ℂ_[p]] [IsScalarTower ℚ_[p] k ℂ_[p]]
  {A : SAV.AbVar k} (𝒜 : A.GoodModel (placeSubring p (algebraMap k ℂ_[p])))
  (hC : (PadicComplexInt p).comap (algebraMap k ℂ_[p]) = placeSubring p (algebraMap k ℂ_[p]))

/-- For Lemma 2.5, write the point and every multiple of it as the value at a uniformizer
of a single integral arc over the maximal unramified subfield. The evaluation carries
the same bound on the different (draft §2, lines 365–383). -/
theorem exists_arc_of_different_le
    (hk : ∀ x : k, x ≠ 0 → ∃ m : ℤ, ‖algebraMap k ℂ_[p] x‖ = (p : ℝ) ^ m)
    (L : IntermediateField k ℂ_[p]) (hL : FiniteDimensional k L) (H : ℝ) (hH : different p k L ≤ H)
    (a : A.Point L) :
    let E := maxUnramified p k L
    FiniteDimensional k E ∧ (∀ x ∈ E, x ≠ 0 → ∃ m : ℤ, ‖x‖ = (p : ℝ) ^ m) ∧
    ∃ (v : PowerSeries (intSubring p E) →+* PadicComplexInt p) (P : ℂ_[p][X])
      (U : 𝒜.PointOf (PowerSeries.C.comp (integralMap (comap_intSubring p E)))),
      v.comp PowerSeries.C = intSubringToPadicComplexInt p E ∧
      IsEisensteinParameter p E P (v PowerSeries.X : ℂ_[p]) H ∧
      ∀ b : ℕ, Spec.map (CommRingCat.ofHom v) ≫ (Additive.toMul (b • U)).left =
        (Additive.toMul ((𝒜.integralPointEquiv hC).symm
          (𝒜.genericPoint (b • A.map L.val a)))).left := by
  intro E
  obtain ⟨hfin, hE, v, P, hv, hc, hco, hP⟩ := exists_uniformizer_eval p hk L hL H hH
  let f := integralMap (comap_intSubring p E)
  let g := integralMap (comap_intSubring p L)
  have he : v.comp (PowerSeries.C.comp f) = g := by
    ext1 x
    exact Subtype.ext (Subtype.ext (hco (f x)))
  let b := (𝒜.integralPointEquiv (comap_intSubring p L)).symm (𝒜.genericPoint a)
  obtain ⟨U, hU⟩ := exists_arc_of_surjective 𝒜 f g v hv he b
  let j := intSubringToPadicComplexInt p L
  let φ := j.comp v
  have hc' : φ.comp (PowerSeries.C.comp f) = integralMap hC :=
    (congrArg (RingHom.comp j) he).trans
      (comp_integralMap (comap_intSubring p L) hC L.val j (fun _ ↦ rfl))
  have hmap : 𝒜.pointMap φ hc' U =
      (𝒜.integralPointEquiv hC).symm (𝒜.genericPoint (A.map L.val a)) := by
    rw [𝒜.integralPoint_map (comap_intSubring p L) hC L.val j (fun _ ↦ rfl)]
    change _ = 𝒜.pointMap j _ b
    rw [← hU]
    apply Additive.toMul.injective
    apply Over.OverMorphism.ext
    change Spec.map (CommRingCat.ofHom (j.comp v)) ≫ _ =
      Spec.map (CommRingCat.ofHom j) ≫ Spec.map (CommRingCat.ofHom v) ≫ _
    rw [CommRingCat.ofHom_comp, Spec.map_comp, Category.assoc]
  refine ⟨hfin, hE, φ, P, U, RingHom.ext (fun x ↦ Subtype.ext (hco x)), hP, fun d ↦ ?_⟩
  rw [map_nsmul, map_nsmul, ← hmap, ← map_nsmul]
  rfl

end SectionConjecture.LocalCover
