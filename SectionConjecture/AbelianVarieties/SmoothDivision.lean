import Mathlib.RingTheory.RingHom.Smooth
import Mathlib.RingTheory.Smooth.AdicCompletion
import SectionConjecture.AbelianVarieties.ReductionKernel

/-!
# Dividing a congruence in a smooth chart

For two integral points agreeing modulo `p^(a + 1)`, divide their coordinate differences
by `p`. Adding the resulting increments to the second point gives a ring homomorphism
modulo `p^(a + 1)`, since products of increments are divisible by `p^(2a)` and `a ≥ 1`.
Smoothness lifts this homomorphism to a point over the complete ring. This is the
first step of the inversion on the formal ball in draft §4, `splitlocal.tex` l.264–268.
-/

open AlgebraicGeometry CategoryTheory SAV.Infinitesimal

namespace SectionConjecture.ReductionKernel

/-- Smooth lifting of the one-step division of a congruence, as used in the formal
`p`-ball calculation of draft §4 (`splitlocal.tex`, lines 264–268). -/
theorem exists_smooth_division {O B R : Type} [CommRing O] [CommRing B] [CommRing R]
    [IsDomain R] (p : ℕ) (hp : (p : R) ≠ 0) {a : ℕ} (ha : 1 ≤ a)
    [IsAdicComplete (Ideal.span {(p : R) ^ (a + 1)}) R]
    (ψ : O →+* B) (hψ : ψ.Smooth) (f g : B →+* R)
    (hbase : f.comp ψ = g.comp ψ) (hfg : ∀ t, (p : R) ^ (a + 1) ∣ f t - g t) :
    ∃ z : B →+* R, z.comp ψ = g.comp ψ ∧
      (∀ t, (p : R) ^ a ∣ z t - g t) ∧
      (∀ t, (p : R) ^ (a + 2) ∣ f t - g t - p * (z t - g t)) := by
  choose c hc using hfg
  let d (t : B) : R := (p : R) ^ a * c t
  have hdiv (t : B) : f t - g t = p * d t := by
    simpa only [d, pow_succ', mul_assoc] using hc t
  have hf (t : B) : f t = g t + p * d t := by
    rw [add_comm, ← hdiv, sub_add_cancel]
  have d_zero : d 0 = 0 := by
    apply mul_left_cancel₀ hp
    rw [← hdiv, map_zero, map_zero, sub_self, mul_zero]
  have d_one : d 1 = 0 := by
    apply mul_left_cancel₀ hp
    rw [← hdiv, map_one, map_one, sub_self, mul_zero]
  have d_add (x y : B) : d (x + y) = d x + d y := by
    apply mul_left_cancel₀ hp
    rw [← hdiv, mul_add, ← hdiv, ← hdiv, map_add, map_add]
    ring
  have d_mul (x y : B) : d (x * y) =
      g x * d y + d x * g y + p * d x * d y := by
    apply mul_left_cancel₀ hp
    rw [← hdiv, map_mul, map_mul, hf x, hf y]
    ring
  let I : Ideal R := Ideal.span {(p : R) ^ (a + 1)}
  let q : B →+* R ⧸ I :=
    { toFun := fun t => Ideal.Quotient.mk I (g t + d t)
      map_zero' := by simp [d_zero]
      map_one' := by simp [d_one]
      map_add' := by
        intro x y
        simp only [map_add, d_add, add_add_add_comm]
      map_mul' := by
        intro x y
        rw [← map_mul]
        apply Ideal.Quotient.eq.mpr
        apply Ideal.mem_span_singleton.mpr
        have hprod : (p : R) ^ (a + 1) ∣ d x * d y := by
          change (p : R) ^ (a + 1) ∣ ((p : R) ^ a * c x) * ((p : R) ^ a * c y)
          rw [mul_mul_mul_comm, ← pow_add]
          exact (pow_dvd_pow _ (Nat.add_le_add_left ha a)).trans (dvd_mul_right _ _)
        have herr : g (x * y) + d (x * y) - (g x + d x) * (g y + d y) =
            ((p : R) - 1) * (d x * d y) := by
          rw [map_mul, d_mul]
          ring
        rw [herr]
        exact dvd_mul_of_dvd_right hprod _ }
  let : Algebra O R := (g.comp ψ).toAlgebra
  let : Algebra O B := ψ.toAlgebra
  have : Algebra.Smooth O B := hψ
  let q' : B →ₐ[O] R ⧸ I :=
    { q with
      commutes' := fun t => by
        change Ideal.Quotient.mk I (g (ψ t) + d (ψ t)) = Ideal.Quotient.mk I (g (ψ t))
        have hd : d (ψ t) = 0 := by
          apply mul_left_cancel₀ hp
          have hb : f (ψ t) = g (ψ t) := RingHom.congr_fun hbase t
          rw [← hdiv, hb, sub_self, mul_zero]
        rw [hd, add_zero] }
  have : IsAdicComplete I R :=
    inferInstanceAs (IsAdicComplete (Ideal.span {(p : R) ^ (a + 1)}) R)
  obtain ⟨z, hz⟩ := Algebra.FormallySmooth.exists_mkₐ_comp_eq_of_isAdicComplete q'
  have hzd (t : B) : (p : R) ^ (a + 1) ∣ z t - (g t + d t) := by
    apply Ideal.mem_span_singleton.mp
    apply Ideal.Quotient.eq.mp
    exact AlgHom.congr_fun hz t
  refine ⟨z.toRingHom, RingHom.ext z.commutes, ?_, ?_⟩
  · intro t
    have hz' := (pow_dvd_pow (p : R) (Nat.le_succ a)).trans (hzd t)
    have hd : (p : R) ^ a ∣ d t := dvd_mul_right _ _
    change (p : R) ^ a ∣ z t - g t
    rw [show z t - g t = z t - (g t + d t) + d t by ring]
    exact hz'.add hd
  · intro t
    obtain ⟨v, hv⟩ := hzd t
    refine ⟨-v, ?_⟩
    rw [pow_succ', hdiv]
    calc
      (p : R) * d t - p * (z t - g t) = -(p * (z t - (g t + d t))) := by ring
      _ = p * (p ^ (a + 1)) * -v := by rw [hv]; ring

variable {k : Type} [Field k] {A : SAV.AbVar k} {O : ValuationSubring k} (𝒜 : A.GoodModel O)
  {R : Type} [CommRing R] {f : O →+* R} {V : 𝒜.sch.left.Opens}

private theorem lies_in_chart_of_reduction [IsLocalRing R] (I : Ideal R) [IsLocalRing (R ⧸ I)]
    (hV₀ : ∀ t, unitSection 𝒜 t ∈ V) (X : 𝒜.PointOf f)
    (hX : 𝒜.pointMap (Ideal.Quotient.mk I) rfl X = 0) (t : Spec (.of R)) :
    (Additive.toMul X).left t ∈ V := by
  let q := CommRingCat.ofHom (Ideal.Quotient.mk I)
  let : IsLocalHom q.hom := IsLocalHom.of_surjective _ Ideal.Quotient.mk_surjective
  have hc : Spec.map q (IsLocalRing.closedPoint (R ⧸ I)) = IsLocalRing.closedPoint R :=
    Spec_closedPoint
  have h : Spec.map q ≫ (Additive.toMul X).left =
      (Additive.toMul (0 : 𝒜.PointOf ((Ideal.Quotient.mk I).comp f))).left :=
    congrArg (fun Q => (Additive.toMul Q).left) hX
  refine ((IsLocalRing.specializes_closedPoint t).map
    (Additive.toMul X).left.continuous).mem_open V.isOpen ?_
  rw [← hc]
  change (Spec.map q ≫ (Additive.toMul X).left) _ ∈ V
  rw [h, zero_left]
  exact hV₀ _

private theorem pointMap_eq_iff_coordinates (hV : IsAffineOpen V) (X Y : 𝒜.PointOf f)
    (x y : Γ(𝒜.sch.left, V) ⟶ CommRingCat.of R)
    (hx : affine hV x = (Additive.toMul X).left)
    (hy : affine hV y = (Additive.toMul Y).left) (r : R) :
    𝒜.pointMap (Ideal.Quotient.mk (Ideal.span {r})) rfl X =
      𝒜.pointMap (Ideal.Quotient.mk (Ideal.span {r})) rfl Y ↔
      ∀ t, r ∣ x.hom t - y.hom t := by
  let q := CommRingCat.ofHom (Ideal.Quotient.mk (Ideal.span {r}))
  have e : x ≫ q = y ≫ q ↔ ∀ t, r ∣ x.hom t - y.hom t := by
    simp only [← Ideal.mem_span_singleton, ← Ideal.Quotient.eq]
    exact CommRingCat.hom_ext_iff.trans RingHom.ext_iff
  rw [← e]
  constructor
  · intro h
    apply affine_injective hV
    rw [← pre_affine, ← pre_affine, hx, hy]
    exact congrArg (fun Q => (Additive.toMul Q).left) h
  · intro h
    apply Additive.toMul.injective
    apply Over.OverMorphism.ext
    have hh := congrArg (affine hV) h
    rw [← pre_affine, ← pre_affine, hx, hy] at hh
    exact hh

/-- Given an affine chart through the unit, lift the coordinate increments of `X`
divided by `p` to an integral point of the model, with the original increments
recovered modulo `p^(a+2)` after multiplying by `p`. -/
theorem exists_divided_coordinates [IsDomain R] [IsLocalRing R] (p : ℕ) (hp : (p : R) ≠ 0)
    {a : ℕ} (ha : 1 ≤ a) [IsAdicComplete (Ideal.span {(p : R) ^ (a + 1)}) R]
    [IsLocalRing (R ⧸ Ideal.span {(p : R) ^ (a + 1)})]
    (hV : IsAffineOpen V) (hV₀ : ∀ t, unitSection 𝒜 t ∈ V) (X : 𝒜.PointOf f)
    (hX : 𝒜.pointMap (Ideal.Quotient.mk (Ideal.span {(p : R) ^ (a + 1)})) rfl X = 0) :
    ∃ (Z : 𝒜.PointOf f) (u x z : Γ(𝒜.sch.left, V) ⟶ CommRingCat.of R),
      affine hV u = (Additive.toMul (0 : 𝒜.PointOf f)).left ∧
      affine hV x = (Additive.toMul X).left ∧
      affine hV z = (Additive.toMul Z).left ∧
      𝒜.pointMap (Ideal.Quotient.mk (Ideal.span {(p : R) ^ a})) rfl Z = 0 ∧
      ∀ t, (p : R) ^ (a + 2) ∣ x.hom t - u.hom t - p * (z.hom t - u.hom t) := by
  obtain ⟨u, hu⟩ := affine_exists hV (Additive.toMul (0 : 𝒜.PointOf f)).left (by
    rw [zero_left]; exact fun t => hV₀ _)
  obtain ⟨x, hx⟩ := affine_exists hV (Additive.toMul X).left
    (lies_in_chart_of_reduction 𝒜 _ hV₀ X hX)
  obtain ⟨ψ, hψ⟩ := Spec.map_surjective (hV.fromSpec ≫ 𝒜.sch.hom)
  have hs : ψ.hom.Smooth := by
    apply (HasRingHomProperty.Spec_iff (P := @Smooth)).mp
    rw [hψ]
    infer_instance
  have hbase (P : 𝒜.PointOf f) (w : Γ(𝒜.sch.left, V) ⟶ CommRingCat.of R)
      (hw : affine hV w = (Additive.toMul P).left) : w.hom.comp ψ.hom = f := by
    have h : ψ ≫ w = CommRingCat.ofHom f := by
      apply Spec.map_injective
      rw [Spec.map_comp, hψ, ← Category.assoc]
      change affine hV w ≫ 𝒜.sch.hom = _
      rw [hw, Over.w (Additive.toMul P)]
      rfl
    exact congrArg CommRingCat.Hom.hom h
  have hu' := hbase 0 u hu
  obtain ⟨z, hz, hz₀, hz₁⟩ := exists_smooth_division p hp ha ψ.hom hs x.hom u.hom
    ((hbase X x hx).trans hu'.symm)
    ((pointMap_eq_iff_coordinates 𝒜 hV X 0 x u hx hu _).mp (hX.trans (map_zero _).symm))
  have hz' : affine hV (CommRingCat.ofHom z) ≫ 𝒜.sch.hom = Spec.map (CommRingCat.ofHom f) := by
    rw [affine, Category.assoc, ← hψ, ← Spec.map_comp]
    exact congrArg Spec.map (CommRingCat.hom_ext (hz.trans hu'))
  let Z : 𝒜.PointOf f := Additive.ofMul (Over.homMk _ hz')
  refine ⟨Z, u, x, CommRingCat.ofHom z, hu, hx, rfl, ?_, hz₁⟩
  exact ((pointMap_eq_iff_coordinates 𝒜 hV Z 0 (CommRingCat.ofHom z) u rfl hu _).mpr hz₀).trans
    (map_zero _)

end SectionConjecture.ReductionKernel
