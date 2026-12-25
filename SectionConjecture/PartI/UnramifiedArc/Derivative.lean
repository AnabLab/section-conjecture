import SectionConjecture.AbelianVarieties.ReductionKernel
import Mathlib.Algebra.DualNumber
import Mathlib.RingTheory.PowerSeries.Derivative

/-!
# Derivatives of multiples of integral arcs

Draft §2, proof of Lemma 2.5 (`intnorms.tex`, lines 365–416).
-/

noncomputable section

open AlgebraicGeometry CategoryTheory
open scoped PowerSeries

namespace SectionConjecture.LocalCover

/-- The first-order jet of a power series, reduced along a ring map. -/
private def powerSeriesJet {R S : Type} [CommRing R] [CommRing S]
    (q : PowerSeries R →+* S) : PowerSeries R →+* DualNumber S where
  toFun F := ⟨q F, q (PowerSeries.derivative F)⟩
  map_one' := TrivSqZeroExt.ext (map_one q) (by
    change q (PowerSeries.derivative 1) = 0
    rw [PowerSeries.derivative_one, map_zero])
  map_mul' F G := TrivSqZeroExt.ext (map_mul q F G) (by
    change q (PowerSeries.derivative (F * G)) =
      q F * q (PowerSeries.derivative G) + q (PowerSeries.derivative F) * q G
    simp only [PowerSeries.derivative.leibniz, smul_eq_mul, map_add, map_mul]
    rw [mul_comm (q G)])
  map_zero' := TrivSqZeroExt.ext (map_zero q) (by
    change q (PowerSeries.derivative 0) = 0
    simp)
  map_add' F G := TrivSqZeroExt.ext (map_add q F G) (by
    change q (PowerSeries.derivative (F + G)) =
      q (PowerSeries.derivative F) + q (PowerSeries.derivative G)
    simp)

private theorem pointMap_nsmul_eq_of_dualNumber {T S k : Type}
    [CommRing T] [CommRing S] [Field k] {A : SAV.AbVar k} {O : ValuationSubring k}
    (𝒜 : A.GoodModel O) {a : O →+* T} (jet trivialJet : T →+* DualNumber S)
    (hbase : trivialJet.comp a = jet.comp a)
    (hfst : ∀ t, (jet t).fst = (trivialJet t).fst) (n : ℕ) (hn : (n : S) = 0)
    (Q : 𝒜.PointOf a) :
    𝒜.pointMap (S' := DualNumber S) jet rfl (n • Q) =
      𝒜.pointMap (S' := DualNumber S) trivialJet hbase (n • Q) := by
  let pr : DualNumber S →+* S := (TrivSqZeroExt.fstHom S S S).toRingHom
  have hpr : pr.comp jet = pr.comp trivialJet := RingHom.ext hfst
  have hsurj : Function.Surjective pr := fun s => ⟨TrivSqZeroExt.inl s, rfl⟩
  have hsq (s t : DualNumber S) (hs : pr s = 0) (ht : pr t = 0) : s * t = 0 := by
    change s.fst = 0 at hs
    change t.fst = 0 at ht
    apply TrivSqZeroExt.ext
    · simp [hs, ht]
    · simp [hs, ht]
  have hn' : (n : DualNumber S) = 0 :=
    (map_natCast (TrivSqZeroExt.inlHom S S) n).symm.trans (by rw [hn, map_zero])
  -- The difference of the two jets lies in the square-zero kernel.
  let qJet := 𝒜.pointMap (S' := DualNumber S) jet rfl Q
  let qTrivial := 𝒜.pointMap (S' := DualNumber S) trivialJet hbase Q
  have hred : 𝒜.pointMap pr rfl (qJet - qTrivial) = 0 := by
    dsimp only [qJet, qTrivial]
    rw [map_sub, pointMap_pointMap, pointMap_pointMap, sub_eq_zero]
    exact ReductionKernel.pointMap_congr' 𝒜 hpr _ Q
  have hdiff := 𝒜.nsmul_eq_zero_of_pointMap_eq_zero pr rfl hsurj hsq
    (n := n) (fun s _ => by rw [hn', zero_mul]) hred
  rw [nsmul_sub, sub_eq_zero] at hdiff
  rw [map_nsmul, map_nsmul]
  exact hdiff

private theorem comp_eq_of_pointMap_eq {T S B k : Type}
    [CommRing T] [CommRing S] [CommRing B] [Field k] {A : SAV.AbVar k} {O : ValuationSubring k}
    (𝒜 : A.GoodModel O) {a : O →+* T} {a' : O →+* S} (j₁ j₂ : T →+* S)
    (h₁ : j₁.comp a = a') (h₂ : j₂.comp a = a') (P : 𝒜.PointOf a)
    (hpoint : 𝒜.pointMap j₁ h₁ P = 𝒜.pointMap j₂ h₂ P)
    (i : Spec (.of B) ⟶ 𝒜.sch.left) [Mono i] (g : B →+* T)
    (hg : Spec.map (CommRingCat.ofHom g) ≫ i = (Additive.toMul P).left) :
    j₁.comp g = j₂.comp g := by
  have hscheme :
      Spec.map (CommRingCat.ofHom j₁) ≫ (Additive.toMul P).left =
        Spec.map (CommRingCat.ofHom j₂) ≫ (Additive.toMul P).left :=
    congrArg (fun P => (Additive.toMul P).left) hpoint
  rw [← hg, ← Category.assoc, ← Category.assoc] at hscheme
  have hmaps : CommRingCat.ofHom g ≫ CommRingCat.ofHom j₁ =
      CommRingCat.ofHom g ≫ CommRingCat.ofHom j₂ := by
    apply Spec.map_injective
    rw [Spec.map_comp, Spec.map_comp]
    exact (cancel_mono i).mp hscheme
  exact congrArg CommRingCat.Hom.hom hmaps

private theorem map_derivative_eq_zero_of_nsmul_point {R B S : Type}
    [CommRing R] [CommRing B] [CommRing S]
    {k : Type} [Field k] {A : SAV.AbVar k} {O : ValuationSubring k}
    (𝒜 : A.GoodModel O) (f : O →+* R) (n : ℕ) (Q : 𝒜.PointOf (PowerSeries.C.comp f))
    (i : Spec (.of B) ⟶ 𝒜.sch.left) [Mono i] (g : B →+* PowerSeries R)
    (hg : Spec.map (CommRingCat.ofHom g) ≫ i = (Additive.toMul (n • Q)).left)
    (q : PowerSeries R →+* S) (hS : (n : S) = 0) (b : B) :
    q (PowerSeries.derivative (g b)) = 0 := by
  let jet : PowerSeries R →+* DualNumber S := powerSeriesJet q
  let trivialJet : PowerSeries R →+* DualNumber S := (TrivSqZeroExt.inlHom S S).comp q
  -- Both jets have the same structure map because differentiation kills constants.
  have hbase : trivialJet.comp (PowerSeries.C.comp f) = jet.comp (PowerSeries.C.comp f) :=
    RingHom.ext fun o => TrivSqZeroExt.ext rfl (by
      change 0 = q (PowerSeries.derivative (PowerSeries.C (f o)))
      rw [PowerSeries.derivative_C, map_zero])
  have hpoint := pointMap_nsmul_eq_of_dualNumber 𝒜 (S := S) (a := PowerSeries.C.comp f)
    jet trivialJet hbase (fun _ => rfl) n hS Q
  have hmaps : jet.comp g = trivialJet.comp g :=
    comp_eq_of_pointMap_eq 𝒜 (S := DualNumber S) (a := PowerSeries.C.comp f)
      (a' := jet.comp (PowerSeries.C.comp f)) jet trivialJet rfl hbase (n • Q) hpoint i g hg
  exact congrArg (fun (h : B →+* DualNumber S) => (h b).snd) hmaps

/-- The derivative of an affine coordinate of `[n]Q` is divisible by `n`
(draft §2, proof of Lemma 2.5, `intnorms.tex` l.377–383). -/
theorem dvd_derivative_of_nsmul_point {R B : Type} [CommRing R] [CommRing B]
    {k : Type} [Field k] {A : SAV.AbVar k} {O : ValuationSubring k}
    (𝒜 : A.GoodModel O) (f : O →+* R) (n : ℕ) (Q : 𝒜.PointOf (PowerSeries.C.comp f))
    (i : Spec (.of B) ⟶ 𝒜.sch.left) [Mono i] (g : B →+* PowerSeries R)
    (hg : Spec.map (CommRingCat.ofHom g) ≫ i = (Additive.toMul (n • Q)).left) (b : B) :
    (n : PowerSeries R) ∣ PowerSeries.derivative (g b) := by
  let I : Ideal (PowerSeries R) := Ideal.span {(n : PowerSeries R)}
  let q : PowerSeries R →+* PowerSeries R ⧸ I := Ideal.Quotient.mk I
  have hq : q (n : PowerSeries R) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _)
  have hn := (map_natCast q n).symm.trans hq
  have hzero := map_derivative_eq_zero_of_nsmul_point 𝒜 f n Q i g hg q hn b
  exact Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp hzero)

/-- Coefficientwise divisibility for the derivative of an affine coordinate of `[n]Q`
(draft §2, proof of Lemma 2.5, `intnorms.tex` l.377–383). -/
theorem dvd_coeff_derivative_of_nsmul_point {R B : Type} [CommRing R] [CommRing B]
    {k : Type} [Field k] {A : SAV.AbVar k} {O : ValuationSubring k}
    (𝒜 : A.GoodModel O) (f : O →+* R) (n : ℕ) (Q : 𝒜.PointOf (PowerSeries.C.comp f))
    (i : Spec (.of B) ⟶ 𝒜.sch.left) [Mono i] (g : B →+* PowerSeries R)
    (hg : Spec.map (CommRingCat.ofHom g) ≫ i = (Additive.toMul (n • Q)).left)
    (b : B) (j : ℕ) :
    (n : R) ∣ ((j + 1 : ℕ) : R) * PowerSeries.coeff (j + 1) (g b) := by
  obtain ⟨H, hH⟩ := dvd_derivative_of_nsmul_point 𝒜 f n Q i g hg b
  refine ⟨PowerSeries.coeff j H, ?_⟩
  simpa only [PowerSeries.coeff_derivative, PowerSeries.coeff_natCast_mul, Nat.cast_add,
    Nat.cast_one, mul_comm (PowerSeries.coeff (j + 1) (g b))] using
    congrArg (PowerSeries.coeff j) hH

end SectionConjecture.LocalCover
