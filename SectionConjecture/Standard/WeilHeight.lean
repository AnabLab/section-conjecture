import SectionConjecture.AbelianVarieties.NeronTate
import Mathlib.NumberTheory.Padics.Complex
import OAI.NumberTheory.Transcendence.Arith.AlgHeight.Operations

/-!
# Weil heights under a morphism from an affine variety to projective space

Functoriality of the Weil height (Hindry–Silverman, Theorem B.2.5(a)) for a morphism
`Spec R → ℙ^σ` given by generating sections: on finitely many principal opens the ratios of
the sections are polynomials in generators of `R`, and the height bounds for polynomial
expressions of openai/math give the estimate.
-/

open CategoryTheory Limits AlgebraicGeometry SAV OAI.NumberTheory.Transcendence SectionConjecture

namespace SectionConjecture.Standard


section Local

open Scheme LineBundle Topology

variable {R : Type} [CommRing R] {σ : Type}

/-- On the principal open `D(f)`, the family `t` is proportional to the family `a` of
elements of `R`, up to the power `f ^ n`. -/
def GoodDenom (t : σ → (Sp R).Raw) (f : R) : Prop :=
  ∃ (i : σ) (n : ℕ) (a : σ → R), ∀ z : Sp R, IsUnit (Sp.raw f z) →
    IsUnit (t i z) ∧ ∀ j, Sp.raw f z ^ n * t j z = Sp.raw (a j) z * t i z

theorem raw_eq_germ_symm (s : Γ(Sp R, ⊤)) (z : Sp R) :
    Sp.raw (Sp.global.symm s) z = (Sp R).germOs ⊤ z trivial s := by
  rw [Sp.raw_eq_germ, RingEquiv.apply_symm_apply]

theorem exists_goodDenom [Finite σ] {L : (Sp R).Line} {t : σ → (Sp R).Raw}
    (ht : L.Generates t) (y : Sp R) : ∃ f, IsUnit (Sp.raw f y) ∧ GoodDenom t f := by
  obtain ⟨i, hi⟩ := ht.exists_isUnit y
  have hu := (ht.reg i y).unitize hi
  have hw := fun j => (Sp R).regAt_𝒪.mp (hu.frame_iff.mp (ht.reg j y))
  choose U hyU sec hsec using hw
  have hsec' : ∀ j z (hz : z ∈ U j), ((unitize (t i))⁻¹).val z * t j z =
      (Sp R).germOs (U j) z hz (sec j) := fun j z hz => hsec j z hz
  have hev : ∀ᶠ z in 𝓝 y, IsUnit (t i z) ∧ ∀ j, z ∈ U j :=
    ((ht.reg i y).eventually_isUnit hi).and
      (Filter.eventually_all.mpr fun j => (U j).isOpen.mem_nhds (hyU j))
  obtain ⟨V, hVsub, hVo, hyV⟩ := mem_nhds_iff.mp hev
  obtain ⟨_, ⟨s, rfl⟩, hys, hsV⟩ :=
    (TopologicalSpace.Opens.isBasis_iff_nbhd.mp (isBasis_basicOpen (Sp R)))
      (show y ∈ (⟨V, hVo⟩ : (Sp R).Opens) from hyV)
  have hsU : ∀ j, (Sp R).basicOpen s ≤ U j := fun j z hz => (hVsub (hsV hz)).2 j
  obtain ⟨⟨b, hb⟩, hb'⟩ := IsLocalization.exist_integer_multiples_of_finite
    (Submonoid.powers s) (fun j => (Sp R).presheaf.map (homOfLE (hsU j)).op (sec j))
  obtain ⟨n, rfl⟩ := hb
  choose a ha using hb'
  refine ⟨Sp.global.symm s, ?_, i, n, fun j => Sp.global.symm (a j), fun z hz => ?_⟩
  · rw [raw_eq_germ_symm]
    exact ((Sp R).mem_basicOpen_top s y).mp hys
  rw [raw_eq_germ_symm] at hz
  have hz' : z ∈ (Sp R).basicOpen s := ((Sp R).mem_basicOpen_top s z).mpr hz
  obtain ⟨hti, hzU⟩ := hVsub (hsV hz')
  refine ⟨hti, fun j => ?_⟩
  have hA : (Sp R).germOs ⊤ z trivial (a j) =
      (Sp R).germOs ⊤ z trivial s ^ n * (Sp R).germOs (U j) z (hzU j) (sec j) := by
    have := congrArg ((Sp R).germOs _ z hz') (ha j)
    simp only [Algebra.smul_def, map_mul, map_pow, RingHom.algebraMap_toAlgebra] at this
    rw [(Sp R).germOs_res, (Sp R).germOs_res, (Sp R).germOs_res] at this
    exact this
  have hinv : (unitize (t i)).val z * ((unitize (t i))⁻¹).val z = 1 := by
    rw [← Pi.mul_apply, Units.mul_inv]
    rfl
  have e1 : t j z = t i z * (((unitize (t i))⁻¹).val z * t j z) := by
    rw [← mul_assoc, ← unitize_apply hti, hinv, one_mul]
  rw [raw_eq_germ_symm, raw_eq_germ_symm, e1, hsec' j z (hzU j), hA]
  ring

theorem not_mem_of_isUnit_raw {f : R} {y : Sp R} (hf : IsUnit (Sp.raw f y)) :
    f ∉ y.asIdeal := by
  have h : y ∈ (Sp R).basicOpen (Sp.global f) :=
    ((Sp R).mem_basicOpen_top _ y).mpr (by rw [Sp.raw_eq_germ] at hf; exact hf)
  rw [show Sp.global f = (Scheme.ΓSpecIso (CommRingCat.of R)).inv f from rfl,
    basicOpen_eq_of_affine] at h
  exact (PrimeSpectrum.mem_basicOpen _ _).mp h

theorem exists_finset_goodDenom [Finite σ] {L : (Sp R).Line} {t : σ → (Sp R).Raw}
    (ht : L.Generates t) :
    ∃ S : Finset R, (∀ f ∈ S, GoodDenom t f) ∧ (1 : R) ∈ Ideal.span (S : Set R) := by
  have htop : Ideal.span {f | GoodDenom t f} = ⊤ := by
    by_contra h
    obtain ⟨M, hM, hle⟩ := Ideal.exists_le_maximal _ h
    obtain ⟨f, hf, hg⟩ := exists_goodDenom ht (⟨M, hM.isPrime⟩ : PrimeSpectrum R)
    exact not_mem_of_isUnit_raw hf (hle (Ideal.subset_span hg))
  have h1 : (1 : R) ∈ Ideal.span {f | GoodDenom t f} := htop ▸ Submodule.mem_top
  obtain ⟨S, hS, h1⟩ := Submodule.mem_span_finite_of_mem_span h1
  exact ⟨S, fun f hf => hS hf, h1⟩

/-- Evaluating the relation of `GoodDenom` at a point with values in a field. -/
theorem eval_of_goodDenom {A : Type} [Field A] {t : σ → (Sp R).Raw} {f : R} {i : σ} {n : ℕ}
    {a : σ → R} (h : ∀ z : Sp R, IsUnit (Sp.raw f z) →
      IsUnit (t i z) ∧ ∀ j, Sp.raw f z ^ n * t j z = Sp.raw (a j) z * t i z)
    (x : (Sp R).pt A) (hx : x.toRingHom f ≠ 0) :
    x.eval (t i) ≠ 0 ∧
      ∀ j, x.toRingHom f ^ n * x.eval (t j) = x.toRingHom (a j) * x.eval (t i) := by
  have hz : IsUnit (Sp.raw f x.support) := by
    refine isUnit_of_map_unit x.evalOs _ ?_
    rw [← Scheme.pt.eval_def, Sp.eval_raw]
    exact hx.isUnit
  obtain ⟨hi, hj⟩ := h _ hz
  refine ⟨(hi.map x.evalOs).ne_zero, fun j => ?_⟩
  have := congrArg x.evalOs (hj j)
  simp only [map_mul, map_pow] at this
  rw [← Sp.eval_raw, ← Sp.eval_raw, Scheme.pt.eval_def, Scheme.pt.eval_def,
    Scheme.pt.eval_def, Scheme.pt.eval_def]
  exact this

theorem exists_ne_zero_of_one_mem {A : Type} [Field A] {S : Finset R}
    (h1 : (1 : R) ∈ Ideal.span (S : Set R)) (g : R →+* A) : ∃ f ∈ S, g f ≠ 0 := by
  by_contra h
  push Not at h
  have : Ideal.span (S : Set R) ≤ RingHom.ker g :=
    Ideal.span_le.mpr fun f hf => RingHom.mem_ker.mpr (h f hf)
  exact one_ne_zero ((map_one g).symm.trans (RingHom.mem_ker.mp (this h1)))

end Local

section Heights

open Arith MvPolynomial

variable {K : Type} [Field K] [CharZero K] [Algebra.IsAlgebraic ℚ K]

theorem exists_height_eval_le {ι : Type} [Fintype ι] (Q : MvPolynomial ι K) :
    ∃ C₀ C₁ : ℝ, ∀ y : ι → K, height (eval y Q) ≤ C₀ + C₁ * affineHeight y := by
  refine ⟨Real.log Q.support.card + ∑ d ∈ Q.support, height (Q.coeff d),
    ∑ d ∈ Q.support, ∑ i, (d i : ℝ), fun y => ?_⟩
  rw [eval_eq']
  calc height (∑ d ∈ Q.support, Q.coeff d * ∏ i, y i ^ d i)
      ≤ Real.log Q.support.card + ∑ d ∈ Q.support, height (Q.coeff d * ∏ i, y i ^ d i) :=
        height_sum_le _ _
    _ ≤ Real.log Q.support.card + ∑ d ∈ Q.support,
          (height (Q.coeff d) + ∑ i, (d i : ℝ) * affineHeight y) := by
        gcongr with d hd
        refine (height_mul_le _ _).trans (add_le_add_right ((height_prod_le _ _).trans
          (Finset.sum_le_sum fun i _ => ?_)) _)
        rw [height_pow]
        exact mul_le_mul_of_nonneg_left (height_le_affineHeight (Set.finite_range y) i)
          (Nat.cast_nonneg _)
    _ = _ := by
        simp only [Finset.sum_add_distrib, Finset.sum_mul]
        ring

theorem exists_projectiveHeight_eval_le {ι κ : Type} [Fintype ι] [Fintype κ]
    (Q : κ → MvPolynomial ι K) : ∃ B : ℝ, 0 ≤ B ∧ ∀ y : ι → K,
      projectiveHeight (fun k => eval y (Q k)) ≤ B * (1 + affineHeight y) := by
  choose C₀ C₁ hC using fun k => exists_height_eval_le (Q k)
  refine ⟨∑ k, (|C₀ k| + |C₁ k|), Finset.sum_nonneg fun k _ => by positivity, fun y => ?_⟩
  have hA := affineHeight_nonneg y
  calc projectiveHeight (fun k => eval y (Q k))
      ≤ affineHeight (fun k => eval y (Q k)) := projectiveHeight_le_affineHeight _
    _ ≤ ∑ k, height (eval y (Q k)) := affineHeight_le_sum _
    _ ≤ ∑ k, (|C₀ k| + |C₁ k|) * (1 + affineHeight y) := by
        refine Finset.sum_le_sum fun k _ => (hC k y).trans ?_
        nlinarith [le_abs_self (C₀ k), le_abs_self (C₁ k), abs_nonneg (C₀ k),
          abs_nonneg (C₁ k)]
    _ = _ := by rw [Finset.sum_mul]

end Heights

theorem projectiveHeight_mul_le_of_isAlgebraic {E ι : Type} [Field E] [CharZero E] [Finite ι]
    (c : E) (x : ι → E) (hx : ∀ i, IsAlgebraic ℚ (x i)) :
    Arith.projectiveHeight (fun i => c * x i) ≤ Arith.projectiveHeight x := by
  by_cases hc : IsAlgebraic ℚ c
  · let K := algebraicClosure ℚ E
    let x' : ι → K := fun i => ⟨x i, mem_algebraicClosure_iff.mpr (hx i)⟩
    let c' : K := ⟨c, mem_algebraicClosure_iff.mpr hc⟩
    calc Arith.projectiveHeight (fun i => c * x i)
        = Arith.projectiveHeight (fun i => K.val (c' * x' i)) := rfl
      _ = Arith.projectiveHeight (fun i => c' * x' i) := Arith.projectiveHeight_map _ _
      _ ≤ Arith.projectiveHeight x' := Arith.projectiveHeight_mul_le (Set.finite_range _) c'
      _ = Arith.projectiveHeight (fun i => K.val (x' i)) := (Arith.projectiveHeight_map _ _).symm
      _ = Arith.projectiveHeight x := rfl
  by_cases h0 : ∀ i, c * x i = 0
  · have : (fun i => c * x i) = fun _ : ι => algebraMap ℚ E 0 := by
      funext i
      simp [h0 i]
    rw [this, Arith.projectiveHeight_map, Arith.projectiveHeight_const]
    exact Arith.projectiveHeight_nonneg _
  push Not at h0
  obtain ⟨i, hi⟩ := h0
  rw [Arith.projectiveHeight_junk]
  · exact Arith.projectiveHeight_nonneg _
  rintro ⟨hf, hpos⟩
  have h1 := (Arith.jointDegree_pos_iff_of_finite hf).mp hpos i
  have hxi : x i ≠ 0 := right_ne_zero_of_mul hi
  apply hc
  have : c = c * x i / x i := (mul_div_cancel_right₀ c hxi).symm
  rw [this, ← mem_algebraicClosure_iff (F := ℚ) (E := E)]
  exact div_mem (mem_algebraicClosure_iff.mpr h1) (mem_algebraicClosure_iff.mpr (hx i))

variable {p : ℕ} [Fact p.Prime] {F : IntermediateField ℚ ℂ_[p]}

theorem toRingHom_specMap {R : Type} [CommRing R] [Algebra F R] (g : R →ₐ[F] ℂ_[p]) :
    (⟨(specMap g).left⟩ : (spec F R).left.pt ℂ_[p]).toRingHom = g.toRingHom :=
  Sp.toRingHom_pt g.toRingHom

/-- Functoriality of the Weil height for a morphism to projective
space. Let `F` be a number field, `R` an `F`-algebra generated by a finite set `r`, and
`φ : Spec R → ℙ^σ` the morphism given by sections `t` generating a line bundle. Then
there is `B` with `h(φ(x)) ≤ B (1 + h(r(x)))` for every point `x` of `Spec R` with
algebraic coordinates, where `h(r(x))` is the affine height of the coordinates
`(ρ(x))_{ρ ∈ r}` of `x` in the embedding `Spec R ⊆ 𝔸^r`.

Hindry–Silverman, *Diophantine Geometry*, Theorem B.2.5(a): a rational map
`ℙ^n ⇢ ℙ^m` of degree `d` satisfies `h(φ(x)) ≤ d h(x) + O(1)` where it is defined.
Here `φ` is given by finitely many such rational maps (the ratios `t j / t i`, written
as quotients of polynomials in `r` on finitely many principal opens covering
`Spec R`); compare Bombieri–Gubler, *Heights in Diophantine Geometry*, §2.4 (the
Weil height machine, functoriality). -/
theorem exists_projectiveHeight_le [FiniteDimensional ℚ F] {R : Type} [CommRing R]
    [Algebra F R] {σ : Type} [Finite σ] {L : (spec F R).left.Line}
    {t : σ → (spec F R).left.Raw} (ht : L.Generates t) (r : Finset R)
    (hr : Algebra.adjoin F (r : Set R) = ⊤) :
    ∃ B : ℝ, ∀ g : R →ₐ[F] ℂ_[p], (∀ x, IsAlgebraic ℚ (g x)) →
      Arith.projectiveHeight
          (fun i => (⟨(specMap g).left⟩ : (spec F R).left.pt ℂ_[p]).eval (t i)) ≤
        B * (1 + Arith.affineHeight fun x : r => g x) := by
  classical
  have := Fintype.ofFinite σ
  obtain ⟨S, hS, h1⟩ := exists_finset_goodDenom (R := R) ht
  choose i n a ha using hS
  have hpoly : ∀ b : R, ∃ P : MvPolynomial r F,
      MvPolynomial.aeval (fun x : r => (x : R)) P = b := by
    intro b
    have hb : b ∈ Algebra.adjoin F (Set.range (fun x : r => (x : R))) := by
      rw [Subtype.range_coe_subtype, Finset.setOfPred_mem, hr]
      trivial
    rw [Algebra.adjoin_range_eq_range_aeval] at hb
    exact hb
  choose P hP using hpoly
  let K := algebraicClosure ℚ ℂ_[p]
  have hFK : F ≤ K.restrictScalars ℚ := fun c hc =>
    mem_algebraicClosure_iff.mpr
      ((Algebra.IsAlgebraic.isAlgebraic (⟨c, hc⟩ : F)).algHom F.val)
  let ι : F →+* K := (IntermediateField.inclusion hFK).toRingHom
  let Q : S → σ → MvPolynomial r K := fun f j => (P (a f.1 f.2 j)).map ι
  choose B hB0 hB using fun f : S => exists_projectiveHeight_eval_le (Q f)
  refine ⟨∑ f, B f, fun g hg => ?_⟩
  set x : (spec F R).left.pt ℂ_[p] := ⟨(specMap g).left⟩
  have hx : x.toRingHom = g.toRingHom := toRingHom_specMap g
  obtain ⟨f, hfS, hf⟩ := exists_ne_zero_of_one_mem h1 g.toRingHom
  obtain ⟨hti, hrel⟩ := eval_of_goodDenom (ha f hfS) x (by rw [hx]; exact hf)
  rw [hx] at hrel
  let y : r → K := fun c => ⟨g c, mem_algebraicClosure_iff.mpr (hg c)⟩
  have hG : ∀ j, g (a f hfS j) = K.val (MvPolynomial.eval y (Q ⟨f, hfS⟩ j)) := by
    intro j
    rw [← hP (a f hfS j), ← AlgHom.comp_apply, MvPolynomial.comp_aeval,
      MvPolynomial.aeval_def, MvPolynomial.eval_map]
    change _ = (K.val : K →+* ℂ_[p]) _
    rw [MvPolynomial.eval₂_comp_left]
    rfl
  have hT : (fun j => x.eval (t j)) = fun j =>
      (x.eval (t (i f hfS)) / g f ^ n f hfS) * K.val (MvPolynomial.eval y (Q ⟨f, hfS⟩ j)) := by
    funext j
    have := hrel j
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe] at this
    rw [← hG, div_mul_eq_mul_div, eq_div_iff (pow_ne_zero _ (show g f ≠ 0 from hf)),
      mul_comm _ (g f ^ _), this,
      mul_comm]
  rw [hT]
  calc _ ≤ Arith.projectiveHeight
        (fun j => K.val (MvPolynomial.eval y (Q ⟨f, hfS⟩ j))) :=
        projectiveHeight_mul_le_of_isAlgebraic _ _ fun j =>
          mem_algebraicClosure_iff.mp (MvPolynomial.eval y (Q ⟨f, hfS⟩ j)).2
    _ = Arith.projectiveHeight (fun j => MvPolynomial.eval y (Q ⟨f, hfS⟩ j)) :=
        Arith.projectiveHeight_map _ _
    _ ≤ B ⟨f, hfS⟩ * (1 + Arith.affineHeight y) := hB _ y
    _ = B ⟨f, hfS⟩ * (1 + Arith.affineHeight fun c : r => g c) := by
        rw [← Arith.affineHeight_map K.val y]
        rfl
    _ ≤ (∑ f, B f) * (1 + Arith.affineHeight fun c : r => g c) := by
        gcongr
        · have := Arith.affineHeight_nonneg fun c : r => g c
          linarith
        · exact Finset.single_le_sum (fun f _ => hB0 f) (Finset.mem_univ _)

local notation "F̄" => algebraicClosure F ℂ_[p]

end SectionConjecture.Standard
