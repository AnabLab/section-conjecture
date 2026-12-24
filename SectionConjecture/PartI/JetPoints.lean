import SectionConjecture.PartI.JetSchemes
import SectionConjecture.Foundations.AffinePoints
import Mathlib.RingTheory.WittVector.Teichmuller
import Mathlib.RingTheory.Spectrum.Prime.Homeomorph
import Mathlib.AlgebraicGeometry.Gluing

/-!
# Gluing ordinary and Witt-vector points

For the representability argument of §2 (Lemma 2.3), we need descent on principal open
covers of affine test schemes. For Witt-vector points the key is that localizing the
coefficient ring at `r` localizes length-two Witt vectors at the Teichmüller lift of `r`.
We use this to glue both kinds of points and to promote a local comparison to an equivalence.
-/

noncomputable section

namespace SectionConjecture.LocalCover

open AlgebraicGeometry CategoryTheory Limits

private def localizationOpenCover {A ι : Type} [CommRing A] (r : ι → A)
    (hr : Ideal.span (Set.range r) = ⊤) (B : ι → Type) [∀ i, CommRing (B i)]
    [∀ i, Algebra A (B i)] [∀ i, IsLocalization.Away (r i) (B i)] :
    (Spec (.of A)).AffineOpenCover where
  I₀ := ι
  X i := .of (B i)
  f i := Spec.map (CommRingCat.ofHom (algebraMap A (B i)))
  idx := (Scheme.affineOpenCoverOfSpanRangeEqTop (R := CommRingCat.of A) r hr).idx
  covers x := by
    let 𝒰 := Scheme.affineOpenCoverOfSpanRangeEqTop (R := CommRingCat.of A) r hr
    let i : ι := 𝒰.idx x
    change x ∈ Set.range (PrimeSpectrum.comap (algebraMap A (B i)))
    rw [PrimeSpectrum.localization_away_comap_range (B i) (r i)]
    have hx := 𝒰.covers x
    change x ∈ Set.range (PrimeSpectrum.comap (algebraMap A (Localization.Away (r i)))) at hx
    rwa [PrimeSpectrum.localization_away_comap_range (Localization.Away (r i)) (r i)] at hx
  map_prop i := by
    let e := (IsLocalization.algEquiv (Submonoid.powers (r i))
      (Localization.Away (r i)) (B i)).toRingEquiv.toCommRingCatIso
    change IsOpenImmersion (Spec.map (CommRingCat.ofHom (algebraMap A (B i))))
    have he : Spec.map e.hom ≫
        Spec.map (CommRingCat.ofHom (algebraMap A (Localization.Away (r i)))) =
        Spec.map (CommRingCat.ofHom (algebraMap A (B i))) := by
      rw [← Spec.map_comp]
      apply congrArg Spec.map
      ext a
      exact (IsLocalization.algEquiv _ _ _).commutes a
    rw [← he]
    infer_instance

/-- Points over a base scheme glue uniquely along a basic-open cover of the source spectrum.
Compatibility can be tested after maps from pairs of the localization rings to a common ring. -/
theorem existsUnique_specOver_of_localizations {O A ι : Type} [CommRing O] [CommRing A]
    (o : O →+* A) (r : ι → A) (hr : Ideal.span (Set.range r) = ⊤)
    (B : ι → Type) [∀ i, CommRing (B i)] [∀ i, Algebra A (B i)]
    [∀ i, IsLocalization.Away (r i) (B i)] (Z : Over (Spec (.of O)))
    (q : ∀ i, specOver ((algebraMap A (B i)).comp o) ⟶ Z)
    (hq : ∀ (i j : ι) (T : Type) [CommRing T] (a : B i →+* T) (b : B j →+* T),
      a.comp (algebraMap A (B i)) = b.comp (algebraMap A (B j)) →
      Spec.map (CommRingCat.ofHom a) ≫ (q i).left =
        Spec.map (CommRingCat.ofHom b) ≫ (q j).left) :
    ∃! qGlobal : specOver o ⟶ Z,
      ∀ i, specOverMap (algebraMap A (B i)) rfl ≫ qGlobal = q i := by
  let d (i : ι) : Spec (.of (B i)) ⟶ Spec (.of A) :=
    Spec.map (CommRingCat.ofHom (algebraMap A (B i)))
  let 𝒰 := (localizationOpenCover r hr B).openCover
  have hglue (i j : ι) :
      pullback.fst (d i) (d j) ≫ (q i).left =
        pullback.snd (d i) (d j) ≫ (q j).left := by
    let P := pullback (d i) (d j)
    let 𝒱 := P.affineOpenCover
    refine 𝒱.openCover.hom_ext _ _ fun k ↦ ?_
    change 𝒱.I₀ at k
    let f := 𝒱.f k ≫ pullback.fst (d i) (d j)
    let g := 𝒱.f k ≫ pullback.snd (d i) (d j)
    let a : B i →+* 𝒱.X k := (Spec.preimage f).hom
    let b : B j →+* 𝒱.X k := (Spec.preimage g).hom
    have ha : Spec.map (CommRingCat.ofHom a) = f := Spec.map_preimage f
    have hb : Spec.map (CommRingCat.ofHom b) = g := Spec.map_preimage g
    have hab : a.comp (algebraMap A (B i)) = b.comp (algebraMap A (B j)) := by
      have he : f ≫ d i = g ≫ d j := by
        simp only [f, g, Category.assoc, pullback.condition]
      change f ≫ Spec.map (CommRingCat.ofHom (algebraMap A (B i))) =
        g ≫ Spec.map (CommRingCat.ofHom (algebraMap A (B j))) at he
      rw [← ha, ← hb, ← Spec.map_comp, ← Spec.map_comp] at he
      exact congrArg CommRingCat.Hom.hom (Spec.map_injective he)
    have h := hq i j (𝒱.X k) a b hab
    rw [ha, hb] at h
    change (𝒱.f k ≫ pullback.fst (d i) (d j)) ≫ (q i).left =
      (𝒱.f k ≫ pullback.snd (d i) (d j)) ≫ (q j).left at h
    rw [Category.assoc, Category.assoc] at h
    exact h
  let u := 𝒰.glueMorphisms (fun i ↦ (q i).left) hglue
  have hu (i : ι) : d i ≫ u = (q i).left := 𝒰.ι_glueMorphisms _ _ i
  have hbase : u ≫ Z.hom = (specOver o).hom := by
    refine 𝒰.hom_ext _ _ fun i ↦ ?_
    change ι at i
    change d i ≫ u ≫ Z.hom = d i ≫ (specOver o).hom
    rw [← Category.assoc, hu, Over.w (q i)]
    change Spec.map _ = Spec.map _ ≫ Spec.map _
    rw [← Spec.map_comp]
    rfl
  refine ⟨Over.homMk u hbase, ?_, ?_⟩
  · intro i
    exact Over.OverMorphism.ext (hu i)
  · intro v hv
    apply Over.OverMorphism.ext
    refine 𝒰.hom_ext _ _ fun i ↦ ?_
    change ι at i
    exact (congrArg Over.Hom.left (hv i)).trans (hu i).symm

/-- Points over a base scheme glue uniquely if their restrictions to the localizations
at the pairwise products agree. The two maps to each product localization extend the base map. -/
theorem existsUnique_specOver_of_localizations_overlap {O A ι : Type} [CommRing O] [CommRing A]
    (o : O →+* A) (r : ι → A) (hr : Ideal.span (Set.range r) = ⊤)
    (B : ι → Type) [∀ i, CommRing (B i)] [∀ i, Algebra A (B i)]
    [∀ i, IsLocalization.Away (r i) (B i)]
    (C : ι → ι → Type) [∀ i j, CommRing (C i j)] [∀ i j, Algebra A (C i j)]
    [∀ i j, IsLocalization.Away (r i * r j) (C i j)]
    (l : ∀ i j, B i →+* C i j) (m : ∀ i j, B j →+* C i j)
    (hl : ∀ i j, (l i j).comp (algebraMap A (B i)) = algebraMap A (C i j))
    (hm : ∀ i j, (m i j).comp (algebraMap A (B j)) = algebraMap A (C i j))
    (Z : Over (Spec (.of O))) (q : ∀ i, specOver ((algebraMap A (B i)).comp o) ⟶ Z)
    (hq : ∀ i j, Spec.map (CommRingCat.ofHom (l i j)) ≫ (q i).left =
      Spec.map (CommRingCat.ofHom (m i j)) ≫ (q j).left) :
    ∃! qGlobal : specOver o ⟶ Z,
      ∀ i, specOverMap (algebraMap A (B i)) rfl ≫ qGlobal = q i := by
  refine existsUnique_specOver_of_localizations o r hr B Z q fun i j T _ a b hab ↦ ?_
  let t := a.comp (algebraMap A (B i))
  have hui : IsUnit (t (r i)) :=
    (IsLocalization.Away.algebraMap_isUnit (S := B i) (r i)).map a
  have huj : IsUnit (t (r j)) := by
    change IsUnit ((a.comp (algebraMap A (B i))) (r j))
    rw [hab]
    exact (IsLocalization.Away.algebraMap_isUnit (S := B j) (r j)).map b
  have hu : IsUnit (t (r i * r j)) := by rw [map_mul]; exact hui.mul huj
  let c : C i j →+* T := IsLocalization.Away.lift (r i * r j) hu
  have hc : c.comp (algebraMap A (C i j)) = t := IsLocalization.Away.lift_comp _ _
  have ha : c.comp (l i j) = a := IsLocalization.ringHom_ext (.powers (r i)) (by
    rw [RingHom.comp_assoc, hl, hc])
  have hb : c.comp (m i j) = b := IsLocalization.ringHom_ext (.powers (r j)) (by
    rw [RingHom.comp_assoc, hm, hc]
    exact hab)
  rw [← ha, ← hb]
  simp only [CommRingCat.ofHom_comp, Spec.map_comp, Category.assoc]
  exact congrArg (Spec.map (CommRingCat.ofHom c) ≫ ·) (hq i j)

private theorem existsUnique_specOver_of_localizations_overlap_of_base
    {O A ι : Type} [CommRing O] [CommRing A]
    (o : O →+* A) (r : ι → A) (hr : Ideal.span (Set.range r) = ⊤)
    (B : ι → Type) [∀ i, CommRing (B i)] [∀ i, Algebra A (B i)]
    [∀ i, IsLocalization.Away (r i) (B i)]
    (C : ι → ι → Type) [∀ i j, CommRing (C i j)] [∀ i j, Algebra A (C i j)]
    [∀ i j, IsLocalization.Away (r i * r j) (C i j)]
    (l : ∀ i j, B i →+* C i j) (m : ∀ i j, B j →+* C i j)
    (hl : ∀ i j, (l i j).comp (algebraMap A (B i)) = algebraMap A (C i j))
    (hm : ∀ i j, (m i j).comp (algebraMap A (B j)) = algebraMap A (C i j))
    (Z : Over (Spec (.of O))) (base : ∀ i, O →+* B i)
    (hbase : (fun i ↦ (algebraMap A (B i)).comp o) = base)
    (q : ∀ i, specOver (base i) ⟶ Z)
    (hq : ∀ i j, Spec.map (CommRingCat.ofHom (l i j)) ≫ (q i).left =
      Spec.map (CommRingCat.ofHom (m i j)) ≫ (q j).left) :
    ∃! qGlobal : specOver o ⟶ Z,
      ∀ i, specOverMap (algebraMap A (B i)) (congrFun hbase i) ≫ qGlobal = q i := by
  subst base
  exact existsUnique_specOver_of_localizations_overlap o r hr B C l m hl hm Z q hq

section WittLocalization

variable (p : ℕ) [Fact p.Prime]

/-- The zeroth Witt coordinate `W₂(R) → R`, a ring map. -/
def wittZero (R : Type) [CommRing R] : TruncatedWittVector p 2 R →+* R :=
  (WittVector.truncate 2).liftOfSurjective (WittVector.truncate_surjective p 2 R)
    ⟨WittVector.constantCoeff, fun x hx ↦ by
      rw [RingHom.mem_ker] at hx ⊢
      have h := WittVector.coeff_truncate (n := 2) x 0
      rw [hx, TruncatedWittVector.coeff_zero] at h
      exact h.symm⟩

local notation "W₂" => TruncatedWittVector p 2

/-- Truncated Witt maps apply the coefficient ring homomorphism in each coordinate. -/
theorem truncatedWittMap_coeff {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S)
    (x : W₂ R) (i : Fin 2) : (truncatedWittMap p φ x).coeff i = φ (x.coeff i) := by
  obtain ⟨y, rfl⟩ := WittVector.truncate_surjective p 2 R x
  rw [truncatedWittMap_truncate, WittVector.coeff_truncate, WittVector.coeff_truncate,
    WittVector.map_coeff]

section Multiplication

open MvPolynomial in
private theorem wittMul_one : WittVector.wittMul p 1 =
    X (0, 0) ^ p * X (1, 1) + X (0, 1) * X (1, 0) ^ p + C (p : ℤ) * X (0, 1) * X (1, 1) := by
  have h := wittStructureInt_prop p (X (0 : Fin 2) * X 1 : MvPolynomial _ ℤ) 1
  change bind₁ (WittVector.wittMul p) (wittPolynomial p ℤ 1) =
    bind₁ (fun i : Fin 2 ↦ rename (Prod.mk i) (wittPolynomial p ℤ 1)) (X 0 * X 1) at h
  simp only [wittPolynomial_one, map_add, map_mul, map_pow, bind₁_C_right, bind₁_X_right,
    rename_C, rename_X, WittVector.wittMul_zero, mul_pow] at h
  have hp : (C (p : ℤ) : MvPolynomial (Fin 2 × ℕ) ℤ) ≠ 0 :=
    C_ne_zero.mpr (by exact_mod_cast (Fact.out : p.Prime).ne_zero)
  apply mul_left_cancel₀ hp
  linear_combination h

private theorem witt_mul_coeff_one {R : Type} [CommRing R] (x y : WittVector p R) :
    (x * y).coeff 1 =
      x.coeff 0 ^ p * y.coeff 1 + x.coeff 1 * y.coeff 0 ^ p + (p : R) * x.coeff 1 * y.coeff 1 := by
  rw [WittVector.mul_coeff, wittMul_one]
  simp [WittVector.peval, Function.uncurry]

/-- The second coordinate of a product of length-two Witt vectors. -/
theorem truncatedWittVector_mul_coeff_one {R : Type} [CommRing R] (x y : W₂ R) :
    (x * y).coeff 1 =
      x.coeff 0 ^ p * y.coeff 1 + x.coeff 1 * y.coeff 0 ^ p + (p : R) * x.coeff 1 * y.coeff 1 := by
  obtain ⟨a, rfl⟩ := WittVector.truncate_surjective p 2 R x
  obtain ⟨b, rfl⟩ := WittVector.truncate_surjective p 2 R y
  rw [← map_mul]
  simp only [WittVector.coeff_truncate]
  exact witt_mul_coeff_one p a b

end Multiplication

/-- The multiplicative Teichmüller lift into Witt vectors of length two. -/
def truncatedTeichmuller (R : Type) [CommRing R] : R →* W₂ R :=
  (WittVector.truncate 2).toMonoidHom.comp (WittVector.teichmuller p)

@[simp] theorem truncatedTeichmuller_coeff_zero {R : Type} [CommRing R] (r : R) :
    (truncatedTeichmuller p R r).coeff 0 = r := rfl

@[simp] theorem truncatedTeichmuller_coeff_one {R : Type} [CommRing R] (r : R) :
    (truncatedTeichmuller p R r).coeff 1 = 0 := rfl

/-- The Teichmüller lift is natural in the coefficient ring. -/
theorem truncatedWittMap_teichmuller {R S : Type} [CommRing R] [CommRing S]
    (φ : R →+* S) (r : R) :
    truncatedWittMap p φ (truncatedTeichmuller p R r) = truncatedTeichmuller p S (φ r) := by
  change truncatedWittMap p φ (WittVector.truncate 2 (WittVector.teichmuller p r)) = _
  rw [truncatedWittMap_truncate, WittVector.map_teichmuller]
  rfl

/-- The zeroth Witt coordinate map reads the zeroth entry. -/
@[simp] theorem wittZero_apply {R : Type} [CommRing R] (x : W₂ R) :
    wittZero p R x = x.coeff 0 := by
  obtain ⟨y, rfl⟩ := WittVector.truncate_surjective p 2 R x
  rw [wittZero, RingHom.liftOfSurjective_comp_apply]
  rfl

/-- Reduction to the first Witt coordinate commutes with coefficient maps. -/
theorem wittZero_comp_truncatedWittMap {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S) :
    (wittZero p S).comp (truncatedWittMap p φ) = φ.comp (wittZero p R) := by
  ext x
  simp only [RingHom.comp_apply, wittZero_apply, truncatedWittMap_coeff]

private theorem teich_pow_mul_coeff_zero {R : Type} [CommRing R] (r : R) (n : ℕ) (x : W₂ R) :
    ((truncatedTeichmuller p R r) ^ n * x).coeff 0 = r ^ n * x.coeff 0 := by
  rw [← wittZero_apply p, map_mul, map_pow]
  simp

private theorem teich_pow_mul_coeff_one {R : Type} [CommRing R] (r : R) (n : ℕ) (x : W₂ R) :
    ((truncatedTeichmuller p R r) ^ n * x).coeff 1 = r ^ (n * p) * x.coeff 1 := by
  rw [← map_pow, truncatedWittVector_mul_coeff_one]
  simp only [truncatedTeichmuller_coeff_zero, truncatedTeichmuller_coeff_one, zero_mul,
    mul_zero, add_zero, pow_mul]

/-- Length-two Witt vectors preserve localization away from one element, with the
localized element lifted by Teichmüller. -/
theorem isLocalizationAway_truncatedWittMap {R S : Type} [CommRing R] [CommRing S] [Algebra R S]
    (r : R) [IsLocalization.Away r S] :
    let : Algebra (W₂ R) (W₂ S) := (truncatedWittMap p (algebraMap R S)).toAlgebra
    IsLocalization.Away (truncatedTeichmuller p R r) (W₂ S) := by
  let f := algebraMap R S
  let ψ := truncatedWittMap p f
  let : Algebra (W₂ R) (W₂ S) := ψ.toAlgebra
  have hψ (x : W₂ R) : algebraMap (W₂ R) (W₂ S) x = ψ x := rfl
  have hunit : IsUnit (f r) := IsLocalization.map_units S ⟨r, Submonoid.mem_powers _⟩
  have hmap (n : ℕ) : ψ ((truncatedTeichmuller p R r) ^ n) =
      (truncatedTeichmuller p S (f r)) ^ n := by
    change (truncatedWittMap p f) ((truncatedTeichmuller p R r) ^ n) = _
    rw [map_pow, truncatedWittMap_teichmuller]
  refine ⟨⟨?_, ?_, ?_⟩⟩
  · rintro ⟨_, ⟨n, rfl⟩⟩
    rw [hψ, hmap]
    exact (hunit.map (truncatedTeichmuller p S)).pow _
  · intro x
    obtain ⟨⟨a, ⟨_, ⟨m, rfl⟩⟩⟩, ha⟩ := IsLocalization.surj (Submonoid.powers r) (x.coeff 0)
    obtain ⟨⟨b, ⟨_, ⟨n, rfl⟩⟩⟩, hb⟩ := IsLocalization.surj (Submonoid.powers r) (x.coeff 1)
    have hb' : n ≤ (m + n) * p := (Nat.le_add_left _ _).trans
      (Nat.le_mul_of_pos_right _ (Fact.out : p.Prime).pos)
    let y : W₂ R := TruncatedWittVector.mk p ![a * r ^ n, b * r ^ ((m + n) * p - n)]
    refine ⟨(y, ⟨(truncatedTeichmuller p R r) ^ (m + n), ⟨_, rfl⟩⟩), ?_⟩
    change x * ψ ((truncatedTeichmuller p R r) ^ (m + n)) = ψ y
    rw [hmap, mul_comm x]
    apply TruncatedWittVector.ext
    intro i
    fin_cases i
    · change (_ : W₂ S).coeff 0 = (truncatedWittMap p f y).coeff 0
      rw [teich_pow_mul_coeff_zero, truncatedWittMap_coeff]
      change f r ^ (m + n) * x.coeff 0 = f (a * r ^ n)
      rw [map_mul, map_pow, pow_add, mul_comm _ (x.coeff 0), ← mul_assoc, ← map_pow, ha]
    · change (_ : W₂ S).coeff 1 = (truncatedWittMap p f y).coeff 1
      rw [teich_pow_mul_coeff_one, truncatedWittMap_coeff]
      change f r ^ ((m + n) * p) * x.coeff 1 = f (b * r ^ ((m + n) * p - n))
      nth_rw 1 [show (m + n) * p = n + ((m + n) * p - n) by omega]
      rw [map_mul, map_pow, pow_add, mul_comm _ (x.coeff 1), ← mul_assoc, ← map_pow, hb]
  · intro x y he
    have he' (i : Fin 2) : f (x.coeff i) = f (y.coeff i) := by
      rw [hψ, hψ] at he
      simpa only [ψ, truncatedWittMap_coeff] using congrArg (fun z : W₂ S ↦ z.coeff i) he
    obtain ⟨⟨_, ⟨m, rfl⟩⟩, hm⟩ := IsLocalization.exists_of_eq (M := Submonoid.powers r) (he' 0)
    obtain ⟨⟨_, ⟨n, rfl⟩⟩, hn⟩ := IsLocalization.exists_of_eq (M := Submonoid.powers r) (he' 1)
    have hb : n ≤ (m + n) * p := (Nat.le_add_left _ _).trans
      (Nat.le_mul_of_pos_right _ (Fact.out : p.Prime).pos)
    refine ⟨⟨(truncatedTeichmuller p R r) ^ (m + n), ⟨_, rfl⟩⟩, ?_⟩
    apply TruncatedWittVector.ext
    intro i
    fin_cases i
    · change (_ : W₂ R).coeff 0 = (_ : W₂ R).coeff 0
      rw [teich_pow_mul_coeff_zero, teich_pow_mul_coeff_zero, pow_add]
      have hm' := congrArg (fun z : R ↦ r ^ n * z) hm
      simpa only [← mul_assoc, mul_comm (r ^ n) (r ^ m)] using hm'
    · change (_ : W₂ R).coeff 1 = (_ : W₂ R).coeff 1
      simp only [teich_pow_mul_coeff_one]
      have hn' := congrArg (fun z : R ↦ r ^ ((m + n) * p - n) * z) hn
      simpa only [← mul_assoc, ← pow_add, Nat.sub_add_cancel hb] using hn'

section CharP

variable {R : Type} [CommRing R]

/-- The kernel of the first Witt coordinate on length-two vectors is square-zero in
characteristic `p`. -/
theorem wittZero_mul_eq_zero (hp : (p : R) = 0) {x y : W₂ R} (hx : wittZero p R x = 0) (hy : wittZero p R y = 0) :
    x * y = 0 := by
  apply TruncatedWittVector.ext
  intro i
  fin_cases i
  · change (x * y).coeff 0 = (0 : W₂ R).coeff 0
    rw [← wittZero_apply p, map_mul, hx, zero_mul, TruncatedWittVector.coeff_zero]
  · change (x * y).coeff 1 = (0 : W₂ R).coeff 1
    rw [wittZero_apply] at hx hy
    rw [truncatedWittVector_mul_coeff_one, hx, hy, hp,
      zero_pow (Fact.out : p.Prime).ne_zero, zero_mul, mul_zero, add_zero, zero_add,
      TruncatedWittVector.coeff_zero, zero_mul, zero_mul]

/-- A length-two Witt vector in characteristic `p` is a unit if its first coordinate is. -/
theorem isUnit_truncatedWittVector_iff_coeff_zero (hp : (p : R) = 0) (x : W₂ R) : IsUnit x ↔ IsUnit (x.coeff 0) := by
  constructor
  · intro hx
    simpa only [wittZero_apply] using hx.map (wittZero p R)
  · intro hx
    let y := truncatedTeichmuller p R (x.coeff 0)
    have hxy : wittZero p R (x - y) = 0 := by
      rw [map_sub]
      simp [y]
    have hu : IsUnit y := hx.map (truncatedTeichmuller p R)
    have hnil : IsNilpotent (x - y) := ⟨2, by rw [pow_two]; exact wittZero_mul_eq_zero p hp hxy hxy⟩
    simpa only [sub_add_cancel] using hnil.isUnit_add_right_of_commute
      hu (Commute.all _ _)

/-- Passing to the first Witt coordinate does not change the prime spectrum. -/
theorem isHomeomorph_comap_wittZero (hp : (p : R) = 0) :
    IsHomeomorph (PrimeSpectrum.comap (wittZero p R)) := by
  apply PrimeSpectrum.isHomeomorph_comap
  · intro x
    exact ⟨1, Nat.one_pos, truncatedTeichmuller p R x, by simp⟩
  · intro x hx
    exact mem_nilradical.mpr ⟨2, by rw [pow_two]; exact wittZero_mul_eq_zero p hp hx hx⟩

end CharP

end WittLocalization

variable {p : ℕ} [Fact p.Prime]
local notation "F̄" => AlgebraicClosure (ZMod p)

private theorem truncatedWittMap_comp_local {R S T : Type} [CommRing R] [CommRing S] [CommRing T]
    (f : R →+* S) (g : S →+* T) :
    (truncatedWittMap p g).comp (truncatedWittMap p f) = truncatedWittMap p (g.comp f) := by
  ext x i
  simp only [RingHom.comp_apply, truncatedWittMap_coeff]

private theorem span_range_teichmuller_eq_top {R ι : Type} [CommRing R] (hp : (p : R) = 0)
    (r : ι → R) (hr : Ideal.span (Set.range r) = ⊤) :
    Ideal.span (Set.range (truncatedTeichmuller p R ∘ r)) = ⊤ := by
  by_contra ht
  obtain ⟨P, hP, hsub⟩ := Ideal.exists_le_maximal _ ht
  let x : PrimeSpectrum (TruncatedWittVector p 2 R) := ⟨P, hP.isPrime⟩
  obtain ⟨y, hy⟩ := (isHomeomorph_comap_wittZero p hp).surjective x
  have hy' : Ideal.span (Set.range r) ≤ y.asIdeal := by
    refine Ideal.span_le.mpr ?_
    rintro _ ⟨i, rfl⟩
    have he : wittZero p R (truncatedTeichmuller p R (r i)) ∈ y.asIdeal := by
      change truncatedTeichmuller p R (r i) ∈ (PrimeSpectrum.comap (wittZero p R) y).asIdeal
      rw [hy]
      exact hsub (Ideal.subset_span ⟨i, rfl⟩)
    change r i ∈ y.asIdeal
    simpa only [wittZero_apply, truncatedTeichmuller_coeff_zero] using he
  exact y.2.ne_top (top_le_iff.mp (hr ▸ hy'))

/-- Length-two Witt-vector points glue uniquely on a basic-open cover. It suffices to compare
restrictions on the length-two Witt vectors of the pairwise product localizations. -/
theorem existsUnique_wittPoint_of_localizations {O R ι : Type} [CommRing O] [CommRing R]
    [Algebra F̄ R] (θ : O →+* WittVector p F̄) (r : ι → R) (hr : Ideal.span (Set.range r) = ⊤)
    (B : ι → Type) [∀ i, CommRing (B i)] [∀ i, Algebra R (B i)]
    [∀ i, Algebra F̄ (B i)] [∀ i, IsScalarTower F̄ R (B i)]
    [∀ i, IsLocalization.Away (r i) (B i)]
    (C : ι → ι → Type) [∀ i j, CommRing (C i j)] [∀ i j, Algebra R (C i j)]
    [∀ i j, IsLocalization.Away (r i * r j) (C i j)]
    (l : ∀ i j, B i →+* C i j) (m : ∀ i j, B j →+* C i j)
    (hl : ∀ i j, (l i j).comp (algebraMap R (B i)) = algebraMap R (C i j))
    (hm : ∀ i j, (m i j).comp (algebraMap R (B j)) = algebraMap R (C i j))
    (Z : Over (Spec (.of O))) (q : ∀ i, specOver (wittBase p θ (B i)) ⟶ Z)
    (hq : ∀ i j, Spec.map (CommRingCat.ofHom (truncatedWittMap p (l i j))) ≫ (q i).left =
      Spec.map (CommRingCat.ofHom (truncatedWittMap p (m i j))) ≫ (q j).left) :
    ∃! x : specOver (wittBase p θ R) ⟶ Z,
      ∀ i, specOverMap (truncatedWittMap p (algebraMap R (B i)))
        (truncatedWittMap_comp_wittBase p θ (IsScalarTower.toAlgHom F̄ R (B i))) ≫ x = q i := by
  let W₂ := TruncatedWittVector p 2
  let t := truncatedTeichmuller p R ∘ r
  let wB (i : ι) := W₂ (B i)
  let wC (i j : ι) := W₂ (C i j)
  let : ∀ i, Algebra (W₂ R) (wB i) := fun i ↦
    (truncatedWittMap p (algebraMap R (B i))).toAlgebra
  let : ∀ i j, Algebra (W₂ R) (wC i j) := fun i j ↦
    (truncatedWittMap p (algebraMap R (C i j))).toAlgebra
  have : ∀ i, IsLocalization.Away (t i) (wB i) := fun i ↦
    isLocalizationAway_truncatedWittMap p (r i)
  have : ∀ i j, IsLocalization.Away (t i * t j) (wC i j) := fun i j ↦ by
    change IsLocalization.Away (truncatedTeichmuller p R (r i) *
      truncatedTeichmuller p R (r j)) (wC i j)
    rw [← map_mul]
    exact isLocalizationAway_truncatedWittMap p (r i * r j)
  have hp : (p : R) = 0 := by
    rw [← map_natCast (algebraMap F̄ R), CharP.cast_eq_zero F̄ p, map_zero]
  have ht := span_range_teichmuller_eq_top hp r hr
  let o := wittBase p θ R
  have hbase (i : ι) : (algebraMap (W₂ R) (wB i)).comp o = wittBase p θ (B i) :=
    truncatedWittMap_comp_wittBase p θ (IsScalarTower.toAlgHom F̄ R (B i))
  let l' (i j : ι) : wB i →+* wC i j := truncatedWittMap p (l i j)
  let m' (i j : ι) : wB j →+* wC i j := truncatedWittMap p (m i j)
  have hl' (i j : ι) : (l' i j).comp (algebraMap (W₂ R) (wB i)) = algebraMap (W₂ R) (wC i j) := by
    change (truncatedWittMap p (l i j)).comp (truncatedWittMap p (algebraMap R (B i))) = _
    rw [truncatedWittMap_comp_local, hl]
    rfl
  have hm' (i j : ι) : (m' i j).comp (algebraMap (W₂ R) (wB j)) = algebraMap (W₂ R) (wC i j) := by
    change (truncatedWittMap p (m i j)).comp (truncatedWittMap p (algebraMap R (B j))) = _
    rw [truncatedWittMap_comp_local, hm]
    rfl
  exact existsUnique_specOver_of_localizations_overlap_of_base o t ht wB wC l' m'
    hl' hm' Z (fun i ↦ wittBase p θ (B i)) (funext hbase) q hq

end SectionConjecture.LocalCover

open CategoryTheory AlgebraicGeometry

namespace SectionConjecture.LocalCover

variable {K : Type} [Field K]

/-- Points over affine test schemes, covariant in the test algebra. -/
structure TestPoints (K : Type) [Field K] where
  obj (R : Type) [CommRing R] [Algebra K R] : Type
  res {R S : Type} [CommRing R] [Algebra K R] [CommRing S] [Algebra K S] :
    (R →ₐ[K] S) → obj R → obj S
  comp {R S T : Type} [CommRing R] [Algebra K R] [CommRing S] [Algebra K S]
    [CommRing T] [Algebra K T] (f : R →ₐ[K] S) (g : S →ₐ[K] T) (x : obj R) :
    res g (res f x) = res (g.comp f) x

namespace TestPoints

variable {A B : TestPoints K} {R S T : Type} [CommRing R] [Algebra K R] [CommRing S]
  [Algebra K S] [CommRing T] [Algebra K T]

/-- The restriction to a principal open as an algebra homomorphism. -/
abbrev loc (K : Type) [Field K] [Algebra K R] (r : R) : R →ₐ[K] Localization.Away r :=
  IsScalarTower.toAlgHom _ _ _

/-- Unique gluing on principal open covers, expressed on the algebras. -/
def Glues (A : TestPoints K) : Prop :=
  ∀ {R : Type} [CommRing R] [Algebra K R] {ι : Type} (r : ι → R),
    Ideal.span (Set.range r) = ⊤ → ∀ z : ∀ i, A.obj (Localization.Away (r i)),
    (∀ i j (T : Type) [CommRing T] [Algebra K T]
      (f : Localization.Away (r i) →ₐ[K] T) (g : Localization.Away (r j) →ₐ[K] T),
      f.comp (loc K (r i)) = g.comp (loc K (r j)) → A.res f (z i) = A.res g (z j)) →
      ∃! x, ∀ i, A.res (loc K (r i)) x = z i

/-- Two points are equal if they agree on a cover by principal opens. -/
theorem Glues.ext (h : A.Glues) {ι : Type} (r : ι → R) (hr : Ideal.span (Set.range r) = ⊤)
    {x y : A.obj R} (e : ∀ i, A.res (loc K (r i)) x = A.res (loc K (r i)) y) : x = y := by
  refine (h r hr (fun i ↦ A.res (loc K (r i)) y) ?_).unique e (fun _ ↦ rfl)
  intro i j U _ _ f g hfg
  rw [A.comp, A.comp, hfg]

/-- A relation between two functors on test algebras, stable under restriction. -/
structure Rel (A B : TestPoints K) where
  holds {R : Type} [CommRing R] [Algebra K R] : A.obj R → B.obj R → Prop
  restrict {R S : Type} [CommRing R] [Algebra K R] [CommRing S] [Algebra K S]
    (f : R →ₐ[K] S) {x : A.obj R} {y : B.obj R} : holds x y → holds (A.res f x) (B.res f y)

namespace Rel

variable (P : Rel A B)

/-- Reverse the comparison. -/
def flip : Rel B A where
  holds x y := P.holds y x
  restrict f := P.restrict f

/-- On every chart where it is defined the correspondence is single-valued. -/
def Unique : Prop :=
  ∀ {R : Type} [CommRing R] [Algebra K R] {x : A.obj R} {y z : B.obj R},
    P.holds x y → P.holds x z → y = z

/-- The correspondence is defined on a principal open cover of every point. -/
def Local : Prop :=
  ∀ {R : Type} [CommRing R] [Algebra K R] (x : A.obj R),
    ∃ (ι : Type) (r : ι → R), Ideal.span (Set.range r) = ⊤ ∧
      ∀ i, ∃ y, P.holds (A.res (loc K (r i)) x) y

/-- Agreement on every affine chart on which the comparison is defined. -/
def Agrees (x : A.obj R) (y : B.obj R) : Prop :=
  ∀ (T : Type) [CommRing T] [Algebra K T] (f : R →ₐ[K] T) (v : B.obj T),
    P.holds (A.res f x) v → B.res f y = v

/-- Glue the locally defined values of a single-valued relation. -/
theorem exists_agrees (hB : B.Glues) (hP : P.Unique) (hl : P.Local) (x : A.obj R) :
    ∃ y, P.Agrees x y := by
  obtain ⟨ι, r, hr, h⟩ := hl x
  choose v hv using h
  have hc' : ∀ i j (T : Type) [CommRing T] [Algebra K T]
      (f : Localization.Away (r i) →ₐ[K] T) (g : Localization.Away (r j) →ₐ[K] T),
      f.comp (loc K (r i)) = g.comp (loc K (r j)) → B.res f (v i) = B.res g (v j) := by
    intro i j T _ _ f g e
    have hi := P.restrict f (hv i)
    have hj := P.restrict g (hv j)
    rw [A.comp, e] at hi
    rw [A.comp] at hj
    exact hP hi hj
  obtain ⟨y, hy, -⟩ := hB r hr v hc'
  refine ⟨y, fun T _ _ f w hw ↦ ?_⟩
  have hrf : Ideal.span (Set.range (f ∘ r)) = ⊤ := by
    rw [Set.range_comp, ← Ideal.map_span, hr, Ideal.map_top]
  refine hB.ext _ hrf fun i ↦ ?_
  let g := IsLocalization.Away.mapₐ (Localization.Away (r i))
    (Localization.Away (f (r i))) f (r i)
  have he : g.comp (loc K (r i)) = (loc K (f (r i))).comp f := by
    ext a
    change g (algebraMap R (Localization.Away (r i)) a) =
      algebraMap T (Localization.Away (f (r i))) (f a)
    simp only [g, IsLocalization.Away.mapₐ_apply, IsLocalization.Away.map,
      IsLocalization.map_eq, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom]
  have hi := P.restrict g (hv i)
  have hw' := P.restrict (loc K (f (r i))) hw
  rw [A.comp, he] at hi
  rw [A.comp] at hw'
  rw [B.comp, Function.comp_apply, ← he, ← B.comp, hy]
  exact hP hi hw'

/-- A point agreeing with every local value is unique. -/
theorem unique_agrees (hB : B.Glues) (hl : P.Local) {x : A.obj R} {y z : B.obj R}
    (hy : P.Agrees x y) (hz : P.Agrees x z) : y = z := by
  obtain ⟨ι, r, hr, h⟩ := hl x
  apply hB.ext r hr
  intro i
  obtain ⟨v, hv⟩ := h i
  exact (hy _ _ v hv).trans (hz _ _ v hv).symm

/-- Passing to a compatible point and back recovers the original point. -/
theorem return_eq (hA : A.Glues) (hl : P.Local) {x x' : A.obj R} {y : B.obj R}
    (hy : P.Agrees x y) (hx : P.flip.Agrees y x') : x' = x := by
  obtain ⟨ι, r, hr, h⟩ := hl x
  apply hA.ext r hr
  intro i
  obtain ⟨v, hv⟩ := h i
  apply hx
  rw [hy _ _ v hv]
  exact hv

/-- A natural bijection obtained by comparing points locally in both directions. -/
theorem exists_equiv (hA : A.Glues) (hB : B.Glues)
    (hu : P.Unique) (hl : P.Local) (hu' : P.flip.Unique) (hl' : P.flip.Local) :
    ∃ e : ∀ (R : Type) [CommRing R] [Algebra K R], A.obj R ≃ B.obj R,
      ∀ {R T : Type} [CommRing R] [Algebra K R] [CommRing T] [Algebra K T]
        (f : R →ₐ[K] T) (x : A.obj R), e T (A.res f x) = B.res f (e R x) := by
  let e (R : Type) [CommRing R] [Algebra K R] : A.obj R ≃ B.obj R :=
    { toFun := fun x ↦ (P.exists_agrees hB hu hl x).choose
      invFun := fun y ↦ (P.flip.exists_agrees hA hu' hl' y).choose
      left_inv := fun x ↦ P.return_eq hA hl (P.exists_agrees hB hu hl x).choose_spec
        (P.flip.exists_agrees hA hu' hl' _).choose_spec
      right_inv := fun y ↦ P.flip.return_eq hB hl' (P.flip.exists_agrees hA hu' hl' y).choose_spec
        (P.exists_agrees hB hu hl _).choose_spec }
  refine ⟨e, ?_⟩
  intro R T _ _ _ _ f x
  refine P.unique_agrees hB hl (P.exists_agrees hB hu hl (A.res f x)).choose_spec ?_
  intro U _ _ g v hv
  rw [A.comp] at hv
  rw [B.comp]
  exact (P.exists_agrees hB hu hl x).choose_spec _ _ v hv

end Rel

/-- Ordinary points of a scheme over a field. -/
def ordinary (X : Over (Spec (.of K))) : TestPoints K where
  obj R := SAV.spec K R ⟶ X
  res f x := SAV.specMap f ≫ x
  comp f g x := by rw [SAV.specMap_comp, Category.assoc]

variable {p : ℕ} [Fact p.Prime]
local notation "F̄" => AlgebraicClosure (ZMod p)

/-- Points with values in Witt vectors of length two, over the given Witt base map. -/
def witt {O : Type} [CommRing O] (θ : O →+* WittVector p F̄)
    (Z : Over (Spec (.of O))) : TestPoints F̄ where
  obj R := specOver (wittBase p θ R) ⟶ Z
  res f x := specOverMap (truncatedWittMap p f.toRingHom)
    (truncatedWittMap_comp_wittBase p θ f) ≫ x
  comp f g x := by
    apply Over.OverMorphism.ext
    change Spec.map (CommRingCat.ofHom (truncatedWittMap p g.toRingHom)) ≫
      Spec.map (CommRingCat.ofHom (truncatedWittMap p f.toRingHom)) ≫ x.left = _
    rw [← Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
    rw [truncatedWittMap_comp_local]
    rfl

private def overlapLeft (x y : R) : Localization.Away x →ₐ[K] Localization.Away (x * y) :=
  { IsLocalization.Away.awayToAwayRight (S := Localization.Away x)
      (P := Localization.Away (x * y)) x y with
    commutes' := fun a ↦ by
      rw [IsScalarTower.algebraMap_apply K R (Localization.Away x),
        IsScalarTower.algebraMap_apply K R (Localization.Away (x * y))]
      exact IsLocalization.Away.awayToAwayRight_eq x y _ }

private def overlapRight (x y : R) : Localization.Away y →ₐ[K] Localization.Away (x * y) :=
  { IsLocalization.Away.awayToAwayLeft (S := Localization.Away y)
      (P := Localization.Away (x * y)) y x with
    commutes' := fun a ↦ by
      rw [IsScalarTower.algebraMap_apply K R (Localization.Away y),
        IsScalarTower.algebraMap_apply K R (Localization.Away (x * y))]
      exact IsLocalization.Away.awayToAwayLeft_eq y x _ }

private theorem overlapLeft_comp (x y : R) :
    (overlapLeft (K := K) x y).comp (loc K x) = loc K (x * y) :=
  AlgHom.ext (IsLocalization.Away.awayToAwayRight_eq x y)

private theorem overlapRight_comp (x y : R) :
    (overlapRight (K := K) x y).comp (loc K y) = loc K (x * y) :=
  AlgHom.ext (IsLocalization.Away.awayToAwayLeft_eq y x)

/-- Ordinary affine points of any scheme glue along covers by principal opens. -/
theorem ordinary_glues (X : Over (Spec (.of K))) : (ordinary X).Glues := by
  intro R _ _ ι r hr z hz
  let B (i : ι) := Localization.Away (r i)
  let C (i j : ι) := Localization.Away (r i * r j)
  let l (i j : ι) := overlapLeft (K := K) (r i) (r j)
  let m (i j : ι) := overlapRight (K := K) (r i) (r j)
  have hl (i j : ι) : (l i j).comp (loc K (r i)) = loc K (r i * r j) := overlapLeft_comp _ _
  have hm (i j : ι) : (m i j).comp (loc K (r j)) = loc K (r i * r j) := overlapRight_comp _ _
  exact existsUnique_specOver_of_localizations_overlap (algebraMap K R) r hr B C
    (fun i j ↦ (l i j).toRingHom) (fun i j ↦ (m i j).toRingHom)
    (fun i j ↦ congrArg AlgHom.toRingHom (hl i j))
    (fun i j ↦ congrArg AlgHom.toRingHom (hm i j)) X z
    (fun i j ↦ congrArg Over.Hom.left
      (hz i j (C i j) (l i j) (m i j) ((hl i j).trans (hm i j).symm)))

/-- Witt-vector points glue along covers of the coefficient spectrum by principal opens. -/
theorem witt_glues {O : Type} [CommRing O] (θ : O →+* WittVector p F̄)
    (Z : Over (Spec (.of O))) : (witt θ Z).Glues := by
  intro R _ _ ι r hr z hz
  let B (i : ι) := Localization.Away (r i)
  let C (i j : ι) := Localization.Away (r i * r j)
  let l (i j : ι) := overlapLeft (K := F̄) (r i) (r j)
  let m (i j : ι) := overlapRight (K := F̄) (r i) (r j)
  have hl (i j : ι) : (l i j).comp (loc F̄ (r i)) = loc F̄ (r i * r j) := overlapLeft_comp _ _
  have hm (i j : ι) : (m i j).comp (loc F̄ (r j)) = loc F̄ (r i * r j) := overlapRight_comp _ _
  exact existsUnique_wittPoint_of_localizations θ r hr B C
    (fun i j ↦ (l i j).toRingHom) (fun i j ↦ (m i j).toRingHom)
    (fun i j ↦ congrArg AlgHom.toRingHom (hl i j))
    (fun i j ↦ congrArg AlgHom.toRingHom (hm i j)) Z z
    (fun i j ↦ congrArg Over.Hom.left
      (hz i j (C i j) (l i j) (m i j) ((hl i j).trans (hm i j).symm)))

end TestPoints
end SectionConjecture.LocalCover

end
