import SectionConjecture.AbelianVarieties.ReductionCube

/-!
# Odd multiples of points with nilpotent reduction

In the formal ball of draft §4, l.229–247, use three copies of the pair `(0,P)`
over a fibre product to obtain the third difference of each coordinate. This gives
the leading term of multiplication by `p` to the precision needed for injectivity.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory SAV.Infinitesimal
open scoped MonObj

namespace SectionConjecture.ReductionKernel

variable {S T : Type} [CommRing S] [CommRing T] {g : S →+* T}

/-- A surjection whose kernel has zero cube is surjective on spectra. -/
theorem spec_surjective_of_nil (hs : Function.Surjective g)
    (hn : ∀ a, g a = 0 → a ^ 3 = 0) :
    Function.Surjective (Spec.map (CommRingCat.ofHom g)) := by
  change Function.Surjective (PrimeSpectrum.comap g)
  intro x
  change x ∈ Set.range (PrimeSpectrum.comap g)
  rw [range_comap_of_surjective _ _ hs]
  intro a ha
  exact x.isPrime.mem_of_pow_mem 3 (by rw [hn a ha]; exact x.asIdeal.zero_mem)

variable {k : Type} [Field k] {A : SAV.AbVar k} {O : ValuationSubring k} (𝒜 : A.GoodModel O)
  {f : O →+* S}

/-- A family of points with a common reduction in one affine open can be glued over
the fibre product ring, compatibly with the structure morphism. -/
theorem exists_joined_of_common_reduction {I : Type} {U : 𝒜.sch.left.Opens}
    (hU : IsAffineOpen U) (P : I → 𝒜.PointOf f)
    (hP : ∀ i x, (Additive.toMul (P i)).left x ∈ U)
    (h : ∀ i j, 𝒜.pointMap g rfl (P i) = 𝒜.pointMap g rfl (P j)) :
    ∃ Q : 𝒜.PointOf ((diag g I).comp f),
      ∀ i, 𝒜.pointMap (pr g i) (pr_comp_diag_comp i) Q = P i := by
  obtain ⟨q, hq⟩ := glue_exists hU (fun i => (Additive.toMul (P i)).left) hP
    (g := g) (fun i j => congrArg (fun Q => (Additive.toMul Q).left) (h i j))
  have hqO : q ≫ 𝒜.sch.hom = Spec.map (CommRingCat.ofHom ((diag g I).comp f)) := by
    obtain ⟨φ, hφ⟩ := Spec.map_surjective (q ≫ 𝒜.sch.hom)
    rw [← hφ]
    apply congrArg Spec.map
    refine CommRingCat.hom_ext <| RingHom.ext fun a => joined_ext g fun i => ?_
    have he : φ ≫ CommRingCat.ofHom (pr g i) = CommRingCat.ofHom f := by
      apply Spec.map_injective
      rw [Spec.map_comp, hφ, ← Category.assoc, hq, Over.w (Additive.toMul (P i))]
      rfl
    exact congr($(he).hom a)
  refine ⟨Additive.ofMul (Over.homMk q hqO), fun i => ?_⟩
  apply Additive.toMul.injective
  exact Over.OverMorphism.ext (hq i)

/-- The multiples of a point in the kernel of reduction lie in an affine open
containing the zero section if the reduction is a nilpotent thickening. -/
theorem multiples_mem_of_nil (hs : Function.Surjective g) (hn : ∀ a, g a = 0 → a ^ 3 = 0)
    {U : 𝒜.sch.left.Opens} (hU : ∀ t, unitSection 𝒜 t ∈ U)
    (P : 𝒜.PointOf f) (hP : 𝒜.pointMap g rfl P = 0) (n : ℕ) (z : Spec (.of S)) :
    (Additive.toMul (n • P)).left z ∈ U := by
  obtain ⟨y, rfl⟩ := spec_surjective_of_nil hs hn z
  have h : Spec.map (CommRingCat.ofHom g) ≫ (Additive.toMul (n • P)).left =
      (Additive.toMul (0 : 𝒜.PointOf (g.comp f))).left :=
    congrArg (fun Q => (Additive.toMul Q).left)
      (show 𝒜.pointMap g rfl (n • P) = 0 by rw [map_nsmul, hP, smul_zero])
  rw [zero_left] at h
  change (Spec.map (CommRingCat.ofHom g) ≫ (Additive.toMul (n • P)).left) y ∈ U
  rw [h]
  exact hU _

/-- All vertices agree on the underlying space when the cube of the kernel vanishes. -/
theorem spec_evalCube_surjective (h₃ : ∀ a b c, g a = 0 → g b = 0 → g c = 0 → a * b * c = 0) :
    Function.Surjective (Spec.map (CommRingCat.ofHom (evalCube g false false false))) := by
  refine spec_surjective_of_nil (fun x => ⟨cubeDiag g x, rfl⟩) ?_
  intro r hr
  apply Subtype.ext
  funext ⟨i, j, k⟩
  have he : g (evalCube g i j k r) = 0 := by rw [agree_cube, hr, map_zero]
  change evalCube g i j k (r ^ 3) = 0
  rw [map_pow, pow_succ, sq]
  exact h₃ _ _ _ he he he

/-- Adding three copies of a pair of points and translating by `n • P` realizes
all the vertices needed for the third finite difference. -/
theorem exists_cube_of_multiples (P : 𝒜.PointOf f)
    (Q : 𝒜.PointOf ((diag g Bool).comp f))
    (hQ : ∀ i : Bool, 𝒜.pointMap (pr g i) (pr_comp_diag_comp i) Q = i.toNat • P)
    (n : ℕ) :
    ∃ B : 𝒜.PointOf ((cubeDiag g).comp f), ∀ i j k : Bool,
      𝒜.pointMap (evalCube g i j k) (f' := f) rfl B =
        (n + i.toNat + j.toNat + k.toNat) • P := by
  refine ⟨𝒜.pointMap (cubeDiag g) rfl (n • P) +
    𝒜.pointMap (f' := (cubeDiag g).comp f) (cubeFst g) rfl Q +
    𝒜.pointMap (f' := (cubeDiag g).comp f) (cubeSnd g) rfl Q +
    𝒜.pointMap (f' := (cubeDiag g).comp f) (cubeThd g) rfl Q, fun i j k => ?_⟩
  simp only [map_add, add_smul]
  let e := evalCube g i j k
  have he : e.comp ((cubeDiag g).comp f) = f := rfl
  refine congrArg₂ (· + ·) (congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_) ?_) ?_
  · exact (pointMap_pointMap 𝒜 (cubeDiag g) e rfl he (n • P)).trans
      (pointMap_id 𝒜 rfl (n • P))
  · exact (pointMap_pointMap 𝒜 (cubeFst g) e rfl he Q).trans (hQ i)
  · exact (pointMap_pointMap 𝒜 (cubeSnd g) e rfl he Q).trans (hQ j)
  · exact (pointMap_pointMap 𝒜 (cubeThd g) e rfl he Q).trans (hQ k)

/-- In an affine open through the origin, the values of a coordinate on consecutive
multiples form a cube for finite differences. -/
theorem exists_cube_coordinates
    (h₃ : ∀ a b c, g a = 0 → g b = 0 → g c = 0 → a * b * c = 0)
    {V : 𝒜.sch.left.Opens} (hV : IsAffineOpen V) (P : 𝒜.PointOf f)
    (Q : 𝒜.PointOf ((diag g Bool).comp f))
    (hQ : ∀ i : Bool, 𝒜.pointMap (pr g i) (pr_comp_diag_comp i) Q = i.toNat • P)
    (φ : ℕ → (Γ(𝒜.sch.left, V) ⟶ CommRingCat.of S))
    (hφ : ∀ n : ℕ, affine hV (φ n) = (Additive.toMul (n • P)).left)
    (x : Γ(𝒜.sch.left, V)) (n : ℕ) :
    ∃ r : cube g, ∀ i j k : Bool,
      evalCube g i j k r = (φ (n + i.toNat + j.toNat + k.toNat)).hom x := by
  obtain ⟨B, hB⟩ := exists_cube_of_multiples 𝒜 P Q hQ n
  have he (i j k : Bool) :
      Spec.map (CommRingCat.ofHom (evalCube g i j k)) ≫ (Additive.toMul B).left =
        affine hV (φ (n + i.toNat + j.toNat + k.toNat)) := by
    rw [hφ]
    exact congrArg (fun Z => (Additive.toMul Z).left) (hB i j k)
  obtain ⟨ψ, hψ⟩ := affine_exists hV (Additive.toMul B).left (by
    intro z
    obtain ⟨y, rfl⟩ := spec_evalCube_surjective h₃ z
    change (Spec.map _ ≫ (Additive.toMul B).left) y ∈ V
    rw [he]
    exact affine_mem _ _ _)
  refine ⟨ψ.hom x, fun i j k => ?_⟩
  have hh := he i j k
  rw [← hψ, pre_affine] at hh
  exact congr($(affine_injective hV hh).hom x)

/-- The coordinate increment of the `p`-fold sum is `p` times the individual increment
in a thickening with cube-zero kernel when `p` is odd and annihilates products of increments. -/
theorem coordinate_odd_nsmul {p : ℕ} (hp : Odd p)
    (h₃ : ∀ a b c, g a = 0 → g b = 0 → g c = 0 → a * b * c = 0)
    (h₂ : ∀ a b, g a = 0 → g b = 0 → (p : S) * a * b = 0) (a : ℕ → S)
    (ha : ∀ n : ℕ, ∃ r : cube g, ∀ i j k : Bool,
      evalCube g i j k r = a (n + i.toNat + j.toNat + k.toNat)) :
    a p - a 0 = (p : S) * (a 1 - a 0) := by
  apply odd_index_of_third_difference a hp
  · intro n
    obtain ⟨r, hr⟩ := ha n
    have H := thirdDifference_cube g h₃ r
    simp only [hr, Bool.toNat_true, Bool.toNat_false, Nat.add_zero] at H
    linear_combination H
  · obtain ⟨r, hr⟩ := ha 0
    have H := mul_secondDifference_cube g p h₂ r
    simp only [hr, Bool.toNat_true, Bool.toNat_false, Nat.add_zero] at H
    linear_combination H

/-- On the successive quotients in the proof of (eq:splitnear), a point killed by
an odd `p` has the same reduction as the origin along every map killing the
`p`-torsion of the ring. This uses the linear term in multiplication by `p`
and the divisibility of the quadratic coefficient by `p`. -/
theorem pointMap_eq_zero_of_odd_nsmul_eq_zero
    {k : Type} [Field k] {A : SAV.AbVar k} {O : ValuationSubring k} (𝒜 : A.GoodModel O)
    {S T U : Type} [CommRing S] [CommRing T] [CommRing U]
    {p : ℕ} (hp : Odd p) (g : S →+* T) (j : S →+* U)
    (hs : Function.Surjective g)
    (h₃ : ∀ a b c, g a = 0 → g b = 0 → g c = 0 → a * b * c = 0)
    (h₂ : ∀ a b, g a = 0 → g b = 0 → (p : S) * a * b = 0)
    (hj : ∀ a, (p : S) * a = 0 → j a = 0)
    {f : O →+* S} (P : 𝒜.PointOf f) (hP : 𝒜.pointMap g rfl P = 0) (hpP : p • P = 0) :
    𝒜.pointMap j rfl P = 0 := by
  obtain ⟨V, hV, hV₀⟩ := exists_affineOpen_unitSection 𝒜
  have hn (a) (ha : g a = 0) : a ^ 3 = 0 := by rw [pow_succ, sq]; exact h₃ a a a ha ha ha
  have hm := multiples_mem_of_nil 𝒜 hs hn hV₀ P hP
  obtain ⟨Q, hQ⟩ := exists_joined_of_common_reduction 𝒜 hV (fun i : Bool => i.toNat • P)
    (fun i => hm _) (g := g) (fun i k => by simp only [map_nsmul, hP, smul_zero])
  choose φ hφ using fun n => affine_exists hV (Additive.toMul (n • P)).left (hm n)
  have he : φ p = φ 0 := affine_injective hV (by rw [hφ, hφ, hpP, zero_smul])
  have hjφ : φ 1 ≫ CommRingCat.ofHom j = φ 0 ≫ CommRingCat.ofHom j := by
    refine CommRingCat.hom_ext <| RingHom.ext fun x => ?_
    have H := coordinate_odd_nsmul hp h₃ h₂ (fun n => (φ n).hom x)
      (exists_cube_coordinates 𝒜 h₃ hV P Q hQ φ hφ x)
    rw [he, sub_self] at H
    exact sub_eq_zero.mp ((map_sub j _ _).symm.trans (hj _ H.symm))
  rw [← map_zero (𝒜.pointMap (f := f) j rfl)]
  apply Additive.toMul.injective
  apply Over.OverMorphism.ext
  have heq := congrArg (affine hV) hjφ
  rw [← pre_affine, ← pre_affine, hφ, hφ, one_smul, zero_smul] at heq
  exact heq

end SectionConjecture.ReductionKernel
