import SectionConjecture.AbelianVarieties.ReductionOdd
import SectionConjecture.AbelianVarieties.SmoothDivision

/-!
# Approximate division on the formal ball

Compute the multiple of the point supplied by `SmoothDivision` using the finite
differences from `ReductionOdd`. Modulo `p^(a + 2)`, the cube of the ideal `(p^a)`
and `p` times its square vanish. Thus for odd `p` the multiple agrees with the
original point to this precision (draft §4, `splitlocal.tex` l.264–268).
-/

open AlgebraicGeometry CategoryTheory SAV.Infinitesimal

namespace SectionConjecture.ReductionKernel

variable {k : Type} [Field k] {A : SAV.AbVar k} {O : ValuationSubring k} (𝒜 : A.GoodModel O)
  {S T : Type} [CommRing S] [CommRing T] {f : O →+* S}

/-- Recognize a multiple by comparing coordinate increments in an affine chart around
the unit. For a cube-zero thickening with `p` killing the square of its kernel, the
linear term suffices for odd `p` (draft §4, `splitlocal.tex` l.264–268). -/
private theorem odd_nsmul_eq_of_coordinates {p : ℕ} (hp : Odd p) (g : S →+* T)
    (hs : Function.Surjective g)
    (h₃ : ∀ a b c, g a = 0 → g b = 0 → g c = 0 → a * b * c = 0)
    (h₂ : ∀ a b, g a = 0 → g b = 0 → (p : S) * a * b = 0)
    {V : 𝒜.sch.left.Opens} (hV : IsAffineOpen V) (hV₀ : ∀ t, unitSection 𝒜 t ∈ V)
    (P X : 𝒜.PointOf f) (hP : 𝒜.pointMap g rfl P = 0)
    (u z x : Γ(𝒜.sch.left, V) ⟶ CommRingCat.of S)
    (hu : affine hV u = (Additive.toMul (0 : 𝒜.PointOf f)).left)
    (hz : affine hV z = (Additive.toMul P).left)
    (hx : affine hV x = (Additive.toMul X).left)
    (he : ∀ t, x.hom t - u.hom t = (p : S) * (z.hom t - u.hom t)) :
    p • P = X := by
  have hn (a) (ha : g a = 0) : a ^ 3 = 0 := by rw [pow_succ, sq]; exact h₃ a a a ha ha ha
  have hm := multiples_mem_of_nil 𝒜 hs hn hV₀ P hP
  obtain ⟨Q, hQ⟩ := exists_joined_of_common_reduction 𝒜 hV (fun i : Bool => i.toNat • P)
    (fun i => hm _) (g := g) (fun i j => by simp only [map_nsmul, hP, smul_zero])
  choose φ hφ using fun n => affine_exists hV (Additive.toMul (n • P)).left (hm n)
  have h₀ : φ 0 = u := affine_injective hV (by rw [hφ, zero_smul, hu])
  have h₁ : φ 1 = z := affine_injective hV (by rw [hφ, one_smul, hz])
  have hpx : φ p = x := by
    refine CommRingCat.hom_ext <| RingHom.ext fun t => ?_
    have h := coordinate_odd_nsmul hp h₃ h₂ (fun n => (φ n).hom t)
      (exists_cube_coordinates 𝒜 h₃ hV P Q hQ φ hφ t)
    rw [h₀, h₁, ← he t] at h
    exact sub_left_inj.mp h
  apply Additive.toMul.injective
  apply Over.OverMorphism.ext
  exact (hφ p).symm.trans ((congrArg (affine hV) hpx).trans hx)

variable {R : Type} [CommRing R] {f : O →+* R} {V : 𝒜.sch.left.Opens}

private theorem affine_pointMap {S : Type} [CommRing S] (q : R →+* S) (hV : IsAffineOpen V)
    (X : 𝒜.PointOf f) (x : Γ(𝒜.sch.left, V) ⟶ CommRingCat.of R)
    (hx : affine hV x = (Additive.toMul X).left) :
    affine hV (x ≫ CommRingCat.ofHom q) = (Additive.toMul (𝒜.pointMap q rfl X)).left := by
  rw [← pre_affine, hx]
  rfl

/-- A point reducing to zero modulo `p^(a + 1)` is divisible by `p` modulo `p^(a + 2)`,
with quotient in the `p^a`-ball. This is the successive correction used in draft
§4, `splitlocal.tex` l.264–268. -/
theorem exists_approx_division [IsDomain R] [IsLocalRing R] (p : ℕ) (hp : (p : R) ≠ 0)
    (ho : Odd p) {a : ℕ} (ha : 1 ≤ a)
    [IsAdicComplete (Ideal.span {(p : R) ^ (a + 1)}) R]
    [IsLocalRing (R ⧸ Ideal.span {(p : R) ^ (a + 1)})]
    (X : 𝒜.PointOf f)
    (hX : 𝒜.pointMap (Ideal.Quotient.mk (Ideal.span {(p : R) ^ (a + 1)})) rfl X = 0) :
    ∃ Z : 𝒜.PointOf f, 𝒜.pointMap (Ideal.Quotient.mk (Ideal.span {(p : R) ^ a})) rfl Z = 0 ∧
      p • 𝒜.pointMap (Ideal.Quotient.mk (Ideal.span {(p : R) ^ (a + 2)})) rfl Z =
        𝒜.pointMap (Ideal.Quotient.mk (Ideal.span {(p : R) ^ (a + 2)})) rfl X := by
  obtain ⟨V, hV, hV₀⟩ := exists_affineOpen_unitSection 𝒜
  obtain ⟨Z, u, x, z, hu, hx, hz, hz₀, hz₁⟩ :=
    exists_divided_coordinates 𝒜 p hp ha hV hV₀ X hX
  let I (n : ℕ) : Ideal R := Ideal.span {(p : R) ^ n}
  let S := R ⧸ I (a + 2)
  let π := Ideal.Quotient.mk (I (a + 2))
  have hle : I (a + 2) ≤ I a :=
    Ideal.span_singleton_le_span_singleton.mpr (pow_dvd_pow _ (by omega))
  let g : S →+* R ⧸ I a := Ideal.Quotient.factor hle
  have hker (s : S) (hs : g s = 0) : (p : S) ^ a ∣ s := by
    obtain ⟨w, rfl⟩ := Ideal.Quotient.mk_surjective s
    change Ideal.Quotient.mk (I a) w = 0 at hs
    have hw := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp hs)
    simpa only [map_pow, map_natCast] using map_dvd π hw
  have h₂ (s t : S) (hs : g s = 0) (ht : g t = 0) : (p : S) * s * t = 0 := by
    have hpow : (p : S) ^ (a + 2) = 0 := by
      rw [← map_natCast π, ← map_pow]
      exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _))
    apply zero_dvd_iff.mp
    rw [← hpow]
    have hdiv := mul_dvd_mul (dvd_refl (p : S)) (mul_dvd_mul (hker s hs) (hker t ht))
    rw [← pow_add, ← pow_succ', ← mul_assoc] at hdiv
    exact (pow_dvd_pow _ (by omega : a + 2 ≤ a + a + 1)).trans hdiv
  have h₃ (s t v : S) (hs : g s = 0) (ht : g t = 0) (hv : g v = 0) : s * t * v = 0 := by
    obtain ⟨w, rfl⟩ := (dvd_pow_self (p : S) (by omega : a ≠ 0)).trans (hker s hs)
    rw [mul_right_comm _ w t, mul_right_comm _ w v, h₂ _ _ ht hv, zero_mul]
  have hZ : 𝒜.pointMap g rfl (𝒜.pointMap π rfl Z) = 0 :=
    (pointMap_pointMap 𝒜 π g rfl rfl Z).trans hz₀
  refine ⟨Z, hz₀, odd_nsmul_eq_of_coordinates 𝒜 ho g
    (Ideal.Quotient.factor_surjective hle) h₃ h₂ hV hV₀ _ _ hZ
    (u ≫ CommRingCat.ofHom π) _ _ ?_ (affine_pointMap 𝒜 π hV Z z hz)
    (affine_pointMap 𝒜 π hV X x hx) ?_⟩
  · simpa only [map_zero] using affine_pointMap 𝒜 π hV 0 u hu
  · intro t
    have e : π (x.hom t - u.hom t - p * (z.hom t - u.hom t)) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr (hz₁ t))
    rw [map_sub, map_sub, map_mul, map_natCast, map_sub] at e
    exact sub_eq_zero.mp e

end SectionConjecture.ReductionKernel
