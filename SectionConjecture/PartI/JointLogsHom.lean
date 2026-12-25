import SectionConjecture.PartI.JointLogs
import SectionConjecture.Foundations.LogHom

/-!
# The simultaneous logarithm test along homomorphisms

Draft §6 (`sec:solv`, after Criterion 6.1): "For a fixed tower, testing at any one level at least
`N` is sufficient. In fact norm to any lower level `b` takes `b_n(y)` to `[p^{2g(n−b)}] b_b(y_b)`
[…] The logarithmic test is rational and hence passes down."

`JointLogTest.of_homPoint`: if a homomorphism `h : J → J'` of abelian varieties over a number field
`K` carries the local points `y_w` to `d • y'_w` for a positive integer `d`, then the simultaneous
logarithm test (`JointLogTest`) for `y` at a prime `ℓ` gives the test for `y'` at `ℓ`. The
logarithms in an origin chart of `J'` of image points are coordinatewise fixed nonzero multiples of
the logarithms in an origin chart of `J` (`OriginChart.exists_log_coordinate_of_hom`), so one
relation among logarithms on `J` gives one on `J'`, with the coefficients pushed forward along `h`
and divided by `d`.
-/

open CategoryTheory IsDedekindDomain NumberField SAV

namespace SectionConjecture.PartI

open AV

variable {K : Type} [Field K] [NumberField K]

/-- **The simultaneous logarithm test passes along homomorphisms** (draft §6, "the logarithmic test
is rational and hence passes down"). If `h : J → J'` carries `y_w` to `d • y'_w` at every finite
place `w`, with `d ≠ 0`, then the test for `y` at `ℓ` gives the test for `y'` at `ℓ`. -/
theorem JointLogTest.of_homPoint {J J' : AbVar K} (h : J.sch ⟶ J'.sch) [IsMonHom h]
    {y : ∀ w : HeightOneSpectrum (𝓞 K), J.Point (SAV.Place.finite w).Completion}
    {y' : ∀ w : HeightOneSpectrum (𝓞 K), J'.Point (SAV.Place.finite w).Completion}
    {d : ℕ} (hd : d ≠ 0) (hy : ∀ w, homPoint h _ (y w) = d • y' w)
    {ℓ : ℕ} [Fact ℓ.Prime] (htest : JointLogTest J y ℓ) : JointLogTest J' y' ℓ := by
  classical
  intro D
  obtain ⟨C⟩ := originChart_nonempty J
  obtain ⟨ι, hι, c, hc⟩ := htest C
  refine ⟨ι, hι, (d : ℚ_[ℓ])⁻¹ • Finsupp.mapDomain (homPoint h K) c, fun w u' ↦ ?_⟩
  obtain ⟨u⟩ := OriginChart.exists_logarithm C (Fact.out : ℓ.Prime) w.2
  have hd' : (d : (SAV.Place.finite w.val).Completion) ≠ 0 := Nat.cast_ne_zero.mpr hd
  -- The logarithm in `D` of an image point, coordinatewise through the logarithm in `C`.
  have hcoord (t : D.R) : ∃ (a : C.R) (e : (SAV.Place.finite w.val).Completion), e ≠ 0 ∧
      ∀ P, u.log P a = u'.log (homPoint h _ P) t * e := by
    obtain ⟨a, e, he, hae⟩ := OriginChart.exists_log_coordinate_of_hom h C D t
      (L := (SAV.Place.finite w.val).Completion)
    exact ⟨a, e, he, fun P ↦ hae (u.spec P) (u'.spec _)⟩
  funext t
  obtain ⟨a, e, he, hae⟩ := hcoord t
  have hyw : u'.log (homPoint h _ (y w.val)) t = (d : (SAV.Place.finite w.val).Completion) *
      u'.log (y' w.val) t := by
    rw [hy, map_nsmul, Pi.smul_apply, nsmul_eq_mul]
  have key := congrFun (hc w u) a
  rw [hae, Finsupp.sum, Finset.sum_apply] at key
  simp only [Pi.smul_apply, smul_eq_mul, hae, homPoint_map] at key
  have hsum : (d : (SAV.Place.finite w.val).Completion) * u'.log (y' w.val) t =
      ∑ x ∈ c.support, ι w (c x) *
        u'.log (J'.map (Algebra.ofId K _) (homPoint h K x)) t := by
    rw [← hyw]
    apply mul_right_cancel₀ he
    rw [key, Finset.sum_mul]
    exact Finset.sum_congr rfl fun x _ ↦ by ring
  rw [Finsupp.sum_smul_index' (fun P ↦ by rw [map_zero, zero_smul]),
    Finsupp.sum_mapDomain_index (fun P ↦ by rw [smul_zero, map_zero, zero_smul])
      (fun P a b ↦ by rw [smul_add, map_add, add_smul]),
    Finsupp.sum, Finset.sum_apply]
  simp only [Pi.smul_apply, smul_eq_mul, map_mul, map_inv₀, map_natCast]
  rw [← mul_right_inj' hd', hsum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [← mul_assoc, ← mul_assoc, mul_inv_cancel₀ hd', one_mul]

end SectionConjecture.PartI
