import SectionConjecture.LogBound.TorusCharts.Principal

/-!
# A single neighbourhood for the whole marked fibre

Trmark 95–119, 178–186 and Proof-Displacement §§6–7. Shrink below
an integral cover after checking its entire fibre at the centre.
All the scalar units and the map defining the pullback of the
cover then use the same principal neighbourhood.
-/

set_option autoImplicit false

open SAV

namespace SectionConjecture.LogBound.TorusCharts

noncomputable section

open AV Vertical Vertical.Family Division MvPolynomial

section Integral

variable {S E : Type} [CommRing S] [CommRing E] [Algebra S E] [Algebra.IsIntegral S E]

/-- If the closed bad locus misses all points over a prime, it misses
a principal neighbourhood of the prime pulled back to the cover. -/
theorem avoid (p : Ideal S) [p.IsPrime] (J : Ideal E)
    (good : ∀ q : Ideal E, q.IsPrime → q.under S = p → ¬ J ≤ q) :
    ∃ b : S, b ∉ p ∧ algebraMap S E b ∈ J := by
  by_contra! h
  have hc : J.under S ≤ p := by
    intro b hb
    exact by_contra fun hn => h b hn hb
  obtain ⟨q, hq, hp, he⟩ := Ideal.exists_ideal_over_prime_of_isIntegral p J hc
  exact good q hp he hq

/-- In the finite list version every denominator on the cover
divides the same element from the base. -/
theorem avoid_list {ι : Type} [Fintype ι] (p : Ideal S) [p.IsPrime] (g : ι → E)
    (good : ∀ q : Ideal E, q.IsPrime → q.under S = p → ∀ i, g i ∉ q) :
    ∃ b : S, b ∉ p ∧ ∀ i, g i ∣ algebraMap S E b := by
  obtain ⟨b, hb, hj⟩ := avoid p (Ideal.span {∏ i, g i}) (by
    intro q hp he hq
    have hm : ∏ i, g i ∈ q := hq (Ideal.subset_span (Set.mem_singleton _))
    obtain ⟨i, -, hi⟩ := Ideal.IsPrime.prod_mem_iff.mp hm
    exact good q hp he i hi)
  exact ⟨b, hb, fun i => (Finset.dvd_prod_of_mem g (Finset.mem_univ i)).trans
    (Ideal.mem_span_singleton.mp hj)⟩

end Integral

variable {k : Type} [Field k] {G : AbVar k} {O : OriginChart G} {n : ℕ}
  {V : Family G n} {τ : Type} {T : V.B k}

namespace ScalarChart

variable (U : ScalarChart (V := V) T τ) (s : V.Normalized O)

/-- The given point of the extension chart over the centre. -/
def centre : Localization.Away U.h →ₐ[k] k :=
  Fractions.lift U.h (evaluate U.χ (U.t.values T)) (isUnit_iff_ne_zero.mpr U.regular)

variable {U s} in
theorem Pullback.centre (P : U.Pullback s) :
    (Fractions.lift P.d O.origin (isUnit_iff_ne_zero.mpr P.regular)).comp P.ψ = U.centre := by
  obtain ⟨_, h, _⟩ := P.on_section O.origin (isUnit_iff_ne_zero.mpr P.regular)
    U.χ (U.t.values T) (by rw [← translate_at, translate_zero, U.t.decompose T U.χ U.point])
  exact h

/-- Shrink further at the origin to impose an extra open condition
on the target, retaining the map on the whole localized algebra. -/
theorem restrict (f : Localization.Away U.h) (hf : U.centre f ≠ 0) :
    ∃ P : U.Pullback s, IsUnit (P.ψ f) := by
  obtain ⟨P⟩ := U.pullback s
  have ha : Fractions.lift P.d O.origin (isUnit_iff_ne_zero.mpr P.regular) (P.ψ f) ≠ 0 :=
    (DFunLike.congr_fun P.centre f).trans_ne hf
  obtain ⟨d, hd, h, hu⟩ := shrink O.origin P.regular (P.ψ f) ha
  let i := IsScalarTower.toAlgHom k O.R (Localization.Away d)
  let u := Fractions.lift P.d i h
  obtain ⟨he, hm, -⟩ := P.on_section i h (u.comp P.b) (u ∘ P.z)
    (specialize s T U.t P.equation i h)
  let Q : U.Pullback s :=
    ⟨d, hd, u.comp P.b, u ∘ P.z, by
      rw [translate_at]
      exact specialize s T U.t P.equation i h, he⟩
  have hψ : u.comp P.ψ = Q.ψ := hm
  exact ⟨Q, (DFunLike.congr_fun hψ f) ▸ hu⟩

variable {E : Type} [CommRing E] [Algebra (Localization.Away U.h) E]
  [Algebra.IsIntegral (Localization.Away U.h) E]

/-- All lifts of any point over the new open, including over rings
with nilpotents, invert every one of the required denominators.
The same scalar functions still have a polynomial presentation. -/
theorem presented_on_fibre [Finite τ] {σ ι : Type} [Fintype ι]
    (v : σ → O.R) (hv : Algebra.adjoin k (Set.range v) = ⊤) (g : ι → E)
    (good : ∀ Q : Ideal E, Q.IsPrime →
      Q.under (Localization.Away U.h) = RingHom.ker U.centre → ∀ i, g i ∉ Q) :
    ∃ P : U.Pullback s, Nonempty (P.values.Presentation v) ∧
      ∀ {A : Type} [CommRing A] [Algebra k A] (x : O.R →ₐ[k] A) (hx : IsUnit (x P.d))
        (a : E →+* A),
        (∀ y, a (algebraMap (Localization.Away U.h) E y) =
          Fractions.lift P.d x hx (P.ψ y)) → ∀ i, IsUnit (a (g i)) := by
  have hp : (RingHom.ker U.centre).IsPrime := RingHom.ker_isPrime _
  obtain ⟨b, hb, h⟩ := avoid_list (RingHom.ker U.centre) g good
  obtain ⟨P, hP⟩ := U.restrict s b hb
  refine ⟨P, P.values.presentation hv, ?_⟩
  intro A _ _ x hx a ha i
  have hu : IsUnit (a (algebraMap (Localization.Away U.h) E b)) := by
    rw [ha]
    exact hP.map _
  obtain ⟨c, hc⟩ := h i
  rw [hc, map_mul] at hu
  exact isUnit_of_mul_isUnit_left hu

end ScalarChart
end
end SectionConjecture.LogBound.TorusCharts
