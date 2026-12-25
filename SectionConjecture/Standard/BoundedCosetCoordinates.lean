import SectionConjecture.Standard.CosetAddition
import SectionConjecture.Standard.CosetSeparation

/-!
# Bounded coordinates on the torsion quotient

For the connected part in draft §4, `splitlocal.tex` l.15–23, the image of a connected
Tate vector reduces to zero and its coset is fixed by inertia. The values of the augmented
coordinates at this point lie in the open unit ball and are fixed by inertia.
-/

namespace SectionConjecture.Standard

/-- At a point reducing to zero whose coset is fixed by inertia, the bound on fixed
algebraic elements of the open unit ball applies to all augmented coset coordinates.
These coordinates detect the identity coset and satisfy the integral addition formula
for draft §4, `splitlocal.tex` l.15–23. -/
theorem exists_bounded_coset_coordinates {F K G J : Type} [Field F] [NormedField K]
    [IsUltrametricDist K] [Algebra F K] [AddCommGroup G] [Finite G]
    (σ : J → K ≃ₐ[F] K) (ρ : J → G ≃+ G) (H : AddSubgroup G) (B : Set (G → K))
    (hH : ∀ t, ∀ y ∈ H, (ρ t).symm y ∈ H)
    (halg : ∀ f ∈ B, ∀ x, IsAlgebraic F (f x))
    (heq : ∀ f ∈ B, ∀ t x, f (ρ t x) = σ t (f x))
    (hone : (1 : G → K) ∈ B)
    (hmul : ∀ f ∈ B, ∀ g ∈ B, f * g ∈ B)
    (hsep : ∀ x y : G, x ≠ y → ∃ f ∈ B, f x ≠ f y)
    (hcop : HasIntegralCoproduct B) (x : G) (hx : ∀ f ∈ B, ‖f x - f 0‖ < 1)
    (hfix : ∀ t, ρ t x - x ∈ H)
    (r : ℝ) (hr : ∀ z : K, IsAlgebraic F z → ‖z‖ < 1 → (∀ t, σ t z = z) → ‖z‖ ≤ r) :
    ∃ S : Set (G → K), HasIntegralAddition S ∧
      (∀ y, (∀ f ∈ S, f y = 0) → y ∈ H) ∧ ∀ f ∈ S, ‖f x‖ ≤ r := by
  refine ⟨augmentedCosetCoordinates σ B H,
    hasIntegralAddition_augmentedCosetCoordinates σ ρ H B hH halg heq hcop, ?_, ?_⟩
  · intro y hy
    refine mem_of_forall_integralCombination_eq σ ρ H B hH halg heq hone hmul hsep y ?_
    intro f hf hcos
    exact sub_eq_zero.mp (hy (fun z ↦ f z - f 0) ⟨f, hf, hcos, rfl⟩)
  rintro _ ⟨f, hf, hcos, rfl⟩
  refine hr (f x - f 0) ((hf.isAlgebraic halg x).sub (hf.isAlgebraic halg 0)) ?_ ?_
  · obtain ⟨ι, _, b, a, hb, _, hn, _, hsum⟩ := hf
    rw [hsum x, hsum 0, ← Finset.sum_sub_distrib]
    refine Finset.sum_induction _ (fun z : K ↦ ‖z‖ < 1)
      (fun _ _ hu hv ↦ (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt hu hv))
      (by simp) fun i _ ↦ ?_
    simp only [← mul_sub, norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hn i)).trans_lt (hx _ (hb i))
  · intro t
    have htx : f (ρ t x) = f x := by
      simpa only [add_sub_cancel] using hcos x _ (hfix t)
    rw [map_sub, ← hf.equivariant heq t x, ← hf.equivariant heq t 0, map_zero, htx]

end SectionConjecture.Standard
