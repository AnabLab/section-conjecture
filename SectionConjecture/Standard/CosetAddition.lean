import SectionConjecture.Standard.InvariantCoordinates
import SectionConjecture.Standard.TateCoinvariants

/-!
# Addition on the torsion quotient

For the connected–étale sequence in draft §4, `splitlocal.tex` l.15–23, descend
the two factors of the coproduct to cosets of the inertia differences in turn.
Subtracting the values at zero then gives the addition error as a sum of products
of augmented coordinates.
-/

namespace SectionConjecture.Standard

/-- Pulling a function back along addition on the torsion group gives a finite sum
of products of functions in the same family (draft §4, `splitlocal.tex` l.15–23). -/
def HasIntegralCoproduct {G K : Type} [AddCommGroup G] [CommRing K] (B : Set (G → K)) : Prop :=
  ∀ f ∈ B, ∃ (ι : Type) (_ : Fintype ι) (g h : ι → G → K), (∀ i, g i ∈ B) ∧
    (∀ i, h i ∈ B) ∧ ∀ x y, f (x + y) = ∑ i, g i x * h i y

variable {F K G J : Type} [Field F] [NormedField K] [Algebra F K] [AddCommGroup G]

/-- Integral combinations constant on cosets, normalized to vanish at the identity
of the quotient in draft §4, `splitlocal.tex` l.15–23. -/
def augmentedCosetCoordinates (σ : J → K ≃ₐ[F] K) (B : Set (G → K)) (H : AddSubgroup G) :
    Set (G → K) :=
  {u | ∃ f, IntegralCombination σ B f ∧ CosetConstant H f ∧ u = fun x ↦ f x - f 0}

/-- Expand the coproduct of each summand in an integral combination, repeating its
coefficient for each term of the expansion (draft §4, `splitlocal.tex` l.15–23). -/
private lemma exists_coproduct_expansion {σ : J → K ≃ₐ[F] K} {B : Set (G → K)} {f : G → K}
    (hcop : HasIntegralCoproduct B) (hf : IntegralCombination σ B f) :
    ∃ (ι : Type) (_ : Fintype ι) (a : ι → K) (g h : ι → G → K),
      (∀ i, g i ∈ B) ∧ (∀ i, h i ∈ B) ∧ (∀ i, IsAlgebraic F (a i)) ∧
      (∀ i, ‖a i‖ ≤ 1) ∧ (∀ t i, σ t (a i) = a i) ∧
      ∀ x y, f (x + y) = ∑ i, a i * (g i x * h i y) := by
  obtain ⟨ι, _, b, a, hb, ha, hn, hfix, hsum⟩ := hf
  choose κ inst g h hg hh hexp using fun i ↦ hcop _ (hb i)
  let : ∀ i, Fintype (κ i) := inst
  refine ⟨Sigma κ, inferInstance, fun i ↦ a i.1, fun i ↦ g i.1 i.2, fun i ↦ h i.1 i.2,
    fun i ↦ hg i.1 i.2, fun i ↦ hh i.1 i.2, fun i ↦ ha i.1, fun i ↦ hn i.1,
    fun t i ↦ hfix t i.1, ?_⟩
  intro x y
  simp only [hsum, hexp, Finset.mul_sum, Fintype.sum_sigma]

variable [IsUltrametricDist K]

/-- The coproduct descends to the integral functions constant on cosets of `H` in
draft §4, `splitlocal.tex` l.15–23. Project each factor while fixing the other variable. -/
private lemma hasIntegralCoproduct_cosetConstant
    (σ : J → K ≃ₐ[F] K) (ρ : J → G ≃+ G) (H : AddSubgroup G) (B : Set (G → K))
    (hH : ∀ t, ∀ y ∈ H, (ρ t).symm y ∈ H)
    (halg : ∀ f ∈ B, ∀ x, IsAlgebraic F (f x))
    (heq : ∀ f ∈ B, ∀ t x, f (ρ t x) = σ t (f x))
    (hcop : HasIntegralCoproduct B) :
    HasIntegralCoproduct {f | IntegralCombination σ B f ∧ CosetConstant H f} := by
  rintro f ⟨hf, hcos⟩
  obtain ⟨ι, inst, a, g, h, hg, hh, ha, hn, hfix, hsum⟩ := exists_coproduct_expansion hcop hf
  have project (b v : ι → G → K) (hb : ∀ i, b i ∈ B) (hv : ∀ i x, IsAlgebraic F (v i x))
      (he : ∀ x y, f (x + y) = ∑ i, v i x * b i y) :
      ∃ c : ι → G → K, (∀ i, IntegralCombination σ B (c i) ∧ CosetConstant H (c i)) ∧
        ∀ x y, f (x + y) = ∑ i, v i x * c i y := by
    obtain ⟨c, hc, hcH, hpres⟩ := exists_coset_coordinates σ ρ H B hH heq b hb
    refine ⟨c, fun i ↦ ⟨hc i, hcH i⟩, fun x y ↦ (he x y).trans ?_⟩
    refine hpres (fun i ↦ v i x) (fun i ↦ hv i x) ?_ y
    intro u z hz
    simp only [← he, ← add_assoc, hcos _ z hz]
  obtain ⟨g', hg', hleft⟩ := project g (fun i y ↦ a i * h i y) hg
    (fun i y ↦ (ha i).mul (halg _ (hh i) y)) (by
      intro y x
      rw [add_comm, hsum]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [mul_assoc, mul_comm (h i y)])
  obtain ⟨h', hh', hright⟩ := project h (fun i x ↦ a i * g' i x) hh
    (fun i x ↦ (ha i).mul ((hg' i).1.isAlgebraic halg x)) (by
      intro x y
      rw [add_comm, hleft]
      exact Finset.sum_congr rfl fun i _ ↦ mul_right_comm _ _ _)
  refine ⟨ι, inst, fun i x ↦ a i * g' i x, h', ?_, hh', hright⟩
  intro i
  exact ⟨(hg' i).1.mul (ha i) (hn i) (fun t ↦ hfix t i),
    fun x y hy ↦ congrArg (a i * ·) ((hg' i).2 x y hy)⟩

/-- The augmented coordinates on the torsion quotient in draft §4, `splitlocal.tex`
l.15–23, satisfy the integral addition formula. -/
theorem hasIntegralAddition_augmentedCosetCoordinates
    (σ : J → K ≃ₐ[F] K) (ρ : J → G ≃+ G) (H : AddSubgroup G) (B : Set (G → K))
    (hH : ∀ t, ∀ y ∈ H, (ρ t).symm y ∈ H)
    (halg : ∀ f ∈ B, ∀ x, IsAlgebraic F (f x))
    (heq : ∀ f ∈ B, ∀ t x, f (ρ t x) = σ t (f x))
    (hcop : HasIntegralCoproduct B) : HasIntegralAddition (augmentedCosetCoordinates σ B H) := by
  constructor
  · rintro _ ⟨f, _, _, rfl⟩
    exact sub_self _
  rintro _ ⟨f, hf, hcos, rfl⟩
  obtain ⟨ι, _, g, h, hg, hh, hsum⟩ :=
    hasIntegralCoproduct_cosetConstant σ ρ H B hH halg heq hcop f ⟨hf, hcos⟩
  let e := (Fintype.equivFin ι).symm
  refine ⟨Fintype.card ι, fun i x ↦ g (e i) x - g (e i) 0, fun i y ↦ h (e i) y - h (e i) 0,
    fun i ↦ ⟨_, (hg (e i)).1, (hg (e i)).2, rfl⟩,
    fun i ↦ ⟨_, (hh (e i)).1, (hh (e i)).2, rfl⟩, ?_⟩
  intro x y
  rw [Equiv.sum_comp e (fun i ↦ (g i x - g i 0) * (h i y - h i 0))]
  simp only [sub_mul]
  simp only [mul_sub, Finset.sum_sub_distrib, ← hsum, add_zero, zero_add, sub_sub_sub_cancel_right]

end SectionConjecture.Standard
