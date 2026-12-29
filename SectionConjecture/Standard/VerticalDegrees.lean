import OAI.AlgebraicGeometry.FunctionFieldBSD.IntersectionTheory.Section
import OAI.NumberTheory.Transcendence.Geo.Ideal.Line
import OAI.NumberTheory.Transcendence.Geo.Point.Residue
import SectionConjecture.Standard.PicardFunction

/-!
# Component labels and vertical divisors

For §4, `lem:stable-edge-root`, of *The p-adic section conjecture*
(6 October 2026). On a subdivided circuit the labels increase by one
modulo ℓ in the forward direction and are zero off the circuit. The
degree of the resulting vertical divisor on each component vanishes
modulo ℓ. We use the relation for the whole fibre in place of any
self-intersection formula.
-/

namespace SectionConjecture.Standard.PicardDivisibility

open AlgebraicGeometry CategoryTheory
open OAI.NumberTheory.Transcendence

variable {ι : Type} [Fintype ι] {X : Scheme.{0}}

/-- The degree of the vertical class on one component is the sum of
differences with its neighbours. Here `d` is restriction and degree.
One only needs the off-diagonal degrees when the total class is zero. -/
theorem degree_vertical (d : X.Pic →+ ℤ) (L : ι → X.Line)
    (hL : X.pic (∏ j, L j) = 0) (i : ι) (N : Finset ι)
    (h1 : ∀ j ∈ N, d (X.pic (L j)) = 1)
    (h0 : ∀ j ∉ N, j ≠ i → d (X.pic (L j)) = 0) (a : ι → ℕ) :
    d (X.pic (∏ j, L j ^ a j)) = ∑ j ∈ N, ((a j : ℤ) - a i) := by
  have hp (M : ι → X.Line) : X.pic (∏ j, M j) = ∑ j, X.pic (M j) := by
    change X.picHom (Additive.ofMul (∏ j, M j)) = _
    rw [ofMul_prod, map_sum]
    rfl
  have hz : ∑ j, d (X.pic (L j)) = 0 := by rw [← map_sum, ← hp, hL, map_zero]
  rw [hp, map_sum]
  simp only [Scheme.pic_pow, map_nsmul, nsmul_eq_mul]
  calc
    _ = ∑ j, ((a j : ℤ) - a i) * d (X.pic (L j)) := by
      simp only [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum, hz, mul_zero, sub_zero]
    _ = ∑ j ∈ N, ((a j : ℤ) - a i) * d (X.pic (L j)) := by
      refine (Finset.sum_subset (Finset.subset_univ N) ?_).symm
      intro j _ hj
      by_cases hji : j = i
      · rw [hji, sub_self, zero_mul]
      · rw [h0 j hj hji, mul_zero]
    _ = _ := Finset.sum_congr rfl fun j hj ↦ by rw [h1 j hj, mul_one]

omit [Fintype ι] in
/-- At a vertex of the circuit, the two oriented differences are `1` and
`-1` modulo ℓ. At every other vertex all differences vanish. -/
theorem dvd_sum_sub_of_circuit {ℓ : ℕ} (a : ι → ℕ) (i : ι) (N : Finset ι)
    (h : (∀ j ∈ N, a j = a i) ∨
      ∃ u ∈ N, ∃ w ∈ N, u ≠ w ∧ (ℓ : ℤ) ∣ ((a u : ℤ) - a i - 1) ∧
        (ℓ : ℤ) ∣ ((a w : ℤ) - a i + 1) ∧
        ∀ j ∈ N, j ≠ u → j ≠ w → a j = a i) :
    (ℓ : ℤ) ∣ ∑ j ∈ N, ((a j : ℤ) - a i) := by
  classical
  rcases h with h | ⟨u, hu, w, hw, hne, hp, hm, hz⟩
  · rw [Finset.sum_eq_zero fun j hj ↦ by rw [h j hj, sub_self]]
    exact dvd_zero _
  · have hs : ({u, w} : Finset ι) ⊆ N := by
      intro j hj
      simp only [Finset.mem_insert, Finset.mem_singleton] at hj
      rcases hj with rfl | rfl
      · exact hu
      · exact hw
    rw [← Finset.sum_subset hs (f := fun j ↦ (a j : ℤ) - a i) (by
      intro j hj hj'
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj'
      rw [hz j hj hj'.1 hj'.2, sub_self]), Finset.sum_pair hne]
    convert dvd_add hp hm using 1
    ring

omit [Fintype ι] in
/-- Give successive vertices of a subdivided simple circuit the labels
`0, 1, …, ℓ - 1` repeatedly, with zero elsewhere. Only the vertices over
multiples of ℓ may have extra incident edges. Thus all degrees are divisible
by ℓ, while every forward difference is one modulo ℓ. -/
theorem exists_circuit_labels {ℓ n : ℕ} [NeZero ℓ] (hn : ℓ ∣ n)
    (e : ZMod n ↪ ι) (N : ι → Finset ι) (hsym : ∀ i j, j ∈ N i → i ∈ N j)
    (hne : ∀ z : ZMod n, z + 1 ≠ z - 1) (hsucc : ∀ z, e (z + 1) ∈ N (e z))
    (hsub : ∀ z, ZMod.castHom hn (ZMod ℓ) z ≠ 0 →
      ∀ j ∈ N (e z), j = e (z + 1) ∨ j = e (z - 1)) :
    ∃ a : ι → ℕ, (∀ i, (ℓ : ℤ) ∣ ∑ j ∈ N i, ((a j : ℤ) - a i)) ∧
      ∀ z, (ℓ : ℤ) ∣ ((a (e (z + 1)) : ℤ) - a (e z) - 1) := by
  classical
  let r := ZMod.castHom hn (ZMod ℓ)
  let a : ι → ℕ := Function.extend e (fun z ↦ (r z).val) (fun _ ↦ 0)
  have hval (z) : a (e z) = (r z).val := e.injective.extend_apply _ _ z
  have hstep (z) : (ℓ : ℤ) ∣ ((a (e (z + 1)) : ℤ) - a (e z) - 1) := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, hval, hval]
    push_cast
    simp only [ZMod.natCast_zmod_val, map_add, map_one]
    ring
  have hzero (i j : ι) (hj : j ∈ N i)
      (h : ∀ z, e z = i → j ≠ e (z + 1) ∧ j ≠ e (z - 1)) : a i = 0 := by
    by_cases hi : ∃ z, e z = i
    · obtain ⟨z, rfl⟩ := hi
      have hr : r z = 0 := by
        by_contra hne'
        exact (hsub z hne' j hj).elim (h z rfl).1 (h z rfl).2
      rw [hval, hr, ZMod.val_zero]
    · exact Function.extend_apply' _ _ i hi
  refine ⟨a, fun i ↦ dvd_sum_sub_of_circuit a i (N i) ?_, hstep⟩
  by_cases hi : ∃ z, e z = i
  · obtain ⟨z, rfl⟩ := hi
    right
    have hprev : e (z - 1) ∈ N (e z) := hsym _ _ (by simpa using hsucc (z - 1))
    refine ⟨_, hsucc z, _, hprev, e.injective.ne (hne z), hstep z, ?_, ?_⟩
    · have ht := hstep (z - 1)
      rw [sub_add_cancel] at ht
      convert dvd_neg.mpr ht using 1
      ring
    · intro j hj hp hm
      have h₁ : a (e z) = 0 := hzero _ _ hj (by
        intro t ht
        obtain rfl := e.injective ht
        exact ⟨hp, hm⟩)
      rw [h₁]
      apply hzero _ _ (hsym _ _ hj)
      rintro t rfl
      exact ⟨fun h ↦ hm (congrArg e (eq_sub_iff_add_eq.mpr (e.injective h).symm)),
        fun h ↦ hp (congrArg e (eq_add_of_sub_eq (e.injective h).symm))⟩
  · left
    intro j hj
    rw [hzero i j hj (fun z hz ↦ (hi ⟨z, hz⟩).elim)]
    exact hzero j i (hsym _ _ hj) fun z _ ↦
      ⟨fun h ↦ hi ⟨_, h.symm⟩, fun h ↦ hi ⟨_, h.symm⟩⟩

variable {R : Type} [CommRing R]

/-- If the product section cuts out the whole fibre, the product of
the line bundles has trivial class. This relation also survives arbitrary
base change, where individual components need no longer be Cartier. -/
theorem pic_prod_of_fibre [IsIntegral X] (f : X ⟶ Spec (.of R)) (π : R)
    (hπ : f.spCoord π ≠ 0) {L : ι → X.Line} {σ : ι → X.Raw}
    (hσ : ∀ j, (L j).Reg (σ j))
    (h : ∃ u : X.Rawˣ, ∏ j, σ j = f.spCoord π * u.val) :
    X.pic (∏ j, L j) = 0 := by
  obtain ⟨u, hu⟩ := h
  have hr : (1 : X.Line).Reg (f.spCoord π) := fun x ↦ (f.regAt_spCoord π x).line
  have hu' : (∏ j, L j).Reg u.val := by
    apply hr.div (fun x ↦ isRegular_iff_mem_nonZeroDivisors.mp (hr.isRegular hπ x))
    rw [one_mul, ← hu]
    exact LineBundle.reg_prod fun j _ ↦ hσ j
  rw [hu'.eq_principalLine, X.pic_principalLine]

/-- An effective combination of components gives a unit wherever the
base parameter is invertible. -/
theorem isUnit_prod_of_fibre (f : X ⟶ Spec (.of R)) (π : R) {σ : ι → X.Raw}
    (h : ∃ u : X.Rawˣ, ∏ j, σ j = f.spCoord π * u.val)
    (a : ι → ℕ) (z : X) (hz : π ∉ (f z).asIdeal) :
    IsUnit ((∏ j, σ j ^ a j) z) := by
  obtain ⟨u, hu⟩ := h
  have hπ : IsUnit (f.spCoord π z) := by
    rw [Scheme.Hom.spCoord_def, Scheme.Hom.isUnit_rawMap, Sp.raw_unit_iff]
    exact hz
  have hprod : IsUnit ((∏ j, σ j) z) := by
    rw [hu, Pi.mul_apply]
    exact hπ.mul (Pi.isUnit_iff.mp u.isUnit z)
  rw [Finset.prod_apply, IsUnit.prod_univ_iff] at hprod ⊢
  intro j
  rw [Pi.pow_apply]
  exact (hprod j).pow _

/-- The product section obtained from a subdivided circuit is invertible
away from the special fibre and has all component degrees divisible by ℓ.
We retain the label difference on each circuit edge for the calculation
at the chosen valuation. The line bundles may already have been pulled
back from a regular model over a discrete valuation ring. -/
theorem exists_vertical_section_of_circuit [IsIntegral X]
    (f : X ⟶ Spec (.of R)) (π : R) (hπ : f.spCoord π ≠ 0)
    {κ : Type} [Field κ] {X₀ : Scheme.{0}} (i : X₀ ⟶ X) (f₀ : X₀ ⟶ Spec (.of κ))
    {C : ι → Scheme.{0}} (c : ∀ j, C j ⟶ X₀)
    [∀ j, IsProper (c j ≫ f₀)] (hd : ∀ j, Order.krullDim (C j) = 1)
    {L : ι → X.Line} {σ : ι → X.Raw} (hσ : ∀ j, (L j).Reg (σ j))
    (h : ∃ u : X.Rawˣ, ∏ j, σ j = f.spCoord π * u.val)
    (N : ι → Finset ι) (hsym : ∀ j k, k ∈ N j → j ∈ N k)
    (h1 : ∀ j, ∀ k ∈ N j,
      ((c j).picMap (i.picMap (X.pic (L k)))).degree (c j ≫ f₀) = 1)
    (h0 : ∀ j, ∀ k ∉ N j, k ≠ j →
      ((c j).picMap (i.picMap (X.pic (L k)))).degree (c j ≫ f₀) = 0)
    {ℓ n : ℕ} [NeZero ℓ] (hn : ℓ ∣ n) (e : ZMod n ↪ ι)
    (hne : ∀ z : ZMod n, z + 1 ≠ z - 1) (hsucc : ∀ z, e (z + 1) ∈ N (e z))
    (hsub : ∀ z, ZMod.castHom hn (ZMod ℓ) z ≠ 0 →
      ∀ j ∈ N (e z), j = e (z + 1) ∨ j = e (z - 1)) :
    ∃ a : ι → ℕ, (∏ j, L j ^ a j).Reg (∏ j, σ j ^ a j) ∧
      (∀ z : X, π ∉ (f z).asIdeal → IsUnit ((∏ j, σ j ^ a j) z)) ∧
      (∀ j, (ℓ : ℤ) ∣ ((c j).picMap (i.picMap
        (X.pic (∏ k, L k ^ a k)))).degree (c j ≫ f₀)) ∧
      ∀ z, (ℓ : ℤ) ∣ ((a (e (z + 1)) : ℤ) - a (e z) - 1) := by
  obtain ⟨a, ha, he⟩ := exists_circuit_labels hn e N hsym hne hsucc hsub
  refine ⟨a, LineBundle.reg_prod fun j _ ↦ (hσ j).pow (a j),
    isUnit_prod_of_fibre f π h a, ?_, he⟩
  intro j
  let d := (Scheme.Pic.degreeHom (c j ≫ f₀) (hd j).le).comp ((c j).picMap.comp i.picMap)
  change (ℓ : ℤ) ∣ d (X.pic (∏ k, L k ^ a k))
  rw [degree_vertical d L (pic_prod_of_fibre f π hπ hσ h) j (N j) (h1 j) (h0 j)]
  exact ha j

end SectionConjecture.Standard.PicardDivisibility
