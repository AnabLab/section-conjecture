import SectionConjecture.Phase2.PrefixSequence
import SectionConjecture.Phase2.ProductTheorem.BoundedEquation
import SectionConjecture.Phase2.ProductTheorem.Main
import SectionConjecture.Phase2.LowScales
import SectionConjecture.Phase2.FiniteProjection.Cone
import SectionConjecture.Phase2.MinimalProducts.Descent
import SectionConjecture.Phase2.MinimalProducts.Equations
import SectionConjecture.Phase2.MinimalProducts.Factor
import SectionConjecture.Phase2.FiniteProjection.Homogenize
import SectionConjecture.Phase2.FiniteProjection.Norm
import SectionConjecture.Phase2.LowProjection
import SectionConjecture.Phase2.IndexScales
import SectionConjecture.Phase2.MinimalProducts.NormCut
import SectionConjecture.Phase2.FiniteProjection.PaddedForm

/-!
# The sequence theorem with a low factor for prefix data

The low-factor case of `prop:sequence-implies-nondensity` in §2 of *The Abelian Zilber–Pink
Conjecture* (24 September 2026). The prefix data and their fiber bounds are those of
`SectionConjecture.Phase2.PrefixSequence`. The first factor of the height decomposition is
bounded. It becomes the low factor of `def:sequence-data`, with scale one and eventual
avoidance of the proper torsion cosets of its image.

The sequence theorem with a low factor itself, `thm:sequence` proved in §5–§8, is stated on
one ambient variety as `no_forbidden_sequence_low`. The rest is proved here: the bounds of the
prefix points from those of the height decomposition, the rounding of the scales, the choice
of a low parent inside the image of the low projection, and the enlargement of the limit
projector.
-/

open SAV
open Filter (Tendsto atTop)
open scoped Topology

namespace SectionConjecture.Phase2

open AV

section Rounded

variable {k : Type} [Field k] {G : AbVar k} {V : Type} [NormedAddCommGroup V]
  [NormedSpace ℝ V] {x : ℕ → G.Point k} {h : G.Point k →+ V}

/-- A slower coordinate of a height decomposition vanishes at the rounded scale of a faster
one, by the upper bounds and the separation of the scales in §2,
`lemma:height-decomposition` (`02-sequences.tex`, lines 188–237). -/
theorem HeightDecomposition.tendsto_rounded_slower (D : HeightDecomposition x h)
    {g : G.Point k →+ G.Point k} (hg : Represented g) {j l : Fin D.s} (hjl : j < l) :
    Tendsto (fun i => (⌈D.r i l⌉₊ : ℝ)⁻¹ • h (g (D.e j (x i)))) atTop (𝓝 0) := by
  obtain ⟨C, hC⟩ := D.bounded g hg
  refine squeeze_zero_norm (a := fun i => C * (D.r i j / D.r i l)) (fun i => ?_)
    (by simpa using (D.separated j l hjl).const_mul C)
  have hj : 0 < D.r i j := zero_lt_one.trans_le (D.one_le i j)
  have hl : 0 < D.r i l := zero_lt_one.trans_le (D.one_le i l)
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)),
      ← div_eq_inv_mul]
  calc ‖h (g (D.e j (x i)))‖ / ⌈D.r i l⌉₊ ≤ ‖h (g (D.e j (x i)))‖ / D.r i l :=
        div_le_div_of_nonneg_left (norm_nonneg _) hl (Nat.le_ceil _)
    _ = ‖h (g (D.e j (x i)))‖ / D.r i j * (D.r i j / D.r i l) :=
        (div_mul_div_cancel₀ hj.ne').symm
    _ ≤ C * (D.r i j / D.r i l) :=
        mul_le_mul_of_nonneg_right (hC i j) (div_nonneg hj.le hl.le)

/-- The coordinates slower than `l` vanish together at the rounded scale of `l`. -/
theorem HeightDecomposition.tendsto_rounded_sum_slower (D : HeightDecomposition x h)
    {g : G.Point k →+ G.Point k} (hg : Represented g) (l : Fin D.s) :
    Tendsto (fun i => ∑ j ∈ Finset.Iio l, (⌈D.r i l⌉₊ : ℝ)⁻¹ • h (g (D.e j (x i))))
      atTop (𝓝 0) := by
  have := tendsto_finsetSum (Finset.Iio l) fun j (hj : j ∈ Finset.Iio l) =>
    D.tendsto_rounded_slower hg (Finset.mem_Iio.mp hj)
  rwa [Finset.sum_const_zero] at this

end Rounded

section ProductCut

variable {k : Type} [Field k]

namespace LowIndex

open MvPolynomial

/-- An affine chart of the product in §8, `eq:cut-polynomial-index`, has one variable for
each of the `d l` local coordinates in block `l`. -/
abbrev Variables {r : ℕ} (d : Fin r → ℕ) := (l : Fin r) × Fin (d l)

variable {r : ℕ} {d : Fin r → ℕ}

/-- Total order in one block of a multi-index, §7, `eq:weighted-index`. -/
def orderIn (a : Variables d →₀ ℕ) (l : Fin r) : ℕ :=
  ∑ j : Fin (d l), a ⟨l, j⟩

/-- The affine expression for the index bound in §8, `eq:cut-polynomial-index`.
Substituting `X + x` gives the Taylor coefficients at `x`. -/
def HasIndex (D : Fin r → ℕ) (P : MvPolynomial (Variables d) k) (x : Variables d → k)
    (η : ℝ) : Prop :=
  ∀ a ∈ (bind₁ (fun j => X j + C (x j)) P).support,
    η ≤ ∑ l, (orderIn a l : ℝ) / D l

/-- The reduced ideal of an index locus on the chosen affine chart, §8, “Components of
separated index loci”. At an irrational level, ≥ and > coincide for the rational weights. -/
def indexIdeal (D : Fin r → ℕ) (P : MvPolynomial (Variables d) k) (σ : ℝ) :
    Ideal (MvPolynomial (Variables d) k) :=
  vanishingIdeal k {x | HasIndex D P x σ}

/-- At positive index the constant Taylor coefficient vanishes. Thus the index locus
is proper for a nonzero form, as used in §8 before `eq:cut-product-threshold`. -/
theorem mem_indexIdeal (D : Fin r → ℕ) (P : MvPolynomial (Variables d) k)
    {σ : ℝ} (hσ : 0 < σ) : P ∈ indexIdeal D P σ := by
  apply mem_vanishingIdeal_iff.mpr
  intro x hx
  have ht : constantCoeff.comp (bind₁ (fun j => X j + C (x j))).toRingHom = eval x := by
    ext <;> simp
  change eval x P = 0
  rw [← ht, RingHom.comp_apply, constantCoeff_eq]
  by_contra hne
  have h := hx 0 (mem_support_iff.mpr hne)
  exact hσ.not_ge (by simpa [orderIn] using h)

private theorem common_minimal_prime {ι : Type} [Finite ι]
    (I : ℕ → Ideal (MvPolynomial ι k)) (hI : Monotone I) (x : ι → k)
    (hx : I (Nat.card ι + 1) ≤ vanishingIdeal k {x}) :
    ∃ j : ℕ, ∃ p ≤ vanishingIdeal k {x},
      (I j).IsMinimalPrime p ∧ (I (j + 1)).IsMinimalPrime p := by
  by_contra h
  have bound (j : ℕ) (p : Ideal (MvPolynomial ι k)) (hpx : p ≤ vanishingIdeal k {x})
      (hp : (I j).IsMinimalPrime p) : (j : ℕ∞) ≤ p.height := by
    induction j generalizing p with
    | zero => simp
    | succ j ih =>
      have : p.IsPrime := hp.isPrime
      obtain ⟨q, hq, hqp⟩ := Ideal.exists_minimalPrimes_le ((hI j.le_succ).trans hp.le)
      have : q.IsPrime := hq.isPrime
      have hne : q ≠ p := by
        rintro rfl
        exact h ⟨j, q, hpx, hq, hp⟩
      rw [Nat.cast_succ]
      exact (add_le_add_left (ih q (hqp.trans hpx) hq) 1).trans
        (Ideal.height_add_one_le_of_lt_of_isPrime (lt_of_le_of_ne hqp hne))
  obtain ⟨p, hp, hpx⟩ := Ideal.exists_minimalPrimes_le hx
  have hu := Ideal.height_le_ringKrullDim_of_ne_top hp.isPrime.ne_top
  rw [MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite,
    ringKrullDim_eq_zero_of_isField (Field.toIsField k), zero_add] at hu
  have hl := (WithBot.coe_le_coe.mpr (bound _ p hpx hp)).trans hu
  norm_cast at hl
  omega

/-- The component argument of §8, between `eq:cut-ratios` and `eq:cut-product-threshold`.
Start at a small irrational level and use a fixed rational gap. A strictly nested chain
through the point would exceed the dimension of the affine space. -/
theorem exists_common_component {η : ℝ} (hη : 0 < η) (d : Fin r → ℕ) :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 ∧
      ∀ (D : Fin r → ℕ) (P : MvPolynomial (Variables d) k) (x : Variables d → k),
        HasIndex D P x η → ∃ σ : ℝ, 0 < σ ∧ Irrational σ ∧ Irrational (σ + ε) ∧
          ∃ p ≤ vanishingIdeal k {x},
            (indexIdeal D P σ).IsMinimalPrime p ∧
            (indexIdeal D P (σ + ε)).IsMinimalPrime p := by
  let N := Nat.card (Variables d)
  have hN : 0 < ((N + 1 + 1 : ℕ) : ℝ) := by positivity
  obtain ⟨ε, hε, hu⟩ := exists_rat_btwn (lt_min one_pos (div_pos hη hN))
  obtain ⟨hε₁, hεη⟩ := lt_min_iff.mp hu
  obtain ⟨τ, hirr, hτ, hτε⟩ := exists_irrational_btwn hε
  let σ (j : ℕ) := τ + (j : ℝ) * ε
  have hσ (j : ℕ) : Irrational (σ j) := by
    simpa [σ] using hirr.add_ratCast ((j : ℚ) * ε)
  refine ⟨ε, hε, hε₁.le, fun D P x hx => ?_⟩
  have hI : Monotone (fun j => indexIdeal D P (σ j)) := by
    intro i j hij
    refine vanishingIdeal_anti_mono ?_
    intro y hy a ha
    have : σ i ≤ σ j :=
      add_le_add_right (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hij) hε.le) _
    exact this.trans (hy a ha)
  have htop : indexIdeal D P (σ (N + 1)) ≤ vanishingIdeal k {x} := by
    refine vanishingIdeal_anti_mono (Set.singleton_subset_iff.mpr ?_)
    intro a ha
    have ht : σ (N + 1) < η := by
      calc
        _ < (ε : ℝ) + ((N + 1 : ℕ) : ℝ) * ε := add_lt_add_left hτε _
        _ = ((N + 1 + 1 : ℕ) : ℝ) * ε := by push_cast; ring
        _ < η := (lt_div_iff₀' hN).mp hεη
    exact ht.le.trans (hx a ha)
  obtain ⟨j, p, hpx, h₁, h₂⟩ := common_minimal_prime _ hI x htop
  have hs : σ j + ε = σ (j + 1) := by
    simp only [σ, Nat.cast_succ, add_mul, one_mul, add_assoc]
  refine ⟨σ j, by unfold σ; positivity, hσ j, ?_, p, hpx, h₁, ?_⟩
  · rw [hs]
    exact hσ _
  · rw [hs]
    exact h₂

/-- The weighted order of a local section in factorwise parameters, §7,
`eq:weighted-index`. The weights here are the reciprocals of `w l = n * b l ^ 2`. -/
def HasLocalIndex (w : Fin r → ℕ) (s : MvPowerSeries (Variables d) k) (η : ℝ) : Prop :=
  ∀ a, MvPowerSeries.coeff a s ≠ 0 → η ≤ ∑ l, (orderIn a l : ℝ) / w l

/-- A polynomial vanishing at the center of formal block `l` contributes at least
one to the local index after taking its `w l`-th power. This uses the block weights of
§7, `eq:weighted-index`, of *The Abelian Zilber–Pink Conjecture* (24 September 2026). -/
theorem hasLocalIndex_of_pow_dvd {σ : Type} (w : Fin r → ℕ) (l : Fin r) (hw : 0 < w l)
    (ψ : σ → MvPowerSeries (Variables d) k)
    (hblock : ∀ j α, MvPowerSeries.coeff α (ψ j) ≠ 0 → ∀ v ∈ α.support, v.1 = l)
    (P : MvPolynomial σ k) (hP : eval (fun j => MvPowerSeries.constantCoeff (ψ j)) P = 0)
    {g : MvPowerSeries (Variables d) k} (hdvd : (aeval ψ P) ^ w l ∣ g) :
    HasLocalIndex w g 1 := by
  classical
  have hsupport (Q : MvPolynomial σ k) (a : Variables d →₀ ℕ)
      (ha : MvPowerSeries.coeff a (aeval ψ Q) ≠ 0) : ∀ v ∈ a.support, v.1 = l := by
    induction Q using MvPolynomial.induction_on generalizing a with
    | C c =>
      intro v hv
      have ha0 : a ≠ 0 := fun h ↦ by simp [h] at hv
      exact False.elim (ha (by rw [aeval_C, ← MvPowerSeries.c_eq_algebraMap,
        MvPowerSeries.coeff_C_of_ne_zero ha0]))
    | add f g hf hg =>
      rw [map_add, map_add] at ha
      by_cases h : MvPowerSeries.coeff a (aeval ψ f) = 0
      · apply hg a
        rwa [h, zero_add] at ha
      · exact hf a h
    | mul_X f j hf =>
      rw [map_mul, aeval_X, MvPowerSeries.coeff_mul] at ha
      obtain ⟨p, hp, hp₀⟩ := Finset.exists_ne_zero_of_sum_ne_zero ha
      intro v hv
      rw [← Finset.HasAntidiagonal.mem_antidiagonal.mp hp] at hv
      rcases Finset.mem_union.mp (Finsupp.support_add hv) with hv | hv
      · exact hf p.1 (left_ne_zero_of_mul hp₀) v hv
      · exact hblock j p.2 (right_ne_zero_of_mul hp₀) v hv
  have hcomp : MvPowerSeries.constantCoeff.comp (aeval ψ).toRingHom =
      eval (fun j => MvPowerSeries.constantCoeff (ψ j)) := by
    apply MvPolynomial.ringHom_ext <;> intro i <;> simp [MvPowerSeries.algebraMap_apply]
  have hconst : MvPowerSeries.constantCoeff (aeval ψ P) = 0 := by
    exact (DFunLike.congr_fun hcomp P).trans hP
  let weight := FiniteProjection.blockWeight d l
  have hweight (a : Variables d →₀ ℕ) : Finsupp.weight weight a = orderIn a l :=
    FiniteProjection.weight_blockWeight l a
  have ho : (1 : ℕ∞) ≤ MvPowerSeries.weightedOrder weight (aeval ψ P) := by
    apply MvPowerSeries.nat_le_weightedOrder
    intro a ha
    by_contra hne
    have ha₀ : a ≠ 0 := by
      rintro rfl
      exact hne (by rwa [MvPowerSeries.coeff_zero_eq_constantCoeff_apply])
    obtain ⟨⟨j, i⟩, hi⟩ := Finsupp.support_nonempty_iff.mpr ha₀
    have hj : j = l := hsupport P a hne ⟨j, i⟩ hi
    subst j
    have hle : a ⟨l, i⟩ ≤ orderIn a l :=
      Finset.single_le_sum (fun j _ ↦ Nat.zero_le (a ⟨l, j⟩)) (Finset.mem_univ i)
    have hpos := Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hi)
    exact (not_lt_of_ge (hpos.trans hle)) (by simpa only [hweight] using ha)
  have hp : (w l : ℕ∞) ≤ MvPowerSeries.weightedOrder weight ((aeval ψ P) ^ w l) := by
    calc
      (w l : ℕ∞) = (w l) • (1 : ℕ∞) := by simp
      _ ≤ (w l) • MvPowerSeries.weightedOrder weight (aeval ψ P) := nsmul_le_nsmul_right ho _
      _ ≤ _ := MvPowerSeries.le_weightedOrder_pow weight _
  obtain ⟨q, rfl⟩ := hdvd
  intro a ha
  have hm := MvPowerSeries.le_weightedOrder_mul weight
    (f := (aeval ψ P) ^ w l) (g := q)
  have hle : (w l : ℕ∞) ≤ Finsupp.weight weight a :=
    hp.trans (le_self_add.trans (hm.trans (MvPowerSeries.weightedOrder_le weight ha)))
  rw [hweight] at hle
  have hord : w l ≤ orderIn a l := ENat.natCast_le_natCast.mp hle
  calc
    (1 : ℝ) ≤ (orderIn a l : ℝ) / w l :=
      (le_div_iff₀ (Nat.cast_pos.mpr hw)).mpr (by simpa only [one_mul] using Nat.cast_le.mpr hord)
    _ ≤ ∑ j, (orderIn a j : ℝ) / w j :=
      Finset.single_le_sum (f := fun j : Fin r ↦ (orderIn a j : ℝ) / w j)
        (fun j _ ↦ div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (Finset.mem_univ l)

/-- Transfer the index from a local divisor of the norm to the norm itself, allowing the
bounded multiplier of all weights' denominators in §8, `eq:cut-polynomial-index`. -/
theorem hasIndex_of_local_dvd {u U : ℕ} (hu : 0 < u) (huU : u ≤ U)
    {w : Fin r → ℕ} {s : MvPowerSeries (Variables d) k} {η : ℝ} (hη : 0 < η)
    (hs : HasLocalIndex w s η) {P : MvPolynomial (Variables d) k} {x : Variables d → k}
    (hdvd : s ∣ (bind₁ (fun j => X j + C (x j)) P : MvPowerSeries (Variables d) k)) :
    HasIndex (fun l => u * w l) P x (η / U) := by
  intro a ha
  obtain ⟨g, hg⟩ := hdvd
  have hc := mem_support_iff.mp ha
  rw [← MvPolynomial.coeff_coe, hg, MvPowerSeries.coeff_mul] at hc
  obtain ⟨b, hb, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hc
  have hba : b.1 ≤ a := by
    rw [← Finset.HasAntidiagonal.mem_antidiagonal.mp hb]
    exact le_self_add
  have hor (l : Fin r) : orderIn b.1 l ≤ orderIn a l :=
    Finset.sum_le_sum fun _ _ => hba _
  have hp : (0 : ℝ) < u := Nat.cast_pos.mpr hu
  have h' : η ≤ ∑ l, (orderIn a l : ℝ) / w l := by
    refine (hs b.1 (left_ne_zero_of_mul hne)).trans (Finset.sum_le_sum fun l _ => ?_)
    exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (hor l)) (Nat.cast_nonneg _)
  calc
    η / U ≤ η / (u : ℝ) := div_le_div_of_nonneg_left hη.le hp (Nat.cast_le.mpr huU)
    _ ≤ (∑ l, (orderIn a l : ℝ) / w l) / u := div_le_div_of_nonneg_right h' hp.le
    _ = _ := by
      rw [Finset.sum_div]
      exact Finset.sum_congr rfl fun l _ => by rw [div_div, Nat.cast_mul, mul_comm]

private theorem eventually_separated_degrees (u n : ℕ → ℕ) (b : ℕ → Fin r → ℕ)
    (hb : ∀ i l, 0 < b i l)
    (hsep : ∀ j l, j < l → Tendsto (fun i => (b i l : ℝ) / b i j) atTop (𝓝 0))
    (B : ℕ) :
    ∀ᶠ i in atTop, ∀ j l, j < l →
      B * (u i * (n i * b i l ^ 2)) ≤ u i * (n i * b i j ^ 2) := by
  refine Filter.eventually_all.mpr fun j => Filter.eventually_all.mpr fun l => ?_
  by_cases hjl : j < l
  · have ht : Tendsto (fun i => (B : ℝ) * ((b i l : ℝ) / b i j) ^ 2) atTop (𝓝 0) := by
      simpa using ((hsep j l hjl).pow 2).const_mul (B : ℝ)
    filter_upwards [ht.eventually (gt_mem_nhds one_pos)] with i hi
    intro _
    have hp : (0 : ℝ) < b i j := Nat.cast_pos.mpr (hb _ _)
    rw [div_pow, ← mul_div_assoc, div_lt_iff₀ (pow_pos hp 2), one_mul] at hi
    have hle : B * b i l ^ 2 ≤ b i j ^ 2 := by exact_mod_cast hi.le
    rw [mul_left_comm B, mul_left_comm B]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hle)
  · exact Filter.Eventually.of_forall fun _ h => (hjl h).elim

/-- A polynomial defined over a particular coefficient field inside `k`. -/
def DefinedOver {F ι : Type} [Field F] [Algebra F k] (K : IntermediateField F k)
    (P : MvPolynomial ι k) : Prop :=
  ∃ Q : MvPolynomial ι K, MvPolynomial.map K.val.toRingHom Q = P

/-- The dehomogenization of a form of multidegree `D` has these block degree bounds.
Conversely each monomial can be completed to multidegree `D` in the omitted coordinates. -/
def HasDegrees (D : Fin r → ℕ) (P : MvPolynomial (Variables d) k) : Prop :=
  ∀ a ∈ P.support, ∀ l, orderIn a l ≤ D l

/-- Product components in the affine chart of §8 of *The Abelian Zilber–Pink Conjecture*
(24 September 2026, `08-cut.tex`, `eq:cut-product-threshold`). A point lies in the locus
if each of its blocks occurs there. For a nonempty closed locus this makes each block
image closed, by fixing the other coordinates at one point of the locus. -/
def IsProduct (p : Ideal (MvPolynomial (Variables d) k)) : Prop :=
  ∀ x : Variables d → k, (∀ l, ∃ y ∈ zeroLocus k p, ∀ j : Fin (d l), y ⟨l, j⟩ = x ⟨l, j⟩) →
    x ∈ zeroLocus k p

/-- The single factor case of §8, `08-cut.tex`, lines 164–165. A witness for block
zero agrees with the proposed point at every coordinate. -/
theorem isProduct_one {d : Fin 1 → ℕ} (p : Ideal (MvPolynomial (Variables d) k)) :
    IsProduct p := by
  intro x hx
  obtain ⟨y, hy, he⟩ := hx 0
  have h : y = x := by
    funext ⟨l, j⟩
    obtain rfl : l = 0 := Subsingleton.elim _ _
    exact he j
  rwa [← h]

variable [CharZero k]

/-- The affine charts for the finite projections in §8 of *The Abelian Zilber–Pink
Conjecture* (24 September 2026, `08-cut.tex`, lines 47–73), after omitting the factors
of dimension zero. In each block use projective coordinates over `K i` starting with
the forms defining the projection. The first form is nonzero at the marked point and
defines both charts. Thus the projection just reads off some coordinates. The charts
can vary with `i`. The image of the source chart is the whole target chart. -/
structure ProjectedProducts (k : Type) [Field k] [CharZero k] where
  r : ℕ
  pos : 0 < r
  d : Fin r → ℕ
  dim_pos : ∀ l, 0 < d l
  N : Fin r → ℕ
  coord : ∀ l, Fin (d l) → Fin (N l)
  K : ℕ → IntermediateField ℚ k
  finite : ∀ i, FiniteDimensional ℚ (K i)
  Z : ℕ → (l : Fin r) → Set (Fin (N l) → k)
  y : ℕ → (l : Fin r) → Fin (N l) → k
  mem : ∀ i l, y i l ∈ Z i l
  onto : ∀ i l (x : Fin (d l) → k), ∃ z ∈ Z i l, z ∘ coord l = x

namespace ProjectedProducts

variable (T : ProjectedProducts k)

/-- The projected point in §8, `eq:cut-polynomial-index`. -/
def point (i : ℕ) (a : Variables T.d) : k := T.y i a.1 (T.coord a.1 a.2)

/-- The bounded cut exclusion of §5, `prop:minimal-products` (1), in the chosen charts.
Both bounds are fixed before the eventual quantifier. The extension and the equation
may vary with the index, with no bound on the degree of the marked point. -/
def AvoidsCuts : Prop :=
  ∀ D B : ℕ, ∀ᶠ i in atTop, ∀ (l : Fin T.r) (L : IntermediateField (T.K i) k),
    FiniteDimensional (T.K i) L → Module.finrank (T.K i) L ≤ B →
    ∀ Q : MvPolynomial (Fin (T.N l)) k, Q.totalDegree ≤ D → DefinedOver L Q →
      eval (T.y i l) Q = 0 → ∀ z ∈ T.Z i l, eval z Q = 0

/-- Pullback through the finite projection in the last paragraph of the proof of
`prop:product-cut` in §8, `08-cut.tex`, lines 321–330. Surjectivity detects a nonzero
target equation, and renaming variables preserves the field of definition. -/
theorem avoids_projected_cuts (h : T.AvoidsCuts) (D B : ℕ) :
    ∀ᶠ i in atTop, ∀ (l : Fin T.r) (L : IntermediateField (T.K i) k),
      FiniteDimensional (T.K i) L → Module.finrank (T.K i) L ≤ B →
      ∀ Q : MvPolynomial (Fin (T.d l)) k, Q.totalDegree ≤ D → DefinedOver L Q →
        eval (T.point i ∘ Sigma.mk l) Q = 0 → Q = 0 := by
  filter_upwards [h D B] with i hi
  intro l L hfin hB Q hQ hL hzero
  have hQ' : DefinedOver L (rename (T.coord l) Q) := by
    obtain ⟨Q', rfl⟩ := hL
    exact ⟨rename (T.coord l) Q', map_rename _ _ _⟩
  have hzero' : eval (T.y i l) (rename (T.coord l) Q) = 0 := by
    rw [eval_rename]
    exact hzero
  have he := hi l L hfin hB _ ((totalDegree_rename_le _ _).trans hQ) hQ' hzero'
  apply MvPolynomial.funext
  intro x
  obtain ⟨z, hz, rfl⟩ := T.onto i l x
  rw [map_zero, ← eval_rename]
  exact he z hz

end ProjectedProducts

variable [IsAlgClosed k] [Algebra.IsAlgebraic ℚ k]

set_option linter.unusedSectionVars false in
/-- The affine component step of §8 of *The Abelian Zilber–Pink Conjecture* (24 September
2026, `08-cut.tex`, `eq:cut-product-threshold` and `prop:product-cut`, lines 301–305).

This is the product theorem of Faltings (Ann. of Math. 133 (1991), Theorem 3.1; explicit form
by Evertse, Acta Arith. 73 (1995), Theorem 1) on one affine chart, with a constant that is not
the one of Evertse. The proof is in `SectionConjecture.Phase2.ProductTheorem`. It works directly
on the chart. A common component is closed under gluing two points along a cut between the
blocks (`piecewise_mem_of_common_component`). Gluing points for one block after the other shows
that the component contains the product of its block projections. -/
theorem exists_product_threshold (hr : 2 ≤ r) (hd : ∀ l, 0 < d l)
    {ε : ℝ} (hε : 0 < ε) (hε₁ : ε ≤ 1) :
    ∃ A : ℕ, ∀ (D : Fin r → ℕ), (∀ l, 0 < D l) → (∀ j l, j < l → A * D l ≤ D j) →
      ∀ P : MvPolynomial (Variables d) k, P ≠ 0 → HasDegrees D P →
        ∀ σ : ℝ, 0 < σ → Irrational σ → Irrational (σ + ε) →
          ∀ p : Ideal (MvPolynomial (Variables d) k),
            (indexIdeal D P σ).IsMinimalPrime p →
            (indexIdeal D P (σ + ε)).IsMinimalPrime p → IsProduct p := by
  have : Nonempty (Variables d) := ⟨⟨⟨0, by omega⟩, ⟨0, hd _⟩⟩⟩
  obtain ⟨A, hA⟩ := exists_nat_gt (ProductTheorem.compareConst (Fintype.card (Variables d)) ε)
  refine ⟨A, fun D hD hsep P _ hdeg σ _ _ _ p hp hp' => ?_⟩
  have hw (a : Variables d →₀ ℕ) :
      ProductTheorem.weight (fun i : Variables d => D i.1) a = ∑ l, (orderIn a l : ℝ) / D l := by
    simp only [ProductTheorem.weight, orderIn, Fintype.sum_sigma, Nat.cast_sum, Finset.sum_div]
  have hI (η : ℝ) : indexIdeal D P η = vanishingIdeal k
      {x | ProductTheorem.IndexGE (fun i : Variables d => D i.1) P x η} := by
    simp only [indexIdeal, HasIndex, ProductTheorem.IndexGE, hw]
  rw [hI] at hp hp'
  have hglue (j : ℕ) {x y : Variables d → k} (hx : x ∈ zeroLocus k p) (hy : y ∈ zeroLocus k p) :
      (fun i => if (i.1 : ℕ) < j then x i else y i) ∈ zeroLocus k p :=
    ProductTheorem.piecewise_mem_of_common_component Sigma.fst D hD hε hε₁ hA hsep P
      (fun a ha i => (Finset.single_le_sum (f := fun j => a ⟨i.1, j⟩) (fun _ _ => Nat.zero_le _)
        (Finset.mem_univ i.2)).trans (hdeg a ha i.1)) σ p hp hp'.le j hx hy
  -- glue the witnesses of the blocks one after the other
  intro x hx
  choose y hy hyx using hx
  have hstep (n : ℕ) (hn : n < r) : ∃ z ∈ zeroLocus k p, ∀ i : Variables d, (i.1 : ℕ) ≤ n →
      z i = x i := by
    induction n with
    | zero =>
      refine ⟨y ⟨0, hn⟩, hy _, fun ⟨l, j⟩ hl => ?_⟩
      obtain rfl : l = ⟨0, hn⟩ := Fin.ext (Nat.le_zero.mp hl)
      exact hyx _ j
    | succ n ih =>
      obtain ⟨z, hz, hzx⟩ := ih (by omega)
      refine ⟨_, hglue (n + 1) hz (hy ⟨n + 1, hn⟩), fun ⟨l, j⟩ hl => ?_⟩
      dsimp only at hl ⊢
      split_ifs with hlt
      · exact hzx ⟨l, j⟩ (Nat.lt_succ_iff.mp hlt)
      · obtain rfl : l = ⟨n + 1, hn⟩ := Fin.ext (by simp only; omega)
        exact hyx _ j
  obtain ⟨z, hz, hzx⟩ := hstep (r - 1) (by omega)
  have : z = x := funext fun i => hzx i (by have := i.1.2; omega)
  exact this ▸ hz

omit [CharZero k] [Algebra.IsAlgebraic ℚ k] in
/-- Some factor of a proper product component is proper, §8 of *The Abelian Zilber–Pink
Conjecture* (24 September 2026, `08-cut.tex`, `prop:product-cut`, lines 307–309). A point outside
the component has a block that does not occur there. Take a polynomial of the ideal that does not
vanish at a point of the component with this block exchanged, and fix the other blocks. -/
theorem exists_block_mem_of_isProduct {p : Ideal (MvPolynomial (Variables d) k)} [p.IsPrime]
    (hp : p ≠ ⊥) (hprod : IsProduct p) :
    ∃ (l : Fin r) (g : MvPolynomial (Fin (d l)) k), g ≠ 0 ∧ rename (Sigma.mk l) g ∈ p := by
  classical
  have hrad : vanishingIdeal k (zeroLocus k p) = p := IsPrime.vanishingIdeal_zeroLocus p
  obtain ⟨z, hz⟩ : (zeroLocus k p).Nonempty := by
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty] at h
    rw [h, vanishingIdeal_empty] at hrad
    exact Ideal.IsPrime.ne_top ‹_› hrad.symm
  obtain ⟨x, hx⟩ : ∃ x, x ∉ zeroLocus k p := by
    by_contra! h
    refine hp (eq_bot_iff.mpr fun f hf => Ideal.mem_bot.mpr (MvPolynomial.funext fun x => ?_))
    rw [map_zero]
    exact h x f hf
  obtain ⟨l, hl⟩ : ∃ l, ¬ ∃ y ∈ zeroLocus k p, ∀ j : Fin (d l), y ⟨l, j⟩ = x ⟨l, j⟩ := by
    by_contra! h
    exact hx (hprod x h)
  -- the point `z` with block `l` replaced by that of `y`
  let s (y : Variables d → k) : Variables d → k := fun i => if i.1 = l then y i else z i
  have hs : s x ∉ zeroLocus k p := fun h => hl ⟨_, h, fun j => by simp [s]⟩
  obtain ⟨f, hf, hfx⟩ : ∃ f ∈ p, aeval (s x) f ≠ 0 := by
    by_contra! h
    exact hs h
  let g : MvPolynomial (Fin (d l)) k :=
    bind₁ (fun i : Variables d => if h : i.1 = l then X (h ▸ i.2) else C (z i)) f
  have hg (y : Variables d → k) : aeval (fun j => y ⟨l, j⟩) g = aeval (s y) f := by
    rw [aeval_bind₁]
    congr 2
    funext i
    obtain ⟨m, j⟩ := i
    by_cases h : m = l
    · subst h
      simp [s]
    · simp [s, h]
  refine ⟨l, g, fun h => hfx ?_, ?_⟩
  · rw [← hg, h, map_zero]
  · rw [← hrad, mem_vanishingIdeal_iff]
    intro y hy
    rw [aeval_rename]
    refine (hg y).trans (hprod (s y) (fun m => ?_) f hf)
    by_cases h : m = l
    · subst h
      exact ⟨y, hy, fun j => by simp [s]⟩
    · exact ⟨z, hz, fun j => by simp [s, h]⟩

set_option linter.unusedVariables false in
/-- The equation on a proper product component in §8 of *The Abelian Zilber–Pink
Conjecture* (24 September 2026, `08-cut.tex`, `lemma:conjugate-product-degree`
and `prop:product-cut`, lines 307–320). No separation of the degrees is required here.

The preprint bounds the conjugate count times the product of the factor degrees, by comparing
the local multiplicity from the index gap with multihomogeneous Bézout. It then takes an
equation of a proper factor over a field of definition of the component. The proof here works
over `K` instead, with the contraction of the prime to the polynomials over `K`, that is, with
the union of all conjugates. Since the prime is nonzero, some factor is proper
(`exists_block_mem_of_isProduct`). The same comparison, for dimensions of spaces of polynomials,
bounds the degree in each variable of an equation over `K` in this block
(`ProductTheorem.exists_equation_of_common_component`). So the extension can be trivial. -/
theorem exists_bounded_equation_of_isProduct (hr : 0 < r) (hd : ∀ l, 0 < d l)
    {ε : ℝ} (hε : 0 < ε) (hε₁ : ε ≤ 1) :
    ∃ B : ℕ, ∀ (K : IntermediateField ℚ k), FiniteDimensional ℚ K →
      ∀ (D : Fin r → ℕ), (∀ l, 0 < D l) →
        ∀ P : MvPolynomial (Variables d) k, P ≠ 0 → DefinedOver K P → HasDegrees D P →
          ∀ σ : ℝ, 0 < σ → Irrational σ → Irrational (σ + ε) →
            ∀ p : Ideal (MvPolynomial (Variables d) k), p ≠ ⊥ →
              (indexIdeal D P σ).IsMinimalPrime p →
              (indexIdeal D P (σ + ε)).IsMinimalPrime p → IsProduct p →
              ∃ (l : Fin r) (L : IntermediateField K k), FiniteDimensional K L ∧
                Module.finrank K L ≤ B ∧ ∃ Q : MvPolynomial (Fin (d l)) k,
                  Q ≠ 0 ∧ Q.totalDegree ≤ B ∧ DefinedOver L Q ∧ rename (Sigma.mk l) Q ∈ p := by
  classical
  let N := Fintype.card (Variables d)
  let c : ℕ := ⌈ProductTheorem.compareConst N ε⌉₊
  refine ⟨N * c + 1, fun K _ D hD P _ hPK hdeg σ _ _ _ p hp₀ hp hp' hprod => ?_⟩
  obtain ⟨P, rfl⟩ := hPK
  have : p.IsPrime := hp.isPrime
  have hw (a : Variables d →₀ ℕ) :
      ProductTheorem.weight (fun i : Variables d => D i.1) a = ∑ l, (orderIn a l : ℝ) / D l := by
    simp only [ProductTheorem.weight, orderIn, Fintype.sum_sigma, Nat.cast_sum, Finset.sum_div]
  have hI (P : MvPolynomial (Variables d) k) (η : ℝ) : indexIdeal D P η = vanishingIdeal k
      {x | ProductTheorem.IndexGE (fun i : Variables d => D i.1) P x η} := by
    simp only [indexIdeal, HasIndex, ProductTheorem.IndexGE, hw]
  rw [hI] at hp hp'
  obtain ⟨l, g, hg0, hg⟩ := exists_block_mem_of_isProduct hp₀ hprod
  have hinj : Function.Injective (@Sigma.mk _ (fun l => Fin (d l)) l) := sigma_mk_injective
  have halg : Algebra.IsAlgebraic K k := Algebra.IsAlgebraic.tower_top (K := ℚ) K
  obtain ⟨Q, hQp, hQ0, hQs, hQdeg⟩ := ProductTheorem.exists_equation_of_common_component
    (F := K) (S := Set.range (Sigma.mk l)) (fun i : Variables d => D i.1) (fun i => hD i.1) hε hε₁ P
    (fun a ha i => (Finset.single_le_sum (f := fun j => a ⟨i.1, j⟩) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ i.2)).trans (hdeg a (by
        rwa [support_map_of_injective _ K.val.toRingHom.injective]) i.1)) σ p hp hp'.le hg
    (fun h => hg0 (rename_injective _ hinj (h.trans (map_zero _).symm)))
    (mem_supported.mpr (by
      intro i hi
      obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp (vars_rename _ _ hi)
      exact ⟨j, rfl⟩))
  obtain ⟨Q, rfl⟩ := exists_rename_eq_of_vars_subset_range Q (Sigma.mk l) hinj
    (mem_supported.mp hQs)
  have hdegQ : Q.totalDegree ≤ N * c := by
    refine Finset.sup_le fun a ha => ?_
    have h1 (j : Fin (d l)) : a j ≤ c := by
      refine (monomial_le_degreeOf j ha).trans ?_
      rw [← degreeOf_rename_of_injective hinj j]
      exact_mod_cast (hQdeg ⟨l, j⟩).trans (Nat.le_ceil _)
    have h2 : d l ≤ N := by
      simpa only [Fintype.card_fin] using Fintype.card_le_of_injective _ hinj
    rw [Finsupp.sum_fintype _ _ fun _ => rfl]
    calc ∑ j, a j ≤ ∑ _j : Fin (d l), c := Finset.sum_le_sum fun j _ => h1 j
      _ = d l * c := by simp
      _ ≤ N * c := Nat.mul_le_mul_right _ h2
  refine ⟨l, ⊥, inferInstance, ?_, MvPolynomial.map (algebraMap K k) Q, ?_, ?_, ?_, ?_⟩
  · rw [IntermediateField.finrank_bot]
    omega
  · intro h
    refine hQ0 ?_
    rw [(map_eq_zero_iff _ (map_injective _ (algebraMap K k).injective)).mp h, map_zero]
  · refine le_trans (Finset.sup_mono ?_) (hdegQ.trans (Nat.le_succ _))
    exact support_map_subset _ _
  · refine ⟨MvPolynomial.map (algebraMap K (⊥ : IntermediateField K k)) Q, ?_⟩
    rw [map_map]
    rfl
  · rw [← map_rename]
    exact hQp

/-- The bounded factor equation on a common component, §8 of *The Abelian Zilber–Pink
Conjecture* (24 September 2026, `08-cut.tex`, `prop:product-cut`, lines 301–320).
For two or more blocks take the maximum of the product threshold and the bound from
conjugate counting. For one block only the second bound is needed. -/
theorem exists_bounded_factor_equation (hr : 0 < r) (hd : ∀ l, 0 < d l)
    {ε : ℝ} (hε : 0 < ε) (hε₁ : ε ≤ 1) :
    ∃ B : ℕ, ∀ (K : IntermediateField ℚ k), FiniteDimensional ℚ K →
      ∀ (D : Fin r → ℕ), (∀ l, 0 < D l) → (∀ j l, j < l → B * D l ≤ D j) →
        ∀ P : MvPolynomial (Variables d) k, P ≠ 0 → DefinedOver K P → HasDegrees D P →
          ∀ σ : ℝ, 0 < σ → Irrational σ → Irrational (σ + ε) →
            ∀ p : Ideal (MvPolynomial (Variables d) k), p ≠ ⊥ →
              (indexIdeal D P σ).IsMinimalPrime p →
              (indexIdeal D P (σ + ε)).IsMinimalPrime p →
              ∃ (l : Fin r) (L : IntermediateField K k), FiniteDimensional K L ∧
                Module.finrank K L ≤ B ∧ ∃ Q : MvPolynomial (Fin (d l)) k,
                  Q ≠ 0 ∧ Q.totalDegree ≤ B ∧ DefinedOver L Q ∧ rename (Sigma.mk l) Q ∈ p := by
  obtain ⟨B, hB⟩ := exists_bounded_equation_of_isProduct (k := k) hr hd hε hε₁
  by_cases hm : 2 ≤ r
  · obtain ⟨A, hA⟩ := exists_product_threshold (k := k) hm hd hε hε₁
    refine ⟨max A B, ?_⟩
    intro K hK D hD hsep P hne hPK hdeg σ hσ hσ₁ hσ₂ p hp hp₁ hp₂
    have hprod := hA D hD (fun j l hjl =>
      (Nat.mul_le_mul_right _ (le_max_left A B)).trans (hsep j l hjl))
      P hne hdeg σ hσ hσ₁ hσ₂ p hp₁ hp₂
    obtain ⟨l, L, hfin, hLB, Q, hQ, hQB, hL, hQp⟩ :=
      hB K hK D hD P hne hPK hdeg σ hσ hσ₁ hσ₂ p hp hp₁ hp₂ hprod
    exact ⟨l, L, hfin, hLB.trans (le_max_right _ _), Q, hQ,
      hQB.trans (le_max_right _ _), hL, hQp⟩
  · have : r = 1 := by omega
    subst r
    exact ⟨B, fun K hK D hD _ P hne hPK hdeg σ hσ hσ₁ hσ₂ p hp hp₁ hp₂ =>
      hB K hK D hD P hne hPK hdeg σ hσ hσ₁ hσ₂ p hp hp₁ hp₂ (isProduct_one p)⟩

namespace ProjectedProducts

variable (T : ProjectedProducts k)

/-- Data of the norm before changing weights in §8, `eq:cut-multidegrees`. The multiplier
`u i = e i * t₀` is bounded. The local section `s` is written in the parameters from the
étale projections, so the Taylor expansion of the norm is a multiple of `s`. -/
def HasNormForms : Prop :=
  ∃ (u n : ℕ → ℕ) (b : ℕ → Fin T.r → ℕ) (U : ℕ),
    (∀ i, 0 < u i ∧ u i ≤ U) ∧ (∀ i, 0 < n i) ∧ (∀ i l, 0 < b i l) ∧
    (∀ j l, j < l → Tendsto (fun i => (b i l : ℝ) / b i j) atTop (𝓝 0)) ∧
    ∃ η : ℝ, 0 < η ∧ ∀ i, ∃ P : MvPolynomial (Variables T.d) k,
      P ≠ 0 ∧ DefinedOver (T.K i) P ∧ HasDegrees (fun l => u i * (n i * b i l ^ 2)) P ∧
      ∃ s : MvPowerSeries (Variables T.d) k, HasLocalIndex (fun l => n i * b i l ^ 2) s η ∧
        s ∣ (bind₁ (fun j => X j + C (T.point i j)) P : MvPowerSeries (Variables T.d) k)

/-- The contradiction of `prop:product-cut`, §8, `08-cut.tex`, lines 286–330. A common
component at two index levels gives an equation for one block. The two uniform bounds
let us rule this out even when the block, field and equation all vary. -/
theorem not_hasNormForms (h : T.AvoidsCuts) : ¬ T.HasNormForms := by
  rintro ⟨u, n, b, U, hu, hn, hb, hsep, η, hη, hP⟩
  have hU : (0 : ℝ) < U := Nat.cast_pos.mpr ((hu 0).1.trans_le (hu 0).2)
  obtain ⟨ε, hε, hε₁, hcomp⟩ :=
    exists_common_component (k := k) (div_pos hη hU) T.d
  obtain ⟨B, hB⟩ := exists_bounded_factor_equation (k := k) T.pos T.dim_pos hε hε₁
  obtain ⟨i, hi, hi'⟩ := ((eventually_separated_degrees u n b hb hsep B).and
    (T.avoids_projected_cuts h B B)).exists
  obtain ⟨P, hne, hK, hdeg, s, hs, hdvd⟩ := hP i
  have hind := hasIndex_of_local_dvd (hu i).1 (hu i).2 hη hs hdvd
  obtain ⟨σ, hσ, hσ₁, hσ₂, p, hpx, hp₁, hp₂⟩ := hcomp _ _ _ hind
  have hpos (l : Fin T.r) : 0 < u i * (n i * b i l ^ 2) :=
    Nat.mul_pos (hu i).1 (Nat.mul_pos (hn i) (pow_pos (hb i l) 2))
  have hp : p ≠ ⊥ := by
    have hmem := hp₁.le (mem_indexIdeal _ _ hσ)
    rintro rfl
    exact hne (Ideal.mem_bot.mp hmem)
  obtain ⟨l, L, hfin, hLB, Q, hQ, hQB, hL, hQp⟩ :=
    hB (T.K i) (T.finite i) _ hpos hi P hne hK hdeg σ hσ hσ₁ hσ₂ p hp hp₁ hp₂
  apply hQ
  refine hi' l L hfin hLB Q hQB hL ?_
  have hzero := (mem_vanishingIdeal_singleton_iff _ _).mp (hpx hQp)
  rw [aeval_rename] at hzero
  exact hzero

end ProjectedProducts

end LowIndex

end ProductCut

section Auxiliary

open MvPolynomial OAI.NumberTheory.Transcendence LowIndex

variable {k : Type} [Field k] {G : AbVar k} {σ : Type} {t : ℕ}

/-- Homogeneous coordinates of a tuple of points, one block of variables for each factor. -/
noncomputable def tupleCoords (ξ : σ → G.sch.left.Raw) (p : Fin t → G.Point k)
    (q : Fin t × σ) : k :=
  projCoords ξ (p q.1) q.2

/-- A form of multidegree `D` in the homogeneous coordinates of `t` factors. -/
def IsMultihomogeneous (D : Fin t → ℕ) (P : MvPolynomial (Fin t × σ) k) : Prop :=
  ∀ a ∈ P.support, ∀ l, ∑ᶠ j, a (l, j) = D l

variable [CharZero k]

/-- **Admissible auxiliary products**, §5 of *The Abelian Zilber–Pink Conjecture* (24 September
2026, `05-minimal.tex`, lines 104–115), with the equations of `prop:minimal-products` (2).

The description below is for sections `ξ` which generate a line bundle and embed `G` in
projective space, over an algebraically closed field `k`. These are hypotheses of the lemmas
which use the structure, not of the structure. Without them the fields make sense but need not
have this geometric meaning.

For each index `i` and factor `l`, `Z i l` is an irreducible closed subset of the parent `Y l`
through the marked point `y i l`. All factors with index `i` are defined over the number field
`K i`, which contains the fixed field `K₀` and has bounded degree. The forms `f i l a` over
`K i` have bounded number and degree and coefficient height `O(H i l)`. Their common zeros in
projective space are the points of `Z i l`. This bounds the geometric degree of `Z i l` and
shows that it is defined over `K i`, hence geometrically integral over `K i`. Their gradients at
`y i l` have the rank of the conormal space of a smooth point of a `d l`-dimensional variety.
Points of height `O(H i l)` are dense in `Z i l`. The dimensions do not depend on `i`. There is
no condition on the degree of the field of definition of `y i l`. -/
structure AuxiliaryProducts (ξ : σ → G.sch.left.Raw) (Y : Fin t → Set G.sch.left)
    (y : ℕ → Fin t → G.Point k) (H : ℕ → Fin t → ℝ) (K₀ : IntermediateField ℚ k) where
  Z : ℕ → Fin t → Set G.sch.left
  closed : ∀ i l, IsClosed (Z i l)
  irreducible : ∀ i l, IsIrreducible (Z i l)
  subset : ∀ i l, Z i l ⊆ Y l
  mem : ∀ i l, image (y i l) ∈ Z i l
  d : Fin t → ℕ
  dim : ∀ i l, topologicalKrullDim (Z i l) = d l
  K : ℕ → IntermediateField ℚ k
  base_le : ∀ i, K₀ ≤ K i
  finite : ∀ i, FiniteDimensional ℚ (K i)
  bounded : ∃ B : ℕ, ∀ i, Module.finrank ℚ (K i) ≤ B
  m : ℕ
  f : ℕ → (l : Fin t) → Fin m → MvPolynomial σ k
  definedOver : ∀ i l a, DefinedOver (K i) (f i l a)
  degree : ∃ D : ℕ, ∀ i l a, ∃ e ≤ D, (f i l a).IsHomogeneous e
  height : ∃ C : ℝ, ∀ i l a, Arith.projectiveHeight (fun α => coeff α (f i l a)) ≤ C * H i l
  locus : ∀ i l (v : σ → k), v ≠ 0 → ((∀ a, eval v (f i l a) = 0) ↔
    ∃ p : G.Point k, image p ∈ Z i l ∧ ∃ c : k, c ≠ 0 ∧ v = c • projCoords ξ p)
  smooth : ∀ i l, Module.finrank k (Submodule.span k (Set.range fun a j =>
    eval (projCoords ξ (y i l)) (pderiv j (f i l a)))) + d l + 1 = Nat.card σ
  dense : ∃ C : ℝ, ∀ i l,
    Z i l ⊆ closure (image '' {p : G.Point k | image p ∈ Z i l ∧ weilHeight ξ p ≤ C * H i l})

namespace AuxiliaryProducts

variable {ξ : σ → G.sch.left.Raw} {Y : Fin t → Set G.sch.left} {y : ℕ → Fin t → G.Point k}
  {H : ℕ → Fin t → ℝ} {K₀ : IntermediateField ℚ k}

/-- Restriction to a subsequence. -/
def comp (Q : AuxiliaryProducts ξ Y y H K₀) (v : ℕ → ℕ) :
    AuxiliaryProducts ξ Y (y ∘ v) (H ∘ v) K₀ where
  Z := Q.Z ∘ v
  closed i := Q.closed (v i)
  irreducible i := Q.irreducible (v i)
  subset i := Q.subset (v i)
  mem i := Q.mem (v i)
  d := Q.d
  dim i := Q.dim (v i)
  K := Q.K ∘ v
  base_le i := Q.base_le (v i)
  finite i := Q.finite (v i)
  bounded := Q.bounded.imp fun _ h i => h (v i)
  m := Q.m
  f := Q.f ∘ v
  definedOver i := Q.definedOver (v i)
  degree := Q.degree.imp fun _ h i => h (v i)
  height := Q.height.imp fun _ h i => h (v i)
  locus i := Q.locus (v i)
  smooth i := Q.smooth (v i)
  dense := Q.dense.imp fun _ h i => h (v i)

variable (Q : AuxiliaryProducts ξ Y y H K₀)

/-- The cut exclusion of §5, `prop:minimal-products` (1), `05-minimal.tex`, lines 136–140: a
form of bounded degree over an extension of `K i` of bounded degree which vanishes at a marked
point vanishes on the whole factor. -/
def AvoidsCuts : Prop :=
  ∀ D B : ℕ, ∀ᶠ i in atTop, ∀ (l : Fin t) (L : IntermediateField (Q.K i) k),
    FiniteDimensional (Q.K i) L → Module.finrank (Q.K i) L ≤ B →
    ∀ e ≤ D, ∀ P : MvPolynomial σ k, P.IsHomogeneous e → DefinedOver L P →
      eval (projCoords ξ (y i l)) P = 0 →
        ∀ p : G.Point k, image p ∈ Q.Z i l → eval (projCoords ξ p) P = 0

/-- The cut exclusion passes to subsequences. -/
theorem AvoidsCuts.comp {Q : AuxiliaryProducts ξ Y y H K₀} (h : Q.AvoidsCuts) {v : ℕ → ℕ}
    (hv : StrictMono v) : (Q.comp v).AvoidsCuts :=
  fun D B => hv.tendsto_atTop.eventually (h D B)

/-- A formal parametrization of the product `∏ l, Z i l` at the marked point, in homogeneous
coordinates and factor by factor, as used in §7 for `eq:weighted-index`. The coordinates of the
factor `l` are power series in the `d l` variables of block `l` which satisfy the equations of
`Z i l`. The last condition says that they are immersive into projective space.

When `ξ` embeds `G` in projective space, the fields `locus` and `smooth` make the marked point a
smooth point of `Z i l`. Then parametrizations exist, each one identifies the completed local
ring of the product at the marked point with the ring of power series, and a form which does not
vanish on the product does not vanish after substitution. These facts are not part of the
definition: they have to be proved where they are used. -/
structure IsParametrization (i : ℕ) (ψ : Fin t → σ → MvPowerSeries (Variables Q.d) k) :
    Prop where
  block : ∀ l j α, MvPowerSeries.coeff α (ψ l j) ≠ 0 → ∀ v ∈ α.support, v.1 = l
  center : ∀ l j, MvPowerSeries.constantCoeff (ψ l j) = projCoords ξ (y i l) j
  equations : ∀ l a, aeval (ψ l) (Q.f i l a) = 0
  immersive : ∀ l, LinearIndependent k fun o : Option (Fin (Q.d l)) =>
    o.elim (projCoords ξ (y i l)) fun v j =>
      MvPowerSeries.coeff (Finsupp.single ⟨l, v⟩ 1) (ψ l j)

/-- The normalization of `Z i = ∏ l, Z i l` has a nonzero section over `K i` of the external
product of the bundles `O(M l)`, whose index at the marked point for the weights `w` is at
least `η` (§7, `eq:weighted-index`; §8, `08-cut.tex`, lines 35–49).

The section is a quotient `A / N` of multihomogeneous forms over `K i` with difference of
multidegrees `M`. It is a section on the normalization exactly when it is integral over the
multihomogeneous coordinate ring of `Z i`: for positive `M`, the part of multidegree `M` of the
integral closure of this ring in its ring of fractions is the space of sections of the external
product on the normalization. Integrality is a monic equation whose coefficients are forms of
multidegrees `(e - j) M`. They are not required to be defined over `K i`.

The expansion of the section in formal parameters is the power series `g` with `A = g N`. At a
smooth marked point it exists and is unique, and its index does not depend on the parametrization
or on the representative `A / N` (§7, `07-index.tex`, lines 19–27). The condition is stated for
every parametrization and every such `g`, so it has content only where parametrizations exist;
see `IsParametrization`. -/
def HasSectionOfIndex (i : ℕ) (M w : Fin t → ℕ) (η : ℝ) : Prop :=
  ∃ (A N : MvPolynomial (Fin t × σ) k) (β : Fin t → ℕ),
    IsMultihomogeneous (β + M) A ∧ IsMultihomogeneous β N ∧
    DefinedOver (Q.K i) A ∧ DefinedOver (Q.K i) N ∧
    (∃ p : Fin t → G.Point k, (∀ l, image (p l) ∈ Q.Z i l) ∧ eval (tupleCoords ξ p) A ≠ 0) ∧
    (∃ p : Fin t → G.Point k, (∀ l, image (p l) ∈ Q.Z i l) ∧ eval (tupleCoords ξ p) N ≠ 0) ∧
    (∃ (e : ℕ) (c : Fin e → MvPolynomial (Fin t × σ) k),
      (∀ j : Fin e, IsMultihomogeneous (fun l => (e - (j : ℕ)) * M l) (c j)) ∧
      ∀ p : Fin t → G.Point k, (∀ l, image (p l) ∈ Q.Z i l) →
        eval (tupleCoords ξ p) (A ^ e + ∑ j : Fin e, c j * A ^ (j : ℕ) * N ^ (e - (j : ℕ))) = 0) ∧
    ∀ ψ, Q.IsParametrization i ψ → ∀ g : MvPowerSeries (Variables Q.d) k,
      aeval (fun q : Fin t × σ => ψ q.1 q.2) A = g * aeval (fun q => ψ q.1 q.2) N →
        HasLocalIndex w g η

/-- The sections entering the norm in §8 (`08-cut.tex`, lines 30–42). On `Z i` there is a
nonzero section over `K i` of the external product of the `O(t₀ n i (b i l)²)`, with index
bounded below by one positive constant for the weights `n i (b i l)²`. The successive ratios of
the scaling integers `b i l` tend to zero. -/
def HasPositiveIndex : Prop :=
  ∃ (t₀ : ℕ) (n : ℕ → ℕ) (b : ℕ → Fin t → ℕ),
    0 < t₀ ∧ (∀ i, 0 < n i) ∧ (∀ i l, 0 < b i l) ∧
    (∀ j l, j < l → Tendsto (fun i => (b i l : ℝ) / b i j) atTop (𝓝 0)) ∧
    ∃ η : ℝ, 0 < η ∧ ∀ i,
      Q.HasSectionOfIndex i (fun l => t₀ * (n i * b i l ^ 2)) (fun l => n i * b i l ^ 2) η

open FiniteProjection

/-- The factor equations in §5, `prop:minimal-products` (2), make the ideal of the
cone stable under the automorphisms fixing the given field of definition. -/
theorem isStable_cone (Q : AuxiliaryProducts ξ Y y H K₀) (i : ℕ) (l : Fin t) :
    MinimalProducts.IsStable (Q.K i) (vanishingIdeal k (cone ξ (Q.Z i l))) := by
  intro τ P hP
  rw [mem_vanishingIdeal_iff] at hP ⊢
  intro v hv
  have act (ρ : k ≃ₐ[Q.K i] k) (v : σ → k) (F : MvPolynomial σ k) :
      eval (fun j => ρ (v j)) (MvPolynomial.map (ρ : k →+* k) F) = ρ (eval v F) := by
    rw [eval_map]
    change _ = (ρ : k →+* k) (eval₂ (RingHom.id k) v F)
    rw [eval₂_comp_left, RingHom.comp_id]
    rfl
  have hmem : (fun j => τ.symm (v j)) ∈ cone ξ (Q.Z i l) := by
    by_cases hz : v = 0
    · exact ⟨_, Q.mem i l, 0, by simp [hz, Pi.zero_def]⟩
    have hu : (fun j => τ.symm (v j)) ≠ 0 := by
      intro h
      exact hz (funext fun j => τ.symm.injective ((congrFun h j).trans (map_zero τ.symm).symm))
    obtain ⟨p, hp, c, hc⟩ := hv
    have hc0 : c ≠ 0 := fun h => hz (by rw [hc, h, zero_smul])
    have hvf := (Q.locus i l v hz).mpr ⟨p, hp, c, hc0, hc⟩
    obtain ⟨p', hp', c', -, hc'⟩ := (Q.locus i l _ hu).mp (by
      intro a
      obtain ⟨F, hF⟩ := Q.definedOver i l a
      have hmap : MvPolynomial.map (τ.symm : k →+* k) (Q.f i l a) = Q.f i l a := by
        have hfix : (τ.symm : k →+* k).comp (Q.K i).val.toRingHom = (Q.K i).val.toRingHom :=
          RingHom.ext fun x => τ.symm.commutes x
        rw [← hF, map_map, hfix]
      rw [← hmap, act, hvf, map_zero])
    exact ⟨p', hp', c', hc'⟩
  have hz : eval (fun j => τ.symm (v j)) P = 0 := hP _ hmem
  have h := act τ (fun j => τ.symm (v j)) P
  rw [hz, map_zero] at h
  simp only [AlgEquiv.apply_symm_apply] at h
  exact h

/-- A nonzero multihomogeneous polynomial over the base field gives a section on
the normalization with denominator one. This is the polynomial case of the
integrality description of §8, `08-cut.tex`, lines 30–49. -/
theorem hasSectionOfIndex_of_form {Q : AuxiliaryProducts ξ Y y H K₀}
    {i : ℕ} {M w : Fin t → ℕ} {η : ℝ} {A : MvPolynomial (Fin t × σ) k}
    (hA : IsMultihomogeneous M A) (hdef : DefinedOver (Q.K i) A)
    (p : Fin t → G.Point k) (hp : ∀ l, image (p l) ∈ Q.Z i l)
    (hne : eval (tupleCoords ξ p) A ≠ 0)
    (hind : ∀ ψ, Q.IsParametrization i ψ →
      HasLocalIndex w (aeval (fun q : Fin t × σ => ψ q.1 q.2) A) η) :
    Q.HasSectionOfIndex i M w η := by
  classical
  refine ⟨A, 1, 0, by rwa [zero_add], ?_, hdef, ⟨1, map_one _⟩,
    ⟨p, hp, hne⟩, ⟨p, hp, by simp⟩, ⟨1, fun _ => -A, ?_, ?_⟩, ?_⟩
  · intro a ha l
    simp at ha
    subst a
    simp
  · intro j
    fin_cases j
    simpa [IsMultihomogeneous] using hA
  · intro p _
    simp
  · intro ψ hψ g hg
    rw [map_one, mul_one] at hg
    rw [← hg]
    exact hind ψ hψ

variable [IsAlgClosed k] [Algebra.IsAlgebraic ℚ k]

/-- A cut of degree `e` over `E` through the marked point produces an index-one
section with any weights, provided the multidegree in that block pays for the
product of the `[E : K i]` conjugates (§5, `prop:minimal-products` (1), and
§7, `eq:weighted-index`). The conjugates all stay outside the prime ideal of
the cone. This is why the resulting section is nonzero on the product. -/
theorem hasSectionOfIndex_of_cut [Fintype σ] {L : G.sch.left.Line} (hξ : L.Generates ξ)
    (Q : AuxiliaryProducts ξ Y y H K₀) {i : ℕ} (l : Fin t)
    {E : IntermediateField (Q.K i) k} (hE : FiniteDimensional (Q.K i) E)
    {e : ℕ} {P : MvPolynomial σ k} (hP : P.IsHomogeneous e) (hdef : DefinedOver E P)
    (hy : eval (projCoords ξ (y i l)) P = 0)
    (hne : ¬ ∀ p : G.Point k, image p ∈ Q.Z i l → eval (projCoords ξ p) P = 0)
    (M w : Fin t → ℕ) (hw : 0 < w l) (hM : Module.finrank (Q.K i) E * e * w l ≤ M l) :
    Q.HasSectionOfIndex i M w 1 := by
  classical
  have hp := isPrime_vanishingIdeal_cone hξ (Q.closed i l) (Q.irreducible i l)
  obtain ⟨T, hT, hdvd, hTne⟩ := MinimalProducts.exists_norm_cut hp (Q.isStable_cone i l)
    hP hdef (mt (mem_vanishingIdeal_cone_of_isHomogeneous hP).mp hne)
  rw [mem_vanishingIdeal_cone_of_isHomogeneous hT] at hTne
  push Not at hTne
  obtain ⟨p, hpZ, hpT⟩ := hTne
  let z := Function.update (y i) l p
  have hz : ∀ j, image (z j) ∈ Q.Z i j := by
    intro j
    by_cases hj : j = l
    · simpa [z, hj] using hpZ
    · simpa [z, hj] using Q.mem i j
  obtain ⟨A, hA, hAne, hAdvd⟩ := exists_padded_form (Q.K i).val.toRingHom
    (fun j => projCoords ξ (z j)) (fun j => projCoords_ne_zero hξ _) l T hT
    (by simpa [z] using hpT) M (w l) hM
  refine hasSectionOfIndex_of_form ?_ ⟨A, rfl⟩ z hz hAne ?_
  · simpa only [IsMultihomogeneous, IsMultiform, finsum_eq_sum_of_fintype] using hA
  intro ψ hψ
  refine hasLocalIndex_of_pow_dvd w l hw (ψ l) (hψ.block l) P
    (by simpa only [hψ.center] using hy) ?_
  have hdiv := (pow_dvd_pow_of_dvd (map_dvd (rename (Prod.mk l)) hdvd) (w l)).trans hAdvd
  have h := map_dvd (aeval (fun q : Fin t × σ => ψ q.1 q.2)) hdiv
  rw [map_pow, aeval_rename] at h
  exact h

/-- If the cut exclusion of §5 fails, pass to indices with a cut of bounded
degree over an extension of bounded degree. One multiplier works for all the
norm forms, with no restriction on the growth of the given weights. -/
theorem exists_sections_of_not_avoidsCuts [Fintype σ] {L : G.sch.left.Line}
    (hξ : L.Generates ξ) (Q : AuxiliaryProducts ξ Y y H K₀) (hcut : ¬ Q.AvoidsCuts)
    (b : ℕ → Fin t → ℕ) (hb : ∀ i l, 0 < b i l)
    (hsep : ∀ j l, j < l → Tendsto (fun i => (b i l : ℝ) / b i j) atTop (𝓝 0)) :
    ∃ v : ℕ → ℕ, StrictMono v ∧ (Q.comp v).HasPositiveIndex := by
  classical
  unfold AvoidsCuts at hcut
  simp only [not_forall, Filter.not_eventually] at hcut
  obtain ⟨D, B, hfr⟩ := hcut
  obtain ⟨v, hv, h⟩ := Filter.extraction_of_frequently_atTop hfr
  refine ⟨v, hv, B * D + 1, fun _ => 1, b, Nat.succ_pos _, fun _ => one_pos, hb,
    hsep, 1, one_pos, ?_⟩
  intro i
  obtain ⟨l, E, hE, hB, e, hD, P, hP, hdef, hy, p, hp, hn⟩ := h i
  exact (Q.comp v).hasSectionOfIndex_of_cut hξ (i := i) l (E := E) hE hP hdef hy
    (fun H => hn (H p hp))
    (fun j => (B * D + 1) * (1 * b i j ^ 2)) (fun j => 1 * b i j ^ 2)
    (mul_pos one_pos (pow_pos (hb i l) _)) (Nat.mul_le_mul_right _
      (Nat.le_succ_of_le (Nat.mul_le_mul hB hD)))

end AuxiliaryProducts

variable [IsAlgClosed k] [Algebra.IsAlgebraic ℚ k]

/-- **Minimal auxiliary products**, §5 of *The Abelian Zilber–Pink Conjecture* (24 September
2026), `prop:minimal-products` (`05-minimal.tex`, lines 97–226), with `lemma:height-kernel` and
`lemma:bounded-conormal`.

Fix a projective embedding of `G`, irreducible parents `Y l` and marked points `y i l` in them,
of height `O(H i l)` with `H i l ≥ 1`. On a subsequence there are admissible products through
the marked points which satisfy the cut exclusion (1). Choose them with minimal sum of dimensions
among all admissible choices on all subsequences: a violating hypersurface would give smaller
admissible products, by Bézout, the arithmetic Bézout inequality and the inequality of
successive minima (S. Zhang, *Positive line bundles on arithmetic varieties*, J. Amer. Math. Soc.
8 (1995), Theorem 1.10). The equations and the smoothness at the marked points are (2). Where the
heights are bounded, Northcott's theorem leaves finitely many factors, which gives (3) on a
further subsequence. The choice needs only the parents and the height bounds, not the forbidden
sequence. All fields of definition may be enlarged by a fixed number field `K₀`.

The minimum is taken in the class of the preprint: bounded degrees, fields of bounded degree and
dense sets of small points. The equations and the smoothness of the structure are obtained
afterwards, for the minimal choice. For the field `locus` one also uses that an irreducible
projective variety of degree `Δ` is the set of common zeros of the forms of degree at most `Δ`
which vanish on it. So the small bases of (2) in these degrees cut out `Z i l`, and zero forms pad
the lists to a common length. The bound on the heights of the marked points holds eventually; the
finitely many other indices are left out of the subsequence.

The proof is in `Phase2/MinimalProducts/`, in homogeneous coordinates. The bounded degrees are
replaced there by equations of bounded degree; Bézout, the arithmetic Bézout inequality, the
inequality of successive minima and `lemma:bounded-conormal` are replaced by monic relations of
bounded degree over finite linear projections. -/
theorem exists_auxiliaryProducts [Finite σ] {L : G.sch.left.Line} {ξ : σ → G.sch.left.Raw}
    (hξ : L.Generates ξ)
    (hi : AlgebraicGeometry.IsImmersion (CategoryTheory.Limits.prod.lift G.sch.hom hξ.hom))
    (Y : Fin t → Set G.sch.left) (hYc : ∀ l, IsClosed (Y l)) (hYi : ∀ l, IsIrreducible (Y l))
    (y : ℕ → Fin t → G.Point k) (hy : ∀ i l, image (y i l) ∈ Y l)
    (H : ℕ → Fin t → ℝ) (hH : ∀ i l, 1 ≤ H i l)
    (hheight : ∃ C : ℝ, ∀ᶠ i in atTop, ∀ l, weilHeight ξ (y i l) ≤ C * H i l)
    (K₀ : IntermediateField ℚ k) (hK₀ : FiniteDimensional ℚ K₀) :
    ∃ u : ℕ → ℕ, StrictMono u ∧ ∃ Q : AuxiliaryProducts ξ Y (y ∘ u) (H ∘ u) K₀,
      Q.AvoidsCuts ∧ ∀ l, (∀ i, H i l = 1) → ∀ i, Q.Z i l = Q.Z 0 l := by
  classical
  have := Fintype.ofFinite σ
  have := hK₀
  have : Infinite k := IsAlgClosed.instInfinite
  obtain ⟨Cy, hCy⟩ := hheight
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp hCy
  let u₀ : ℕ → ℕ := fun i => i + N₀
  have hu₀ : StrictMono u₀ := fun a b h => by simp [u₀, h]
  let y' : ℕ → Fin t → σ → k := fun i l => projCoords ξ (y (u₀ i) l)
  let p₀ : Fin t → Ideal (MvPolynomial σ k) := fun l =>
    vanishingIdeal k (FiniteProjection.cone ξ (Y l))
  have hp₀ (l : Fin t) : (p₀ l).IsPrime :=
    FiniteProjection.isPrime_vanishingIdeal_cone hξ (hYc l) (hYi l)
  have hh₀ (l : Fin t) : MinimalProducts.IsHom (p₀ l) := fun P hP n =>
    FiniteProjection.homogeneousComponent_mem (FiniteProjection.isCone_cone _) hP n
  have hyp (i : ℕ) (l : Fin t) : y' i l ∈ zeroLocus k (p₀ l) := fun P hP =>
    hP _ ⟨y (u₀ i) l, hy _ l, 1, (one_smul _ _).symm⟩
  have hy0 (i : ℕ) (l : Fin t) : y' i l ≠ 0 := FiniteProjection.projCoords_ne_zero hξ _
  obtain ⟨u₁, hu₁, A, hA, c, hc⟩ := MinimalProducts.exists_admissible_avoidsCuts y' (H ∘ u₀)
    (fun i l => hH _ l) hy0 ⟨Cy, fun i l => hN₀ (u₀ i) (Nat.le_add_left _ _) l⟩ K₀ p₀ hp₀ hh₀ hyp
  obtain ⟨N, m, f, hdef, ⟨D, hdeg⟩, ⟨C, hht⟩, hloc, hsm⟩ :=
    MinimalProducts.exists_equations (fun i l => hH _ l) (fun i l => hy0 (u₁ i) l) A hA c hc
  obtain ⟨B, hB⟩ := A.bounded
  -- the factors which are fixed by Northcott's theorem
  obtain ⟨v, hv, hvc⟩ := MinimalProducts.exists_subseq_const
    (fun i l => {w : σ → k | ∀ a, eval w (f (i + N) l a) = 0})
    (fun i l => H (u₀ (u₁ (i + N))) l = 1) fun l => by
      refine (MinimalProducts.finite_zeroLoci (σ := σ) (k := k) m D B C).subset ?_
      rintro _ ⟨i, hi, rfl⟩
      refine ⟨A.K (i + N), A.finite _, hB _, f (i + N) l, hdef _ l, hdeg _ l, fun a => ?_, rfl⟩
      have h1 : H (u₀ (u₁ (i + N))) l = 1 := hi
      have := hht (i + N) l a
      change _ ≤ C * H (u₀ (u₁ (i + N))) l at this
      rwa [h1, mul_one] at this
  let W : ℕ → ℕ := fun i => v i + N
  have hW : StrictMono W := fun a b h => by simp [W, hv h]
  have hne (j : ℕ) (l : Fin t) : ∃ w ∈ zeroLocus k (A.p j l), w ≠ 0 :=
    ⟨_, A.mem j l, hy0 (u₁ j) l⟩
  have hd (l : Fin t) : ∃ d : ℕ, ∀ j, (A.p j l).height + d + 1 = Fintype.card σ := by
    have := A.prime 0 l
    obtain ⟨d, hd⟩ := MinimalProducts.exists_height_add_one (A.hom 0 l) (hne 0 l)
    exact ⟨d, fun j => by rw [hc, ← hc 0 l, hd]⟩
  choose d hd using hd
  obtain ⟨Cs, hCs⟩ := A.small
  refine ⟨u₀ ∘ u₁ ∘ W, hu₀.comp (hu₁.comp hW),
    { Z := fun i l => MinimalProducts.zeroSet ξ (A.p (W i) l)
      closed := fun i l => MinimalProducts.isClosed_zeroSet _
      irreducible := fun i l => by
        have := A.prime (W i) l
        exact MinimalProducts.isIrreducible_zeroSet hξ hi (hYc l) (A.hom _ l) (A.le _ l)
          (hne _ l)
      subset := fun i l => MinimalProducts.zeroSet_subset hξ hi (hYc l) (A.hom _ l) (A.le _ l)
      mem := fun i l => (MinimalProducts.mem_zeroSet hξ (A.hom _ l) _).mpr (A.mem (W i) l)
      d := d
      dim := fun i l => by
        have := A.prime (W i) l
        exact MinimalProducts.topologicalKrullDim_zeroSet hξ hi (hYc l) (A.hom _ l) (A.le _ l)
          (hne _ l) (hd l _)
      K := fun i => A.K (W i)
      base_le := fun i => A.base_le _
      finite := fun i => A.finite _
      bounded := ⟨B, fun i => hB _⟩
      m := m
      f := fun i => f (W i)
      definedOver := fun i l a => hdef (W i) l a
      degree := ⟨D, fun i l a => hdeg (W i) l a⟩
      height := ⟨C, fun i l a => hht (W i) l a⟩
      locus := fun i l w hw0 => by
        rw [hloc]
        constructor
        · intro hw
          exact MinimalProducts.exists_mem_zeroSet hξ hi (hYc l) (A.hom _ l) (A.le _ l) hw hw0
        · rintro ⟨x, hx, c', -, rfl⟩
          exact (A.hom _ l).isCone _ ((MinimalProducts.mem_zeroSet hξ (A.hom _ l) x).mp hx) c'
      smooth := fun i l => by
        have h1 := hsm (W i) (Nat.le_add_left _ _) l
        have h2 := hd l (W i)
        rw [hc] at h2
        rw [Nat.card_eq_fintype_card]
        change Module.finrank k (Submodule.span k (Set.range fun a j =>
          eval (y' (u₁ (W i)) l) (pderiv j (f (W i) l a)))) + d l + 1 = _
        rw [h1]
        exact_mod_cast h2
      dense := ⟨Cs, fun i l => MinimalProducts.zeroSet_subset_closure hξ hi (hYc l) (A.hom _ l)
        (A.le _ l) (hCs (W i) l)⟩ }, ?_, ?_⟩
  · intro D' B'
    filter_upwards [(hA.comp hW) D' B'] with i hi l L hL hLB e he P hP hPdef hPy x hx
    exact (MinimalProducts.mem_zeroSet hξ (A.hom _ l) x).mp hx P (hi l L hL hLB e he P hP hPdef hPy)
  · intro l hl i
    have h1 := hvc l (fun i => hl _) i
    have h2 (j : ℕ) : A.p j l = vanishingIdeal k {w : σ → k | ∀ a, eval w (f j l a) = 0} := by
      have := A.prime j l
      have h3 : {w : σ → k | ∀ a, eval w (f j l a) = 0} = zeroLocus k (A.p j l) :=
        Set.ext fun w => hloc j l w
      rw [h3, IsPrime.vanishingIdeal_zeroLocus]
    change MinimalProducts.zeroSet ξ (A.p (v i + N) l) = MinimalProducts.zeroSet ξ (A.p (v 0 + N) l)
    rw [h2, h2]
    exact congrArg (fun S => MinimalProducts.zeroSet ξ (vanishingIdeal k S)) h1

/-- **Small sections for the scaled maps, in the case of cut exclusion.**
In §6 of *The Abelian Zilber–Pink Conjecture* (24 September 2026), take the integral
maps with entries `∑ a, c i a j • F a l j`. The hypotheses give the scales,
`eq:scaled-homomorphisms` and the height-norm version of `eq:small-marked-height`
(`06-arithmetic.tex`, lines 41–72). The projection exclusion must still give
the two tangent positivity statements for the subproducts. After fixing the
ambient field and extracting constant high cycle classes, use
`prop:arithmetic-positive` and `lemma:small-sections` for the nef pullbacks,
then `prop:index` of §7. The ample difference and descent to the normalization
in §8 (`08-cut.tex`, lines 20–49) give the asserted multidegrees with these
same column scales.

Choose `K₀` before the subsequence and products, containing a square root of
`-1` and fields of definition for the fixed ambient data, maps and symmetric
polarizations. The original embedding bundle need not be symmetric. Use height
comparison for the auxiliary polarizations and the original bundle in the ample
difference. The pullbacks need only be nef with positive top intersections on
the relevant products. At the smooth point, a change of factorwise parameters
and a unit change of frame preserve the weighted index (`07-index.tex`, lines
19–27). This is needed for all the parametrizations in `HasSectionOfIndex`.

Here we may assume cut exclusion because a violated cut supplies sections
directly. This needs further decomposition. -/
theorem exists_sections_for_scaled_products [Finite σ] [Algebra k ℂ] {L : G.sch.left.Line}
    {ξ : σ → G.sch.left.Raw} (hξ : L.Generates ξ)
    (hi : AlgebraicGeometry.IsImmersion (CategoryTheory.Limits.prod.lift G.sch.hom hξ.hom))
    {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (h : G.Point k →+ V) (hh : IsHeightNorm h)
    (Y : Fin t → Set G.sch.left) (hYc : ∀ l, IsClosed (Y l)) (hYi : ∀ l, IsIrreducible (Y l))
    (y : ℕ → Fin t → G.Point k) (hy : ∀ i l, image (y i l) ∈ Y l)
    (R : ℕ → Fin t → ℝ) (hR : ∀ i l, 1 ≤ R i l)
    (hbound : ∀ l, ∃ C : ℝ, ∀ᶠ i in atTop, ‖(R i l)⁻¹ • h (y i l)‖ ≤ C)
    (hsep : ∀ j l, j < l → Tendsto (fun i => R i j / R i l) atTop (𝓝 0))
    (l₀ : Fin t) (hfirst : ∀ l, l₀ ≤ l) (hR₀ : ∀ i, R i l₀ = 1)
    {m : ℕ} (F : Fin m → Fin t → Fin t → (G.Point k →+ G.Point k))
    (hF : ∀ a l j, Represented (F a l j)) (w : Fin m → ℝ)
    (hexcl : HighProjectionExcluded Y y F hF w)
    (M : ℕ → ℕ) (b : ℕ → Fin t → ℕ) (hM : ∀ i, 0 < M i) (hMlim : Tendsto M atTop atTop)
    (hb : ∀ i l, 0 < b i l) (hb₀ : ∀ i, b i l₀ = M i)
    (hg : ∀ l, Tendsto (fun i => b i l) atTop atTop)
    (ha : ∀ l, Tendsto (fun i => (b i l : ℝ) / (M i / R i l)) atTop (𝓝 1))
    (c : ℕ → Fin m → Fin t → ℤ)
    (hc : ∀ a j, Tendsto (fun i => (c i a j : ℝ) / b i j) atTop (𝓝 (w a)))
    (hsmall : ∀ l, Tendsto (fun i => (M i : ℝ)⁻¹ • h (∑ a, ∑ j, c i a j • F a l j (y i j)))
      atTop (𝓝 0)) :
    ∃ K₀ : IntermediateField ℚ k, FiniteDimensional ℚ K₀ ∧
      ∀ u : ℕ → ℕ, StrictMono u →
        ∀ Q : AuxiliaryProducts ξ Y (y ∘ u) ((fun i l => R i l ^ 2) ∘ u) K₀,
          Q.AvoidsCuts → (∀ i, Q.Z i l₀ = Q.Z 0 l₀) → 0 < Q.d l₀ →
            ∃ v : ℕ → ℕ, StrictMono v ∧ ∃ (t₀ : ℕ) (n : ℕ → ℕ) (η : ℝ),
              0 < t₀ ∧ (∀ i, 0 < n i) ∧ 0 < η ∧ ∀ i,
                (Q.comp v).HasSectionOfIndex i
                  (fun l => t₀ * (n i * b (u (v i)) l ^ 2))
                  (fun l => n i * b (u (v i)) l ^ 2) η := by
  sorry

/-- **Sections of positive index**, §6, §7 and the beginning of §8 of *The Abelian Zilber–Pink
Conjecture* (24 September 2026): `prop:arithmetic-positive` and `lemma:small-sections`
(`06-arithmetic.tex`), `prop:index` (`07-index.tex`), and the ample difference
`eq:cut-ample-difference` (`08-cut.tex`, lines 20–49).

The real matrix `Φ = ∑ a, w a • F a` of endomorphisms satisfies the projection exclusion of §3
and sends the normalized marked points to zero. The products `Q` are admissible, with a fixed
low factor of positive dimension and scale one. The projection exclusion gives the two tangent
positivity statements of `prop:tangent` (`03-tangent.tex`, lines 388–505) for subproducts of the
parents. Approximate `Φ diag (b i l)` by integral matrices `F_i`, with `b i l ~ M_i / R i l`.
Arithmetic positivity gives small sections of powers of `F_i^* L` on a resolution of `Q.Z i`
over `K i`. As the marked points have height `o(M_i²)` for `F_i^* L`, the smoothness and the
equations of `Q` give the sections a uniform positive index there. Multiply by sections of the
ample bundle `t₀ ∑ l, (b i l)² L_l - F_i^* L` which do not vanish at the marked points, and
descend to the normalization. The field `K₀` is one over which the fixed ambient data are
defined; it contains `√-1`.

The bundle `L` of the embedding need not be symmetric. The canonical heights and the arithmetic
positivity use symmetric very ample bundles chosen in the proof, whose heights and degrees are
comparable with those of `L`, and `t₀` is chosen so that the difference with the pullback of the
symmetric bundle on the product is ample. A further extraction makes the homology classes of the
high factors constant (`06-arithmetic.tex`, lines 41–44); this and the bounds which hold only
eventually are the reason for the subsequence `v`. The positive dimension of the low factor is
used in `06-arithmetic.tex`, lines 191–197.

The cut exclusion is not a hypothesis and is not used. If it fails for `Q`, the conclusion is
elementary: on a subsequence a form of bounded degree over an extension of `K i` of bounded
degree vanishes at a marked point and not on its factor, and the product of its conjugates over
`K i`, raised to suitable powers, is a section of index at least one. So the statement has its
full strength for the products which satisfy the cut exclusion.
This needs further decomposition. -/
theorem exists_sections_of_positive_index [Finite σ] [Algebra k ℂ] {L : G.sch.left.Line}
    {ξ : σ → G.sch.left.Raw} (hξ : L.Generates ξ)
    (hi : AlgebraicGeometry.IsImmersion (CategoryTheory.Limits.prod.lift G.sch.hom hξ.hom))
    {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (h : G.Point k →+ V) (hh : IsHeightNorm h)
    (Y : Fin t → Set G.sch.left) (hYc : ∀ l, IsClosed (Y l)) (hYi : ∀ l, IsIrreducible (Y l))
    (y : ℕ → Fin t → G.Point k) (hy : ∀ i l, image (y i l) ∈ Y l)
    (R : ℕ → Fin t → ℝ) (hR : ∀ i l, 1 ≤ R i l)
    (hbound : ∀ l, ∃ C : ℝ, ∀ᶠ i in atTop, ‖(R i l)⁻¹ • h (y i l)‖ ≤ C)
    (hsep : ∀ j l, j < l → Tendsto (fun i => R i j / R i l) atTop (𝓝 0))
    (l₀ : Fin t) (hfirst : ∀ l, l₀ ≤ l) (hR₀ : ∀ i, R i l₀ = 1)
    {m : ℕ} (F : Fin m → Fin t → Fin t → (G.Point k →+ G.Point k))
    (hF : ∀ a l j, Represented (F a l j)) (w : Fin m → ℝ)
    (hexcl : HighProjectionExcluded Y y F hF w)
    (hsmall : ∀ l, Tendsto (fun i => normalizedHighImage h F w (y i) (R i) l) atTop (𝓝 0)) :
    ∃ K₀ : IntermediateField ℚ k, FiniteDimensional ℚ K₀ ∧
      ∀ u : ℕ → ℕ, StrictMono u →
        ∀ Q : AuxiliaryProducts ξ Y (y ∘ u) ((fun i l => R i l ^ 2) ∘ u) K₀,
          (∀ i, Q.Z i l₀ = Q.Z 0 l₀) → 0 < Q.d l₀ →
            ∃ v : ℕ → ℕ, StrictMono v ∧ (Q.comp v).HasPositiveIndex := by
  classical
  obtain ⟨M, b, hM, hMlim, hb, hb₀, hg, ha, hbs⟩ := exists_index_scales R hR hsep l₀ hR₀
  obtain ⟨c, hc, hsmall'⟩ := exists_small_integral_approximation h hh y R hR hbound F hF w
    hsmall M b hM hb hg ha
  obtain ⟨K₀, hK₀, sections⟩ := exists_sections_for_scaled_products hξ hi h hh Y hYc hYi y hy
    R hR hbound hsep l₀ hfirst hR₀ F hF w hexcl M b hM hMlim hb hb₀ hg ha c hc hsmall'
  refine ⟨K₀, hK₀, ?_⟩
  intro u hu Q hfixed hd
  by_cases hcut : Q.AvoidsCuts
  · obtain ⟨v, hv, t₀, n, η, ht, hn, hη, hs⟩ := sections u hu Q hcut hfixed hd
    exact ⟨v, hv, t₀, n, b ∘ u ∘ v, ht, hn, fun i => hb (u (v i)),
      fun j l hjl => (hbs j l hjl).comp (hu.comp hv).tendsto_atTop, η, hη, hs⟩
  · let := Fintype.ofFinite σ
    exact Q.exists_sections_of_not_avoidsCuts hξ hcut b hb hbs

namespace AuxiliaryProducts

open FiniteProjection

variable {ξ : σ → G.sch.left.Raw} {Y : Fin t → Set G.sch.left} {y : ℕ → Fin t → G.Point k}
  {H : ℕ → Fin t → ℝ} {K₀ : IntermediateField ℚ k}

/-- The finite projection of one factor, §8 of *The Abelian Zilber–Pink Conjecture* (24
September 2026, `08-cut.tex`, lines 47–62). -/
theorem exists_isChart_factor [Fintype σ] {L : G.sch.left.Line} (hξ : L.Generates ξ)
    (hi : AlgebraicGeometry.IsImmersion (CategoryTheory.Limits.prod.lift G.sch.hom hξ.hom))
    (Q : AuxiliaryProducts ξ Y y H K₀) {D : ℕ}
    (hD : ∀ i l a, ∃ e ≤ D, (Q.f i l a).IsHomogeneous e) (i : ℕ) (l : Fin t) :
    ∃ (F : Fin (Q.d l + 1) → σ → Q.K i) (φ : σ → MvPowerSeries (Fin (Q.d l)) k),
      IsChart (cone ξ (Q.Z i l)) (projCoords ξ (y i l)) F φ
        (relationBound (Fintype.card σ) D (Q.d l)) := by
  have := Standard.isClosedImmersion_of_isImmersion G.sch.hom hξ.hom
  choose E hE using Q.definedOver i l
  have hEv (w : σ → k) (P : MvPolynomial σ (Q.K i)) :
      aeval w P = eval w (MvPolynomial.map (Q.K i).val.toRingHom P) :=
    (aeval_map_algebraMap k w P).symm
  have halg : Algebra.IsAlgebraic (Q.K i) k := Algebra.IsAlgebraic.tower_top (K := ℚ) _
  have hy : projCoords ξ (y i l) ∈ cone ξ (Q.Z i l) := ⟨_, Q.mem i l, 1, (one_smul _ _).symm⟩
  have hy0 : projCoords ξ (y i l) ≠ 0 := projCoords_ne_zero hξ _
  have hyf (a) : eval (projCoords ξ (y i l)) (Q.f i l a) = 0 :=
    (Q.locus i l _ hy0).mpr ⟨_, Q.mem i l, 1, one_ne_zero, (one_smul _ _).symm⟩ a
  have := isPrime_vanishingIdeal_cone hξ (Q.closed i l) (Q.irreducible i l)
  have h1 (a) : ∃ e ≤ D, (E a).IsHomogeneous e := by
    obtain ⟨e, he, h⟩ := hD i l a
    refine ⟨e, he, fun α hα => h (d := α) ?_⟩
    rw [← hE, coeff_map]
    exact (map_ne_zero_iff _ (Q.K i).val.toRingHom.injective).mpr hα
  have h2 (w : σ → k) : w ∈ cone ξ (Q.Z i l) ↔ ∀ a, aeval w (E a) = 0 := by
    simp only [hEv, hE]
    by_cases hw : w = 0
    · subst hw
      refine iff_of_true ⟨_, Q.mem i l, 0, (zero_smul _ _).symm⟩ fun a => ?_
      obtain ⟨e, -, h⟩ := hD i l a
      have h1 := aeval_smul_of_isHomogeneous h (0 : k) (projCoords ξ (y i l))
      rw [zero_smul] at h1
      exact h1.trans (mul_eq_zero_of_right _ (hyf a))
    · rw [Q.locus i l w hw]
      refine exists_congr fun p => and_congr_right fun _ => exists_congr fun c => ?_
      refine ⟨fun h => ⟨?_, h⟩, fun h => h.2⟩
      rintro rfl
      exact hw (h.trans (zero_smul _ _))
  have h3 : (fun a j => aeval (projCoords ξ (y i l)) (pderiv j (E a))) =
      fun a j => eval (projCoords ξ (y i l)) (pderiv j (Q.f i l a)) := by
    funext a j
    rw [hEv, ← pderiv_map, hE]
  have h4 : Module.finrank k (Submodule.span k (Set.range fun a j =>
      aeval (projCoords ξ (y i l)) (pderiv j (E a)))) + (Q.d l + 1) = Fintype.card σ := by
    rw [h3, ← add_assoc, Q.smooth i l, Nat.card_eq_fintype_card]
  exact exists_chart h1 h2 hy hy0 h4 (height_cone_add_le hξ (Q.closed i l) (Q.dim i l).ge)

/-- The finite projections of all factors, with a uniform bound for their degrees. -/
theorem exists_isChart [Fintype σ] {L : G.sch.left.Line} (hξ : L.Generates ξ)
    (hi : AlgebraicGeometry.IsImmersion (CategoryTheory.Limits.prod.lift G.sch.hom hξ.hom))
    (Q : AuxiliaryProducts ξ Y y H K₀) :
    ∃ U : ℕ, 0 < U ∧ ∀ i, ∃ (F : (l : Fin t) → Fin (Q.d l + 1) → σ → Q.K i)
      (φ : (l : Fin t) → σ → MvPowerSeries (Fin (Q.d l)) k), ∀ l,
        IsChart (cone ξ (Q.Z i l)) (projCoords ξ (y i l)) (F l) (φ l) U := by
  obtain ⟨D, hD⟩ := Q.degree
  refine ⟨∑ l, relationBound (Fintype.card σ) D (Q.d l) + 1, Nat.succ_pos _, fun i => ?_⟩
  choose F φ hC using Q.exists_isChart_factor hξ hi hD i
  refine ⟨F, φ, fun l => (hC l).mono ?_⟩
  exact (Finset.single_le_sum (f := fun l => relationBound (Fintype.card σ) D (Q.d l))
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ l)).trans (Nat.le_succ _)

section Section

variable [Fintype σ] {Q : AuxiliaryProducts ξ Y y H K₀} {i : ℕ} {U : ℕ}
  {F : (l : Fin t) → Fin (Q.d l + 1) → σ → Q.K i}
  {φ : (l : Fin t) → σ → MvPowerSeries (Fin (Q.d l)) k}

omit [CharZero k] [IsAlgClosed k] [Algebra.IsAlgebraic ℚ k] in
/-- The two formulations of multihomogeneity agree for finitely many variables. -/
theorem isMultiform_iff {D : Fin t → ℕ} {P : MvPolynomial (Fin t × σ) k} :
    IsMultihomogeneous D P ↔ IsMultiform D P := by
  simp only [IsMultihomogeneous, IsMultiform, finsum_eq_sum_of_fintype]

omit [IsAlgClosed k] [Algebra.IsAlgebraic ℚ k] in
/-- The formal parameters of the finite projections give a parametrization at the marked point. -/
theorem isParametrization_of_isChart {L : G.sch.left.Line} (hξ : L.Generates ξ)
    (hC : ∀ l, IsChart (cone ξ (Q.Z i l)) (projCoords ξ (y i l)) (F l) (φ l) U) :
    Q.IsParametrization i fun l j =>
      MvPowerSeries.C (aeval (projCoords ξ (y i l)) (form (k := k) (F l 0))) *
        blockSeries φ (l, j) where
  block l j α hα v hv := by
    rw [MvPowerSeries.coeff_C_mul] at hα
    by_contra h
    refine Finsupp.mem_support_iff.mp hv ?_
    exact blockSeries_mem (φ := φ) (q := (l, j)) (m := v.1) (Ne.symm h) α
      (right_ne_zero_of_mul hα) v.2
  center l j := by
    rw [map_mul, MvPowerSeries.constantCoeff_C, blockSeries, MvPowerSeries.constantCoeff_rename,
      (hC l).center, mul_inv_cancel_left₀ (hC l).ne_zero]
  equations l a := by
    obtain ⟨D, hD⟩ := Q.degree
    obtain ⟨e, -, h⟩ := hD i l a
    have h1 : aeval (fun j => blockSeries φ (l, j)) (Q.f i l a) = 0 := by
      have h2 : Q.f i l a ∈ vanishingIdeal k (cone ξ (Q.Z i l)) :=
        (mem_vanishingIdeal_cone_of_isHomogeneous h).mpr fun p hp =>
          (Q.locus i l _ (projCoords_ne_zero hξ p)).mpr
            ⟨p, hp, 1, one_ne_zero, (one_smul _ _).symm⟩ a
      have h3 := congrArg (MvPowerSeries.rename (blockEmb Q.d l)) ((hC l).vanish _ h2)
      rw [map_zero, ← AlgHom.comp_apply, comp_aeval] at h3
      exact h3
    exact (aeval_smul_of_isHomogeneous h _ _).trans (mul_eq_zero_of_right _ h1)
  immersive l := by
    convert (hC l).linearIndependent using 1
    funext o
    cases o with
    | none => rfl
    | some v =>
      funext j
      simp only [Option.elim_some, MvPowerSeries.coeff_C_mul]
      congr 1
      have h1 : Finsupp.single (⟨l, v⟩ : Variables Q.d) 1 =
          (Finsupp.single v 1).embDomain (blockEmb Q.d l) := by
        rw [Finsupp.embDomain_single]
        rfl
      rw [h1]
      exact MvPowerSeries.coeff_embDomain_rename _ _ _

omit [IsAlgClosed k] in
/-- The local form of the norm, §8, `08-cut.tex`, lines 63–104: a section over `K i` of the
external product of the `O(M l)` has an expansion `h` of the given index which divides the
expansion of a nonzero polynomial over `K i` in the coordinates of the projections. Its block
degree bounds use the constant coefficient of the minimal polynomial and the uniform multiplier
`U ^ (t * Fintype.card σ)`, in place of the norm and the product of degrees in
`eq:cut-multidegrees`; divisibility gives `eq:cut-polynomial-index`. -/
theorem HasSectionOfIndex.exists_norm {L : G.sch.left.Line} (hξ : L.Generates ξ)
    {M w : Fin t → ℕ} {η : ℝ}
    (hs : Q.HasSectionOfIndex i M w η)
    (hC : ∀ l, IsChart (cone ξ (Q.Z i l)) (projCoords ξ (y i l)) (F l) (φ l) U) :
    ∃ h : MvPowerSeries (Variables Q.d) k, HasLocalIndex w h η ∧
      ∃ P : MvPolynomial (Variables Q.d) (Q.K i), P ≠ 0 ∧
        (∀ a ∈ P.support, ∀ l, orderIn a l ≤ U ^ (t * Fintype.card σ) * M l) ∧
        h ∣ aeval (fun a => MvPowerSeries.C (center (fun l => projCoords ξ (y i l)) F a) +
          MvPowerSeries.X a) (MvPolynomial.map (algebraMap (Q.K i) k) P) := by
  obtain ⟨_, _, β, hA, hN, ⟨A, rfl⟩, ⟨N, rfl⟩, ⟨p₁, hp₁, hA0⟩, ⟨p₂, hp₂, hN0⟩, ⟨e, c, hc, hint⟩,
    hind⟩ := hs
  replace hA : IsMultiform (β + M) (MvPolynomial.map (algebraMap (Q.K i) k) A) :=
    isMultiform_iff.mp hA
  replace hN : IsMultiform β (MvPolynomial.map (algebraMap (Q.K i) k) N) := isMultiform_iff.mp hN
  replace hc (j : Fin e) : IsMultiform (fun l => (e - (j : ℕ)) * M l) (c j) :=
    isMultiform_iff.mp (hc j)
  have halg : Algebra.IsAlgebraic (Q.K i) k := Algebra.IsAlgebraic.tower_top (K := ℚ) _
  have hmem {l : Fin t} {p : G.Point k} (hp : image p ∈ Q.Z i l) :
      projCoords ξ p ∈ cone ξ (Q.Z i l) := ⟨p, hp, 1, (one_smul _ _).symm⟩
  have hEv (x : Fin t × σ → k) (P : MvPolynomial (Fin t × σ) (Q.K i)) :
      aeval x P = eval x (MvPolynomial.map (Q.K i).val.toRingHom P) :=
    (aeval_map_algebraMap k x P).symm
  obtain ⟨h, hh, P, hP0, hPd, hPh⟩ := FiniteProjection.exists_norm hC (fun l => isCone_cone _)
    (fun l => ⟨_, hmem (Q.mem i l)⟩) (A := A) (N := N) (β := β) (M := M) hA hN
    (w₁ := fun l => projCoords ξ (p₁ l)) (w₂ := fun l => projCoords ξ (p₂ l))
    (fun l => hmem (hp₁ l)) (fun l => hmem (hp₂ l)) (by rw [hEv]; exact hA0)
    (by rw [hEv]; exact hN0) hc fun w hw => by
      choose p hp a ha using hw
      have h1 : aeval (tupleCoords ξ p) (MvPolynomial.map (algebraMap (Q.K i) k) A ^ e +
        ∑ j : Fin e, c j * MvPolynomial.map (algebraMap (Q.K i) k) A ^ (j : ℕ) *
          MvPolynomial.map (algebraMap (Q.K i) k) N ^ (e - (j : ℕ))) = 0 := hint p hp
      have h2 : (fun q : Fin t × σ => w q.1 q.2) = fun q => a q.1 * tupleCoords ξ p q := by
        funext q
        rw [ha]
        rfl
      simp only [map_add, map_pow, map_sum, map_mul] at h1
      simp only [map_add, map_pow, map_sum, map_mul, h2]
      rw [hA.aeval_mul a, hN.aeval_mul a]
      simp only [fun j => (hc j).aeval_mul a (tupleCoords ξ p)]
      have h3 : ∏ l, a l ^ (β + M) l = (∏ l, a l ^ β l) * ∏ l, a l ^ M l := by
        simp only [Pi.add_apply, pow_add, Finset.prod_mul_distrib]
      have h4 (j : Fin e) : ∏ l, a l ^ ((e - (j : ℕ)) * M l) =
          (∏ l, a l ^ M l) ^ (e - (j : ℕ)) := by
        simp only [← Finset.prod_pow, ← pow_mul, mul_comm]
      simp only [h3, h4]
      refine Eq.trans ?_ (mul_eq_zero_of_right
        (((∏ l, a l ^ β l) * ∏ l, a l ^ M l) ^ e) h1)
      rw [mul_add, Finset.mul_sum, ← mul_pow]
      congr 1
      refine Finset.sum_congr rfl fun j _ => ?_
      have h5 (x : k) : x ^ e = x ^ (j : ℕ) * x ^ (e - (j : ℕ)) := by
        rw [← pow_add, Nat.add_sub_cancel' j.2.le]
      rw [h5]
      ring
  refine ⟨h, ?_, P, hP0, hPd, hPh⟩
  let b (l : Fin t) : k := aeval (projCoords ξ (y i l)) (form (k := k) (F l 0))
  have hb : ∏ l, b l ^ M l ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun l _ => pow_ne_zero _ (hC l).ne_zero
  have h1 := hind _ (isParametrization_of_isChart hξ hC)
    (MvPowerSeries.C (∏ l, b l ^ M l) * h) ?_
  · intro a ha
    refine h1 a ?_
    rw [MvPowerSeries.coeff_C_mul]
    exact mul_ne_zero hb ha
  · refine (hA.aeval_mul (fun l => MvPowerSeries.C (b l)) (blockSeries φ)).trans ?_
    refine Eq.trans ?_ (congrArg _
      (hN.aeval_mul (fun l => MvPowerSeries.C (b l)) (blockSeries φ)).symm)
    rw [hh]
    simp only [Pi.add_apply, pow_add, Finset.prod_mul_distrib, map_prod, map_pow]
    ring

end Section

/-- The projected products of the positive-dimensional factors, listed by `e`, using affine target
charts and the projected marked points. This is the omission of zero-dimensional factors after
`eq:cut-polynomial-index` in §8 (`08-cut.tex`, lines 88–104). -/
noncomputable def projected [Fintype σ] (Q : AuxiliaryProducts ξ Y y H K₀)
    (F : (i : ℕ) → (l : Fin t) → Fin (Q.d l + 1) → σ → Q.K i) {r : ℕ} (hr : 0 < r)
    (e : Fin r → Fin t) (he : ∀ m, 0 < Q.d (e m)) : ProjectedProducts k where
  r := r
  pos := hr
  d m := Q.d (e m)
  dim_pos := he
  N m := Q.d (e m)
  coord _ := id
  K := Q.K
  finite := Q.finite
  Z _ _ := Set.univ
  y i m j := center (fun l => projCoords ξ (y i l)) (F i) ⟨e m, j⟩
  mem _ _ := trivial
  onto _ _ x := ⟨x, trivial, rfl⟩

omit [IsAlgClosed k] [Algebra.IsAlgebraic ℚ k] in
/-- Homogenization preserves the cut exclusion, §8, `08-cut.tex`, lines 47–62: a polynomial of
bounded degree in the coordinates of a projection which vanishes at the projected point is zero. -/
theorem AvoidsCuts.eq_zero [Fintype σ] {Q : AuxiliaryProducts ξ Y y H K₀} (hcut : Q.AvoidsCuts)
    {F : (i : ℕ) → (l : Fin t) → Fin (Q.d l + 1) → σ → Q.K i}
    {φ : ℕ → (l : Fin t) → σ → MvPowerSeries (Fin (Q.d l)) k} {U : ℕ}
    (hC : ∀ i l, IsChart (cone ξ (Q.Z i l)) (projCoords ξ (y i l)) (F i l) (φ i l) U) (D B : ℕ) :
    ∀ᶠ i in atTop, ∀ (l : Fin t) (E : IntermediateField (Q.K i) k),
      FiniteDimensional (Q.K i) E → Module.finrank (Q.K i) E ≤ B →
      ∀ P : MvPolynomial (Fin (Q.d l)) k, P.totalDegree ≤ D → DefinedOver E P →
        eval (fun j => center (fun l => projCoords ξ (y i l)) (F i) ⟨l, j⟩) P = 0 → P = 0 := by
  filter_upwards [hcut D B] with i h
  intro l E hfin hB P hP hPE hz
  obtain ⟨P₀, rfl⟩ := hPE
  set P := MvPolynomial.map E.val.toRingHom P₀
  have hform (j) : MvPolynomial.map E.val.toRingHom (lin (algebraMap (Q.K i) E ∘ F i l j)) =
      form (k := k) (F i l j) := by
    simp only [lin, form, map_sum, map_mul, map_C, map_X]
    rfl
  let P' := homogenize (form (k := k) (F i l 0)) (fun j : Fin (Q.d l) => form (F i l j.succ)) D P
  have hP' : P'.IsHomogeneous D :=
    isHomogeneous_homogenize (isHomogeneous_lin _) (fun _ => isHomogeneous_lin _) hP
  have h1 : DefinedOver E P' := by
    refine ⟨homogenize (lin (algebraMap (Q.K i) E ∘ F i l 0))
      (fun j : Fin (Q.d l) => lin (algebraMap (Q.K i) E ∘ F i l j.succ)) D P₀, ?_⟩
    rw [map_homogenize E.val.toRingHom.injective]
    simp only [hform]
    rfl
  have h2 : eval (projCoords ξ (y i l)) P' = 0 := by
    refine (aeval_homogenize hP (projCoords ξ (y i l))
      (x := fun j => center (fun l => projCoords ξ (y i l)) (F i) ⟨l, j⟩) rfl fun j => ?_).trans
      (mul_eq_zero_of_right _ hz)
    exact (mul_inv_cancel_left₀ (hC i l).ne_zero _).symm
  exact (hC i l).eq_zero_of_homogenize hP
    ((mem_vanishingIdeal_cone_of_isHomogeneous hP').mpr (h l E hfin hB D le_rfl P' hP' h1 h2))

omit [IsAlgClosed k] [Algebra.IsAlgebraic ℚ k] in
/-- The projected products satisfy the cut exclusion: homogenizing a relation at a projected
marked point yields a cut on its original factor. This is the cut exclusion for the general finite
projections of §8 (`08-cut.tex`, lines 50–62). -/
theorem AvoidsCuts.projected [Fintype σ] {Q : AuxiliaryProducts ξ Y y H K₀} (hcut : Q.AvoidsCuts)
    {F : (i : ℕ) → (l : Fin t) → Fin (Q.d l + 1) → σ → Q.K i}
    {φ : ℕ → (l : Fin t) → σ → MvPowerSeries (Fin (Q.d l)) k} {U : ℕ}
    (hC : ∀ i l, IsChart (cone ξ (Q.Z i l)) (projCoords ξ (y i l)) (F i l) (φ i l) U)
    {r : ℕ} (hr : 0 < r) (e : Fin r → Fin t) (he : ∀ m, 0 < Q.d (e m)) :
    (Q.projected F hr e he).AvoidsCuts := fun D B =>
  (hcut.eq_zero hC D B).mono fun _ h m E hfin hB P hP hPE hz z _ =>
    (congrArg (eval z) (h (e m) E hfin hB P hP hPE hz)).trans (map_zero _)

omit [IsAlgClosed k] in
/-- The projected products have nonzero polynomials of bounded block degrees and positive index,
as in §8 (`08-cut.tex`, lines 63–104, `eq:cut-multidegrees` and `eq:cut-polynomial-index`). The
constant coefficient of the minimal polynomial replaces the norm, with uniform multiplier
`U ^ (t * Fintype.card σ) * t₀` in place of the product of projection degrees times `t₀`. -/
theorem HasPositiveIndex.projected [Fintype σ] {Q : AuxiliaryProducts ξ Y y H K₀}
    (hindex : Q.HasPositiveIndex) {L : G.sch.left.Line} (hξ : L.Generates ξ)
    {F : (i : ℕ) → (l : Fin t) → Fin (Q.d l + 1) → σ → Q.K i}
    {φ : ℕ → (l : Fin t) → σ → MvPowerSeries (Fin (Q.d l)) k} {U : ℕ} (hU : 0 < U)
    (hC : ∀ i l, IsChart (cone ξ (Q.Z i l)) (projCoords ξ (y i l)) (F i l) (φ i l) U)
    {r : ℕ} (hr : 0 < r) (e : Fin r ↪o Fin t) (he : ∀ m, 0 < Q.d (e m))
    (he' : ∀ l, 0 < Q.d l → l ∈ Set.range e) : (Q.projected F hr e he).HasNormForms := by
  classical
  obtain ⟨t₀, n, b, ht₀, hn, hb, hsep, η, hη, hs⟩ := hindex
  refine ⟨fun _ => U ^ (t * Fintype.card σ) * t₀, n, fun i m => b i (e m),
    U ^ (t * Fintype.card σ) * t₀, fun _ => ⟨Nat.mul_pos (pow_pos hU _) ht₀, le_rfl⟩, hn,
    fun i m => hb i (e m), fun j l hjl => hsep _ _ (e.strictMono hjl), η, hη, fun i => ?_⟩
  obtain ⟨h, hh, P, hP0, hPd, hPh⟩ := (hs i).exists_norm hξ (hC i)
  -- the variables of the blocks of positive dimension are all variables
  let g₀ : Variables (Q.projected F hr e he).d → Variables Q.d := fun a => ⟨e a.1, a.2⟩
  have hg₀ : Function.Bijective g₀ := by
    refine ⟨?_, ?_⟩
    · rintro ⟨m, j⟩ ⟨m', j'⟩ h
      obtain rfl : m = m' := e.injective (congrArg (fun a : Variables Q.d => a.1) h)
      exact congrArg (Sigma.mk m) (eq_of_heq (Sigma.mk.inj h).2)
    · rintro ⟨l, j⟩
      obtain ⟨m, rfl⟩ := he' l j.pos
      exact ⟨⟨m, j⟩, rfl⟩
  let g : Variables (Q.projected F hr e he).d ≃ Variables Q.d := Equiv.ofBijective g₀ hg₀
  have hord (a : Variables (Q.projected F hr e he).d →₀ ℕ) (m) :
      orderIn (a.embDomain g.toEmbedding) (e m) = orderIn a m :=
    Finset.sum_congr rfl fun j _ => Finsupp.embDomain_apply_self g.toEmbedding a ⟨m, j⟩
  obtain ⟨P, rfl⟩ : ∃ P', rename g P' = P := ⟨rename g.symm P, by simp [rename_rename]⟩
  refine ⟨MvPolynomial.map (algebraMap (Q.K i) k) P, ?_, ⟨P, rfl⟩, fun a ha m => ?_,
    MvPowerSeries.killCompl g.toEmbedding h, fun a ha => ?_, ?_⟩
  · rw [Ne, map_eq_zero_iff _ (map_injective _ (algebraMap (Q.K i) k).injective)]
    rintro rfl
    exact hP0 (map_zero _)
  · have h1 := hPd (a.embDomain g.toEmbedding) ?_ (e m)
    · refine (hord a m).ge.trans (h1.trans (le_of_eq ?_))
      change _ = U ^ (t * Fintype.card σ) * t₀ * (n i * b i (e m) ^ 2)
      ring
    · rw [Finsupp.embDomain_eq_mapDomain, mem_support_iff]
      exact (coeff_rename_mapDomain g g.injective P a).trans_ne
        (mem_support_iff.mp (support_map_subset _ _ ha))
  · rw [MvPowerSeries.coeff_killCompl] at ha
    refine (hh _ ha).trans (le_of_eq ?_)
    refine (Fintype.sum_of_injective e e.injective _ _ (fun l hl => ?_) fun m => ?_).symm
    · have : IsEmpty (Fin (Q.d l)) := by
        rw [Nat.eq_zero_of_not_pos fun h => hl (he' l h)]
        infer_instance
      simp [orderIn]
    · rw [hord]
  · have h1 := map_dvd (MvPowerSeries.killCompl g.toEmbedding) hPh
    have h2 := coe_bind₁_X_add_C (fun j => (Q.projected F hr e he).point i j)
      (MvPolynomial.map (algebraMap (Q.K i) k) P)
    refine h1.trans (dvd_of_eq (Eq.trans ?_ h2.symm))
    rw [map_rename, aeval_rename, ← AlgHom.comp_apply, comp_aeval]
    congr 2
    funext j
    refine (map_add _ _ _).trans ?_
    rw [MvPowerSeries.killCompl_C]
    exact congrArg (MvPowerSeries.C _ + ·) (MvPowerSeries.killCompl_X (e := g.toEmbedding) j)

end AuxiliaryProducts

/-- **Finite projections and the norm**, §8 of *The Abelian Zilber–Pink Conjecture* (24
September 2026, `08-cut.tex`, lines 44–104, `eq:cut-multidegrees` and
`eq:cut-polynomial-index`).

For each factor of positive dimension choose a general linear projection of `Q.Z i l` to
`ℙ^(d l)` over `K i`, finite and étale at the marked point. Extend its forms to a basis of the
linear forms over `K i`, and use the chart where the first form is not zero. A polynomial over an
extension of `K i` in this chart homogenizes to a form over the same field, so the cut exclusion
is preserved. The factors of dimension zero are points over `K i` and are omitted. The norm of
the section along the product of these maps has multidegrees `e_i t₀ n i (b i l)²`, where `e_i`
is the product of the degrees of the factors and is bounded. It is divisible by the section in
the completed local ring at the marked point. This is a general statement on admissible
products.

In the proof the constant coefficient of the minimal polynomial of the section over the coordinates
of the projections takes the place of the norm. Its multidegrees have the same uniform bound
`U t₀ n i (b i l)²`, and the section divides it too (`HasSectionOfIndex.exists_norm`). The charts
of the projections are used as projected products, so only the projected points are needed
(`projected`). -/
theorem AuxiliaryProducts.exists_projectedProducts [Finite σ] {L : G.sch.left.Line}
    {ξ : σ → G.sch.left.Raw} (hξ : L.Generates ξ)
    (hi : AlgebraicGeometry.IsImmersion (CategoryTheory.Limits.prod.lift G.sch.hom hξ.hom))
    {Y : Fin t → Set G.sch.left} {y : ℕ → Fin t → G.Point k} {H : ℕ → Fin t → ℝ}
    {K₀ : IntermediateField ℚ k} (Q : AuxiliaryProducts ξ Y y H K₀)
    (hcut : Q.AvoidsCuts) (hd : ∃ l, 0 < Q.d l) (hindex : Q.HasPositiveIndex) :
    ∃ T : ProjectedProducts k, T.AvoidsCuts ∧ T.HasNormForms := by
  have := Fintype.ofFinite σ
  obtain ⟨U, hU, hC⟩ := Q.exists_isChart hξ hi
  choose F φ hC using hC
  let S : Finset (Fin t) := Finset.univ.filter fun l => 0 < Q.d l
  have hS : 0 < S.card := by
    obtain ⟨l, hl⟩ := hd
    exact Finset.card_pos.mpr ⟨l, by simpa [S] using hl⟩
  let e : Fin S.card ↪o Fin t := S.orderEmbOfFin rfl
  have he (m) : 0 < Q.d (e m) := (Finset.mem_filter.mp (S.orderEmbOfFin_mem rfl m)).2
  have he' (l) (hl : 0 < Q.d l) : l ∈ Set.range e := by
    rw [Finset.range_orderEmbOfFin]
    simpa [S] using hl
  exact ⟨Q.projected F hS e he, hcut.projected hC hS e he, hindex.projected hξ hU hC hS e he he'⟩

end Auxiliary

section Low

variable {k : Type} [Field k] [CharZero k] [IsAlgClosed k] [Algebra.IsAlgebraic ℚ k]

/-- Construction up to the norm in §8 of *The Abelian Zilber–Pink Conjecture* (24
September 2026), from the low-factor hypotheses of `thm:sequence` on one ambient variety.

Pass from the complementary idempotent to the orthogonal projector by §2,
`lemma:real-calculus`. Choose a counterexample of minimal ambient dimension among the
sequence data of §2, allowing different ambient varieties at different indices as required
by §3, `lemma:projection`. In §5, `prop:minimal-products` yields the cut exclusion and
`lemma:fixed-low-point` excludes a zero-dimensional low factor via the all-high theorem
on the repeated product. In particular at least one positive-dimensional block remains.
Both uses of heterogeneous data are part of this construction.

The small sections of §6, `lemma:small-sections`, have positive weighted index by §7,
`prop:index`. Use the ample difference, finite projections and norm of §8, `08-cut.tex`,
lines 14–96, through the local divisibility preceding `eq:cut-polynomial-index`. The
projection coordinates are defined over the same fields as the auxiliary products.
Dehomogenizing in such coordinates preserves the cut exclusion, by homogenizing any
violating equation back over its field.

The proof combines `exists_low_projection_excluded` (§3 and the fixed low point),
`exists_auxiliaryProducts` (§5), `exists_sections_of_positive_index` (§6, §7) and
`AuxiliaryProducts.exists_projectedProducts` (§8). -/
theorem exists_minimal_products_with_norm_forms (G : AbVar k)
    {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (h : G.Point k →+ V) (hh : IsHeightNorm h)
    {s : ℕ} (e : Fin s → (G.Point k →+ G.Point k)) (he : ∀ l, Represented (e l))
    (hne : ∀ l, e l ≠ 0) {n : ℕ} (hn : 0 < n) (hsum : ∑ l, e l = n • AddMonoidHom.id _)
    (hsquare : ∀ l, (e l).comp (e l) = n • e l)
    (hdisj : ∀ j l, j ≠ l → (e j).comp (e l) = 0)
    (W : Fin s → Subvariety G) (hW : ∀ l p, p ∈ (W l).points ↔ ∃ t, e l t = p)
    (l₀ : Fin s) (hfirst : ∀ l, l₀ ≤ l)
    (Y : Fin s → Set G.sch.left) (hYc : ∀ l, IsClosed (Y l)) (hYi : ∀ l, IsIrreducible (Y l))
    (hYW : Y l₀ ⊆ (W l₀).carrier)
    (μ : Fin s → ℕ) (y : ℕ → Fin s → G.Point k) (hy : ∀ i l, image (y i l) ∈ Y l)
    (havoid : ∀ C : TorsionCoset G, C.B.dim < (W l₀).dim →
      ∀ᶠ i in atTop, y i l₀ ∉ C.points)
    (R : ℕ → Fin s → ℝ) (hR : ∀ i l, 1 ≤ R i l) (hR₀ : ∀ i, R i l₀ = 1)
    (hfib : ∀ᶠ i in atTop, ∀ l,
      LocalDimLE (Y l ∩ (shift (y i l)).left ⁻¹' (W l).carrier) (image (y i l)) (μ l))
    (hbound : ∃ C : ℝ, ∀ᶠ i in atTop, ∀ l, ‖(R i l)⁻¹ • h (y i l)‖ ≤ C)
    (hsep : ∀ j l, j < l → Tendsto (fun i => R i j / R i l) atTop (𝓝 0))
    (hgrow : ∀ l, l ≠ l₀ → Tendsto (fun i => R i l) atTop atTop)
    (hnd : ∀ l, l ≠ l₀ → ∀ g : G.Point k →+ G.Point k, Represented g → g.comp (e l) ≠ 0 →
      ∃ c : ℝ, 0 < c ∧ ∀ᶠ i in atTop, c ≤ ‖(R i l)⁻¹ • h (g (y i l))‖)
    (d : ℕ) (hd : ((d + ∑ l, μ l : ℕ) : WithBot ℕ∞) < G.dim)
    {m : ℕ} (E : Fin m → (G.Point k →+ G.Point k)) (hE : ∀ a, Represented (E a))
    (z : Fin m → ℝ) (hz : z ∈ closure (projectorCoefficients E d))
    (hΦ : ∀ l, Tendsto (fun i => ((n : ℝ) ^ 2 * (R i l)⁻¹) • h (y i l) -
      ∑ a, ∑ l', (z a * (R i l')⁻¹) • h (e l (E a (e l' (y i l'))))) atTop (𝓝 0)) :
    ∃ T : LowIndex.ProjectedProducts k, T.AvoidsCuts ∧ T.HasNormForms := by
  obtain ⟨_, t, j₀, Y', y', R', r, F, hF, w, hfirst', hYc', hYi', hy', hR', hR₀', hbound',
    hsep', hexcl, hsmall, hfar⟩ := exists_low_projection_excluded G h hh e he hne hn hsum
      hsquare hdisj W hW l₀ hfirst Y hYc hYi hYW μ y hy havoid R hR hR₀ hfib hbound hsep hgrow
      hnd d hd E hE z hz hΦ
  obtain ⟨σ, hσ, L, ξ, hξ, hi, c, hc, hcmp⟩ := id hh
  obtain ⟨K₀, hK₀, hsec⟩ := exists_sections_of_positive_index hξ hi h hh Y' hYc' hYi' y' hy'
    R' hR' hbound' hsep' j₀ hfirst' hR₀' F hF w hexcl hsmall
  -- The marked points have projective height `O(R' i l ^ 2)`.
  have hheight : ∃ C : ℝ, ∀ᶠ i in atTop, ∀ l, weilHeight ξ (y' i l) ≤ C * R' i l ^ 2 := by
    choose C hC using hbound'
    refine ⟨c * (1 + ∑ l, C l ^ 2), (Filter.eventually_all.mpr hC).mono fun i hi l => ?_⟩
    have hpos : 0 < R' i l := zero_lt_one.trans_le (hR' i l)
    have h1 := hi l
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le), inv_mul_le_iff₀ hpos] at h1
    have h2 : ‖h (y' i l)‖ ^ 2 ≤ R' i l ^ 2 * C l ^ 2 := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) h1 2
    have h3 : C l ^ 2 ≤ ∑ l, C l ^ 2 :=
      Finset.single_le_sum (fun l _ => sq_nonneg (C l)) (Finset.mem_univ l)
    have h4 : 1 ≤ R' i l ^ 2 := one_le_pow₀ (hR' i l)
    refine (hcmp _).2.trans ?_
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hc.le
    nlinarith [mul_le_mul_of_nonneg_left h3 (sq_nonneg (R' i l))]
  obtain ⟨u, hu, Q, hcut, hfix⟩ := exists_auxiliaryProducts hξ hi Y' hYc' hYi' y' hy'
    (fun i l => R' i l ^ 2) (fun i l => one_le_pow₀ (hR' i l)) hheight K₀ hK₀
  have hZ := hfix j₀ fun i => by rw [hR₀', one_pow]
  -- The low factor is not a point, since its marked points take each value finitely often.
  have hd₀ : 0 < Q.d j₀ := by
    by_contra h0
    have hdim : topologicalKrullDim (Q.Z 0 j₀) ≤ 0 := by
      rw [Q.dim, Nat.eq_zero_of_not_pos h0, Nat.cast_zero]
    obtain ⟨i, hi⟩ := (hu.tendsto_atTop.eventually (hfar (y' (u 0) j₀))).exists
    exact hi (eq_of_topologicalKrullDim_le_zero (Q.irreducible 0 j₀) hdim
      (hZ i ▸ Q.mem i j₀) (Q.mem 0 j₀))
  obtain ⟨v, hv, hindex⟩ := hsec u hu Q hZ hd₀
  exact (Q.comp v).exists_projectedProducts hξ hi (hcut.comp hv) ⟨j₀, hd₀⟩ hindex

/-- **The sequence theorem with a low factor on one ambient variety**, §2 of *The Abelian
Zilber–Pink Conjecture* (24 September 2026, `02-sequences.tex`): `def:sequence-data` and
`thm:sequence` (lines 120–178) for data with a low factor, which §5–§8 prove:
`lemma:fixed-low-point` (`05-minimal.tex`, lines 235–311), `prop:product-cut` (`08-cut.tex`,
lines 286–330) and the completion of the proof (`08-cut.tex`, lines 332–346).

The low index `l₀` comes first. Its ambient variety and its distinguished subgroup are both
`W l₀`, the image of the projection `e l₀`, which contains the parent `Y l₀`. Its scale is
one, and its points eventually avoid the proper torsion cosets of `W l₀`. Every other index
`l` is high, with ambient variety `G`, distinguished subgroup `W l`, parent `Y l`, integer
`μ l`, marked points `y i l` and scale `R i l ^ 2`. The hypotheses are `eq:sequence-fibers`,
after discarding finitely many terms, the conditions on the scales, and
`eq:sequence-nondegenerate` for endomorphisms; other targets reduce to these by composing
with a homomorphism back, by Poincaré reducibility. As in `no_forbidden_sequence_allHigh`,
the map `j` sending `p` to `(e l p)_l` is an isogeny onto `∏ W l`, with left inverse
`ρ = n⁻² ∑ l, e l ∘ pr_l`. The limit `P = ∑ a, z a • E a` of rational projectors is
idempotent and has complex Lie rank at most `d`, by continuity of minors. Hence
`V = j (im P)` is the image of the idempotent `j P ρ` and has codimension greater than
`∑ l, μ l` in `Lie (∏ W l)`. The last hypothesis says that `n ^ 2` times the complementary
idempotent `1 - j P ρ`, whose kernel is `V`, sends the normalized points `(y i l / R i l)_l`
to zero. By `lemma:real-calculus` so does the orthogonal projector with kernel `V`. This is
`eq:forbidden-sequence`. The local norm forms on the resulting minimal products
contradict cut exclusion by `LowIndex.ProjectedProducts.not_hasNormForms`. -/
theorem no_forbidden_sequence_low (G : AbVar k)
    {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (h : G.Point k →+ V) (hh : IsHeightNorm h)
    {s : ℕ} (e : Fin s → (G.Point k →+ G.Point k)) (he : ∀ l, Represented (e l))
    (hne : ∀ l, e l ≠ 0) {n : ℕ} (hn : 0 < n) (hsum : ∑ l, e l = n • AddMonoidHom.id _)
    (hsquare : ∀ l, (e l).comp (e l) = n • e l)
    (hdisj : ∀ j l, j ≠ l → (e j).comp (e l) = 0)
    (W : Fin s → Subvariety G) (hW : ∀ l p, p ∈ (W l).points ↔ ∃ t, e l t = p)
    (l₀ : Fin s) (hfirst : ∀ l, l₀ ≤ l)
    (Y : Fin s → Set G.sch.left) (hYc : ∀ l, IsClosed (Y l)) (hYi : ∀ l, IsIrreducible (Y l))
    (hYW : Y l₀ ⊆ (W l₀).carrier)
    (μ : Fin s → ℕ) (y : ℕ → Fin s → G.Point k) (hy : ∀ i l, image (y i l) ∈ Y l)
    (havoid : ∀ C : TorsionCoset G, C.B.dim < (W l₀).dim →
      ∀ᶠ i in atTop, y i l₀ ∉ C.points)
    (R : ℕ → Fin s → ℝ) (hR : ∀ i l, 1 ≤ R i l) (hR₀ : ∀ i, R i l₀ = 1)
    (hfib : ∀ᶠ i in atTop, ∀ l,
      LocalDimLE (Y l ∩ (shift (y i l)).left ⁻¹' (W l).carrier) (image (y i l)) (μ l))
    (hbound : ∃ C : ℝ, ∀ᶠ i in atTop, ∀ l, ‖(R i l)⁻¹ • h (y i l)‖ ≤ C)
    (hsep : ∀ j l, j < l → Tendsto (fun i => R i j / R i l) atTop (𝓝 0))
    (hgrow : ∀ l, l ≠ l₀ → Tendsto (fun i => R i l) atTop atTop)
    (hnd : ∀ l, l ≠ l₀ → ∀ g : G.Point k →+ G.Point k, Represented g → g.comp (e l) ≠ 0 →
      ∃ c : ℝ, 0 < c ∧ ∀ᶠ i in atTop, c ≤ ‖(R i l)⁻¹ • h (g (y i l))‖)
    (d : ℕ) (hd : ((d + ∑ l, μ l : ℕ) : WithBot ℕ∞) < G.dim)
    {m : ℕ} (E : Fin m → (G.Point k →+ G.Point k)) (hE : ∀ a, Represented (E a))
    (z : Fin m → ℝ) (hz : z ∈ closure (projectorCoefficients E d))
    (hΦ : ∀ l, Tendsto (fun i => ((n : ℝ) ^ 2 * (R i l)⁻¹) • h (y i l) -
      ∑ a, ∑ l', (z a * (R i l')⁻¹) • h (e l (E a (e l' (y i l'))))) atTop (𝓝 0)) :
    False := by
  obtain ⟨T, hcut, hnorm⟩ := exists_minimal_products_with_norm_forms G h hh e he hne hn
    hsum hsquare hdisj W hW l₀ hfirst Y hYc hYi hYW μ y hy havoid R hR hR₀ hfib
    hbound hsep hgrow hnd d hd E hE z hz hΦ
  exact T.not_hasNormForms hcut hnorm

/-- **Prefix data with a low factor whose parent lies in its subgroup**, §2 of *The Abelian
Zilber–Pink Conjecture* (24 September 2026, `02-sequences.tex`): the enlargement in the proof
of `prop:sequence-implies-nondensity` (lines 301–335), from `no_forbidden_sequence_low`. The
marked points are the prefix sums, with the scales `D.r` rounded up. Their bounds follow
from those of `lemma:height-decomposition` (lines 188–237), since the slower coordinates
vanish at each scale. The projection identities and `lemma:real-calculus` (lines 32–63) turn
`eq:initial-limit-projector` into `eq:forbidden-sequence`. -/
theorem no_forbidden_prefix_sequence_low_of_subset (G : AbVar k) (x : ℕ → G.Point k)
    {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (h : G.Point k →+ V) (hh : IsHeightNorm h) (D : HeightDecomposition x h)
    (l : Fin D.s) (hl : D.low = some l)
    (W : Fin D.s → Subvariety G) (hW : ∀ j y, y ∈ (W j).points ↔ ∃ t, D.e j t = y)
    (ha : ∀ C : TorsionCoset G, C.B.dim < (W l).dim →
      ∀ᶠ i in atTop, D.e l (x i) ∉ C.points)
    (Y : Fin D.s → Set G.sch.left) (hYc : ∀ j, IsClosed (Y j)) (hYi : ∀ j, IsIrreducible (Y j))
    (hYW : Y l ⊆ (W l).carrier)
    (hxY : ∀ i j, image (∑ t ∈ Finset.Iic j, D.e t (x i)) ∈ Y j) (μ : Fin D.s → ℕ)
    (hfib : ∀ᶠ i in atTop, ∀ j,
      LocalDimLE (Y j ∩ (shift (∑ t ∈ Finset.Iic j, D.e t (x i))).left ⁻¹' (W j).carrier)
        (image (∑ t ∈ Finset.Iic j, D.e t (x i))) (μ j))
    (d : ℕ) (hd : ((d + ∑ j, μ j : ℕ) : WithBot ℕ∞) < G.dim)
    {m : ℕ} (E : Fin m → (G.Point k →+ G.Point k)) (hE : ∀ a, Represented (E a))
    (z : Fin m → ℝ) (hz : z ∈ closure (projectorCoefficients E d))
    (hlm : Tendsto (fun n => D.normalized n (AddMonoidHom.id _) -
      ∑ a, z a • D.normalized n (E a)) atTop (𝓝 0)) : False := by
  have hl0 : l.val = 0 := D.low_first l hl
  have hfirst (j : Fin D.s) : l ≤ j :=
    Fin.le_iff_val_le_val.mpr (by rw [hl0]; exact Nat.zero_le _)
  have hlow (j : Fin D.s) (hj : j ≠ l) : D.low ≠ some j := by
    rw [hl]
    exact fun h' => hj (Option.some.inj h').symm
  have hpre (i : ℕ) : ∑ t ∈ Finset.Iic l, D.e t (x i) = D.e l (x i) :=
    Finset.sum_eq_single l (fun t ht htl => absurd (Fin.ext (by
      have := Fin.le_iff_val_le_val.mp (Finset.mem_Iic.mp ht)
      omega)) htl) fun h' => absurd (Finset.mem_Iic.mpr le_rfl) h'
  have hpos (i : ℕ) (j : Fin D.s) : 0 < D.r i j := zero_lt_one.trans_le (D.one_le i j)
  have hsq (i : ℕ) (j : Fin D.s) : D.e j (D.e j (x i)) = D.m • D.e j (x i) := by
    simpa [AddMonoidHom.smul_apply] using DFunLike.congr_fun (D.square j) (x i)
  have hoff (i : ℕ) (j t : Fin D.s) (ht : t ≠ j) : D.e j (D.e t (x i)) = 0 := by
    simpa using DFunLike.congr_fun (D.disjoint j t (Ne.symm ht)) (x i)
  have hey (i : ℕ) (j : Fin D.s) :
      D.e j (∑ t ∈ Finset.Iic j, D.e t (x i)) = D.m • D.e j (x i) := by
    rw [map_sum, Finset.sum_eq_single j (fun t _ ht => hoff i j t ht)
      (fun hj => absurd (Finset.mem_Iic.mpr le_rfl) hj), hsq]
  have hslow (j : Fin D.s) : Tendsto (fun i =>
      ∑ t ∈ Finset.Iio j, (⌈D.r i j⌉₊ : ℝ)⁻¹ • h (D.e t (x i))) atTop (𝓝 0) := by
    simpa only [AddMonoidHom.id_apply] using D.tendsto_rounded_sum_slower Represented.id j
  have tri (u v : V) : ‖u‖ - ‖v‖ ≤ ‖u + v‖ := by
    simpa using norm_sub_norm_le u (-v)
  refine no_forbidden_sequence_low G h hh D.e D.represented D.ne D.pos D.sum D.square
    D.disjoint W hW l hfirst Y hYc hYi hYW μ (fun i j => ∑ t ∈ Finset.Iic j, D.e t (x i)) hxY
    (fun C hC => by simpa only [hpre] using ha C hC) (fun i j => (⌈D.r i j⌉₊ : ℝ))
    (fun i j => Nat.one_le_cast.mpr (Nat.ceil_pos.mpr (hpos i j)))
    (fun i => by simp [D.low_scale l hl i]) hfib ?_ ?_
    (fun j hj => Filter.tendsto_atTop_mono (fun i => Nat.le_ceil _) (D.grows j (hlow j hj)))
    ?_ d hd E hE z hz ?_
  · obtain ⟨M, hM⟩ := D.rounded_bounded (AddMonoidHom.id _) Represented.id
    refine ⟨M + 1, Filter.eventually_all.mpr fun j => ?_⟩
    filter_upwards [(tendsto_zero_iff_norm_tendsto_zero.mp (hslow j)).eventually
      (gt_mem_nhds one_pos)] with i hi
    rw [← Finset.add_sum_Iio_eq_sum_Iic, map_add, smul_add, map_sum, Finset.smul_sum]
    refine (norm_add_le _ _).trans (add_le_add ?_ hi.le)
    simpa using hM i j
  · intro j j' hjj'
    have hlim : Tendsto (fun i => 2 * (D.r i j / D.r i j')) atTop (𝓝 0) := by
      simpa using (D.separated j j' hjj').const_mul 2
    refine squeeze_zero (fun i => by positivity) (fun i => ?_) hlim
    have hj := hpos i j
    have hj' := hpos i j'
    have h1 : (⌈D.r i j⌉₊ : ℝ) ≤ 2 * D.r i j := by
      linarith [Nat.ceil_lt_add_one hj.le, D.one_le i j]
    have h2 : D.r i j' ≤ ⌈D.r i j'⌉₊ := Nat.le_ceil _
    rw [div_le_iff₀ (hj'.trans_le h2)]
    calc (⌈D.r i j⌉₊ : ℝ) ≤ 2 * D.r i j := h1
      _ = 2 * (D.r i j / D.r i j') * D.r i j' := by
        rw [mul_assoc, div_mul_cancel₀ _ hj'.ne']
      _ ≤ 2 * (D.r i j / D.r i j') * ⌈D.r i j'⌉₊ :=
        mul_le_mul_of_nonneg_left h2 (mul_nonneg zero_le_two (div_nonneg hj.le hj'.le))
  · intro j hj g hg hne
    obtain ⟨c, hc, hev⟩ := D.lower j (hlow j hj) g hg hne
    refine ⟨c / 4, by positivity, ?_⟩
    filter_upwards [hev, (tendsto_zero_iff_norm_tendsto_zero.mp
      (D.tendsto_rounded_sum_slower hg j)).eventually
        (gt_mem_nhds (show (0 : ℝ) < c / 4 by positivity))] with i hi hi'
    have hr := hpos i j
    have hceil : (⌈D.r i j⌉₊ : ℝ) ≤ 2 * D.r i j := by
      linarith [Nat.ceil_lt_add_one hr.le, D.one_le i j]
    have hcpos : (0 : ℝ) < ⌈D.r i j⌉₊ := Nat.cast_pos.mpr (Nat.ceil_pos.mpr hr)
    have h1 : c / 2 ≤ ‖(⌈D.r i j⌉₊ : ℝ)⁻¹ • h (g (D.e j (x i)))‖ := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)),
        ← div_eq_inv_mul]
      calc c / 2 ≤ ‖h (g (D.e j (x i)))‖ / D.r i j / 2 := by linarith
        _ = ‖h (g (D.e j (x i)))‖ / (2 * D.r i j) := by ring
        _ ≤ ‖h (g (D.e j (x i)))‖ / ⌈D.r i j⌉₊ :=
          div_le_div_of_nonneg_left (norm_nonneg _) hcpos hceil
    rw [map_sum, map_sum, Finset.smul_sum, ← Finset.add_sum_Iio_eq_sum_Iic]
    refine le_trans ?_ (tri _ _)
    linarith
  · intro j
    obtain ⟨C, hC⟩ := hh.exists_norm_sum_smul_map_le hh (D.represented j)
    have hw : Tendsto (fun i => ∑ l', (⌈D.r i l'⌉₊ : ℝ)⁻¹ • h (D.e j (D.e l' (x i))) -
        ∑ a, ∑ l', (z a * (⌈D.r i l'⌉₊ : ℝ)⁻¹) • h (D.e j (E a (D.e l' (x i)))))
        atTop (𝓝 0) := by
      refine squeeze_zero_norm (a := fun i => C * ‖D.normalized i (AddMonoidHom.id _) -
        ∑ a, z a • D.normalized i (E a)‖) (fun i => ?_) (by simpa using hlm.norm.const_mul C)
      let c : Fin D.s ⊕ (Fin m × Fin D.s) → ℝ :=
        Sum.elim (fun l' => (⌈D.r i l'⌉₊ : ℝ)⁻¹) fun q => -(z q.1 * (⌈D.r i q.2⌉₊ : ℝ)⁻¹)
      let p : Fin D.s ⊕ (Fin m × Fin D.s) → G.Point k :=
        Sum.elim (fun l' => D.e l' (x i)) fun q => E q.1 (D.e q.2 (x i))
      have h1 : ∑ t, c t • h (D.e j (p t)) =
          ∑ l', (⌈D.r i l'⌉₊ : ℝ)⁻¹ • h (D.e j (D.e l' (x i))) -
            ∑ a, ∑ l', (z a * (⌈D.r i l'⌉₊ : ℝ)⁻¹) • h (D.e j (E a (D.e l' (x i)))) := by
        simp only [c, p, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
          Fintype.sum_prod_type, neg_smul, Finset.sum_neg_distrib, ← sub_eq_add_neg]
      have h2 : ∑ t, c t • h (p t) =
          D.normalized i (AddMonoidHom.id _) - ∑ a, z a • D.normalized i (E a) := by
        simp only [c, p, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
          Fintype.sum_prod_type, neg_smul, Finset.sum_neg_distrib, ← sub_eq_add_neg,
          HeightDecomposition.normalized, AddMonoidHom.id_apply, Finset.smul_sum, smul_smul]
      have := hC Finset.univ c p
      rwa [h1, h2] at this
    have key (i : ℕ) :
        ((D.m : ℝ) ^ 2) • ∑ t ∈ Finset.Iio j, (⌈D.r i j⌉₊ : ℝ)⁻¹ • h (D.e t (x i)) +
          (D.m : ℝ) • (∑ l', (⌈D.r i l'⌉₊ : ℝ)⁻¹ • h (D.e j (D.e l' (x i))) -
            ∑ a, ∑ l', (z a * (⌈D.r i l'⌉₊ : ℝ)⁻¹) • h (D.e j (E a (D.e l' (x i))))) =
        ((D.m : ℝ) ^ 2 * (⌈D.r i j⌉₊ : ℝ)⁻¹) • h (∑ t ∈ Finset.Iic j, D.e t (x i)) -
          ∑ a, ∑ l', (z a * (⌈D.r i l'⌉₊ : ℝ)⁻¹) •
            h (D.e j (E a (D.e l' (∑ t ∈ Finset.Iic l', D.e t (x i))))) := by
      have hdiag : ∑ l', (⌈D.r i l'⌉₊ : ℝ)⁻¹ • h (D.e j (D.e l' (x i))) =
          (D.m : ℝ) • ((⌈D.r i j⌉₊ : ℝ)⁻¹ • h (D.e j (x i))) := by
        rw [Finset.sum_eq_single j (fun t _ ht => by rw [hoff i j t ht, map_zero, smul_zero])
          (by simp), hsq, map_nsmul, ← Nat.cast_smul_eq_nsmul ℝ, smul_comm]
      have hsplit : h (∑ t ∈ Finset.Iic j, D.e t (x i)) =
          h (D.e j (x i)) + ∑ t ∈ Finset.Iio j, h (D.e t (x i)) := by
        rw [← Finset.add_sum_Iio_eq_sum_Iic, map_add, map_sum]
      have hcopy : ∑ a, ∑ l', (z a * (⌈D.r i l'⌉₊ : ℝ)⁻¹) •
            h (D.e j (E a (D.e l' (∑ t ∈ Finset.Iic l', D.e t (x i))))) =
          (D.m : ℝ) • ∑ a, ∑ l', (z a * (⌈D.r i l'⌉₊ : ℝ)⁻¹) •
            h (D.e j (E a (D.e l' (x i)))) := by
        simp only [Finset.smul_sum]
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun l' _ => ?_
        rw [hey, map_nsmul, map_nsmul, map_nsmul, ← Nat.cast_smul_eq_nsmul ℝ, smul_comm]
      rw [hdiag, hsplit, hcopy, ← Finset.smul_sum]
      module
    have := ((hslow j).const_smul ((D.m : ℝ) ^ 2)).add (hw.const_smul (D.m : ℝ))
    rw [smul_zero, smul_zero, add_zero] at this
    refine this.congr fun i => ?_
    exact key i

/-- **The sequence theorem with a low factor for prefix data**, §2 of *The Abelian
Zilber–Pink Conjecture* (24 September 2026, `02-sequences.tex`): `def:sequence-data` and
`thm:sequence` (lines 120–178) and the enlargement in the proof of
`prop:sequence-implies-nondensity` (lines 301–335), with the low-factor case of
`thm:sequence` proved in §5–§8: `lemma:fixed-low-point` (`05-minimal.tex`, lines 235–311),
`prop:product-cut` (`08-cut.tex`, lines 286–330) and the completion of the proof
(`08-cut.tex`, lines 332–346).

The low index `l` comes first. Its ambient variety and its distinguished subgroup are both
`W l`, the image of `D.e l`, which contains the points `D.e l (x i)`. Its scale is one, and
its points eventually avoid the proper torsion cosets of `W l`. At these points the fiber
bound for `l` bounds the local dimension of `Y l ∩ W l`. After extraction, an irreducible
component of `Y l ∩ W l` through the points serves as the low parent. Every other index `j`
has the ambient variety `G`, the distinguished subgroup `W j`, the parent `Y j`, the prefix
point `∑ t ∈ Finset.Iic j, D.e t (x i)` and the scale `⌈D.r i j⌉₊ ^ 2`.
Nondegeneracy and the decay of the slower coordinates, the low one included, follow from
the bounds of `D`. As in `no_forbidden_prefix_sequence_allHigh`, the limit of the rational
projectors has complex Lie rank at most `d` by continuity of minors. Inserting its image
into the distinguished factors gives a subspace of codimension greater than `∑ j, μ j`,
and the complementary projector of the enlarged normalized points tends to zero. This is
`eq:forbidden-sequence` for data with a low factor, which `thm:sequence` excludes. This
needs further decomposition. -/
theorem no_forbidden_prefix_sequence_low (G : AbVar k) (x : ℕ → G.Point k)
    {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (h : G.Point k →+ V) (hh : IsHeightNorm h) (D : HeightDecomposition x h)
    (l : Fin D.s) (hl : D.low = some l)
    (W : Fin D.s → Subvariety G) (hW : ∀ j y, y ∈ (W j).points ↔ ∃ t, D.e j t = y)
    (ha : ∀ C : TorsionCoset G, C.B.dim < (W l).dim →
      ∀ᶠ i in atTop, D.e l (x i) ∉ C.points)
    (Y : Fin D.s → Set G.sch.left) (hYc : ∀ j, IsClosed (Y j)) (hYi : ∀ j, IsIrreducible (Y j))
    (hxY : ∀ i j, image (∑ t ∈ Finset.Iic j, D.e t (x i)) ∈ Y j) (μ : Fin D.s → ℕ)
    (hfib : ∀ᶠ i in atTop, ∀ j,
      LocalDimLE (Y j ∩ (shift (∑ t ∈ Finset.Iic j, D.e t (x i))).left ⁻¹' (W j).carrier)
        (image (∑ t ∈ Finset.Iic j, D.e t (x i))) (μ j))
    (d : ℕ) (hd : ((d + ∑ j, μ j : ℕ) : WithBot ℕ∞) < G.dim)
    {m : ℕ} (E : Fin m → (G.Point k →+ G.Point k)) (hE : ∀ a, Represented (E a))
    (z : Fin m → ℝ) (hz : z ∈ closure (projectorCoefficients E d))
    (hlm : Tendsto (fun n => D.normalized n (AddMonoidHom.id _) -
      ∑ a, z a • D.normalized n (E a)) atTop (𝓝 0)) : False := by
  have : CompactSpace G.sch.left :=
    AlgebraicGeometry.QuasiCompact.compactSpace_of_compactSpace G.sch.hom
  have : AlgebraicGeometry.IsNoetherian G.sch.left :=
    { __ := AlgebraicGeometry.LocallyOfFiniteType.isLocallyNoetherian G.sch.hom }
  have hl0 : l.val = 0 := D.low_first l hl
  have hpre (i : ℕ) : ∑ t ∈ Finset.Iic l, D.e t (x i) = D.e l (x i) :=
    Finset.sum_eq_single l (fun t ht htl => absurd (Fin.ext (by
      have := Fin.le_iff_val_le_val.mp (Finset.mem_Iic.mp ht)
      omega)) htl) fun h' => absurd (Finset.mem_Iic.mpr le_rfl) h'
  obtain ⟨S, hSf, hSc, hSi, hSU⟩ :=
    TopologicalSpace.NoetherianSpace.exists_finite_set_isClosed_irreducible
      ((hYc l).inter (W l).closed)
  have hmem (i : ℕ) : image (∑ t ∈ Finset.Iic l, D.e t (x i)) ∈ ⋃₀ S := by
    rw [← hSU]
    refine ⟨hxY i l, ?_⟩
    rw [hpre]
    exact ((W l).mem_points _).mp ((hW l _).mpr ⟨x i, rfl⟩)
  obtain ⟨K, hKS, hK⟩ :
      ∃ K ∈ S, ∃ᶠ i in atTop, image (∑ t ∈ Finset.Iic l, D.e t (x i)) ∈ K := by
    by_contra hne
    simp only [not_exists, not_and, Filter.not_frequently] at hne
    obtain ⟨i, hi⟩ := ((Filter.eventually_all_finite hSf).mpr hne).exists
    obtain ⟨K, hKS, hiK⟩ := Set.mem_sUnion.mp (hmem i)
    exact hi K hKS hiK
  obtain ⟨φ, hφ, hφK⟩ := Filter.extraction_of_frequently_atTop hK
  have hKY : K ⊆ Y l ∩ (W l).carrier := hSU ▸ Set.subset_sUnion_of_mem hKS
  have hY'c (j : Fin D.s) : IsClosed (Function.update Y l K j) := by
    rw [Function.update_apply]
    split_ifs
    exacts [hSc K hKS, hYc j]
  have hY'i (j : Fin D.s) : IsIrreducible (Function.update Y l K j) := by
    rw [Function.update_apply]
    split_ifs
    exacts [hSi K hKS, hYi j]
  have hY'W : Function.update Y l K l ⊆ (W l).carrier := by
    rw [Function.update_self]
    exact hKY.trans Set.inter_subset_right
  have hY'x (i : ℕ) (j : Fin D.s) :
      image (∑ t ∈ Finset.Iic j, D.e t (x (φ i))) ∈ Function.update Y l K j := by
    rw [Function.update_apply]
    split_ifs with hj
    · rw [hj]
      exact hφK i
    · exact hxY (φ i) j
  have hY'f : ∀ᶠ i in atTop, ∀ j, LocalDimLE (Function.update Y l K j ∩
      (shift (∑ t ∈ Finset.Iic j, D.e t (x (φ i)))).left ⁻¹' (W j).carrier)
      (image (∑ t ∈ Finset.Iic j, D.e t (x (φ i)))) (μ j) := by
    filter_upwards [hφ.tendsto_atTop.eventually hfib] with i hi j
    rw [Function.update_apply]
    split_ifs with hj
    · rw [hj]
      exact LocalDimLE.mono (Set.inter_subset_inter_left _ (hKY.trans Set.inter_subset_left))
        (hi l)
    · exact hi j
  exact no_forbidden_prefix_sequence_low_of_subset G (x ∘ φ) h hh (D.comp φ hφ) l hl W hW
    (fun C hC => hφ.tendsto_atTop.eventually (ha C hC))
    (Function.update Y l K : Fin D.s → Set G.sch.left) hY'c hY'i hY'W hY'x μ hY'f d hd E hE z hz
    (hlm.comp hφ.tendsto_atTop)

end Low

end SectionConjecture.Phase2
