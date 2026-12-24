import SectionConjecture.PartI.FilteredRank
import SectionConjecture.Standard.AugmentationNilpotent
import SectionConjecture.Standard.UniformIwasawa
import Mathlib.NumberTheory.Padics.RingHoms

/-!
# Rank bounds at the finite levels of a uniform group

Draft §5, Lemma 5.2 (`lem:approx`, splitglobal.tex l.254–268) shows that for a uniform pro-`p`
group `P` of dimension `d`, `P_j = P^(p^j)` and nonzero `b ∈ ℤ_p[[P]]`, multiplication by `b` on
`ℚ_p[P/P_j]` has rank `(1 - o(1))[P : P_j]`: "Divide out its maximal `p`-power and reduce modulo
`p`. [...] In the finite quotient the corresponding graded ring is the truncated polynomial ring
with the `p^j`-th powers of these variables zero. [...] If the initial form of `b̄` has degree
`t`, multiplication by it is injective on the span of the monomials with all exponents
`< p^j - t`. [...] This proves the rank bound first on associated graded spaces, then modulo `p`,
then over `ℚ_p`."

We prove the lower bound `(p^j - t)^d ≤ rank` for a fixed `t` and all large `j`
(`exists_pow_sub_le_finrank_range_lmul`). The steps are:
* the elements `x - 1` commute modulo the cube of the augmentation ideal, since `P` is powerful
  (`commutator_mem_augmentationIdeal_pow_three`);
* the powers of the augmentation ideal of `𝔽_p[P/P_j]` are spanned by ordered monomials in the
  elements `x_i - 1` with exponents `< p^j`, for generators `x_i` of `P/P_j`
  (`exists_augmentationIdeal_pow_eq_span`, the draft's truncated polynomial graded ring). This
  uses that the augmentation ideal of a finite `p`-group is nilpotent
  (`Standard.augmentationIdeal_nilpotent`);
* the graded rank bound modulo `p` (`pow_sub_le_finrank_range_lmul_of_not_mem`), from
  `pow_sub_le_finrank_range_lmul_of_basis` in `PartI/FilteredRank.lean`;
* the comparison of the ranks modulo `p` and over `ℚ_p` through the lattice `ℤ_p[P/P_j]`
  (`finrank_range_lmul_toZMod_le`);
* the primitive part of `b`, whose reductions modulo `p` are compatible and nonzero at all large
  levels, so they stay outside a fixed power of the augmentation ideal.
-/

namespace SectionConjecture

open Module MonoidAlgebra

section Augmentation

variable (k G : Type*) [CommRing k] [Group G]

/-- The augmentation ideal of the group algebra `k[G]`: the kernel of the augmentation
`k[G] → k`, which sends every element of `G` to `1`. -/
noncomputable def augmentationIdeal : Ideal (MonoidAlgebra k G) :=
  RingHom.ker (MonoidAlgebra.lift k k G 1)

instance : (augmentationIdeal k G).IsTwoSided :=
  inferInstanceAs (RingHom.ker _).IsTwoSided

variable {k G}

theorem of_sub_one_mem_augmentationIdeal (g : G) :
    of k G g - 1 ∈ augmentationIdeal k G := by
  simp [augmentationIdeal, RingHom.mem_ker]

/-- Group homomorphisms map the powers of the augmentation ideal into each other. -/
theorem mapDomainRingHom_mem_augmentationIdeal_pow {H : Type*} [Group H] (f : G →* H) :
    ∀ {n : ℕ} {a : MonoidAlgebra k G}, a ∈ augmentationIdeal k G ^ n →
      mapDomainRingHom k f a ∈ augmentationIdeal k H ^ n := by
  have key : ∀ a : MonoidAlgebra k G,
      MonoidAlgebra.lift k k H 1 (mapDomainRingHom k f a) = MonoidAlgebra.lift k k G 1 a := by
    intro a
    induction a using MonoidAlgebra.induction_linear with
    | zero => simp
    | add x y hx hy => rw [map_add, map_add, map_add, hx, hy]
    | single g r => simp
  intro n
  induction n with
  | zero =>
    intro a _
    rw [Submodule.pow_zero, Ideal.one_eq_top]
    exact Submodule.mem_top
  | succ n ih =>
    intro a ha
    have hle : augmentationIdeal k G ^ n * augmentationIdeal k G ≤
        (augmentationIdeal k H ^ n * augmentationIdeal k H).comap (mapDomainRingHom k f) := by
      refine Ideal.mul_le.2 fun r hr s hs ↦ ?_
      rw [Ideal.mem_comap, map_mul]
      refine Ideal.mul_mem_mul (ih hr) ?_
      rw [augmentationIdeal, RingHom.mem_ker] at hs ⊢
      rw [key, hs]
    rw [Submodule.pow_succ] at ha ⊢
    exact hle ha

end Augmentation

section Lattice

variable {p : ℕ} [Fact p.Prime] {G : Type*} [Group G] [Finite G]

/-- **Reduction modulo `p` does not increase ranks.** For `x ∈ ℤ_p[G]`, the `𝔽_p`-rank of
multiplication by the reduction of `x` is at most the `ℚ_p`-rank of multiplication by `x`:
a `ℚ_p`-relation between products `x * v_i`, scaled to integral coefficients one of which is
`1`, reduces to a nontrivial relation modulo `p`. This is the last step, "then over `ℚ_p`", of
draft Lemma 5.2 (`lem:approx`, splitglobal.tex l.266–268). -/
theorem finrank_range_lmul_toZMod_le (x : MonoidAlgebra ℤ_[p] G) :
    finrank (ZMod p) (LinearMap.range (Algebra.lmul (ZMod p) _
      (mapRingHom G (PadicInt.toZMod (p := p)) x))) ≤
    finrank ℚ_[p] (LinearMap.range (Algebra.lmul ℚ_[p] _
      (mapRingHom G (algebraMap ℤ_[p] ℚ_[p]) x))) := by
  classical
  have : Fintype G := Fintype.ofFinite G
  have : FiniteDimensional (ZMod p) (MonoidAlgebra (ZMod p) G) :=
    Module.Finite.of_basis (MonoidAlgebra.basis _ _)
  have : FiniteDimensional ℚ_[p] (MonoidAlgebra ℚ_[p] G) :=
    Module.Finite.of_basis (MonoidAlgebra.basis _ _)
  set π := mapRingHom G (PadicInt.toZMod (p := p)) with hπdef
  set ι := mapRingHom G (algebraMap ℤ_[p] ℚ_[p]) with hιdef
  have hπ : Function.Surjective π := by
    intro z
    induction z using MonoidAlgebra.induction_linear with
    | zero => exact ⟨0, map_zero _⟩
    | add z₁ z₂ h₁ h₂ =>
      obtain ⟨a₁, rfl⟩ := h₁
      obtain ⟨a₂, rfl⟩ := h₂
      exact ⟨a₁ + a₂, map_add _ _ _⟩
    | single g r =>
      obtain ⟨s, rfl⟩ := ZMod.ringHom_surjective (PadicInt.toZMod (p := p)) r
      exact ⟨single g s, by simp [π]⟩
  have hι : Function.Injective ι := by
    intro a a' h
    ext g
    have := congrArg (fun z ↦ z.coeff g) h
    simp only [ι, coeff_mapRingHom] at this
    exact IsFractionRing.injective ℤ_[p] ℚ_[p] this
  have hπsmul : ∀ (a : ℤ_[p]) (z : MonoidAlgebra ℤ_[p] G),
      π (a • z) = PadicInt.toZMod a • π z := by
    intro a z
    ext g
    simp [π]
  have hιsmul : ∀ (a : ℤ_[p]) (z : MonoidAlgebra ℤ_[p] G), ι (a • z) = (a : ℚ_[p]) • ι z := by
    intro a z
    ext g
    simp [ι]
  set L := LinearMap.range (Algebra.lmul (ZMod p) _ (π x))
  let bas := Module.finBasis (ZMod p) L
  have hw : ∀ i, ∃ v, π x * π v = (bas i : MonoidAlgebra (ZMod p) G) := by
    intro i
    obtain ⟨w, hw⟩ := LinearMap.mem_range.1 (bas i).2
    obtain ⟨v, rfl⟩ := hπ w
    refine ⟨v, ?_⟩
    simpa only [Algebra.coe_lmul_eq_mul, LinearMap.mul_apply'] using hw
  choose v hv using hw
  let f : Fin (finrank (ZMod p) L) → LinearMap.range (Algebra.lmul ℚ_[p] _ (ι x)) :=
    fun i ↦ ⟨ι x * ι (v i), LinearMap.mem_range.2 ⟨ι (v i), by
      simp only [Algebra.coe_lmul_eq_mul, LinearMap.mul_apply']⟩⟩
  have hf : LinearIndependent ℚ_[p] f := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    by_contra hne
    push Not at hne
    obtain ⟨i₁, hi₁⟩ := hne
    obtain ⟨i₀, -, hmax⟩ :=
      Finset.exists_max_image Finset.univ (fun i ↦ ‖c i‖) ⟨i₁, Finset.mem_univ _⟩
    have hc₀ : c i₀ ≠ 0 := by
      intro h0
      have := hmax i₁ (Finset.mem_univ _)
      rw [h0, norm_zero] at this
      exact hi₁ (norm_le_zero_iff.1 this)
    -- the coefficients divided by the one of largest norm are integral
    let a : Fin (finrank (ZMod p) L) → ℤ_[p] := fun i ↦ ⟨c i / c i₀, by
      rw [norm_div, div_le_one (norm_pos_iff.2 hc₀)]
      exact hmax i (Finset.mem_univ _)⟩
    have ha₀ : a i₀ = 1 := by
      apply Subtype.ext
      change c i₀ / c i₀ = ((1 : ℤ_[p]) : ℚ_[p])
      rw [div_self hc₀, PadicInt.coe_one]
    have hc' : ∑ i, c i • (ι x * ι (v i)) = 0 := by
      have := congrArg Subtype.val hc
      simp only [Submodule.coe_sum, Submodule.coe_smul, Submodule.coe_zero, f] at this
      exact this
    have hrel : ∑ i, a i • (x * v i) = 0 := by
      apply hι
      rw [map_sum, map_zero]
      calc ∑ i, ι (a i • (x * v i)) = ∑ i, (c i₀)⁻¹ • (c i • (ι x * ι (v i))) := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [hιsmul, map_mul, smul_smul]
            congr 1
            exact div_eq_inv_mul _ _
        _ = (c i₀)⁻¹ • ∑ i, c i • (ι x * ι (v i)) := (Finset.smul_sum ..).symm
        _ = 0 := by rw [hc', smul_zero]
    have hred : ∑ i, PadicInt.toZMod (a i) • (bas i : MonoidAlgebra (ZMod p) G) = 0 := by
      have := congrArg π hrel
      rw [map_sum, map_zero] at this
      rw [← this]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [hπsmul, map_mul, hv]
    have hli := bas.linearIndependent.map' L.subtype (Submodule.ker_subtype L)
    rw [Fintype.linearIndependent_iff] at hli
    have := hli _ hred i₀
    rw [ha₀, map_one] at this
    exact one_ne_zero this
  simpa using hf.fintype_card_le_finrank

end Lattice

namespace PartI

section Powerful

variable {p : ℕ} [hp : Fact p.Prime] {P : Type*} [Group P] [TopologicalSpace P]
  [IsTopologicalGroup P]

omit hp in
/-- The closed power subgroups `P^(p^j)` decrease with `j`. -/
theorem powerSubgroup_pow_le_pow {i j : ℕ} (hij : i ≤ j) :
    powerSubgroup P (p ^ j) ≤ powerSubgroup P (p ^ i) := by
  refine Subgroup.topologicalClosure_mono (Subgroup.closure_mono ?_)
  rintro _ ⟨x, rfl⟩
  exact ⟨x ^ p ^ (j - i), by rw [← pow_mul, ← pow_add, Nat.sub_add_cancel hij]⟩

open scoped commutatorElement in
/-- **The generators commute modulo the cube of the augmentation ideal.** In the group algebra
over `𝔽_p` of a finite quotient of a powerful pro-`p` group, `(x - 1) (y - 1)` and
`(y - 1) (x - 1)` agree modulo the cube of the augmentation ideal. Indeed their difference is
`([x, y] - 1) y x`, commutators lie in `P^p` (in `P^4` if `p = 2`), and `z^q - 1 = (z - 1)^q` in
characteristic `p`. This makes the associated graded ring in draft Lemma 5.2 (`lem:approx`,
splitglobal.tex l.256–261) commutative. -/
theorem commutator_mem_augmentationIdeal_pow_three (hP : IsPowerful p P)
    (U : OpenNormalSubgroup P) (x y : P ⧸ U.toSubgroup) :
    (of (ZMod p) _ x - 1) * (of (ZMod p) _ y - 1) - (of (ZMod p) _ y - 1) * (of (ZMod p) _ x - 1) ∈
      augmentationIdeal (ZMod p) (P ⧸ U.toSubgroup) ^ 3 := by
  obtain ⟨x', rfl⟩ := QuotientGroup.mk_surjective x
  obtain ⟨y', rfl⟩ := QuotientGroup.mk_surjective y
  set G := P ⧸ U.toSubgroup
  set I := augmentationIdeal (ZMod p) G
  have : CharP (MonoidAlgebra (ZMod p) G) p := charP_of_injective_algebraMap' (ZMod p) p
  -- the subgroup of the `g` with `g - 1 ∈ I ^ 3`
  let D : Subgroup G :=
    { carrier := {g | of (ZMod p) G g - 1 ∈ I ^ 3}
      one_mem' := by
        show of (ZMod p) G 1 - 1 ∈ I ^ 3
        rw [map_one, sub_self]
        exact zero_mem _
      mul_mem' := fun {g h} hg hh ↦ by
        have hg' : of (ZMod p) G g - 1 ∈ I ^ 3 := hg
        have hh' : of (ZMod p) G h - 1 ∈ I ^ 3 := hh
        have e : of (ZMod p) G (g * h) - 1 =
            (of (ZMod p) G g - 1) * of (ZMod p) G h + (of (ZMod p) G h - 1) := by
          simp only [map_mul, sub_mul, one_mul]
          abel
        show of (ZMod p) G (g * h) - 1 ∈ I ^ 3
        rw [e]
        exact add_mem (Ideal.mul_mem_right _ _ hg') hh'
      inv_mem' := fun {g} hg ↦ by
        have hg' : of (ZMod p) G g - 1 ∈ I ^ 3 := hg
        have e : of (ZMod p) G g⁻¹ - 1 = -(of (ZMod p) G g⁻¹ * (of (ZMod p) G g - 1)) := by
          rw [mul_sub, ← map_mul (of (ZMod p) G), inv_mul_cancel, map_one, mul_one, neg_sub]
        show of (ZMod p) G g⁻¹ - 1 ∈ I ^ 3
        rw [e]
        exact neg_mem (Ideal.mul_mem_left _ _ hg') }
  -- its preimage in `P` is open, hence closed, and contains the `q`-th powers
  let H : Subgroup P := D.comap (QuotientGroup.mk' U.toSubgroup)
  have hUH : U.toSubgroup ≤ H := fun u hu ↦ by
    have hu1 : (QuotientGroup.mk' U.toSubgroup u : G) = 1 := (QuotientGroup.eq_one_iff u).2 hu
    change of (ZMod p) G (QuotientGroup.mk' U.toSubgroup u) - 1 ∈ I ^ 3
    rw [hu1, map_one, sub_self]
    exact zero_mem _
  have hH : IsClosed (H : Set P) :=
    Subgroup.isClosed_of_isOpen _ (Subgroup.isOpen_mono hUH U.isOpen)
  obtain ⟨e, he, h3⟩ : ∃ e : ℕ, (if p = 2 then 4 else p) = p ^ e ∧ 3 ≤ p ^ e := by
    by_cases h2 : p = 2
    · exact ⟨2, by simp [h2], by simp [h2]⟩
    · refine ⟨1, by simp [h2], ?_⟩
      have := hp.out.two_le
      rw [pow_one]
      omega
  have hpow : powerSubgroup P (p ^ e) ≤ H := by
    refine Subgroup.topologicalClosure_minimal _ ((Subgroup.closure_le _).2 ?_) hH
    rintro _ ⟨z, rfl⟩
    change of (ZMod p) G (QuotientGroup.mk' U.toSubgroup (z ^ p ^ e)) - 1 ∈ I ^ 3
    have hchar := sub_pow_char_pow_of_commute (p := p) (n := e)
      (Commute.one_right (of (ZMod p) G (QuotientGroup.mk' U.toSubgroup z)))
    rw [one_pow] at hchar
    rw [map_pow, map_pow, ← hchar]
    exact Ideal.pow_le_pow_right h3 (Ideal.pow_mem_pow (of_sub_one_mem_augmentationIdeal _) _)
  have hc : ⁅x', y'⁆ ∈ H := hpow (he ▸ hP.2
    (Subgroup.commutator_mem_commutator (Subgroup.mem_top x') (Subgroup.mem_top y')))
  have hc' : of (ZMod p) G ⁅(x' : G), (y' : G)⁆ - 1 ∈ I ^ 3 := by
    have := Subgroup.mem_comap.1 hc
    rwa [map_commutatorElement] at this
  have e : (of (ZMod p) G x' - 1) * (of (ZMod p) G y' - 1) -
      (of (ZMod p) G y' - 1) * (of (ZMod p) G x' - 1) =
      (of (ZMod p) G ⁅(x' : G), (y' : G)⁆ - 1) * of (ZMod p) G ((y' : G) * x') := by
    have h1 : of (ZMod p) G ⁅(x' : G), (y' : G)⁆ * of (ZMod p) G ((y' : G) * x') =
        of (ZMod p) G x' * of (ZMod p) G y' := by
      rw [← map_mul, ← map_mul, commutatorElement_def]
      congr 1
      group
    rw [sub_mul (of (ZMod p) G ⁅(x' : G), (y' : G)⁆), h1, one_mul, map_mul]
    simp only [sub_mul, mul_sub, one_mul, mul_one]
    abel
  rw [e]
  exact Ideal.mul_mem_right _ _ hc'

end Powerful

section Uniform

variable {p : ℕ} [hp : Fact p.Prime] {P : Type*} [Group P] [TopologicalSpace P]
  [IsTopologicalGroup P]

/-- A finite level of a uniform group of dimension `d` is generated by `d` elements: the images
of a smallest topological generating set. -/
theorem exists_closure_range_eq_top (hP : IsUniform p P) (U : OpenNormalSubgroup P) :
    ∃ x : Fin (Standard.uniformDimension P) → P ⧸ U.toSubgroup,
      Subgroup.closure (Set.range x) = ⊤ := by
  obtain ⟨g, hg⟩ := Standard.exists_uniformDimension_generators hP
  refine ⟨fun i ↦ QuotientGroup.mk (g i), ?_⟩
  rw [eq_top_iff]
  rintro q -
  obtain ⟨g', rfl⟩ := QuotientGroup.mk_surjective q
  obtain ⟨s, hs, hsU⟩ := hg.exists_mem_open (U.isOpen.preimage (continuous_const_mul g'⁻¹))
    ⟨g', show g'⁻¹ * g' ∈ U.toSubgroup by
      rw [inv_mul_cancel]
      exact U.toSubgroup.one_mem⟩
  have hmk : (QuotientGroup.mk s : P ⧸ U.toSubgroup) = QuotientGroup.mk g' := by
    rw [QuotientGroup.eq]
    have := U.toSubgroup.inv_mem (show g'⁻¹ * s ∈ U.toSubgroup from hsU)
    rwa [mul_inv_rev, inv_inv] at this
  rw [← hmk]
  have hmap : (Subgroup.closure (Set.range g)).map (QuotientGroup.mk' U.toSubgroup) ≤
      Subgroup.closure (Set.range fun i ↦ (QuotientGroup.mk (g i) : P ⧸ U.toSubgroup)) := by
    rw [MonoidHom.map_closure]
    refine Subgroup.closure_mono ?_
    rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
    exact ⟨i, rfl⟩
  exact hmap (Subgroup.mem_map_of_mem _ hs)

/-- **Draft Lemma 5.2: the truncated polynomial graded ring** (splitglobal.tex l.256–263,
`lem:approx`), for a finite `p`-group `G` generated by `x_0, …, x_(d-1)` with `x_i^(p^j) = 1`,
whose elements `x_i - 1` commute modulo the cube of the augmentation ideal `I` of `𝔽_p[G]`. For
every `n`, `I^n` is spanned by the ordered monomials `(x_0 - 1)^(γ_0) ⋯ (x_(d-1) - 1)^(γ_(d-1))`
with all `γ_i < p^j` and `γ_0 + ⋯ + γ_(d-1) ≥ n`.

The draft: "In the finite quotient the corresponding graded ring is the truncated polynomial
ring with the `p^j`-th powers of these variables zero. There is a surjection from this truncated
ring by the generator relations". The classes of the `x_i - 1` span `I/I^2`, they commute
modulo `I^3` and `(x_i - 1)^(p^j) = 0`, so the ordered monomials of degree `n` span `I^n` modulo
`I^(n+1)`; since `I` is nilpotent (`Standard.augmentationIdeal_nilpotent`), they span `I^n`. -/
theorem augmentationIdeal_pow_eq_span_of_generators {G : Type*} [Group G] [Finite G]
    (hG : IsPGroup p G) {d : ℕ} (x : Fin d → G) (hx : Subgroup.closure (Set.range x) = ⊤)
    (j : ℕ) (hxj : ∀ i, x i ^ p ^ j = 1)
    (hcomm : ∀ i i', (of (ZMod p) G (x i) - 1) * (of (ZMod p) G (x i') - 1) -
      (of (ZMod p) G (x i') - 1) * (of (ZMod p) G (x i) - 1) ∈ augmentationIdeal (ZMod p) G ^ 3) :
    ∀ n : ℕ, (augmentationIdeal (ZMod p) G ^ n).restrictScalars (ZMod p) =
      Submodule.span (ZMod p) (orderedMonomial (fun i ↦ of (ZMod p) G (x i) - 1) ''
        {γ | (∀ i, γ i < p ^ j) ∧ n ≤ ∑ i, γ i}) := by
  classical
  set I := augmentationIdeal (ZMod p) G
  have : CharP (MonoidAlgebra (ZMod p) G) p := charP_of_injective_algebraMap' (ZMod p) p
  set y : Fin d → MonoidAlgebra (ZMod p) G := fun i ↦ of (ZMod p) G (x i) - 1
  let F : ℕ → Submodule (ZMod p) (MonoidAlgebra (ZMod p) G) :=
    fun n ↦ (I ^ n).restrictScalars (ZMod p)
  let W : ℕ → Submodule (ZMod p) (MonoidAlgebra (ZMod p) G) := fun n ↦
    Submodule.span (ZMod p) (orderedMonomial y '' {γ | (∀ i, γ i < p ^ j) ∧ n ≤ ∑ i, γ i})
  change ∀ n, F n = W n
  have hmul : ∀ {m n : ℕ} {a b : MonoidAlgebra (ZMod p) G},
      a ∈ F m → b ∈ F n → a * b ∈ F (m + n) := fun {m n a b} ha hb ↦ by
    have ha' : a ∈ I ^ m := ha
    have hb' : b ∈ I ^ n := hb
    change a * b ∈ I ^ (m + n)
    rw [Ideal.IsTwoSided.pow_add]
    exact Ideal.mul_mem_mul ha' hb'
  have hFanti : ∀ {m n : ℕ}, m ≤ n → F n ≤ F m := fun {m n} hmn z hz ↦
    Ideal.pow_le_pow_right (I := I) hmn (show z ∈ I ^ n from hz)
  have h1 : (1 : MonoidAlgebra (ZMod p) G) ∈ F 0 := by
    change (1 : MonoidAlgebra (ZMod p) G) ∈ I ^ 0
    rw [Submodule.pow_zero, Ideal.one_eq_top]
    exact Submodule.mem_top
  have hI : ∀ g : G, of (ZMod p) G g - 1 ∈ F 1 := fun g ↦ by
    change _ ∈ I ^ 1
    rw [Submodule.pow_one]
    exact of_sub_one_mem_augmentationIdeal g
  have hy : ∀ i, y i ∈ F 1 := fun i ↦ hI (x i)
  have hmono := orderedMonomial_mul_sub_mem hmul h1 y hy hcomm
  -- `(x_i - 1)^(p^j) = 0`, so ordered monomials with a large exponent vanish
  have htrunc : ∀ i, y i ^ p ^ j = 0 := by
    intro i
    have hchar := sub_pow_char_pow_of_commute (p := p) (n := j)
      (Commute.one_right (of (ZMod p) G (x i)))
    rw [one_pow] at hchar
    show (of (ZMod p) G (x i) - 1) ^ p ^ j = 0
    rw [hchar, ← map_pow, hxj i, map_one, sub_self]
  have hWmono : ∀ γ : Fin d → ℕ, orderedMonomial y γ ∈ W (∑ i, γ i) := by
    intro γ
    by_cases hγ : ∀ i, γ i < p ^ j
    · exact Submodule.subset_span ⟨γ, ⟨hγ, le_rfl⟩, rfl⟩
    · push Not at hγ
      obtain ⟨i, hi⟩ := hγ
      have h0 : orderedMonomial y γ = 0 := by
        refine List.prod_eq_zero (List.mem_ofFn.2 ⟨i, ?_⟩)
        show y i ^ γ i = 0
        rw [← Nat.sub_add_cancel hi, pow_add, htrunc, mul_zero]
      rw [h0]
      exact zero_mem _
  have hWanti : ∀ {m n : ℕ}, m ≤ n → W n ≤ W m := fun hmn ↦
    Submodule.span_mono (Set.image_mono fun γ hγ ↦ ⟨hγ.1, hmn.trans hγ.2⟩)
  have hWF : ∀ n, W n ≤ F n := fun n ↦ Submodule.span_le.2 (by
    rintro _ ⟨γ, ⟨-, hγ⟩, rfl⟩
    show orderedMonomial y γ ∈ F n
    exact hFanti hγ (orderedMonomial_mem hmul h1 y hy γ))
  -- `F 0 ≤ W 0 ⊔ F 1`: split off the augmentation
  have hstep0 : F 0 ≤ W 0 ⊔ F 1 := by
    intro a _
    have h1W : (1 : MonoidAlgebra (ZMod p) G) ∈ W 0 := by
      simpa using hWmono 0
    refine Submodule.mem_sup.2 ⟨MonoidAlgebra.lift (ZMod p) (ZMod p) G 1 a • 1,
      Submodule.smul_mem _ _ h1W, a - MonoidAlgebra.lift (ZMod p) (ZMod p) G 1 a • 1, ?_,
      by abel⟩
    change _ ∈ I ^ 1
    rw [Submodule.pow_one]
    change _ ∈ RingHom.ker (MonoidAlgebra.lift (ZMod p) (ZMod p) G 1)
    simp
  -- `F 1 ≤ W 1 ⊔ F 2`: the `g - 1` with `g` in the subgroup generated by the `x_i`
  have hstep1 : F 1 ≤ W 1 ⊔ F 2 := by
    let S : Subgroup G :=
      { carrier := {g | of (ZMod p) G g - 1 ∈ W 1 ⊔ F 2}
        one_mem' := by
          show of (ZMod p) G 1 - 1 ∈ W 1 ⊔ F 2
          rw [map_one, sub_self]
          exact zero_mem _
        mul_mem' := fun {g h} hg hh ↦ by
          have hg' : of (ZMod p) G g - 1 ∈ W 1 ⊔ F 2 := hg
          have hh' : of (ZMod p) G h - 1 ∈ W 1 ⊔ F 2 := hh
          have e : of (ZMod p) G (g * h) - 1 = (of (ZMod p) G g - 1) + (of (ZMod p) G h - 1) +
              (of (ZMod p) G g - 1) * (of (ZMod p) G h - 1) := by
            simp only [map_mul, sub_mul, mul_sub, one_mul, mul_one]
            abel
          show of (ZMod p) G (g * h) - 1 ∈ W 1 ⊔ F 2
          rw [e]
          exact add_mem (add_mem hg' hh') (Submodule.mem_sup_right (hmul (hI g) (hI h)))
        inv_mem' := fun {g} hg ↦ by
          have hg' : of (ZMod p) G g - 1 ∈ W 1 ⊔ F 2 := hg
          have hinv : of (ZMod p) G g⁻¹ * of (ZMod p) G g = 1 := by
            rw [← map_mul, inv_mul_cancel, map_one]
          have e : of (ZMod p) G g⁻¹ - 1 = -(of (ZMod p) G g - 1) -
              (of (ZMod p) G g⁻¹ - 1) * (of (ZMod p) G g - 1) := by
            simp only [sub_mul, mul_sub, hinv, mul_one, one_mul]
            abel
          show of (ZMod p) G g⁻¹ - 1 ∈ W 1 ⊔ F 2
          rw [e]
          exact sub_mem (neg_mem hg') (Submodule.mem_sup_right (hmul (hI g⁻¹) (hI g))) }
    have hStop : S = ⊤ := by
      rw [eq_top_iff, ← hx, Subgroup.closure_le]
      rintro _ ⟨i, rfl⟩
      show y i ∈ W 1 ⊔ F 2
      refine Submodule.mem_sup_left ?_
      have := hWmono (Pi.single i 1)
      rwa [orderedMonomial_single, pow_one, Finset.sum_pi_single', ite_eq_left (Finset.mem_univ i)]
        at this
    have hS : ∀ g : G, of (ZMod p) G g - 1 ∈ W 1 ⊔ F 2 := fun g ↦ by
      have hg : g ∈ S := hStop ▸ Subgroup.mem_top g
      exact hg
    have key : ∀ b : MonoidAlgebra (ZMod p) G,
        b - MonoidAlgebra.lift (ZMod p) (ZMod p) G 1 b • 1 ∈ W 1 ⊔ F 2 := by
      intro b
      induction b using MonoidAlgebra.induction_linear with
      | zero => simp
      | add b₁ b₂ h₁ h₂ =>
        have e : b₁ + b₂ - MonoidAlgebra.lift (ZMod p) (ZMod p) G 1 (b₁ + b₂) • 1 =
            (b₁ - MonoidAlgebra.lift (ZMod p) (ZMod p) G 1 b₁ • 1) +
            (b₂ - MonoidAlgebra.lift (ZMod p) (ZMod p) G 1 b₂ • 1) := by
          rw [map_add, add_smul]
          abel
        rw [e]
        exact add_mem h₁ h₂
      | single g r =>
        have e : single g r - MonoidAlgebra.lift (ZMod p) (ZMod p) G 1 (single g r) • 1 =
            r • (of (ZMod p) G g - 1) := by
          simp [MonoidAlgebra.lift_single, smul_sub, MonoidAlgebra.smul_single']
        rw [e]
        exact Submodule.smul_mem _ _ (hS g)
    intro a ha
    have hε : MonoidAlgebra.lift (ZMod p) (ZMod p) G 1 a = 0 := by
      have ha' : a ∈ I ^ 1 := ha
      rw [Submodule.pow_one] at ha'
      exact RingHom.mem_ker.1 ha'
    simpa [hε] using key a
  -- `F n ≤ W n ⊔ F (n + 1)` for all `n`
  have hstep : ∀ n, F n ≤ W n ⊔ F (n + 1) := by
    intro n
    induction n with
    | zero => exact hstep0
    | succ n ih =>
      intro a ha
      have ha' : a ∈ I ^ n * I := by
        have : a ∈ I ^ (n + 1) := ha
        rwa [Submodule.pow_succ] at this
      refine Submodule.mul_induction_on ha' (fun r hr s hs ↦ ?_)
        (fun u v hu hv ↦ add_mem hu hv)
      have hr' : r ∈ F n := hr
      have hs' : s ∈ F 1 := by
        change s ∈ I ^ 1
        rwa [Submodule.pow_one]
      obtain ⟨w, hw, f, hf, rfl⟩ := Submodule.mem_sup.1 (ih hr')
      obtain ⟨w', hw', f', hf', rfl⟩ := Submodule.mem_sup.1 (hstep1 hs')
      rw [add_mul, mul_add, mul_add]
      refine add_mem (add_mem ?_ ?_) (add_mem ?_ ?_)
      · -- the product of two spans of ordered monomials
        have hWW : W n * W 1 ≤ W (n + 1) ⊔ F (n + 1 + 1) := by
          show Submodule.span (ZMod p) _ * Submodule.span (ZMod p) _ ≤ _
          rw [Submodule.span_mul_span, Submodule.span_le]
          rintro _ ⟨_, ⟨α, ⟨-, hα⟩, rfl⟩, _, ⟨β, ⟨-, hβ⟩, rfl⟩, rfl⟩
          have e : orderedMonomial y α * orderedMonomial y β = orderedMonomial y (α + β) +
              (orderedMonomial y α * orderedMonomial y β - orderedMonomial y (α + β)) := by
            abel
          show orderedMonomial y α * orderedMonomial y β ∈ W (n + 1) ⊔ F (n + 1 + 1)
          rw [e]
          refine add_mem (Submodule.mem_sup_left ?_) (Submodule.mem_sup_right ?_)
          · refine hWanti ?_ (hWmono (α + β))
            simp only [Pi.add_apply, Finset.sum_add_distrib]
            omega
          · exact hFanti (by omega) (hmono α β)
        exact hWW (Submodule.mul_mem_mul hw hw')
      · exact Submodule.mem_sup_right (show w * f' ∈ F (n + 2) from hmul (hWF n hw) hf')
      · exact Submodule.mem_sup_right (hmul hf (hWF 1 hw'))
      · exact Submodule.mem_sup_right
          (hFanti (show n + 1 + 1 ≤ n + 1 + 2 by omega) (hmul hf hf'))
  have hiter : ∀ m n, F n ≤ W n ⊔ F (n + m) := by
    intro m
    induction m with
    | zero => exact fun n ↦ le_sup_right
    | succ m ih =>
      intro n
      calc F n ≤ W n ⊔ F (n + m) := ih n
        _ ≤ W n ⊔ (W (n + m) ⊔ F (n + m + 1)) := sup_le_sup_left (hstep _) _
        _ = W n ⊔ F (n + (m + 1)) := by
          rw [← sup_assoc, sup_eq_left.2 (hWanti (Nat.le_add_right n m)), Nat.add_assoc]
  -- the augmentation ideal is nilpotent
  obtain ⟨N, hN⟩ := Standard.augmentationIdeal_nilpotent (p := p) (Q := G) hG
  have hnil : I ^ N = ⊥ := hN
  intro n
  refine le_antisymm ?_ (hWF n)
  have h := hiter N n
  have hbot : F (n + N) = ⊥ := by
    rw [eq_bot_iff]
    intro z hz
    have hz' : z ∈ I ^ N := Ideal.pow_le_pow_right (I := I)
      (Nat.le_add_left N n) (show z ∈ I ^ (n + N) from hz)
    rw [hnil, Ideal.mem_bot] at hz'
    rw [hz']
    exact zero_mem _
  rwa [hbot, sup_bot_eq] at h

/-- **Draft Lemma 5.2: the truncated polynomial graded ring of a finite level**
(splitglobal.tex l.256–263, `lem:approx`). Let `P` be a uniform pro-`p` group of dimension `d`
and `U = P^(p^j)`. There are generators `x_0, …, x_(d-1)` of `P/U` such that for every `n` the
`n`-th power of the augmentation ideal of `𝔽_p[P/U]` is spanned by the ordered monomials
`(x_0 - 1)^(γ_0) ⋯ (x_(d-1) - 1)^(γ_(d-1))` with all `γ_i < p^j` and `γ_0 + ⋯ + γ_(d-1) ≥ n`:
the images of generators of `P` satisfy `x_i^(p^j) = 1` and commute modulo the cube of the
augmentation ideal (`commutator_mem_augmentationIdeal_pow_three`). -/
theorem exists_augmentationIdeal_pow_eq_span (hP : IsUniform p P) (j : ℕ)
    (U : OpenNormalSubgroup P) (hU : U.toSubgroup = powerSubgroup P (p ^ j)) :
    ∃ x : Fin (Standard.uniformDimension P) → P ⧸ U.toSubgroup, ∀ n : ℕ,
      (augmentationIdeal (ZMod p) (P ⧸ U.toSubgroup) ^ n).restrictScalars (ZMod p) =
        Submodule.span (ZMod p) (orderedMonomial (fun i ↦ of (ZMod p) _ (x i) - 1) ''
          {γ | (∀ i, γ i < p ^ j) ∧ n ≤ ∑ i, γ i}) := by
  have : CompactSpace P := hP.1.1.1
  have : Finite (P ⧸ U.toSubgroup) := Subgroup.quotient_finite_of_isOpen _ U.isOpen
  obtain ⟨x, hx⟩ := exists_closure_range_eq_top hP U
  refine ⟨x, augmentationIdeal_pow_eq_span_of_generators (hP.1.1.2.2.2 U) x hx j (fun i ↦ ?_)
    (fun i i' ↦ commutator_mem_augmentationIdeal_pow_three hP.1 U (x i) (x i'))⟩
  obtain ⟨x', hx'⟩ := QuotientGroup.mk_surjective (x i)
  have h : x' ^ p ^ j ∈ Subgroup.closure {g : P | ∃ z : P, z ^ p ^ j = g} :=
    Subgroup.subset_closure ⟨x', rfl⟩
  have hmem : x' ^ p ^ j ∈ U.toSubgroup := by
    rw [hU]
    exact Subgroup.le_topologicalClosure _ h
  rw [← hx', ← QuotientGroup.mk_pow]
  exact (QuotientGroup.eq_one_iff _).2 hmem

/-- The `𝔽_p`-dimension of the group algebra of the finite level `P/P^(p^j)` of a uniform group
of dimension `d` is `p^(j d)` (`Standard.uniform_power_index`). -/
theorem finrank_monoidAlgebra_uniformLevel (hP : IsUniform p P) {j : ℕ}
    {U : OpenNormalSubgroup P} (hU : U.toSubgroup = powerSubgroup P (p ^ j))
    {k : Type*} [Field k] :
    finrank k (MonoidAlgebra k (P ⧸ U.toSubgroup)) = p ^ (j * Standard.uniformDimension P) := by
  have : CompactSpace P := hP.1.1.1
  have : Finite (P ⧸ U.toSubgroup) := Subgroup.quotient_finite_of_isOpen _ U.isOpen
  have : Fintype (P ⧸ U.toSubgroup) := Fintype.ofFinite _
  rw [finrank_eq_card_basis (MonoidAlgebra.basis _ k), ← Nat.card_eq_fintype_card]
  change U.toSubgroup.index = _
  rw [hU]
  exact Standard.uniform_power_index p P hP j

/-- **Draft Lemma 5.2, the rank bound modulo `p`** (splitglobal.tex l.263–268, `lem:approx`).
If `a ∈ 𝔽_p[P/P^(p^j)]` is not in the `(t+1)`-st power of the augmentation ideal, then
multiplication by `a` has rank at least `(p^j - t)^d`, where `d = dim P`: "If the initial form of
`b̄` has degree `t`, multiplication by it is injective on the span of the monomials with all
exponents `< p^j - t`. No term of the product is lost to truncation there." The ordered monomials
with exponents `< p^j` form a basis, since they span and their number is `p^(j d) = [P : P_j]`. -/
theorem pow_sub_le_finrank_range_lmul_of_not_mem (hP : IsUniform p P) {j : ℕ}
    {U : OpenNormalSubgroup P} (hU : U.toSubgroup = powerSubgroup P (p ^ j)) {t : ℕ}
    {a : MonoidAlgebra (ZMod p) (P ⧸ U.toSubgroup)}
    (ha : a ∉ augmentationIdeal (ZMod p) (P ⧸ U.toSubgroup) ^ (t + 1)) :
    (p ^ j - t) ^ Standard.uniformDimension P ≤
      finrank (ZMod p) (LinearMap.range (Algebra.lmul (ZMod p) _ a)) := by
  classical
  have : CompactSpace P := hP.1.1.1
  have : Finite (P ⧸ U.toSubgroup) := Subgroup.quotient_finite_of_isOpen _ U.isOpen
  have : FiniteDimensional (ZMod p) (MonoidAlgebra (ZMod p) (P ⧸ U.toSubgroup)) :=
    Module.Finite.of_basis (MonoidAlgebra.basis _ _)
  obtain ⟨x, hx⟩ := exists_augmentationIdeal_pow_eq_span hP j U hU
  set I := augmentationIdeal (ZMod p) (P ⧸ U.toSubgroup)
  let F : ℕ → Submodule (ZMod p) (MonoidAlgebra (ZMod p) (P ⧸ U.toSubgroup)) :=
    fun n ↦ (I ^ n).restrictScalars (ZMod p)
  set y : Fin (Standard.uniformDimension P) → MonoidAlgebra (ZMod p) (P ⧸ U.toSubgroup) :=
    fun i ↦ of (ZMod p) _ (x i) - 1
  have hmul : ∀ {m n : ℕ} {a b : MonoidAlgebra (ZMod p) (P ⧸ U.toSubgroup)},
      a ∈ F m → b ∈ F n → a * b ∈ F (m + n) := fun {m n a b} ha hb ↦ by
    change a * b ∈ I ^ (m + n)
    rw [Ideal.IsTwoSided.pow_add]
    exact Ideal.mul_mem_mul ha hb
  have htop : F 0 = ⊤ := by
    change (I ^ 0).restrictScalars (ZMod p) = ⊤
    rw [Submodule.pow_zero, Ideal.one_eq_top, Submodule.restrictScalars_top]
  have h1 : (1 : MonoidAlgebra (ZMod p) (P ⧸ U.toSubgroup)) ∈ F 0 := by
    rw [htop]
    exact Submodule.mem_top
  have hy : ∀ i, y i ∈ F 1 := fun i ↦ by
    change y i ∈ I ^ 1
    rw [Submodule.pow_one]
    exact of_sub_one_mem_augmentationIdeal _
  have hcomm : ∀ i i', y i * y i' - y i' * y i ∈ F 3 := fun i i' ↦
    commutator_mem_augmentationIdeal_pow_three hP.1 U (x i) (x i')
  have hli : LinearIndependent (ZMod p)
      fun γ : Fintype.piFinset (fun _ : Fin (Standard.uniformDimension P) ↦
        Finset.range (p ^ j)) ↦ orderedMonomial y γ := by
    refine linearIndependent_of_top_le_span_of_card_eq_finrank ?_ ?_
    · rw [← htop]
      change (I ^ 0).restrictScalars (ZMod p) ≤ _
      rw [hx 0]
      refine Submodule.span_mono ?_
      rintro _ ⟨γ, ⟨hγ, -⟩, rfl⟩
      exact ⟨⟨γ, Fintype.mem_piFinset.2 fun i ↦ Finset.mem_range.2 (hγ i)⟩, rfl⟩
    · rw [finrank_monoidAlgebra_uniformLevel hP hU, Fintype.card_coe, Fintype.card_piFinset]
      simp only [Finset.card_range, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      rw [← pow_mul]
  exact pow_sub_le_finrank_range_lmul_of_basis (F := F) hmul htop y hx hli
    (orderedMonomial_mul_sub_mem hmul h1 y hy hcomm) ha

/-- **The augmentation ideal of a finite level is nilpotent**, of explicit order: by
`exists_augmentationIdeal_pow_eq_span`, the ordered monomials spanning its powers have degree at
most `d (p^j - 1)`. -/
theorem augmentationIdeal_pow_eq_bot (hP : IsUniform p P) {j : ℕ}
    {U : OpenNormalSubgroup P} (hU : U.toSubgroup = powerSubgroup P (p ^ j)) :
    augmentationIdeal (ZMod p) (P ⧸ U.toSubgroup) ^
      (Standard.uniformDimension P * (p ^ j - 1) + 1) = ⊥ := by
  obtain ⟨x, hx⟩ := exists_augmentationIdeal_pow_eq_span hP j U hU
  have hempty : {γ : Fin (Standard.uniformDimension P) → ℕ | (∀ i, γ i < p ^ j) ∧
      Standard.uniformDimension P * (p ^ j - 1) + 1 ≤ ∑ i, γ i} = ∅ := by
    ext γ
    simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false, not_and, not_le]
    intro hγ
    calc ∑ i, γ i ≤ ∑ _i : Fin (Standard.uniformDimension P), (p ^ j - 1) :=
          Finset.sum_le_sum fun i _ ↦ by have := hγ i; omega
      _ = Standard.uniformDimension P * (p ^ j - 1) := by simp
      _ < _ := Nat.lt_succ_self _
  have h := hx (Standard.uniformDimension P * (p ^ j - 1) + 1)
  rw [hempty, Set.image_empty, Submodule.span_empty] at h
  rw [eq_bot_iff]
  intro z hz
  have hz' : z ∈ (augmentationIdeal (ZMod p) (P ⧸ U.toSubgroup) ^
      (Standard.uniformDimension P * (p ^ j - 1) + 1)).restrictScalars (ZMod p) := hz
  rw [h, Submodule.mem_bot] at hz'
  rw [hz']
  exact zero_mem _

/-- An element of `ℤ_p[G]` whose reduction modulo `p` vanishes is divisible by `p`. -/
theorem exists_eq_p_smul_of_mapRingHom_toZMod_eq_zero {G : Type*} [Group G]
    {x : MonoidAlgebra ℤ_[p] G} (hx : mapRingHom G (PadicInt.toZMod (p := p)) x = 0) :
    ∃ y : MonoidAlgebra ℤ_[p] G, x = (p : ℤ_[p]) • y := by
  classical
  have h : ∀ g, ∃ c : ℤ_[p], x.coeff g = p * c := by
    intro g
    have hker : x.coeff g ∈ RingHom.ker (PadicInt.toZMod (p := p)) := by
      rw [RingHom.mem_ker]
      have := congrArg (fun z ↦ z.coeff g) hx
      simpa using this
    rw [PadicInt.ker_toZMod, PadicInt.maximalIdeal_eq_span_p, Ideal.mem_span_singleton] at hker
    exact hker
  choose f hf using h
  have hp0 : (p : ℤ_[p]) ≠ 0 := Nat.cast_ne_zero.2 hp.out.ne_zero
  refine ⟨ofCoeff (Finsupp.ofSupportFinite f ?_), ?_⟩
  · refine x.coeff.finite_support.subset fun g hg ↦ ?_
    rw [Function.mem_support] at hg ⊢
    rw [hf g]
    exact mul_ne_zero hp0 hg
  · ext g
    simp [hf g, Finsupp.ofSupportFinite_coe]

local notation "R" => TauCeti.completedGroupAlgebra ℤ_[p] P

/-- **Draft Lemma 5.2, the lower rank bound** (splitglobal.tex l.254–268, `lem:approx`). For a
uniform pro-`p` group `P` of dimension `d`, `U_j = P^(p^j)` and nonzero `b ∈ ℤ_p[[P]]`, there is
`t` such that multiplication by `b` on `ℚ_p[P/U_j]` has rank at least `(p^j - t)^d` for all
large `j`. Following the draft, write the projections of `b` as `p^v c_j` with `c_j` not
divisible by `p` at large levels ("divide out its maximal `p`-power and reduce modulo `p`"). The
reductions of the `c_j` are compatible and nonzero, hence lie outside the `(t+1)`-st power of the
augmentation ideal for `t = d (p^J - 1)` (`augmentationIdeal_pow_eq_bot`); then apply the rank
bound modulo `p` and lift it to `ℚ_p`. -/
theorem exists_pow_sub_le_finrank_range_lmul (hP : IsUniform p P)
    (U : ℕ → OpenNormalSubgroup P) (hU : ∀ j, (U j).toSubgroup = powerSubgroup P (p ^ j))
    {b : R} (hb : b ≠ 0) :
    ∃ t J : ℕ, ∀ j, J ≤ j → (p ^ j - t) ^ Standard.uniformDimension P ≤
      finrank ℚ_[p] (LinearMap.range (Algebra.lmul ℚ_[p] _
        (mapRingHom _ (algebraMap ℤ_[p] ℚ_[p])
          (TauCeti.completedGroupAlgebra.proj ℤ_[p] P (U j) b)))) := by
  classical
  have : CompactSpace P := hP.1.1.1
  have hp0 : (p : ℤ_[p]) ≠ 0 := Nat.cast_ne_zero.2 hp.out.ne_zero
  have hle : ∀ {i j : ℕ}, i ≤ j → U j ≤ U i := fun {i j} hij ↦ by
    show (U j).toSubgroup ≤ (U i).toSubgroup
    rw [hU, hU]
    exact powerSubgroup_pow_le_pow hij
  have hlevel : ∀ {i j : ℕ} (hij : i ≤ j),
      mapDomain (TauCeti.QuotientGroup.mapOfLE (hle hij))
        (TauCeti.completedGroupAlgebra.proj ℤ_[p] P (U j) b) =
        TauCeti.completedGroupAlgebra.proj ℤ_[p] P (U i) b :=
    fun hij ↦ TauCeti.completedGroupAlgebra.mapDomain_mapOfLE_proj (hle hij) b
  -- `b` is nonzero at some level
  obtain ⟨J₁, hJ₁⟩ : ∃ J, TauCeti.completedGroupAlgebra.proj ℤ_[p] P (U J) b ≠ 0 := by
    by_contra! h
    apply hb
    ext V
    obtain ⟨j, hj⟩ := Standard.powerLevels_cofinal hP.1.1 U hU V
    rw [← TauCeti.completedGroupAlgebra.mapDomain_mapOfLE_proj hj, h j, map_zero,
      mapDomain_zero]
  -- divisibility of the projections by powers of `p` passes to lower levels
  have hdvd_mono : ∀ {k i j : ℕ}, i ≤ j →
      (∃ c, TauCeti.completedGroupAlgebra.proj ℤ_[p] P (U j) b = ((p : ℤ_[p]) ^ k) • c) →
      ∃ c, TauCeti.completedGroupAlgebra.proj ℤ_[p] P (U i) b = ((p : ℤ_[p]) ^ k) • c := by
    rintro k i j hij ⟨c, hc⟩
    refine ⟨mapDomain (TauCeti.QuotientGroup.mapOfLE (hle hij)) c, ?_⟩
    rw [← hlevel hij, hc, mapDomain_smul]
  -- the maximal power of `p` dividing all projections
  have hex : ∃ k J, ¬ ∃ c, TauCeti.completedGroupAlgebra.proj ℤ_[p] P (U J) b =
      ((p : ℤ_[p]) ^ (k + 1)) • c := by
    obtain ⟨g, hg⟩ : ∃ g, (TauCeti.completedGroupAlgebra.proj ℤ_[p] P (U J₁) b).coeff g ≠ 0 := by
      by_contra! h
      exact hJ₁ (MonoidAlgebra.ext (Finsupp.ext h))
    refine ⟨((TauCeti.completedGroupAlgebra.proj ℤ_[p] P (U J₁) b).coeff g).valuation, J₁, ?_⟩
    rintro ⟨c, hc⟩
    have hmem := Ideal.mem_span_singleton.2 (dvd_mul_right
      ((p : ℤ_[p]) ^ (((TauCeti.completedGroupAlgebra.proj ℤ_[p] P (U J₁) b).coeff g).valuation
        + 1)) (c.coeff g))
    rw [← smul_eq_mul, ← Finsupp.smul_apply, ← coeff_smul, ← hc,
      PadicInt.mem_span_pow_iff_le_valuation _ hg] at hmem
    omega
  set v := Nat.find hex
  obtain ⟨J₀, hJ₀⟩ := Nat.find_spec hex
  have hdiv : ∀ j, ∃ c, TauCeti.completedGroupAlgebra.proj ℤ_[p] P (U j) b =
      ((p : ℤ_[p]) ^ v) • c := by
    intro j
    rcases Nat.eq_zero_or_pos v with hv | hv
    · exact ⟨_, by rw [hv, pow_zero, one_smul]⟩
    · have := Nat.find_min hex (show v - 1 < v by omega)
      push Not at this
      have := this j
      rwa [Nat.sub_add_cancel hv] at this
  choose c hc using hdiv
  -- the reductions of the primitive parts are compatible and nonzero at level `J₀`
  have hred : mapRingHom _ (PadicInt.toZMod (p := p)) (c J₀) ≠ 0 := by
    intro h0
    obtain ⟨c', hc'⟩ := exists_eq_p_smul_of_mapRingHom_toZMod_eq_zero h0
    exact hJ₀ ⟨c', by rw [hc, hc', smul_smul, ← pow_succ]⟩
  have hcompat : ∀ {j} (hj : J₀ ≤ j),
      mapDomain (TauCeti.QuotientGroup.mapOfLE (hle hj)) (c j) = c J₀ := by
    intro j hj
    have h := hlevel hj
    rw [hc, hc, mapDomain_smul] at h
    ext g
    have := congrArg (fun z ↦ z.coeff g) h
    simp only [coeff_smul, Finsupp.smul_apply, smul_eq_mul] at this
    exact mul_left_cancel₀ (pow_ne_zero _ hp0) this
  refine ⟨Standard.uniformDimension P * (p ^ J₀ - 1), J₀, fun j hj ↦ ?_⟩
  have : Finite (P ⧸ (U j).toSubgroup) := Subgroup.quotient_finite_of_isOpen _ (U j).isOpen
  have hnot : mapRingHom _ (PadicInt.toZMod (p := p)) (c j) ∉
      augmentationIdeal (ZMod p) (P ⧸ (U j).toSubgroup) ^
        (Standard.uniformDimension P * (p ^ J₀ - 1) + 1) := by
    intro hmem
    have h1 := mapDomainRingHom_mem_augmentationIdeal_pow
      (TauCeti.QuotientGroup.mapOfLE (hle hj)) hmem
    rw [augmentationIdeal_pow_eq_bot hP (hU J₀), Ideal.mem_bot] at h1
    apply hred
    rw [← hcompat hj, ← h1]
    exact RingHom.congr_fun (mapRingHom_comp_mapDomainRingHom _ _) (c j)
  calc (p ^ j - Standard.uniformDimension P * (p ^ J₀ - 1)) ^ Standard.uniformDimension P
      ≤ finrank (ZMod p) (LinearMap.range (Algebra.lmul (ZMod p) _
          (mapRingHom _ (PadicInt.toZMod (p := p)) (c j)))) :=
        pow_sub_le_finrank_range_lmul_of_not_mem hP (hU j) hnot
    _ ≤ finrank ℚ_[p] (LinearMap.range (Algebra.lmul ℚ_[p] _
          (mapRingHom _ (algebraMap ℤ_[p] ℚ_[p]) (c j)))) :=
        finrank_range_lmul_toZMod_le (c j)
    _ = _ := by
      have hsmul : mapRingHom _ (algebraMap ℤ_[p] ℚ_[p])
          (TauCeti.completedGroupAlgebra.proj ℤ_[p] P (U j) b) =
          ((p : ℚ_[p]) ^ v) • mapRingHom _ (algebraMap ℤ_[p] ℚ_[p]) (c j) := by
        rw [hc j]
        ext g
        simp
      rw [hsmul, map_smul, LinearMap.range_smul _ _ (pow_ne_zero _ (Nat.cast_ne_zero.2
        hp.out.ne_zero))]

end Uniform

end PartI

end SectionConjecture
