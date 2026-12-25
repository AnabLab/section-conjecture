import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Algebra.MonoidAlgebra.MapDomain
import Mathlib.GroupTheory.Index
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.GroupTheory.SpecificGroups.Cyclic.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.LinearCombination

/-!
# Sums of character idempotents in the integral group ring

Item A5 of the Theorem 5.1 work list (#557, #583), first part. In §5 (splitglobal.tex l.45–55) the
factor `F_n` of `J_n` is cut out by the sum of the idempotents of the *retained* characters of
`T_n = T/p^nT`. These are the characters of exact order `p^n` whose pullbacks are nontrivial on each
member of a `G_K`-stable collection `ℋ` of submodules. Here that sum is written without
characters, and times `N = |T_n|` it lies in the integral group ring.

A character `χ` of a finite abelian group `G` of exact order `p^n` has kernel `W` with `G/W`
cyclic of order `p^n`, and the characters with kernel exactly `W` are the `χ^u` for units `u`. The
sum of their idempotents is `ε_W − ε_{W⁺}`, where `ε_W = |W|⁻¹ Σ_{w ∈ W} w` and
`W⁺ = W · G^{p^{n-1}}` is the preimage of the subgroup of order `p` of `G/W`. The condition "`χ` is
nontrivial on `S`" says `S ⊄ W`.

* `subgroupSum W = Σ_{w ∈ W} w` and `averagingNum W = [G : W] • subgroupSum W = N ε_W`;
* `averagingNum_mul`: `(N ε_A)(N ε_B) = N · N ε_{A ⊔ B}`;
* `retainedKernels p n 𝒮`: the subgroups `W` with `G/W` cyclic of order `p^n` and `S ⊄ W` for
  all `S ∈ 𝒮`;
* `retainedNum p n 𝒮 = Σ_{W} (N ε_W − N ε_{W⁺})`, with `retainedNum_mul_self`:
  `retainedNum² = N • retainedNum`;
* `mapAut_retainedNum`: an automorphism of `G` that permutes `𝒮` fixes `retainedNum`.
-/

noncomputable section

namespace SectionConjecture.GroupRing

open MonoidAlgebra

variable {G : Type*} [CommGroup G] [Fintype G]

open scoped Classical in
/-- `Σ_{w ∈ W} w` in the integral group ring. -/
def subgroupSum (W : Subgroup G) : MonoidAlgebra ℤ G :=
  ∑ g ∈ Finset.univ.filter (· ∈ W), single g 1

open scoped Classical in
theorem coeff_subgroupSum (W : Subgroup G) (g : G) :
    (subgroupSum W).coeff g = if g ∈ W then 1 else 0 := by
  simp [subgroupSum, coeff_sum, coeff_single, Finsupp.finsetSum_apply, Finsupp.single_apply]

/-- The augmentation `ℤ[G] → ℤ`. -/
def augmentation : MonoidAlgebra ℤ G →ₐ[ℤ] ℤ := MonoidAlgebra.lift ℤ ℤ G 1

omit [Fintype G] in
theorem augmentation_single (g : G) (r : ℤ) : augmentation (single g r) = r := by
  simp [augmentation, MonoidAlgebra.lift_single]

theorem augmentation_subgroupSum (W : Subgroup G) :
    augmentation (subgroupSum W) = Nat.card W := by
  classical
  simp only [subgroupSum, map_sum, augmentation_single, Finset.sum_const, nsmul_eq_mul, mul_one]
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]

/-- Translation by an element of `W` fixes `subgroupSum W`. -/
theorem subgroupSum_mul_single {W : Subgroup G} {w : G} (hw : w ∈ W) :
    subgroupSum W * single w 1 = subgroupSum W := by
  classical
  apply MonoidAlgebra.coeff_injective
  ext h
  rw [coeff_mul_single_apply, mul_one, coeff_subgroupSum, coeff_subgroupSum]
  simp [W.mul_mem_cancel_right (W.inv_mem hw)]

/-- The elements whose translation fixes `x`. -/
def fixingSubgroup (x : MonoidAlgebra ℤ G) : Subgroup G where
  carrier := {m | x * single m 1 = x}
  one_mem' := by
    change x * single 1 1 = x
    rw [← one_def, mul_one]
  mul_mem' {a b} ha hb := by
    have ha' : x * single a 1 = x := ha
    have hb' : x * single b 1 = x := hb
    change x * single (a * b) 1 = x
    rw [← mul_one (1 : ℤ), ← single_mul_single, ← mul_assoc, ha', hb']
  inv_mem' {a} ha := by
    have ha' : x * single a 1 = x := ha
    change x * single a⁻¹ 1 = x
    conv_lhs => rw [← ha']
    rw [mul_assoc, single_mul_single, mul_inv_cancel, mul_one, ← one_def, mul_one]

/-- An element fixed by translations in `M` and supported on `M` is a multiple of
`subgroupSum M`. -/
theorem eq_smul_subgroupSum {x : MonoidAlgebra ℤ G} {M : Subgroup G}
    (hfix : M ≤ fixingSubgroup x) (hsupp : ∀ g ∉ M, x.coeff g = 0) :
    x = x.coeff 1 • subgroupSum M := by
  classical
  apply MonoidAlgebra.coeff_injective
  ext g
  rw [coeff_smul, Finsupp.smul_apply, coeff_subgroupSum, smul_eq_mul]
  by_cases hg : g ∈ M
  · have h : (x * single g⁻¹ 1).coeff 1 = x.coeff 1 :=
      congrArg (fun y ↦ y.coeff 1) (hfix (M.inv_mem hg))
    rw [coeff_mul_single_apply, inv_inv, one_mul, mul_one] at h
    simp [hg, h]
  · simp [hg, hsupp g hg]

theorem subgroupSum_mul (A B : Subgroup G) :
    subgroupSum A * subgroupSum B =
      (subgroupSum A * subgroupSum B).coeff 1 • subgroupSum (A ⊔ B) := by
  classical
  apply eq_smul_subgroupSum
  · refine sup_le (fun a ha ↦ ?_) (fun b hb ↦ ?_)
    · change subgroupSum A * subgroupSum B * single a 1 = _
      rw [mul_right_comm, subgroupSum_mul_single ha]
    · change subgroupSum A * subgroupSum B * single b 1 = _
      rw [mul_assoc, subgroupSum_mul_single hb]
  · intro g hg
    have hA : subgroupSum A * subgroupSum B =
        ∑ a ∈ Finset.univ.filter (· ∈ A), single a 1 * subgroupSum B := by
      rw [subgroupSum, Finset.sum_mul]
    rw [hA, MonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
    refine Finset.sum_eq_zero fun a ha ↦ ?_
    rw [coeff_single_mul_apply, coeff_subgroupSum]
    split_ifs with hb
    · refine absurd ?_ hg
      rw [← mul_inv_cancel_left a g]
      exact mul_mem (Subgroup.mem_sup_left (Finset.mem_filter.mp ha).2) (Subgroup.mem_sup_right hb)
    · rw [mul_zero]

/-- `N ε_W = [G : W] • Σ_{w ∈ W} w`, for `N = |G|` and the idempotent `ε_W = |W|⁻¹ Σ_{w ∈ W} w`. -/
def averagingNum (W : Subgroup G) : MonoidAlgebra ℤ G := (W.index : ℤ) • subgroupSum W

/-- `(N ε_A)(N ε_B) = N · N ε_{A ⊔ B}`. -/
theorem averagingNum_mul (A B : Subgroup G) :
    averagingNum A * averagingNum B = (Nat.card G : ℤ) • averagingNum (A ⊔ B) := by
  set c := (subgroupSum A * subgroupSum B).coeff 1
  have hprod := subgroupSum_mul A B
  have haug := congrArg augmentation hprod
  rw [map_mul, augmentation_subgroupSum, augmentation_subgroupSum, map_zsmul,
    augmentation_subgroupSum, smul_eq_mul] at haug
  have e1 : (A.index : ℤ) * Nat.card A = Nat.card G := by exact_mod_cast A.index_mul_card
  have e2 : (B.index : ℤ) * Nat.card B = Nat.card G := by exact_mod_cast B.index_mul_card
  have e3 : ((A ⊔ B).index : ℤ) * Nat.card (A ⊔ B : Subgroup G) = Nat.card G := by
    exact_mod_cast (A ⊔ B).index_mul_card
  have hpos : ((Nat.card A : ℤ) * Nat.card B) ≠ 0 :=
    mul_ne_zero (by exact_mod_cast (Nat.card_pos (α := A)).ne')
      (by exact_mod_cast (Nat.card_pos (α := B)).ne')
  have key : (A.index : ℤ) * B.index * c = Nat.card G * (A ⊔ B).index := by
    apply mul_right_cancel₀ hpos
    linear_combination (c * B.index * Nat.card B) * e1 + (c * Nat.card G) * e2 -
      (Nat.card G * c) * e3 + (Nat.card G * (A ⊔ B).index) * haug.symm
  rw [averagingNum, averagingNum, averagingNum, smul_mul_smul_comm, hprod, smul_smul, smul_smul,
    ← key]

theorem averagingNum_mul_of_le {A B : Subgroup G} (h : A ≤ B) :
    averagingNum A * averagingNum B = (Nat.card G : ℤ) • averagingNum B := by
  rw [averagingNum_mul, sup_eq_right.mpr h]

/-- `W⁺ = W · G^{p^{n-1}}`. When `G/W` is cyclic of order `p^n`, `W⁺/W` is its subgroup of
order `p`. -/
def plusSubgroup (p n : ℕ) (W : Subgroup G) : Subgroup G :=
  W ⊔ (powMonoidHom (p ^ (n - 1)) : G →* G).range

omit [Fintype G] in
theorem le_plusSubgroup (p n : ℕ) (W : Subgroup G) : W ≤ plusSubgroup p n W := le_sup_left

/-- The sum of the idempotents of the characters with kernel exactly `W`, times `N`:
`N ε_W − N ε_{W⁺}`. -/
def newKernelNum (p n : ℕ) (W : Subgroup G) : MonoidAlgebra ℤ G :=
  averagingNum W - averagingNum (plusSubgroup p n W)

theorem newKernelNum_mul_self (p n : ℕ) (W : Subgroup G) :
    newKernelNum p n W * newKernelNum p n W = (Nat.card G : ℤ) • newKernelNum p n W := by
  have h₁ := averagingNum_mul_of_le (le_refl W)
  have h₂ := averagingNum_mul_of_le (le_plusSubgroup p n W)
  have h₃ := averagingNum_mul_of_le (le_refl (plusSubgroup p n W))
  rw [newKernelNum, sub_mul, mul_sub, mul_sub, h₁, h₂, h₃, mul_comm (averagingNum _), h₂, smul_sub]
  abel

/-- If `[G : W] = p^n` and `W < V`, then `V` contains `G^{p^{n-1}}`: `[G : V]` is a proper divisor
of `p^n`, hence divides `p^{n-1}`. -/
theorem powRange_le_of_lt {p n : ℕ} (hp : p.Prime) {W V : Subgroup G}
    (hW : W.index = p ^ n) (hlt : W < V) :
    (powMonoidHom (p ^ (n - 1)) : G →* G).range ≤ V := by
  have hdvd : V.index ∣ p ^ n := hW ▸ Subgroup.index_dvd_of_le hlt.le
  obtain ⟨j, hj, hVj⟩ := (Nat.dvd_prime_pow hp).mp hdvd
  have hjn : j < n := by
    refine lt_of_le_of_ne hj fun hjn ↦ ?_
    subst hjn
    have hcard : Nat.card V ≤ Nat.card W := by
      have e := W.index_mul_card
      have e' := V.index_mul_card
      rw [hW] at e
      rw [hVj] at e'
      exact (Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos j) (e'.trans e.symm)).le
    exact hlt.ne (Subgroup.eq_of_le_of_card_ge hlt.le hcard)
  rintro _ ⟨g, rfl⟩
  have hdiv : V.index ∣ p ^ (n - 1) := hVj ▸ pow_dvd_pow p (by omega)
  obtain ⟨k, hk⟩ := hdiv
  change g ^ p ^ (n - 1) ∈ V
  rw [hk, pow_mul]
  exact V.pow_mem (V.pow_index_mem g) k

/-- If `[G : W] = [G : W'] = p^n` and `W ≠ W'`, then `W ⊔ W'` contains `G^{p^{n-1}}`. -/
theorem powRange_le_sup {p n : ℕ} (hp : p.Prime) {W W' : Subgroup G}
    (hW : W.index = p ^ n) (hW' : W'.index = p ^ n) (hne : W ≠ W') :
    (powMonoidHom (p ^ (n - 1)) : G →* G).range ≤ W ⊔ W' := by
  refine powRange_le_of_lt hp hW (lt_of_le_of_ne le_sup_left fun h ↦ hne ?_)
  have hle : W' ≤ W := h ▸ le_sup_right
  exact (Subgroup.eq_of_le_of_card_ge hle (by
    have e := W.index_mul_card
    have e' := W'.index_mul_card
    rw [hW] at e
    rw [hW'] at e'
    have : 0 < p ^ n := pow_pos hp.pos n
    exact (Nat.eq_of_mul_eq_mul_left this (e.trans e'.symm)).le)).symm

theorem newKernelNum_mul_of_ne {p n : ℕ} (hp : p.Prime) {W W' : Subgroup G}
    (hW : W.index = p ^ n) (hW' : W'.index = p ^ n) (hne : W ≠ W') :
    newKernelNum p n W * newKernelNum p n W' = 0 := by
  have hP := powRange_le_sup hp hW hW' hne
  have hP' := powRange_le_sup hp hW' hW (Ne.symm hne)
  rw [sup_comm] at hP'
  have e₁ : plusSubgroup p n W ⊔ W' = W ⊔ W' :=
    le_antisymm (sup_le (sup_le le_sup_left hP) le_sup_right)
      (sup_le_sup_right (le_plusSubgroup p n W) _)
  have e₂ : W ⊔ plusSubgroup p n W' = W ⊔ W' :=
    le_antisymm (sup_le le_sup_left (sup_le le_sup_right hP'))
      (sup_le_sup_left (le_plusSubgroup p n W') _)
  have e₃ : plusSubgroup p n W ⊔ plusSubgroup p n W' = W ⊔ W' :=
    le_antisymm (sup_le (sup_le le_sup_left hP) (sup_le le_sup_right hP'))
      (sup_le_sup (le_plusSubgroup p n W) (le_plusSubgroup p n W'))
  rw [newKernelNum, newKernelNum, sub_mul, mul_sub, mul_sub, averagingNum_mul, averagingNum_mul,
    averagingNum_mul, averagingNum_mul, e₁, e₂, e₃]
  abel

open scoped Classical in
/-- **The retained kernels** at level `n`: the kernels `W` of characters of exact order `p^n`
(`G/W` cyclic of order `p^n`) on which no member of `𝒮` lies. These are the kernels of the
characters retained in §5 (splitglobal.tex l.47–50) for `𝒮` the images of the members of `ℋ`. -/
def retainedKernels (p n : ℕ) (𝒮 : Set (Subgroup G)) : Finset (Subgroup G) :=
  haveI : Finite (Subgroup G) := Finite.of_injective _ SetLike.coe_injective
  haveI := Fintype.ofFinite (Subgroup G)
  Finset.univ.filter fun W ↦ IsCyclic (G ⧸ W) ∧ Nat.card (G ⧸ W) = p ^ n ∧ ∀ S ∈ 𝒮, ¬ S ≤ W

theorem mem_retainedKernels {p n : ℕ} {𝒮 : Set (Subgroup G)} {W : Subgroup G} :
    W ∈ retainedKernels p n 𝒮 ↔
      IsCyclic (G ⧸ W) ∧ Nat.card (G ⧸ W) = p ^ n ∧ ∀ S ∈ 𝒮, ¬ S ≤ W := by
  classical
  simp [retainedKernels]

/-- **The sum of the retained character idempotents, times `N = |G|`**, in `ℤ[G]`:
`Σ_{W} (N ε_W − N ε_{W⁺})` over the retained kernels. -/
def retainedNum (p n : ℕ) (𝒮 : Set (Subgroup G)) : MonoidAlgebra ℤ G :=
  ∑ W ∈ retainedKernels p n 𝒮, newKernelNum p n W

/-- `retainedNum` is `N` times an idempotent. -/
theorem retainedNum_mul_self {p n : ℕ} (hp : p.Prime) (𝒮 : Set (Subgroup G)) :
    retainedNum p n 𝒮 * retainedNum p n 𝒮 = (Nat.card G : ℤ) • retainedNum p n 𝒮 := by
  classical
  have hidx : ∀ W ∈ retainedKernels p n 𝒮, W.index = p ^ n := fun W hW ↦
    (Subgroup.index_eq_card W).trans (mem_retainedKernels.mp hW).2.1
  rw [retainedNum, Finset.sum_mul_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun W hW ↦ ?_
  rw [Finset.sum_eq_single W (fun W' hW' hne ↦ newKernelNum_mul_of_ne hp (hidx W hW)
    (hidx W' hW') (Ne.symm hne)) (fun h ↦ absurd hW h), newKernelNum_mul_self]

/-- **The norm element of a subgroup that contains a member of `𝒮` kills the retained part**
(draft Proposition 7.2, layerfinite.tex l.104–110: "the different coordinates have disjoint
character support"). If `S` contains a member of `𝒮`, every retained character is nontrivial on
`S`, so `Σ_{s ∈ S} s` annihilates `retainedNum p n 𝒮`. In terms of kernels: for a retained kernel
`W`, `S ⊄ W` forces `S ⊔ W ⊇ W⁺` (`powRange_le_of_lt`), so the two averaging terms of
`newKernelNum p n W` agree after multiplying by `S`. -/
theorem subgroupSum_mul_retainedNum {p n : ℕ} (hp : p.Prime) {𝒮 : Set (Subgroup G)}
    {S S₀ : Subgroup G} (hS₀ : S₀ ∈ 𝒮) (hle : S₀ ≤ S) :
    subgroupSum S * retainedNum p n 𝒮 = 0 := by
  rw [retainedNum, Finset.mul_sum]
  refine Finset.sum_eq_zero fun W hW ↦ ?_
  obtain ⟨-, hcard, hnot⟩ := mem_retainedKernels.mp hW
  have hidx : W.index = p ^ n := (Subgroup.index_eq_card W).trans hcard
  have hlt : W < S ⊔ W :=
    lt_of_le_of_ne le_sup_right fun h ↦ hnot S₀ hS₀ (hle.trans (le_sup_left.trans h.ge))
  have hP := powRange_le_of_lt hp hidx hlt
  have e : S ⊔ plusSubgroup p n W = S ⊔ W :=
    le_antisymm (sup_le le_sup_left (sup_le le_sup_right hP))
      (sup_le_sup_left (le_plusSubgroup p n W) _)
  have h : averagingNum S * newKernelNum p n W = 0 := by
    rw [newKernelNum, mul_sub, averagingNum_mul, averagingNum_mul, e, sub_self]
  rw [averagingNum, smul_mul_assoc] at h
  exact (smul_eq_zero.mp h).resolve_left (by exact_mod_cast S.index_ne_zero_of_finite)

/-! ### Invariance under automorphisms

For the descent of the factor to `K` (splitglobal.tex l.51–54: "The set is stable under `G_K`
and unit powers, so the sum of the character idempotents is rational and the resulting
endomorphism up to isogeny descends"), `retainedNum` is fixed by every automorphism of `G` that
preserves `𝒮`. -/

/-- The ring automorphism of `ℤ[G]` induced by an automorphism `φ` of `G`. -/
abbrev mapAut (φ : G ≃* G) : MonoidAlgebra ℤ G →+* MonoidAlgebra ℤ G :=
  MonoidAlgebra.mapDomainRingHom ℤ (φ : G →* G)

theorem mapAut_subgroupSum (φ : G ≃* G) (W : Subgroup G) :
    mapAut φ (subgroupSum W) = subgroupSum (W.map (φ : G →* G)) := by
  classical
  simp only [subgroupSum, map_sum, mapAut, MonoidAlgebra.mapDomainRingHom_apply,
    MonoidAlgebra.mapDomain_single]
  refine Finset.sum_nbij' φ φ.symm ?_ ?_ ?_ ?_ ?_
  · intro g hg
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hg ⊢
    exact (Subgroup.mem_map_equiv (f := φ)).mpr (by simpa using hg)
  · intro h hh
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hh ⊢
    exact (Subgroup.mem_map_equiv (f := φ)).mp hh
  · intro g _
    simp
  · intro h _
    simp
  · intro g _
    rfl

theorem mapAut_averagingNum (φ : G ≃* G) (W : Subgroup G) :
    mapAut φ (averagingNum W) = averagingNum (W.map (φ : G →* G)) := by
  rw [averagingNum, averagingNum, map_zsmul, mapAut_subgroupSum, Subgroup.index_map_equiv]

omit [Fintype G] in
theorem map_plusSubgroup (φ : G ≃* G) (p n : ℕ) (W : Subgroup G) :
    (plusSubgroup p n W).map (φ : G →* G) = plusSubgroup p n (W.map (φ : G →* G)) := by
  rw [plusSubgroup, plusSubgroup, Subgroup.map_sup]
  congr 1
  ext h
  simp only [Subgroup.mem_map, MonoidHom.mem_range, powMonoidHom_apply]
  constructor
  · rintro ⟨_, ⟨g, rfl⟩, rfl⟩
    exact ⟨φ g, by simp⟩
  · rintro ⟨g, rfl⟩
    exact ⟨_, ⟨φ.symm g, rfl⟩, by simp⟩

theorem mapAut_newKernelNum (φ : G ≃* G) (p n : ℕ) (W : Subgroup G) :
    mapAut φ (newKernelNum p n W) = newKernelNum p n (W.map (φ : G →* G)) := by
  rw [newKernelNum, newKernelNum, map_sub, mapAut_averagingNum, mapAut_averagingNum,
    map_plusSubgroup]

theorem map_mem_retainedKernels {p n : ℕ} {𝒮 : Set (Subgroup G)} (φ : G ≃* G)
    (h𝒮 : ∀ S, S ∈ 𝒮 → S.map (φ.symm : G →* G) ∈ 𝒮) {W : Subgroup G}
    (hW : W ∈ retainedKernels p n 𝒮) : W.map (φ : G →* G) ∈ retainedKernels p n 𝒮 := by
  obtain ⟨hcyc, hcard, hS⟩ := mem_retainedKernels.mp hW
  have e : G ⧸ W ≃* G ⧸ W.map (φ : G →* G) := QuotientGroup.congr W _ φ rfl
  have := hcyc
  refine mem_retainedKernels.mpr ⟨isCyclic_of_surjective e e.surjective,
    (Nat.card_congr e.toEquiv).symm.trans hcard, fun S hS' hle ↦ hS _ (h𝒮 S hS') ?_⟩
  intro x hx
  obtain ⟨y, hy, rfl⟩ := Subgroup.mem_map.mp hx
  obtain ⟨w, hw, hwy⟩ := Subgroup.mem_map.mp (hle hy)
  have : w = φ.symm y := by rw [← hwy]; simp
  exact this ▸ hw

/-- **Galois stability.** If an automorphism `φ` of `G` permutes `𝒮`, it fixes `retainedNum`. -/
theorem mapAut_retainedNum {p n : ℕ} {𝒮 : Set (Subgroup G)} (φ : G ≃* G)
    (h𝒮 : ∀ S, S ∈ 𝒮 ↔ S.map (φ : G →* G) ∈ 𝒮) :
    mapAut φ (retainedNum p n 𝒮) = retainedNum p n 𝒮 := by
  have h₁ : ∀ S, S ∈ 𝒮 → S.map (φ.symm : G →* G) ∈ 𝒮 := fun S hS ↦ by
    rw [h𝒮, Subgroup.map_map]
    simpa using hS
  have h₂ : ∀ S, S ∈ 𝒮 → S.map (φ.symm.symm : G →* G) ∈ 𝒮 := fun S hS ↦ by
    simpa using (h𝒮 S).mp hS
  rw [retainedNum, map_sum]
  refine Finset.sum_nbij' (fun W ↦ W.map (φ : G →* G)) (fun W ↦ W.map (φ.symm : G →* G))
    (fun W hW ↦ map_mem_retainedKernels φ h₁ hW) (fun W hW ↦ ?_) (fun W _ ↦ ?_) (fun W _ ↦ ?_)
    (fun W _ ↦ mapAut_newKernelNum φ p n W)
  · simpa using map_mem_retainedKernels φ.symm h₂ hW
  · simp [Subgroup.map_map]
  · simp [Subgroup.map_map]

end SectionConjecture.GroupRing
