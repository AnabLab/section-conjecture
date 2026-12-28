import SectionConjecture.Phase2.AllHigh.LinearAlgebra

/-!
# Degeneration to a product along the coordinate flag

§3 of *The Abelian Zilber–Pink Conjecture* (24 September 2026), `lem:ax-product`.
Use the polynomial family obtained by rescaling the vectors at each step of the flag.
Its range at zero is the product of successive projections. Rank–nullity controls
the intersection with a product of tangent spaces, and closedness of a rank upper
bound controls the image of the limiting product under the given linear map.
-/

open Module Filter
open scoped Topology

namespace SectionConjecture.Phase2.AllHigh

noncomputable section

variable {V : Type*} [AddCommGroup V] [Module ℂ V] {s : ℕ}

/-- The filtration of `S` by vanishing of the first `n` coordinates
(§3, `lem:ax-product`, of *The Abelian Zilber–Pink Conjecture*). -/
def flagTail (S : Submodule ℂ (Fin s → V)) (n : ℕ) : Submodule ℂ (Fin s → V) where
  carrier := {x | x ∈ S ∧ ∀ i : Fin s, i.val < n → x i = 0}
  zero_mem' := ⟨S.zero_mem, fun _ _ ↦ rfl⟩
  add_mem' := by
    rintro x y ⟨hx, hx'⟩ ⟨hy, hy'⟩
    exact ⟨S.add_mem hx hy, fun i hi ↦ by simp [hx' i hi, hy' i hi]⟩
  smul_mem' := by
    rintro c x ⟨hx, hx'⟩
    exact ⟨S.smul_mem c hx, fun i hi ↦ by simp [hx' i hi]⟩

/-- The factor of the limiting product contributed by the `j`-th coordinate. -/
def flagFactor (S : Submodule ℂ (Fin s → V)) (j : Fin s) : Submodule ℂ V :=
  (flagTail S j.val).map (LinearMap.proj j)

/-- Diagonal scaling by independent complex numbers on the factors. -/
def factorScale (r : Fin s → ℂ) : (Fin s → V) →ₗ[ℂ] (Fin s → V) :=
  LinearMap.pi fun j => r j • LinearMap.proj j

/-- The next step of the flag removes precisely the current coordinate. -/
theorem flagTail_succ (S : Submodule ℂ (Fin s → V)) (j : Fin s) :
    flagTail S (j.val + 1) = flagTail S j.val ⊓ LinearMap.ker (LinearMap.proj j) := by
  ext x
  constructor
  · rintro ⟨hx, h⟩
    exact ⟨⟨hx, fun i hi ↦ h i (by omega)⟩, h j (by omega)⟩
  · rintro ⟨⟨hx, h⟩, hj⟩
    refine ⟨hx, fun i hi ↦ ?_⟩
    by_cases he : i = j
    · subst i; exact hj
    exact h i (by omega)

section

variable [FiniteDimensional ℂ V]

private theorem finrank_flagFactor_step (S : Submodule ℂ (Fin s → V)) (j : Fin s) :
    finrank ℂ (flagFactor S j) + finrank ℂ (flagTail S (j.val + 1)) =
      finrank ℂ (flagTail S j.val) := by
  let p : (Fin s → V) →ₗ[ℂ] V := LinearMap.proj j
  rw [flagTail_succ]
  exact p.finrank_map_add_finrank_inf_ker (flagTail S j.val)

/-- The factor ranks add to the rank of the original subspace by rank–nullity at
successive coordinate projections (§3, `lem:ax-product`, of *The Abelian Zilber–Pink
Conjecture*). -/
theorem finrank_flagFactor_sum (S : Submodule ℂ (Fin s → V)) :
    (∑ j, finrank ℂ (flagFactor S j)) = finrank ℂ S := by
  have hzero : flagTail S 0 = S := by
    ext x
    exact ⟨fun h => h.1, fun h => ⟨h, fun i hi => (Nat.not_lt_zero i.val hi).elim⟩⟩
  have hbot : flagTail S s = ⊥ := by
    refine le_antisymm ?_ bot_le
    intro x hx
    exact (Submodule.mem_bot ℂ).mpr (funext fun i => hx.2 i i.isLt)
  let d (n : ℕ) : ℤ := finrank ℂ (flagTail S n)
  have hstep (j : Fin s) : (finrank ℂ (flagFactor S j) : ℤ) = d j.val - d (j.val + 1) := by
    have he := finrank_flagFactor_step S j
    dsimp [d]
    omega
  apply Int.ofNat_inj.mp
  rw [Nat.cast_sum]
  simp_rw [hstep]
  rw [Fin.sum_univ_eq_sum_range (fun n => d n - d (n + 1)) s, Finset.sum_range_sub']
  have hd0 := congrArg (fun U : Submodule ℂ (Fin s → V) => finrank ℂ U) hzero
  have hdS := congrArg (fun U : Submodule ℂ (Fin s → V) => finrank ℂ U) hbot
  simp [d, hd0, hdS, finrank_bot]

/-- Intersecting with a product of subspaces before forming the coordinate flag can
only decrease the dimension compared with intersecting the flag factors separately
(§3, `lem:ax-product`, of *The Abelian Zilber–Pink Conjecture*). -/
theorem finrank_inf_flagFactor_le (S : Submodule ℂ (Fin s → V))
    (T : Fin s → Submodule ℂ V) :
    finrank ℂ (S ⊓ Submodule.pi Set.univ T : Submodule ℂ (Fin s → V)) ≤
      ∑ j, finrank ℂ (flagFactor S j ⊓ T j : Submodule ℂ V) := by
  have hfactor (j : Fin s) : flagFactor (S ⊓ Submodule.pi Set.univ T) j ≤
      flagFactor S j ⊓ T j := by
    rintro y ⟨x, hx, rfl⟩
    exact ⟨⟨x, ⟨hx.1.1, hx.2⟩, rfl⟩, hx.1.2 j (Set.mem_univ _)⟩
  rw [← finrank_flagFactor_sum (S ⊓ Submodule.pi Set.univ T)]
  exact Finset.sum_le_sum fun j _ => Submodule.finrank_mono (hfactor j)

end

/-- Coefficient of `t ^ a` in the rescaled sum of vectors of the coordinate flag
(§3, `lem:ax-product`, lines 264–298 of `03-tangent.tex`). -/
def flagCoefficient (S : Submodule ℂ (Fin s → V)) (a : Fin s) :
    ((j : Fin s) → flagTail S j.val) →ₗ[ℂ] (Fin s → V) :=
  LinearMap.pi fun i => ∑ j : Fin s,
    if i.val - j.val = a.val then
      (LinearMap.proj i).comp ((flagTail S j.val).subtype.comp (LinearMap.proj j))
    else 0

/-- The rescaled sum. For nonzero `t`, each vector from the `j`-th step has been divided
by `t ^ j.val` before applying the diagonal scaling. -/
def flagCurve (S : Submodule ℂ (Fin s → V)) (t : ℝ) :
    ((j : Fin s) → flagTail S j.val) →ₗ[ℂ] (Fin s → V) :=
  ∑ a : Fin s, ((t ^ a.val : ℝ) : ℂ) • flagCoefficient S a

/-- In each coordinate the exponents are differences of the two weights. -/
theorem flagCurve_apply (S : Submodule ℂ (Fin s → V)) (t : ℝ)
    (x : (j : Fin s) → flagTail S j.val) (i : Fin s) :
    flagCurve S t x i = ∑ j : Fin s, (t : ℂ) ^ (i.val - j.val) • (x j).val i := by
  simp only [flagCurve, flagCoefficient, LinearMap.sum_apply, LinearMap.smul_apply,
    Finset.sum_apply, Pi.smul_apply, LinearMap.pi_apply, Finset.smul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  let a : Fin s := ⟨i.val - j.val, by omega⟩
  rw [Finset.sum_eq_single a]
  · simp [a]
  · intro l _ hl
    have h : i.val - j.val ≠ l.val := fun e ↦ hl (Fin.ext e.symm)
    simp [h]
  · simp

/-- At zero the image is exactly the product of successive projections. -/
theorem range_flagCurve_zero (S : Submodule ℂ (Fin s → V)) :
    LinearMap.range (flagCurve S 0) = Submodule.pi Set.univ (flagFactor S) := by
  have he (x : (j : Fin s) → flagTail S j.val) (i : Fin s) :
      flagCurve S 0 x i = (x i).val i := by
    rw [flagCurve_apply, Finset.sum_eq_single i]
    · simp
    · intro j _ hj
      rcases lt_or_gt_of_ne hj with h | h
      · have : i.val - j.val ≠ 0 := by omega
        simp [this]
      · simp [(x j).property.2 i h]
    · simp
  apply le_antisymm
  · rintro _ ⟨x, rfl⟩ i _
    exact ⟨(x i).val, (x i).property, (he x i).symm⟩
  · intro y hy
    choose x hx hx' using fun j ↦ Submodule.mem_map.mp (hy j (Set.mem_univ j))
    refine ⟨fun j ↦ ⟨x j, hx j⟩, ?_⟩
    exact funext fun i ↦ (he _ i).trans (hx' i)

/-- Away from zero the image lies in a single diagonally scaled copy of `S`. -/
theorem range_flagCurve_le (S : Submodule ℂ (Fin s → V)) {t : ℝ} (ht : t ≠ 0) :
    LinearMap.range (flagCurve S t) ≤ S.map (factorScale fun i ↦ (t : ℂ) ^ i.val) := by
  rintro _ ⟨x, rfl⟩
  refine ⟨∑ j : Fin s, ((t : ℂ) ^ j.val)⁻¹ • (x j).val,
    S.sum_mem (fun j _ ↦ S.smul_mem _ (x j).property.1), ?_⟩
  funext i
  rw [flagCurve_apply]
  change (t : ℂ) ^ i.val • (∑ j : Fin s, ((t : ℂ) ^ j.val)⁻¹ • (x j).val) i = _
  rw [Finset.sum_apply, Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Pi.smul_apply, smul_smul]
  rcases le_or_gt j.val i.val with h | h
  · rw [pow_sub₀ _ (by exact_mod_cast ht) h]
  · simp [(x j).property.2 i h]

/-- The rank bound on the image of a continuously varying linear map persists at the
limiting parameter, even when the target of the fixed map is infinite-dimensional.
This is the closed rank condition in §3 of *The Abelian Zilber–Pink Conjecture*
(24 September 2026), `lem:ax-product`, lines 264–298. -/
theorem finrank_map_limit_le {V W E : Type*} [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
    [AddCommGroup E] [Module ℂ E] {s : ℕ} (g : V →ₗ[ℂ] E)
    (M : Fin s → W →ₗ[ℂ] V) (q : ℝ → Fin s → ℝ) (hq : Continuous q) (b : ℕ)
    (hb : ∀ t : ℝ, t ≠ 0 → finrank ℂ ((LinearMap.range (∑ a, (q t a : ℂ) • M a)).map g) ≤ b) :
    finrank ℂ ((LinearMap.range (∑ a, (q 0 a : ℂ) • M a)).map g) ≤ b := by
  let N (a : Fin s) : W →ₗ[ℂ] LinearMap.range g := g.rangeRestrict ∘ₗ M a
  let R (t : ℝ) : Submodule ℂ (LinearMap.range g) :=
    (⊤ : Submodule ℂ W).map (∑ a, (q t a : ℂ) • N a)
  have hcomp (t : ℝ) :
      (LinearMap.range g).subtype ∘ₗ (∑ a, (q t a : ℂ) • N a) =
        g ∘ₗ (∑ a, (q t a : ℂ) • M a) := by
    refine LinearMap.ext fun x ↦ ?_
    simp only [N, LinearMap.comp_apply, LinearMap.sum_apply, LinearMap.smul_apply,
      map_sum, map_smul]
    rfl
  have himage (t : ℝ) :
      (R t).map (LinearMap.range g).subtype =
        (LinearMap.range (∑ a, (q t a : ℂ) • M a)).map g := by
    dsimp only [R]
    rw [Submodule.map_top, ← LinearMap.range_comp, hcomp t, LinearMap.range_comp]
  have hrank (t : ℝ) :
      finrank ℂ (R t) = finrank ℂ ((LinearMap.range (∑ a, (q t a : ℂ) • M a)).map g) :=
    (Submodule.finrank_map_subtype_eq (LinearMap.range g) (R t)).symm.trans
      (congrArg (fun U : Submodule ℂ E ↦ finrank ℂ U) (himage t))
  have hnear : ∀ᶠ t : ℝ in 𝓝 (0 : ℝ), finrank ℂ (R 0) ≤ finrank ℂ (R t) :=
    hq.continuousAt.eventually (eventually_finrank_map_le N ⊤ (q 0))
  have hnonzero : ∀ᶠ t in 𝓝[≠] (0 : ℝ), t ≠ 0 := self_mem_nhdsWithin
  obtain ⟨t, hrt, hnt⟩ := ((hnear.filter_mono nhdsWithin_le_nhds).and hnonzero).exists
  rw [hrank t] at hrt
  exact (hrank 0).symm.trans_le (hrt.trans (hb t hnt))

/-- The diagonal degeneration cannot increase the upper bound on the rank that holds
along the powers of a nonzero parameter (§3, `lem:ax-product`, lines 264–298). -/
theorem finrank_map_flagFactor_le [FiniteDimensional ℂ V] {E : Type*} [AddCommGroup E]
    [Module ℂ E] (g : (Fin s → V) →ₗ[ℂ] E) (S : Submodule ℂ (Fin s → V)) (b : ℕ)
    (hb : ∀ t : ℝ, finrank ℂ ((S.map (factorScale fun i ↦ (t : ℂ) ^ i.val)).map g) ≤ b) :
    finrank ℂ ((Submodule.pi Set.univ (flagFactor S)).map g) ≤ b := by
  rw [← range_flagCurve_zero]
  apply finrank_map_limit_le g (flagCoefficient S) (fun t a ↦ t ^ a.val)
    (by fun_prop) b
  intro t ht
  exact (Submodule.finrank_mono (Submodule.map_mono (range_flagCurve_le S ht))).trans (hb t)

/-- The rank after restricting the target to the range is the original rank. -/
theorem finrank_map_rangeRestrict {V E : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup E]
    [Module ℂ E] (g : V →ₗ[ℂ] E) (S : Submodule ℂ V) :
    finrank ℂ (S.map g.rangeRestrict) = finrank ℂ (S.map g) := by
  rw [← Submodule.finrank_map_subtype_eq (LinearMap.range g) (S.map g.rangeRestrict),
    ← Submodule.map_comp]
  rfl

end

end SectionConjecture.Phase2.AllHigh
