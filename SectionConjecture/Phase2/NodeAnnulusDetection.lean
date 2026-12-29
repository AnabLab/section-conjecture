import SectionConjecture.Phase2.NodeAnnulusDivisor
import SectionConjecture.Phase2.NodeAnnulusLevel

/-!
# Reading a non-power on a cyclic cover

The annulus on one branch of the cover in §5, `prop:arbitrary-roots`, of
*The p-adic section conjecture* (6 October 2026) has the same value groups as
the base annulus. On an irrational level every nonzero value on the base
has the form `|c| |t|^j`. In particular `|t|` has no proper root there.
-/

namespace SectionConjecture.Phase2.NodeAnnulus

open scoped IntermediateField Pointwise

variable {K L : Type} [Field K] [Field L] [Algebra K L]
  {W V : ValuationSubring L} {t z : L} {α η : K} {ℓ : ℕ}

private theorem fixed_on_branch [CharZero L] (D : IsCyclicCover W t z α η ℓ)
    (hV : V ∈ annulus W t z α η) (σ : Gal(L/K⟮t⟯)) (hσ : σ • V = V) : σ z = z := by
  have hℓ : V.valuation (ℓ : L) = 1 := by
    simpa using (hV.2.1.isEquiv.eq_one_iff_eq_one (x := (ℓ : K))).mpr
      (by simpa using D.valuation_prime)
  have hc (c : K) : σ (algebraMap K L c) = algebraMap K L c :=
    σ.commutes ⟨_, IntermediateField.algebraMap_mem _ c⟩
  have ht : σ t = t := σ.commutes ⟨t, IntermediateField.mem_adjoin_simple_self _ _⟩
  have hn : V.valuation (σ z - algebraMap K L η) < 1 := by
    have he : σ⁻¹ • V = V := by rw [← hσ, inv_smul_smul, hσ]
    have h := smul_valuation_le_iff σ⁻¹ V 1 (z - algebraMap K L η)
    rw [he, inv_inv] at h
    change V.valuation 1 ≤ _ ↔ V.valuation (σ 1) ≤ V.valuation (σ (z - algebraMap K L η)) at h
    rw [map_one, map_one, map_one, map_sub σ, hc] at h
    exact lt_of_not_ge fun hh ↦ hV.2.2.2.2.not_ge (h.mpr hh)
  have hr : (algebraMap K L η) ^ ℓ = -1 := by rw [← map_pow, D.root, map_neg, map_one]
  have hz : σ z ^ ℓ = z ^ ℓ := by
    rw [← map_pow, D.pow_eq, map_div₀, map_mul, map_sub, map_sub, map_one, ht, hc]
  exact branch_root_unique (K := L) (η := algebraMap K L η) D.prime.pos hℓ hr hn hV.2.2.2.2 hz

/-- Each value attained on the cover at a point of the specified branch is already
attained on the rational line. This is the valuation consequence of the splitting
of the cover over the annulus in §5, `prop:arbitrary-roots`. -/
theorem exists_base_value [IsAlgClosed L] [CharZero K] [CharZero L]
    [Algebra.IsAlgebraic K⟮t⟯ L] (D : IsCyclicCover W t z α η ℓ)
    (hV : V ∈ annulus W t z α η) {b : L} (hb : b ∈ K⟮t⟯⟮z⟯) :
    ∃ y ∈ K⟮t⟯, V.valuation b = V.valuation y := by
  rcases eq_or_ne b 0 with rfl | hb0
  · exact ⟨0, zero_mem _, rfl⟩
  let : IsAlgClosure K⟮t⟯ L := ⟨inferInstance, inferInstance⟩
  have hn : ∃ u : K⟮t⟯, algebraMap K⟮t⟯ L u ∉ V := by
    refine ⟨⟨t⁻¹, inv_mem (IntermediateField.mem_adjoin_simple_self _ _)⟩, ?_⟩
    change t⁻¹ ∉ V
    rw [← V.valuation_le_one_iff, map_inv₀, inv_le_one₀
      (V.valuation.pos_iff.mpr D.transcendental.ne_zero)]
    exact hV.2.2.2.1.not_ge
  let := Valued.mk' V.valuation
  have hcl : b ∈ closure (Set.range (algebraMap K⟮t⟯ L)) := by
    apply mem_closure_of_decomposition_fixed V hV.1 hn
    intro σ hσ
    let E : IntermediateField K⟮t⟯ L :=
      (σ.toRingHom.eqLocusField (RingHom.id _)).toIntermediateField fun c ↦ σ.commutes c
    have hle : K⟮t⟯⟮z⟯ ≤ E :=
      IntermediateField.adjoin_le_iff.mpr (Set.singleton_subset_iff.mpr (fixed_on_branch D hV σ hσ))
    exact hle hb
  let v := V.valuation
  let B : Set L := {y | v.restrict (y - b) < v.restrict b}
  have hB : IsOpen B :=
    (Valued.isOpen_ball L (v.restrict b)).preimage (continuous_id.sub continuous_const)
  have hbB : b ∈ B := by
    change v.restrict (b - b) < v.restrict b
    rw [v.restrict_lt_iff, sub_self, map_zero]
    exact v.pos_iff.mpr hb0
  obtain ⟨_, hy, y, rfl⟩ := (mem_closure_iff.mp hcl) B hB hbB
  exact ⟨y, y.property, (v.map_eq_of_sub_lt (v.restrict_lt_iff.mp hy)).symm⟩

private theorem not_power_on_level {O : ValuationSubring K} {π : K}
    (hT : DeepLevels.HasTorsionValues O π) (hp : π⁻¹ ∉ O) (ht : Transcendental K t)
    {x : ℝ} (hx : 0 < x) (hxi : Irrational x) (hv : DeepLevels.AtLevel O π t x V.valuation)
    {q : ℕ} (hq : q.Prime) {y : L} (hy : y ∈ K⟮t⟯) : V.valuation t ≠ V.valuation y ^ q := by
  intro he
  have hy0 : y ≠ 0 := by
    rintro rfl
    rw [map_zero, zero_pow hq.ne_zero] at he
    exact (V.valuation.ne_zero_iff.mpr ht.ne_zero) he
  obtain ⟨c, j, hc, hj⟩ := DeepLevels.exists_monomial_of_mem_adjoin hT hp ht hx hxi hy hy0
  rw [hj V.valuation hv, mul_pow, ← map_pow, ← map_pow,
    ← zpow_natCast (V.valuation t ^ j), ← zpow_mul] at he
  have hne : j * (q : ℤ) ≠ 1 := by
    intro h
    have hd : (q : ℤ) ∣ 1 := ⟨j, by rw [mul_comm, h]⟩
    exact hq.not_dvd_one (by exact_mod_cast hd)
  let C (b : Bool) : K := if b then c ^ q else 1
  let J (b : Bool) : ℤ := if b then j * q else 1
  have hC (b) (_ : b ∈ (Finset.univ : Finset Bool)) : C b ≠ 0 := by
    cases b <;> simp [C, hc]
  have hJ : Set.InjOn J (Finset.univ : Finset Bool) := by
    intro a _ b _
    cases a <;> cases b <;> simp [J, hne, Ne.symm hne]
  obtain ⟨b, -, hb⟩ := DeepLevels.exists_dominant hT hp ht.ne_zero hx hxi Finset.univ
    Finset.univ_nonempty C hC J hJ
  have h := hb V.valuation hv (!b) (Finset.mem_univ _) (by cases b <;> decide)
  cases b <;> simp only [C, J, Bool.not_false, Bool.not_true, Bool.false_eq_true,
    ↓reduceIte, map_one, zpow_one, one_mul, ← he, lt_self_iff_false] at h

variable {k F : Type} [Field k] [Field F] [Algebra k F]

local notation "K₀" => IntermediateField.adjoin F (Kbar k F : Set (Ω F))

/-- One point in the outer half detects a function of value `|t|` for every prime,
including the residue characteristic (§5, `prop:arbitrary-roots`). -/
theorem exists_detecting_point {p : ℕ} [Fact p.Prime] [Algebra ℚ_[p] k]
    [FiniteDimensional ℚ_[p] k] [CharZero k] (hF : IsCurveFunctionField k F)
    {W : ValuationSubring (Ω F)}
    (hW : ∀ a : ℚ_[p], ‖a‖ ≤ 1 → algebraMap k (Ω F) (algebraMap ℚ_[p] k a) ∈ W)
    (hp : (p : Ω F)⁻¹ ∉ W) {t : K₀} (ht : (t : Ω F) ∉ Kbar k F)
    {z : Ω F} {α η : Kbar k F} (D : IsCyclicCover W (t : Ω F) z α η ℓ) :
    let B := IntermediateField.adjoin (Kbar k F) {(t : Ω F)}
    ∃ V ∈ annulus W (t : Ω F) z α η, V.valuation (α : Ω F) < V.valuation (t : Ω F) ^ 2 ∧
      ∀ q : ℕ, q.Prime → ∀ b ∈ IntermediateField.adjoin B {z},
        V.valuation (t : Ω F) ≠ V.valuation b ^ q := by
  intro B
  let : CharZero F := charZero_of_injective_algebraMap (algebraMap k F).injective
  let : CharZero (Kbar k F) := charZero_of_injective_algebraMap (algebraMap k _).injective
  let : Algebra.IsAlgebraic B (Ω F) := isAlgebraic_adjoin_of_notMem_Kbar hF ht
  obtain ⟨x, hx, hxi, V, hV, hi, hl⟩ := exists_outer_level hF hW hp ht D
  refine ⟨V, hV, hi, fun q hq b hb ↦ ?_⟩
  obtain ⟨y, hy, hby⟩ := exists_base_value D hV hb
  rw [hby]
  let O := W.comap (algebraMap (Kbar k F) (Ω F))
  have hpO : (p : Kbar k F)⁻¹ ∉ O := by
    intro h
    change algebraMap (Kbar k F) (Ω F) (p : Kbar k F)⁻¹ ∈ W at h
    exact hp (by simpa using h)
  have hT : DeepLevels.HasTorsionValues O (p : Kbar k F) := by
    let : Algebra ℚ_[p] (Kbar k F) :=
      ((algebraMap k (Kbar k F)).comp (algebraMap ℚ_[p] k)).toAlgebra
    have : IsScalarTower ℚ_[p] k (Kbar k F) := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
    have : Algebra.IsAlgebraic ℚ_[p] (Kbar k F) := Algebra.IsAlgebraic.trans ℚ_[p] k _
    exact fun c hc ↦ exists_valuation_pow_eq_padic O (fun a ha ↦ hW a ha) hc
  exact not_power_on_level hT hpO D.transcendental hx hxi
    ⟨fun c ↦ (V.valuation_le_one_iff _).trans (hl.1 c), by rw [map_natCast]; exact hl.2⟩ hq hy

end SectionConjecture.Phase2.NodeAnnulus
