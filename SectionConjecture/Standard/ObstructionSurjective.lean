import SectionConjecture.Standard.LichtenbaumIndex
import SectionConjecture.Standard.PeriodIndexRelation

/-!
# Every class killed by the index is a Brauer obstruction

Let `X` be a curve over a finite extension `k` of `ℚ_p`. The Brauer obstruction is a homomorphism
`b` from the group of divisors on `X_{K̄}` with invariant class to `Br(k) = ℚ/ℤ`. If `i` divides the
degree of every divisor on `X`, then every class of `Br(k)` killed by `i` is a value of `b`
(`exists_isObstruction_eq_of_isUnitCoboundary_pow`).

Indeed the image of `b` is finite, as a positive integer kills it by Riemann–Roch
(`IsObstruction.isUnitCoboundary_pow_dim`). Its order is divisible by `i`, by the argument of
`dvd_of_degree_obstruction` (`Standard/PeriodIndexRelation.lean`). A subgroup of `ℚ/ℤ` of finite
order `n` is the group of all elements killed by `n`.

This is the difficult half of S. Lichtenbaum, *Duality theorems for curves over p-adic fields*,
Invent. Math. 7 (1969), 120–136, Theorem 3.
-/

noncomputable section

namespace SectionConjecture.Standard

open TauCeti.AlgebraicGeometry AbelKummer ConstantExtension
open TauCeti.Divisor (principal degree eval)
open scoped TensorProduct

/-- An element of `ℚ/ℤ` killed by `n` is a multiple of `1/n`. -/
theorem mem_zmultiples_of_nsmul_eq_zero {n : ℕ} (hn : n ≠ 0) {x : AddCircle (1 : ℚ)}
    (hx : n • x = 0) :
    x ∈ AddSubgroup.zmultiples (((1 : ℚ) / n : ℚ) : AddCircle (1 : ℚ)) := by
  obtain ⟨q, rfl⟩ := QuotientAddGroup.mk_surjective x
  obtain ⟨m, hm⟩ := (AddCircle.coe_eq_zero_iff (1 : ℚ) (x := n • q)).mp hx
  have hnQ : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  refine ⟨m, ?_⟩
  change ((m • ((1 : ℚ) / n) : ℚ) : AddCircle (1 : ℚ)) = (q : AddCircle (1 : ℚ))
  congr 1
  rw [zsmul_one, nsmul_eq_mul] at hm
  rw [zsmul_eq_mul, hm]
  field_simp

/-- A finite subgroup of `ℚ/ℤ` contains every element killed by its order. -/
theorem mem_of_card_nsmul_eq_zero (B : AddSubgroup (AddCircle (1 : ℚ))) [Finite B]
    {x : AddCircle (1 : ℚ)} (hx : Nat.card B • x = 0) : x ∈ B := by
  have hn : Nat.card B ≠ 0 := Nat.card_pos.ne'
  have hle : B ≤ AddSubgroup.zmultiples (((1 : ℚ) / Nat.card B : ℚ) : AddCircle (1 : ℚ)) :=
    fun y hy ↦ mem_zmultiples_of_nsmul_eq_zero hn
      (congrArg Subtype.val (card_nsmul_eq_zero' (x := (⟨y, hy⟩ : B))))
  have hcard : Nat.card (AddSubgroup.zmultiples (((1 : ℚ) / Nat.card B : ℚ) :
      AddCircle (1 : ℚ))) = Nat.card B := by
    rw [Nat.card_zmultiples, AddCircle.addOrderOf_period_div (Nat.pos_of_ne_zero hn)]
  have : Finite (AddSubgroup.zmultiples (((1 : ℚ) / Nat.card B : ℚ) : AddCircle (1 : ℚ))) :=
    Nat.finite_of_card_ne_zero (hcard.trans_ne hn)
  rw [AddSubgroup.eq_of_le_of_card_ge hle hcard.le]
  exact mem_zmultiples_of_nsmul_eq_zero hn hx

/-- The group theory behind the description of the image of the obstruction: `b` is the
obstruction, `d` the degree, `P` the period and `i` divides the index. If a positive integer `N`
kills `b`, then every element killed by `i` is a value of `b`. -/
theorem exists_eq_of_degree_obstruction {V : Type*} [AddCommGroup V] (d : V →+ ℤ)
    (b : V →+ AddCircle (1 : ℚ)) {i N P : ℕ} {v₁ : V} (hv₁ : d v₁ = P)
    (hi : ∀ v, b v = 0 → (i : ℤ) ∣ d v) (hN0 : N ≠ 0) (hN : ∀ v, N • b v = 0)
    (hP : ∀ t : ℕ, (∀ v, d v = 0 → t • b v = 0) → P ∣ t) {u : AddCircle (1 : ℚ)}
    (hu : i • u = 0) : ∃ v, b v = u := by
  have : Finite b.range := by
    have hfin : Finite (AddSubgroup.zmultiples (((1 : ℚ) / N : ℚ) : AddCircle (1 : ℚ))) := by
      refine Nat.finite_of_card_ne_zero ?_
      rwa [Nat.card_zmultiples, AddCircle.addOrderOf_period_div (Nat.pos_of_ne_zero hN0)]
    have hle : b.range ≤ AddSubgroup.zmultiples (((1 : ℚ) / N : ℚ) : AddCircle (1 : ℚ)) := by
      rintro _ ⟨v, rfl⟩
      exact mem_zmultiples_of_nsmul_eq_zero hN0 (hN v)
    exact Finite.Set.subset _ hle
  let B₀ : AddSubgroup b.range := (d.ker.map b).addSubgroupOf b.range
  have hB₀ : P ∣ Nat.card B₀ := by
    refine hP _ fun v hv ↦ ?_
    have h1 := card_nsmul_eq_zero' (x := (⟨⟨b v, v, rfl⟩, ⟨v, hv, rfl⟩⟩ : B₀))
    exact congrArg (fun z : B₀ ↦ ((z : b.range) : AddCircle (1 : ℚ))) h1
  obtain ⟨w, hw, hwb⟩ : B₀.index • (⟨b v₁, v₁, rfl⟩ : b.range) ∈ B₀ :=
    B₀.nsmul_index_mem _
  have h1 : (i : ℤ) ∣ B₀.index * (P : ℤ) := by
    have h2 := hi (B₀.index • v₁ - w) (by
      rw [map_sub, map_nsmul, hwb]
      exact sub_self _)
    rwa [map_sub, map_nsmul, hv₁, show d w = 0 from hw, sub_zero, nsmul_eq_mul] at h2
  have h2 : i ∣ Nat.card b.range := by
    rw [← B₀.card_mul_index, mul_comm]
    exact (Int.natCast_dvd_natCast.mp (by exact_mod_cast h1)).trans (mul_dvd_mul_left _ hB₀)
  obtain ⟨m, hm⟩ := h2
  exact mem_of_card_nsmul_eq_zero b.range (by rw [hm, mul_nsmul, hu, nsmul_zero])

variable {k F Kb L : Type} [Field k] [Field F] [Algebra k F] [Field Kb] [Algebra k Kb]
  [Field L] [Algebra Kb L] [Algebra (Kb ⊗[k] F) L] [IsScalarTower Kb (Kb ⊗[k] F) L]
  [IsFractionRing (Kb ⊗[k] F) L] [IsAlgClosure k Kb] [CharZero k]
  {hL : TauCeti.IsFunctionField Kb L}

omit [IsAlgClosure k Kb] [CharZero k] in
/-- A cocycle that differs from an obstruction of `D` by a coboundary is an obstruction of `D`. -/
theorem IsObstruction.of_isUnitCoboundary_div {D : TauCeti.Divisor Kb L} {g : Gal(Kb/k) → Lˣ}
    {c c' : Gal(Kb/k) × Gal(Kb/k) → Kbˣ} (h : IsObstruction F hL D g c)
    (hc : IsUnitCoboundary (c' / c)) : ∃ g', IsObstruction F hL D g' c' := by
  obtain ⟨b, hb, hbc⟩ := hc
  refine ⟨fun σ ↦ constL (b σ) * g σ, (hb.comp constL).mul h.isLocallyConstant, fun σ ↦ ?_,
    fun σ τ ↦ ?_⟩
  · rw [TauCeti.Divisor.principal_mul, principal_constL, zero_add, h.principal_eq]
  · have h1 : c' (σ, τ) * b (σ * τ) = unitsAct σ (b τ) * b σ * c (σ, τ) := by
      rw [← hbc, Pi.div_apply, mul_right_comm, div_mul_cancel]
    rw [map_mul, funAct_constL, mul_mul_mul_comm, h.mul_eq, ← mul_assoc, ← mul_assoc, ← map_mul,
      ← map_mul, ← map_mul, h1, mul_comm (b σ)]

/-- **Every class killed by the index is an obstruction**, for a curve over a `p`-adic field with
period `P`, given Abel data `ab` over `K̄` in a Galois module `A` with enough classes of invariants
modulo `P`. Compare `dvd_period_add_one_sub_genus_of_abelIso`. -/
theorem exists_isObstruction_eq_of_abelIso {A : Type} [AddCommGroup A]
    [DistribMulAction Gal(Kb/k) A] (p : ℕ) [Fact p.Prime] [Algebra ℚ_[p] k]
    [FiniteDimensional ℚ_[p] k] (hF : IsCurveFunctionField k F) (hLc : IsCurveFunctionField Kb L)
    (ab : AbelIso hL A)
    (hab : ∀ (σ : Gal(Kb/k)) (D : TauCeti.Divisor Kb L), degree D = 0 →
      abelSum ab.α (divAct F σ D) = σ • abelSum ab.α D)
    (hA : ∀ x : A, IsLocallyConstant fun σ : Gal(Kb/k) ↦ σ • x)
    {P : ℕ} (hP0 : P ≠ 0) [Finite (AddSubgroup.torsionBy A (P : ℤ))]
    (hcard : Nat.card {x : FixedPoints.addSubgroup Gal(Kb/k) A // P • x = 0} ^ 2 *
        p ^ (Module.finrank ℚ_[p] k *
          padicValNat p (Nat.card (AddSubgroup.torsionBy A (P : ℤ)))) ≤
      Nat.card (FixedPoints.addSubgroup Gal(Kb/k) A ⧸
        (nsmulAddMonoidHom (α := FixedPoints.addSubgroup Gal(Kb/k) A) P).range) ^ 2)
    {i : ℕ} (hi : ∀ B : Divisor k F, (i : ℤ) ∣ B.deg)
    {D₁ : TauCeti.Divisor Kb L} (hD₁ : degree D₁ = P)
    (hinv : ∀ σ : Gal(Kb/k), ∃ f : Lˣ, principal hL f = divAct F σ D₁ - D₁)
    (hP : ∀ D : TauCeti.Divisor Kb L,
      (∀ σ : Gal(Kb/k), ∃ f : Lˣ, principal hL f = divAct F σ D - D) → (P : ℤ) ∣ degree D)
    {c₀ : Gal(Kb/k) × Gal(Kb/k) → Kbˣ} (hc₀ : c₀ ∈ unitCocycles k Kb)
    (hc₀i : IsUnitCoboundary (c₀ ^ i)) :
    ∃ (D : TauCeti.Divisor Kb L) (g : Gal(Kb/k) → Lˣ), IsObstruction F hL D g c₀ := by
  have : IsAlgClosed Kb := IsAlgClosure.isAlgClosed k
  have : CharZero Kb := charZero_of_injective_algebraMap (algebraMap k Kb).injective
  let := TauCeti.finiteExtensionValuativeRel ℚ_[p] k
  let := TauCeti.finiteExtensionNormedFieldTopology ℚ_[p] k
  have := TauCeti.finiteExtension_isNonarchimedeanLocalField ℚ_[p] k
  obtain ⟨I, hI⟩ := exists_unitCocycle_invariant k Kb
  -- divisors with invariant class
  let V : AddSubgroup (TauCeti.Divisor Kb L) :=
    { carrier := {D | ∀ σ : Gal(Kb/k), ∃ f : Lˣ, principal hL f = divAct F σ D - D}
      zero_mem' := fun σ ↦ ⟨1, by rw [TauCeti.Divisor.principal_one, map_zero, sub_zero]⟩
      add_mem' := by
        intro D E hD hE σ
        obtain ⟨f, hf⟩ := hD σ
        obtain ⟨g, hg⟩ := hE σ
        refine ⟨f * g, ?_⟩
        rw [TauCeti.Divisor.principal_mul, hf, hg, map_add]
        abel
      neg_mem' := by
        intro D hD σ
        obtain ⟨f, hf⟩ := hD σ
        refine ⟨f⁻¹, ?_⟩
        rw [TauCeti.Divisor.principal_inv, hf, map_neg]
        abel }
  choose g c hgc using fun D : V ↦ exists_isObstruction hF hL D.2
  -- the obstruction
  have hIeq (D : V) (g' : Gal(Kb/k) → Lˣ) (c' : Gal(Kb/k) × Gal(Kb/k) → Kbˣ)
      (h' : IsObstruction F hL (D : TauCeti.Divisor Kb L) g' c') :
      I (Additive.ofMul ⟨c', h'.mem_unitCocycles⟩) =
        I (Additive.ofMul ⟨c D, (hgc D).mem_unitCocycles⟩) := by
    rw [← sub_eq_zero, ← map_sub, ← ofMul_div, hI]
    exact h'.isUnitCoboundary_div (hgc D)
  let b : V →+ AddCircle (1 : ℚ) :=
    AddMonoidHom.mk' (fun D ↦ I (Additive.ofMul ⟨c D, (hgc D).mem_unitCocycles⟩)) fun D E ↦ by
      rw [← hIeq (D + E) _ _ ((hgc D).add (hgc E)), ← map_add]
      rfl
  have hbt (D : V) (t : ℕ) : t • b D = 0 ↔ IsUnitCoboundary (c D ^ t) := by
    change t • I _ = 0 ↔ _
    rw [← map_nsmul, ← ofMul_pow, hI]
    rfl
  let v₁ : V := ⟨D₁, hinv⟩
  -- Riemann–Roch for the divisors `m D₁ + D` with `deg D = 0` and a large `m`
  obtain ⟨m₀, hm₀⟩ := TauCeti.exists_forall_dim_eq_degree_add_one_sub_genus hL
    (ConstantExtension.closed hLc)
  let m : ℕ := m₀.toNat + (TauCeti.genus Kb L : ℤ).toNat + 1
  let N : ℕ := TauCeti.Divisor.dim (m • D₁)
  have hP1 : (1 : ℤ) ≤ P := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hP0
  have hdegm : degree (m • D₁) = (m : ℤ) * P := by rw [map_nsmul, hD₁, nsmul_eq_mul]
  have hm1 : (m : ℤ) ≤ (m : ℤ) * P := le_mul_of_one_le_right (Int.natCast_nonneg m) hP1
  have hm2 : m₀ ≤ (m : ℤ) * P := by omega
  have hdim (w : V) (hw : degree (w : TauCeti.Divisor Kb L) = 0) :
      TauCeti.Divisor.dim ((m • v₁ + w : V) : TauCeti.Divisor Kb L) = N := by
    have h1 : degree ((m • v₁ + w : V) : TauCeti.Divisor Kb L) = (m : ℤ) * P := by
      rw [AddSubgroup.coe_add, map_add, hw, add_zero, AddSubgroup.coe_nsmul]
      exact hdegm
    have h2 := hm₀ _ (hm2.trans_eq h1.symm)
    have h3 := hm₀ _ (hm2.trans_eq hdegm.symm)
    rw [h1] at h2
    rw [hdegm] at h3
    exact_mod_cast h2.trans h3.symm
  have hN0 : N ≠ 0 := by
    have h3 := hm₀ _ (hm2.trans_eq hdegm.symm)
    rw [hdegm] at h3
    omega
  have hker (w : V) (hw : degree (w : TauCeti.Divisor Kb L) = 0) :
      N • (m • b v₁ + b w) = 0 := by
    have h1 := (hbt (m • v₁ + w) _).mpr (hgc (m • v₁ + w)).isUnitCoboundary_pow_dim
    rwa [hdim w hw, map_add, map_nsmul] at h1
  have hker1 : N • m • b v₁ = 0 := by
    have h1 := hker 0 (map_zero degree)
    rwa [map_zero, add_zero] at h1
  have hker2 (w : V) (hw : degree (w : TauCeti.Divisor Kb L) = 0) : N • b w = 0 := by
    have h1 := hker w hw
    rwa [nsmul_add, hker1, zero_add] at h1
  have hall (v : V) : (N * m) • b v = 0 := by
    obtain ⟨t, ht⟩ := hP v v.2
    have h1 := hker2 (v - t • v₁) (by
      rw [AddSubgroup.coe_sub, map_sub, AddSubgroup.coe_zsmul, map_zsmul, ht]
      change _ - t • degree D₁ = 0
      rw [hD₁, smul_eq_mul, mul_comm, sub_self])
    have h2 : b v = b (v - t • v₁) + t • b v₁ := by rw [map_sub, map_zsmul, sub_add_cancel]
    rw [h2, nsmul_add, mul_nsmul, h1, nsmul_zero, zero_add, smul_comm, mul_nsmul', hker1,
      smul_zero]
  obtain ⟨D, hD⟩ := exists_eq_of_degree_obstruction
    ((degree (k := Kb) (F := L)).comp V.subtype) b (P := P) (i := i) (v₁ := v₁) hD₁
    (fun D hD ↦ by
      have h1 := (hbt D 1).mp (by rw [one_smul, hD])
      rw [pow_one] at h1
      exact (hgc D).dvd_degree hF hi h1)
    (mul_ne_zero hN0 (Nat.succ_ne_zero _)) hall
    (fun t ht ↦ by
      obtain ⟨D, hD, hDinv⟩ := exists_invariant_degree_of_isUnitCoboundary_pow p hF ab hab hA hP0
        hcard hD₁ hinv (t := t) fun E g' c' hE h' ↦ by
          let E' : V := ⟨E, fun σ ↦ ⟨g' σ, h'.principal_eq σ⟩⟩
          have h1 := ht E' hE
          change t • I _ = 0 at h1
          rw [← hIeq E' g' c' h', ← map_nsmul, ← ofMul_pow, hI] at h1
          exact h1
      have h1 := hP D hDinv
      rw [hD] at h1
      exact Int.natCast_dvd_natCast.mp h1)
    (u := I (Additive.ofMul ⟨c₀, hc₀⟩)) (by
      rw [← map_nsmul, ← ofMul_pow, hI]
      exact hc₀i)
  refine ⟨D, (hgc D).of_isUnitCoboundary_div ?_⟩
  have h1 : I (Additive.ofMul ⟨c₀, hc₀⟩) - I (Additive.ofMul ⟨c D, (hgc D).mem_unitCocycles⟩) = 0 :=
    sub_eq_zero.mpr hD.symm
  rw [← map_sub, ← ofMul_div, hI] at h1
  exact h1

/-- There is a Galois invariant divisor of nonzero degree: the sum of the conjugates of a
point. -/
theorem exists_invariant_degree_ne_zero (hF : IsCurveFunctionField k F)
    (hL : TauCeti.IsFunctionField Kb L) :
    ∃ D : TauCeti.Divisor Kb L, degree D ≠ 0 ∧ ∀ σ : Gal(Kb/k), divAct F σ D = D := by
  classical
  have : IsAlgClosed Kb := IsAlgClosure.isAlgClosed k
  obtain ⟨R₀⟩ := TauCeti.Place.nonempty hL
  let R : TauCeti.Divisor Kb L := WeilDivisor.ofPoint R₀
  have hR : degree R = 1 := by
    rw [TauCeti.Divisor.degree_ofPoint, WeilPairing.degree_place hL]
    rfl
  have hfin := (isLocallyConstant_divAct F hF hL R).range_finite
  let S := hfin.toFinset
  refine ⟨∑ E ∈ S, E, ?_, fun σ ↦ ?_⟩
  · have h1 : ∀ E ∈ S, degree E = 1 := by
      intro E hE
      obtain ⟨σ, rfl⟩ := hfin.mem_toFinset.mp hE
      exact (degree_divAct F σ R).trans hR
    rw [map_sum, Finset.sum_congr rfl h1, Finset.sum_const, nsmul_one]
    have h2 : S.Nonempty := ⟨_, hfin.mem_toFinset.mpr ⟨1, rfl⟩⟩
    exact_mod_cast h2.card_pos.ne'
  · rw [map_sum]
    have h1 (τ : Gal(Kb/k)) (E) (hE : E ∈ S) : divAct F τ E ∈ S := by
      obtain ⟨ρ, rfl⟩ := hfin.mem_toFinset.mp hE
      exact hfin.mem_toFinset.mpr ⟨τ * ρ, divAct_mul F τ ρ R⟩
    have hone (B : TauCeti.Divisor Kb L) : divAct F (1 : Gal(Kb/k)) B = B :=
      (divAct F (1 : Gal(Kb/k))).injective (by rw [← divAct_mul, mul_one])
    refine Finset.sum_nbij' (divAct F σ) (divAct F σ⁻¹) (h1 σ) (h1 σ⁻¹) (fun E _ ↦ ?_)
      (fun E _ ↦ ?_) fun E _ ↦ rfl
    · rw [← divAct_mul, inv_mul_cancel, hone]
    · rw [← divAct_mul, mul_inv_cancel, hone]

/-- **Every class killed by the index is an obstruction.** Let `X` be a curve over a finite
extension `k` of `ℚ_p` with function field `F`, and `i` a common divisor of the degrees of the
divisors on `X`. Then every two-cocycle of `Gal(K̄/k)` in `K̄ˣ` whose class is killed by `i` is the
obstruction of an invariant divisor class on `X_{K̄}`. S. Lichtenbaum, *Duality theorems for curves
over p-adic fields*, Invent. Math. 7 (1969), 120–136, Theorem 3. -/
theorem exists_isObstruction_eq_of_isUnitCoboundary_pow (p : ℕ) [Fact p.Prime] [Algebra ℚ_[p] k]
    [FiniteDimensional ℚ_[p] k] (hF : IsCurveFunctionField k F)
    [IsFractionRing (Kbar k F ⊗[k] F) (geomField k F)]
    (hL : TauCeti.IsFunctionField (Kbar k F) (geomField k F)) {i : ℕ}
    (hi : ∀ B : Divisor k F, (i : ℤ) ∣ B.deg)
    {c₀ : Gal(Kbar k F/k) × Gal(Kbar k F/k) → (Kbar k F)ˣ} (hc₀ : c₀ ∈ unitCocycles k (Kbar k F))
    (hc₀i : IsUnitCoboundary (c₀ ^ i)) :
    ∃ (D : TauCeti.Divisor (Kbar k F) (geomField k F)) (g : Gal(Kbar k F/k) → (geomField k F)ˣ),
      IsObstruction F hL D g c₀ := by
  obtain ⟨D₀, hD₀, hD₀inv⟩ := exists_invariant_degree_ne_zero hF hL
  obtain ⟨P, hP0, ⟨D, hD, hinv⟩, hdvd⟩ := exists_isCurvePeriod hF hD₀
    ⟨D₀, rfl, fun σ ↦ ⟨1, by
      rw [TauCeti.Divisor.principal_one]
      exact (sub_eq_zero.mpr (hD₀inv σ)).symm⟩⟩
  obtain ⟨ab, hab⟩ := exists_abelIso_transport hF (geomField k F) hL
  let := pointAction hF.jacobian (Kbar k F)
  have : Finite (AddSubgroup.torsionBy (hF.jacobian.Point (Kbar k F)) (P : ℤ)) := by
    refine Nat.finite_of_card_ne_zero ?_
    rw [card_torsionBy_point _ _ hP0.ne']
    exact pow_ne_zero _ hP0.ne'
  exact exists_isObstruction_eq_of_abelIso p hF (isCurveFunctionField_geomField hF) ab hab
    (fun x ↦ isLocallyConstant_map_apply x) hP0.ne'
    (card_fixedPoints_quotient_nsmul hF.jacobian (Kbar k F) p hP0.ne').le hi hD hinv
    (fun E hE ↦ hdvd _ ⟨E, rfl, hE⟩) hc₀ hc₀i

end SectionConjecture.Standard
