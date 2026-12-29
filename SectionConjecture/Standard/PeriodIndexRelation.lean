import SectionConjecture.PartI.ConstantGenus
import SectionConjecture.Standard.InvariantDivisorDegree
import SectionConjecture.Standard.ObstructionDeterminant
import SectionConjecture.Standard.PeriodObstruction

/-!
# The index divides `period + 1 - genus`

Let `X` be a curve of genus `g` over a finite extension `k` of `ℚ_p`. The Brauer obstruction is a
homomorphism `b` from the group of divisors on `X_{K̄}` with invariant class to `Br(k) = ℚ/ℤ`.
Let `P` be the period of `X`.

* The index divides `deg D` when `b(D) = 0` (`IsObstruction.dvd_degree`).
* `(P + 1 - g) b(D) = 0` when `deg D = P`: by Riemann–Roch, `mP + 1 - g` is the dimension of
  `L(mD)` for large `m`, and kills `b(mD)` (`IsObstruction.isUnitCoboundary_pow_dim`).
* `P` divides every integer that kills the obstructions of degree zero
  (`exists_invariant_degree_of_isUnitCoboundary_pow`).

The image of `b` is therefore a finite cyclic group, whose order divides `P + 1 - g`, and the index
divides that order (`dvd_of_degree_obstruction`). This is the argument of S. Lichtenbaum, *Duality
theorems for curves over p-adic fields*, Invent. Math. 7 (1969), 120–136, Theorem 7; see J. Stix,
*On the period-index problem in light of the section conjecture*, arXiv:0802.4125, Theorem 10.
-/

noncomputable section

namespace SectionConjecture.Standard

open TauCeti.AlgebraicGeometry AbelKummer ConstantExtension
open TauCeti.Divisor (principal degree eval)
open scoped TensorProduct

/-- The group theory behind the relation between period, index and genus: `b` is the obstruction,
`P` the period, `i` the index and `N = P + 1 - g`. -/
theorem dvd_of_degree_obstruction {V : Type*} [AddCommGroup V] (d : V →+ ℤ)
    (b : V →+ AddCircle (1 : ℚ)) {i N : ℤ} {P : ℕ} (hd : ∀ v, (P : ℤ) ∣ d v) {v₁ : V}
    (hv₁ : d v₁ = P) (hi : ∀ v, b v = 0 → i ∣ d v) (hN : ∀ v, d v = P → N • b v = 0)
    (hP : ∀ t : ℕ, (∀ v, d v = 0 → t • b v = 0) → P ∣ t) : i ∣ N := by
  rcases eq_or_ne N 0 with rfl | hN0
  · exact dvd_zero i
  -- the image of `b` is finite cyclic, of order dividing `N`
  have hker (v : V) (hv : d v = 0) : N • b v = 0 := by
    have h1 := hN (v₁ + v) (by rw [map_add, hv₁, hv, add_zero])
    rwa [map_add, smul_add, hN v₁ hv₁, zero_add] at h1
  have hall (v : V) : N • b v = 0 := by
    obtain ⟨m, hm⟩ := hd v
    have h1 := hker (v - m • v₁) (by rw [map_sub, map_zsmul, hv₁, hm, smul_eq_mul, mul_comm,
      sub_self])
    rwa [map_sub, map_zsmul, smul_sub, smul_comm, hN v₁ hv₁, smul_zero, sub_zero] at h1
  let u : AddCircle (1 : ℚ) := ((N : ℚ)⁻¹ : ℚ)
  have hNQ : (N : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hN0
  have hle : b.range ≤ AddSubgroup.zmultiples u := by
    rintro _ ⟨v, rfl⟩
    have h1 := hall v
    obtain ⟨q, hq⟩ := QuotientAddGroup.mk_surjective (b v)
    rw [← hq] at h1 ⊢
    obtain ⟨m, hm⟩ := (AddCircle.coe_eq_zero_iff (1 : ℚ) (x := N • q)).mp h1
    refine ⟨m, ?_⟩
    change ((m • (N : ℚ)⁻¹ : ℚ) : AddCircle (1 : ℚ)) = (q : AddCircle (1 : ℚ))
    congr 1
    rw [zsmul_one, zsmul_eq_mul] at hm
    rw [zsmul_eq_mul, hm, mul_comm (N : ℚ), mul_inv_cancel_right₀ hNQ]
  have hu : IsOfFinAddOrder u := by
    refine isOfFinAddOrder_iff_zsmul_eq_zero.mpr ⟨N, hN0, ?_⟩
    change ((N • (N : ℚ)⁻¹ : ℚ) : AddCircle (1 : ℚ)) = 0
    rw [zsmul_eq_mul, mul_inv_cancel₀ hNQ]
    exact AddCircle.coe_period 1
  have : Finite (AddSubgroup.zmultiples u) := hu.finite_zmultiples
  have : Finite b.range := Finite.Set.subset _ hle
  have : IsAddCyclic b.range :=
    isAddCyclic_of_injective (AddSubgroup.inclusion hle) (AddSubgroup.inclusion_injective hle)
  have hcard : (Nat.card b.range : ℤ) ∣ N := by
    rw [← IsAddCyclic.exponent_eq_card, Int.natCast_dvd,
      AddMonoid.exponent_dvd_iff_forall_nsmul_eq_zero]
    rintro ⟨_, v, rfl⟩
    refine Subtype.ext ?_
    change N.natAbs • b v = 0
    rcases Int.natAbs_eq N with h | h
    · rw [← natCast_zsmul, ← h, hall]
    · rw [← natCast_zsmul, ← neg_eq_zero, ← neg_zsmul, ← h, hall]
  refine dvd_trans ?_ hcard
  let B₀ : AddSubgroup b.range := (d.ker.map b).addSubgroupOf b.range
  have hB₀ : P ∣ Nat.card B₀ := by
    refine hP _ fun v hv ↦ ?_
    have h1 := card_nsmul_eq_zero' (x := (⟨⟨b v, v, rfl⟩, ⟨v, hv, rfl⟩⟩ : B₀))
    exact congrArg (fun z : B₀ ↦ ((z : b.range) : AddCircle (1 : ℚ))) h1
  obtain ⟨w, hw, hwb⟩ : B₀.index • (⟨b v₁, v₁, rfl⟩ : b.range) ∈ B₀ :=
    B₀.nsmul_index_mem _
  have h1 : i ∣ B₀.index * (P : ℤ) := by
    have h2 := hi (B₀.index • v₁ - w) (by
      rw [map_sub, map_nsmul, hwb]
      exact sub_self _)
    rwa [map_sub, map_nsmul, hv₁, show d w = 0 from hw, sub_zero, nsmul_eq_mul] at h2
  refine h1.trans ?_
  rw [← B₀.card_mul_index, mul_comm (B₀.index : ℤ), Nat.cast_mul]
  exact mul_dvd_mul_right (Int.natCast_dvd_natCast.mpr hB₀) _

variable {k F Kb L : Type} [Field k] [Field F] [Algebra k F] [Field Kb] [Algebra k Kb]
  [Field L] [Algebra Kb L] [Algebra (Kb ⊗[k] F) L] [IsScalarTower Kb (Kb ⊗[k] F) L]
  [IsFractionRing (Kb ⊗[k] F) L] [IsAlgClosure k Kb] [CharZero k]
  {hL : TauCeti.IsFunctionField Kb L}
  {A : Type} [AddCommGroup A] [DistribMulAction Gal(Kb/k) A]

/-- **The index divides `P + 1 - g`**, for a curve over a `p`-adic field with period `P`, given Abel
data `ab` over `K̄` in a Galois module `A` with enough classes of invariants modulo `P`. -/
theorem dvd_period_add_one_sub_genus_of_abelIso (p : ℕ) [Fact p.Prime] [Algebra ℚ_[p] k]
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
    {i : ℤ} (hi : ∀ B : Divisor k F, i ∣ B.deg)
    {D₁ : TauCeti.Divisor Kb L} (hD₁ : degree D₁ = P)
    (hinv : ∀ σ : Gal(Kb/k), ∃ f : Lˣ, principal hL f = divAct F σ D₁ - D₁)
    (hP : ∀ D : TauCeti.Divisor Kb L,
      (∀ σ : Gal(Kb/k), ∃ f : Lˣ, principal hL f = divAct F σ D - D) → (P : ℤ) ∣ degree D) :
    i ∣ (P : ℤ) + 1 - genus k F := by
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
  refine dvd_of_degree_obstruction ((degree (k := Kb) (F := L)).comp V.subtype) b (P := P)
    (v₁ := ⟨D₁, hinv⟩) (fun D ↦ hP D D.2) hD₁ (fun D hD ↦ ?_) (fun D hD ↦ ?_) fun t ht ↦ ?_
  · have h1 := (hbt D 1).mp (by rw [one_smul, hD])
    rw [pow_one] at h1
    exact (hgc D).dvd_degree hF hi h1
  · -- Riemann–Roch for the multiples of `D`
    have hD' : degree (D : TauCeti.Divisor Kb L) = P := hD
    obtain ⟨m₀, hm₀⟩ := TauCeti.exists_forall_dim_eq_degree_add_one_sub_genus hL
      (ConstantExtension.closed hLc)
    rw [← genus_eq_tauCeti, ConstantExtension.genus_eq hF hLc] at hm₀
    have hrr (m : ℕ) (hm : m₀ ≤ m) :
        ((m : ℤ) * ((m : ℤ) * P + 1 - genus k F)) • b D = 0 := by
      have h1 : degree ((m • D : V) : TauCeti.Divisor Kb L) = (m : ℤ) * P := by
        rw [AddSubgroup.coe_nsmul, map_nsmul, hD', nsmul_eq_mul]
      have h2 := hm₀ ((m • D : V) : TauCeti.Divisor Kb L) (by
        rw [h1]
        have h3 : (1 : ℤ) ≤ P := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hP0
        nlinarith [Int.natCast_nonneg m])
      have h3 := (hbt (m • D) _).mpr (hgc (m • D)).isUnitCoboundary_pow_dim
      rwa [← natCast_zsmul, h2, h1, map_nsmul, ← natCast_zsmul, smul_smul, mul_comm] at h3
    let m := m₀.toNat
    have hm : m₀ ≤ m := Int.self_le_toNat m₀
    have e0 := hrr m hm
    have e1 := hrr (m + 1) (by push_cast; omega)
    have e2 := hrr (m + 2) (by push_cast; omega)
    have key : (P : ℤ) + 1 - genus k F =
        (1 + 2 * (m : ℤ)) * (((m + 1 : ℕ) : ℤ) * (((m + 1 : ℕ) : ℤ) * P + 1 - genus k F)) -
        (1 + (m : ℤ)) * ((m : ℤ) * ((m : ℤ) * P + 1 - genus k F)) -
        (m : ℤ) * (((m + 2 : ℕ) : ℤ) * (((m + 2 : ℕ) : ℤ) * P + 1 - genus k F)) := by
      push_cast
      ring
    rw [key, sub_smul, sub_smul, mul_smul (1 + 2 * (m : ℤ)), mul_smul (1 + (m : ℤ)),
      mul_smul (m : ℤ) (((m + 2 : ℕ) : ℤ) * _), e0, e1, e2]
    simp only [smul_zero, sub_zero]
  · obtain ⟨D, hD, hDinv⟩ := exists_invariant_degree_of_isUnitCoboundary_pow p hF ab hab hA hP0
      hcard hD₁ hinv (t := t) fun E g' c' hE h' ↦ by
        let E' : V := ⟨E, fun σ ↦ ⟨g' σ, h'.principal_eq σ⟩⟩
        have h1 := ht E' hE
        change t • I _ = 0 at h1
        rw [← hIeq E' g' c' h', ← map_nsmul, ← ofMul_pow, hI] at h1
        exact h1
    have h1 := hP D hDinv
    rw [hD] at h1
    exact Int.natCast_dvd_natCast.mp h1

end SectionConjecture.Standard
