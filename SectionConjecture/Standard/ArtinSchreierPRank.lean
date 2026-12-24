import SectionConjecture.Standard.ArtinSchreierGenus
import SectionConjecture.Standard.WeilPairing
import SectionConjecture.Standard.ArtinSchreierDifferent
import SectionConjecture.Ported.WeilCurves.Hurwitz.Lift
import Mathlib.RepresentationTheory.Homological.GroupCohomology.Hilbert90

/-!
# The `p`-rank of an Artin–Schreier curve

Let `F = k(x, y)`, `y^p − y = P(x)`, be an Artin–Schreier function field over an algebraically
closed field `k` of characteristic `p`, with `deg P` prime to `p`. We show `Pic⁰(F)[p] = 0`
(#961), through the Galois group `G = ⟨σ⟩`, `σ y = y + 1`, of `F / k(x)`.

This file is work in progress: so far it has the Galois group and its action on places and
divisors.
-/

noncomputable section

open Module Polynomial IntermediateField
open scoped IntermediateField

namespace SectionConjecture.ArtinSchreierPRank

open WeilCurves.FunctionField ArtinSchreierGenus

/-- The places of `WeilCurves`. -/
local notation "WPlace" => WeilCurves.FunctionField.Place

/-- The divisors of `WeilCurves`. -/
local notation "WDivisor" => WeilCurves.FunctionField.Divisor

/-- The divisor of a function, in `WeilCurves`. -/
local notation "wdiv" => WeilCurves.FunctionField.Divisor.div

/-! ### The Galois group -/

section Galois

variable {k F : Type} [Field k] [Field F] [Algebra k F] {p : ℕ} [hp : Fact p.Prime] [CharP k p]
  {x y : F} {f : k[X]}

omit hp in
theorem charP_of_charP (p : ℕ) [CharP k p] : CharP F p :=
  charP_of_injective_algebraMap (algebraMap k F).injective p

theorem aeval_asPoly_add_natCast (hxy : y ^ p - y = aeval x f) (n : ℕ) :
    aeval (y + n) (asPoly x p f) = 0 := by
  have := charP_of_charP (k := k) (F := F) p
  have hn : (n : F) ^ p = n := by
    have := map_natCast (frobenius F p) n
    rwa [frobenius_def] at this
  have h := aeval_asPoly (x := x) (Q := f) hxy
  simp only [asPoly, map_sub, map_pow, aeval_X, aeval_C] at h ⊢
  rw [add_pow_char, hn]
  linear_combination h

/-- **The Artin–Schreier automorphism** `σ : y ↦ y + 1` of `F / k(x)`: it generates
`Gal(F / k(x))`, a group of order `p`. -/
theorem exists_generator (hgen : IntermediateField.adjoin k {x, y} = ⊤)
    (hxy : y ^ p - y = aeval x f) (hfin : finrank k⟮x⟯ F = p) :
    ∃ σ : F ≃ₐ[k⟮x⟯] F, σ y = y + 1 ∧ σ ^ p = 1 ∧ IsGalois k⟮x⟯ F ∧
      ∀ g : F ≃ₐ[k⟮x⟯] F, g ∈ Subgroup.zpowers σ := by
  have := charP_of_charP (k := k) (F := F) p
  have hint := isIntegral_of_asPoly (x := x) (Q := f) hxy
  set pb := PowerBasis.ofAdjoinEqTop hint (adjoin_eq_top_of_adjoin hgen hxy)
  have hpbgen : pb.gen = y := rfl
  have hmin := minpoly_eq hgen hxy hfin
  have hfd : FiniteDimensional k⟮x⟯ F := pb.finite
  have hroot : aeval (y + 1) (minpoly k⟮x⟯ pb.gen) = 0 := by
    rw [hpbgen, hmin]
    simpa using aeval_asPoly_add_natCast hxy 1
  set σ : F ≃ₐ[k⟮x⟯] F := (algEquivEquivAlgHom k⟮x⟯ F).symm (pb.lift (y + 1) hroot)
  have hσ : σ y = y + 1 := pb.lift_gen (y + 1) hroot
  have hpow : ∀ n : ℕ, (σ ^ n) y = y + n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ, AlgEquiv.mul_apply, hσ, map_add, ih, map_one]
      push_cast; ring
  have hext : ∀ g h : F ≃ₐ[k⟮x⟯] F, g y = h y → g = h := fun g h hgh ↦
    AlgEquiv.coe_toAlgHom_injective (pb.algHom_ext hgh)
  have hσp : σ ^ p = 1 := hext _ _ (by rw [hpow, CharP.cast_eq_zero, add_zero]; rfl)
  have hinj : Function.Injective fun i : Fin p ↦ σ ^ (i : ℕ) := by
    intro i j hij
    have := congrArg (fun g : F ≃ₐ[k⟮x⟯] F ↦ g y) hij
    simp only [hpow, add_right_inj] at this
    have hmod := (CharP.natCast_eq_natCast F p).mp this
    exact Fin.ext (Nat.ModEq.eq_of_lt_of_lt hmod i.2 j.2)
  have hcard_le : Nat.card (F ≃ₐ[k⟮x⟯] F) ≤ p := by
    rw [Nat.card_congr (algEquivEquivAlgHom k⟮x⟯ F).toEquiv, ← hfin]
    exact card_algHom_le_finrank k⟮x⟯ F F
  have hcard_ge : p ≤ Nat.card (F ≃ₐ[k⟮x⟯] F) := by
    have := Nat.card_le_card_of_injective _ hinj
    rwa [Nat.card_eq_fintype_card, Fintype.card_fin] at this
  have hcard : Nat.card (F ≃ₐ[k⟮x⟯] F) = p := le_antisymm hcard_le hcard_ge
  have hgal : IsGalois k⟮x⟯ F := IsGalois.of_card_aut_eq_finrank _ _ (by rw [hcard, hfin])
  have hσ1 : σ ≠ 1 := by
    intro h
    have := congrArg (fun g : F ≃ₐ[k⟮x⟯] F ↦ g y) h
    rw [hσ, AlgEquiv.one_apply, add_eq_left] at this
    exact one_ne_zero this
  have hord : orderOf σ = p := by
    rcases hp.out.eq_one_or_self_of_dvd _ (orderOf_dvd_of_pow_eq_one hσp) with h | h
    · exact absurd (orderOf_eq_one_iff.mp h) hσ1
    · exact h
  have htop : Subgroup.zpowers σ = ⊤ := by
    apply Subgroup.eq_top_of_card_eq
    rw [Nat.card_zpowers, hord, hcard]
  exact ⟨σ, hσ, hσp, hgal, fun g ↦ htop ▸ Subgroup.mem_top g⟩

end Galois

/-! ### The action on places and divisors -/

section Action

variable {k F K : Type} [Field k] [Field F] [Algebra k F] [Field K] [Algebra k K] [Algebra K F]
  [IsScalarTower k K F]

/-- The place `g Q = {z | g⁻¹ z ∈ Q}`. -/
def smulPlace (g : F ≃ₐ[K] F) (Q : WPlace k F) : WPlace k F :=
  ⟨Q.1.comap g.symm.toAlgHom.toRingHom, fun htop ↦ Q.ne_top (top_unique fun z _ ↦ by
      have : g z ∈ Q.1.comap g.symm.toAlgHom.toRingHom := by
        rw [htop]; exact ValuationSubring.mem_top _
      simpa using ValuationSubring.mem_comap.mp this),
    fun c ↦ ValuationSubring.mem_comap.mpr (by
      change g.symm (algebraMap k F c) ∈ Q.1
      rw [IsScalarTower.algebraMap_apply k K F, AlgEquiv.commutes,
        ← IsScalarTower.algebraMap_apply]
      exact Q.algebraMap_mem c)⟩

theorem mem_smulPlace {g : F ≃ₐ[K] F} {Q : WPlace k F} {z : F} :
    z ∈ (smulPlace g Q).1 ↔ g.symm z ∈ Q.1 := ValuationSubring.mem_comap

/-- `Gal(F/K)` acts on the places of `F`. -/
abbrev placeAction : MulAction (F ≃ₐ[K] F) (WPlace k F) where
  smul := smulPlace
  one_smul Q := Subtype.ext (ValuationSubring.ext _ _ fun z ↦ by
    change z ∈ (smulPlace 1 Q).1 ↔ _
    rw [mem_smulPlace]; rfl)
  mul_smul g h Q := Subtype.ext (ValuationSubring.ext _ _ fun z ↦ by
    change z ∈ (smulPlace (g * h) Q).1 ↔ z ∈ (smulPlace g (smulPlace h Q)).1
    rw [mem_smulPlace, mem_smulPlace, mem_smulPlace]; rfl)

attribute [local instance] placeAction Finsupp.comapDistribMulAction

theorem mem_smul {g : F ≃ₐ[K] F} {Q : WPlace k F} {z : F} :
    z ∈ (g • Q).1 ↔ g.symm z ∈ Q.1 :=
  show z ∈ (smulPlace g Q).1 ↔ _ from mem_smulPlace

theorem restrict_smul [Algebra.IsIntegral K F] (g : F ≃ₐ[K] F) (Q : WPlace k F) :
    (g • Q).restrict (K := K) = Q.restrict (K := K) :=
  Subtype.ext (ValuationSubring.ext _ _ fun c ↦ by
    rw [WeilCurves.FunctionField.Place.mem_restrict, WeilCurves.FunctionField.Place.mem_restrict,
      mem_smul, AlgEquiv.commutes])

variable [PerfectField k] [IsFunctionField k F]

theorem ord_smul (g : F ≃ₐ[K] F) (Q : WPlace k F) (z : F) :
    (g • Q).ord z = Q.ord (g.symm z) := by
  rcases eq_or_ne z 0 with rfl | hz
  · simp
  obtain ⟨a, ha⟩ := (g • Q).exists_ord_eq_one
  have ha0 : a ≠ 0 := by rintro rfl; simp at ha
  obtain ⟨π, hπ⟩ := Q.exists_ord_eq_one
  have hπ0 : π ≠ 0 := by rintro rfl; simp at hπ
  have hne : ∀ w : F, w ≠ 0 → g.symm w ≠ 0 := fun w hw ↦ by simpa using hw
  refine ord_eq_of_nonneg_iff (f := (g • Q).ord) (g := fun w ↦ Q.ord (g.symm w))
    (fun hx hy ↦ (g • Q).ord_mul hx hy)
    (fun hx hy ↦ by simp only [map_mul]; exact Q.ord_mul (hne _ hx) (hne _ hy))
    ha0 ha (b := g π) (by simpa using hπ0) (by simpa using hπ) (fun w hw ↦ ?_) hz
  have h1 := (g • Q).mem_iff_ord_nonneg (f := w)
  have h2 := Q.mem_iff_ord_nonneg (f := g.symm w)
  rw [or_iff_right hw] at h1
  rw [or_iff_right (hne w hw)] at h2
  rw [← h1, ← h2, mem_smul]

theorem div_smul (g : F ≃ₐ[K] F) (z : F) : wdiv k (g z) = g • wdiv k z := by
  refine Finsupp.ext fun Q ↦ ?_
  rw [Finsupp.comapSMul_apply, Divisor.div_apply, Divisor.div_apply, ord_smul,
    AlgEquiv.aut_inv, AlgEquiv.symm_symm]

theorem deg_eq_one [IsAlgClosed k] (Q : WPlace k F) : Q.deg = 1 := by
  have h := IsAlgClosed.algebraMap_bijective_of_isIntegral (k := k) (K := Q.ResidueField)
  rw [WeilCurves.FunctionField.Place.deg,
    ← (LinearEquiv.ofBijective (Algebra.linearMap k Q.ResidueField) h).finrank_eq,
    finrank_self]

theorem deg_eq_sum [IsAlgClosed k] (D : WDivisor k F) :
    D.deg = D.sum fun _ n ↦ n := by
  rw [WeilCurves.FunctionField.Divisor.deg]
  exact Finsupp.sum_congr fun Q _ ↦ by rw [deg_eq_one, Nat.cast_one, mul_one]

theorem deg_smul [IsAlgClosed k] (g : F ≃ₐ[K] F) (D : WDivisor k F) :
    (g • D).deg = D.deg := by
  rw [deg_eq_sum, deg_eq_sum, Finsupp.comapSMul_def,
    Finsupp.sum_mapDomain_index (fun _ ↦ rfl) (fun _ _ _ ↦ rfl)]

end Action

/-! ### Transitivity on fibres and ramification -/

section Fibres

attribute [local instance] placeAction Finsupp.comapDistribMulAction

variable {k F K : Type} [Field k] [Field F] [Algebra k F] [Field K] [Algebra k K] [Algebra K F]
  [IsScalarTower k K F] [PerfectField k] [IsFunctionField k K] [IsFunctionField k F]
  [FiniteDimensional K F]

theorem ord_prod (Q : WPlace k F) {ι : Type*} (s : Finset ι) (u : ι → F)
    (hu : ∀ i ∈ s, u i ≠ 0) : Q.ord (∏ i ∈ s, u i) = ∑ i ∈ s, Q.ord (u i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha,
      Q.ord_mul (hu a (Finset.mem_insert_self a s))
        (Finset.prod_ne_zero_iff.mpr fun i hi ↦ hu i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hu i (Finset.mem_insert_of_mem hi)]

omit [IsFunctionField k K] [FiniteDimensional K F] in
theorem ord_apply_eq (g : F ≃ₐ[K] F) (Q : WPlace k F) (z : F) :
    Q.ord (g z) = (g⁻¹ • Q).ord z := by
  rw [ord_smul, AlgEquiv.aut_inv, AlgEquiv.symm_symm]

/-- Some place of `F` does not lie over a given place `P` of `K`. -/
theorem exists_restrict_ne (P : WPlace k K) : ∃ Q₀ : WPlace k F, Q₀.restrict (K := K) ≠ P := by
  obtain ⟨t, ht, htP, -⟩ := exists_zero_only_at P
  have hT : Transcendental k (algebraMap K F t) :=
    (transcendental_algebraMap_iff (algebraMap K F).injective).mpr ht
  obtain ⟨Q₀, hQ₀⟩ := WeilCurves.FunctionField.Place.exists_ord_neg hT
  refine ⟨Q₀, fun h ↦ ?_⟩
  rw [ord_algebraMap_eq_ramIndex_mul, h] at hQ₀
  have := ramIndex_pos (K := K) Q₀
  nlinarith

/-- **The Galois group acts transitively on the places over a given place** (Stichtenoth,
Theorem 3.7.1). If `Q'` is not conjugate to `Q`, the approximation theorem gives `z` integral
over `P`, with `z ∈ m_{Q'}` and `z ≡ 1` at the conjugates of `Q`; then `N(z)` has positive order
at `Q'` and order `0` at `Q`, a contradiction. -/
theorem exists_smul_eq [IsGalois K F] {Q Q' : WPlace k F}
    (h : Q'.restrict (K := K) = Q.restrict (K := K)) : ∃ g : F ≃ₐ[K] F, g • Q = Q' := by
  classical
  set P := Q.restrict (K := K)
  by_contra hno
  push Not at hno
  set T := (finite_setOf_restrict_eq (L := F) P).toFinset
  have hT : ∀ Q'' : WPlace k F, Q'' ∈ T ↔ Q''.restrict (K := K) = P := fun Q'' ↦ by simp [T]
  obtain ⟨Q₀, hQ₀⟩ := exists_restrict_ne (F := F) P
  set orb : Set (WPlace k F) := Set.range fun g : F ≃ₐ[K] F ↦ g • Q
  set α : WPlace k F → F := fun Q'' ↦ if Q'' ∈ orb then 1 else 0
  set A : WDivisor k F := -(∑ Q'' ∈ T, Finsupp.single Q'' 1)
  have hA : ∀ Q'' ∈ T, -A Q'' = 1 := fun Q'' hQ'' ↦ by
    simp only [A, Finsupp.neg_apply, neg_neg, Finsupp.coe_finsetSum, Finset.sum_apply,
      Finsupp.single_apply]
    rw [Finset.sum_ite_eq']
    simp [hQ'']
  obtain ⟨z, hz⟩ := exists_approx A T Q₀ (fun h ↦ hQ₀ ((hT _).mp h)) α
  have horbT : ∀ g : F ≃ₐ[K] F, g • Q ∈ T := fun g ↦ (hT _).mpr (restrict_smul g Q)
  have hQ'T : Q' ∈ T := (hT _).mpr h
  have hQ'orb : Q' ∉ orb := by rintro ⟨g, hg⟩; exact hno g hg
  have hz1 : ∀ g : F ≃ₐ[K] F, z ≠ 0 ∧ (g • Q).ord z = 0 := by
    intro g
    have hαg : α (g • Q) = 1 := by simp [α, orb]
    have hzg := hz _ (horbT g)
    rw [hαg, hA _ (horbT g)] at hzg
    have hz0 : z ≠ 0 := by
      rintro rfl
      rcases hzg with h0 | h0
      · simp at h0
      · simp at h0
    refine ⟨hz0, ?_⟩
    rcases hzg with h0 | h0
    · rw [sub_eq_zero] at h0
      rw [← h0, WeilCurves.FunctionField.Place.ord_one]
    · have h1 : (1 : F) - z ≠ 0 := fun h ↦ by
        rw [h, WeilCurves.FunctionField.Place.ord_zero] at h0; omega
      have hz' : z = 1 + -(1 - z) := by ring
      rw [hz', (g • Q).ord_add_eq_of_lt one_ne_zero (neg_ne_zero.mpr h1)
        (by rw [WeilCurves.FunctionField.Place.ord_neg, WeilCurves.FunctionField.Place.ord_one];
            omega), WeilCurves.FunctionField.Place.ord_one]
  have hzmem : ∀ Q'' ∈ T, z ∈ Q''.1 := by
    intro Q'' hQ''
    have hα : α Q'' ∈ Q''.1 := by
      by_cases hc : Q'' ∈ orb
      · simp only [α, hc, ↓reduceIte]; exact one_mem _
      · simp only [α, hc, ↓reduceIte]; exact zero_mem _
    rcases hz Q'' hQ'' with h0 | h0
    · rw [sub_eq_zero] at h0; rw [← h0]; exact hα
    · have h2 : α Q'' - z ∈ Q''.1 := Q''.mem_of_ord_nonneg (by have := hA Q'' hQ''; omega)
      have := Q''.1.sub_mem hα h2
      rwa [sub_sub_cancel] at this
  have hzQ' : 1 ≤ Q'.ord z := by
    have hzq := hz Q' hQ'T
    rw [show α Q' = 0 by simp [α, hQ'orb], hA _ hQ'T, zero_sub,
      WeilCurves.FunctionField.Place.ord_neg] at hzq
    rcases hzq with h0 | h0
    · exact absurd (neg_eq_zero.mp h0) (hz1 1).1
    · exact h0
  have hgz : ∀ g : F ≃ₐ[K] F, g z ≠ 0 := fun g ↦ by
    simpa using (hz1 1).1
  have hN := Algebra.norm_eq_prod_automorphisms K z
  have hordQ : Q.ord (algebraMap K F (Algebra.norm K z)) = 0 := by
    rw [hN, ord_prod _ _ _ fun g _ ↦ hgz g]
    exact Finset.sum_eq_zero fun g _ ↦ by rw [ord_apply_eq]; exact (hz1 g⁻¹).2
  have hordQ' : 0 < Q'.ord (algebraMap K F (Algebra.norm K z)) := by
    rw [hN, ord_prod _ _ _ fun g _ ↦ hgz g, ← Finset.add_sum_erase _ _ (Finset.mem_univ 1)]
    have h1 : 1 ≤ Q'.ord ((1 : F ≃ₐ[K] F) z) := by simpa using hzQ'
    have h2 : 0 ≤ ∑ g ∈ Finset.univ.erase (1 : F ≃ₐ[K] F), Q'.ord (g z) :=
      Finset.sum_nonneg fun g _ ↦ by
        rw [ord_apply_eq]
        exact (g⁻¹ • Q').ord_nonneg_of_mem (hzmem _ ((hT _).mpr (by rw [restrict_smul, h])))
    linarith
  rw [ord_algebraMap_eq_ramIndex_mul] at hordQ hordQ'
  rw [h] at hordQ'
  have he := ramIndex_pos (K := K) Q
  have he' := ramIndex_pos (K := K) Q'
  have : P.ord (Algebra.norm K z) = 0 := by
    rcases mul_eq_zero.mp hordQ with h0 | h0
    · omega
    · exact h0
  rw [this, mul_zero] at hordQ'
  exact lt_irrefl _ hordQ'

end Fibres


end SectionConjecture.ArtinSchreierPRank
