import SectionConjecture.Standard.ArtinSchreierGenus
import SectionConjecture.Standard.WeilPairing
import SectionConjecture.Standard.ArtinSchreierDifferent
import SectionConjecture.Ported.WeilCurves.Hurwitz.Lift
import Mathlib.RepresentationTheory.Homological.GroupCohomology.Hilbert90

/-!
# The `p`-rank of an Artin–Schreier curve

Let `F = k(x, y)`, `y^p − y = P(x)`, be an Artin–Schreier function field over an algebraically
closed field `k` of characteristic `p`, with `deg P` prime to `p`. We show that `Pic⁰(F)` has no
`p`-torsion (`eq_zero_of_nsmul_eq_zero`, #961), through the Galois group `G = ⟨σ⟩`, `σ y = y + 1`,
of `F / K`, `K = k(x)`.

* `exists_generator`: `F / K` is Galois, and `σ` generates `G`, with `σ^p = 1`.
* `exists_smul_eq`: `G` acts transitively on the places over a place of `K`.
* `exists_div_eq_of_invariant`: as `K` has genus `0`, `F / K` is unramified outside `∞` and a
  single place `Q₀` lies over `∞`, every `G`-invariant divisor of degree `0` is principal.
* `exists_div_eq_of_sub`: by Hilbert 90, if `σ D − D` is principal, so is `D`.
* `exists_div_eq_of_nsmul`: with `τ = σ − 1`, `τ^{p − 1} ≡ 1 + σ + ⋯ + σ^{p − 1}` mod `p`, so
  `τ^{p − 1} D` is principal when `p D` is; descending, `D` is principal.

This is the case `G = ℤ/p` of the Deuring–Shafarevich formula. For the places we follow
H. Stichtenoth, *Algebraic Function Fields and Codes*, Theorem 3.7.1 and Proposition 3.7.8; for
the classes we use Hilbert 90. The places and divisors are those of `WeilCurves`; the last step
transfers the result to TauCeti's `Pic⁰`.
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


/-! ### Invariant divisors are principal -/

section Invariant

attribute [local instance] placeAction Finsupp.comapDistribMulAction

/-- On a function field of genus `0` over an algebraically closed field, every divisor of degree
`0` is principal: by Riemann–Roch, `ℓ(D) = 1`. -/
theorem exists_div_eq_of_genus_eq_zero {k K : Type} [Field k] [Field K] [Algebra k K]
    [IsAlgClosed k] [IsFunctionField k K] (hK : WeilCurves.FunctionField.genus k K = 0)
    (D : WDivisor k K) (hD : D.deg = 0) : ∃ h : K, h ≠ 0 ∧ wdiv k h = D := by
  have hell := WeilCurves.FunctionField.ell_eq_of_deg_gt (A := D) (by rw [hK, hD]; norm_num)
  rw [hD, hK] at hell
  have hpos : 0 < Module.finrank k (WeilCurves.FunctionField.Divisor.L D) := by
    unfold WeilCurves.FunctionField.Divisor.ell at hell; omega
  obtain ⟨⟨h, hmem⟩, hne⟩ := Module.finrank_pos_iff_exists_ne_zero.mp hpos
  have h0 : h ≠ 0 := fun h' ↦ hne (Subtype.ext h')
  have hA : 0 ≤ D + wdiv k h := (WeilCurves.FunctionField.Divisor.mem_L_of_ne_zero h0).mp hmem
  have hA0 : D + wdiv k h = 0 := by
    by_contra hne'
    have := WeilCurves.FunctionField.Divisor.deg_pos_of_nonneg_of_ne_zero hA hne'
    rw [WeilCurves.FunctionField.Divisor.deg_add, hD, Divisor.deg_div] at this
    exact lt_irrefl _ this
  exact ⟨h⁻¹, inv_ne_zero h0, by rw [Divisor.div_inv]; exact (neg_eq_of_add_eq_zero_left hA0)⟩

variable {k F K : Type} [Field k] [Field F] [Algebra k F] [Field K] [Algebra k K] [Algebra K F]
  [IsScalarTower k K F] [IsAlgClosed k] [IsFunctionField k K] [IsFunctionField k F]
  [FiniteDimensional K F]

/-- Every place of `K` lies under some place of `F`. -/
theorem exists_restrict_eq (P : WPlace k K) : ∃ Q : WPlace k F, Q.restrict (K := K) = P := by
  by_contra h
  push Not at h
  have h0 : conormOf F (Finsupp.single P 1) = 0 := Finsupp.ext fun Q ↦ by
    simp [conormOf_apply, Ne.symm (h Q)]
  have := deg_conormOf_single (L := F) P
  rw [h0, Divisor.deg_zero, deg_eq_one] at this
  have h1 := Module.finrank_pos (R := K) (M := F)
  push_cast at this
  omega

theorem div_algebraMap (h : K) :
    wdiv k (algebraMap K F h) = conormOf F (wdiv k h) :=
  Finsupp.ext fun Q ↦ by
    rw [Divisor.div_apply, conormOf_apply, Divisor.div_apply, ord_algebraMap_eq_ramIndex_mul]

variable [IsGalois K F]

/-- Let `F / K` be Galois, with `K` of genus `0`, unramified outside one place `P₀`, which has
one place `Q₀` over it. Then a `Gal(F/K)`-invariant divisor `E` of degree `0` on `F` is
principal: `E = Con(E_K) + E(Q₀) Q₀ = Con(E_K − deg(E_K) P₀)`. -/
theorem exists_div_eq_of_invariant (hK : WeilCurves.FunctionField.genus k K = 0)
    {P₀ : WPlace k K} {Q₀ : WPlace k F} (hQ₀ : Q₀.restrict (K := K) = P₀)
    (huniq : ∀ Q : WPlace k F, Q.restrict (K := K) = P₀ → Q = Q₀)
    (hunram : ∀ Q : WPlace k F, Q.restrict (K := K) ≠ P₀ → ramIndex K Q = 1)
    (E : WDivisor k F) (hE : E.deg = 0) (hinv : ∀ g : F ≃ₐ[K] F, g • E = E) :
    ∃ z : F, z ≠ 0 ∧ wdiv k z = E := by
  classical
  choose s hs using fun P : WPlace k K ↦ exists_restrict_eq (F := F) P
  have hconst : ∀ Q : WPlace k F, E (s (Q.restrict (K := K))) = E Q := by
    intro Q
    obtain ⟨g, hg⟩ := exists_smul_eq (K := K) (Q := s (Q.restrict (K := K))) (Q' := Q)
      (by rw [hs])
    calc E (s (Q.restrict (K := K))) = E (g⁻¹ • Q) :=
          (congrArg E (show g⁻¹ • Q = s (Q.restrict (K := K)) by
            rw [inv_smul_eq_iff]; exact hg.symm)).symm
      _ = (g • E) Q := (Finsupp.comapSMul_apply g E Q).symm
      _ = E Q := by rw [hinv]
  set EK : WDivisor k K := Finsupp.ofSupportFinite
    (fun P ↦ if P = P₀ then 0 else E (s P)) (by
      apply (E.support.finite_toSet.image fun Q ↦ Q.restrict (K := K)).subset
      intro P hP
      rw [Function.mem_support] at hP
      by_cases h : P = P₀
      · simp [h] at hP
      · simp only [h, ↓reduceIte] at hP
        exact ⟨s P, Finsupp.mem_support_iff.mpr hP, hs P⟩)
  have hEK : ∀ P, EK P = if P = P₀ then 0 else E (s P) := fun P ↦ rfl
  have hdec : E = conormOf F EK + Finsupp.single Q₀ (E Q₀) := Finsupp.ext fun Q ↦ by
    rw [Finsupp.add_apply, conormOf_apply, hEK, Finsupp.single_apply]
    by_cases hQ : Q = Q₀
    · subst hQ; simp [hQ₀]
    · have hr : Q.restrict (K := K) ≠ P₀ := fun h ↦ hQ (huniq Q h)
      simp only [hr, ↓reduceIte, hunram Q hr, one_mul, hconst, Ne.symm hQ, add_zero]
  have hdeg0 := hE
  rw [hdec, WeilCurves.FunctionField.Divisor.deg_add, deg_conormOf,
    WeilCurves.FunctionField.Divisor.deg_single, deg_eq_one] at hdeg0
  have hcon : conormOf F (Finsupp.single P₀ 1) = Finsupp.single Q₀ (finrank K F : ℤ) := by
    have h1 : conormOf F (Finsupp.single P₀ (1 : ℤ)) = Finsupp.single Q₀ (ramIndex K Q₀) :=
      Finsupp.ext fun Q ↦ by
        rw [conormOf_apply, Finsupp.single_apply, Finsupp.single_apply]
        by_cases hQ : Q = Q₀
        · subst hQ; simp [hQ₀]
        · have hr : Q.restrict (K := K) ≠ P₀ := fun h ↦ hQ (huniq Q h)
          simp [Ne.symm hr, Ne.symm hQ]
    have h2 := deg_conormOf_single (L := F) P₀
    rw [h1, WeilCurves.FunctionField.Divisor.deg_single, deg_eq_one, deg_eq_one] at h2
    rw [h1]
    congr 1
    simpa using h2
  set DK := EK - EK.deg • Finsupp.single P₀ (1 : ℤ)
  have hDK : DK.deg = 0 := by
    rw [Divisor.deg_sub, Divisor.deg_zsmul, WeilCurves.FunctionField.Divisor.deg_single, deg_eq_one]
    ring
  have hE' : conormOf F DK = E := by
    change conormOfHom F DK = E
    rw [map_sub, map_zsmul]
    change conormOf F EK - EK.deg • conormOf F (Finsupp.single P₀ 1) = E
    rw [hcon, Finsupp.smul_single, smul_eq_mul]
    conv_rhs => rw [hdec]
    have : E Q₀ = -(EK.deg * finrank K F) := by push_cast at hdeg0; linarith
    rw [this, Finsupp.single_neg, sub_eq_add_neg]
  obtain ⟨h, h0, hh⟩ := exists_div_eq_of_genus_eq_zero hK DK hDK
  exact ⟨algebraMap K F h, (_root_.map_ne_zero (algebraMap K F)).mpr h0,
    by rw [div_algebraMap, hh, hE']⟩

/-- **Hilbert 90 on divisors.** In the situation of `exists_div_eq_of_invariant`, let `σ`
generate `Gal(F/K)`. If `D` has degree `0` and `σ D − D` is principal, then `D` is principal.
If `σ D − D = div u`, then `N(u)` has no zeros or poles, so it is a constant `μ^n`; Hilbert 90
gives `u / μ = v / σ v`, and `D + div v` is invariant. -/
theorem exists_div_eq_of_sub (hK : WeilCurves.FunctionField.genus k K = 0)
    {P₀ : WPlace k K} {Q₀ : WPlace k F} (hQ₀ : Q₀.restrict (K := K) = P₀)
    (huniq : ∀ Q : WPlace k F, Q.restrict (K := K) = P₀ → Q = Q₀)
    (hunram : ∀ Q : WPlace k F, Q.restrict (K := K) ≠ P₀ → ramIndex K Q = 1)
    {σ : F ≃ₐ[K] F} (hσ : ∀ g : F ≃ₐ[K] F, g ∈ Subgroup.zpowers σ)
    (D : WDivisor k F) (hD : D.deg = 0) {u : F} (hu : u ≠ 0) (hdu : wdiv k u = σ • D - D) :
    ∃ z : F, z ≠ 0 ∧ wdiv k z = D := by
  classical
  have : IsCyclic (F ≃ₐ[K] F) := ⟨σ, hσ⟩
  have hord : ∀ Q : WPlace k F, Q.ord (algebraMap K F (Algebra.norm K u)) = 0 := by
    intro Q
    rw [Algebra.norm_eq_prod_automorphisms, ord_prod _ _ _ fun g _ ↦ by simpa using hu]
    have h1 : ∀ g : F ≃ₐ[K] F, Q.ord (g u) = D ((g * σ)⁻¹ • Q) - D (g⁻¹ • Q) := fun g ↦ by
      rw [ord_apply_eq, ← Divisor.div_apply, hdu, Finsupp.sub_apply, Finsupp.comapSMul_apply,
        mul_inv_rev, mul_smul]
    simp only [h1, Finset.sum_sub_distrib]
    rw [sub_eq_zero]
    exact Fintype.sum_equiv (Equiv.mulRight σ) _ _ fun g ↦ rfl
  have halg : IsAlgebraic k (Algebra.norm K u) :=
    (isAlgebraic_algebraMap_iff (algebraMap K F).injective).mp
      ((WeilCurves.FunctionField.Place.isAlgebraic_iff_forall_ord_eq_zero (K := F)).mpr hord)
  have hnat : (minpoly k (Algebra.norm K u)).natDegree = 1 :=
    natDegree_eq_of_degree_eq_some
      (IsAlgClosed.degree_eq_one_of_irreducible k (minpoly.irreducible halg.isIntegral))
  obtain ⟨c, hc⟩ := minpoly.natDegree_eq_one_iff.mp hnat
  have hn : 0 < finrank K F := Module.finrank_pos
  obtain ⟨μ, hμ⟩ := IsAlgClosed.exists_pow_nat_eq c hn
  have hN0 : Algebra.norm K u ≠ 0 := Algebra.norm_ne_zero_iff.mpr hu
  have hμ0 : algebraMap k F μ ≠ 0 := by
    intro h0
    rw [(_root_.map_eq_zero (algebraMap k F)).mp h0, zero_pow hn.ne'] at hμ
    exact hN0 (by rw [← hc, ← hμ, map_zero])
  set w := u * (algebraMap k F μ)⁻¹
  have hw : Algebra.norm K w = 1 := by
    rw [map_mul, Algebra.norm_inv, IsScalarTower.algebraMap_apply k K F, Algebra.norm_algebraMap,
      ← map_pow, hμ, hc, mul_inv_cancel₀ hN0]
  obtain ⟨v, hv⟩ := groupCohomology.exists_div_of_norm_eq_one hσ hw
  have hv0 : (v : F) ≠ 0 := v.ne_zero
  have hσv0 : σ (v : F) ≠ 0 := by simp
  have hdw : wdiv k u = wdiv k (v : F) - σ • wdiv k (v : F) := by
    have h1 : wdiv k w = wdiv k u := by
      rw [Divisor.div_mul hu (inv_ne_zero hμ0), Divisor.div_inv,
        Divisor.div_eq_zero_of_isAlgebraic (isAlgebraic_algebraMap μ), neg_zero, add_zero]
    rw [← h1, ← hv, Divisor.div_div hv0 hσv0, div_smul]
  set E := D + wdiv k (v : F) with hEdef
  have hσE : σ • E = E := by
    rw [hEdef, smul_add]
    have : σ • D = D + (wdiv k (v : F) - σ • wdiv k (v : F)) := by
      rw [← hdw, hdu]; abel
    rw [this]; abel
  have hinv : ∀ g : F ≃ₐ[K] F, g • E = E := by
    have hle : Subgroup.zpowers σ ≤ MulAction.stabilizer (F ≃ₐ[K] F) E :=
      Subgroup.zpowers_le.mpr (MulAction.mem_stabilizer_iff.mpr hσE)
    exact fun g ↦ MulAction.mem_stabilizer_iff.mp (hle (hσ g))
  have hEdeg : E.deg = 0 := by
    rw [WeilCurves.FunctionField.Divisor.deg_add, hD, Divisor.deg_div, add_zero]
  obtain ⟨z, hz0, hz⟩ := exists_div_eq_of_invariant hK hQ₀ huniq hunram E hEdeg hinv
  refine ⟨z * (v : F)⁻¹, mul_ne_zero hz0 (inv_ne_zero hv0), ?_⟩
  rw [Divisor.div_mul hz0 (inv_ne_zero hv0), Divisor.div_inv, hz, hEdef]
  abel

end Invariant

/-! ### The descent -/

section Descent

/-- `(X − 1)^{p − 1} ≡ 1 + X + ⋯ + X^{p − 1} mod p`. -/
theorem C_dvd_sub_geom (p : ℕ) [hp : Fact p.Prime] :
    C (p : ℤ) ∣ (X - 1 : ℤ[X]) ^ (p - 1) - ∑ i ∈ Finset.range p, X ^ i := by
  rw [C_dvd_iff_dvd_coeff]
  intro i
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  have h : Polynomial.map (Int.castRingHom (ZMod p))
      ((X - 1 : ℤ[X]) ^ (p - 1) - ∑ i ∈ Finset.range p, X ^ i) = 0 := by
    simp only [Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_one,
      Polynomial.map_sum]
    have hX : (X - 1 : (ZMod p)[X]) ≠ 0 := by simpa using X_sub_C_ne_zero (1 : ZMod p)
    apply mul_right_cancel₀ hX
    rw [sub_mul, ← pow_succ, Nat.sub_add_cancel hp.out.one_le, geom_sum_mul, sub_pow_char,
      one_pow, sub_self, zero_mul]
  have := congrArg (fun q ↦ q.coeff i) h
  simp only [Polynomial.coeff_map, eq_intCast, Polynomial.coeff_zero] at this
  exact this

attribute [local instance] placeAction Finsupp.comapDistribMulAction

variable {k F K : Type} [Field k] [Field F] [Algebra k F] [Field K] [Algebra k K] [Algebra K F]
  [IsScalarTower k K F] [IsAlgClosed k] [IsFunctionField k K] [IsFunctionField k F]
  [FiniteDimensional K F] [IsGalois K F]

/-- **The descent.** In the situation of `exists_div_eq_of_sub`, let `σ^p = 1`. If `D` has degree
`0` and `p D` is principal, then `D` is principal. With `τ = σ − 1`,
`τ^{p − 1} D = ∑ σ^i D + p R(σ) D` is principal, since `∑ σ^i D` is invariant; and if `τ E` is
principal, so is `E`. -/
theorem exists_div_eq_of_nsmul (p : ℕ) [hp : Fact p.Prime]
    (hK : WeilCurves.FunctionField.genus k K = 0)
    {P₀ : WPlace k K} {Q₀ : WPlace k F} (hQ₀ : Q₀.restrict (K := K) = P₀)
    (huniq : ∀ Q : WPlace k F, Q.restrict (K := K) = P₀ → Q = Q₀)
    (hunram : ∀ Q : WPlace k F, Q.restrict (K := K) ≠ P₀ → ramIndex K Q = 1)
    {σ : F ≃ₐ[K] F} (hσ : ∀ g : F ≃ₐ[K] F, g ∈ Subgroup.zpowers σ) (hσp : σ ^ p = 1)
    (D : WDivisor k F) (hD : D.deg = 0) {z : F} (hz : z ≠ 0) (hpD : wdiv k z = (p : ℤ) • D) :
    ∃ w : F, w ≠ 0 ∧ wdiv k w = D := by
  classical
  set Pr : AddSubgroup (WDivisor k F) :=
    { carrier := {D | ∃ w : F, w ≠ 0 ∧ wdiv k w = D}
      add_mem' := fun ⟨a, ha, hDa⟩ ⟨b, hb, hDb⟩ ↦
        ⟨a * b, mul_ne_zero ha hb, by rw [Divisor.div_mul ha hb, hDa, hDb]⟩
      zero_mem' := ⟨1, one_ne_zero, Divisor.div_one⟩
      neg_mem' := fun ⟨a, ha, hDa⟩ ↦ ⟨a⁻¹, inv_ne_zero ha, by rw [Divisor.div_inv, hDa]⟩ }
  have hmem : ∀ E, E ∈ Pr ↔ ∃ w : F, w ≠ 0 ∧ wdiv k w = E := fun E ↦ Iff.rfl
  set S : Module.End ℤ (WDivisor k F) :=
    (DistribSMul.toAddMonoidHom (WDivisor k F) σ).toIntLinearMap
  have hS : ∀ E, S E = σ • E := fun E ↦ rfl
  have hSpow : ∀ (i : ℕ) E, (S ^ i) E = (σ ^ i) • E := by
    intro i
    induction i with
    | zero => intro E; simp
    | succ i ih => intro E; simp only [pow_succ', Module.End.mul_apply, ih, hS, mul_smul]
  have hSmem : ∀ E ∈ Pr, S E ∈ Pr := fun E hE ↦ by
    obtain ⟨a, ha, hDa⟩ := hE
    exact ⟨σ a, by simpa using ha, by rw [div_smul, hDa, hS]⟩
  have hR : ∀ R : ℤ[X], ∀ E ∈ Pr, aeval S R E ∈ Pr := by
    intro R
    induction R using Polynomial.induction_on with
    | C a =>
      intro E hE
      rw [aeval_C, Module.algebraMap_end_apply]
      exact Pr.zsmul_mem hE a
    | add f g hf hg =>
      intro E hE
      rw [map_add, LinearMap.add_apply]
      exact Pr.add_mem (hf E hE) (hg E hE)
    | monomial n a ih =>
      intro E hE
      rw [pow_succ, ← mul_assoc, map_mul, Module.End.mul_apply, aeval_X]
      exact ih _ (hSmem E hE)
  set τ := S - 1
  have hτ : ∀ E, τ E = σ • E - E := fun E ↦ rfl
  have hdegS : ∀ E : WDivisor k F, (σ • E).deg = E.deg := fun E ↦ deg_smul σ E
  have hdegτ : ∀ (m : ℕ) (E : WDivisor k F), E.deg = 0 → ((τ ^ m) E).deg = 0 := by
    intro m
    induction m with
    | zero => intro E hE; simpa using hE
    | succ m ih =>
      intro E hE
      rw [pow_succ', Module.End.mul_apply, hτ, Divisor.deg_sub, hdegS, sub_self]
  have hsum : (∑ i ∈ Finset.range p, (σ ^ i) • D) ∈ Pr := by
    have hσs : σ • (∑ i ∈ Finset.range p, (σ ^ i) • D) = ∑ i ∈ Finset.range p, (σ ^ i) • D := by
      rw [Finset.smul_sum]
      simp_rw [← mul_smul, ← pow_succ']
      have e1 := Finset.sum_range_succ' (fun i ↦ (σ ^ i) • D) p
      have e2 := Finset.sum_range_succ (fun i ↦ (σ ^ i) • D) p
      simp only [pow_zero, one_smul] at e1
      simp only [hσp, one_smul] at e2
      exact add_right_cancel (e1.symm.trans e2)
    have hle : Subgroup.zpowers σ ≤
        MulAction.stabilizer (F ≃ₐ[K] F) (∑ i ∈ Finset.range p, (σ ^ i) • D) :=
      Subgroup.zpowers_le.mpr (MulAction.mem_stabilizer_iff.mpr hσs)
    have hdeg : (∑ i ∈ Finset.range p, (σ ^ i) • D).deg = 0 := by
      rw [← WeilCurves.FunctionField.Divisor.degHom_apply, map_sum]
      simp [WeilCurves.FunctionField.Divisor.degHom_apply, deg_smul, hD]
    exact exists_div_eq_of_invariant hK hQ₀ huniq hunram _ hdeg
      fun g ↦ MulAction.mem_stabilizer_iff.mp (hle (hσ g))
  have hbase : (τ ^ (p - 1)) D ∈ Pr := by
    obtain ⟨R, hRdvd⟩ := C_dvd_sub_geom p
    have h1 : (τ ^ (p - 1)) D = ∑ i ∈ Finset.range p, (σ ^ i) • D + aeval S R ((p : ℤ) • D) := by
      have h2 := congrArg (fun q ↦ aeval S q D) hRdvd
      simp only [map_sub, map_pow, aeval_X, map_one, map_sum, map_mul, aeval_C,
        LinearMap.sub_apply, LinearMap.sum_apply, Module.End.mul_apply,
        Module.algebraMap_end_apply, hSpow] at h2
      change ((S - 1) ^ (p - 1)) D = _
      rw [map_zsmul, ← h2]
      exact (add_sub_cancel _ _).symm
    rw [h1]
    exact Pr.add_mem hsum (hR R _ ⟨z, hz, hpD⟩)
  have hstep : ∀ j : ℕ, j ≤ p - 1 → (τ ^ (p - 1 - j)) D ∈ Pr := by
    intro j
    induction j with
    | zero => intro _; rw [Nat.sub_zero]; exact hbase
    | succ j ih =>
      intro hj
      have h1 := ih (by omega)
      have he : p - 1 - j = (p - 1 - (j + 1)) + 1 := by omega
      rw [he, pow_succ', Module.End.mul_apply, hτ] at h1
      obtain ⟨u, hu, hdu⟩ := h1
      exact exists_div_eq_of_sub hK hQ₀ huniq hunram hσ _ (hdegτ _ D hD) hu hdu
  have := hstep (p - 1) le_rfl
  rw [Nat.sub_self, pow_zero, Module.End.one_apply] at this
  exact this

end Descent

/-! ### Artin–Schreier curves -/

section ArtinSchreier

variable {k F : Type} [Field k] [IsAlgClosed k] [Field F] [Algebra k F] {p : ℕ} [Fact p.Prime]
  [CharP k p]

/-- On an Artin–Schreier function field, a divisor `D` of degree `0` with `p D` principal is
principal (for the divisors of `WeilCurves`). Here `F / k(x)` is cyclic of degree `p`, `k(x)` has
genus `0`, and `F / k(x)` is unramified outside `∞`, which has a single place over it. -/
theorem exists_div_eq_of_nsmul_artinSchreier [IsFunctionField k F] {x y : F}
    (hx : Transcendental k x) (hgen : IntermediateField.adjoin k {x, y} = ⊤) {f : k[X]}
    (hd : ¬ p ∣ f.natDegree) (hxy : y ^ p - y = aeval x f) (D : WDivisor k F) (hD : D.deg = 0)
    {z : F} (hz : z ≠ 0) (hpD : wdiv k z = (p : ℤ) • D) : ∃ w : F, w ≠ 0 ∧ wdiv k w = D := by
  have := isFunctionField_adjoin hx
  have : FiniteDimensional k⟮x⟯ F := finiteDimensional_adjoin hx
  obtain ⟨P₀, hP₀, hdeg, hpole⟩ := exists_infty (k := k) hx
  obtain ⟨hfin, Q₀, hQ₀, huniq, -⟩ := infty_analysis hx hd hxy (finrank_le hgen hxy) hP₀ hdeg
  obtain ⟨σ, -, hσp, hgal, hσ⟩ := exists_generator hgen hxy hfin
  have := hgal
  have := isSeparable hgen hxy
  have hunram : ∀ Q : WPlace k F, Q.restrict (K := k⟮x⟯) ≠ P₀ → ramIndex k⟮x⟯ Q = 1 := by
    intro Q hQ
    have hmem : AdjoinSimple.gen k x ∈ (Q.restrict (K := k⟮x⟯)).1 :=
      (Q.restrict (K := k⟮x⟯)).mem_of_ord_nonneg (not_lt.mp fun h ↦ hQ (hpole _ h))
    have h0 := diffExp_eq_zero_of_mem hgen hxy hfin Q hmem
    have h1 := ramIndex_sub_one_le_diffExp (K := k⟮x⟯) Q
    have h2 := ramIndex_pos (K := k⟮x⟯) Q
    omega
  exact exists_div_eq_of_nsmul p (genus_adjoin_eq_zero hx) hQ₀ huniq hunram hσ hσp D hD hz hpD

/-- Over an algebraically closed field, a function field in the sense of TauCeti is a curve
function field. (A copy of the private `ArtinSchreierGenus.isCurveFunctionField_of_tauCeti`.) -/
private theorem isCurveFunctionField_of_tauCeti (hF : TauCeti.IsFunctionField k F) :
    IsCurveFunctionField k F where
  fg := by
    have := hF.essFiniteType
    exact IntermediateField.fg_top k F
  trdeg_eq_one := hF.trdeg_eq_one
  algClosed z hz := by
    have := IntermediateField.isAlgebraic_adjoin_simple hz.isIntegral
    have h := IntermediateField.eq_bot_of_isAlgClosed_of_isAlgebraic k⟮z⟯
    have hz' : z ∈ (⊥ : IntermediateField k F) := h ▸ IntermediateField.mem_adjoin_simple_self k z
    exact IntermediateField.mem_bot.mp hz'

/-- The places of `WeilCurves` are the places of TauCeti. -/
private def placeEquiv [IsFunctionField k F] : WPlace k F ≃ TauCeti.Place k F :=
  (SectionConjecture.Place.equivWC k F).symm.trans
    (SectionConjecture.Place.tauCetiEquiv (AlgEquiv.refl : F ≃ₐ[k] F))

private theorem ord_placeEquiv [IsFunctionField k F] (Q : WPlace k F) (z : F) :
    (placeEquiv Q).ord z = Q.ord z :=
  (SectionConjecture.Place.ord_tauCetiEquiv AlgEquiv.refl _ z).trans
    (SectionConjecture.Place.ord_ofWC Q z)

/-- **An Artin–Schreier curve has `p`-rank `0`**: `Pic⁰(F)` has no `p`-torsion. -/
theorem eq_zero_of_nsmul_eq_zero (hF : TauCeti.IsFunctionField k F) {x y : F}
    (hx : Transcendental k x) (hgen : IntermediateField.adjoin k {x, y} = ⊤) {f : k[X]}
    (hd : ¬ p ∣ f.natDegree) (hxy : y ^ p - y = aeval x f)
    (c : WeilPairing.Pic0 hF) (hc : p • c = 0) : c = 0 := by
  have hF' := isCurveFunctionField_of_tauCeti hF
  have := hF'.isFunctionField
  obtain ⟨⟨D, hD⟩, rfl⟩ := TauCeti.Divisor.degreeZeroClassHom_surjective hF c
  change p • WeilPairing.cls hF D hD = 0 at hc
  change WeilPairing.cls hF D hD = 0
  obtain ⟨g, hg⟩ := WeilPairing.exists_principal_eq_nsmul hD hc
  have hdeg : WeilCurves.FunctionField.Divisor.deg
      (Finsupp.equivMapDomain (placeEquiv (k := k) (F := F)).symm D : WDivisor k F) = 0 := by
    rw [deg_eq_sum, Finsupp.sum_equivMapDomain]
    have hD' : TauCeti.Divisor.degree D = 0 := hD
    rw [TauCeti.Divisor.degree_apply] at hD'
    simpa [WeilPairing.degree_place hF] using hD'
  obtain ⟨DW, hDW, hDWdeg⟩ : ∃ DW : WDivisor k F, (∀ Q, DW Q = D (placeEquiv Q)) ∧ DW.deg = 0 :=
    ⟨_, fun Q ↦ by rw [Finsupp.equivMapDomain_apply, Equiv.symm_symm], hdeg⟩
  have hpDW : wdiv k (g : F) = (p : ℤ) • DW := Finsupp.ext fun Q ↦ by
    rw [Divisor.div_apply, Finsupp.smul_apply, hDW, ← ord_placeEquiv,
      ← TauCeti.Divisor.coeff_principal hF, hg]
    rfl
  obtain ⟨w, hw, hwD⟩ :=
    exists_div_eq_of_nsmul_artinSchreier hx hgen hd hxy DW hDWdeg g.ne_zero hpDW
  have hprinc : TauCeti.Divisor.principal hF (Units.mk0 w hw) = D := Finsupp.ext fun P ↦ by
    have h1 := TauCeti.Divisor.coeff_principal hF (Units.mk0 w hw) P
    rw [TauCeti.AlgebraicGeometry.WeilDivisor.coeff] at h1
    rw [h1, Units.val_mk0, ← (placeEquiv (k := k) (F := F)).apply_symm_apply P, ord_placeEquiv,
      ← Divisor.div_apply, hwD, hDW]
  have h0 : WeilPairing.cls hF 0 (map_zero _) = 0 :=
    map_zero (TauCeti.Divisor.degreeZeroClassHom hF)
  rw [← h0]
  exact (WeilPairing.cls_eq_cls_iff hD (map_zero _)).mpr
    ⟨(Units.mk0 w hw)⁻¹, by rw [TauCeti.Divisor.principal_inv, hprinc, zero_sub]⟩

end ArtinSchreier

end SectionConjecture.ArtinSchreierPRank
