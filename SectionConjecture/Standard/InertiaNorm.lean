import Mathlib.NumberTheory.Padics.Complex
import Mathlib.RingTheory.Valuation.RamificationGroup
import OAI.NumberTheory.Transcendence.Arith.Local.ModCyc
import OAI.NumberTheory.Transcendence.Arith.Local.Unramified

/-!
# A uniform norm bound for algebraic elements fixed by inertia

For the connected part in draft §4 (`splitlocal.tex`, lines 15–23), we need one bound
below one for the norms of augmented coordinates at every finite level. A fixed open
subgroup of inertia over `ℚ_p` acts through inertia over `k`. Taking a product over its
left cosets reduces the estimate to the value group of the maximal unramified extension.
-/

noncomputable section

open scoped Pointwise

namespace SectionConjecture.Standard

section Inertia

variable (k : Type) [Field k] {Ω : Type} [Field Ω] [Algebra k Ω]

variable {k} in
/-- The inertia group of `V`, as a subgroup of `Aut(Ω/k)`, consists of the automorphisms that
preserve `V` and act trivially on its residue field, in the form of
`GoodModel.tateReduction_map_of_inertia`. -/
theorem mem_inertiaSubgroup_map_iff {V : ValuationSubring Ω} {τ : Ω ≃ₐ[k] Ω} :
    τ ∈ (V.inertiaSubgroup k).map (V.decompositionSubgroup k).subtype ↔
      (∀ x, τ x ∈ V ↔ x ∈ V) ∧ ∀ x ∈ V, V.valuation (τ x - x) < 1 := by
  constructor
  · rintro ⟨g, hg, rfl⟩
    have hV : (g : Ω ≃ₐ[k] Ω) • V = V := g.2
    refine ⟨fun x ↦ ?_, fun x hx ↦ ?_⟩
    · have h :=
        ValuationSubring.smul_mem_pointwise_smul_iff (g := (g : Ω ≃ₐ[k] Ω)) (S := V) (x := x)
      rw [hV] at h
      exact h
    · have h1 : g • IsLocalRing.residue V ⟨x, hx⟩ = IsLocalRing.residue V ⟨x, hx⟩ :=
        congrArg (fun e : RingAut (IsLocalRing.ResidueField V) ↦ e (IsLocalRing.residue V ⟨x, hx⟩))
          (MonoidHom.mem_ker.mp hg)
      rw [← IsLocalRing.ResidueField.residue_smul, ← sub_eq_zero, ← map_sub,
        IsLocalRing.residue_eq_zero_iff, ValuationSubring.valuation_lt_one_iff] at h1
      exact h1
  · rintro ⟨h1, h2⟩
    have hd : τ ∈ V.decompositionSubgroup k := by
      rw [MulAction.mem_stabilizer_iff]
      ext x
      have h := h1 (τ⁻¹ x)
      rw [AlgEquiv.aut_inv, AlgEquiv.apply_symm_apply] at h
      rw [ValuationSubring.mem_pointwise_smul_iff_inv_smul_mem, AlgEquiv.smul_def, AlgEquiv.aut_inv]
      exact h.symm
    refine ⟨⟨τ, hd⟩, MonoidHom.mem_ker.mpr ?_, rfl⟩
    ext r
    obtain ⟨x, rfl⟩ := IsLocalRing.residue_surjective r
    change (⟨τ, hd⟩ : V.decompositionSubgroup k) • IsLocalRing.residue V x = IsLocalRing.residue V x
    rw [← IsLocalRing.ResidueField.residue_smul, ← sub_eq_zero, ← map_sub,
      IsLocalRing.residue_eq_zero_iff, ValuationSubring.valuation_lt_one_iff]
    exact h2 x x.2

end Inertia

open OAI.NumberTheory.Transcendence.Arith.Local

section PadicInertia

variable (p : ℕ) [Fact p.Prime]

/-- An element of `ℂ_p` algebraic over `ℚ_p` lies in `ℚ̄_p`: its minimal polynomial splits over
the algebraically closed field `ℚ̄_p`. -/
theorem exists_algebraMap_eq_of_isAlgebraic {z : ℂ_[p]} (hz : IsAlgebraic ℚ_[p] z) :
    ∃ y : Qpbar p, algebraMap (Qpbar p) ℂ_[p] y = z := by
  set f := (minpoly ℚ_[p] z).map (algebraMap ℚ_[p] (Qpbar p))
  have hf : f ≠ 0 := Polynomial.map_ne_zero (minpoly.ne_zero hz.isIntegral)
  have hz' : z ∈ (f.map (algebraMap (Qpbar p) ℂ_[p])).roots := by
    rw [Polynomial.mem_roots_map hf, ← Polynomial.eval_map, Polynomial.map_map,
      ← IsScalarTower.algebraMap_eq, Polynomial.eval_map_algebraMap, minpoly.aeval]
  rw [(IsAlgClosed.splits f).roots_map] at hz'
  obtain ⟨y, -, hy⟩ := Multiset.mem_map.mp hz'
  exact ⟨y, hy⟩

/-- The valuation ring of `ℂ_p` is the closed unit ball. -/
theorem mem_padicComplexInt_iff (x : ℂ_[p]) : x ∈ PadicComplexInt p ↔ ‖x‖ ≤ 1 := by
  rw [PadicComplex.norm_eq_norm]
  exact (@Valued.toNormedField.norm_le_one_iff ℂ_[p] _ NNReal _ _ _ x).symm

/-- The maximal ideal of the valuation ring of `ℂ_p` is the open unit ball. -/
theorem valuation_padicComplexInt_lt_one_iff (x : ℂ_[p]) :
    (PadicComplexInt p).valuation x < 1 ↔ ‖x‖ < 1 := by
  rw [PadicComplex.norm_eq_norm]
  exact ((Valuation.isEquiv_valuation_valuationSubring _).lt_one_iff_lt_one).symm.trans
    (@Valued.toNormedField.norm_lt_one_iff ℂ_[p] _ NNReal _ _ _ x).symm

/-- For the estimate in the connected part of draft §4 (`splitlocal.tex`, lines 15–23),
the product of the conjugates of `y` over the left cosets of `H` is unramified.
Its norm is the norm of `y` raised to the index of `H`. -/
private theorem norm_pow_le_of_inertia_fixed (H : Subgroup (inertia p))
    [Fintype (inertia p ⧸ H)] (y : Qpbar p) (hy : ‖y‖ < 1)
    (hfix : ∀ g ∈ H, g • y = y) :
    ‖y‖ ^ Fintype.card (inertia p ⧸ H) ≤ (p : ℝ)⁻¹ := by
  let u (q : inertia p ⧸ H) : Qpbar p :=
    Quotient.liftOn' q (fun g : inertia p ↦ g • y) fun g h he ↦ by
      calc
        g • y = g • ((g⁻¹ * h) • y) := by rw [hfix _ (QuotientGroup.leftRel_apply.mp he)]
        _ = h • y := by rw [smul_smul, mul_inv_cancel_left]
  have hw : (∏ q, u q) ∈ unram p := by
    refine (mem_unram p).mpr fun g hg ↦ ?_
    rw [map_prod]
    refine Fintype.prod_equiv (MulAction.toPerm (⟨g, hg⟩ : inertia p)) _ _ fun q ↦ ?_
    exact Quotient.inductionOn' q fun _ ↦ rfl
  have hu (q : inertia p ⧸ H) : ‖u q‖ = ‖y‖ :=
    Quotient.inductionOn' q fun g ↦ norm_gqp_apply g.val y
  have hn : ‖∏ q, u q‖ = ‖y‖ ^ Fintype.card (inertia p ⧸ H) := by
    simp only [norm_prod, hu, Finset.prod_const, Finset.card_univ]
  rw [← hn, ← zpow_neg_one]
  apply norm_le_zpow_of_mem_unram (p := p) hw (-1)
  rw [neg_add_cancel, zpow_zero, hn]
  exact pow_lt_one₀ (norm_nonneg _) hy Fintype.card_pos.ne'

end PadicInertia

section Padic

-- Use the same field instance on `ℂ_[p]` as in `Standard/ConnectedInertia`.
attribute [local instance 2000] Valued.completable

variable (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [Algebra ℚ_[p] k] [FiniteDimensional ℚ_[p] k]
  [Algebra k ℂ_[p]] [IsScalarTower ℚ_[p] k ℂ_[p]]

/-- For the inertia action in draft §4 (`splitlocal.tex`, lines 15–23), choose a finite
extension `F` whose pointwise stabilizer in inertia acts on `ℂ_p` through inertia over `k`. -/
theorem exists_lifts_inertia_fixingSubgroup :
    ∃ F : IntermediateField ℚ_[p] (Qpbar p), FiniteDimensional ℚ_[p] F ∧
      ∀ g ∈ inertia p, g ∈ F.fixingSubgroup →
        ∃ τ ∈ (PadicComplexInt p).inertiaSubgroup k,
          ∀ z : ℂ_[p], (τ : ℂ_[p] ≃ₐ[k] ℂ_[p]) z = g • z := by
  let b := Module.finBasis ℚ_[p] k
  choose y hy using fun i ↦ exists_algebraMap_eq_of_isAlgebraic p
    ((Algebra.IsAlgebraic.isAlgebraic (b i)).algHom (IsScalarTower.toAlgHom ℚ_[p] k ℂ_[p]))
  let F := IntermediateField.adjoin ℚ_[p] (Set.range y)
  have : FiniteDimensional ℚ_[p] F :=
    IntermediateField.finiteDimensional_adjoin fun x _ ↦ Algebra.IsIntegral.isIntegral x
  refine ⟨F, inferInstance, ?_⟩
  intro g hgI hgF
  have hb (i) : g • algebraMap k ℂ_[p] (b i) = algebraMap k ℂ_[p] (b i) := by
    have h := (IntermediateField.mem_fixingSubgroup_iff F g).mp hgF (y i)
      (IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩)
    have h' : algebraMap (Qpbar p) ℂ_[p] (y i) = algebraMap k ℂ_[p] (b i) := hy i
    rw [← h', ← algebraMap_gqp_apply, h]
  have hk (x : k) : g • algebraMap k ℂ_[p] x = algebraMap k ℂ_[p] x := by
    rw [← b.sum_repr x, map_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have h := map_smul (IsScalarTower.toAlgHom ℚ_[p] k ℂ_[p]) (b.repr x i) (b i)
    simp only [IsScalarTower.coe_toAlgHom'] at h
    rw [h, smul_comm, hb]
  let τ : ℂ_[p] ≃ₐ[k] ℂ_[p] :=
    { MulSemiringAction.toRingEquiv (GQp p) ℂ_[p] g with commutes' := hk }
  have hτ : τ ∈ ((PadicComplexInt p).inertiaSubgroup k).map
      ((PadicComplexInt p).decompositionSubgroup k).subtype := by
    rw [mem_inertiaSubgroup_map_iff]
    refine ⟨fun x ↦ ?_, fun x hx ↦ ?_⟩
    · change g • x ∈ _ ↔ _
      rw [mem_padicComplexInt_iff, mem_padicComplexInt_iff, norm_smul_cp]
    · change (PadicComplexInt p).valuation (g • x - x) < 1
      rw [valuation_padicComplexInt_lt_one_iff]
      simpa using (isGeoFrob_one.mpr hgI).cp x ((mem_padicComplexInt_iff p x).mp hx)
  obtain ⟨τ', hτ', hττ⟩ := hτ
  refine ⟨τ', hτ', fun z ↦ ?_⟩
  rw [show (τ' : ℂ_[p] ≃ₐ[k] ℂ_[p]) = τ from hττ]
  rfl

/-- For the connected part in draft §4 (`splitlocal.tex`, lines 15–23), the norms of
algebraic coordinates fixed by inertia over `k` and reducing to zero are uniformly
bounded away from one, independently of the torsion level. -/
theorem exists_norm_bound_of_inertia :
    ∃ r : ℝ, 0 ≤ r ∧ r < 1 ∧ ∀ z : ℂ_[p], IsAlgebraic ℚ_[p] z → ‖z‖ < 1 →
      (∀ τ ∈ (PadicComplexInt p).inertiaSubgroup k, (τ : ℂ_[p] ≃ₐ[k] ℂ_[p]) z = z) →
        ‖z‖ ≤ r := by
  obtain ⟨F, hF, hlift⟩ := exists_lifts_inertia_fixingSubgroup p k
  let H := F.fixingSubgroup.subgroupOf (inertia p)
  have hH : IsOpen (H : Set (inertia p)) :=
    F.fixingSubgroup_isOpen.preimage continuous_subtype_val
  have : Finite (inertia p ⧸ H) := H.quotient_finite_of_isOpen hH
  let := Fintype.ofFinite (inertia p ⧸ H)
  let d := Fintype.card (inertia p ⧸ H)
  have hd : 0 < d := Fintype.card_pos
  have hp : 1 < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have hp' : 0 ≤ (p : ℝ)⁻¹ := by positivity
  refine ⟨(p : ℝ)⁻¹ ^ (d : ℝ)⁻¹, Real.rpow_nonneg hp' _,
    Real.rpow_lt_one hp' (inv_lt_one_of_one_lt₀ hp) (by positivity), ?_⟩
  intro z hz hlt hfix
  obtain ⟨y, hy⟩ := exists_algebraMap_eq_of_isAlgebraic p hz
  rw [← hy, norm_algebraMap'] at hlt ⊢
  apply le_of_pow_le_pow_left₀ hd.ne' (Real.rpow_nonneg hp' _)
  rw [Real.rpow_inv_natCast_pow hp' hd.ne']
  refine norm_pow_le_of_inertia_fixed p H y hlt fun g hg ↦ ?_
  obtain ⟨τ, hτ, he⟩ := hlift g.val g.prop hg
  apply (algebraMap (Qpbar p) ℂ_[p]).injective
  change algebraMap (Qpbar p) ℂ_[p] (g.val y) = _
  rw [algebraMap_gqp_apply, hy, ← he, hfix τ hτ]

end Padic

end SectionConjecture.Standard
