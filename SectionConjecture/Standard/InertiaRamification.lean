import SectionConjecture.Phase2.HorizontalValues
import SectionConjecture.Ported.WeilCurves.Hurwitz.Tame
import SectionConjecture.Curves.Hurwitz
import SectionConjecture.PartI.PointSectionSurj

/-!
# Extensions fixed by inertia are unramified

Let `E` be a finite extension of the curve function field `F/K` inside `Ω`, fixed by the inertia
groups of all places of `Ω` over places of `F/K`, in characteristic zero. Then `E/F` is
unramified (`ramIndex_eq_one_of_le_fixedField_inertiaKernel`).

Let `W` be a place of `Ω` over a place `Q` of `E`, and `P = Q|_F`.

* Inertia of `W` over `F` fixes the geometric function field `K₀ = F K̄`, so it is the
  decomposition group of `W` over `K₀`. It fixes `E`, hence `E K₀` lies in the closure of `K₀`,
  and every value of `E` is a value of `K₀` (`Phase2.exists_same_value_of_inertia_trivial`).
* Constant extensions are unramified (`exists_valuation_eq_of_mem_geometricBase`): if `c ∈ K̄`
  has minimal polynomial `f` over `F`, then `f` has constant coefficients, `f'(c)` is a nonzero
  constant, hence a unit, and Dedekind's different theorem `d = e - 1` gives `e(F(c)|F) = 1`.

So a uniformizer of `Q` has the value of an element of `F`, and `e(Q|P) = 1`.
-/

namespace SectionConjecture.Standard

open Polynomial IntermediateField
open scoped IntermediateField

variable {K F : Type} [Field K] [Field F] [Algebra K F]

/-- Chevalley extension of a valuation subring along a field extension. -/
private theorem exists_prolongation {E M : Type} [Field E] [Field M] [Algebra E M]
    (V : ValuationSubring E) :
    ∃ W : ValuationSubring M, ∀ x : E, algebraMap E M x ∈ W ↔ x ∈ V := by
  let i := algebraMap E M
  let A := V.toLocalSubring.map i
  obtain ⟨W, hle, hloc⟩ := A.exists_le_valuationSubring
  refine ⟨W, fun x ↦ ⟨fun hx ↦ ?_, fun h ↦ hle ⟨x, h, rfl⟩⟩⟩
  by_contra hn
  have hx0 : x ≠ 0 := by rintro rfl; exact hn V.zero_mem
  let y : A.toSubring := ⟨i x⁻¹, x⁻¹, (V.mem_or_inv_mem x).resolve_left hn, rfl⟩
  have hy : IsUnit (Subring.inclusion hle y) := by
    refine isUnit_iff_exists_inv.mpr ⟨⟨i x, hx⟩, Subtype.ext ?_⟩
    change i x⁻¹ * i x = 1
    rw [← map_mul, inv_mul_cancel₀ hx0, map_one]
  obtain ⟨z, hz⟩ := isUnit_iff_exists_inv.mp (hloc.map_nonunit y hy)
  obtain ⟨w, hw, hwz⟩ := z.2
  have h1 : i (x⁻¹ * w) = 1 := by
    rw [map_mul, hwz]
    exact congrArg Subtype.val hz
  have hxw : x = w := (inv_mul_eq_one₀ hx0).mp (i.injective (by simpa using h1))
  exact hn (hxw ▸ hw)

/-- For a place `Q` of `L` cut out by a valuation subring `W` of an extension, two nonzero
elements have the same order at `Q` exactly when they have the same value at `W`. -/
private theorem ord_eq_ord_iff {k L M : Type*} [Field k] [Field L] [Algebra k L] [Field M]
    [Algebra L M] [PerfectField k] [WeilCurves.FunctionField.IsFunctionField k L]
    (W : ValuationSubring M) (Q : WeilCurves.FunctionField.Place k L)
    (hQ : ∀ x : L, x ∈ Q.1 ↔ algebraMap L M x ∈ W) {a b : L} (ha : a ≠ 0) (hb : b ≠ 0) :
    Q.ord a = Q.ord b ↔ W.valuation (algebraMap L M a) = W.valuation (algebraMap L M b) := by
  have ha' : 0 < W.valuation (algebraMap L M a) :=
    (Valuation.pos_iff _).mpr ((_root_.map_ne_zero _).mpr ha)
  have hb' : 0 < W.valuation (algebraMap L M b) :=
    (Valuation.pos_iff _).mpr ((_root_.map_ne_zero _).mpr hb)
  have h1 : a / b ∈ Q.1 ↔ W.valuation (algebraMap L M a) ≤ W.valuation (algebraMap L M b) := by
    rw [hQ, ← W.valuation_le_one_iff, map_div₀, map_div₀, div_le_one₀ hb']
  have h2 : (a / b)⁻¹ ∈ Q.1 ↔
      W.valuation (algebraMap L M b) ≤ W.valuation (algebraMap L M a) := by
    rw [inv_div, hQ, ← W.valuation_le_one_iff, map_div₀, map_div₀, div_le_one₀ ha']
  have h3 : Q.ord a = Q.ord b ↔ Q.ord (a / b) = 0 := by rw [Q.ord_div ha hb, sub_eq_zero]
  rw [h3, Q.ord_eq_zero_iff (div_ne_zero ha hb), h1, h2]
  exact ⟨fun h ↦ le_antisymm h.1 h.2, fun h ↦ ⟨h.le, h.ge⟩⟩

/-- The coefficients of the minimal polynomial over `F` of a constant `c ∈ K̄` are constants:
its roots are conjugates of `c` over `K`. -/
private theorem algebraMap_coeff_minpoly_mem {c : Ω F} (hc : c ∈ Kbar K F) (i : ℕ) :
    algebraMap F (Ω F) ((minpoly F c).coeff i) ∈ Kbar K F := by
  have hcK : IsIntegral K c := (mem_algebraicClosure_iff.mp hc).isIntegral
  have hcF : IsIntegral F c := hcK.tower_top
  have hlifts : (minpoly F c).map (algebraMap F (Ω F)) ∈
      lifts (algebraMap (Kbar K F) (Ω F)) := by
    refine (IsAlgClosed.splits _).mem_lift_of_roots_mem_range
      ((minpoly.monic hcF).map _) _ fun a ha ↦ ?_
    have ha' : aeval a (minpoly F c) = 0 := by
      rw [aeval_def, ← (mem_roots_map (minpoly.ne_zero hcF)).mp ha]
    have hK : aeval a (minpoly K c) = 0 := by
      obtain ⟨q, hq⟩ := minpoly.dvd_map_of_isScalarTower K F c
      rw [← aeval_map_algebraMap F, hq, aeval_mul, ha', zero_mul]
    exact ⟨⟨a, mem_algebraicClosure_iff.mpr ⟨minpoly K c, minpoly.ne_zero hcK, hK⟩⟩, rfl⟩
  obtain ⟨b, hb⟩ := (lifts_iff_coeff_lifts _).mp hlifts i
  rw [coeff_map] at hb
  rw [← hb]
  exact b.2

/-- **Constant extensions are unramified.** At a place `W` of `Ω` over a place `P` of `F/K`,
every value of the geometric function field `F K̄` is a value of `F`. For a primitive
constant `c`, the minimal polynomial `f` of `c` over `F` has constant coefficients, so `f'(c)`
is a nonzero constant and a unit at `W`; the different of `F(c)/F` vanishes there, and
`e = d + 1 = 1` by Dedekind's different theorem in characteristic zero. -/
theorem exists_valuation_eq_of_mem_geometricBase [CharZero K] (hF : IsCurveFunctionField K F)
    {P : Place K F} {W : ValuationSubring (Ω F)} (hW : LiesOver K F W P) {y : Ω F}
    (hy : y ∈ IntermediateField.adjoin F (Kbar K F : Set (Ω F))) :
    ∃ f : F, W.valuation y = W.valuation (algebraMap F (Ω F) f) := by
  have := hF.isFunctionField
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  -- A primitive constant `c` with `y ∈ F(c)`.
  obtain ⟨T, hTK, hyT⟩ := exists_finset_of_mem_adjoin hy
  let A : IntermediateField K (Ω F) := IntermediateField.adjoin K (T : Set (Ω F))
  have hTint : ∀ t ∈ (T : Set (Ω F)), IsIntegral K t := fun t ht ↦
    (mem_algebraicClosure_iff.mp (hTK ht)).isIntegral
  have : FiniteDimensional K A := IntermediateField.finiteDimensional_adjoin hTint
  obtain ⟨α, hα⟩ := Field.exists_primitive_element K A
  set c : Ω F := (α : Ω F) with hcdef
  have hA : A = K⟮c⟯ := by rw [← IntermediateField.lift_top (K := A), ← hα, lift_adjoin_simple]
  have hcA : c ∈ A := α.2
  have hcK : c ∈ Kbar K F := by
    have hle : A ≤ Kbar K F := (IntermediateField.adjoin_le_iff).mpr hTK
    exact hle hcA
  have hcF : IsIntegral F c := (mem_algebraicClosure_iff.mp hcK).isIntegral.tower_top
  let L : IntermediateField F (Ω F) := F⟮c⟯
  have hyL : y ∈ L := by
    refine (IntermediateField.adjoin_le_iff.mpr fun t ht ↦ ?_) hyT
    have htc : t ∈ K⟮c⟯ := hA ▸ IntermediateField.subset_adjoin K _ ht
    have hle : K⟮c⟯ ≤ L.restrictScalars K :=
      IntermediateField.adjoin_simple_le_iff.mpr (IntermediateField.mem_adjoin_simple_self F c)
    exact hle htc
  have : FiniteDimensional F L := IntermediateField.adjoin.finiteDimensional hcF
  have : WeilCurves.FunctionField.IsFunctionField K L :=
    WeilCurves.FunctionField.IsFunctionField.of_finite (K := F)
  -- The place of `L` below `W`, and its restriction to `F`.
  let QL : WeilCurves.FunctionField.Place K L :=
    ⟨W.comap (algebraMap L (Ω F)), by
      obtain ⟨u, hu0, hu⟩ := P.exists_ord_one_ne_zero
      intro ht
      have hmem : algebraMap F L u⁻¹ ∈ W.comap (algebraMap L (Ω F)) := by
        rw [ht]
        trivial
      have h : algebraMap F (Ω F) u⁻¹ ∈ W := hmem
      rcases (hW u⁻¹).mp h with h' | h'
      · exact inv_ne_zero hu0 h'
      · rw [P.ord_inv hu0, hu] at h'
        omega,
    fun a ↦ by
      change algebraMap K (Ω F) a ∈ W
      exact algebraMap_mem_of_liesOver hW a⟩
  have hQL (x : L) : x ∈ QL.1 ↔ algebraMap L (Ω F) x ∈ W := Iff.rfl
  set P' := QL.restrict (K := F) with hP'def
  have hP' (x : F) : x ∈ P'.1 ↔ algebraMap F (Ω F) x ∈ W := by
    rw [WeilCurves.FunctionField.Place.mem_restrict, hQL]
    rfl
  -- The derivative of the minimal polynomial at the generator is a unit.
  let g := AdjoinSimple.gen F c
  have hmin : minpoly F g = minpoly F c := minpoly_gen F c
  let δ : L := aeval g (derivative (minpoly F g))
  have hδc : (δ : Ω F) = aeval c (derivative (minpoly F c)) := by
    rw [← hmin]
    exact (aeval_algebraMap_apply (Ω F) g _).symm
  have hδK : (δ : Ω F) ∈ Kbar K F := by
    rw [hδc, aeval_eq_sum_range]
    refine sum_mem fun i _ ↦ ?_
    rw [Algebra.smul_def, coeff_derivative, map_mul]
    refine mul_mem (mul_mem (algebraMap_coeff_minpoly_mem hcK _) ?_) (pow_mem hcK _)
    rw [map_add, map_natCast, map_one]
    exact add_mem (_root_.natCast_mem _ _) (one_mem _)
  have hδ0 : δ ≠ 0 :=
    (Algebra.IsSeparable.isSeparable F g).aeval_derivative_ne_zero (minpoly.aeval F g)
  have hδord : QL.ord δ = 0 := by
    refine (QL.ord_eq_zero_iff hδ0).mpr ⟨coe_mem_of_liesOver hW ⟨_, hδK⟩, ?_⟩
    change ((δ⁻¹ : L) : Ω F) ∈ W
    rw [IntermediateField.coe_inv]
    exact coe_mem_of_liesOver hW ⟨_, inv_mem hδK⟩
  -- Dedekind's different theorem: `e - 1 = d ≤ ord f'(c) = 0`.
  have hgint : g ∈ WeilCurves.FunctionField.intClo L P' := by
    refine WeilCurves.FunctionField.isIntegral_of_coeff_mem fun i ↦ ?_
    rw [hmin, hP']
    exact coe_mem_of_liesOver hW ⟨_, algebraMap_coeff_minpoly_mem hcK i⟩
  have hgen : Algebra.adjoin F {g} = ⊤ :=
    (IntermediateField.adjoin.powerBasis hcF).adjoin_gen_eq_top
  have hd := WeilCurves.FunctionField.diffExp_le_ord_derivative hgint hgen (Q := QL) rfl
  rw [WeilCurves.FunctionField.diffExp_eq_of_charZero, hδord] at hd
  have he : WeilCurves.FunctionField.ramIndex F QL = 1 := by
    have := WeilCurves.FunctionField.ramIndex_pos (K := F) QL
    omega
  -- So `y` has the value of a power of a uniformizer of `P'`.
  let yL : L := ⟨y, hyL⟩
  rcases eq_or_ne yL 0 with hy0 | hy0
  · refine ⟨0, ?_⟩
    have : y = 0 := congrArg Subtype.val hy0
    simp [this]
  set u := WeilCurves.FunctionField.unifier P'
  have hu : P'.ord u = 1 := WeilCurves.FunctionField.ord_unifier P'
  have hu0 : u ≠ 0 := by
    intro h
    rw [h, P'.ord_zero] at hu
    exact zero_ne_one hu
  refine ⟨u ^ QL.ord yL, ?_⟩
  have hf0 : algebraMap F L (u ^ QL.ord yL) ≠ 0 :=
    (_root_.map_ne_zero _).mpr (zpow_ne_zero _ hu0)
  have hord : QL.ord yL = QL.ord (algebraMap F L (u ^ QL.ord yL)) := by
    rw [WeilCurves.FunctionField.ord_algebraMap_eq_ramIndex_mul, he, P'.ord_zpow, hu,
      one_mul, mul_one]
  exact (ord_eq_ord_iff W QL hQL hy0 hf0).mp hord

/-- **Extensions fixed by inertia are unramified.** Let `E` be a finite extension of `F` inside
`Ω`, fixed by `inertiaKernel K F`, and a curve function field over `K` of characteristic zero.
Every place `Q` of `E/K` has `e(Q|P) = 1` over `P = Q|_F`. For a place `W` of `Ω` over `Q`,
inertia of `W` over `F` is the decomposition group over `K₀ = F K̄` and fixes `E`, so the
values of `E` are values of `K₀`, hence of `F` (`exists_valuation_eq_of_mem_geometricBase`).
J.-P. Serre, *Local fields*, Springer, 1979, Chapter I, §7; H. Stichtenoth, *Algebraic Function
Fields and Codes*, 2nd ed., Springer, 2009, Theorem 3.6.3 and Theorem 3.8.2. -/
theorem ramIndex_eq_one_of_le_fixedField_inertiaKernel [CharZero K]
    (hF : IsCurveFunctionField K F) (E : IntermediateField F (Ω F)) [FiniteDimensional F E]
    (hE : IsCurveFunctionField K E) (hle : E ≤ fixedField (inertiaKernel K F)) :
    haveI := hF.isFunctionField
    haveI := hE.isFunctionField
    ∀ Q : WeilCurves.FunctionField.Place K E, WeilCurves.FunctionField.ramIndex F Q = 1 := by
  have := hF.isFunctionField
  have := hE.isFunctionField
  intro Q
  set P := Q.restrict (K := F) with hPdef
  obtain ⟨W, hW⟩ := exists_prolongation (M := Ω F) Q.1
  have hQ (x : E) : x ∈ Q.1 ↔ algebraMap E (Ω F) x ∈ W := (hW x).symm
  have hlies : LiesOver K F W (Place.ofWC P) := by
    intro x
    rw [Place.ord_ofWC, ← WeilCurves.FunctionField.Place.mem_iff_ord_nonneg,
      WeilCurves.FunctionField.Place.mem_restrict, hQ]
    rfl
  -- Inertia fixes `E K₀`.
  let K₀ : IntermediateField F (Ω F) := IntermediateField.adjoin F (Kbar K F : Set (Ω F))
  let E' : IntermediateField K₀ (Ω F) := IntermediateField.adjoin K₀ (E : Set (Ω F))
  have hfix : ∀ σ ∈ inertiaSet K F, ∀ x ∈ E', σ x = x := by
    intro σ hσ x hx
    have hσK : σ ∈ inertiaKernel K F :=
      Subgroup.le_topologicalClosure _ (Subgroup.subset_normalClosure hσ)
    have hres : res K F σ = 1 := MonoidHom.mem_ker.mp (inertiaKernel_le_ker_res hσK)
    have hsub : E'.toSubfield ≤ σ.toRingHom.eqLocusField (RingHom.id _) := by
      rw [IntermediateField.adjoin_toSubfield]
      refine Subfield.closure_le.mpr (Set.union_subset ?_ fun z hz ↦ ?_)
      · rintro _ ⟨z, rfl⟩
        exact Phase2.apply_eq_of_mem_geometricBase hres z.2
      · exact (mem_fixedField_iff _ z).mp (hle hz) σ hσK
    exact hsub hx
  -- A uniformizer of `Q` has the value of an element of `K₀`, hence of `F`.
  obtain ⟨ϖ, hϖ⟩ := Q.exists_ord_eq_one
  have hϖ0 : ϖ ≠ 0 := by
    rintro rfl
    rw [Q.ord_zero] at hϖ
    exact zero_ne_one hϖ
  have hϖE' : (ϖ : Ω F) ∈ (⊥ : IntermediateField K₀ (Ω F)) ⊔ E' :=
    le_sup_right (a := (⊥ : IntermediateField K₀ (Ω F)))
      (IntermediateField.subset_adjoin K₀ _ ϖ.2)
  obtain ⟨y, hyD, hy⟩ :=
    Phase2.exists_same_value_of_inertia_trivial hF hfix ⊥ _ W hlies (ϖ : Ω F) hϖE'
  have hyK : y ∈ K₀ := by
    obtain ⟨z, rfl⟩ := IntermediateField.mem_bot.mp hyD
    exact z.2
  obtain ⟨f, hf⟩ := exists_valuation_eq_of_mem_geometricBase hF hlies hyK
  have hf0 : algebraMap F E f ≠ 0 := by
    intro h
    have h' : algebraMap F (Ω F) f = 0 := congrArg Subtype.val h
    rw [h', map_zero] at hf
    rw [hf, Valuation.zero_iff] at hy
    exact hϖ0 (Subtype.ext hy)
  have hord : Q.ord ϖ = Q.ord (algebraMap F E f) :=
    (ord_eq_ord_iff W Q hQ hϖ0 hf0).mpr (hy.trans hf)
  rw [hϖ, WeilCurves.FunctionField.ord_algebraMap_eq_ramIndex_mul] at hord
  exact Int.eq_one_of_mul_eq_one_right (WeilCurves.FunctionField.ramIndex_pos (K := F) Q).le
    hord.symm

end SectionConjecture.Standard
