import SectionConjecture.Ported.TauCeti.Brauer.Splitting
import SectionConjecture.Standard.HasseNormFunctionField.FactorSet
import TauCeti.FieldTheory.GaloisCohomology.Cyclic

/-!
# Factor sets and the second cohomology of units

A factor set of a finite Galois extension `L/K` is a 2-cocycle of `Gal(L/K)` with values in `Lˣ`,
and it splits exactly when its class is zero. Inflation to a larger extension and restriction to
an intermediate field are given by composition. The inflation map is injective by Hilbert 90,
here in the form of a descent of splitting cochains to a quotient (J.-P. Serre, *Local fields*,
Chapter X, §4). A factor set of `L/K` that splits over a cyclic extension `F/K` is, after
inflation, the factor set of a scalar `a ∈ Kˣ` for `F/K`.
-/

set_option autoImplicit false

namespace SectionConjecture.Standard.HasseNorm

noncomputable section

open groupCohomology TauCeti

variable {K L : Type} [Field K] [Field L] [Algebra K L]

namespace FactorSet

/-- The values of a factor set as units. -/
def unit (f : FactorSet K L) (g h : Gal(L/K)) : Lˣ := Units.mk0 (f.val g h) (f.ne g h)

/-- A factor set as a cocycle. -/
def cocycle (f : FactorSet K L) : cocycles₂ (Rep.ofMulDistribMulAction Gal(L/K) Lˣ) :=
  cocyclesOfIsMulCocycle₂ (f := fun p => f.unit p.1 p.2) fun g h j => Units.ext <| by
    change f.val (g * h) j * f.val g h = g (f.val h j) * f.val g (h * j)
    rw [mul_comm, f.law]

/-- The class of a factor set in the second cohomology of the units. -/
def cls (f : FactorSet K L) : H2 (Rep.ofMulDistribMulAction Gal(L/K) Lˣ) := H2π _ f.cocycle

/-- Two factor sets have the same class if and only if they differ by a coboundary. -/
theorem cls_eq_iff (f f' : FactorSet K L) : f.cls = f'.cls ↔
    ∃ b : Gal(L/K) → L, (∀ g, b g ≠ 0) ∧
      ∀ g h, b g * g (b h) * f'.val g h = f.val g h * b (g * h) := by
  rw [cls, cls, H2π_eq_iff]
  constructor
  · intro h
    obtain ⟨x, hx⟩ := isMulCoboundary₂_of_mem_coboundaries₂ _ h
    refine ⟨fun g => x g, fun g => (x g).ne_zero, fun g h => ?_⟩
    have he : g • x h / x (g * h) * x g = f.unit g h / f'.unit g h := hx g h
    rw [div_mul_eq_mul_div, div_eq_div_iff_mul_eq_mul] at he
    have he' := congrArg Units.val he
    simp only [Units.val_mul] at he'
    rw [mul_comm (x g : L)]
    exact he'
  · rintro ⟨b, hb, h⟩
    refine (coboundariesOfIsMulCoboundary₂ (f := fun p => f.unit p.1 p.2 / f'.unit p.1 p.2)
      ⟨fun g => Units.mk0 (b g) (hb g), fun g h' => ?_⟩).2
    rw [div_mul_eq_mul_div, div_eq_div_iff_mul_eq_mul]
    apply Units.ext
    simp only [Units.val_mul]
    rw [mul_comm (Units.val (g • _))]
    exact h g h'

/-- A factor set splits if and only if its class is zero. -/
theorem cls_eq_zero_iff (f : FactorSet K L) : f.cls = 0 ↔ f.Splits := by
  rw [cls, H2π_eq_zero_iff]
  constructor
  · intro h
    obtain ⟨x, hx⟩ := isMulCoboundary₂_of_mem_coboundaries₂ _ h
    refine ⟨fun g => x g, fun g => (x g).ne_zero, fun g h => ?_⟩
    have he : g • x h / x (g * h) * x g = f.unit g h := hx g h
    rw [div_mul_eq_mul_div, div_eq_iff_eq_mul] at he
    have he' := congrArg Units.val he
    rw [mul_comm (x g : L)]
    exact he'
  · rintro ⟨b, hb, h⟩
    refine (coboundariesOfIsMulCoboundary₂ (f := fun p => f.unit p.1 p.2)
      ⟨fun g => Units.mk0 (b g) (hb g), fun g h' => ?_⟩).2
    rw [div_mul_eq_mul_div, div_eq_iff_eq_mul]
    apply Units.ext
    rw [mul_comm (g • _)]
    exact h g h'

/-- Every cohomology class comes from a factor set. -/
theorem exists_cls (x : H2 (Rep.ofMulDistribMulAction Gal(L/K) Lˣ)) :
    ∃ f : FactorSet K L, f.cls = x := by
  induction x using H2_induction_on with
  | h z =>
    have hz := isMulCocycle₂_of_mem_cocycles₂ _ z.2
    exact ⟨{  val g h := (Additive.toMul (z (g, h)) : Lˣ)
              ne _ _ := Units.ne_zero _
              law g h i := by
                rw [mul_comm]
                exact congrArg Units.val (hz g h i) },
      congrArg (H2π _) (cocycles₂_ext fun g h => Additive.toMul.injective (Units.ext rfl))⟩

variable {M : Type} [Field M] [Algebra K M] [Algebra L M] [IsScalarTower K L M] [Normal K L]

variable (M) in
/-- The inflation of a factor set to a larger normal extension. -/
def inflate (f : FactorSet K L) : FactorSet K M where
  val g h := algebraMap L M (f.val (g.restrictNormal L) (h.restrictNormal L))
  ne g h := (map_ne_zero _).mpr (f.ne _ _)
  law g h i := by
    have hm : ∀ a b : Gal(M/K), (a * b).restrictNormal L =
        a.restrictNormal L * b.restrictNormal L := map_mul (AlgEquiv.restrictNormalHom L)
    rw [← map_mul, hm, hm, f.law, map_mul, AlgEquiv.restrictNormal_commutes]

/-- Inflation of factor sets induces inflation of classes. -/
theorem map_cls_inflate (f : FactorSet K L) :
    groupCohomology.map (AlgEquiv.restrictNormalHom L) (unitsInflationHom K L M) 2 f.cls =
      (f.inflate M).cls := by
  rw [cls, H2π_comp_map_apply]
  refine congrArg (H2π _) (cocycles₂_ext fun g h => Additive.toMul.injective (Units.ext rfl))

omit [Normal K L] in
variable (L) in
/-- The restriction of a factor set to an intermediate field. -/
def restrict (f : FactorSet K M) : FactorSet L M where
  val g h := f.val (g.restrictScalars K) (h.restrictScalars K)
  ne _ _ := f.ne _ _
  law g h i := f.law (g.restrictScalars K) (h.restrictScalars K) (i.restrictScalars K)

omit [Normal K L] in
/-- Restriction of factor sets induces restriction of classes. -/
theorem map_cls_restrict [Normal K M] (f : FactorSet K M) :
    groupCohomology.map ((AlgEquiv.restrictNormalHom M).comp (AlgEquiv.restrictScalarsHom K))
      (unitsBaseChangeHom K M L M) 2 f.cls = (f.restrict L).cls := by
  have hr : ∀ g : Gal(M/L), (g.restrictScalars K).restrictNormal M = g.restrictScalars K :=
    fun g => AlgEquiv.ext fun x => AlgEquiv.restrictNormal_commutes (g.restrictScalars K) M x
  rw [cls, H2π_comp_map_apply]
  refine congrArg (H2π _) (cocycles₂_ext fun g h => Additive.toMul.injective (Units.ext ?_))
  change f.val ((g.restrictScalars K).restrictNormal M) ((h.restrictScalars K).restrictNormal M) =
    f.val (g.restrictScalars K) (h.restrictScalars K)
  rw [hr, hr]

/-- A factor set of `M/K` that splits over the normal subextension `F` is cohomologous to the
inflation of a factor set of `F/K`. -/
theorem exists_inflate_cls_eq [FiniteDimensional K M] [IsGalois K M] (f : FactorSet K M)
    (h : (f.restrict L).Splits) : ∃ e : FactorSet K L, (e.inflate M).cls = f.cls := by
  obtain ⟨y, hy⟩ := (mem_range_map_unitsInflationHom_two_iff K L M f.cls).mpr (by
    rw [map_cls_restrict, cls_eq_zero_iff]
    exact h)
  obtain ⟨e, rfl⟩ := exists_cls y
  exact ⟨e, (map_cls_inflate e).symm.trans hy⟩

end FactorSet

namespace Numbering

variable [FiniteDimensional K L] [IsGalois K L] (u : Numbering Gal(L/K))

omit [FiniteDimensional K L] [IsGalois K L] in
/-- The chosen generator generates. -/
theorem mem_zpowers_gen (g : Gal(L/K)) : g ∈ Subgroup.zpowers u.gen :=
  ⟨u.index g, by
    change u.gen ^ (u.index g : ℤ) = g
    rw [zpow_natCast, u.pow]⟩

omit [IsGalois K L] in
/-- The class of the factor set of a scalar is its image under the periodicity isomorphism. -/
theorem cls_factor (a : Kˣ) :
    (u.factor (L := L) a.ne_zero).cls = cyclicClass u.mem_zpowers_gen (Additive.ofMul a) := by
  refine H2π_eq_cyclicClass u.mem_zpowers_gen _ a fun i j hi hj => Units.ext ?_
  change algebraMap K L a ^ u.carry (u.gen ^ i) (u.gen ^ j) = _
  rw [carry, u.index_pow hi, u.index_pow hj]
  by_cases h : i + j < orderOf u.gen
  · rw [ite_eq_left h, ite_eq_right (not_le.mpr h), pow_zero, Units.val_one]
  · rw [ite_eq_right h, ite_eq_left (not_lt.mp h), pow_one]
    rfl

/-- Every factor set of a cyclic extension is cohomologous to that of a scalar. -/
theorem exists_factor_cls_eq (f : FactorSet K L) :
    ∃ a : Kˣ, (u.factor (L := L) a.ne_zero).cls = f.cls := by
  obtain ⟨a, ha⟩ := cyclicClass_surjective u.mem_zpowers_gen f.cls
  exact ⟨a.toMul, (u.cls_factor _).trans ha⟩

/-- The factor set of a norm splits. -/
theorem factor_splits (a : Kˣ) (h : ∃ z : L, Algebra.norm K z = a) :
    (u.factor (L := L) a.ne_zero).Splits := by
  obtain ⟨z, hz⟩ := h
  have hz0 : z ≠ 0 := by
    rintro rfl
    rw [Algebra.norm_zero] at hz
    exact a.ne_zero hz.symm
  rw [← FactorSet.cls_eq_zero_iff, cls_factor, cyclicClass_eq_zero_iff]
  exact mem_normGroup_iff.mpr ⟨Units.mk0 z hz0, hz⟩

end Numbering

section Descent

variable [FiniteDimensional K L]

/-- Hilbert 90 for a subgroup of the Galois group, for cochains defined on the whole group. -/
theorem exists_smul_eq_mul (I : Subgroup Gal(L/K)) (β : Gal(L/K) → L) (hβ : ∀ g, β g ≠ 0)
    (h : ∀ g ∈ I, ∀ g' ∈ I, β g * g (β g') = β (g * g')) :
    ∃ x : L, x ≠ 0 ∧ ∀ g ∈ I, g x = β g * x := by
  let E := IntermediateField.fixedField I
  have hE : ∀ τ : Gal(L/E), τ.restrictScalars K ∈ I := fun τ => by
    rw [← IntermediateField.fixingSubgroup_fixedField I, IntermediateField.mem_fixingSubgroup_iff]
    exact fun x hx => τ.commutes ⟨x, hx⟩
  obtain ⟨x, hx⟩ := isMulCoboundary₁_of_isMulCocycle₁_of_aut_to_units (K := E) (L := L)
    (fun τ => Units.mk0 (β (τ.restrictScalars K)) (hβ _)) fun τ τ' => Units.ext <| by
      rw [mul_comm]
      exact (h _ (hE τ) _ (hE τ')).symm
  refine ⟨x, x.ne_zero, fun g hg => ?_⟩
  let τ : Gal(L/E) := { g with commutes' := fun y => y.2 ⟨g, hg⟩ }
  have hτ := hx τ
  rw [div_eq_iff_eq_mul] at hτ
  exact congrArg Units.val hτ

/-- Descent of a splitting cochain. Let `I ≤ D` be subgroups with `I` normalised by `D`, and let
`b` split on `D` a function `z` that is one if an argument lies in `I`. After a change of `b` by
the coboundary of an element, the values of `b` on `D` only depend on the class modulo `I` and
are fixed by `I`. -/
theorem exists_descent (D I : Subgroup Gal(L/K)) (hID : I ≤ D)
    (hnorm : ∀ g ∈ D, ∀ i ∈ I, g⁻¹ * i * g ∈ I) (z : Gal(L/K) → Gal(L/K) → L)
    (hz1 : ∀ i ∈ I, ∀ g ∈ D, z i g = 1) (hz2 : ∀ g ∈ D, ∀ i ∈ I, z g i = 1)
    (b : Gal(L/K) → L) (hb : ∀ g, b g ≠ 0)
    (h : ∀ g ∈ D, ∀ g' ∈ D, b g * g (b g') = z g g' * b (g * g')) :
    ∃ b' : Gal(L/K) → L, (∀ g, b' g ≠ 0) ∧ (∀ i ∈ I, b' i = 1) ∧
      (∀ g ∈ D, ∀ g' ∈ D, b' g * g (b' g') = z g g' * b' (g * g')) ∧
      (∀ g ∈ D, ∀ i ∈ I, b' (g * i) = b' g) ∧ ∀ g ∈ D, ∀ i ∈ I, i (b' g) = b' g := by
  obtain ⟨x, hx0, hx⟩ := exists_smul_eq_mul I b hb fun g hg g' hg' => by
    rw [h g (hID hg) g' (hID hg'), hz1 g hg g' (hID hg'), one_mul]
  have hx' : ∀ g : Gal(L/K), g x ≠ 0 := fun g => (map_ne_zero g).mpr hx0
  have h1 : ∀ i ∈ I, b i * x / i x = 1 := fun i hi => by
    rw [← hx i hi, div_self (hx' i)]
  have h2 : ∀ g ∈ D, ∀ g' ∈ D, b g * x / g x * g (b g' * x / g' x) =
      z g g' * (b (g * g') * x / (g * g') x) := fun g hg g' hg' => by
    have := h g hg g' hg'
    rw [map_div₀, map_mul, AlgEquiv.mul_apply]
    have h3 := hx' g
    have h4 : g (g' x) ≠ 0 := (map_ne_zero g).mpr (hx' g')
    field_simp
    linear_combination this
  have h3 : ∀ g ∈ D, ∀ i ∈ I, b (g * i) * x / (g * i) x = b g * x / g x := fun g hg i hi => by
    have := h2 g hg i (hID hi)
    rwa [h1 i hi, map_one, mul_one, hz2 g hg i hi, one_mul, eq_comm] at this
  refine ⟨fun g => b g * x / g x, fun g => div_ne_zero (mul_ne_zero (hb g) hx0) (hx' g), h1, h2,
    h3, fun g hg i hi => ?_⟩
  have h4 := h2 i (hID hi) g hg
  rw [h1 i hi, one_mul, hz1 i hi g hg, one_mul] at h4
  have h5 := h3 g hg _ (hnorm g hg i hi)
  rw [mul_assoc g⁻¹, mul_inv_cancel_left] at h5
  exact h4.trans h5

end Descent

namespace FactorSet

/-- The values of a factor set at the identity on the left. -/
theorem val_one_left (f : FactorSet K L) (h : Gal(L/K)) : f.val 1 h = f.val 1 1 := by
  have := f.law 1 1 h
  rw [one_mul, one_mul, AlgEquiv.one_apply] at this
  exact (mul_right_cancel₀ (f.ne 1 h) this).symm

/-- The values of a factor set at the identity on the right. -/
theorem val_one_right (f : FactorSet K L) (g : Gal(L/K)) : f.val g 1 = g (f.val 1 1) := by
  have := f.law g 1 1
  rw [mul_one, mul_one] at this
  exact mul_right_cancel₀ (f.ne g 1) this

/-- Inflation is injective: a factor set that splits in a larger extension splits. -/
theorem splits_of_inflate {M : Type} [Field M] [Algebra K M] [Algebra L M] [IsScalarTower K L M]
    [Normal K L] [FiniteDimensional K M] [IsGalois K M] (f : FactorSet K L)
    (h : (f.inflate M).Splits) : f.Splits := by
  obtain ⟨b, hb, hbf⟩ := h
  have : IsGalois L M := IsGalois.tower_top_of_isGalois K L M
  have : FiniteDimensional L M := FiniteDimensional.right K L M
  let ρ : Gal(M/K) →* Gal(L/K) := AlgEquiv.restrictNormalHom L
  have hρ : ∀ (g : Gal(M/K)) (x : L), g (algebraMap L M x) = algebraMap L M (ρ g x) :=
    fun g x => (AlgEquiv.restrictNormal_commutes g L x).symm
  let e := f.val 1 1
  have he : algebraMap L M e ≠ 0 := (map_ne_zero _).mpr (f.ne 1 1)
  have hge : ∀ g : Gal(L/K), g e ≠ 0 := fun g => (map_ne_zero g).mpr (f.ne 1 1)
  obtain ⟨b', hb', -, h1, h2, h3⟩ := exists_descent ⊤ ρ.ker le_top
    (fun g _ i hi => by
      rw [MonoidHom.mem_ker] at hi ⊢
      rw [map_mul, map_mul, hi, mul_one, ← map_mul, inv_mul_cancel, map_one])
    (fun g h => algebraMap L M (f.val (ρ g) (ρ h) / ρ g e))
    (fun i hi g _ => by
      rw [MonoidHom.mem_ker] at hi
      rw [hi, val_one_left, AlgEquiv.one_apply, div_self (f.ne 1 1), map_one])
    (fun g _ i hi => by
      rw [MonoidHom.mem_ker] at hi
      rw [hi, val_one_right, div_self (hge _), map_one])
    (fun g => b g / algebraMap L M e) (fun g => div_ne_zero (hb g) he)
    (fun g _ h _ => by
      have hgh : b g * g (b h) = algebraMap L M (f.val (ρ g) (ρ h)) * b (g * h) := hbf g h
      rw [map_div₀, map_div₀, hρ, div_mul_div_comm, hgh, mul_comm (algebraMap L M e),
        mul_div_mul_comm])
  -- the values lie in `L`
  have hL : ∀ g, ∃ c : L, algebraMap L M c = b' g := fun g => by
    rw [← Set.mem_range, IsGalois.mem_range_algebraMap_iff_fixed]
    intro τ
    refine h3 g trivial (τ.restrictScalars K) ?_
    rw [MonoidHom.mem_ker]
    ext x
    apply (algebraMap L M).injective
    rw [← hρ, AlgEquiv.one_apply]
    exact τ.commutes x
  choose c hc using hL
  obtain ⟨s, hs⟩ := (AlgEquiv.restrictNormalHom_surjective (F := K) (K₁ := L) M).hasRightInverse
  have hs' : ∀ g, ρ (s g) = g := hs
  refine ⟨fun g => c (s g) * e, fun g => mul_ne_zero (fun h0 => hb' (s g) ?_) (f.ne 1 1),
    fun g h => ?_⟩
  · rw [← hc, h0, map_zero]
  have hgh : b' (s g * s h) = b' (s (g * h)) := by
    have hk : (s (g * h))⁻¹ * (s g * s h) ∈ ρ.ker := by
      rw [MonoidHom.mem_ker, map_mul, map_mul, map_inv, hs', hs', hs', inv_mul_cancel]
    have := h2 (s (g * h)) trivial _ hk
    rwa [mul_inv_cancel_left] at this
  have h4 : c (s g) * g (c (s h)) = f.val g h / g e * c (s (g * h)) := by
    apply (algebraMap L M).injective
    have := h1 (s g) trivial (s h) trivial
    rw [hs', hs', hgh, ← hc, ← hc, ← hc, hρ, hs'] at this
    rw [map_mul, map_mul]
    exact this
  rw [map_mul]
  have := hge g
  field_simp at h4
  linear_combination e * h4

end FactorSet

end

end SectionConjecture.Standard.HasseNorm
