import SectionConjecture.Standard.GoodReductionValuations
import SectionConjecture.Standard.FiniteFieldOfDefinition
import StacksFrontier.RingTheory.DiscreteValuationRing.EppTheorem
import StacksFrontier.RingTheory.DiscreteValuationRing.WeakSolution.TotallyRamified
import SectionConjecture.Foundations.GaussValuation
import SectionConjecture.PartI.ResidueDensity
import SectionConjecture.Standard.WeaklyUnramifiedCompositum

/-!
# From Epp's theorem to valuations of function fields over `ℂ_p`

Steps of `Standard.exists_weakSolution_valuation` (`Standard/EliminationOfRamification.lean`),
which applies Epp's theorem (Stacks, Tag 09F9,
`Stacks.EppTheorem.exists_finite_extension_isWeakSolution`) to `A = O_E ⊂ B = O_{w|F_E}`:

* `exists_valuation_eq_of_isWeakSolution`: a weak solution `K₁`
  of `A ⊂ B` makes every value of a valuation over `B` on a compositum of `L` and `K₁` a value
  on `K₁`.
* `isAlgebraic_of_forall_exists_pow_eq`: iterated roots in a function field are algebraic over
  the base, which gives Epp's residue field condition.
* `isAlgebraic_residue_of_isAlgebraic`: residues of elements algebraic over a subfield whose
  residues are algebraic over `κ` are algebraic over `κ`.
* `isDiscreteValuationRing_comap_funField`: `w|_{F_E}` is discrete. Some `t ∈ w ∩ F_E` has residue
  transcendental over `κ_E`, so `w ∩ E(t)` is the Gauss valuation and `F_E/E(t)` is finite
  (`GaussValuation.isDiscreteValuationRing_of_transcendental_residue`).
* `valuation_mem_of_le`: a weakly unramified `w|_{L(E')}` stays so over every finite
  `E'' ⊇ E'` (`exists_valuation_eq_of_compositum`: Stacks, Tag 09ER, after completion).
-/

noncomputable section

open IsLocalRing IsDiscreteValuationRing

namespace SectionConjecture.Standard

/-! ### Weak solutions and valuations -/

section WeakSolution

universe uA uB uK uL uK₁ uL₁ uA₁ uB₁ uM

open scoped TensorProduct

attribute [local instance] IntegralClosureBaseChange.commRingL₁
  IntegralClosureBaseChange.commRingA₁ IntegralClosureBaseChange.commRingB₁
  IntegralClosureBaseChange.algebraKL₁ IntegralClosureBaseChange.algebraLL₁
  IntegralClosureBaseChange.algebraK₁L₁ IntegralClosureBaseChange.algebraBL₁
  IntegralClosureBaseChange.algebraAA₁ IntegralClosureBaseChange.algebraA₁K₁
  IntegralClosureBaseChange.algebraBB₁ IntegralClosureBaseChange.algebraB₁L₁
  IntegralClosureBaseChange.algebraAB₁ IntegralClosureBaseChange.algebraA₁B₁
  IntegralClosureBaseChange.isScalarTowerKLL₁ IntegralClosureBaseChange.isScalarTowerKK₁L₁
  IntegralClosureBaseChange.isScalarTowerBLL₁ IntegralClosureBaseChange.isScalarTowerAA₁K₁
  IntegralClosureBaseChange.isScalarTowerBB₁L₁ IntegralClosureBaseChange.isScalarTowerABB₁
  IntegralClosureBaseChange.isScalarTowerAA₁B₁ IntegralClosureBaseChange.isIntegralClosureA₁
  IntegralClosureBaseChange.isIntegralClosureB₁

/-- **Ramification index one gives a uniformizer downstairs.** If a prime `q` of an `R`-algebra
`S` has ramification index one over `R` and the localization `S_q` is a discrete valuation ring,
then some element of `q ∩ R` maps to a uniformizer of `S_q`: the image of `q ∩ R` generates the
maximal ideal of `S_q`, so it is not contained in the square of that ideal. -/
theorem exists_mem_under_irreducible_of_ramificationIdx_eq_one {R S : Type*} [CommRing R]
    [CommRing S] [Algebra R S] (q : Ideal S) [q.IsPrime] [IsDomain (Localization.AtPrime q)]
    [IsDiscreteValuationRing (Localization.AtPrime q)] (h : q.ramificationIdx R = 1) :
    ∃ a ∈ q.under R, Irreducible (algebraMap R (Localization.AtPrime q) a) := by
  set Sq := Localization.AtPrime q
  have hmap : (q.under R).map (algebraMap R Sq) = IsLocalRing.maximalIdeal Sq := by
    rwa [Ideal.ramificationIdx_def, ENat.toNat_eq_iff_eq_natCast, Nat.cast_one,
      Module.length_eq_one_iff, isSimpleModule_iff_isCoatom, ← Ideal.isMaximal_def,
      IsLocalRing.isMaximal_iff] at h
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible Sq
  by_contra! hcon
  have hle : (q.under R).map (algebraMap R Sq) ≤ Ideal.span {ϖ ^ 2} := by
    refine Ideal.map_le_iff_le_comap.mpr fun a ha => ?_
    rw [Ideal.mem_comap, Ideal.mem_span_singleton]
    have hm : algebraMap R Sq a ∈ IsLocalRing.maximalIdeal Sq := by
      rw [← hmap]
      exact Ideal.mem_map_of_mem _ ha
    rcases eq_or_ne (algebraMap R Sq a) 0 with h0 | h0
    · rw [h0]
      exact dvd_zero _
    obtain ⟨n, u, hu⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible h0 hϖ
    rcases n with _ | _ | n
    · rw [hu, pow_zero, mul_one] at hm
      exact absurd u.isUnit ((IsLocalRing.mem_maximalIdeal _).mp hm)
    · rw [zero_add, pow_one] at hu
      exact absurd (hu ▸ (irreducible_units_mul u).mpr hϖ) (hcon a ha)
    · rw [hu]
      exact Dvd.dvd.mul_left (pow_dvd_pow ϖ (by omega)) _
  have hϖm : ϖ ∈ (q.under R).map (algebraMap R Sq) := by
    rw [hmap]
    exact (IsLocalRing.mem_maximalIdeal ϖ).mpr hϖ.not_isUnit
  obtain ⟨c, hc⟩ := Ideal.mem_span_singleton.mp (hle hϖm)
  refine hϖ.not_isUnit (IsUnit.of_mul_eq_one c (mul_left_cancel₀ hϖ.ne_zero ?_))
  linear_combination -hc

/-- **Values through a discrete valuation ring.** Let `ψ : R → V` be a ring map to a valuation
subring `V` of a field `M` that sends the complement of a prime `q` of `R` to units, where `R_q`
is a discrete valuation ring, and let `π ∈ R` map to a uniformizer of `R_q`. Then the value of
every nonzero element of `ψ(R)` is a power of the value of `ψ(π)`: `ψ` factors through `R_q`,
where every nonzero element is a unit times a power of `π`. -/
theorem exists_valuation_eq_pow_of_irreducible {R M : Type*} [CommRing R] [Field M]
    {V : ValuationSubring M} (ψ : R →+* V) (q : Ideal R) [q.IsPrime]
    [IsDomain (Localization.AtPrime q)] [IsDiscreteValuationRing (Localization.AtPrime q)]
    (hq : ∀ x ∉ q, IsUnit (ψ x)) {π : R}
    (hπ : Irreducible (algebraMap R (Localization.AtPrime q) π)) {b : R} (hb : (ψ b : M) ≠ 0) :
    ∃ n : ℕ, V.valuation (ψ b) = V.valuation (ψ π) ^ n := by
  let ψq : Localization.AtPrime q →+* V :=
    IsLocalization.lift (M := q.primeCompl) (g := ψ) fun y => hq y y.2
  have hψq (x : R) : ψq (algebraMap R _ x) = ψ x := IsLocalization.lift_eq _ x
  have hb' : algebraMap R (Localization.AtPrime q) b ≠ 0 := by
    intro h
    apply hb
    rw [← hψq, h, map_zero, ZeroMemClass.coe_zero]
  obtain ⟨n, u, hu⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hb' hπ
  refine ⟨n, ?_⟩
  rw [← hψq b, hu, map_mul, map_pow, hψq, MulMemClass.coe_mul, SubmonoidClass.coe_pow,
    map_mul, map_pow, (V.valuation_eq_one_iff _).mp (u.isUnit.map ψq), one_mul]

/-- **The compositum maps to `M`.** `K`-embeddings `τ : L → M` and `σ : K₁ → M` into a field
extend to the reduced compositum `L₁` of a base-change package, a quotient of `L ⊗_K K₁` by its
nilradical, which is killed in the reduced ring `M`. -/
theorem exists_algHom_compositum
    {A : Type uA} {B : Type uB} {K : Type uK} {L : Type uL} {K₁ : Type uK₁}
    [CommRing A] [CommRing B] [Field K] [Field L] [Field K₁]
    [IsDomain A] [IsDomain B] [IsDiscreteValuationRing A] [IsDiscreteValuationRing B]
    [Algebra A B] [Algebra A K] [Algebra A L] [Algebra B L]
    [Algebra K L] [Algebra K K₁] [Algebra A K₁]
    [IsExtension A B] [IsFractionRing A K] [IsFractionRing B L]
    [IsScalarTower A B L] [IsScalarTower A K L] [IsScalarTower A K K₁]
    [Module.Finite K K₁]
    (D : IntegralClosureBaseChange.{uA, uB, uK, uL, uK₁, uL₁, uA₁, uB₁} A B K L K₁)
    {M : Type uM} [Field M] [Algebra K M] (τ : L →ₐ[K] M) (σ : K₁ →ₐ[K] M) :
    ∃ φ : D.L₁ →ₐ[K] M, (∀ x : L, φ (algebraMap L D.L₁ x) = τ x) ∧
      ∀ x : K₁, φ (algebraMap K₁ D.L₁ x) = σ x := by
  let f : L ⊗[K] K₁ →ₐ[K] M := Algebra.TensorProduct.lift τ σ fun _ _ => Commute.all _ _
  let φ₀ := Ideal.Quotient.liftₐ (nilradical (L ⊗[K] K₁)) f fun a ha =>
    ((mem_nilradical.mp ha).map f).eq_zero
  refine ⟨φ₀.comp D.eL₁.toAlgHom, fun x => ?_, fun x => ?_⟩
  · change φ₀ (D.eL₁ (algebraMap L D.L₁ x)) = τ x
    rw [D.eL₁_left]
    change f ((Algebra.TensorProduct.includeLeft : L →ₐ[K] L ⊗[K] K₁) x) = τ x
    simp [f]
  · change φ₀ (D.eL₁ (algebraMap K₁ D.L₁ x)) = σ x
    rw [D.eL₁_right]
    change f (Algebra.TensorProduct.includeRight x) = σ x
    simp [f]

/-- **A weak solution makes the values on a compositum come from `K₁`.** Let `A ⊂ B` be an
extension of discrete valuation rings with fraction fields `K ⊂ L`, and `K₁/K` a finite weak
solution (Stacks, Definition 15.118.1, Tag 09EN). Let `M` be a field with `K`-embeddings
`τ : L → M` and `σ : K₁ → M`, and `V` a valuation subring of `M` with `V ∩ τ(L) = τ(B)`. Then every
value of `V` on the subfield `C ⊆ M` generated by `τ(L)` and `σ(K₁)` is a value on `σ(K₁)`.

Proof. `C` is a quotient of `L ⊗_K K₁` by a prime ideal, so a factor of the reduced ring `L₁`,
and `V ∩ C` is a valuation ring of `C` over `B`. `B₁` maps into `V ∩ C`, being integral over
`B`; the inverse image `q` of the maximal ideal of `V` is maximal, since it lies over that of `B`.
By the Krull–Akizuki theorem (H. Matsumura, *Commutative Ring Theory*, Theorem 11.7) the integral
closure of `B` in the finite extension `C` of `L` is a Dedekind domain, so `(B₁)_q` is a discrete
valuation ring of `C` dominated by `V ∩ C`, hence equal to it. Likewise `(A₁)_{q ∩ A₁}` is the
valuation ring `V ∩ σ(K₁)`. The weak solution gives `e(q | q ∩ A₁) = 1`: an element of
`q ∩ A₁` outside `q²` is a uniformizer of `V ∩ C`, and its powers give every value.

Proof: from `integralClosures_after_finite_fraction_field_extension` (Stacks, Tag 09EM),
`exists_mem_under_irreducible_of_ramificationIdx_eq_one` and
`exists_valuation_eq_pow_of_irreducible`. -/
theorem exists_valuation_eq_of_isWeakSolution
    {A : Type uA} {B : Type uB} {K : Type uK} {L : Type uL} {K₁ : Type uK₁}
    [CommRing A] [CommRing B] [Field K] [Field L] [Field K₁]
    [IsDomain A] [IsDomain B] [IsDiscreteValuationRing A] [IsDiscreteValuationRing B]
    [Algebra A B] [Algebra A K] [Algebra A L] [Algebra B L]
    [Algebra K L] [Algebra K K₁] [Algebra A K₁]
    [IsExtension A B] [IsFractionRing A K] [IsFractionRing B L]
    [IsScalarTower A B L] [IsScalarTower A K L] [IsScalarTower A K K₁]
    [Module.Finite K K₁]
    (D : IntegralClosureBaseChange.{uA, uB, uK, uL, uK₁, uL₁, uA₁, uB₁} A B K L K₁)
    (hD : D.IsWeakSolution)
    {M : Type uM} [Field M] [Algebra K M] (τ : L →ₐ[K] M) (σ : K₁ →ₐ[K] M)
    (V : ValuationSubring M) (hV : ∀ x : L, τ x ∈ V ↔ x ∈ (algebraMap B L).range) :
    ∀ y ∈ Subfield.closure (Set.range τ ∪ Set.range σ), y ≠ 0 →
      ∃ c : K₁, V.valuation y = V.valuation (σ c) := by
  obtain ⟨φ, hφL, hφK₁⟩ := exists_algHom_compositum D τ σ
  -- `ψ : B₁ → M`, the restriction of `φ : L₁ → M`
  let ψ : D.B₁ →+* M := (φ : D.L₁ →+* M).comp (algebraMap D.B₁ D.L₁)
  have hψB (b : B) : ψ (algebraMap B D.B₁ b) = τ (algebraMap B L b) := by
    simp only [ψ, RingHom.comp_apply, RingHom.coe_coe]
    rw [← IsScalarTower.algebraMap_apply, IsScalarTower.algebraMap_apply B L D.L₁, hφL]
  have hψA (a : D.A₁) : ψ (algebraMap D.A₁ D.B₁ a) = σ (algebraMap D.A₁ K₁ a) := by
    simp only [ψ, RingHom.comp_apply, RingHom.coe_coe]
    rw [D.ringSquare, hφK₁]
  -- `τ` maps `B` to `V` by a local map
  let g : B →+* V :=
    ((τ : L →+* M).comp (algebraMap B L)).codRestrict V fun b => (hV _).mpr ⟨b, rfl⟩
  have hg (b : B) : (g b : M) = τ (algebraMap B L b) := rfl
  have : IsLocalHom g := by
    refine ⟨fun b hb => ?_⟩
    have hb0 : algebraMap B L b ≠ 0 := fun h0 =>
      hb.ne_zero (Subtype.ext (by rw [hg, h0, map_zero]; rfl))
    have hinv : τ (algebraMap B L b)⁻¹ ∈ V := by
      rw [map_inv₀, ← V.valuation_le_one_iff, map_inv₀, ← hg,
        (V.valuation_eq_one_iff _).mp hb, inv_one]
    obtain ⟨c, hc⟩ := (hV _).mp hinv
    exact IsUnit.of_mul_eq_one c (IsFractionRing.injective B L (by
      rw [map_mul, hc, mul_inv_cancel₀ hb0, map_one]))
  -- `ψ(B₁) ⊆ V`, since `B₁` is integral over `B` and `V` is integrally closed
  have hψV (b : D.B₁) : ψ b ∈ V := by
    have hint : IsIntegral V (ψ b) := IsIntegral.map_of_comp_eq g ψ
      (RingHom.ext fun x => (hψB x).symm) (IsIntegralClosure.isIntegral B D.L₁ b)
    obtain ⟨y, hy⟩ := IsIntegrallyClosed.isIntegral_iff.mp hint
    rw [← hy]
    exact y.2
  let ψV : D.B₁ →+* V := ψ.codRestrict V hψV
  -- the centre `q` of `V` on `B₁` is maximal, as it lies over the maximal ideal of `B`
  let q : Ideal D.B₁ := (IsLocalRing.maximalIdeal V).comap ψV
  have hq : q.IsMaximal := by
    have : Algebra.IsIntegral B D.B₁ := IsIntegralClosure.isIntegral_algebra B D.L₁
    have hgψ : ψV.comp (algebraMap B D.B₁) = g := RingHom.ext fun b => Subtype.ext (hψB b)
    refine Ideal.isMaximal_of_isIntegral_of_isMaximal_under (R := B) q ?_
    rw [Ideal.under, Ideal.comap_comap, hgψ, IsLocalRing.maximalIdeal_comap]
    exact IsLocalRing.maximalIdeal.isMaximal B
  -- `B₁_q` is a discrete valuation ring (Stacks, Tag 09EM)
  obtain ⟨_, _⟩ : ∃ _ : IsDomain (Localization.AtPrime q),
      IsDiscreteValuationRing (Localization.AtPrime q) := by
    have hfield (x : K) :
        algebraMap L D.L₁ (algebraMap K L x) = algebraMap K₁ D.L₁ (algebraMap K K₁ x) := by
      rw [← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply]
    obtain ⟨-, -, -, -, -, -, -, -, -, h10, -⟩ :=
      integralClosures_after_finite_fraction_field_extension A B K L K₁ D.L₁ D.A₁ D.B₁ D.eL₁
        (IsIntegralClosure.equiv A D.A₁ K₁ (integralClosure A K₁))
        (IsIntegralClosure.equiv B D.B₁ D.L₁ (integralClosure B D.L₁)) D.eL₁_left D.eL₁_right
        (fun x => IsIntegralClosure.algebraMap_equiv B D.B₁ D.L₁ (integralClosure B D.L₁) x)
        hfield (fun x => by
          rw [D.ringSquare]
          exact congrArg _
            (IsIntegralClosure.algebraMap_equiv A D.A₁ K₁ (integralClosure A K₁) x).symm)
    obtain ⟨-, _, _, -, ⟨hd, hdvr⟩, -⟩ := h10 q hq
    exact ⟨hd, hdvr⟩
  -- the weak solution gives an element `a` of `A₁` mapping to a uniformizer of `B₁_q`
  obtain ⟨a, -, ha⟩ := exists_mem_under_irreducible_of_ramificationIdx_eq_one q (hD q hq)
  rw [IsScalarTower.algebraMap_apply D.A₁ D.B₁ (Localization.AtPrime q)] at ha
  set c₀ := algebraMap D.A₁ K₁ a with hc₀_def
  have hc₀ : V.valuation (σ c₀) ≠ 0 := by
    rw [Valuation.ne_zero_iff, map_ne_zero, hc₀_def, ne_eq,
      map_eq_zero_iff _ (IsIntegralClosure.algebraMap_injective D.A₁ A K₁)]
    rintro rfl
    exact ha.ne_zero (by rw [map_zero, map_zero])
  -- the values of `V` on `ψ(B₁)` are powers of `v(σ c₀)`
  have key (b : D.B₁) (hb : ψ b ≠ 0) : ∃ n : ℕ, V.valuation (ψ b) = V.valuation (σ c₀) ^ n := by
    obtain ⟨n, hn⟩ := exists_valuation_eq_pow_of_irreducible ψV q
      (fun x hx => IsLocalRing.notMem_maximalIdeal.mp hx) ha hb
    rw [hc₀_def, ← hψA]
    exact ⟨n, hn⟩
  -- every element of the subfield generated by `τ(L)` and `σ(K₁)` is a quotient in `ψ(B₁)`
  have hfrac : ∀ y ∈ Subfield.closure (Set.range τ ∪ Set.range σ),
      ∃ b₁ b₂ : D.B₁, ψ b₂ ≠ 0 ∧ y * ψ b₂ = ψ b₁ := by
    intro y hy
    induction hy using Subfield.closure_induction with
    | mem x hx =>
      rcases hx with ⟨l, rfl⟩ | ⟨k, rfl⟩
      · obtain ⟨n, d, hd, rfl⟩ := IsFractionRing.div_surjective (A := B) l
        have hd0 := IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors (K := L) hd
        refine ⟨algebraMap B D.B₁ n, algebraMap B D.B₁ d, ?_, ?_⟩
        · rw [hψB]
          exact (map_ne_zero τ).mpr hd0
        · rw [hψB, hψB, ← map_mul, div_mul_cancel₀ _ hd0]
      · have : IsDomain D.A₁ :=
          (IsIntegralClosure.algebraMap_injective D.A₁ A K₁).isDomain (algebraMap D.A₁ K₁)
        have := IsIntegralClosure.isFractionRing_of_finite_extension A K K₁ D.A₁
        obtain ⟨n, d, hd, rfl⟩ := IsFractionRing.div_surjective (A := D.A₁) k
        have hd0 := IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors (K := K₁) hd
        refine ⟨algebraMap D.A₁ D.B₁ n, algebraMap D.A₁ D.B₁ d, ?_, ?_⟩
        · rw [hψA]
          exact (map_ne_zero σ).mpr hd0
        · rw [hψA, hψA, ← map_mul, div_mul_cancel₀ _ hd0]
    | one => exact ⟨1, 1, by simp, by simp⟩
    | add x y _ _ hx hy =>
      obtain ⟨b₁, b₂, hb₂, hxb⟩ := hx
      obtain ⟨c₁, c₂, hc₂, hyc⟩ := hy
      refine ⟨b₁ * c₂ + c₁ * b₂, b₂ * c₂, by simp [hb₂, hc₂], ?_⟩
      rw [map_add, map_mul, map_mul, map_mul, ← hxb, ← hyc]
      ring
    | neg x _ hx =>
      obtain ⟨b₁, b₂, hb₂, hxb⟩ := hx
      exact ⟨-b₁, b₂, hb₂, by rw [map_neg, ← hxb, neg_mul]⟩
    | inv x _ hx =>
      obtain ⟨b₁, b₂, hb₂, hxb⟩ := hx
      rcases eq_or_ne x 0 with rfl | hx0
      · exact ⟨0, 1, by simp, by simp⟩
      · refine ⟨b₂, b₁, ?_, ?_⟩
        · rw [← hxb]
          exact mul_ne_zero hx0 hb₂
        · rw [← hxb, ← mul_assoc, inv_mul_cancel₀ hx0, one_mul]
    | mul x y _ _ hx hy =>
      obtain ⟨b₁, b₂, hb₂, hxb⟩ := hx
      obtain ⟨c₁, c₂, hc₂, hyc⟩ := hy
      refine ⟨b₁ * c₁, b₂ * c₂, by simp [hb₂, hc₂], ?_⟩
      rw [map_mul, map_mul, ← hxb, ← hyc]
      ring
  intro y hy hy0
  obtain ⟨b₁, b₂, hb₂, hyb⟩ := hfrac y hy
  have hb₁ : ψ b₁ ≠ 0 := hyb ▸ mul_ne_zero hy0 hb₂
  obtain ⟨n₁, hn₁⟩ := key b₁ hb₁
  obtain ⟨n₂, hn₂⟩ := key b₂ hb₂
  refine ⟨c₀ ^ ((n₁ : ℤ) - n₂), ?_⟩
  have hv : V.valuation y * V.valuation (σ c₀) ^ n₂ = V.valuation (σ c₀) ^ n₁ := by
    rw [← hn₁, ← hn₂, ← map_mul, hyb]
  rw [map_zpow₀ σ, map_zpow₀ V.valuation, zpow_sub₀ hc₀, zpow_natCast, zpow_natCast, ← hv,
    mul_div_cancel_right₀ _ (pow_ne_zero _ hc₀)]

end WeakSolution

/-! ### Iterated roots in a function field -/

/-- **Iterated roots in a function field are constants.** In a function field `K` of one variable
over `k`, an element with a `q^n`-th root for every `n`, where `q ≥ 2`, is algebraic over `k`.

Proof. Otherwise `x` is transcendental, and `K` is finite over `k(x)`, of degree `d`
(`TauCeti.IsFunctionField.finiteDimensional_adjoin`). Take `q^n > d` and `y ^ q^n = x`. A relation
`P(x, y) = 0` with `P ∈ k[X, Y]` nonzero of `Y`-degree `< q^n` gives `P(Y^{q^n}, Y) = 0` in `k[Y]`,
since `y` is transcendental, which is impossible because its monomials stay distinct. So
`[k(x, y) : k(x)] = q^n > d`.

Proof: from `TauCeti.relfinrank_adjoin_pow_adjoin` and
`IntermediateField.relfinrank_mul_finrank_top`. -/
theorem isAlgebraic_of_forall_exists_pow_eq {k K : Type*} [Field k] [Field K] [Algebra k K]
    (hK : TauCeti.IsFunctionField k K) {q : ℕ} (hq : 2 ≤ q) {x : K}
    (hx : ∀ n : ℕ, ∃ y : K, y ^ q ^ n = x) : IsAlgebraic k x := by
  by_contra hxt
  have hxt : Transcendental k x := hxt
  have := hK.finiteDimensional_adjoin hxt
  obtain ⟨y, hy⟩ := hx (Module.finrank (IntermediateField.adjoin k {x}) K)
  have hyt : Transcendental k y := fun hya ↦ hxt (hy ▸ hya.pow _)
  have := hK.finiteDimensional_adjoin hyt
  have hle : IntermediateField.adjoin k {x} ≤ IntermediateField.adjoin k {y} := by
    rw [IntermediateField.adjoin_simple_le_iff, ← hy]
    exact pow_mem (IntermediateField.mem_adjoin_simple_self k y) _
  -- `[k(y) : k(x)] = q ^ d` with `d = [K : k(x)]`, while the tower law bounds it by `d`.
  have hrel := TauCeti.relfinrank_adjoin_pow_adjoin hyt
    (q ^ Module.finrank (IntermediateField.adjoin k {x}) K)
  rw [hy] at hrel
  have hmul := IntermediateField.relfinrank_mul_finrank_top hle
  rw [hrel] at hmul
  have hpos : 0 < Module.finrank (IntermediateField.adjoin k {y}) K := Module.finrank_pos
  have hlt : Module.finrank (IntermediateField.adjoin k {x}) K <
      q ^ Module.finrank (IntermediateField.adjoin k {x}) K := Nat.lt_pow_self (by omega)
  have := Nat.le_mul_of_pos_right (q ^ Module.finrank (IntermediateField.adjoin k {x}) K) hpos
  omega

/-! ### Residues of algebraic elements -/

/-- **Residues of algebraic elements.** Let `w` be a valuation subring of `F`, `L → F` a field
extension and `κ` a field over `κ(w)`. If the residue of every element of `w ∩ L` is algebraic
over `κ`, so is the residue of every element of `w` algebraic over `L`: normalize an algebraic
relation so that its coefficients lie in `w ∩ L` and one of them is `1`, and reduce it. -/
theorem isAlgebraic_residue_of_isAlgebraic {κ L F : Type*} [Field κ] [Field L] [Field F]
    [Algebra L F] {w : ValuationSubring F} [Algebra κ (ResidueField w)]
    (hL : ∀ (b : L) (hb : algebraMap L F b ∈ w), IsAlgebraic κ (residue w ⟨_, hb⟩))
    {y : F} (hy : y ∈ w) (halg : IsAlgebraic L y) : IsAlgebraic κ (residue w ⟨y, hy⟩) := by
  classical
  obtain ⟨P, hP0, hPy⟩ := halg
  obtain ⟨c, hc, g, ⟨i, hi⟩, rfl⟩ :=
    FundamentalInequality.exists_normalize (V := w.comap (algebraMap L F)) hP0
  let ι : w.comap (algebraMap L F) →+* w := (algebraMap L F).restrict _ w fun _ ↦ id
  let ρ : w.comap (algebraMap L F) →+* ResidueField w := (residue w).comp ι
  let K' := algebraicClosure κ (ResidueField w)
  have hcoeff : ∀ n, (g.map ρ).coeff n ∈ Set.range (algebraMap K' (ResidueField w)) := fun n ↦
    ⟨⟨_, mem_algebraicClosure_iff.2 (hL _ (g.coeff n).2)⟩, by rw [Polynomial.coeff_map]; rfl⟩
  obtain ⟨q, hq⟩ := (Polynomial.lifts_iff_coeff_lifts _).2 hcoeff
  rw [Polynomial.coe_mapRingHom] at hq
  have hq0 : q ≠ 0 := by
    rintro rfl
    have := congrArg (Polynomial.coeff · i) hq
    simp [Polynomial.coeff_map, hi, ρ] at this
  have hg0 : g.eval₂ ι ⟨y, hy⟩ = 0 := by
    apply Subtype.ext
    have h1 : ((g.eval₂ ι ⟨y, hy⟩ : w) : F) = Polynomial.eval₂ (algebraMap L F) y
        (g.map (algebraMap (w.comap (algebraMap L F)) L)) := by
      rw [Polynomial.eval₂_map]
      change w.subtype (g.eval₂ ι ⟨y, hy⟩) = _
      rw [Polynomial.hom_eval₂]
      rfl
    rw [h1]
    rw [Polynomial.aeval_def, Polynomial.eval₂_mul, Polynomial.eval₂_C, mul_eq_zero] at hPy
    exact hPy.resolve_left (by simpa using hc)
  have hK' : IsAlgebraic K' (residue w ⟨y, hy⟩) := by
    refine ⟨q, hq0, ?_⟩
    rw [← Polynomial.aeval_map_algebraMap (ResidueField w), hq, Polynomial.aeval_def,
      Polynomial.eval₂_map, Algebra.algebraMap_self, RingHom.id_comp]
    change g.eval₂ ((residue w).comp ι) (residue w ⟨y, hy⟩) = 0
    rw [← Polynomial.hom_eval₂, hg0, map_zero]
  exact hK'.restrictScalars κ

/-! ### The setting of `exists_weakSolution_valuation` -/

section Setting

variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [Algebra k ℂ_[p]]
  (hk : ∀ x : k, x ≠ 0 → ∃ m : ℤ, ‖algebraMap k ℂ_[p] x‖ = (p : ℝ) ^ m)
  (E : IntermediateField k ℂ_[p]) [FiniteDimensional k E]
  {FE : Type} [Field FE] [Algebra E FE] (hFE : IsCurveFunctionField E FE)
  {F : Type} [Field F] [Algebra ℂ_[p] F] [Algebra FE F] [IsScalarTower E FE F]
  (hF : IsCurveFunctionField ℂ_[p] F)
  (hgen : IntermediateField.adjoin ℂ_[p] (Set.range (algebraMap FE F)) = ⊤)
  (w : ValuationSubring F) (hw : w.comap (algebraMap ℂ_[p] F) = PadicComplexInt p)
  (hκ : letI := residueAlgebra hw
    TauCeti.IsFunctionField (IsLocalRing.ResidueField (PadicComplexInt p))
      (IsLocalRing.ResidueField w))

include hk hFE hF hgen hκ in
/-- **`w|_{F_E}` is discrete.** In the setting of `exists_weakSolution_valuation`, the valuation
ring `B = w ∩ F_E` of the restriction of `w` to `F_E` is a discrete valuation ring.

Proof (the first hypothesis of Tag 09F9 in the docstring of `exists_weakSolution_valuation`). The
restriction of `w` to `E` has valuation ring `O_E`, a discrete valuation ring
(`CpExt.isDiscreteValuationRing_intSubring`). The residue field `κ_B` is transcendental over
`κ_E ⊆ κ`: by `exists_adjoin_residue_eq_top_aux` the residues of `L(E_1)` generate `κ(w)` over
`κ` for some finite `E_1`, and `L(E_1)` is finite over `F_E`, so its residue field is algebraic
over `κ_B`; were `κ_B` algebraic over `κ`, so would be `κ(w)`, which is a function field over
`κ`. Abhyankar's inequality for the finitely generated extension `F_E/E` of transcendence
degree one, with its case of equality (A. J. Engler, A. Prestel, *Valued Fields*, Springer 2005,
Theorem 3.4.3), then gives that `Γ_B/Γ_E` is a finitely generated torsion group, so `Γ_B ≅ ℤ`
like `Γ_E`. -/
theorem isDiscreteValuationRing_comap_funField :
    IsDiscreteValuationRing (w.comap (algebraMap FE F)) := by
  classical
  set B := w.comap (algebraMap FE F)
  set O := B.comap (algebraMap E FE)
  have hEF : ∀ a : E, algebraMap FE F (algebraMap E FE a) = algebraMap ℂ_[p] F (a : ℂ_[p]) :=
    fun a ↦ (IsScalarTower.algebraMap_apply E FE F a).symm
  have hO : O = CpExt.intSubring p E := by
    ext a
    change algebraMap FE F (algebraMap E FE a) ∈ w ↔ (a : ℂ_[p]) ∈ PadicComplexInt p
    rw [hEF, ← hw]
    rfl
  have : IsDiscreteValuationRing O := hO ▸ CpExt.isDiscreteValuationRing_intSubring hk E
  let : Algebra O FE := ((algebraMap E FE).comp O.subtype).toAlgebra
  have : IsScalarTower O E FE := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  let := residueAlgebra hw
  -- `κ(w)` is not algebraic over `κ`
  have hκt : ¬ Algebra.IsAlgebraic (ResidueField (PadicComplexInt p)) (ResidueField w) := by
    intro h
    obtain ⟨x, hx, -⟩ := hκ
    exact hx (h.isAlgebraic x)
  -- the map `O → 𝒪_{ℂ_p}`
  let φ : O →+* PadicComplexInt p :=
    ((E.val : E →+* ℂ_[p]).comp O.subtype).codRestrict (PadicComplexInt p).toSubring
      fun a ↦ by
        have h : (a : E) ∈ CpExt.intSubring p E := by rw [← hO]; exact a.2
        exact h
  let gB : B →+* w := (algebraMap FE F).restrict B w fun _ ↦ id
  have : IsLocalHom gB := Inertia.isLocalHom_restrict_comap w (algebraMap FE F)
  have hcomp : gB.comp (FundamentalInequality.toMap (rfl : B.comap (algebraMap E FE) = O)) =
      (integralMap hw).comp φ := by
    ext a
    exact hEF a
  -- a residually transcendental element of `B`
  obtain ⟨f, hfB, hf⟩ : ∃ (f : FE) (hf : f ∈ B),
      letI := FundamentalInequality.residueAlgebra (rfl : B.comap (algebraMap E FE) = O)
      Transcendental (ResidueField O) (residue B ⟨f, hf⟩) := by
    by_contra hcon
    apply hκt
    -- residues of `B` are algebraic over `κ`
    have hB : ∀ (b : FE) (hb : algebraMap FE F b ∈ w),
        IsAlgebraic (ResidueField (PadicComplexInt p)) (residue w ⟨_, hb⟩) := by
      intro b hb
      let := FundamentalInequality.residueAlgebra (rfl : B.comap (algebraMap E FE) = O)
      have hb' : IsAlgebraic (ResidueField O) (residue B ⟨b, hb⟩) :=
        not_not.1 fun h ↦ hcon ⟨b, hb, h⟩
      obtain ⟨P, hP0, hPb⟩ := hb'
      obtain ⟨Q, rfl⟩ := Polynomial.map_surjective (residue O) residue_surjective P
      have hQB : Q.eval₂ (FundamentalInequality.toMap rfl) ⟨b, hb⟩ ∈ maximalIdeal B := by
        rw [← residue_eq_zero_iff, Polynomial.hom_eval₂]
        rw [Polynomial.aeval_def, Polynomial.eval₂_map] at hPb
        convert hPb using 2
        exact RingHom.ext fun a ↦
          (FundamentalInequality.residueAlgebra_algebraMap_residue rfl a).symm
      have hQw : gB (Q.eval₂ (FundamentalInequality.toMap rfl) ⟨b, hb⟩) ∈ maximalIdeal w :=
        map_nonunit gB _ hQB
      rw [Polynomial.hom_eval₂, hcomp] at hQw
      refine ⟨(Q.map φ).map (residue (PadicComplexInt p)), ?_, ?_⟩
      · obtain ⟨i, hi⟩ := Polynomial.support_nonempty.2 hP0
        rw [Polynomial.mem_support_iff, Polynomial.coeff_map] at hi
        have hu : IsUnit (Q.coeff i) := by
          by_contra h
          exact hi ((residue_eq_zero_iff _).2 h)
        intro h0
        have h1 := congrArg (Polynomial.coeff · i) h0
        simp only [Polynomial.coeff_map, Polynomial.coeff_zero, residue_eq_zero_iff] at h1
        exact h1 (hu.map φ)
      · have h0 := (residue_eq_zero_iff _).2 hQw
        rw [Polynomial.hom_eval₂] at h0
        rw [Polynomial.aeval_def, Polynomial.eval₂_map, Polynomial.eval₂_map]
        have := isLocalHom_integralMap hw
        convert h0 using 2
        · exact RingHom.ext fun a ↦ ResidueField.map_residue _ _
        · rfl
    -- the residues of some `L(E₁)` generate `κ(w)`
    obtain ⟨E₁, _, hE₁⟩ := exists_adjoin_residue_eq_top_aux (k := k) hF.trdeg_eq_one hgen hw hκ
    have hL₁ : ∀ x ∈ Subfield.closure
        (Set.range (algebraMap FE F) ∪ algebraMap ℂ_[p] F '' E₁), IsAlgebraic FE x := by
      intro x hx
      refine mem_algebraicClosure_iff.1 ((Subfield.closure_le (t :=
        (algebraicClosure FE F).toSubfield)).2 ?_ hx)
      rintro _ (⟨b, rfl⟩ | ⟨c, hc, rfl⟩)
      · exact mem_algebraicClosure_iff.2 (isAlgebraic_algebraMap b)
      · have hc' : IsAlgebraic k (⟨c, hc⟩ : E₁) := Algebra.IsAlgebraic.isAlgebraic _
        have hck : IsAlgebraic k c := (IntermediateField.isAlgebraic_iff).1 hc'
        have hcE : IsAlgebraic E (algebraMap ℂ_[p] F c) :=
          (hck.tower_top E).algHom (IsScalarTower.toAlgHom E ℂ_[p] F)
        exact mem_algebraicClosure_iff.2 (hcE.tower_top FE)
    have hle : IntermediateField.adjoin (κ p) {y : ResidueField w | ∃ x ∈ Subfield.closure
        (Set.range (algebraMap FE F) ∪ algebraMap ℂ_[p] F '' E₁), ∃ hx : x ∈ w,
          residue w ⟨x, hx⟩ = y} ≤ algebraicClosure (κ p) (ResidueField w) := by
      rw [IntermediateField.adjoin_le_iff]
      rintro _ ⟨x, hx, hxw, rfl⟩
      exact mem_algebraicClosure_iff.2 (isAlgebraic_residue_of_isAlgebraic hB hxw (hL₁ x hx))
    rw [hE₁] at hle
    exact ⟨fun z ↦ mem_algebraicClosure_iff.1 (hle IntermediateField.mem_top)⟩
  have hft := GaussValuation.transcendental_of_transcendental_residue rfl hfB hf
  have : Algebra.EssFiniteType E FE := IntermediateField.fg_top_iff.mp hFE.fg
  have hFF : TauCeti.IsFunctionField E FE :=
    TauCeti.isFunctionField_iff_trdeg_eq_one.mpr hFE.trdeg_eq_one
  have := hFF.finiteDimensional_adjoin hft
  exact GaussValuation.isDiscreteValuationRing_of_transcendental_residue rfl hfB hf

include hk hFE hF hgen hκ in
/-- **Weakly unramified restrictions persist** (the last step of the docstring of
`exists_weakSolution_valuation`). In its setting, let `E' ⊆ ℂ_p` be finite over `k` such that
every value of `w` on `L(E') ⊆ F`, the subfield generated by `F_E` and `E'`, is a value on `E'`.
Then the same holds for every finite `E'' ⊇ E'`.

Proof. `w|_{L(E')}` is discrete (`isDiscreteValuationRing_comap_funField`, and `L(E')` is finite
over `F_E`). Pass to completions: the completion of `L(E'')` is the compositum of that of
`L(E')` and `Ê''`, and value groups do not change. Residue fields of subfields of `ℂ_p` lie in
`𝔽̄_p` and are perfect, so `Ê''/Ê'` is an unramified extension `T/Ê'` followed by a totally
ramified one, separable as the characteristic is zero. The base change of `O_{w|L(E')}^` to
`O_T` is étale, a product of discrete valuation rings each weakly unramified over `O_T`; the
base change along the totally ramified `Ê''/T` keeps it so by Stacks, Lemma 15.118.3 (Tag 09ER,
`IsDiscreteValuationRing.isField_tensorProduct_and_isDVR_baseChange_of_totallyRamified`). -/
theorem valuation_mem_of_le (E' : IntermediateField k ℂ_[p]) [FiniteDimensional k E']
    (hE' : ∀ y ∈ Subfield.closure (Set.range (algebraMap FE F) ∪ algebraMap ℂ_[p] F '' E'),
      y ≠ 0 → ∃ c ∈ E', w.valuation y = w.valuation (algebraMap ℂ_[p] F c))
    (E'' : IntermediateField k ℂ_[p]) [FiniteDimensional k E''] (hle : E' ≤ E'') :
    ∀ y ∈ Subfield.closure (Set.range (algebraMap FE F) ∪ algebraMap ℂ_[p] F '' E''),
      y ≠ 0 → ∃ c ∈ E'', w.valuation y = w.valuation (algebraMap ℂ_[p] F c) := by
  let : Algebra E' E'' := (IntermediateField.inclusion hle).toRingHom.toAlgebra
  have : IsScalarTower k E' E'' := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have : FiniteDimensional E' E'' := Module.Finite.of_restrictScalars_finite k E' E''
  let ι : E'' →+* F := (algebraMap ℂ_[p] F).comp (E''.val : E'' →+* ℂ_[p])
  have hO : w.comap (ι.comp (algebraMap E' E'')) = (PadicComplexInt p).comap
      (E'.val : E' →+* ℂ_[p]) := by
    rw [← hw, ValuationSubring.comap_comap]
    rfl
  have : IsDiscreteValuationRing (w.comap (ι.comp (algebraMap E' E''))) := by
    rw [hO]
    exact CpExt.isDiscreteValuationRing_intSubring hk E'
  have : PerfectField (ResidueField (w.comap (ι.comp (algebraMap E' E'')))) := by
    rw [hO]
    exact perfectField_residueField_placeSubring p _
  set M := Subfield.closure (Set.range (algebraMap FE F) ∪ algebraMap ℂ_[p] F '' E')
  have key := exists_valuation_eq_of_compositum ι w M
    (fun c : E' ↦ Subfield.subset_closure (Or.inr ⟨(c : ℂ_[p]), c.2, rfl⟩))
    (fun y hy hy0 ↦ by
      obtain ⟨c, hc, hcy⟩ := hE' y hy hy0
      exact ⟨⟨c, hc⟩, hcy⟩)
  intro y hy hy0
  have hle' : Subfield.closure (Set.range (algebraMap FE F) ∪ algebraMap ℂ_[p] F '' E'') ≤
      Subfield.closure ((M : Set F) ∪ Set.range ι) := by
    refine Subfield.closure_le.2 ?_
    rintro _ (⟨b, rfl⟩ | ⟨c, hc, rfl⟩)
    · exact Subfield.subset_closure
        (Or.inl (Subfield.subset_closure (Or.inl ⟨b, rfl⟩)))
    · exact Subfield.subset_closure (Or.inr ⟨⟨c, hc⟩, rfl⟩)
  obtain ⟨c, hc⟩ := key y (hle' hy) hy0
  exact ⟨c, c.2, hc⟩

end Setting

end SectionConjecture.Standard
