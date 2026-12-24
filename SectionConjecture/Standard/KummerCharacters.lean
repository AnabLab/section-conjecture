import SectionConjecture.PartI.ArithmeticGroups
import SectionConjecture.PartI.IntrinsicDivisor
import SectionConjecture.Curves.LineInertia
import SectionConjecture.Phase2.InertiaIndex

/-!
# Kummer characters of the geometric fundamental group

Kummer theory for the unramified cyclic covers of the geometric curve, the content of
`Standard.card_hom_rootsOfUnity_eq_card_kummerGroup` (`Standard/KummerDivisors.lean`).

Let `F/K` be the function field of a curve over a field of characteristic zero, `K̄` the
algebraic closure of `K` in `Ω = F̄`, and `K₀ = F K̄`. The inertia groups fix `K̄`, so
`Gal(Ω/K₀) → Gal(Ω/F) → π₁(X)` lands in `Δ_X`. It is a quotient map onto `Δ_X` whose kernel is
cut out by the inertia kernel (`toDelta`, `isQuotientMap_toDelta`, `mem_ker_toDelta`). So the
characters of `Δ_X` with open kernel are the characters of `Gal(Ω/K₀)` with open kernel that
kill the inertia kernel (`card_chars_eq`).

* `kummerChar`: the character `σ ↦ σ(α)/α` of `Gal(Ω/K₀)` with values in `μ_m(K̄)`, for
  `α^m ∈ K₀`. It is trivial exactly when `α ∈ K₀`, and by Hilbert 90 (`exists_apply_eq_mul`,
  from Mathlib's finite version) every character with open kernel is one of these
  (`exists_kummerChar_eq`).
* `ker_toDelta_le_iff`: the character of `a^{1/m}` kills the inertia kernel exactly when `m`
  divides the order of `a` at every place of `K̄ · F`. One direction is the ramification bound
  `Phase2.horizontal_index_of_inertia_pow_fixes` with `dvd_ord_of_ambient_geometric_value`. For
  the other, inertia fixes `α` when `α^m` is a unit times an `m`-th power (`inertia_apply_root`).
* `card_chars_eq_card_quotient`: along `K̄ · F ≅ L` (`exists_algEquiv`), the continuous
  characters `Δ_X → μ_m(K̄)` are as many as the elements of `{a ∈ Lˣ : m ∣ div a} / (Lˣ)^m`.
-/

noncomputable section

namespace SectionConjecture.Standard.KummerCharacters

open scoped TensorProduct

variable {K F : Type} [Field K] [Field F] [Algebra K F]

local notation "K₀" => IntermediateField.adjoin F (Kbar K F : Set (Ω F))

local notation "B₀" =>
  IntermediateField.adjoin (Kbar K F) ((⊥ : IntermediateField F (Ω F)) : Set (Ω F))

/-- `Ω/K₀` is Galois. -/
theorem isGalois_geom [CharZero F] : IsGalois K₀ (Ω F) := by
  have : Algebra.IsAlgebraic K₀ (Ω F) := Algebra.IsAlgebraic.tower_top (K := F) K₀
  have : IsAlgClosure K₀ (Ω F) := ⟨inferInstance, inferInstance⟩
  have : CharZero K₀ := charZero_of_injective_algebraMap (algebraMap F K₀).injective
  exact {}

/-- `Gal(Ω/K₀) → Gal(Ω/F)` is continuous. -/
theorem continuous_restrictScalars :
    Continuous (AlgEquiv.restrictScalarsHom F : Gal(Ω F / K₀) →* Gal(Ω F / F)) := by
  have : Algebra.IsAlgebraic K₀ (Ω F) := Algebra.IsAlgebraic.tower_top (K := F) K₀
  refine continuous_of_continuousAt_one _ (continuousAt_def.mpr fun U hU ↦ ?_)
  rw [map_one, krullTopology_mem_nhds_one_iff] at hU
  obtain ⟨E, hE, hEU⟩ := hU
  obtain ⟨n, b, hb⟩ := Module.Finite.exists_fin (R := F) (M := E)
  let V : Set Gal(Ω F / K₀) := ⋂ i, MulAction.stabilizer Gal(Ω F / K₀) (b i : Ω F)
  have hV : IsOpen V := isOpen_iInter_of_finite fun i ↦ stabilizer_isOpen_of_isIntegral _
  refine Filter.mem_of_superset (hV.mem_nhds (Set.mem_iInter.mpr fun i ↦ one_mem _)) ?_
  intro σ hσ
  apply hEU
  have hfix : ((AlgEquiv.restrictScalarsHom F σ).toLinearMap ∘ₗ E.val.toLinearMap) =
      E.val.toLinearMap := by
    refine LinearMap.ext_on_range hb fun i ↦ ?_
    exact Set.mem_iInter.mp hσ i
  exact (IntermediateField.mem_fixingSubgroup_iff E _).mpr fun x hx ↦
    LinearMap.congr_fun hfix ⟨x, hx⟩

/-- An automorphism over `K₀` acts trivially on `K̄`. -/
theorem res_restrictScalars (σ : Gal(Ω F / K₀)) :
    res K F (AlgEquiv.restrictScalarsHom F σ) = 1 := by
  rw [← MonoidHom.mem_ker, Standard.mem_ker_res_iff]
  intro x hx
  exact σ.commutes ⟨x, IntermediateField.subset_adjoin F _ (mem_algebraicClosure_iff.mpr hx)⟩

variable (K F) in
/-- An automorphism over `F` trivial on the constants, as an automorphism over `K₀`. -/
def ofRes (τ : Gal(Ω F / F)) (h : res K F τ = 1) : Gal(Ω F / K₀) :=
  { τ.toRingEquiv with commutes' := fun c ↦ Phase2.apply_eq_of_mem_geometricBase h c.2 }

/-- `ofRes` is a section of `Gal(Ω/K₀) → Gal(Ω/F)` over `ker res`. -/
theorem restrictScalars_ofRes (τ : Gal(Ω F / F)) (h : res K F τ = 1) :
    AlgEquiv.restrictScalarsHom F (ofRes K F τ h) = τ :=
  AlgEquiv.ext fun _ ↦ rfl

variable (K F) in
/-- The quotient map `Gal(Ω/K₀) → Δ_X`, through `Gal(Ω/F) → π₁(X)`. -/
def toDelta : Gal(Ω F / K₀) →* (pi1Res K F).ker :=
  ((QuotientGroup.mk' (inertiaKernel K F)).comp (AlgEquiv.restrictScalarsHom F)).codRestrict _
    fun σ ↦ MonoidHom.mem_ker.mpr (res_restrictScalars σ)

/-- `Gal(Ω/K₀) → Δ_X` is surjective. -/
theorem toDelta_surjective : Function.Surjective (toDelta K F) := by
  rintro ⟨δ, hδ⟩
  obtain ⟨τ, rfl⟩ := QuotientGroup.mk_surjective δ
  have h : res K F τ = 1 := hδ
  exact ⟨ofRes K F τ h, Subtype.ext (congrArg QuotientGroup.mk (restrictScalars_ofRes τ h))⟩

variable (K F) in
/-- `Gal(Ω/K₀) → Δ_X` is continuous. -/
theorem continuous_toDelta : Continuous (toDelta K F) :=
  (continuous_quot_mk.comp (continuous_restrictScalars (K := K))).subtype_mk _

/-- The kernel of `Gal(Ω/K₀) → Δ_X` is the preimage of the inertia kernel. -/
theorem mem_ker_toDelta {σ : Gal(Ω F / K₀)} :
    σ ∈ (toDelta K F).ker ↔ AlgEquiv.restrictScalarsHom F σ ∈ inertiaKernel K F := by
  rw [MonoidHom.mem_ker, ← QuotientGroup.eq_one_iff]
  exact Subtype.ext_iff

variable (K F) in
/-- `Gal(Ω/K₀) → Δ_X` is a quotient map. -/
theorem isQuotientMap_toDelta [CharZero F] : Topology.IsQuotientMap (toDelta K F) := by
  have := isGalois_geom (K := K) (F := F)
  have := t2Space_pi1 K F
  exact .of_surjective_continuous toDelta_surjective (continuous_toDelta K F)

/-- **Hilbert 90** for a character with open kernel: a continuous character
`ψ : Gal(E/k) → kˣ` of a Galois extension is `σ ↦ σ(β)/β` for some nonzero `β ∈ E`. -/
theorem exists_apply_eq_mul {k E : Type*} [Field k] [Field E] [Algebra k E] [IsGalois k E]
    (ψ : Gal(E/k) →* kˣ) (hψ : IsOpen (ψ.ker : Set Gal(E/k))) :
    ∃ β : E, β ≠ 0 ∧ ∀ σ : Gal(E/k), σ β = algebraMap k E (ψ σ) * β := by
  let H : ClosedSubgroup Gal(E/k) := ⟨ψ.ker, Subgroup.isClosed_of_isOpen _ hψ⟩
  have : H.Normal := MonoidHom.normal_ker ψ
  let M := IntermediateField.fixedField H.1
  have hfix : M.fixingSubgroup = ψ.ker := InfiniteGalois.fixingSubgroup_fixedField H
  have : FiniteDimensional k M := by
    rw [← InfiniteGalois.isOpen_iff_finite, hfix]
    exact hψ
  let e : Gal(E/k) ⧸ H.1 ≃* Gal(M/k) := InfiniteGalois.normalAutEquivQuotient H
  have he (σ : Gal(E/k)) (x : M) : ((e σ x : M) : E) = σ x := by
    rw [InfiniteGalois.normalAutEquivQuotient_apply]
    exact AlgEquiv.restrictNormal_commutes σ M x
  let χ : Gal(M/k) →* kˣ := (QuotientGroup.kerLift ψ).comp e.symm.toMonoidHom
  have hχ (σ : Gal(E/k)) : χ (e σ) = ψ σ := by
    simp only [χ, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulEquiv.symm_apply_apply]
    exact QuotientGroup.kerLift_mk ψ σ
  let g : Gal(M/k) → Mˣ := fun τ ↦ Units.map (algebraMap k M) (χ τ)
  obtain ⟨β, hβ⟩ := groupCohomology.isMulCoboundary₁_of_isMulCocycle₁_of_aut_to_units g
    fun τ₁ τ₂ ↦ by
      apply Units.ext
      simp only [g, map_mul, AlgEquiv.smul_units_def, Units.val_mul, Units.coe_map,
        MonoidHom.coe_coe, AlgEquiv.commutes]
      ring
  refine ⟨((β : M) : E), fun h ↦ β.ne_zero (Subtype.ext h), fun σ ↦ ?_⟩
  have h1 := div_eq_iff_eq_mul.mp (hβ (e σ))
  have h2 := congrArg (fun u : Mˣ ↦ ((u : M) : E)) h1
  simp only [AlgEquiv.smul_units_def, Units.coe_map, MonoidHom.coe_coe, Units.val_mul] at h2
  rw [he, MulMemClass.coe_mul] at h2
  rw [h2]
  simp only [g, Units.coe_map, MonoidHom.coe_coe, hχ]
  rfl

section Kummer

variable {m : ℕ}

/-- `σ(α)/α` is an `m`-th root of unity if `α^m ∈ K₀`. -/
theorem div_pow_eq_one {α : Ω F} (hα : α ^ m ∈ K₀) (hα0 : α ≠ 0) (σ : Gal(Ω F / K₀)) :
    (σ α / α) ^ m = 1 := by
  rw [div_pow, ← map_pow, show σ (α ^ m) = α ^ m from σ.commutes ⟨_, hα⟩,
    div_self (pow_ne_zero _ hα0)]

/-- The value in `Ω` of a root of unity of `K̄`. -/
def coeRoot (ζ : rootsOfUnity m (Kbar K F)) : Ω F := ((ζ : (Kbar K F)ˣ) : Kbar K F)

/-- `coeRoot` is injective. -/
theorem coeRoot_injective : Function.Injective (coeRoot (K := K) (F := F) (m := m)) :=
  fun _ _ h ↦ Subtype.ext (Units.ext (Subtype.ext h))

/-- `coeRoot` preserves `1`. -/
@[simp]
theorem coeRoot_one : coeRoot (1 : rootsOfUnity m (Kbar K F)) = 1 := rfl

/-- `coeRoot` is multiplicative. -/
@[simp]
theorem coeRoot_mul (ζ η : rootsOfUnity m (Kbar K F)) :
    coeRoot (ζ * η) = coeRoot ζ * coeRoot η := rfl

/-- A root of unity of `K̄` lies in `K̄`. -/
theorem coeRoot_mem_Kbar (ζ : rootsOfUnity m (Kbar K F)) : coeRoot ζ ∈ Kbar K F :=
  ((ζ : (Kbar K F)ˣ) : Kbar K F).2

/-- A root of unity of order dividing `m` has `m`-th power `1` in `Ω`. -/
theorem coeRoot_pow (ζ : rootsOfUnity m (Kbar K F)) : coeRoot ζ ^ m = 1 := by
  have h : (ζ : (Kbar K F)ˣ) ^ m = 1 := (mem_rootsOfUnity m _).mp ζ.2
  have h' := congrArg (fun u : (Kbar K F)ˣ ↦ (((u : Kbar K F)) : Ω F)) h
  simpa [coeRoot] using h'

variable [NeZero m]

/-- An `m`-th root of unity of `Ω` lies in `K̄`. -/
theorem mem_Kbar_of_pow_eq_one {z : Ω F} (h : z ^ m = 1) : z ∈ Kbar K F := by
  refine mem_algebraicClosure_iff.mpr ⟨Polynomial.X ^ m - Polynomial.C 1,
    Polynomial.X_pow_sub_C_ne_zero (Nat.pos_of_ne_zero (NeZero.ne m)) 1, ?_⟩
  simp [h]

/-- A root of unity is nonzero in `Ω`. -/
theorem coeRoot_ne_zero (ζ : rootsOfUnity m (Kbar K F)) : coeRoot ζ ≠ 0 := by
  intro h
  have := coeRoot_pow ζ
  rw [h, zero_pow (NeZero.ne m)] at this
  exact zero_ne_one this

private def ratio {α : Ω F} (hα : α ^ m ∈ K₀) (hα0 : α ≠ 0) (σ : Gal(Ω F / K₀)) :
    rootsOfUnity m (Kbar K F) :=
  rootsOfUnity.mkOfPowEq ⟨σ α / α, mem_Kbar_of_pow_eq_one (div_pow_eq_one hα hα0 σ)⟩
    (Subtype.ext (by simpa using div_pow_eq_one hα hα0 σ))

private theorem coeRoot_ratio {α : Ω F} (hα : α ^ m ∈ K₀) (hα0 : α ≠ 0)
    (σ : Gal(Ω F / K₀)) : coeRoot (ratio hα hα0 σ) = σ α / α := by
  simp [coeRoot, ratio]

/-- The Kummer character `σ ↦ σ(α)/α` of `Gal(Ω/K₀)`, with values in `μ_m(K̄)`, for
`α^m ∈ K₀`. -/
def kummerChar {α : Ω F} (hα : α ^ m ∈ K₀) (hα0 : α ≠ 0) :
    Gal(Ω F / K₀) →* rootsOfUnity m (Kbar K F) where
  toFun := ratio hα hα0
  map_one' := coeRoot_injective (by rw [coeRoot_ratio, coeRoot_one, AlgEquiv.one_apply,
    div_self hα0])
  map_mul' σ τ := coeRoot_injective (by
    rw [coeRoot_mul, coeRoot_ratio, coeRoot_ratio, coeRoot_ratio, AlgEquiv.mul_apply]
    have hc : τ α / α ∈ K₀ := IntermediateField.subset_adjoin F _
      (mem_Kbar_of_pow_eq_one (div_pow_eq_one hα hα0 τ))
    have hσc : σ (τ α / α) = τ α / α := σ.commutes ⟨_, hc⟩
    calc σ (τ α) / α = σ (τ α / α * α) / α := by rw [div_mul_cancel₀ _ hα0]
      _ = σ α / α * (τ α / α) := by rw [map_mul, hσc]; ring)

/-- The value of the Kummer character at `σ` is `σ(α)/α`. -/
@[simp]
theorem coeRoot_kummerChar {α : Ω F} (hα : α ^ m ∈ K₀) (hα0 : α ≠ 0) (σ : Gal(Ω F / K₀)) :
    coeRoot (kummerChar hα hα0 σ) = σ α / α :=
  coeRoot_ratio hα hα0 σ

/-- The Kummer character depends only on `α^m`. -/
theorem kummerChar_eq_of_pow_eq {α β : Ω F} (hα : α ^ m ∈ K₀) (hα0 : α ≠ 0)
    (hβ : β ^ m ∈ K₀) (hβ0 : β ≠ 0) (h : β ^ m = α ^ m) :
    kummerChar hβ hβ0 = kummerChar hα hα0 := by
  refine MonoidHom.ext fun σ ↦ coeRoot_injective ?_
  rw [coeRoot_kummerChar, coeRoot_kummerChar]
  have hζ : (β / α) ^ m = 1 := by rw [div_pow, h, div_self (pow_ne_zero _ hα0)]
  have hσζ : σ (β / α) = β / α :=
    σ.commutes ⟨_, IntermediateField.subset_adjoin F _ (mem_Kbar_of_pow_eq_one hζ)⟩
  have hζ0 : β / α ≠ 0 := div_ne_zero hβ0 hα0
  calc σ β / β = σ (β / α * α) / (β / α * α) := by rw [div_mul_cancel₀ _ hα0]
    _ = σ α / α := by rw [map_mul, hσζ, mul_div_mul_left _ _ hζ0]

/-- The Kummer character is multiplicative in `α`. -/
theorem kummerChar_mul {α β : Ω F} (hα : α ^ m ∈ K₀) (hα0 : α ≠ 0)
    (hβ : β ^ m ∈ K₀) (hβ0 : β ≠ 0) (hαβ : (α * β) ^ m ∈ K₀) (hαβ0 : α * β ≠ 0) :
    kummerChar hαβ hαβ0 = kummerChar hα hα0 * kummerChar hβ hβ0 := by
  refine MonoidHom.ext fun σ ↦ coeRoot_injective ?_
  rw [MonoidHom.mul_apply, coeRoot_mul, coeRoot_kummerChar, coeRoot_kummerChar,
    coeRoot_kummerChar, map_mul, mul_div_mul_comm]

/-- The Kummer character is trivial exactly when `α ∈ K₀`. -/
theorem kummerChar_eq_one_iff [CharZero F] {α : Ω F} (hα : α ^ m ∈ K₀) (hα0 : α ≠ 0) :
    kummerChar hα hα0 = 1 ↔ α ∈ K₀ := by
  have := isGalois_geom (K := K) (F := F)
  constructor
  · intro h
    have hfix (σ : Gal(Ω F / K₀)) : σ α = α := by
      have := congrArg coeRoot (DFunLike.congr_fun h σ)
      rw [coeRoot_kummerChar, MonoidHom.one_apply, coeRoot_one] at this
      exact (div_eq_one_iff_eq hα0).mp this
    obtain ⟨c, hc⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed α).mpr hfix
    exact hc ▸ c.2
  · intro h
    refine MonoidHom.ext fun σ ↦ coeRoot_injective ?_
    rw [coeRoot_kummerChar, MonoidHom.one_apply, coeRoot_one,
      show σ α = α from σ.commutes ⟨α, h⟩, div_self hα0]

/-- The Kummer character has open kernel. -/
theorem isOpen_ker_kummerChar {α : Ω F} (hα : α ^ m ∈ K₀) (hα0 : α ≠ 0) :
    IsOpen ((kummerChar hα hα0).ker : Set Gal(Ω F / K₀)) := by
  have : Algebra.IsAlgebraic K₀ (Ω F) := Algebra.IsAlgebraic.tower_top (K := F) K₀
  refine Subgroup.isOpen_mono (H₁ := MulAction.stabilizer Gal(Ω F / K₀) α) (fun σ hσ ↦ ?_)
    (stabilizer_isOpen_of_isIntegral α)
  rw [MonoidHom.mem_ker]
  apply coeRoot_injective
  rw [coeRoot_kummerChar, coeRoot_one, ← AlgEquiv.smul_def, MulAction.mem_stabilizer_iff.mp hσ,
    div_self hα0]

/-- **Hilbert 90** for a character with open kernel. -/
theorem exists_kummerChar_eq [CharZero F] (ψ : Gal(Ω F / K₀) →* rootsOfUnity m (Kbar K F))
    (hψ : IsOpen (ψ.ker : Set Gal(Ω F / K₀))) :
    ∃ (β : Ω F) (hβ : β ^ m ∈ K₀) (hβ0 : β ≠ 0), kummerChar hβ hβ0 = ψ := by
  have := isGalois_geom (K := K) (F := F)
  have hmem (ζ : rootsOfUnity m (Kbar K F)) : coeRoot ζ ∈ K₀ :=
    IntermediateField.subset_adjoin F _ (coeRoot_mem_Kbar ζ)
  let ψ' : Gal(Ω F / K₀) →* K₀ˣ :=
    { toFun := fun σ ↦ Units.mk0 ⟨coeRoot (ψ σ), hmem _⟩
        fun h ↦ coeRoot_ne_zero (ψ σ) (congrArg Subtype.val h)
      map_one' := Units.ext (Subtype.ext (by simp))
      map_mul' := fun σ τ ↦ Units.ext (Subtype.ext (by simp)) }
  have hker : ψ'.ker = ψ.ker := by
    ext σ
    simp only [MonoidHom.mem_ker]
    constructor
    · intro h
      exact coeRoot_injective (congrArg (fun u : K₀ˣ ↦ ((u : K₀) : Ω F)) h)
    · intro h
      exact Units.ext (Subtype.ext (by simp [ψ', h]))
  obtain ⟨β, hβ0, hβ⟩ := exists_apply_eq_mul ψ' (hker ▸ hψ)
  have hβσ (σ : Gal(Ω F / K₀)) : σ β = coeRoot (ψ σ) * β := hβ σ
  have hβm : β ^ m ∈ K₀ := by
    obtain ⟨d, hd⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed (k := K₀)
      (β ^ m)).mpr fun σ ↦ by rw [map_pow, hβσ, mul_pow, coeRoot_pow, one_mul]
    exact hd ▸ d.2
  refine ⟨_, hβm, hβ0, MonoidHom.ext fun σ ↦ coeRoot_injective ?_⟩
  rw [coeRoot_kummerChar, hβσ, mul_div_cancel_right₀ _ hβ0]

end Kummer

section Inertia

/-- If every inertia element fixes `α`, so does the inertia kernel. -/
theorem fixes_of_inertiaSet {α : Ω F} (h : ∀ τ ∈ inertiaSet K F, τ α = α) :
    ∀ τ ∈ inertiaKernel K F, τ α = α := by
  intro τ hτ
  let S := MulAction.stabilizer Gal(Ω F / F) α
  have hc : IsClosed (S : Set Gal(Ω F / F)) := (isLocallyConstant_apply α).isClosed_fiber α
  have hle : inertiaKernel K F ≤ S := by
    refine Subgroup.topologicalClosure_minimal _ ?_ hc
    rw [Subgroup.normalClosure, Subgroup.closure_le]
    intro γ hγ
    obtain ⟨ρ, hρ, hconj⟩ := Group.mem_conjugatesOfSet_iff.mp hγ
    obtain ⟨a, rfl⟩ := isConj_iff.mp hconj
    exact MulAction.mem_stabilizer_iff.mpr (h _ (inertiaSet_conj_mem a hρ))
  exact MulAction.mem_stabilizer_iff.mp (hle hτ)

variable {m : ℕ} [NeZero m]

/-- An inertia element fixes an `m`-th root `α` of an element of `K₀` that is a unit at the
place up to an `m`-th power `c^m` with `c ∈ K₀`. -/
theorem inertia_apply_root {α c : Ω F} (hα : α ^ m ∈ K₀) (hα0 : α ≠ 0) (hc : c ∈ K₀)
    (hc0 : c ≠ 0) {W : ValuationSubring (Ω F)} {P : Place K F} (hW : LiesOver K F W P)
    (hu : W.valuation (α ^ m / c ^ m) = 1) (τ : ValuationSubring.decompositionSubgroup F W)
    (hτ : τ ∈ ValuationSubring.inertiaSubgroup F W) : τ.val α = α := by
  have hres := res_eq_one_of_mem_inertiaSubgroup hW τ hτ
  have hτc : τ.val c = c := Phase2.apply_eq_of_mem_geometricBase hres hc
  have hτx : τ.val (α ^ m) = α ^ m := Phase2.apply_eq_of_mem_geometricBase hres hα
  have hw0 : α / c ≠ 0 := div_ne_zero hα0 hc0
  have hv : W.valuation (α / c) = 1 := by
    apply (pow_eq_one_iff_of_nonneg (show 0 ≤ W.valuation (α / c) from zero_le)
      (NeZero.ne m)).mp
    rw [← map_pow, div_pow]
    exact hu
  have hw : α / c ∈ W := (W.valuation_le_one_iff _).mp hv.le
  have hsub : τ.val (α / c) - α / c ∈ W.nonunits :=
    (mem_inertiaSubgroup_iff_sub_mem_nonunits τ).mp hτ ⟨_, hw⟩
  have hratio : τ.val (α / c) / (α / c) = τ.val α / α := by
    rw [map_div₀, hτc]
    field_simp
  have hζ : τ.val α / α ∈ Kbar K F := mem_Kbar_of_pow_eq_one (by
    rw [div_pow, ← map_pow, hτx, div_self (pow_ne_zero _ hα0)])
  have hlt : τ.val α / α - 1 ∈ W.nonunits := by
    rw [← hratio, W.mem_nonunits_iff, div_sub_one hw0, map_div₀, hv, div_one]
    exact W.mem_nonunits_iff.mp hsub
  rcases W.mem_nonunits_iff_or.mp hlt with ht | ht
  · exact (div_eq_one_iff_eq hα0).mp (sub_eq_zero.mp ht)
  · exact False.elim (ht (coe_mem_of_liesOver hW ⟨_, inv_mem (sub_mem hζ (Kbar K F).one_mem)⟩))

/-- Membership in `K̄ · F` is membership in `K₀ = F K̄`. -/
theorem mem_geomB_iff {x : Ω F} : x ∈ B₀ ↔ x ∈ K₀ := by
  have h := geometric_cover_adjoin_toSubfield_eq (K := K) (⊥ : IntermediateField F (Ω F))
  rw [bot_sup_eq] at h
  exact SetLike.ext_iff.mp h x

variable [CharZero K]

omit [NeZero m] in
/-- If `m` divides the orders of `b` at all places of `K̄ · F`, then at every place of `Ω` over a
place of `F/K`, `b` is a unit up to an `m`-th power of an element of `K₀`. -/
theorem exists_unit_of_dvd (hB : IsCurveFunctionField (Kbar K F) B₀) {b : B₀} (hb0 : b ≠ 0)
    (hdvd : ∀ P : Place (Kbar K F) B₀, (m : ℤ) ∣ P.ord b)
    {W : ValuationSubring (Ω F)} {P₀ : Place K F} (hW : LiesOver K F W P₀) :
    ∃ c : Ω F, c ∈ K₀ ∧ c ≠ 0 ∧ W.valuation ((b : Ω F) / c ^ m) = 1 := by
  have : CharZero (Kbar K F) :=
    charZero_of_injective_algebraMap (algebraMap K (Kbar K F)).injective
  let : WeilCurves.FunctionField.IsFunctionField (Kbar K F) B₀ := hB.isFunctionField
  have hne : W.comap (algebraMap B₀ (Ω F)) ≠ ⊤ := by
    obtain ⟨u, hu0, hu⟩ := P₀.exists_ord_one_ne_zero
    intro htop
    have hmem : algebraMap F (Ω F) u⁻¹ ∈ B₀ :=
      IntermediateField.subset_adjoin _ _ (IntermediateField.algebraMap_mem _ u⁻¹)
    have h : (⟨_, hmem⟩ : B₀) ∈ W.comap (algebraMap B₀ (Ω F)) := htop ▸ trivial
    rcases (hW u⁻¹).mp h with h' | h'
    · exact inv_ne_zero hu0 h'
    · rw [P₀.ord_inv hu0, hu] at h'
      omega
  let Q : WeilCurves.FunctionField.Place (Kbar K F) B₀ :=
    ⟨W.comap (algebraMap B₀ (Ω F)), hne, fun c ↦ coe_mem_of_liesOver hW c⟩
  have hQ (z : B₀) : z ∈ Q.1 ↔ (z : Ω F) ∈ W := Iff.rfl
  obtain ⟨k, hk⟩ : (m : ℤ) ∣ Q.ord b := by simpa using hdvd (Place.ofWC Q)
  obtain ⟨π, hπ⟩ := Q.exists_ord_eq_one
  have hπ0 : π ≠ 0 := by
    rintro rfl
    rw [Q.ord_zero] at hπ
    exact zero_ne_one hπ
  have hc₀ : π ^ k ≠ 0 := zpow_ne_zero _ hπ0
  have hz0 : b / (π ^ k) ^ m ≠ 0 := div_ne_zero hb0 (pow_ne_zero _ hc₀)
  have hz : Q.ord (b / (π ^ k) ^ m) = 0 := by
    rw [Q.ord_div hb0 (pow_ne_zero _ hc₀), Q.ord_pow, Q.ord_zpow, hπ, hk]
    ring
  have hzW : ((b / (π ^ k) ^ m : B₀) : Ω F) ∈ W :=
    (hQ _).mp (Q.mem_iff_ord_nonneg.mpr (.inr hz.ge))
  have hzW' : (((b / (π ^ k) ^ m)⁻¹ : B₀) : Ω F) ∈ W :=
    (hQ _).mp (Q.mem_iff_ord_nonneg.mpr (.inr (by rw [Q.ord_inv, hz, neg_zero])))
  refine ⟨(π ^ k : B₀), mem_geomB_iff.mp (π ^ k).2, fun h ↦ hc₀ (Subtype.ext h), ?_⟩
  have he : (b : Ω F) / ((π ^ k : B₀) : Ω F) ^ m = ((b / (π ^ k) ^ m : B₀) : Ω F) := by
    simp
  rw [he]
  have h1 := (W.valuation_le_one_iff _).mpr hzW
  have h2 := (W.valuation_le_one_iff _).mpr hzW'
  have hpos : 0 < W.valuation ((b / (π ^ k) ^ m : B₀) : Ω F) :=
    (Valuation.pos_iff _).mpr fun h ↦ hz0 (Subtype.ext h)
  rw [IntermediateField.coe_inv, map_inv₀, inv_le_one₀ hpos] at h2
  exact le_antisymm h1 h2

/-- If the inertia kernel fixes an `m`-th root of `b`, then `m` divides the orders of `b` at all
places of `K̄ · F`. -/
theorem dvd_of_inertia_fixes (hF : IsCurveFunctionField K F)
    (hB : IsCurveFunctionField (Kbar K F) B₀) (b : B₀ˣ) {α : Ω F}
    (hαm : α ^ m = ((b : B₀) : Ω F)) (hfix : ∀ τ ∈ inertiaKernel K F, τ α = α) :
    ∀ P : Place (Kbar K F) B₀, (m : ℤ) ∣ P.ord (b : B₀) := by
  have hm : 0 < m := Nat.pos_of_ne_zero (NeZero.ne m)
  have : Algebra.IsAlgebraic K₀ (Ω F) := Algebra.IsAlgebraic.tower_top (K := F) K₀
  let D : IntermediateField K₀ (Ω F) := IntermediateField.adjoin K₀ {α}
  have : FiniteDimensional K₀ D :=
    IntermediateField.adjoin.finiteDimensional (Algebra.IsAlgebraic.isAlgebraic α).isIntegral
  have hD : ∀ σ ∈ inertiaSet K F, ∀ x ∈ D, (σ ^ 1) x = x := by
    intro σ hσ x hx
    have hσK : σ ∈ inertiaKernel K F :=
      Subgroup.le_topologicalClosure _ (Subgroup.subset_normalClosure hσ)
    have hr : res K F σ = 1 := MonoidHom.mem_ker.mp (inertiaKernel_le_ker_res hσK)
    let E : IntermediateField K₀ (Ω F) :=
      (σ.toRingHom.eqLocusField (RingHom.id _)).toIntermediateField
        fun a ↦ Phase2.apply_eq_of_mem_geometricBase hr a.property
    have hle : D ≤ E := IntermediateField.adjoin_simple_le_iff.mpr (hfix σ hσK)
    rw [pow_one]
    exact hle hx
  refine dvd_ord_of_ambient_geometric_value hF ⊥ hm hB b fun P₀ W hW ↦ ?_
  obtain ⟨a, ha⟩ := Phase2.horizontal_index_of_inertia_pow_fixes hF hD P₀ W hW α
    (IntermediateField.mem_adjoin_simple_self K₀ α)
  refine ⟨a, le_sup_right (a := (⊥ : IntermediateField F (Ω F))) a.2, ?_⟩
  rw [pow_one] at ha
  change W.valuation ((b : B₀) : Ω F) = _
  rw [← hαm, map_pow, ha]

end Inertia

section Characters

/-- The characters of `Δ_X` with open kernel are as many as the characters of `Gal(Ω/K₀)` with
open kernel that are trivial on the inertia kernel. -/
theorem card_chars_eq [CharZero F] {A : Type} [CommGroup A] :
    Nat.card {χ : (pi1Res K F).ker →* A // IsOpen (χ.ker : Set (pi1Res K F).ker)} =
      Nat.card {ψ : Gal(Ω F / K₀) →* A //
        (toDelta K F).ker ≤ ψ.ker ∧ IsOpen (ψ.ker : Set Gal(Ω F / K₀))} := by
  have hq := isQuotientMap_toDelta K F
  let f : {χ : (pi1Res K F).ker →* A // IsOpen (χ.ker : Set (pi1Res K F).ker)} →
      {ψ : Gal(Ω F / K₀) →* A //
        (toDelta K F).ker ≤ ψ.ker ∧ IsOpen (ψ.ker : Set Gal(Ω F / K₀))} :=
    fun χ ↦ ⟨χ.1.comp (toDelta K F), fun σ hσ ↦ by simp [MonoidHom.mem_ker.mp hσ], by
      rw [← MonoidHom.comap_ker, Subgroup.coe_comap]
      exact χ.2.preimage hq.continuous⟩
  refine Nat.card_congr (Equiv.ofBijective f ⟨fun χ₁ χ₂ h ↦ ?_, fun ψ ↦ ?_⟩)
  · exact Subtype.ext ((MonoidHom.cancel_right toDelta_surjective).mp (congrArg Subtype.val h))
  · let χ := (toDelta K F).liftOfSurjective toDelta_surjective ⟨ψ.1, ψ.2.1⟩
    have hχ : χ.comp (toDelta K F) = ψ.1 := (toDelta K F).liftOfRightInverse_comp _ _ _
    refine ⟨⟨χ, hq.isOpen_preimage.mp ?_⟩, Subtype.ext hχ⟩
    rw [← Subgroup.coe_comap, MonoidHom.comap_ker, hχ]
    exact ψ.2.2

end Characters

section FractionField

/-- `K̄ · F` is generated over `K̄` by the image of `F`. -/
theorem geomB_eq :
    B₀ = IntermediateField.adjoin (Kbar K F) (Set.range (IsScalarTower.toAlgHom K F (Ω F))) := by
  congr 1

variable [CharZero K]

/-- `K̄ · F` is the function field of a curve over `K̄`. -/
theorem isCurve_geomB (hF : IsCurveFunctionField K F) : IsCurveFunctionField (Kbar K F) B₀ := by
  have h := isCurve_adjoin_of_algebraic_constants (C := Kbar K F) hF
    (IsScalarTower.toAlgHom K F (Ω F))
  rwa [← geomB_eq] at h

/-- For algebraic constants `C/K`, the compositum `C · f(E)` is a fraction field of `C ⊗_K E`,
so it is isomorphic over `C` to any other fraction field. -/
theorem nonempty_algEquiv_adjoin {K E C T : Type} [Field K] [CharZero K] [Field E]
    [Algebra K E] [Field C] [Algebra K C] [Algebra.IsAlgebraic K C] [Field T] [Algebra K T]
    [Algebra C T] [IsScalarTower K C T] (hE : IsCurveFunctionField K E) (f : E →ₐ[K] T)
    (L : Type) [Field L] [Algebra C L] [Algebra (C ⊗[K] E) L] [IsScalarTower C (C ⊗[K] E) L]
    [IsFractionRing (C ⊗[K] E) L] :
    Nonempty (IntermediateField.adjoin C (Set.range f) ≃ₐ[C] L) := by
  let B := IntermediateField.adjoin C (Set.range f)
  have : IsScalarTower K C B := IsScalarTower.of_algebraMap_eq fun a ↦
    Subtype.ext (IsScalarTower.algebraMap_apply K C T a)
  let j : E →ₐ[K] B := f.codRestrict (B.toSubalgebra.restrictScalars K) fun x ↦
    IntermediateField.subset_adjoin C _ ⟨x, rfl⟩
  let μ : C ⊗[K] E →ₐ[C] B :=
    Algebra.TensorProduct.lift (Algebra.ofId C B) j fun _ _ ↦ mul_comm _ _
  have hμ (x : E) : μ ((1 : C) ⊗ₜ[K] x) = j x :=
    (Algebra.TensorProduct.lift_tmul _ _ _ _ _).trans (by rw [map_one, one_mul])
  let : Algebra (C ⊗[K] E) B := μ.toAlgebra
  have : IsScalarTower C (C ⊗[K] E) B := .of_algebraMap_eq fun x ↦ (μ.commutes x).symm
  have : IsFractionRing (C ⊗[K] E) B :=
    ConstantExtension.isFractionRing_tensor_of_adjoin hE f B rfl μ
      fun x ↦ congrArg Subtype.val (hμ x)
  exact ⟨(IsLocalization.algEquiv (nonZeroDivisors (C ⊗[K] E)) B L).restrictScalars C⟩

/-- `K̄ · F ⊆ Ω` is isomorphic over `K̄` to any fraction field of `K̄ ⊗_K F`. -/
theorem exists_algEquiv (hF : IsCurveFunctionField K F) (L : Type) [Field L]
    [Algebra (Kbar K F) L] [Algebra (Kbar K F ⊗[K] F) L]
    [IsScalarTower (Kbar K F) (Kbar K F ⊗[K] F) L] [IsFractionRing (Kbar K F ⊗[K] F) L] :
    Nonempty (B₀ ≃ₐ[Kbar K F] L) := by
  obtain ⟨e⟩ := nonempty_algEquiv_adjoin (C := Kbar K F) hF (IsScalarTower.toAlgHom K F (Ω F)) L
  exact ⟨(IntermediateField.equivOfEq geomB_eq).trans e⟩

end FractionField

section Field

variable {L : Type} [Field L] [Algebra (Kbar K F) L] {m : ℕ} [NeZero m]

variable (m) in
/-- A chosen `m`-th root in `Ω` of the element of `K̄ · F` corresponding to `a`. -/
def root (t : B₀ ≃ₐ[Kbar K F] L) (a : L) : Ω F :=
  Classical.epsilon fun α : Ω F ↦ α ^ m = ((t.symm a : B₀) : Ω F)

/-- `root m t a` is an `m`-th root of `a`. -/
theorem root_pow (t : B₀ ≃ₐ[Kbar K F] L) (a : L) :
    root m t a ^ m = ((t.symm a : B₀) : Ω F) :=
  Classical.epsilon_spec (IsAlgClosed.exists_pow_nat_eq _ (Nat.pos_of_ne_zero (NeZero.ne m)))

/-- The `m`-th power of `root m t a` lies in `K₀`. -/
theorem root_pow_mem (t : B₀ ≃ₐ[Kbar K F] L) (a : L) : root m t a ^ m ∈ K₀ := by
  rw [root_pow]
  exact mem_geomB_iff.mp (t.symm a).2

/-- The chosen root of a unit is nonzero. -/
theorem root_ne_zero (t : B₀ ≃ₐ[Kbar K F] L) (a : Lˣ) : root m t (a : L) ≠ 0 := by
  intro h
  have h' := root_pow (m := m) t (a : L)
  rw [h, zero_pow (NeZero.ne m)] at h'
  have h0 : t.symm (a : L) = 0 := Subtype.ext h'.symm
  rw [map_eq_zero_iff _ t.symm.injective] at h0
  exact a.ne_zero h0

private theorem kummerChar_root_eq (t : B₀ ≃ₐ[Kbar K F] L) (a : Lˣ) {β : Ω F}
    (hβm : β ^ m ∈ K₀) (hβ0 : β ≠ 0) (hβ : β ^ m = ((t.symm a : B₀) : Ω F)) :
    kummerChar (root_pow_mem t (a : L)) (root_ne_zero t a) = kummerChar hβm hβ0 :=
  kummerChar_eq_of_pow_eq hβm hβ0 _ _ (by rw [root_pow, hβ])

variable (m) in
/-- The Kummer map `Lˣ → Hom(Gal(Ω/K₀), μ_m(K̄))`, `a ↦ (σ ↦ σ(a^{1/m})/a^{1/m})`, for an
identification `t` of `K̄ · F` with `L`. -/
def kummerHom (t : B₀ ≃ₐ[Kbar K F] L) : Lˣ →* (Gal(Ω F / K₀) →* rootsOfUnity m (Kbar K F)) where
  toFun a := kummerChar (root_pow_mem t (a : L)) (root_ne_zero t a)
  map_one' := by
    rw [kummerChar_root_eq t 1 (β := 1) (by rw [one_pow]; exact one_mem _) one_ne_zero
      (by simp)]
    exact MonoidHom.ext fun σ ↦ coeRoot_injective (by simp)
  map_mul' a b := by
    have hm : (root m t (a : L) * root m t (b : L)) ^ m ∈ K₀ := by
      rw [mul_pow]
      exact mul_mem (root_pow_mem t _) (root_pow_mem t _)
    rw [kummerChar_root_eq t (a * b) hm (mul_ne_zero (root_ne_zero t a) (root_ne_zero t b))
      (by rw [mul_pow, root_pow, root_pow]; simp), kummerChar_mul]

/-- The value of the Kummer character of `a` at `σ` is `σ(a^{1/m})/a^{1/m}`. -/
theorem coeRoot_kummerHom (t : B₀ ≃ₐ[Kbar K F] L) (a : Lˣ) (σ : Gal(Ω F / K₀)) :
    coeRoot (kummerHom m t a σ) = σ (root m t (a : L)) / root m t (a : L) :=
  coeRoot_kummerChar _ _ σ

/-- The kernel of the Kummer map consists of the `m`-th powers. -/
theorem kummerHom_eq_one_iff [CharZero F] (t : B₀ ≃ₐ[Kbar K F] L) (a : Lˣ) :
    kummerHom m t a = 1 ↔ a ∈ (powMonoidHom m : Lˣ →* Lˣ).range := by
  constructor
  · intro h
    have hmem : root m t (a : L) ∈ K₀ := (kummerChar_eq_one_iff _ _).mp h
    let c : B₀ := ⟨root m t (a : L), mem_geomB_iff.mpr hmem⟩
    have hc0 : c ≠ 0 := fun h0 ↦ root_ne_zero t a (congrArg Subtype.val h0)
    refine ⟨Units.mk0 (t c) ((map_ne_zero t).mpr hc0), Units.ext ?_⟩
    have hcm : c ^ m = t.symm (a : L) := Subtype.ext (by simp [c, root_pow])
    rw [powMonoidHom_apply, Units.val_pow_eq_pow_val, Units.val_mk0, ← map_pow, hcm,
      t.apply_symm_apply]
  · rintro ⟨c, rfl⟩
    have hc : ((t.symm (c : L) : B₀) : Ω F) ∈ K₀ := mem_geomB_iff.mp (t.symm (c : L)).2
    have hc0 : ((t.symm (c : L) : B₀) : Ω F) ≠ 0 := by simp
    change kummerChar _ _ = 1
    rw [kummerChar_root_eq t _ (pow_mem hc m) hc0 (by simp)]
    exact (kummerChar_eq_one_iff _ _).mpr hc

/-- The Kummer characters have open kernel. -/
theorem isOpen_ker_kummerHom (t : B₀ ≃ₐ[Kbar K F] L) (a : Lˣ) :
    IsOpen ((kummerHom m t a).ker : Set Gal(Ω F / K₀)) :=
  isOpen_ker_kummerChar _ _

/-- Every character of `Gal(Ω/K₀)` into `μ_m(K̄)` with open kernel is a Kummer character. -/
theorem exists_kummerHom_eq [CharZero F] (t : B₀ ≃ₐ[Kbar K F] L)
    (ψ : Gal(Ω F / K₀) →* rootsOfUnity m (Kbar K F))
    (hψ : IsOpen (ψ.ker : Set Gal(Ω F / K₀))) : ∃ a : Lˣ, kummerHom m t a = ψ := by
  obtain ⟨β, hβm, hβ0, rfl⟩ := exists_kummerChar_eq ψ hψ
  let b : B₀ := ⟨β ^ m, mem_geomB_iff.mpr hβm⟩
  have hb0 : b ≠ 0 := fun h ↦ pow_ne_zero m hβ0 (congrArg Subtype.val h)
  exact ⟨Units.mk0 (t b) ((map_ne_zero t).mpr hb0),
    kummerChar_root_eq t _ hβm hβ0 (by simp [b])⟩

/-- **The Kummer character is unramified exactly when `m` divides the divisor.** The Kummer
character of `a` is trivial on the inertia kernel exactly when `m` divides the order of `a` at
every place of `K̄ · F ≅ L`. -/
theorem ker_toDelta_le_iff [CharZero K] (hF : IsCurveFunctionField K F)
    (t : B₀ ≃ₐ[Kbar K F] L) (a : Lˣ) :
    (toDelta K F).ker ≤ (kummerHom m t a).ker ↔
      ∀ P : Place (Kbar K F) B₀, (m : ℤ) ∣ P.ord (t.symm (a : L)) := by
  have hB := isCurve_geomB hF
  have hroot := root_pow (m := m) t (a : L)
  have hα := root_pow_mem (m := m) t (a : L)
  have hα0 := root_ne_zero (m := m) t a
  have hb0 : t.symm (a : L) ≠ 0 := by simp
  constructor
  · intro h
    have hfix (τ : Gal(Ω F / F)) (hτ : τ ∈ inertiaKernel K F) :
        τ (root m t (a : L)) = root m t (a : L) := by
      have hr : res K F τ = 1 := MonoidHom.mem_ker.mp (inertiaKernel_le_ker_res hτ)
      have hσ : ofRes K F τ hr ∈ (toDelta K F).ker := by
        rw [mem_ker_toDelta, restrictScalars_ofRes]
        exact hτ
      have h1 := congrArg coeRoot (MonoidHom.mem_ker.mp (h hσ))
      rw [coeRoot_kummerHom, coeRoot_one] at h1
      exact (div_eq_one_iff_eq hα0).mp h1
    exact dvd_of_inertia_fixes hF hB (Units.mk0 _ hb0) hroot hfix
  · intro h σ hσ
    rw [mem_ker_toDelta] at hσ
    have hfix : ∀ τ ∈ inertiaKernel K F, τ (root m t (a : L)) = root m t (a : L) := by
      refine fixes_of_inertiaSet fun τ hτ ↦ ?_
      obtain ⟨W, P₀, hW, ρ, hρ, rfl⟩ := hτ
      obtain ⟨c, hc, hc0, hu⟩ := exists_unit_of_dvd hB hb0 h hW
      exact inertia_apply_root hα hα0 hc hc0 hW (by rw [hroot]; exact hu) ρ hρ
    rw [MonoidHom.mem_ker]
    apply coeRoot_injective
    rw [coeRoot_kummerHom, coeRoot_one]
    exact (div_eq_one_iff_eq hα0).mpr (hfix _ hσ)

omit [NeZero m] in
/-- `m` divides the orders of `a` at all places of `L` exactly when it divides the orders of the
corresponding element at all places of `K̄ · F`. -/
theorem forall_dvd_ord_iff (t : B₀ ≃ₐ[Kbar K F] L) (a : L) :
    (∀ R : TauCeti.Place (Kbar K F) L, (m : ℤ) ∣ R.ord a) ↔
      ∀ P : Place (Kbar K F) B₀, (m : ℤ) ∣ P.ord (t.symm a) := by
  refine (Place.tauCetiEquiv t).forall_congr_right.symm.trans (forall_congr' fun P ↦ ?_)
  have h := Place.ord_tauCetiEquiv t P (t.symm a)
  rw [t.apply_symm_apply] at h
  rw [h]

end Field

/-- **Kummer theory for the unramified cyclic covers of the geometric curve.** If `S ≤ Lˣ`
consists of the units whose orders are divisible by `m` at every place, the continuous
characters `Δ_X → μ_m(K̄)` are as many as the elements of `S / (Lˣ)^m`. -/
theorem card_chars_eq_card_quotient [CharZero K] (hF : IsCurveFunctionField K F) (m : ℕ)
    (hm : 0 < m) (L : Type) [Field L] [Algebra (Kbar K F) L] [Algebra (Kbar K F ⊗[K] F) L]
    [IsScalarTower (Kbar K F) (Kbar K F ⊗[K] F) L] [IsFractionRing (Kbar K F ⊗[K] F) L]
    (S : Subgroup Lˣ)
    (hS : ∀ a : Lˣ, a ∈ S ↔ ∀ R : TauCeti.Place (Kbar K F) L, (m : ℤ) ∣ R.ord (a : L)) :
    Nat.card {χ : (pi1Res K F).ker →* rootsOfUnity m (Kbar K F) //
        IsOpen (χ.ker : Set (pi1Res K F).ker)} =
      Nat.card (S ⧸ (powMonoidHom m : Lˣ →* Lˣ).range.subgroupOf S) := by
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  have : NeZero m := ⟨hm.ne'⟩
  obtain ⟨t⟩ := exists_algEquiv hF L
  have hS' (a : Lˣ) : a ∈ S ↔ (toDelta K F).ker ≤ (kummerHom m t a).ker := by
    rw [hS, ker_toDelta_le_iff hF t, forall_dvd_ord_iff t]
  let κ : S →* (Gal(Ω F / K₀) →* rootsOfUnity m (Kbar K F)) := (kummerHom m t).comp S.subtype
  have hker : (powMonoidHom m : Lˣ →* Lˣ).range.subgroupOf S = κ.ker := by
    ext a
    rw [Subgroup.mem_subgroupOf, MonoidHom.mem_ker]
    exact (kummerHom_eq_one_iff t a).symm
  have hrange (ψ : Gal(Ω F / K₀) →* rootsOfUnity m (Kbar K F)) :
      ((toDelta K F).ker ≤ ψ.ker ∧ IsOpen (ψ.ker : Set Gal(Ω F / K₀))) ↔ ψ ∈ κ.range := by
    constructor
    · rintro ⟨h1, h2⟩
      obtain ⟨a, rfl⟩ := exists_kummerHom_eq t ψ h2
      exact ⟨⟨a, (hS' a).mpr h1⟩, rfl⟩
    · rintro ⟨a, rfl⟩
      exact ⟨(hS' a).mp a.2, isOpen_ker_kummerHom t a⟩
  rw [card_chars_eq]
  exact (Nat.card_congr (Equiv.subtypeEquivRight hrange)).trans
    (Nat.card_congr ((QuotientGroup.quotientMulEquivOfEq hker).trans
      (QuotientGroup.quotientKerEquivRange κ)).toEquiv).symm

end SectionConjecture.Standard.KummerCharacters
