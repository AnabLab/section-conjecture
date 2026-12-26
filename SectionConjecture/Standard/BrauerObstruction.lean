import SectionConjecture.Foundations.CurveJacobian
import SectionConjecture.Standard.InvariantDivisorDescent
import SectionConjecture.Standard.KummerLocalization
import SectionConjecture.Standard.UnitCocycle
import SectionConjecture.Standard.WeilPairing

/-!
# The Brauer obstruction of a Galois invariant divisor class

Let `X` be a smooth projective curve over `k` with function field `F`, `K̄` an algebraic closure of
`k`, and `L = Frac(K̄ ⊗_k F)` the function field of `X_{K̄}`, on which `σ ∈ Gal(K̄/k)` acts as
`σ ⊗ 1`. Let `D` be a divisor on `X_{K̄}` whose class is invariant, and write
`σ D - D = div g_σ`, with `g_σ` locally constant in `σ`. Then `g_σ · σ g_τ = c(σ, τ) g_{στ}` for a
two-cocycle `c` with values in `K̄ˣ` (`IsObstruction`), whose class in `Br(k)` is the obstruction to
representing the class of `D` by a divisor on `X`.

* `exists_isObstruction`, `IsObstruction.mem_unitCocycles`: the cocycle exists and is a cocycle.
* `IsObstruction.exists_invariant`: if `c` is a coboundary, then `D + div f` is Galois invariant for
  some `f`, by Hilbert's Theorem 90.
-/

noncomputable section

namespace SectionConjecture.Standard

open TauCeti.AlgebraicGeometry AbelKummer ConstantExtension
open scoped TensorProduct Topology

/-! ### Locally constant actions -/

section LocallyConstant

variable {G X Y : Type*} [TopologicalSpace G]

/-- If `σ ↦ A σ x` is locally constant for every `x`, then `(σ, τ) ↦ A σ (u τ)` is locally constant
for every locally constant `u`. -/
theorem isLocallyConstant_apply_snd {A : G → X → Y} (hA : ∀ x, IsLocallyConstant (A · x))
    {u : G → X} (hu : IsLocallyConstant u) :
    IsLocallyConstant fun p : G × G ↦ A p.1 (u p.2) := by
  refine (IsLocallyConstant.iff_eventually_eq _).mpr fun p ↦ ?_
  have h1 := (IsLocallyConstant.iff_eventually_eq _).mp (hA (u p.2)) p.1
  have h2 := (IsLocallyConstant.iff_eventually_eq _).mp hu p.2
  filter_upwards [(continuous_fst.tendsto p).eventually h1,
    (continuous_snd.tendsto p).eventually h2] with q hq1 hq2
  rw [hq2, hq1]

/-- If `σ ↦ A σ x` is locally constant for every `x`, then `σ ↦ A σ (u σ)` is locally constant for
every locally constant `u`. -/
theorem isLocallyConstant_apply_self {A : G → X → Y} (hA : ∀ x, IsLocallyConstant (A · x))
    {u : G → X} (hu : IsLocallyConstant u) : IsLocallyConstant fun σ ↦ A σ (u σ) :=
  (isLocallyConstant_apply_snd hA hu).comp_continuous (continuous_id.prodMk continuous_id)

end LocallyConstant

variable {k F Kb L : Type} [Field k] [Field F] [Algebra k F] [Field Kb] [Algebra k Kb]
  [Field L] [Algebra Kb L] [Algebra (Kb ⊗[k] F) L] [IsScalarTower Kb (Kb ⊗[k] F) L]
  [IsFractionRing (Kb ⊗[k] F) L]

/-! ### The action of `Gal(K̄/k)` on functions and divisors -/

section Action

variable (F)

/-- `σ ∈ Gal(K̄/k)` on the divisors of `X_{K̄}`. -/
def divAct (σ : Gal(Kb/k)) : TauCeti.Divisor Kb L ≃+ TauCeti.Divisor Kb L :=
  transport σ.toRingEquiv (extendConstants (E := F) (L := L) σ) (extendConstants_algebraMap_const σ)

/-- `σ ∈ Gal(K̄/k)` on the nonzero functions of `X_{K̄}`. -/
def funAct (σ : Gal(Kb/k)) : Lˣ →* Lˣ :=
  Units.map (extendConstants (E := F) (L := L) σ : L →* L)

/-- The nonzero constants on `X_{K̄}`. -/
def constL : Kbˣ →* Lˣ := Units.map (algebraMap Kb L : Kb →* L)

theorem constL_injective : Function.Injective (constL (Kb := Kb) (L := L)) :=
  Units.map_injective (algebraMap Kb L).injective

theorem divAct_mul (σ τ : Gal(Kb/k)) (D : TauCeti.Divisor Kb L) :
    divAct F (σ * τ) D = divAct F σ (divAct F τ D) :=
  transport_extendConstants_mul σ τ D

omit [Algebra Kb L] [IsScalarTower Kb (Kb ⊗[k] F) L] in
theorem funAct_mul (σ τ : Gal(Kb/k)) (f : Lˣ) :
    funAct F (σ * τ) f = funAct F σ (funAct F τ f) :=
  Units.ext (extendConstants_mul σ τ (f : L))

theorem funAct_constL (σ : Gal(Kb/k)) (u : Kbˣ) :
    funAct F σ (constL (L := L) u) = constL (unitsAct σ u) :=
  Units.ext (extendConstants_algebraMap_const σ (u : Kb))

theorem divAct_principal (hL : TauCeti.IsFunctionField Kb L) (σ : Gal(Kb/k)) (f : Lˣ) :
    divAct F σ (TauCeti.Divisor.principal hL f) = TauCeti.Divisor.principal hL (funAct F σ f) :=
  transport_principal _ _ _ hL f

theorem degree_divAct (σ : Gal(Kb/k)) (D : TauCeti.Divisor Kb L) :
    TauCeti.Divisor.degree (divAct F σ D) = TauCeti.Divisor.degree D :=
  degree_transport _ _ _ D

theorem eval_divAct_funAct [IsAlgClosed Kb] (hL : TauCeti.IsFunctionField Kb L) (σ : Gal(Kb/k))
    (D : TauCeti.Divisor Kb L) (f : Lˣ) :
    TauCeti.Divisor.eval (divAct F σ D) (funAct F σ f) =
      unitsAct σ (TauCeti.Divisor.eval D f) :=
  eval_transport _ _ _ (WeilPairing.degree_place hL) D f

variable [IsAlgClosure k Kb]

omit [Algebra Kb L] [IsScalarTower Kb (Kb ⊗[k] F) L] in
/-- A function on `X_{K̄}` is fixed by an open subgroup of `Gal(K̄/k)`. -/
theorem isLocallyConstant_funAct (f : Lˣ) :
    IsLocallyConstant fun σ : Gal(Kb/k) ↦ funAct F σ f := by
  have h1 (z : Kb ⊗[k] F) : IsLocallyConstant fun σ : Gal(Kb/k) ↦
      Algebra.TensorProduct.congr σ (AlgEquiv.refl : F ≃ₐ[k] F) z := by
    induction z using TensorProduct.inductionOn with
    | tmul a x =>
      simp only [congr_refl_tmul]
      exact ((IsLocallyConstant.iff_eventually_eq _).mpr fun τ ↦
        eventually_apply_eq_gal Kb τ a).comp (· ⊗ₜ[k] x)
    | add z w hz hw =>
      simp only [map_add]
      exact hz.add hw
  have h2 (z : Kb ⊗[k] F) : IsLocallyConstant fun σ : Gal(Kb/k) ↦
      extendConstants (E := F) (L := L) σ (algebraMap (Kb ⊗[k] F) L z) := by
    simp only [extendConstants_algebraMap]
    exact (h1 z).comp _
  obtain ⟨a, b, -, hab⟩ := IsFractionRing.div_surjective (A := Kb ⊗[k] F) (f : L)
  refine IsLocallyConstant.desc _ (fun u : Lˣ ↦ (u : L)) ?_ Units.val_injective
  have h3 : ((fun u : Lˣ ↦ (u : L)) ∘ fun σ : Gal(Kb/k) ↦ funAct F σ f) = fun σ ↦
      extendConstants (E := F) (L := L) σ (algebraMap (Kb ⊗[k] F) L a) /
        extendConstants (E := F) (L := L) σ (algebraMap (Kb ⊗[k] F) L b) := by
    funext σ
    rw [← map_div₀, hab]
    rfl
  rw [h3]
  exact (h2 a).div (h2 b)

/-- A divisor on `X_{K̄}` is fixed by an open subgroup of `Gal(K̄/k)`. -/
theorem isLocallyConstant_divAct [CharZero k] (hF : IsCurveFunctionField k F)
    (hL : TauCeti.IsFunctionField Kb L) (D : TauCeti.Divisor Kb L) :
    IsLocallyConstant fun σ : Gal(Kb/k) ↦ divAct F σ D := by
  have : IsAlgClosed Kb := IsAlgClosure.isAlgClosed k
  have : Algebra.IsAlgebraic k Kb := IsAlgClosure.isAlgebraic
  obtain ⟨E, hE, hED⟩ := exists_finiteDimensional_transport_eq hF.model hF.toModel hF.flat_toModel
    hF.mono_toModel hL D
  refine (IsLocallyConstant.iff_eventually_eq _).mpr fun τ ↦ ?_
  have h1 : ∀ᶠ σ : Gal(Kb/k) in 𝓝 τ, τ⁻¹ * σ ∈ E.fixingSubgroup := by
    have hc : Filter.Tendsto (fun σ : Gal(Kb/k) ↦ τ⁻¹ * σ) (𝓝 τ) (𝓝 1) := by
      have := (continuous_const_mul τ⁻¹).tendsto τ
      rwa [inv_mul_cancel] at this
    exact hc.eventually ((IntermediateField.fixingSubgroup_isOpen E).mem_nhds (one_mem _))
  filter_upwards [h1] with σ hσ
  have h2 : divAct F (τ⁻¹ * σ) D = D := hED _ hσ
  calc divAct F σ D = divAct F (τ * (τ⁻¹ * σ)) D := by rw [mul_inv_cancel_left]
    _ = divAct F τ D := by rw [divAct_mul, h2]

end Action

/-! ### The obstruction -/

section Obstruction

variable (F) in
/-- `D` has an invariant class, with `σ D - D = div g_σ` for a locally constant `g`, and `c` is the
two-cocycle `g_σ · σ g_τ / g_{στ}` with values in the constants. -/
structure IsObstruction (hL : TauCeti.IsFunctionField Kb L) (D : TauCeti.Divisor Kb L)
    (g : Gal(Kb/k) → Lˣ) (c : Gal(Kb/k) × Gal(Kb/k) → Kbˣ) : Prop where
  isLocallyConstant : IsLocallyConstant g
  principal_eq (σ : Gal(Kb/k)) : TauCeti.Divisor.principal hL (g σ) = divAct F σ D - D
  mul_eq (σ τ : Gal(Kb/k)) : g σ * funAct F σ (g τ) = constL (c (σ, τ)) * g (σ * τ)

variable {hL : TauCeti.IsFunctionField Kb L}

/-- Two functions with the same divisor differ by a constant. -/
theorem exists_constL_mul_eq [IsAlgClosed Kb] {f h : Lˣ}
    (hfh : TauCeti.Divisor.principal hL f = TauCeti.Divisor.principal hL h) :
    ∃ c : Kbˣ, f = constL c * h := by
  obtain ⟨c, hc⟩ :=
    TauCeti.Divisor.exists_units_algebraMap_mul_of_principal_eq_of_isAlgClosed hL hfh
  exact ⟨c, Units.ext hc⟩

theorem principal_constL (c : Kbˣ) : TauCeti.Divisor.principal hL (constL c) = 0 :=
  TauCeti.Divisor.principal_eq_zero_of_isAlgebraic hL (isAlgebraic_algebraMap (c : Kb))

/-- An invariant divisor class has an obstruction cocycle. -/
theorem exists_isObstruction [IsAlgClosure k Kb] [CharZero k] (hF : IsCurveFunctionField k F)
    (hL : TauCeti.IsFunctionField Kb L) {D : TauCeti.Divisor Kb L}
    (hD : ∀ σ : Gal(Kb/k), ∃ f : Lˣ, TauCeti.Divisor.principal hL f = divAct F σ D - D) :
    ∃ (g : Gal(Kb/k) → Lˣ) (c : Gal(Kb/k) × Gal(Kb/k) → Kbˣ), IsObstruction F hL D g c := by
  classical
  have : IsAlgClosed Kb := IsAlgClosure.isAlgClosed k
  let G : TauCeti.Divisor Kb L → Lˣ := fun D' ↦
    if h : ∃ f : Lˣ, TauCeti.Divisor.principal hL f = D' - D then h.choose else 1
  have hG (σ : Gal(Kb/k)) :
      TauCeti.Divisor.principal hL (G (divAct F σ D)) = divAct F σ D - D := by
    simp only [G, dite_eq_left (hD σ)]
    exact (hD σ).choose_spec
  have hc (p : Gal(Kb/k) × Gal(Kb/k)) : ∃ c : Kbˣ,
      G (divAct F p.1 D) * funAct F p.1 (G (divAct F p.2 D)) =
        constL c * G (divAct F (p.1 * p.2) D) := by
    refine exists_constL_mul_eq (hL := hL) ?_
    rw [TauCeti.Divisor.principal_mul, ← divAct_principal F hL, hG, hG, hG, map_sub, divAct_mul]
    abel
  choose c hc using hc
  exact ⟨fun σ ↦ G (divAct F σ D), c, (isLocallyConstant_divAct F hF hL D).comp G, hG,
    fun σ τ ↦ hc (σ, τ)⟩

namespace IsObstruction

variable {D D' : TauCeti.Divisor Kb L} {g g' : Gal(Kb/k) → Lˣ}
  {c c' : Gal(Kb/k) × Gal(Kb/k) → Kbˣ}

/-- The obstruction is a locally constant two-cocycle. -/
theorem mem_unitCocycles [IsAlgClosure k Kb] (h : IsObstruction F hL D g c) :
    c ∈ unitCocycles k Kb := by
  constructor
  · refine IsLocallyConstant.desc c (constL (L := L)) ?_ constL_injective
    have h1 : (constL (L := L) ∘ c) =
        fun p : Gal(Kb/k) × Gal(Kb/k) ↦ g p.1 * funAct F p.1 (g p.2) / g (p.1 * p.2) := by
      funext p
      exact eq_div_of_mul_eq' (h.mul_eq p.1 p.2).symm
    rw [h1]
    exact ((h.isLocallyConstant.comp_continuous continuous_fst).mul
      (isLocallyConstant_apply_snd (fun f ↦ isLocallyConstant_funAct F f) h.isLocallyConstant)).div
        (h.isLocallyConstant.comp_continuous continuous_mul)
  · intro σ τ ρ
    apply constL_injective (L := L)
    have h1 : g σ * funAct F σ (g τ * funAct F τ (g ρ)) =
        constL (unitsAct σ (c (τ, ρ)) * c (σ, τ * ρ)) * g (σ * τ * ρ) := by
      rw [h.mul_eq, map_mul, funAct_constL, mul_left_comm, h.mul_eq, map_mul, mul_assoc, mul_assoc]
    have h2 : g σ * funAct F σ (g τ * funAct F τ (g ρ)) =
        constL (c (σ * τ, ρ) * c (σ, τ)) * g (σ * τ * ρ) := by
      rw [map_mul, ← funAct_mul, ← mul_assoc, h.mul_eq, mul_assoc, h.mul_eq, map_mul, mul_left_comm,
        mul_assoc, mul_assoc]
    exact mul_right_cancel (h1.symm.trans h2)

/-- Obstructions are additive. -/
theorem add (h : IsObstruction F hL D g c) (h' : IsObstruction F hL D' g' c') :
    IsObstruction F hL (D + D') (g * g') (c * c') where
  isLocallyConstant := h.isLocallyConstant.mul h'.isLocallyConstant
  principal_eq σ := by
    rw [Pi.mul_apply, TauCeti.Divisor.principal_mul, h.principal_eq, h'.principal_eq, map_add]
    abel
  mul_eq σ τ := by
    simp only [Pi.mul_apply, map_mul]
    rw [mul_mul_mul_comm, h.mul_eq, h'.mul_eq, mul_mul_mul_comm]

/-- The class of the obstruction depends only on the divisor. -/
theorem isUnitCoboundary_div [IsAlgClosure k Kb] (h : IsObstruction F hL D g c)
    (h' : IsObstruction F hL D g' c') : IsUnitCoboundary (c / c') := by
  have : IsAlgClosed Kb := IsAlgClosure.isAlgClosed k
  choose b hb using fun σ ↦ exists_constL_mul_eq (hL := hL)
    ((h.principal_eq σ).trans (h'.principal_eq σ).symm)
  refine ⟨b, ?_, fun σ τ ↦ ?_⟩
  · refine IsLocallyConstant.desc b (constL (L := L)) ?_ constL_injective
    rw [show (constL (L := L) ∘ b) = g / g' from funext fun σ ↦ eq_div_of_mul_eq' (hb σ).symm]
    exact h.isLocallyConstant.div h'.isLocallyConstant
  · apply constL_injective (L := L)
    have h1 := h.mul_eq σ τ
    have h2 := h'.mul_eq σ τ
    rw [hb, hb τ, hb (σ * τ), map_mul, funAct_constL, mul_mul_mul_comm, h2, ← mul_assoc,
      ← mul_assoc] at h1
    have h3 := mul_right_cancel h1
    rw [Pi.div_apply, map_mul, map_mul, map_div, div_mul_eq_mul_div, div_eq_iff_eq_mul, ← h3,
      mul_comm (constL (b σ))]

/-- **Descent.** If the obstruction of the class of `D` is a coboundary, then the class contains a
Galois invariant divisor. -/
theorem exists_invariant [IsAlgClosure k Kb] [CharZero k] (h : IsObstruction F hL D g c)
    (hc : IsUnitCoboundary c) :
    ∃ f : Lˣ, ∀ σ : Gal(Kb/k), divAct F σ (D + TauCeti.Divisor.principal hL f) =
      D + TauCeti.Divisor.principal hL f := by
  obtain ⟨b, hb, hbc⟩ := hc
  let g' : Gal(Kb/k) → Lˣ := fun σ ↦ g σ / constL (b σ)
  have hg'loc : IsLocallyConstant g' := h.isLocallyConstant.div (hb.comp constL)
  have hcoc (σ τ : Gal(Kb/k)) : g' (σ * τ) = g' σ * funAct F σ (g' τ) := by
    simp only [g']
    rw [map_div, funAct_constL, div_mul_div_comm, h.mul_eq, ← map_mul, mul_comm (b σ), ← hbc,
      map_mul, mul_div_mul_left_eq_div]
  have hg1 : g' 1 = 1 := by
    have h1 := hcoc 1 1
    have h2 : funAct F (1 : Gal(Kb/k)) (g' 1) = g' 1 := by
      have h3 := funAct_mul F (1 : Gal(Kb/k)) 1 (g' 1)
      rw [mul_one] at h3
      exact ((Units.map_injective (extendConstants (E := F) (L := L) (1 : Gal(Kb/k))).injective)
        h3).symm
    rwa [mul_one, h2, left_eq_mul] at h1
  obtain ⟨E, hE, hEg⟩ := (krullTopology_mem_nhds_one_iff ..).mp
    ((IsLocallyConstant.iff_eventually_eq _).mp hg'loc 1)
  have hH (σ : Gal(Kb/k)) (hσ : ∀ z : L, (∀ h ∈ E.fixingSubgroup,
      extendConstants (E := F) (L := L) h z = z) → extendConstants (E := F) (L := L) σ z = z) :
      σ ∈ E.fixingSubgroup := by
    rw [IntermediateField.mem_fixingSubgroup_iff]
    intro x hx
    apply (algebraMap Kb L).injective
    rw [← extendConstants_algebraMap_const (E := F) (L := L)]
    exact hσ _ fun h hh ↦ by
      rw [extendConstants_algebraMap_const, (E.mem_fixingSubgroup_iff h).mp hh x hx]
  have := finite_quotient_fixingSubgroup E
  obtain ⟨β, hβ⟩ := exists_mul_map_eq_of_cocycle (fun σ ↦ extendConstants (E := F) (L := L) σ)
    (fun σ τ x ↦ extendConstants_mul σ τ x) E.fixingSubgroup hH g' hcoc
    fun σ hσ ↦ (hEg hσ : g' σ = g' 1).trans hg1
  refine ⟨β, fun σ ↦ ?_⟩
  have h1 : funAct F σ β = (g' σ)⁻¹ * β := by
    rw [eq_inv_mul_iff_mul_eq]
    exact hβ σ
  have h2 : TauCeti.Divisor.principal hL (g' σ) = divAct F σ D - D := by
    rw [← h.principal_eq, show g' σ = g σ * constL (b σ)⁻¹ by rw [map_inv, ← div_eq_mul_inv],
      TauCeti.Divisor.principal_mul, principal_constL, add_zero]
  rw [map_add, divAct_principal F hL, h1, TauCeti.Divisor.principal_mul,
    TauCeti.Divisor.principal_inv, h2]
  abel

end IsObstruction

end Obstruction

end SectionConjecture.Standard
