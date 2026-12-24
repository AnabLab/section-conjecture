import Mathlib.RingTheory.AdicCompletion.Noetherian
import SectionConjecture.PartI.SplitRankStatement
import SectionConjecture.PartI.MetroClassesLocal
import TauCeti.Topology.Algebra.Group.Profinite.CompletedGroupAlgebra.Map

/-!
# Coordinates on `Γ = T ⋊ G` (steps B–D of L3, the proof of Theorem 5.1)

Proposition 4.4 is proved in coordinates (`PartI.SplitRank.splitRank`): a closed group of affine
matrices over `ℤ_p`, a measure on it, the levels `(ℤ/p^n)^ι` and the maps `rho`, `push`, `down`.
This file identifies `Γ = Gamma ρ`, its measures `Λ = ℤ_p[[Γ]]`, its levels and these maps with
the coordinate ones, given an additive identification `c : T ≃ ℤ_p^ι` of `T = Δ^ab` (draft §5,
splitglobal.tex l.493–510, where Proposition 4.4 is applied to `Γ`). See #1024 for the plan.

**B: the linear action.** `map_padicInt_smul`: an additive map into a finite `ℤ_p`-module is
`ℤ_p`-linear (Krull). So `σ ∈ G ≤ Aut T` acts on `ℤ_p^ι` by a matrix `A_σ` (`coordMatrix`).

**C: the affine model.**
* `coordHom : Γ → GL(ι ⊕ 1)`, `(t, σ) ↦ [[A_σ, c t], [0, 1]]`, is injective, and its image is a
  group of affine matrices with linear part the image of `G` (`isAffineGroup_coord`).
* If every `p^n T` is open, `c` and `σ ↦ A_σ` are continuous (`continuous_coord`,
  `continuous_coordMatrix`, the congruence topology), hence so is `coordHom`. If moreover `Γ` is
  compact, `coordEquiv : Γ ≃* Γ_coord` is a homeomorphism and the linear part is closed
  (`continuous_coordEquiv_symm`, `isClosed_coordMatrix_range`).
* `measureMap : Λ → ℤ_p[[Γ_coord]]` has the left inverse `measureMapInv`. Such a map keeps
  primitive measures primitive (`map_primitivePart_ne_zero`, `primitivePart_map_primitivePart`),
  which is how `ord_p μ` passes to coordinates.

**D: the levels.**
* `quotEquiv`: `Γ/(M ⋊ G) ≅ X` for a surjection `κ : T → X` with fibres the cosets of `M`.
* `levelEquiv : Γ/gammaLevel ρ (p^n) ≅ (ℤ/p^n)^ι`, on which `Γ` acts by `affine`
  (`levelEquiv_smul`), and `splitEquiv : Γ/localLevel ≅ SplitLevel` for `L` the span of the first
  `1 + k` coordinates, with `T_n → T_{b,n}` equal to `project` (`splitEquiv_quotientMapOfLE`).
* `funFinsupp`: functions on a level as finitely supported functions on its coordinates. Under it
  `gammaPush` is `mapDomain` (`funFinsupp_gammaPush`, `funFinsupp_down`) and the action `lamAct`
  of `Λ` is `rho` of the transported measure (`funFinsupp_lamAct`).
-/

noncomputable section

namespace SectionConjecture.PartI.GammaCoordinates

open TauCeti Matrix Topology Filter

open scoped Semidirect Pointwise

section Linear

variable {p : ℕ} [Fact p.Prime]

/-- **Additive maps into finite `ℤ_p`-modules are `ℤ_p`-linear.** The difference
`φ(a x) - a φ(x)` lies in `p^n N` for every `n`, since `a` is congruent to an integer modulo
`p^n`, and `N` is `p`-adically separated (Krull). -/
theorem map_padicInt_smul {M N : Type*} [AddCommGroup M] [Module ℤ_[p] M] [AddCommGroup N]
    [Module ℤ_[p] N] [Module.Finite ℤ_[p] N] (φ : M →+ N) (a : ℤ_[p]) (x : M) :
    φ (a • x) = a • φ x := by
  have hnat (m : ℕ) (y : M) : φ ((m : ℤ_[p]) • y) = (m : ℤ_[p]) • φ y := by
    rw [Nat.cast_smul_eq_nsmul, map_nsmul, Nat.cast_smul_eq_nsmul]
  rw [← sub_eq_zero]
  refine IsHausdorff.haus (inferInstance : IsHausdorff (IsLocalRing.maximalIdeal ℤ_[p]) N) _
    fun n ↦ ?_
  rw [SModEq.zero]
  obtain ⟨d, hd⟩ := Ideal.mem_span_singleton'.mp (PadicInt.appr_spec n a)
  have ha : a = ((a.appr n : ℕ) : ℤ_[p]) + ((p ^ n : ℕ) : ℤ_[p]) * d := by
    push_cast
    rw [mul_comm, hd]
    ring
  have key : φ (a • x) - a • φ x = (p : ℤ_[p]) ^ n • (φ (d • x) - d • φ x) := by
    conv_lhs => rw [ha]
    rw [add_smul, add_smul, map_add, hnat, mul_smul, hnat, mul_smul, smul_sub]
    push_cast
    abel
  rw [key]
  refine Submodule.smul_mem_smul (Ideal.pow_mem_pow ?_ n) Submodule.mem_top
  rw [PadicInt.maximalIdeal_eq_span_p]
  exact Ideal.mem_span_singleton_self _

/-- A map into `ℤ_p` is continuous if near every point it is constant modulo every `p^n`. -/
theorem continuous_of_eventually_mem_span_pow {X : Type*} [TopologicalSpace X] (f : X → ℤ_[p])
    (h : ∀ x (n : ℕ), ∀ᶠ y in 𝓝 x, f y - f x ∈ Ideal.span {(p : ℤ_[p]) ^ n}) :
    Continuous f := by
  refine continuous_iff_continuousAt.mpr fun x ↦ Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
  have hp : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hε (inv_lt_one_of_one_lt₀ hp)
  filter_upwards [h x n] with y hy
  rw [dist_eq_norm]
  refine ((PadicInt.norm_le_pow_iff_mem_span_pow _ n).mpr hy).trans_lt ?_
  rwa [_root_.zpow_neg, zpow_natCast, ← inv_pow]

end Linear

section Coordinates

variable {D : Type} [Group D] [TopologicalSpace D] [IsTopologicalGroup D]
  {G : Type} [Group G] {ρ : G →* ContinuousOut D}
  {p : ℕ} [Fact p.Prime] {ι : Type}
  (c : Additive (TopologicalAbelianization D) ≃+ (ι → ℤ_[p]))

/-- The automorphism `c σ c⁻¹` of `ℤ_p^ι`, for `σ` in the image `G ≤ Aut T`. -/
def coordAddAut (σ : tateImage ρ) : (ι → ℤ_[p]) ≃+ (ι → ℤ_[p]) :=
  (c.symm.trans (MulEquiv.toAdditive (tateImageAction ρ σ))).trans c

theorem coordAddAut_coord (σ : tateImage ρ) (t : TopologicalAbelianization D) :
    coordAddAut c σ (c (Additive.ofMul t)) = c (Additive.ofMul (tateImageAction ρ σ t)) := by
  simp [coordAddAut]

theorem coordAddAut_mul (σ τ : tateImage ρ) (v : ι → ℤ_[p]) :
    coordAddAut c (σ * τ) v = coordAddAut c σ (coordAddAut c τ v) := by
  simp [coordAddAut, map_mul, MulAut.mul_apply]

theorem coordAddAut_one (v : ι → ℤ_[p]) : coordAddAut c (1 : tateImage ρ) v = v := by
  simp [coordAddAut]

variable [Fintype ι] [DecidableEq ι]

/-- `G` acts on `ℤ_p^ι` by linear automorphisms. -/
def coordLin : tateImage ρ →* ((ι → ℤ_[p]) ≃ₗ[ℤ_[p]] (ι → ℤ_[p])) where
  toFun σ := (coordAddAut c σ).toLinearEquiv (map_padicInt_smul (coordAddAut c σ).toAddMonoidHom)
  map_one' := LinearEquiv.ext fun v ↦ coordAddAut_one c v
  map_mul' σ τ := LinearEquiv.ext fun v ↦ coordAddAut_mul c σ τ v

omit [DecidableEq ι] in
theorem coordLin_apply (σ : tateImage ρ) (v : ι → ℤ_[p]) :
    coordLin c σ v = coordAddAut c σ v :=
  rfl

/-- **The matrix `A_σ` of `σ ∈ G` in the coordinates `c`.** -/
def coordMatrix : tateImage ρ →* (Matrix ι ι ℤ_[p])ˣ :=
  (LinearMap.toMatrixAlgEquiv'.toMonoidHom.comp
    (LinearEquiv.automorphismGroup.toLinearMapMonoidHom.comp (coordLin c))).toHomUnits

theorem coordMatrix_mulVec (σ : tateImage ρ) (v : ι → ℤ_[p]) :
    (coordMatrix c σ : Matrix ι ι ℤ_[p]) *ᵥ v = coordAddAut c σ v := by
  change LinearMap.toMatrixAlgEquiv' ((coordLin c σ : (ι → ℤ_[p]) →ₗ[ℤ_[p]] (ι → ℤ_[p]))) *ᵥ v = _
  rw [← Matrix.toLinAlgEquiv'_apply, Matrix.toLinAlgEquiv'_toMatrixAlgEquiv']
  rfl

/-- The affine matrix `[[A_σ, c t], [0, 1]]` of `(t, σ) ∈ Γ`. -/
def coordMatrixHom : Gamma ρ →* Matrix (ι ⊕ Unit) (ι ⊕ Unit) ℤ_[p] where
  toFun γ := fromBlocks (coordMatrix c γ.right : Matrix ι ι ℤ_[p])
    (replicateCol Unit (c (Additive.ofMul γ.left))) 0 1
  map_one' := by
    simp only [SemidirectProduct.one_right, map_one, Units.val_one, SemidirectProduct.one_left,
      ofMul_one, map_zero]
    rw [← fromBlocks_one]
    congr
  map_mul' γ δ := by
    simp only [SemidirectProduct.mul_right, SemidirectProduct.mul_left, map_mul, Units.val_mul,
      fromBlocks_multiply, Matrix.mul_zero, Matrix.mul_one, Matrix.zero_mul,
      add_zero, zero_add, ofMul_mul, map_add]
    congr 1
    rw [← replicateCol_mulVec, coordMatrix_mulVec, coordAddAut_coord, add_comm]
    rfl

/-- **The coordinate map** `Γ → GL(ι ⊕ 1)`, `(t, σ) ↦ [[A_σ, c t], [0, 1]]`. -/
def coordHom : Gamma ρ →* (Matrix (ι ⊕ Unit) (ι ⊕ Unit) ℤ_[p])ˣ :=
  (coordMatrixHom c).toHomUnits

theorem coordHom_val (γ : Gamma ρ) :
    (coordHom c γ : Matrix (ι ⊕ Unit) (ι ⊕ Unit) ℤ_[p]) =
      fromBlocks (coordMatrix c γ.right : Matrix ι ι ℤ_[p])
        (replicateCol Unit (c (Additive.ofMul γ.left))) 0 1 :=
  rfl

/-- The image of `Γ` is a group of affine matrices with linear part the image of `G`. -/
theorem isAffineGroup_coord :
    SplitRank.IsAffineGroup (coordMatrix (ρ := ρ) c).range (coordHom (ρ := ρ) c).range := by
  intro g
  constructor
  · rintro ⟨γ, rfl⟩
    exact ⟨coordMatrix c γ.right, ⟨γ.right, rfl⟩, _, coordHom_val c γ⟩
  · rintro ⟨h, ⟨σ, rfl⟩, a, ha⟩
    refine ⟨⟨Additive.toMul (c.symm fun i ↦ a i ()), σ⟩, Units.ext ?_⟩
    rw [coordHom_val, ha]
    congr
    ext i j
    simp

theorem coordHom_injective : Function.Injective (coordHom (ρ := ρ) c) := by
  rw [injective_iff_map_eq_one]
  intro γ hγ
  have h := congrArg Units.val hγ
  rw [coordHom_val, Units.val_one, ← fromBlocks_one] at h
  obtain ⟨hA, ha, -, -⟩ := fromBlocks_inj.mp h
  have hσ (t : TopologicalAbelianization D) : tateImageAction ρ γ.right t = t := by
    apply Additive.ofMul.injective
    apply c.injective
    rw [← coordAddAut_coord, ← coordMatrix_mulVec, hA, Matrix.one_mulVec]
  refine SemidirectProduct.ext ?_ (Subtype.ext (DFunLike.ext _ _ hσ))
  apply Additive.ofMul.injective
  apply c.injective
  rw [SemidirectProduct.one_left, ofMul_one, map_zero]
  exact funext fun i ↦ by simpa using congrFun (congrFun ha i) ()

omit [Fintype ι] [DecidableEq ι] in
/-- The coordinates of an element of `p^n T` lie in `p^n ℤ_p`. -/
theorem coord_mem_span_of_mem_powSubgroup {n : ℕ} {u : TopologicalAbelianization D}
    (hu : u ∈ powSubgroup (TopologicalAbelianization D) (p ^ n)) (i : ι) :
    c (Additive.ofMul u) i ∈ Ideal.span {(p : ℤ_[p]) ^ n} := by
  induction hu using Subgroup.closure_induction with
  | mem t ht =>
    obtain ⟨w, rfl⟩ := ht
    rw [ofMul_pow, map_nsmul, Pi.smul_apply, nsmul_eq_mul, Nat.cast_pow]
    exact Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _)
  | one => simp
  | mul x y _ _ hx hy =>
    rw [ofMul_mul, map_add, Pi.add_apply]
    exact add_mem hx hy
  | inv x _ hx =>
    rw [ofMul_inv, map_neg, Pi.neg_apply]
    exact neg_mem hx

omit [Fintype ι] [DecidableEq ι] in
/-- An element whose coordinates lie in `p^n ℤ_p` lies in `p^n T`. -/
theorem mem_powSubgroup_of_coord_mem_span {n : ℕ} {t : TopologicalAbelianization D}
    (h : ∀ i, c (Additive.ofMul t) i ∈ Ideal.span {(p : ℤ_[p]) ^ n}) :
    t ∈ powSubgroup (TopologicalAbelianization D) (p ^ n) := by
  choose a ha using fun i ↦ Ideal.mem_span_singleton'.mp (h i)
  refine Subgroup.subset_closure ⟨Additive.toMul (c.symm a), ?_⟩
  apply Additive.ofMul.injective
  apply c.injective
  rw [ofMul_pow, ofMul_toMul, map_nsmul, c.apply_symm_apply]
  funext i
  rw [Pi.smul_apply, nsmul_eq_mul, Nat.cast_pow, ← ha i, mul_comm]

end Coordinates

section Topology

variable {D : Type} [Group D] [TopologicalSpace D] [IsTopologicalGroup D]
  {G : Type} [Group G] {ρ : G →* ContinuousOut D}
  {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι]
  (c : Additive (TopologicalAbelianization D) ≃+ (ι → ℤ_[p]))
  (hT : ∀ n : ℕ, IsOpen (powSubgroup (TopologicalAbelianization D) (p ^ n) :
    Set (TopologicalAbelianization D)))

/-- `p^n T` as a topologically characteristic open normal subgroup of `T`. -/
def powONS (n : ℕ) : OpenNormalSubgroup (TopologicalAbelianization D) where
  toSubgroup := powSubgroup (TopologicalAbelianization D) (p ^ n)
  isOpen' := hT n
  isNormal' := Subgroup.normal_of_isMulCommutative _

omit [Fact p.Prime] in
include hT in
theorem isTopCharacteristic_powONS (n : ℕ) :
    IsTopCharacteristic (TopologicalAbelianization D) (powONS hT n : Subgroup _) := by
  rw [isTopCharacteristic_iff_map_le]
  rintro φ _ ⟨x, hx, rfl⟩
  exact map_mem_powSubgroup _ φ.toMulEquiv hx

omit [Fintype ι] [DecidableEq ι] in
include hT in
/-- **The coordinates are continuous** if every `p^n T` is open. -/
theorem continuous_coord :
    Continuous fun t : TopologicalAbelianization D ↦ c (Additive.ofMul t) := by
  refine continuous_pi fun i ↦ continuous_of_eventually_mem_span_pow _ fun x n ↦ ?_
  have hx : {y | x⁻¹ * y ∈ powSubgroup (TopologicalAbelianization D) (p ^ n)} ∈ 𝓝 x :=
    ((hT n).preimage (continuous_const.mul continuous_id)).mem_nhds (by simp [one_mem])
  filter_upwards [hx] with y hy
  have := coord_mem_span_of_mem_powSubgroup c hy i
  rwa [ofMul_mul, ofMul_inv, map_add, map_neg, Pi.add_apply, Pi.neg_apply, neg_add_eq_sub] at this

include hT in
theorem continuous_coordMatrix_val :
    Continuous fun σ : tateImage ρ ↦ (coordMatrix c σ : Matrix ι ι ℤ_[p]) := by
  refine continuous_pi fun i ↦ continuous_pi fun j ↦
    continuous_of_eventually_mem_span_pow _ fun σ₀ n ↦ ?_
  set t := Additive.toMul (c.symm (Pi.single j 1))
  have hentry (σ : tateImage ρ) :
      (coordMatrix c σ : Matrix ι ι ℤ_[p]) i j = c (Additive.ofMul (tateImageAction ρ σ t)) i := by
    have := congrFun (coordMatrix_mulVec c σ (Pi.single j 1)) i
    rw [mulVec_single_one, col_apply] at this
    rw [this, ← coordAddAut_coord]
    simp [t]
  have hN := (ContinuousAut.hasBasis_nhds
    (σ₀ : ContinuousAut (TopologicalAbelianization D))).mem_of_mem
    (i := powONS hT n) (isTopCharacteristic_powONS hT n)
  filter_upwards [continuous_subtype_val.continuousAt.preimage_mem_nhds hN] with σ hσ
  have h := QuotientGroup.eq.mp (hσ t)
  have := neg_mem (coord_mem_span_of_mem_powSubgroup c h i)
  rw [hentry, hentry]
  rwa [ofMul_mul, ofMul_inv, map_add, map_neg, Pi.add_apply, Pi.neg_apply, neg_add_eq_sub,
    neg_sub] at this

include hT in
/-- **The matrices `A_σ` depend continuously on `σ`** in the congruence topology. -/
theorem continuous_coordMatrix : Continuous (coordMatrix (ρ := ρ) c) := by
  refine Units.continuous_iff.mpr ⟨continuous_coordMatrix_val c hT, ?_⟩
  simp_rw [← map_inv]
  exact (continuous_coordMatrix_val c hT).comp continuous_inv

include hT in
theorem continuous_coordMatrixHom : Continuous (coordMatrixHom (ρ := ρ) c) :=
  ((continuous_coordMatrix_val c hT).comp SemidirectTop.continuous_right).matrix_fromBlocks
    ((continuous_coord c hT).comp SemidirectTop.continuous_left).matrix_replicateCol
    continuous_const continuous_const

include hT in
/-- **The coordinate map is continuous.** -/
theorem continuous_coordHom : Continuous (coordHom (ρ := ρ) c) := by
  refine Units.continuous_iff.mpr ⟨continuous_coordMatrixHom c hT, ?_⟩
  have hA : Continuous fun γ : Gamma ρ ↦ (coordMatrix c γ.right⁻¹ : Matrix ι ι ℤ_[p]) :=
    (continuous_coordMatrix_val c hT).comp (continuous_inv.comp SemidirectTop.continuous_right)
  have h (γ : Gamma ρ) : (((coordHom c γ)⁻¹ : (Matrix (ι ⊕ Unit) (ι ⊕ Unit) ℤ_[p])ˣ) :
      Matrix (ι ⊕ Unit) (ι ⊕ Unit) ℤ_[p]) =
      fromBlocks (coordMatrix c γ.right⁻¹ : Matrix ι ι ℤ_[p])
        (replicateCol Unit ((coordMatrix c γ.right⁻¹ : Matrix ι ι ℤ_[p]) *ᵥ
          -c (Additive.ofMul γ.left))) 0 1 := by
    rw [← map_inv, coordHom_val, coordMatrix_mulVec, ← map_neg, ← ofMul_inv, coordAddAut_coord]
    rfl
  simp_rw [h]
  exact hA.matrix_fromBlocks ((hA.matrix_mulVec
    ((continuous_coord c hT).comp SemidirectTop.continuous_left).neg).matrix_replicateCol)
    continuous_const continuous_const

/-- **`Γ ≅ Γ_coord`**: the coordinate map onto its image. -/
def coordEquiv : Gamma ρ ≃* (coordHom (ρ := ρ) c).range :=
  MonoidHom.ofInjective (coordHom_injective c)

theorem coordEquiv_apply (γ : Gamma ρ) : (coordEquiv c γ : (Matrix (ι ⊕ Unit) (ι ⊕ Unit) ℤ_[p])ˣ) =
    coordHom c γ :=
  MonoidHom.ofInjective_apply _

include hT in
theorem continuous_coordEquiv : Continuous (coordEquiv (ρ := ρ) c) :=
  continuous_induced_rng.mpr (by
    convert continuous_coordHom c hT using 1
    exact funext (coordEquiv_apply c))

include hT in
/-- **`Γ ≅ Γ_coord` is a homeomorphism** if `Γ` is compact. -/
theorem continuous_coordEquiv_symm [CompactSpace (Gamma ρ)] :
    Continuous (coordEquiv (ρ := ρ) c).symm :=
  ((continuous_coordEquiv c hT).homeoOfEquivCompactToT2
    (f := (coordEquiv (ρ := ρ) c).toEquiv)).symm.continuous

include hT in
/-- **The linear part `G` of `Γ_coord` is closed** if `Γ` is compact. -/
theorem isClosed_coordMatrix_range [CompactSpace (Gamma ρ)] :
    IsClosed ((coordMatrix (ρ := ρ) c).range : Set (Matrix ι ι ℤ_[p])ˣ) := by
  have h : ((coordMatrix (ρ := ρ) c).range : Set (Matrix ι ι ℤ_[p])ˣ) =
      Set.range ((coordMatrix c) ∘ fun γ : Gamma ρ ↦ γ.right) := by
    ext g
    constructor
    · rintro ⟨σ, rfl⟩
      exact ⟨⟨1, σ⟩, rfl⟩
    · rintro ⟨γ, rfl⟩
      exact ⟨γ.right, rfl⟩
  rw [h]
  exact (isCompact_range
    ((continuous_coordMatrix c hT).comp SemidirectTop.continuous_right)).isClosed

end Topology

section Measures

open IntegralMeasure

variable {p : ℕ} [Fact p.Prime] {Γ Γ' : Type*} [Group Γ] [TopologicalSpace Γ] [Group Γ']
  [TopologicalSpace Γ'] (Φ : IntegralMeasure p Γ →ₗ[ℤ_[p]] IntegralMeasure p Γ')
  (Ψ : IntegralMeasure p Γ' →ₗ[ℤ_[p]] IntegralMeasure p Γ) (hΨΦ : ∀ μ, Ψ (Φ μ) = μ)
  (μ : IntegralMeasure p Γ) (hμ : μ ≠ 0)

include hΨΦ in
/-- A map of integral measures with a left inverse keeps the primitive part nonzero. -/
theorem map_primitivePart_ne_zero : Φ (μ.primitivePart hμ) ≠ 0 := by
  intro h
  apply hμ
  rw [← μ.smul_primitivePart hμ, ← hΨΦ (μ.primitivePart hμ), h, map_zero, smul_zero]

include hΨΦ in
/-- A map of integral measures with a left inverse carries primitive measures to primitive
measures: the image of the primitive part of `μ` is its own primitive part. -/
theorem primitivePart_map_primitivePart (h : Φ (μ.primitivePart hμ) ≠ 0) :
    (Φ (μ.primitivePart hμ)).primitivePart h = Φ (μ.primitivePart hμ) := by
  set ν := Φ (μ.primitivePart hμ)
  have h1 : (p : ℤ_[p]) ^ (μ.padicOrder hμ + ν.padicOrder h) • Ψ (ν.primitivePart h) = μ := by
    rw [pow_add, mul_smul, ← map_smul, ν.smul_primitivePart h, hΨΦ, μ.smul_primitivePart hμ]
  have h0 : ν.padicOrder h = 0 := by
    have := μ.le_padicOrder hμ h1
    omega
  have := ν.smul_primitivePart h
  rwa [h0, pow_zero, one_smul] at this

/-- Two linear maps on the completed group algebra that vanish on the kernel of the projection to
the same open normal quotient and agree on point masses are equal. -/
theorem linearMap_ext_of_proj {R : Type*} [CommRing R] {N : Type*} [AddCommGroup N] [Module R N]
    (U : OpenNormalSubgroup Γ) (F₁ F₂ : completedGroupAlgebra R Γ →ₗ[R] N)
    (h₁ : ∀ μ, completedGroupAlgebra.proj R Γ U μ = 0 → F₁ μ = 0)
    (h₂ : ∀ μ, completedGroupAlgebra.proj R Γ U μ = 0 → F₂ μ = 0)
    (hof : ∀ γ, F₁ (completedGroupAlgebra.of R Γ γ) = F₂ (completedGroupAlgebra.of R Γ γ)) :
    F₁ = F₂ := by
  have key (x : MonoidAlgebra R (Γ ⧸ U.toSubgroup)) :
      ∃ ν, completedGroupAlgebra.proj R Γ U ν = x ∧ F₁ ν = F₂ ν := by
    induction x using MonoidAlgebra.induction_linear with
    | zero => exact ⟨0, map_zero _, by simp⟩
    | add x y hx hy =>
      obtain ⟨ν₁, h₁x, e₁⟩ := hx
      obtain ⟨ν₂, h₂y, e₂⟩ := hy
      exact ⟨ν₁ + ν₂, by rw [map_add, h₁x, h₂y], by rw [map_add, map_add, e₁, e₂]⟩
    | single g r =>
      obtain ⟨γ, rfl⟩ := QuotientGroup.mk_surjective g
      refine ⟨r • completedGroupAlgebra.of R Γ γ, ?_, by rw [map_smul, map_smul, hof]⟩
      rw [map_smul, completedGroupAlgebra.proj_of, MonoidAlgebra.smul_single, smul_eq_mul, mul_one]
  ext μ
  obtain ⟨ν, hν, e⟩ := key (completedGroupAlgebra.proj R Γ U μ)
  have hd : completedGroupAlgebra.proj R Γ U (μ - ν) = 0 := by rw [map_sub, hν, sub_self]
  have e₁ : F₁ μ = F₁ ν := sub_eq_zero.mp (by rw [← map_sub]; exact h₁ _ hd)
  have e₂ : F₂ μ = F₂ ν := sub_eq_zero.mp (by rw [← map_sub]; exact h₂ _ hd)
  rw [e₁, e₂, e]

end Measures

section CoordMeasures

variable {D : Type} [Group D] [TopologicalSpace D] [IsTopologicalGroup D]
  {G : Type} [Group G] {ρ : G →* ContinuousOut D}
  {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι]
  (c : Additive (TopologicalAbelianization D) ≃+ (ι → ℤ_[p]))
  (hT : ∀ n : ℕ, IsOpen (powSubgroup (TopologicalAbelianization D) (p ^ n) :
    Set (TopologicalAbelianization D)))

/-- **`Λ = ℤ_p[[Γ]] → ℤ_p[[Γ_coord]]`**, induced by `Γ ≅ Γ_coord`. -/
def measureMap :
    IntegralMeasure p (Gamma ρ) →ₐ[ℤ_[p]] IntegralMeasure p (coordHom (ρ := ρ) c).range :=
  completedGroupAlgebra.map ℤ_[p] (coordEquiv c).toMonoidHom (continuous_coordEquiv c hT)

/-- The inverse of `measureMap`, for compact `Γ`. -/
def measureMapInv [CompactSpace (Gamma ρ)] :
    IntegralMeasure p (coordHom (ρ := ρ) c).range →ₐ[ℤ_[p]] IntegralMeasure p (Gamma ρ) :=
  completedGroupAlgebra.map ℤ_[p] (coordEquiv c).symm.toMonoidHom (continuous_coordEquiv_symm c hT)

theorem measureMap_of (γ : Gamma ρ) :
    measureMap c hT (completedGroupAlgebra.of ℤ_[p] (Gamma ρ) γ) =
      completedGroupAlgebra.of ℤ_[p] _ (coordEquiv c γ) :=
  completedGroupAlgebra.map_of _ _ _ γ

theorem measureMapInv_measureMap [CompactSpace (Gamma ρ)] (μ : IntegralMeasure p (Gamma ρ)) :
    measureMapInv c hT (measureMap c hT μ) = μ := by
  have key : ∀ (f : Gamma ρ →* Gamma ρ) (hf : Continuous f), f = MonoidHom.id _ →
      completedGroupAlgebra.map ℤ_[p] f hf = AlgHom.id _ _ := by
    rintro f hf rfl
    exact completedGroupAlgebra.map_id ℤ_[p]
  have hc := completedGroupAlgebra.map_comp ℤ_[p] (coordEquiv (ρ := ρ) c).toMonoidHom
    (continuous_coordEquiv c hT) (coordEquiv c).symm.toMonoidHom (continuous_coordEquiv_symm c hT)
  rw [measureMapInv, measureMap, ← AlgHom.comp_apply, ← hc,
    key _ _ (MonoidHom.ext fun γ ↦ (coordEquiv c).symm_apply_apply γ), AlgHom.id_apply]

end CoordMeasures

section Quotients

variable {D : Type} [Group D] [TopologicalSpace D] [IsTopologicalGroup D]
  {G : Type} [Group G] {ρ : G →* ContinuousOut D}

theorem action_mem_iff {M : Subgroup (TopologicalAbelianization D)} (hM : IsImageStable ρ M)
    (σ : tateImage ρ) (x : TopologicalAbelianization D) :
    tateImageAction ρ σ x ∈ M ↔ x ∈ M := by
  refine ⟨fun h ↦ ?_, hM σ x⟩
  have := hM σ⁻¹ _ h
  rwa [← MulAut.mul_apply, ← map_mul, inv_mul_cancel, map_one, MulAut.one_apply] at this

theorem inv_mul_mem_gammaSubgroup_iff {M : Subgroup (TopologicalAbelianization D)}
    (hM : IsImageStable ρ M) (a b : Gamma ρ) :
    a⁻¹ * b ∈ gammaSubgroup ρ M hM ↔ a.left⁻¹ * b.left ∈ M := by
  rw [mem_gammaSubgroup, SemidirectProduct.mul_left, SemidirectProduct.inv_left,
    SemidirectProduct.inv_right, ← map_mul, action_mem_iff hM]

variable {X : Type*} {M : Subgroup (TopologicalAbelianization D)} (hM : IsImageStable ρ M)
  (κ : TopologicalAbelianization D → X) (hκ : ∀ t t', κ t = κ t' ↔ t⁻¹ * t' ∈ M)

/-- `Γ/(M ⋊ G) → X`, `[γ] ↦ κ(γ.left)`, for a map `κ` on `T` whose fibres are the cosets of
`M`. -/
def quotLift : Gamma ρ ⧸ gammaSubgroup ρ M hM → X :=
  Quotient.lift (fun γ : Gamma ρ ↦ κ γ.left) fun a b hab ↦
    (hκ _ _).mpr ((inv_mul_mem_gammaSubgroup_iff hM a b).mp (QuotientGroup.leftRel_apply.mp hab))

theorem quotLift_injective : Function.Injective (quotLift hM κ hκ) := by
  intro x y h
  induction x using QuotientGroup.induction_on with
  | H a =>
    induction y using QuotientGroup.induction_on with
    | H b => exact QuotientGroup.eq.mpr ((inv_mul_mem_gammaSubgroup_iff hM a b).mpr ((hκ _ _).mp h))

/-- **`Γ/(M ⋊ G) ≅ X`** for a surjection `κ : T → X` whose fibres are the cosets of `M`. -/
def quotEquiv (hs : Function.Surjective κ) : Gamma ρ ⧸ gammaSubgroup ρ M hM ≃ X :=
  Equiv.ofBijective (quotLift hM κ hκ) ⟨quotLift_injective hM κ hκ, fun x ↦ by
    obtain ⟨t, rfl⟩ := hs x
    exact ⟨((SemidirectProduct.inl t : Gamma ρ) : Gamma ρ ⧸ gammaSubgroup ρ M hM), rfl⟩⟩

theorem quotEquiv_mk (hs : Function.Surjective κ) (γ : Gamma ρ) :
    quotEquiv hM κ hκ hs (γ : Gamma ρ ⧸ gammaSubgroup ρ M hM) = κ γ.left :=
  rfl

/-- Translation by an element of `M` fixes every point of `Γ/(M ⋊ G)`. -/
theorem inl_smul_eq_self {M : Subgroup (TopologicalAbelianization D)} (hM : IsImageStable ρ M)
    {s : TopologicalAbelianization D} (hs : s ∈ M) (z : Gamma ρ ⧸ gammaSubgroup ρ M hM) :
    (SemidirectProduct.inl s : Gamma ρ) • z = z := by
  induction z using QuotientGroup.induction_on with
  | H γ =>
    rw [MulAction.Quotient.smul_mk, smul_eq_mul, QuotientGroup.eq,
      inv_mul_mem_gammaSubgroup_iff, SemidirectProduct.mul_left, SemidirectProduct.left_inl,
      SemidirectProduct.right_inl, map_one, MulAut.one_apply, mul_comm s, _root_.mul_inv_rev,
      inv_mul_cancel_right]
    exact inv_mem hs

theorem quotEquiv_inl_smul (hs : Function.Surjective κ) (s : TopologicalAbelianization D)
    (γ : Gamma ρ) :
    quotEquiv hM κ hκ hs
      ((SemidirectProduct.inl s : Gamma ρ) • (γ : Gamma ρ ⧸ gammaSubgroup ρ M hM)) =
        κ (s * γ.left) := by
  rw [MulAction.Quotient.smul_mk, quotEquiv_mk, smul_eq_mul, SemidirectProduct.mul_left,
    SemidirectProduct.left_inl, SemidirectProduct.right_inl, map_one, MulAut.one_apply]

end Quotients

section Levels

variable {D : Type} [Group D] [TopologicalSpace D] [IsTopologicalGroup D]
  {G : Type} [Group G] {ρ : G →* ContinuousOut D}
  {p : ℕ} [Fact p.Prime] {ι : Type}
  (c : Additive (TopologicalAbelianization D) ≃+ (ι → ℤ_[p]))

theorem toZModPow_eq_zero_iff {n : ℕ} (x : ℤ_[p]) :
    PadicInt.toZModPow n x = 0 ↔ x ∈ Ideal.span {(p : ℤ_[p]) ^ n} := by
  rw [← PadicInt.ker_toZModPow, RingHom.mem_ker]

theorem toZModPow_natCast_val {n : ℕ} (x : ZMod (p ^ n)) :
    PadicInt.toZModPow n ((x.val : ℕ) : ℤ_[p]) = x := by
  rw [map_natCast, ZMod.natCast_zmod_val]

theorem coord_inv_mul (t t' : TopologicalAbelianization D) :
    c (Additive.ofMul (t⁻¹ * t')) = c (Additive.ofMul t') - c (Additive.ofMul t) := by
  rw [ofMul_mul, ofMul_inv, map_add, map_neg, neg_add_eq_sub]

variable (ι) in
/-- Reduction of coordinates modulo `p^n`. -/
def levelRed (n : ℕ) : (ι → ℤ_[p]) →+ SplitRank.Level p ι n :=
  (PadicInt.toZModPow n).toAddMonoidHom.compLeft ι

theorem levelRed_apply (n : ℕ) (v : ι → ℤ_[p]) (i : ι) :
    levelRed ι n v i = PadicInt.toZModPow n (v i) :=
  rfl

/-- The class `c(t) mod p^n` of `t ∈ T` in the coordinate level `T_n = (ℤ/p^n)^ι`. -/
def levelCoord (n : ℕ) (t : TopologicalAbelianization D) : SplitRank.Level p ι n :=
  levelRed ι n (c (Additive.ofMul t))

theorem levelCoord_eq_iff (n : ℕ) (t t' : TopologicalAbelianization D) :
    levelCoord c n t = levelCoord c n t' ↔
      t⁻¹ * t' ∈ powSubgroup (TopologicalAbelianization D) (p ^ n) := by
  rw [eq_comm, ← sub_eq_zero, levelCoord, levelCoord, ← map_sub, ← coord_inv_mul]
  simp only [funext_iff, levelRed_apply, Pi.zero_apply, toZModPow_eq_zero_iff]
  exact ⟨mem_powSubgroup_of_coord_mem_span c, fun h i ↦ coord_mem_span_of_mem_powSubgroup c h i⟩

theorem levelCoord_surjective (n : ℕ) : Function.Surjective (levelCoord (D := D) c n) := by
  intro x
  refine ⟨Additive.toMul (c.symm fun i ↦ ((x i).val : ℤ_[p])), funext fun i ↦ ?_⟩
  rw [levelCoord, ofMul_toMul, c.apply_symm_apply, levelRed_apply, toZModPow_natCast_val]

/-- **`T_n = Γ/(p^n T ⋊ G) ≅ (ℤ/p^n)^ι`.** -/
def levelEquiv (n : ℕ) : Gamma ρ ⧸ gammaLevel ρ (p ^ n) ≃ SplitRank.Level p ι n :=
  quotEquiv (isImageStable_powSubgroup _) (levelCoord c n) (levelCoord_eq_iff c n)
    (levelCoord_surjective c n)

theorem levelEquiv_mk (n : ℕ) (γ : Gamma ρ) :
    levelEquiv c n (γ : Gamma ρ ⧸ gammaLevel ρ (p ^ n)) = levelCoord c n γ.left :=
  rfl

/-- **`Γ` acts on `T_n` through its affine matrices.** -/
theorem levelEquiv_smul [Fintype ι] [DecidableEq ι] (n : ℕ) (γ : Gamma ρ)
    (z : Gamma ρ ⧸ gammaLevel ρ (p ^ n)) :
    levelEquiv c n (γ • z) = SplitRank.affine n (coordMatrix c γ.right)
      (replicateCol Unit (c (Additive.ofMul γ.left))) (levelEquiv c n z) := by
  induction z using QuotientGroup.induction_on with
  | H δ =>
    rw [MulAction.Quotient.smul_mk, levelEquiv_mk, levelEquiv_mk, smul_eq_mul,
      SemidirectProduct.mul_left]
    funext i
    rw [SplitRank.affine, levelCoord, levelCoord, ofMul_mul, map_add, ← coordAddAut_coord,
      ← coordMatrix_mulVec]
    simp only [map_add, Pi.add_apply, levelRed_apply, replicateCol_apply,
      RingHom.map_mulVec]
    rfl

/-- `T_n → T_m` for `m ≤ n` is the reduction of coordinates. -/
theorem levelEquiv_quotientMapOfLE {m n : ℕ} (hmn : m ≤ n) (z : Gamma ρ ⧸ gammaLevel ρ (p ^ n)) :
    levelEquiv c m (Subgroup.quotientMapOfLE (gammaLevel_le_of_dvd (pow_dvd_pow p hmn)) z) =
      fun i ↦ ZMod.castHom (pow_dvd_pow p hmn) _ (levelEquiv c n z i) := by
  induction z using QuotientGroup.induction_on with
  | H γ =>
    funext i
    exact (DFunLike.congr_fun (PadicInt.zmod_cast_comp_toZModPow m n hmn) _).symm

end Levels

section SplitLevels

variable {D : Type} [Group D] [TopologicalSpace D] [IsTopologicalGroup D]
  {G : Type} [Group G] {ρ : G →* ContinuousOut D}
  {p : ℕ} [Fact p.Prime] {k f : ℕ}
  (c : Additive (TopologicalAbelianization D) ≃+ (SplitRank.Index k f → ℤ_[p]))

theorem toZModPow_pow_mul {m n : ℕ} (h : m ≤ n) (x : ℤ_[p]) :
    PadicInt.toZModPow m ((p : ℤ_[p]) ^ n * x) = 0 :=
  (toZModPow_eq_zero_iff _).mpr
    (Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton.mpr (pow_dvd_pow _ h)))

variable (k f) in
/-- Reduction of coordinates to the split level `T_{b,n} = (ℤ/p^b)^{1+k} × (ℤ/p^n)^f`. -/
def splitRed (b n : ℕ) : (SplitRank.Index k f → ℤ_[p]) →+ SplitRank.SplitLevel p k f b n where
  toFun v := (PadicInt.toZModPow b (v (.inl (.inl ()))),
    fun i ↦ PadicInt.toZModPow b (v (.inl (.inr i))), fun j ↦ PadicInt.toZModPow n (v (.inr j)))
  map_zero' := by
    simp only [Pi.zero_apply, map_zero]
    rfl
  map_add' v w := by
    simp only [Pi.add_apply, map_add]
    rfl

theorem project_levelRed {b n : ℕ} (hbn : b ≤ n) (v : SplitRank.Index k f → ℤ_[p]) :
    SplitRank.project p k f hbn (levelRed _ n v) = splitRed k f b n v := by
  have h (x : ℤ_[p]) : ZMod.castHom (pow_dvd_pow p hbn) (ZMod (p ^ b))
      (PadicInt.toZModPow n x) = PadicInt.toZModPow b x :=
    DFunLike.congr_fun (PadicInt.zmod_cast_comp_toZModPow b n hbn) x
  simp only [SplitRank.project, levelRed_apply, h]
  rfl

/-- The class of `t ∈ T` in the coordinate split level. -/
def splitCoord (b n : ℕ) (t : TopologicalAbelianization D) : SplitRank.SplitLevel p k f b n :=
  splitRed k f b n (c (Additive.ofMul t))

variable {c} {L : Subgroup (TopologicalAbelianization D)}
  (hLc : ∀ t, t ∈ L ↔ ∀ j, c (Additive.ofMul t) (.inr j) = 0)

include hLc in
/-- The kernel of the reduction to the split level is `p^b L + p^n T`. -/
theorem splitRed_coord_eq_zero_iff {b n : ℕ} (hbn : b ≤ n) (u : TopologicalAbelianization D) :
    splitRed k f b n (c (Additive.ofMul u)) = 0 ↔ u ∈ bnSubgroup p L b n := by
  constructor
  · intro h
    have h1 : ∀ i, c (Additive.ofMul u) (.inl i) ∈ Ideal.span {(p : ℤ_[p]) ^ b} := by
      rintro (⟨⟩ | i)
      · exact (toZModPow_eq_zero_iff _).mp (congrArg Prod.fst h)
      · exact (toZModPow_eq_zero_iff _).mp (congrFun (congrArg (fun x ↦ x.2.1) h) i)
    have h2 : ∀ j, c (Additive.ofMul u) (.inr j) ∈ Ideal.span {(p : ℤ_[p]) ^ n} := fun j ↦
      (toZModPow_eq_zero_iff _).mp (congrFun (congrArg (fun x ↦ x.2.2) h) j)
    choose a ha using fun i ↦ Ideal.mem_span_singleton'.mp (h1 i)
    choose d hd using fun j ↦ Ideal.mem_span_singleton'.mp (h2 j)
    set u₁ := Additive.toMul (c.symm (Sum.elim a 0))
    set u₂ := Additive.toMul (c.symm (Sum.elim 0 d))
    have hu₁ : u₁ ∈ L := (hLc u₁).mpr fun j ↦ by simp [u₁]
    have hu : u = u₁ ^ (p ^ b) * u₂ ^ (p ^ n) := by
      apply Additive.ofMul.injective
      apply c.injective
      rw [ofMul_mul, ofMul_pow, ofMul_pow, map_add, map_nsmul, map_nsmul]
      simp only [u₁, u₂, ofMul_toMul, c.apply_symm_apply]
      funext i
      rcases i with i | j
      · simp [← ha i, mul_comm]
      · simp [← hd j, mul_comm]
    rw [hu]
    exact mul_mem (Subgroup.subset_closure (Or.inl ⟨u₁, hu₁, rfl⟩))
      (Subgroup.subset_closure (Or.inr ⟨u₂, trivial, rfl⟩))
  · intro h
    induction h using Subgroup.closure_induction with
    | mem t ht =>
      rcases ht with ⟨w, hw, rfl⟩ | ⟨w, -, rfl⟩
      · have hw' := (hLc w).mp hw
        simp only [splitRed, AddMonoidHom.coe_mk, ZeroHom.coe_mk, ofMul_pow, map_nsmul,
          nsmul_eq_mul, Nat.cast_pow, Pi.mul_apply, Pi.pow_apply, Pi.natCast_apply, hw', mul_zero,
          map_zero, toZModPow_pow_mul le_rfl]
        rfl
      · simp only [splitRed, AddMonoidHom.coe_mk, ZeroHom.coe_mk, ofMul_pow, map_nsmul,
          nsmul_eq_mul, Nat.cast_pow, Pi.mul_apply, Pi.pow_apply, Pi.natCast_apply,
          toZModPow_pow_mul hbn, toZModPow_pow_mul le_rfl]
        rfl
    | one => simp
    | mul x y _ _ hx hy => rw [ofMul_mul, map_add, map_add, hx, hy, add_zero]
    | inv x _ hx => rw [ofMul_inv, map_neg, map_neg, hx, neg_zero]

include hLc in
theorem splitCoord_eq_iff {b n : ℕ} (hbn : b ≤ n) (t t' : TopologicalAbelianization D) :
    splitCoord c b n t = splitCoord c b n t' ↔ t⁻¹ * t' ∈ bnSubgroup p L b n := by
  rw [eq_comm, ← sub_eq_zero, splitCoord, splitCoord, ← map_sub, ← coord_inv_mul,
    splitRed_coord_eq_zero_iff hLc hbn]

variable (c) in
theorem splitCoord_surjective (b n : ℕ) : Function.Surjective (splitCoord (D := D) c b n) := by
  rintro ⟨a, x, z⟩
  refine ⟨Additive.toMul (c.symm (Sum.elim (Sum.elim (fun _ ↦ (a.val : ℤ_[p]))
    fun i ↦ ((x i).val : ℤ_[p])) fun j ↦ ((z j).val : ℤ_[p]))), ?_⟩
  simp only [splitCoord, splitRed, ofMul_toMul, c.apply_symm_apply, AddMonoidHom.coe_mk,
    ZeroHom.coe_mk, Sum.elim_inl, Sum.elim_inr, toZModPow_natCast_val]

/-- **`T_{b,n} = Γ/((p^b L + p^n T) ⋊ G) ≅ (ℤ/p^b)^{1+k} × (ℤ/p^n)^f`**, for `L` the span of the
first `1 + k` coordinates. -/
def splitEquiv (hL : IsImageStable ρ L) {b n : ℕ} (hbn : b ≤ n) :
    Gamma ρ ⧸ localLevel ρ p hL b n ≃ SplitRank.SplitLevel p k f b n :=
  quotEquiv (isImageStable_bnSubgroup hL b n) (splitCoord c b n) (splitCoord_eq_iff hLc hbn)
    (splitCoord_surjective c b n)

theorem splitEquiv_mk (hL : IsImageStable ρ L) {b n : ℕ} (hbn : b ≤ n) (γ : Gamma ρ) :
    splitEquiv hLc hL hbn (γ : Gamma ρ ⧸ localLevel ρ p hL b n) = splitCoord c b n γ.left :=
  rfl

/-- `T_n → T_{b,n}` is `project` in coordinates. -/
theorem splitEquiv_quotientMapOfLE (hL : IsImageStable ρ L) {b n : ℕ} (hbn : b ≤ n)
    (z : Gamma ρ ⧸ gammaLevel ρ (p ^ n)) :
    splitEquiv hLc hL hbn (Subgroup.quotientMapOfLE (gammaLevel_le_localLevel hL b n) z) =
      SplitRank.project p k f hbn (levelEquiv c n z) := by
  induction z using QuotientGroup.induction_on with
  | H γ => exact (project_levelRed hbn _).symm

theorem splitEquiv_inl_smul (hL : IsImageStable ρ L) {b n : ℕ} (hbn : b ≤ n)
    (s : TopologicalAbelianization D) (z : Gamma ρ ⧸ localLevel ρ p hL b n) :
    splitEquiv hLc hL hbn ((SemidirectProduct.inl s : Gamma ρ) • z) =
      splitCoord c b n s + splitEquiv hLc hL hbn z := by
  induction z using QuotientGroup.induction_on with
  | H γ =>
    rw [splitEquiv, quotEquiv_inl_smul, quotEquiv_mk, splitCoord, splitCoord, splitCoord, ofMul_mul,
      map_add, map_add]

end SplitLevels

section FunFinsupp

variable {p : ℕ} [Fact p.Prime] {Q X : Type*} [Finite X]

/-- Functions on `Q ≅ X` as finitely supported functions on `X`: `ℤ_p[Γ/H] ≅ ℤ_p[X]`. -/
def funFinsupp (β : Q ≃ X) : (Q → ℤ_[p]) ≃ₗ[ℤ_[p]] (X →₀ ℤ_[p]) :=
  (LinearEquiv.funCongrLeft ℤ_[p] ℤ_[p] β.symm).trans
    (Finsupp.linearEquivFunOnFinite ℤ_[p] ℤ_[p] X).symm

theorem funFinsupp_apply (β : Q ≃ X) (φ : Q → ℤ_[p]) (x : X) :
    funFinsupp β φ x = φ (β.symm x) :=
  rfl

theorem funFinsupp_single [DecidableEq Q] (β : Q ≃ X) (z : Q) (r : ℤ_[p]) :
    funFinsupp β (Pi.single z r) = Finsupp.single (β z) r := by
  classical
  ext x
  rw [funFinsupp_apply, Pi.single_apply, Finsupp.single_apply]
  by_cases hx : β z = x
  · simp [← hx]
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd (by rw [← h, β.apply_symm_apply]) hx,
      ite_eq_right_iff.mpr fun h ↦ absurd h hx]

end FunFinsupp

section Compat

variable {D : Type} [Group D] [TopologicalSpace D] [IsTopologicalGroup D]
  {G : Type} [Group G] {ρ : G →* ContinuousOut D} {p : ℕ} [Fact p.Prime]

theorem gammaPush_single {H H' : Subgroup (Gamma ρ)} (h : H ≤ H') [Finite (Gamma ρ ⧸ H)]
    [DecidableEq (Gamma ρ ⧸ H)] [DecidableEq (Gamma ρ ⧸ H')] (z : Gamma ρ ⧸ H) (r : ℤ_[p]) :
    (gammaPush p h).hom.toContinuousLinearMap (Pi.single z r) =
      Pi.single (Subgroup.quotientMapOfLE h z) r := by
  classical
  funext y
  simp only [gammaPush, TopRep.hom_ofHom, ContinuousLinearMap.pi_apply,
    FunLike.coe_sum, Finset.sum_apply]
  rw [Finset.sum_eq_single z]
  · by_cases hy : Subgroup.quotientMapOfLE h z = y
    · subst hy
      simp
    · simp [hy, Ne.symm hy]
  · intro x _ hx
    split_ifs <;> simp [hx]
  · simp

/-- **Pushforward in coordinates**: `gammaPush` is `mapDomain` along the coordinate map. -/
theorem funFinsupp_gammaPush {H H' : Subgroup (Gamma ρ)} (h : H ≤ H') [Finite (Gamma ρ ⧸ H)]
    {X X' : Type*} [Finite X] [Finite X'] (β : Gamma ρ ⧸ H ≃ X) (β' : Gamma ρ ⧸ H' ≃ X')
    (π : X → X') (hπ : ∀ z, β' (Subgroup.quotientMapOfLE h z) = π (β z))
    (φ : Gamma ρ ⧸ H → ℤ_[p]) :
    funFinsupp β' ((gammaPush p h).hom.toContinuousLinearMap φ) =
      Finsupp.mapDomain π (funFinsupp β φ) := by
  classical
  have : (funFinsupp (p := p) β').toLinearMap ∘ₗ
      (gammaPush p h).hom.toContinuousLinearMap.toLinearMap =
      Finsupp.lmapDomain ℤ_[p] ℤ_[p] π ∘ₗ (funFinsupp β).toLinearMap := by
    apply LinearMap.pi_ext
    intro z r
    simp only [LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply,
      ContinuousLinearMap.coe_coe, funFinsupp_single, Finsupp.lmapDomain_apply,
      Finsupp.mapDomain_single]
    rw [gammaPush_single, funFinsupp_single, hπ]
  exact LinearMap.congr_fun this φ

/-- **The pushforward `T_n → T_{n-1}` in coordinates is `down`.** -/
theorem funFinsupp_down {ι : Type} [Fintype ι] [DecidableEq ι]
    (c : Additive (TopologicalAbelianization D) ≃+ (ι → ℤ_[p]))
    (n : ℕ) [Finite (Gamma ρ ⧸ gammaLevel ρ (p ^ n))] (φ : Gamma ρ ⧸ gammaLevel ρ (p ^ n) → ℤ_[p]) :
    funFinsupp (levelEquiv c (n - 1)) ((gammaPush p (gammaLevel_le_of_dvd (ρ := ρ)
      (pow_dvd_pow p (Nat.sub_le n 1)))).hom.toContinuousLinearMap φ) =
      SplitRank.down p ι n (funFinsupp (levelEquiv c n) φ) := by
  rw [funFinsupp_gammaPush _ (levelEquiv c n) (levelEquiv c (n - 1))
    (fun x i ↦ ZMod.castHom (pow_dvd_pow p (Nat.sub_le n 1)) _ (x i))
    (levelEquiv_quotientMapOfLE (ρ := ρ) c (Nat.sub_le n 1))]
  rfl

end Compat

section LamAct

variable {D : Type} [Group D] [TopologicalSpace D] [IsTopologicalGroup D]
  {G : Type} [Group G] {ρ : G →* ContinuousOut D}
  {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι]
  (c : Additive (TopologicalAbelianization D) ≃+ (ι → ℤ_[p]))
  (hT : ∀ n : ℕ, IsOpen (powSubgroup (TopologicalAbelianization D) (p ^ n) :
    Set (TopologicalAbelianization D)))

/-- The congruence kernel of level `n` of `Γ_coord`, pulled back to `Γ`. -/
abbrev congruenceComap (n : ℕ) : OpenNormalSubgroup (Gamma ρ) :=
  (SplitRank.congruence (coordHom (ρ := ρ) c).range n).comap (coordEquiv c).toMonoidHom
    (continuous_coordEquiv c hT)

theorem congruenceComap_le (n : ℕ) :
    (congruenceComap c hT n).toSubgroup ≤ gammaLevel ρ (p ^ n) := by
  intro γ hγ
  have h : SplitRank.reduceMatrix (coordHom (ρ := ρ) c).range n (coordEquiv c γ) = 1 := hγ
  change (PadicInt.toZModPow n).mapMatrix
    ((coordEquiv c γ : (Matrix (ι ⊕ Unit) (ι ⊕ Unit) ℤ_[p])ˣ) : Matrix (ι ⊕ Unit) (ι ⊕ Unit) ℤ_[p])
      = 1 at h
  rw [coordEquiv_apply, coordHom_val, RingHom.mapMatrix_apply, fromBlocks_map,
    ← fromBlocks_one] at h
  obtain ⟨-, hb, -, -⟩ := fromBlocks_inj.mp h
  refine mem_powSubgroup_of_coord_mem_span c fun i ↦ (toZModPow_eq_zero_iff _).mp ?_
  simpa using congrFun (congrFun hb i) ()

/-- A point mass acts on `T_n` through its affine matrix. -/
theorem funFinsupp_quotPermAction (n : ℕ) (U : OpenNormalSubgroup (Gamma ρ))
    (hU : U.toSubgroup ≤ gammaLevel ρ (p ^ n)) (γ : Gamma ρ)
    (φ : Gamma ρ ⧸ gammaLevel ρ (p ^ n) → ℤ_[p]) :
    funFinsupp (levelEquiv c n) (quotPermAction p U hU (γ : Gamma ρ ⧸ U.toSubgroup) φ) =
      SplitRank.rho n (isAffineGroup_coord c)
        (completedGroupAlgebra.of ℤ_[p] _ (coordEquiv c γ)) (funFinsupp (levelEquiv c n) φ) := by
  classical
  have : Finite (Gamma ρ ⧸ gammaLevel ρ (p ^ n)) := Finite.of_equiv _ (levelEquiv c n).symm
  have : (funFinsupp (p := p) (levelEquiv c n)).toLinearMap ∘ₗ
      quotPermAction p U hU (γ : Gamma ρ ⧸ U.toSubgroup) =
      SplitRank.rho n (isAffineGroup_coord c) (completedGroupAlgebra.of ℤ_[p] _ (coordEquiv c γ)) ∘ₗ
        (funFinsupp (levelEquiv c n)).toLinearMap := by
    apply LinearMap.pi_ext
    intro z r
    simp only [LinearMap.coe_comp, Function.comp_apply, LinearEquiv.coe_coe, funFinsupp_single]
    rw [SplitRank.rho_of_single n _ _ (coordMatrix c γ.right)
      (replicateCol Unit (c (Additive.ofMul γ.left))) (by rw [coordEquiv_apply, coordHom_val]),
      ← levelEquiv_smul, ← funFinsupp_single]
    congr 1
    funext x
    rw [quotPermAction_mk, Pi.single_apply, Pi.single_apply]
    simp only [inv_smul_eq_iff]
  exact LinearMap.congr_fun this φ

/-- **The action of `Λ` on `T_n` in coordinates**: `lamAct` is `rho` of the transported
measure. -/
theorem funFinsupp_lamAct (n : ℕ) (U : OpenNormalSubgroup (Gamma ρ))
    (hU : U.toSubgroup ≤ gammaLevel ρ (p ^ n)) (μ : IntegralMeasure p (Gamma ρ))
    (φ : Gamma ρ ⧸ gammaLevel ρ (p ^ n) → ℤ_[p]) :
    funFinsupp (levelEquiv c n) (lamAct p U hU μ φ) =
      SplitRank.rho n (isAffineGroup_coord c) (measureMap c hT μ)
        (funFinsupp (levelEquiv c n) φ) := by
  rw [lamAct_eq p U (congruenceComap c hT n) hU (congruenceComap_le c hT n)]
  have key := linearMap_ext_of_proj (congruenceComap c hT n)
    ((funFinsupp (p := p) (levelEquiv c n)).toLinearMap ∘ₗ LinearMap.applyₗ φ ∘ₗ
      (lamAct p (congruenceComap c hT n) (congruenceComap_le c hT n)).toLinearMap)
    (LinearMap.applyₗ (funFinsupp (levelEquiv c n) φ) ∘ₗ
      (SplitRank.rho n (isAffineGroup_coord c)).toLinearMap ∘ₗ (measureMap c hT).toLinearMap)
    (fun ν hν ↦ by
      have h0 : lamAct p (congruenceComap c hT n) (congruenceComap_le c hT n) ν = 0 := by
        simp only [lamAct, IntegralMeasure.specializeQuotient, AlgHom.comp_apply, hν, map_zero]
      simp [h0])
    (fun ν hν ↦ by
      have h1 : completedGroupAlgebra.proj ℤ_[p] _ (SplitRank.congruence _ n)
          (measureMap c hT ν) = 0 :=
        (completedGroupAlgebra.proj_map_eq_zero_iff ℤ_[p] _ _ _ ν).mpr hν
      have h0 : SplitRank.rho n (isAffineGroup_coord c) (measureMap c hT ν) = 0 := by
        simp only [SplitRank.rho, IntegralMeasure.permutationSpecialization,
          IntegralMeasure.specializeQuotient, AlgHom.comp_apply, h1, map_zero]
      simp [h0])
    (fun γ ↦ by
      simp only [LinearMap.coe_comp, Function.comp_apply, AlgHom.toLinearMap_apply,
        LinearMap.applyₗ_apply_apply, LinearEquiv.coe_coe, IntegralMeasure.specializeQuotient_of,
        measureMap_of]
      exact funFinsupp_quotPermAction c n _ _ γ φ)
  exact LinearMap.congr_fun key μ

end LamAct

end SectionConjecture.PartI.GammaCoordinates
