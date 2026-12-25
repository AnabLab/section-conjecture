import SectionConjecture.PartI.MetroClassesEdge
import TauCeti.RepresentationTheory.Homological.ContCohomology.Shapiro.Basic
import TauCeti.RepresentationTheory.Homological.ContCohomology.Corestriction.Trace.DegreeOne
import TauCeti.Data.ZMod.TrivialAction
import SectionConjecture.Standard.CorTransfer

/-!
# Shapiro's lemma for the level coefficients

The coefficients `V(H, m) = H¹(incl Δ, ℤ/p^m[Γ/H](1))` of `levelEdgeCoeffs` (draft §5,
splitglobal.tex l.141–143, "Here we use Shapiro on the geometric group", and l.174–178 for the
local levels `T_{b,n}`). Let `H ≤ Γ = T ⋊ G` contain `G`. The geometric group `incl Δ` acts on
`Γ/H` through the translations by `T`, hence transitively, and the stabilizer of the origin is
`Δ_H = {δ ∈ incl Δ | s(δ) ∈ H}`. The twist `χ` is trivial on `incl Δ`. So `ℤ/p^m[Γ/H](1)` is,
as a module over `incl Δ`, coinduced from the trivial `Δ_H`-module `ℤ/p^m`, and Shapiro's lemma
gives

`V(H, m) ≅ H¹(Δ_H, ℤ/p^m) = Hom_cont(Δ_H, ℤ/p^m)`.

* `levelStab s H`: the stabilizer `Δ_H`, an open subgroup of `incl Δ` for open `H`.
* `exists_toGammaHom_inv_mk_eq`: `incl Δ` acts transitively on `Γ/H`.
* `levelModCoindEquiv`: `ℤ/p^m[Γ/H](1) ≃ Coind_{Δ_H}^{incl Δ} ℤ/p^m`, `φ ↦ (δ ↦ φ(s(δ)⁻¹ H))`,
  equivariant for `incl Δ` (`levelModCoindEquiv_smul`).
* `levelShapiro`: `V(H, m) ≃+ Hom_cont(Δ_H, ℤ/p^m)`. On the class of a cocycle `c` it is
  `δ ↦ c(δ)(H)`, the value at the origin (`levelShapiro_mk`). It commutes with the reductions
  `ℤ/p^{m'} → ℤ/p^m` (`levelShapiro_cast`).
* `levelShapiroH1_push`: for `H ≤ H'`, the pushforward `levelEdgeCoeffsPush` (sum over the fibres
  of `Γ/H → Γ/H'`) is the corestriction `levelStabCor` from `Δ_H` to `Δ_{H'}`
  (splitglobal.tex l.170–172 and l.176–178, "by trace in Shapiro"). On characters this is the
  transfer from `Δ_H` to `Δ_{H'}` (`levelShapiro_push`).
-/

noncomputable section

namespace SectionConjecture

open CategoryTheory TauCeti TauCeti.ContCohomology Foundations.HochschildSerre

open scoped Semidirect

section Stab

variable {D : Type} [Group D] [TopologicalSpace D] [IsTopologicalGroup D]
  {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {ρ : G →* ContinuousOut D}
  (s : AbelianSplitting ρ) (H : Subgroup (Gamma ρ))

/-- **The stabilizer `Δ_H` of the origin of `Γ/H`** in the geometric group `incl Δ`: the
elements whose image in `Γ` lies in `H`. For `H = gammaLevel ρ (p ^ n)` it is the geometric
fundamental group of the cover `C_n` (splitglobal.tex l.142–144). -/
def levelStab : Subgroup (geomKernel ρ) :=
  (H.comap (AbelianSplitting.toGammaHom ρ s)).subgroupOf (geomKernel ρ)

omit [IsTopologicalGroup G] in
theorem mem_levelStab (n : geomKernel ρ) :
    n ∈ levelStab s H ↔ AbelianSplitting.toGammaHom ρ s n ∈ H :=
  Iff.rfl

omit [IsTopologicalGroup G] in
/-- **`incl Δ` acts transitively on `Γ/H`** when `H` contains `G`: every coset is
`s(δ)⁻¹ H` for some `δ ∈ incl Δ`. -/
theorem exists_toGammaHom_inv_mk_eq (hHG : ∀ g : tateImage ρ, SemidirectProduct.inr g ∈ H)
    (y : Gamma ρ ⧸ H) :
    ∃ n : geomKernel ρ,
      (((AbelianSplitting.toGammaHom ρ s n)⁻¹ : Gamma ρ) : Gamma ρ ⧸ H) = y := by
  induction y using QuotientGroup.induction_on with
  | H γ =>
    obtain ⟨d, hd⟩ := QuotientGroup.mk'_surjective _ γ.left⁻¹
    refine ⟨⟨OuterPullback.incl ρ d, d, rfl⟩, ?_⟩
    rw [QuotientGroup.eq, inv_inv]
    have h : AbelianSplitting.toGammaHom ρ s (OuterPullback.incl ρ d) * γ =
        SemidirectProduct.inr γ.right := by
      change geomToGamma s d * γ = _
      rw [geomToGamma_apply]
      refine SemidirectProduct.ext ?_ ?_
      · rw [SemidirectProduct.mul_left, SemidirectProduct.left_inl, SemidirectProduct.right_inl,
          map_one, MulAut.one_apply, SemidirectProduct.left_inr]
        change QuotientGroup.mk' _ d * γ.left = 1
        rw [hd, inv_mul_cancel]
      · rw [SemidirectProduct.mul_right, SemidirectProduct.right_inl, one_mul,
          SemidirectProduct.right_inr]
    rw [h]
    exact hHG _

omit [TopologicalSpace G] [IsTopologicalGroup G] in
/-- An element of `incl Δ` has trivial twist. -/
theorem proj_eq_one_of_mem_geomKernel (n : geomKernel ρ) : OuterPullback.proj ρ n = 1 := by
  obtain ⟨_, d, rfl⟩ := n
  exact OuterPullback.proj_incl ρ d

end Stab

section Coind

variable {D : Type} [Group D] [TopologicalSpace D] [IsTopologicalGroup D]
  {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {ρ : G →* ContinuousOut D}
  (p : ℕ) [Fact p.Prime] (s : AbelianSplitting ρ) (χ : G →* ℤ_[p]ˣ) (H : Subgroup (Gamma ρ))
  (m : ℕ)

/-- The trivial action of `Δ_H` on `ℤ/p^m`. -/
abbrev levelStabTrivial : DistribMulAction (levelStab s H) (ZMod (p ^ m)) :=
  trivialZModAction (p ^ m) (levelStab s H)

attribute [local instance] levelStabTrivial

instance levelStabTrivial_continuousSMul : ContinuousSMul (levelStab s H) (ZMod (p ^ m)) :=
  ⟨continuous_snd⟩

omit [IsTopologicalGroup G] in
/-- The value `φ(s(δ)⁻¹ H)` does not change under `δ ↦ u δ` for `u ∈ Δ_H`. -/
theorem toFun_mk_inv_mul (φ : LevelMod p s χ H m) {u : geomKernel ρ} (hu : u ∈ levelStab s H)
    (n : geomKernel ρ) :
    LevelMod.toFun p s χ H m φ
        (((AbelianSplitting.toGammaHom ρ s (u * n : geomKernel ρ))⁻¹ : Gamma ρ) : Gamma ρ ⧸ H) =
      LevelMod.toFun p s χ H m φ
        (((AbelianSplitting.toGammaHom ρ s n)⁻¹ : Gamma ρ) : Gamma ρ ⧸ H) := by
  congr 1
  refine QuotientGroup.eq.mpr ?_
  have hu' := (mem_levelStab s H u).mp hu
  simpa [mul_assoc] using hu'

theorem isLocallyConstant_toFun_mk_inv (hρ : Continuous ρ) (hH : IsOpen (H : Set (Gamma ρ)))
    (φ : LevelMod p s χ H m) :
    IsLocallyConstant fun n : geomKernel ρ ↦ LevelMod.toFun p s χ H m φ
      (((AbelianSplitting.toGammaHom ρ s n)⁻¹ : Gamma ρ) : Gamma ρ ⧸ H) := by
  have hcont : Continuous fun n : geomKernel ρ ↦ AbelianSplitting.toGammaHom ρ s n :=
    (AbelianSplitting.continuous_toGammaHom ρ s hρ).comp continuous_subtype_val
  intro t
  refine isOpen_iff_forall_mem_open.mpr fun n hn ↦ ?_
  refine ⟨(fun x ↦ x * n⁻¹) ⁻¹' (levelStab s H : Set (geomKernel ρ)), fun x hx ↦ ?_,
    ((hH.preimage hcont).preimage (continuous_mul_const n⁻¹)), by simp⟩
  have h := toFun_mk_inv_mul p s χ H m φ hx n
  rw [inv_mul_cancel_right] at h
  simpa [Set.mem_preimage, h] using hn

/-- The map `ℤ/p^m[Γ/H](1) → Coind_{Δ_H}^{incl Δ} ℤ/p^m`, `φ ↦ (δ ↦ φ(s(δ)⁻¹ H))`. -/
def levelModToCoind (hρ : Continuous ρ) (hH : IsOpen (H : Set (Gamma ρ)))
    (φ : LevelMod p s χ H m) : DiscreteCoind (geomKernel ρ) (levelStab s H) (ZMod (p ^ m)) :=
  DiscreteCoind.mk _ _ _ (fun n ↦ LevelMod.toFun p s χ H m φ
      (((AbelianSplitting.toGammaHom ρ s n)⁻¹ : Gamma ρ) : Gamma ρ ⧸ H))
    (isLocallyConstant_toFun_mk_inv p s χ H m hρ hH φ)
    fun u n ↦ toFun_mk_inv_mul p s χ H m φ u.2 n

theorem levelModToCoind_apply (hρ : Continuous ρ) (hH : IsOpen (H : Set (Gamma ρ)))
    (φ : LevelMod p s χ H m) (n : geomKernel ρ) :
    levelModToCoind p s χ H m hρ hH φ n = LevelMod.toFun p s χ H m φ
      (((AbelianSplitting.toGammaHom ρ s n)⁻¹ : Gamma ρ) : Gamma ρ ⧸ H) :=
  rfl

/-- `levelModToCoind` as an additive map. -/
def levelModToCoindHom (hρ : Continuous ρ) (hH : IsOpen (H : Set (Gamma ρ))) :
    LevelMod p s χ H m →+ DiscreteCoind (geomKernel ρ) (levelStab s H) (ZMod (p ^ m)) where
  toFun := levelModToCoind p s χ H m hρ hH
  map_zero' := DiscreteCoind.ext fun _ ↦ rfl
  map_add' _ _ := DiscreteCoind.ext fun _ ↦ rfl

theorem bijective_levelModToCoind (hρ : Continuous ρ) (hH : IsOpen (H : Set (Gamma ρ)))
    (hHG : ∀ g : tateImage ρ, SemidirectProduct.inr g ∈ H) :
    Function.Bijective (levelModToCoindHom p s χ H m hρ hH) := by
  classical
  constructor
  · refine (injective_iff_map_eq_zero _).2 fun φ hφ ↦ ?_
    funext y
    obtain ⟨n, rfl⟩ := exists_toGammaHom_inv_mk_eq s H hHG y
    exact DFunLike.congr_fun hφ n
  · intro f
    choose n hn using exists_toGammaHom_inv_mk_eq s H hHG
    refine ⟨LevelMod.mk p s χ H m fun y ↦ f (n y), DiscreteCoind.ext fun x ↦ ?_⟩
    change f (n _) = f x
    have hx := hn (((AbelianSplitting.toGammaHom ρ s x)⁻¹ : Gamma ρ) : Gamma ρ ⧸ H)
    set y := n (((AbelianSplitting.toGammaHom ρ s x)⁻¹ : Gamma ρ) : Gamma ρ ⧸ H)
    have hu : y * x⁻¹ ∈ levelStab s H := by
      have := QuotientGroup.eq.mp hx
      simpa [mem_levelStab, mul_assoc] using this
    have hyx : y = ((⟨y * x⁻¹, hu⟩ : levelStab s H) : geomKernel ρ) * x := by simp
    rw [hyx, DiscreteCoind.apply_mul]
    rfl

/-- **`ℤ/p^m[Γ/H](1)` is coinduced** from the trivial `Δ_H`-module `ℤ/p^m`, as an
`incl Δ`-module (`levelModCoindEquiv_smul`), for `H ⊇ G`. -/
def levelModCoindEquiv (hρ : Continuous ρ) (hH : IsOpen (H : Set (Gamma ρ)))
    (hHG : ∀ g : tateImage ρ, SemidirectProduct.inr g ∈ H) :
    LevelMod p s χ H m ≃+ DiscreteCoind (geomKernel ρ) (levelStab s H) (ZMod (p ^ m)) :=
  AddEquiv.ofBijective _ (bijective_levelModToCoind p s χ H m hρ hH hHG)

theorem levelModCoindEquiv_apply (hρ : Continuous ρ) (hH : IsOpen (H : Set (Gamma ρ)))
    (hHG : ∀ g : tateImage ρ, SemidirectProduct.inr g ∈ H) (φ : LevelMod p s χ H m)
    (n : geomKernel ρ) :
    levelModCoindEquiv p s χ H m hρ hH hHG φ n = LevelMod.toFun p s χ H m φ
      (((AbelianSplitting.toGammaHom ρ s n)⁻¹ : Gamma ρ) : Gamma ρ ⧸ H) :=
  rfl

theorem levelModCoindEquiv_smul (hρ : Continuous ρ) (hH : IsOpen (H : Set (Gamma ρ)))
    (hHG : ∀ g : tateImage ρ, SemidirectProduct.inr g ∈ H) (n : geomKernel ρ)
    (φ : LevelMod p s χ H m) :
    levelModCoindEquiv p s χ H m hρ hH hHG (n • φ) =
      n • levelModCoindEquiv p s χ H m hρ hH hHG φ := by
  refine DiscreteCoind.ext fun x ↦ ?_
  rw [DiscreteCoind.coe_smul, levelModCoindEquiv_apply, levelModCoindEquiv_apply]
  change LevelMod.toFun p s χ H m ((n : OuterPullback ρ) • φ) _ = _
  rw [LevelMod.smul_apply, proj_eq_one_of_mem_geomKernel, map_one, Units.val_one, map_one,
    one_mul, MulAction.Quotient.smul_mk]
  congr 2
  simp [mul_inv_rev]

end Coind

section Shapiro

variable {D : Type} [Group D] [TopologicalSpace D] [IsTopologicalGroup D] [CompactSpace D]
  {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {ρ : G →* ContinuousOut D}
  [TotallyDisconnectedSpace (geomKernel ρ)]
  (p : ℕ) [Fact p.Prime] (s : AbelianSplitting ρ) (χ : G →* ℤ_[p]ˣ) (H : Subgroup (Gamma ρ))
  (m : ℕ) [Finite (Gamma ρ ⧸ H)] (hρ : Continuous ρ) (hχ : Continuous χ)
  (hH : IsOpen (H : Set (Gamma ρ))) (hHG : ∀ g : tateImage ρ, SemidirectProduct.inr g ∈ H)

attribute [local instance] levelStabTrivial

omit [IsTopologicalGroup G] [CompactSpace D] [TotallyDisconnectedSpace (geomKernel ρ)]
  [Finite (Gamma ρ ⧸ H)] in
include hρ hH in
theorem isOpen_levelStab : IsOpen (levelStab s H : Set (geomKernel ρ)) :=
  hH.preimage ((AbelianSplitting.continuous_toGammaHom ρ s hρ).comp continuous_subtype_val)

/-- **Shapiro's lemma for the level coefficients**, in cohomological form:
`V(H, m) = H¹(incl Δ, ℤ/p^m[Γ/H](1)) ≅ H¹(Δ_H, ℤ/p^m)` for an open `H ⊇ G` of finite index. -/
def levelShapiroH1 :
    (levelEdgeCoeffs p s χ H m hρ hχ hH).V ≃+ H1 (levelStab s H) (ZMod (p ^ m)) :=
  haveI := LevelMod.continuousSMul p s χ H m hρ hχ hH
  haveI := compactSpace_geomKernel ρ
  (explicitCoeff1Equiv (geomKernel ρ) (LevelMod p s χ H m)
      (levelModCoindEquiv p s χ H m hρ hH hHG) continuous_of_discreteTopology
      continuous_of_discreteTopology (levelModCoindEquiv_smul p s χ H m hρ hH hHG)).trans
    (explicitShapiro1 (geomKernel ρ) (levelStab s H) (ZMod (p ^ m))
      (Subgroup.isClosed_of_isOpen _ (isOpen_levelStab s H hρ hH)))

/-- **Shapiro's lemma for the level coefficients** (splitglobal.tex l.141–143):
`V(H, m) = H¹(incl Δ, ℤ/p^m[Γ/H](1)) ≅ Hom_cont(Δ_H, ℤ/p^m)` for an open `H ⊇ G` of finite
index. -/
def levelShapiro :
    (levelEdgeCoeffs p s χ H m hρ hχ hH).V ≃+
      Additive (ContinuousMonoidHom (levelStab s H) (Multiplicative (ZMod (p ^ m)))) :=
  (levelShapiroH1 p s χ H m hρ hχ hH hHG).trans (H1EquivOfSmulEqSelf fun _ _ ↦ rfl)

/-- **The Shapiro image of a cocycle class** is its value at the origin: `δ ↦ c(δ)(H)`. -/
theorem levelShapiro_mk [ContinuousSMul (geomKernel ρ) (LevelMod p s χ H m)]
    (c : Z1 (geomKernel ρ) (LevelMod p s χ H m)) (u : levelStab s H) :
    Multiplicative.toAdd (Additive.toMul (levelShapiro p s χ H m hρ hχ hH hHG
        (c : H1 (geomKernel ρ) (LevelMod p s χ H m))) u) =
      LevelMod.toFun p s χ H m ((c : geomKernel ρ → LevelMod p s χ H m) u)
        ((1 : Gamma ρ) : Gamma ρ ⧸ H) := by
  change LevelMod.toFun p s χ H m ((c : geomKernel ρ → LevelMod p s χ H m) u)
      (((AbelianSplitting.toGammaHom ρ s ((1 : geomKernel ρ) : OuterPullback ρ))⁻¹ : Gamma ρ) :
        Gamma ρ ⧸ H) = _
  rw [OneMemClass.coe_one, map_one, inv_one]

/-- **Shapiro commutes with the reductions** `ℤ/p^{m'} → ℤ/p^m` (`levelEdgeCoeffsCast`). -/
theorem levelShapiro_cast {m m' : ℕ} (h : m ≤ m') (v : (levelEdgeCoeffs p s χ H m' hρ hχ hH).V)
    (u : levelStab s H) :
    Multiplicative.toAdd (Additive.toMul (levelShapiro p s χ H m hρ hχ hH hHG
        ((levelEdgeCoeffsCast p s χ H hρ hχ hH h).u v)) u) =
      ZMod.castHom (pow_dvd_pow p h) (ZMod (p ^ m))
        (Multiplicative.toAdd (Additive.toMul (levelShapiro p s χ H m' hρ hχ hH hHG v) u)) := by
  have := LevelMod.continuousSMul p s χ H m hρ hχ hH
  have := LevelMod.continuousSMul p s χ H m' hρ hχ hH
  change H1 (geomKernel ρ) (LevelMod p s χ H m') at v
  induction v using QuotientAddGroup.induction_on with
  | H c =>
    change Multiplicative.toAdd (Additive.toMul (levelShapiro p s χ H m hρ hχ hH hHG
        (explicitCoeff1 (geomKernel ρ) (LevelMod p s χ H m') _ continuous_of_discreteTopology
          (c : H1 (geomKernel ρ) (LevelMod p s χ H m')))) u) = _
    rw [explicitCoeff1_mk, levelShapiro_mk, levelShapiro_mk]
    rfl

end Shapiro

section Push

variable {D : Type} [Group D] [TopologicalSpace D] [IsTopologicalGroup D] [CompactSpace D]
  {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {ρ : G →* ContinuousOut D}
  [TotallyDisconnectedSpace (geomKernel ρ)]
  (p : ℕ) [Fact p.Prime] (s : AbelianSplitting ρ) (χ : G →* ℤ_[p]ˣ) (m : ℕ)
  {H H' : Subgroup (Gamma ρ)} (h : H ≤ H') [Finite (Gamma ρ ⧸ H)] [Finite (Gamma ρ ⧸ H')]
  (hρ : Continuous ρ) (hχ : Continuous χ)
  (hH : IsOpen (H : Set (Gamma ρ))) (hH' : IsOpen (H' : Set (Gamma ρ)))
  (hHG : ∀ g : tateImage ρ, SemidirectProduct.inr g ∈ H)

attribute [local instance] levelStabTrivial

omit [CompactSpace D] [IsTopologicalGroup G] [TotallyDisconnectedSpace (geomKernel ρ)]
  [Finite (Gamma ρ ⧸ H)] [Finite (Gamma ρ ⧸ H')] in
include h in
theorem levelStab_mono : levelStab s H ≤ levelStab s H' :=
  fun _ hn ↦ h hn

/-- `Δ_H` as a subgroup of `Δ_{H'}`, for `H ≤ H'`. -/
abbrev levelStabRel : Subgroup (levelStab s H') :=
  (levelStab s H).subgroupOf (levelStab s H')

omit [CompactSpace D] [IsTopologicalGroup G] [TotallyDisconnectedSpace (geomKernel ρ)]
  [Finite (Gamma ρ ⧸ H)] [Finite (Gamma ρ ⧸ H')] in
include hρ hH in
theorem isOpen_levelStabRel : IsOpen (levelStabRel (H := H) (H' := H') s : Set (levelStab s H')) :=
  (isOpen_levelStab s H hρ hH).preimage continuous_subtype_val

/-- The identification of `Δ_H ≤ Δ_{H'}` with `Δ_H`. -/
def levelStabRelHom : levelStabRel (H := H) (H' := H') s →ₜ* levelStab s H where
  toMonoidHom := (Subgroup.subgroupOfEquivOfLe (levelStab_mono s h)).toMonoidHom
  continuous_toFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _

omit [TotallyDisconnectedSpace (geomKernel ρ)] [Finite (Gamma ρ ⧸ H)] in
include hρ hH in
theorem compactSpace_levelStab : CompactSpace (levelStab s H) :=
  haveI := compactSpace_geomKernel ρ
  isCompact_iff_compactSpace.mp
    (Subgroup.isClosed_of_isOpen _ (isOpen_levelStab s H hρ hH)).isCompact

omit [TotallyDisconnectedSpace (geomKernel ρ)] [Finite (Gamma ρ ⧸ H)] [Finite (Gamma ρ ⧸ H')] in
include hρ hH hH' in
theorem finiteIndex_levelStabRel : (levelStabRel (H := H) (H' := H') s).FiniteIndex :=
  haveI := compactSpace_levelStab (H := H') s hρ hH'
  haveI := Subgroup.quotient_finite_of_isOpen _ (isOpen_levelStabRel (H' := H') s hρ hH)
  Subgroup.finiteIndex_of_finite_quotient

/-- **Corestriction** `H¹(Δ_H, ℤ/p^m) → H¹(Δ_{H'}, ℤ/p^m)` for `H ≤ H'`: TauCeti's
`explicitCor1` for `Δ_H ≤ Δ_{H'}`. -/
def levelStabCor :
    H1 (levelStab s H) (ZMod (p ^ m)) →+ H1 (levelStab s H') (ZMod (p ^ m)) :=
  haveI := finiteIndex_levelStabRel s hρ hH hH'
  (explicitCor1 (levelStab s H') (ZMod (p ^ m)) (levelStabRel s)
      (isOpen_levelStabRel s hρ hH)).comp
    (explicitMap1 (levelStab s H) (ZMod (p ^ m)) (levelStabRel (H := H) (H' := H') s)
      (ZMod (p ^ m)) (levelStabRelHom s h) (AddMonoidHom.id _) continuous_id fun _ _ ↦ rfl)

attribute [local instance] Subgroup.fintypeQuotientOfFiniteIndex in
open scoped Classical in
omit [CompactSpace D] [IsTopologicalGroup G] [TotallyDisconnectedSpace (geomKernel ρ)]
  [Fact p.Prime] [Finite (Gamma ρ ⧸ H')] in
include hHG in
/-- `g ↦ s(g) H` is a bijection from `Δ_{H'}/Δ_H` onto the fibre of `Γ/H → Γ/H'` over the
origin, so summing over either gives the same. -/
theorem sum_quotient_levelStabRel [(levelStabRel (H := H) (H' := H') s).FiniteIndex]
    (φ : Gamma ρ ⧸ H → ZMod (p ^ m)) :
    ∑ x : levelStab s H' ⧸ levelStabRel (H := H) (H' := H') s,
        φ ((AbelianSplitting.toGammaHom ρ s
          (((x.out : levelStab s H') : geomKernel ρ) : OuterPullback ρ) : Gamma ρ) :
            Gamma ρ ⧸ H) =
      letI := Fintype.ofFinite (Gamma ρ ⧸ H)
      ∑ y, if Subgroup.quotientMapOfLE h y = ((1 : Gamma ρ) : Gamma ρ ⧸ H') then φ y else 0 := by
  let := Fintype.ofFinite (Gamma ρ ⧸ H)
  rw [← Finset.sum_filter]
  set ψ : levelStab s H' ⧸ levelStabRel (H := H) (H' := H') s → Gamma ρ ⧸ H := fun x ↦
    ((AbelianSplitting.toGammaHom ρ s
      (((x.out : levelStab s H') : geomKernel ρ) : OuterPullback ρ) : Gamma ρ) : Gamma ρ ⧸ H)
    with hψ
  have hinj : Function.Injective ψ := by
    intro a b hab
    rw [← QuotientGroup.out_eq' a, ← QuotientGroup.out_eq' b]
    refine QuotientGroup.eq.mpr ?_
    have h1 := QuotientGroup.eq.mp hab
    change ((a.out⁻¹ * b.out : levelStab s H') : geomKernel ρ) ∈ levelStab s H
    rw [mem_levelStab]
    simpa using h1
  rw [← Finset.sum_image fun a _ b _ hab ↦ hinj hab]
  congr 1
  ext y
  simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_filter]
  constructor
  · rintro ⟨x, rfl⟩
    rw [hψ, Subgroup.quotientMapOfLE_apply_mk, QuotientGroup.eq, mul_one]
    exact inv_mem x.out.2
  · intro hy
    obtain ⟨n, rfl⟩ := exists_toGammaHom_inv_mk_eq s H hHG y
    rw [Subgroup.quotientMapOfLE_apply_mk, QuotientGroup.eq, inv_inv, mul_one] at hy
    have hg : n⁻¹ ∈ levelStab s H' := by
      rw [mem_levelStab, Subgroup.coe_inv, map_inv]
      exact inv_mem hy
    refine ⟨QuotientGroup.mk ⟨n⁻¹, hg⟩, ?_⟩
    rw [hψ]
    refine QuotientGroup.eq.mpr ?_
    have h1 := QuotientGroup.eq.mp (QuotientGroup.out_eq' (QuotientGroup.mk ⟨n⁻¹, hg⟩ :
      levelStab s H' ⧸ levelStabRel (H := H) (H' := H') s))
    rw [Subgroup.mem_subgroupOf, mem_levelStab] at h1
    simpa [map_inv] using h1

/-- Restriction of `ℤ/p^m[Γ/H](1)` to the fibre of `Γ/H → Γ/H'` over the origin, as the coinduced
module `Coind_{Δ_H}^{Δ_{H'}} ℤ/p^m`: `φ ↦ (g ↦ φ(s(g)⁻¹ H))`. -/
def levelModToRelCoind (φ : LevelMod p s χ H m) :
    DiscreteCoind (levelStab s H') (levelStabRel (H := H) (H' := H') s) (ZMod (p ^ m)) :=
  DiscreteCoind.mk _ _ _ (fun g ↦ LevelMod.toFun p s χ H m φ
      (((AbelianSplitting.toGammaHom ρ s ((g : geomKernel ρ) : OuterPullback ρ))⁻¹ : Gamma ρ) :
        Gamma ρ ⧸ H))
    ((isLocallyConstant_toFun_mk_inv p s χ H m hρ hH φ).comp_continuous continuous_subtype_val)
    fun u g ↦ toFun_mk_inv_mul p s χ H m φ u.2 (g : geomKernel ρ)

/-- `levelModToRelCoind` as a map of `Δ_{H'}`-modules. -/
def levelModToRelCoindHom :
    LevelMod p s χ H m →+[levelStab s H']
      DiscreteCoind (levelStab s H') (levelStabRel (H := H) (H' := H') s) (ZMod (p ^ m)) where
  toFun := levelModToRelCoind p s χ m hρ hH
  map_zero' := DiscreteCoind.ext fun _ ↦ rfl
  map_add' _ _ := DiscreteCoind.ext fun _ ↦ rfl
  map_smul' g φ := by
    refine DiscreteCoind.ext fun x ↦ ?_
    rw [DiscreteCoind.coe_smul]
    change LevelMod.toFun p s χ H m (((g : geomKernel ρ) : OuterPullback ρ) • φ) _ = _
    rw [LevelMod.smul_apply, proj_eq_one_of_mem_geomKernel, map_one, Units.val_one, map_one,
      one_mul, MulAction.Quotient.smul_mk]
    congr 2
    simp [mul_inv_rev]

attribute [local instance] Subgroup.fintypeQuotientOfFiniteIndex in
/-- **Pushforward is corestriction under Shapiro** (splitglobal.tex l.176–178, "The coefficient
map `π_{n,*}` corresponds to norm on the geometric middle group by trace in Shapiro", and
l.170–172 for the global levels): for `H ≤ H'`, the sum over the fibres `levelEdgeCoeffsPush`
is carried to the corestriction from `Δ_H` to `Δ_{H'}`. -/
theorem levelShapiroH1_push (v : (levelEdgeCoeffs p s χ H m hρ hχ hH).V) :
    levelShapiroH1 p s χ H' m hρ hχ hH' (fun g ↦ h (hHG g))
        ((levelEdgeCoeffsPush p s χ m h hρ hχ hH hH').u v) =
      levelStabCor p s m h hρ hH hH' (levelShapiroH1 p s χ H m hρ hχ hH hHG v) := by
  have := LevelMod.continuousSMul p s χ H m hρ hχ hH
  have := LevelMod.continuousSMul p s χ H' m hρ hχ hH'
  have := compactSpace_geomKernel ρ
  have := compactSpace_levelStab (H := H') s hρ hH'
  have := finiteIndex_levelStabRel s hρ hH hH'
  change H1 (geomKernel ρ) (LevelMod p s χ H m) at v
  induction v using QuotientAddGroup.induction_on with
  | H c =>
    let y := explicitMap1 (geomKernel ρ) (LevelMod p s χ H m) (levelStab s H')
      (DiscreteCoind (levelStab s H') (levelStabRel (H := H) (H' := H') s) (ZMod (p ^ m)))
      (ContinuousMonoidHom.subgroupSubtype (levelStab s H'))
      (levelModToRelCoindHom p s χ m hρ hH).toAddMonoidHom continuous_of_discreteTopology
      (fun g φ ↦ (levelModToRelCoindHom p s χ m hρ hH).map_smul g φ) (c : H1 _ _)
    have hC : explicitMap1 (levelStab s H) (ZMod (p ^ m)) (levelStabRel (H := H) (H' := H') s)
        (ZMod (p ^ m)) (levelStabRelHom s h) (AddMonoidHom.id _) continuous_id (fun _ _ ↦ rfl)
        (levelShapiroH1 p s χ H m hρ hχ hH hHG (c : H1 _ _)) =
        explicitShapiroMap1 (levelStab s H') (levelStabRel (H := H) (H' := H') s)
          (ZMod (p ^ m)) y :=
      congrArg QuotientAddGroup.mk (Subtype.ext (funext fun u ↦ rfl))
    have hD := DFunLike.congr_fun (explicitCor1_comp_explicitShapiroMap1_eq_explicitCoeff1_trace
      (G := levelStab s H') (M := ZMod (p ^ m)) (U := levelStabRel (H := H) (H' := H') s)
      (isOpen_levelStabRel s hρ hH)) y
    refine Eq.trans ?_ ((congrArg (explicitCor1 (levelStab s H') (ZMod (p ^ m))
      (levelStabRel (H := H) (H' := H') s) (isOpen_levelStabRel s hρ hH)) hC).trans hD).symm
    refine congrArg QuotientAddGroup.mk (Subtype.ext (funext fun u ↦ ?_))
    classical
    change fiberSum p m h (LevelMod.toFun p s χ H m
        ((c : geomKernel ρ → LevelMod p s χ H m) (u : geomKernel ρ)))
        (((AbelianSplitting.toGammaHom ρ s ((1 : geomKernel ρ) : OuterPullback ρ))⁻¹ : Gamma ρ) :
          Gamma ρ ⧸ H') =
      DiscreteCoind.trace (levelStab s H') (levelStabRel (H := H) (H' := H') s) (ZMod (p ^ m))
        (levelModToRelCoind p s χ m hρ hH
          ((c : geomKernel ρ → LevelMod p s χ H m) (u : geomKernel ρ)))
    rw [OneMemClass.coe_one, map_one, inv_one, fiberSum_apply, DiscreteCoind.trace_apply,
      ← sum_quotient_levelStabRel (p := p) (s := s) (m := m) (h := h) (hHG := hHG)]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    change _ = LevelMod.toFun p s χ H m
      ((c : geomKernel ρ → LevelMod p s χ H m) (u : geomKernel ρ))
      (((AbelianSplitting.toGammaHom ρ s
        ((((x.out⁻¹ : levelStab s H') : geomKernel ρ) : OuterPullback ρ)))⁻¹ : Gamma ρ) :
          Gamma ρ ⧸ H)
    rw [InvMemClass.coe_inv, InvMemClass.coe_inv, map_inv, inv_inv]

/-- **Pushforward is the transfer of characters under Shapiro**: for `H ≤ H'`, the Shapiro
character of `levelEdgeCoeffsPush v` is the transfer from `Δ_H` to `Δ_{H'}` of that of `v`
(`levelShapiroH1_push`, and corestriction with trivial coefficients is the transfer,
`Standard.toMul_H1EquivOfSmulEqSelf_explicitCor1`). -/
theorem levelShapiro_push (v : (levelEdgeCoeffs p s χ H m hρ hχ hH).V) (σ : levelStab s H') :
    haveI := finiteIndex_levelStabRel s hρ hH hH'
    Additive.toMul (levelShapiro p s χ H' m hρ hχ hH' (fun g ↦ h (hHG g))
        ((levelEdgeCoeffsPush p s χ m h hρ hχ hH hH').u v)) σ =
      ((Additive.toMul (levelShapiro p s χ H m hρ hχ hH hHG v)).toMonoidHom.comp
        (levelStabRelHom s h).toMonoidHom).transfer σ := by
  have := finiteIndex_levelStabRel s hρ hH hH'
  have hcor : ∀ x, levelStabCor p s m h hρ hH hH' x =
      explicitCor1 (levelStab s H') (ZMod (p ^ m)) (levelStabRel s) (isOpen_levelStabRel s hρ hH)
        (explicitMap1 (levelStab s H) (ZMod (p ^ m)) (levelStabRel (H := H) (H' := H') s)
          (ZMod (p ^ m)) (levelStabRelHom s h) (AddMonoidHom.id _) continuous_id
          (fun _ _ ↦ rfl) x) := fun _ ↦ rfl
  rw [levelShapiro, AddEquiv.trans_apply, levelShapiroH1_push, hcor,
    Standard.toMul_H1EquivOfSmulEqSelf_explicitCor1 (fun _ _ ↦ rfl) _ (isOpen_levelStabRel s hρ hH)]
  refine congrArg (fun ϕ ↦ MonoidHom.transfer ϕ σ) (MonoidHom.ext fun y ↦ ?_)
  exact Standard.toMul_H1EquivOfSmulEqSelf_explicitMap1 (by intros; rfl) (by intros; rfl) _ _ _ _
    _ y

end Push

end SectionConjecture

end
