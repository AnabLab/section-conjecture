import SectionConjecture.PartI.MetroClassesMod
import TauCeti.RepresentationTheory.Homological.ContCohomology.Cup.Cohomology

/-!
# The local group `Γ_v` and the local pairing at finite level

Draft §5, splitglobal.tex l.115–116 and l.378–426: for a place `v`, the local outer action is
`ρ_v = ρ ∘ ι` for the decomposition map `ι : G_k → G`, with local group `Π_v = OuterPullback ρ_v`
and local quotient `Γ_v = Gamma ρ_v`. This file holds the layer shared by steps P3 (#708),
P4 (#709) and L5 (#718), for any `ι : G' →* G`:

* `gammaComap ρ ι : Γ_v → Γ`, the identity on `T` and the inclusion of the images in `Aut T`;
  `gammaComapONS ρ ι U`, the preimage of an open normal subgroup `U ≤ Γ`, and
  `gammaComapQuot ρ ι U : Γ_v/U_v → Γ/U`.
* `OuterPullback.comapHom ρ ι hι : Π_v → Π`, as a continuous homomorphism.
* `AbelianSplitting.comap s ι hι`: the splitting `Π → T ⋊ G` composed with `Π_v → Π`, a
  splitting of `Π_v`; `gammaComap_toGammaHom`: the two splittings are compatible.
* `intTwistRep ρ p χ e`: the representation `ℤ_p(χ^e)` of `Π`.
* `dotLevel ι hι p s χ U x`: the coefficient at `x ∈ Γ/U` of the pairing
  `ℤ_p[Γ_v/U_v](1) × ℤ_p[Γ/U](1) → ℤ_p[Γ/U](2)`, `(δ_α, δ_β) ↦ δ_{α⁻¹β}` (l.414–420), a pairing
  of representations of `Π_v` with values in `ℤ_p(2)`: `(φ, ψ) ↦ ∑_α φ(α) ψ(α x)`.
-/

noncomputable section

namespace SectionConjecture

open CategoryTheory TauCeti Standard ContRepresentation PartI

open scoped Semidirect

/-- Left translation on `Γ/U` commutes with right multiplication. -/
theorem smul_mul_quotient {Γ : Type*} [Group Γ] (U : Subgroup Γ) [U.Normal] (γ : Γ)
    (a x : Γ ⧸ U) : γ • (a * x) = (γ • a) * x := by
  induction a using QuotientGroup.induction_on with
  | H a =>
    induction x using QuotientGroup.induction_on with
    | H x => exact congrArg QuotientGroup.mk (mul_assoc γ a x).symm

section Comap

variable {D : Type} [Group D] [TopologicalSpace D] [IsTopologicalGroup D]
  {G : Type} [Group G] (ρ : G →* ContinuousOut D) {G' : Type} [Group G'] (ι : G' →* G)

theorem tateImage_comp_le : tateImage (ρ.comp ι) ≤ tateImage ρ := by
  rintro _ ⟨g, rfl⟩
  exact ⟨ι g, rfl⟩

/-- **The map `Γ_v → Γ`** for the outer action `ρ ∘ ι`: the identity on `T`, and the inclusion
of the images `im(G' → Aut T) ≤ im(G → Aut T)`. -/
def gammaComap : Gamma (ρ.comp ι) →* Gamma ρ :=
  SemidirectProduct.map (MonoidHom.id _) (Subgroup.inclusion (tateImage_comp_le ρ ι))
    fun _ ↦ rfl

@[simp]
theorem gammaComap_left (γ : Gamma (ρ.comp ι)) : (gammaComap ρ ι γ).left = γ.left :=
  rfl

theorem continuous_gammaComap : Continuous (gammaComap ρ ι) :=
  SemidirectTop.continuous_iff.mpr ⟨SemidirectTop.continuous_left,
    (continuous_subtype_val.comp SemidirectTop.continuous_right).subtype_mk _⟩

/-- The preimage in `Γ_v` of an open normal subgroup of `Γ`: TauCeti's
`OpenNormalSubgroup.comap` along `gammaComap`, so that `mem_comap`, `toSubgroup_comap`,
`comap_comap` and `continuous_mk_comap` apply to it. -/
abbrev gammaComapONS (U : OpenNormalSubgroup (Gamma ρ)) : OpenNormalSubgroup (Gamma (ρ.comp ι)) :=
  U.comap (gammaComap ρ ι) (continuous_gammaComap ρ ι)

/-- The injection `Γ_v/U_v → Γ/U` induced by `gammaComap`. -/
def gammaComapQuot (U : OpenNormalSubgroup (Gamma ρ)) :
    Gamma (ρ.comp ι) ⧸ (gammaComapONS ρ ι U).toSubgroup →* Gamma ρ ⧸ U.toSubgroup :=
  QuotientGroup.map _ _ (gammaComap ρ ι) le_rfl

theorem gammaComapQuot_injective (U : OpenNormalSubgroup (Gamma ρ)) :
    Function.Injective (gammaComapQuot ρ ι U) :=
  TauCeti.QuotientGroup.map_injective_of_eq_comap (gammaComap ρ ι) U.toSubgroup rfl

@[simp]
theorem gammaComapQuot_mk (U : OpenNormalSubgroup (Gamma ρ)) (a : Gamma (ρ.comp ι)) :
    gammaComapQuot ρ ι U (QuotientGroup.mk a) = QuotientGroup.mk (gammaComap ρ ι a) :=
  rfl

theorem gammaComapQuot_smul (U : OpenNormalSubgroup (Gamma ρ)) (γ : Gamma (ρ.comp ι))
    (α : Gamma (ρ.comp ι) ⧸ (gammaComapONS ρ ι U).toSubgroup) :
    gammaComapQuot ρ ι U (γ • α) = gammaComap ρ ι γ • gammaComapQuot ρ ι U α := by
  induction α using QuotientGroup.induction_on with
  | H α => rfl

/-- The dot product of functions on `Γ_v/U_v` and on `Γ/U`, along an equivariant map
`q : Γ_v/U_v → Γ/U`, is invariant under simultaneous translation. -/
theorem sum_smul_mul_smul {R Γv Γ : Type} [CommRing R] [Group Γv] [Group Γ] {Uv : Subgroup Γv}
    {U : Subgroup Γ} [Fintype (Γv ⧸ Uv)] (q : Γv ⧸ Uv → Γ ⧸ U) (f : Γv →* Γ)
    (hq : ∀ γ α, q (γ • α) = f γ • q α) (γ : Γv) (c : R) (φ : Γv ⧸ Uv → R) (ψ : Γ ⧸ U → R) :
    ∑ α, (c • φ (γ⁻¹ • α)) * (c • ψ ((f γ)⁻¹ • q α)) = (c * c) • ∑ α, φ α * ψ (q α) := by
  rw [Finset.smul_sum]
  refine Fintype.sum_equiv (MulAction.toPerm γ⁻¹) _ _ fun α ↦ ?_
  rw [MulAction.toPerm_apply, ← map_inv, ← hq]
  simp only [smul_eq_mul]
  ring

end Comap

section Splitting

variable {D : Type} [Group D] [TopologicalSpace D] [IsTopologicalGroup D]
  {G : Type} [Group G] [TopologicalSpace G] {ρ : G →* ContinuousOut D}
  {G' : Type} [Group G'] [TopologicalSpace G'] (ι : G' →* G)

variable (ρ) in
/-- **The map `Π_v → Π`** of the pullback along a continuous `ι : G' →* G`, as a continuous
homomorphism. -/
def OuterPullback.comapHom (hι : Continuous ι) : OuterPullback (ρ.comp ι) →ₜ* OuterPullback ρ :=
  { OuterPullback.comap ρ ι with continuous_toFun := OuterPullback.continuous_comap ρ ι hι }

@[simp]
theorem OuterPullback.comapHom_apply (hι : Continuous ι) (x : OuterPullback (ρ.comp ι)) :
    OuterPullback.comapHom ρ ι hι x = OuterPullback.comap ρ ι x :=
  rfl

/-- **The splitting restricted to `Π_v`** (draft §5, splitglobal.tex l.115–116): the splitting
`Π → T ⋊ G` composed with `Π_v → Π`, with second component the projection `Π_v → G'`. -/
def AbelianSplitting.comap (s : AbelianSplitting ρ) (hι : Continuous ι) :
    AbelianSplitting (ρ.comp ι) where
  toHom :=
    { toFun := fun x ↦ ⟨(s.toHom (OuterPullback.comap ρ ι x)).left, OuterPullback.proj _ x⟩
      map_one' := by
        refine SemidirectProduct.ext ?_ ?_
        · simp
        · simp
      map_mul' := fun x y ↦ by
        refine SemidirectProduct.ext ?_ ?_
        · simp only [map_mul, SemidirectProduct.mul_left, AbelianSplitting.right_toHom,
            OuterPullback.proj_comap]
          rfl
        · simp }
  continuous_toHom := SemidirectTop.continuous_iff.mpr
    ⟨(SemidirectTop.continuous_left.comp
      (s.continuous_toHom.comp (OuterPullback.continuous_comap ρ ι hι)) :
        Continuous fun x ↦ (s.toHom (OuterPullback.comap ρ ι x)).left),
      OuterPullback.continuous_proj _⟩
  rightHom_comp := rfl
  comp_incl := by
    ext d
    · simp only [MonoidHom.coe_mk, OneHom.coe_mk, MonoidHom.coe_comp, Function.comp_apply,
        OuterPullback.comap_incl, AbelianSplitting.toHom_incl, SemidirectProduct.left_inl]
      rfl
    · exact OuterPullback.proj_incl _ d

/-- `Γ_v → Γ` is compatible with the splittings of `Π_v` and `Π`. -/
theorem gammaComap_toGammaHom (s : AbelianSplitting ρ) (hι : Continuous ι)
    (x : OuterPullback (ρ.comp ι)) :
    gammaComap ρ ι (AbelianSplitting.toGammaHom (ρ.comp ι) (s.comap ι hι) x) =
      AbelianSplitting.toGammaHom ρ s (OuterPullback.comap ρ ι x) := by
  refine SemidirectProduct.ext rfl (Subtype.ext ?_)
  change outerAb D (ρ (ι (OuterPullback.proj _ x))) =
    outerAb D (ρ (s.toHom (OuterPullback.comap ρ ι x)).right)
  rw [AbelianSplitting.right_toHom, OuterPullback.proj_comap]

end Splitting

section Pairing

variable {D : Type} [Group D] [TopologicalSpace D] [IsTopologicalGroup D]
  {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {ρ : G →* ContinuousOut D}
  {G' : Type} [Group G'] [TopologicalSpace G'] [IsTopologicalGroup G']
  (ι : G' →* G) (hι : Continuous ι) (p : ℕ) [Fact p.Prime] (s : AbelianSplitting ρ)
  (χ : G →* ℤ_[p]ˣ)

variable (ρ) in
/-- The representation `ℤ_p(χ^e)` of `Π`. For `e = 2` and the cyclotomic `χ` it is `ℤ_p(2)`. -/
abbrev intTwistRep (e : ℕ) : TopRep ℤ_[p] (OuterPullback ρ) :=
  twistRep ((χ ^ e).comp (OuterPullback.proj ρ)) (trivialRep ℤ_[p] ℤ_[p] (OuterPullback ρ))

variable [∀ U : OpenNormalSubgroup (Gamma (ρ.comp ι)), Finite (Gamma (ρ.comp ι) ⧸ U.toSubgroup)]

open scoped Classical in
/-- **The coefficient at `x ∈ Γ/U` of the pairing** `ℤ_p[Γ_v/U_v](1) × ℤ_p[Γ/U](1) → ℤ_p[Γ/U](2)`,
`(δ_α, δ_β) ↦ δ_{α⁻¹β}` (draft §5, splitglobal.tex l.414–420), as a pairing of representations
of `Π_v` with values in `ℤ_p(2)`: `(φ, ψ) ↦ ∑_α φ(α) ψ(α x)`, where `α x` is the product in `Γ/U`
of the image of `α ∈ Γ_v/U_v` and `x`. "This is invariant under simultaneous left translations.
The target has trivial action apart from twist `(2)`." At `x = 1` it is the regular dot product
`∑_α φ(α) ψ(ᾱ)` along `Γ_v/U_v ↪ Γ/U`, where `ᾱ` is the image of `α`. -/
def dotLevel (U : OpenNormalSubgroup (Gamma ρ)) (x : Gamma ρ ⧸ U.toSubgroup) :
    TopPairing (twistPermRep p (s.comap ι hι) (χ.comp ι) (gammaComapONS ρ ι U).toSubgroup)
      (TopRep.res (OuterPullback.comapHom ρ ι hι : OuterPullback (ρ.comp ι) →* OuterPullback ρ)
        (twistPermRep p s χ U.toSubgroup))
      (intTwistRep (ρ.comp ι) p (χ.comp ι) 2) :=
  letI := Fintype.ofFinite (Gamma (ρ.comp ι) ⧸ (gammaComapONS ρ ι U).toSubgroup)
  { bil := LinearMap.mk₂ ℤ_[p]
      (fun (φ : Gamma (ρ.comp ι) ⧸ (gammaComapONS ρ ι U).toSubgroup → ℤ_[p])
        (ψ : Gamma ρ ⧸ U.toSubgroup → ℤ_[p]) ↦ ∑ α, φ α * ψ (gammaComapQuot ρ ι U α * x))
      (fun φ φ' ψ ↦ by simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib])
      (fun c φ ψ ↦ by simp only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc])
      (fun φ ψ ψ' ↦ by simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib])
      (fun c φ ψ ↦ by
        simp only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring)
    cont := by
      refine continuous_finsetSum _ fun α _ ↦ ?_
      exact ((continuous_apply α).comp continuous_fst).mul
        ((continuous_apply _).comp continuous_snd)
    equivariant := fun g φ ψ ↦ by
      have key := sum_smul_mul_smul (fun α ↦ gammaComapQuot ρ ι U α * x) (gammaComap ρ ι)
        (fun γ α ↦ by rw [gammaComapQuot_smul, smul_mul_quotient])
        (AbelianSplitting.toGammaHom (ρ.comp ι) (s.comap ι hι) g)
        ((χ (ι (OuterPullback.proj (ρ.comp ι) g)) : ℤ_[p]ˣ) : ℤ_[p]) φ ψ
      beta_reduce at key
      change ∑ α, (((χ (ι (OuterPullback.proj (ρ.comp ι) g)) : ℤ_[p]ˣ) : ℤ_[p]) •
            φ ((AbelianSplitting.toGammaHom (ρ.comp ι) (s.comap ι hι) g)⁻¹ • α)) *
          (((χ (OuterPullback.proj ρ (OuterPullback.comap ρ ι g)) : ℤ_[p]ˣ) : ℤ_[p]) •
            ψ ((AbelianSplitting.toGammaHom ρ s (OuterPullback.comap ρ ι g))⁻¹ •
              (gammaComapQuot ρ ι U α * x))) =
        ((((χ.comp ι) ^ 2) (OuterPullback.proj (ρ.comp ι) g) : ℤ_[p]ˣ) : ℤ_[p]) •
          ∑ α, φ α * ψ (gammaComapQuot ρ ι U α * x)
      rw [← gammaComap_toGammaHom ι s hι g, OuterPullback.proj_comap, key]
      congr 1
      simp only [pow_two, MonoidHom.mul_apply, Units.val_mul, MonoidHom.comp_apply] }

end Pairing

end SectionConjecture

end
