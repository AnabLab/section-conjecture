import SectionConjecture.PartI.InertiaLift
import SectionConjecture.PartI.MarkedGraphs
import SectionConjecture.PartI.MarkedTests

/-!
# Local sections of a mark are multiplicative

Draft Lemma 8.2 (`lem:graph`, cutjoint.tex l.163–168). Let `Z` be a mark at a finite place `w` for
a map `s`. The elements of the decomposition group that represent `s` on the image of `G_{E_w}`
are determined in `π₁` by their action through the residue map. So `s` lies over the restriction
to the constants there, and it is multiplicative.
-/

namespace SectionConjecture.PartI

open _root_.ValuationSubring

/-- A valuation subring of `Ω_F` containing the constants `K` of a curve function field `F/K` is
all of `Ω_F`, or lies over a place of `F/K`. Used for draft Lemma 8.2 (`lem:graph`). -/
theorem forall_mem_or_exists_liesOver {K F : Type} [Field K] [Field F] [Algebra K F] [CharZero K]
    (hF : IsCurveFunctionField K F) (W : ValuationSubring (Ω F))
    (hc : ∀ a : K, algebraMap K (Ω F) a ∈ W) :
    (∀ x : Ω F, x ∈ W) ∨ ∃ P : Place K F, LiesOver K F W P := by
  by_cases htop : W.comap (algebraMap F (Ω F)) = ⊤
  · left
    have hFmem (a : F) : algebraMap F (Ω F) a ∈ W := by
      change a ∈ W.comap (algebraMap F (Ω F))
      rw [htop]
      trivial
    intro x
    let g := (algebraMap F (Ω F)).codRestrict W.toSubring hFmem
    exact LocalSubring.mem_of_isMax_of_isIntegral W.isMax_toLocalSubring
      (IsIntegral.map_of_comp_eq g (RingHom.id (Ω F)) (RingHom.ext fun _ ↦ rfl)
        (Algebra.IsIntegral.isIntegral x))
  · right
    let : WeilCurves.FunctionField.IsFunctionField K F := hF.isFunctionField
    let Q : WeilCurves.FunctionField.Place K F :=
      ⟨W.comap (algebraMap F (Ω F)), htop, fun a ↦ by
        change algebraMap F (Ω F) (algebraMap K F a) ∈ W
        rw [← IsScalarTower.algebraMap_apply K F (Ω F)]
        exact hc a⟩
    exact ⟨Place.ofWC Q, fun x ↦ Q.mem_iff_ord_nonneg (f := x)⟩

end SectionConjecture.PartI

namespace SectionConjecture

open IsDedekindDomain _root_.ValuationSubring
open scoped _root_.NumberField Pointwise

attribute [local instance] MarkedPlace.alg MarkedPlace.tower

variable {E FE : Type} [Field E] [NumberField E] [Field FE] [Algebra E FE]
variable {φE : AlgebraicClosure E ≃ₐ[E] Kbar E FE} {s : GK E FE → Pi1 E FE}

/-- An element of the decomposition group of a mark that acts through the residue map as `g` does
restricts to the image of `g` on the constants. Used for draft Lemma 8.2 (`lem:graph`). -/
theorem MarkedPlace.res_eq_of_residue_smul {v : SAV.Place E} (Z : MarkedPlace φE s v)
    (τ : decompositionSubgroup FE Z.W) (g : SAV.GK v.Completion)
    (hτ : ∀ z : Z.W, Z.r (τ • z) = g (Z.r z)) :
    res E FE τ.val = φE.autCongr ((v.lift E).res g) := by
  let u : Kbar E FE →+* AlgebraicClosure v.Completion := Z.r.toRingHom.comp Z.c.toRingHom
  refine AlgEquiv.ext fun x ↦ u.injective ?_
  obtain ⟨y, rfl⟩ := φE.surjective x
  have hl : Z.c (res E FE τ.val (φE y)) = τ • Z.c (φE y) := by
    apply Subtype.ext
    change (Z.c (res E FE τ.val (φE y)) : Ω FE) = τ.val (Z.c (φE y) : Ω FE)
    rw [Z.coe_c, Z.coe_c, res_apply_coe]
  change Z.r (Z.c (res E FE τ.val (φE y))) =
    Z.r (Z.c (φE ((v.lift E).res g (φE.symm (φE y)))))
  rw [hl, hτ, φE.symm_apply_apply, Z.on_constants, Z.on_constants]
  exact ((v.lift E).res_spec g y).symm

/-- An element of the decomposition group of a mark that acts trivially through the residue map is
trivial in `π₁`: it is an inertia element, or it is the identity if the domain of the mark is all
of `Ω_{FE}`. Used for draft Lemma 8.2 (`lem:graph`). -/
theorem MarkedPlace.mem_inertiaKernel_of_residue_smul (hFE : IsCurveFunctionField E FE)
    {v : SAV.Place E} (Z : MarkedPlace φE s v) (τ : decompositionSubgroup FE Z.W)
    (hτ : ∀ z : Z.W, Z.r (τ • z) = Z.r z) : τ.val ∈ inertiaKernel E FE := by
  have hc (a : E) : algebraMap E (Ω FE) a ∈ Z.W := by
    change ((algebraMap E (Kbar E FE) a : Kbar E FE) : Ω FE) ∈ Z.W
    rw [← Z.coe_c]
    exact (Z.c (algebraMap E (Kbar E FE) a)).property
  rcases PartI.forall_mem_or_exists_liesOver hFE Z.W hc with hall | ⟨P, hP⟩
  · have h1 : τ.val = 1 := by
      refine AlgEquiv.ext fun x ↦ ?_
      let z : Z.W := ⟨x, hall x⟩
      have hd : Z.r (τ • z - z) = 0 := by rw [map_sub, hτ, sub_self]
      by_contra hne
      have hd0 : ((τ • z - z : Z.W) : Ω FE) ≠ 0 := by
        change τ.val x - x ≠ 0
        exact sub_ne_zero.mpr hne
      let d : Z.W := ⟨((τ • z - z : Z.W) : Ω FE)⁻¹, hall _⟩
      have hm : (τ • z - z) * d = 1 := Subtype.ext (by
        change ((τ • z - z : Z.W) : Ω FE) * ((τ • z - z : Z.W) : Ω FE)⁻¹ = 1
        exact mul_inv_cancel₀ hd0)
      have h0 := congrArg Z.r hm
      rw [map_mul, hd, zero_mul, map_one] at h0
      exact zero_ne_one h0
    rw [h1]
    exact one_mem _
  · have hres : res E FE τ.val = 1 := by
      rw [Z.res_eq_of_residue_smul τ 1 fun z ↦ (hτ z).trans (AlgEquiv.one_apply _).symm,
        map_one, map_one]
    exact mem_inertiaKernel_of_geometric_stabilizer hFE hP τ.val hres
      (MulAction.mem_stabilizer_iff.mp τ.property)

variable {w : HeightOneSpectrum (𝓞 E)}

/-- On the image of `G_{E_w}`, the map `s` of a mark at `w` lies over the restriction to the
constants (draft Lemma 8.2, `lem:graph`). -/
theorem MarkedPlace.local_res (Z : MarkedPlace φE s (SAV.Place.finite w))
    (g : SAV.GK (SAV.Place.finite w).Completion) :
    pi1Res E FE (s (φE.autCongr (((SAV.Place.finite w).lift E).res g))) =
      φE.autCongr (((SAV.Place.finite w).lift E).res g) := by
  obtain ⟨τ, hτ, hτr⟩ := Z.equivariant g
  rw [← hτ]
  exact Z.res_eq_of_residue_smul τ g hτr

/-- On the image of `G_{E_w}`, the map `s` of a mark at `w` is multiplicative. Two elements of the
decomposition group that act alike through the residue map are equal in `π₁` (draft Lemma 8.2,
`lem:graph`). -/
theorem MarkedPlace.local_mul (hFE : IsCurveFunctionField E FE)
    (Z : MarkedPlace φE s (SAV.Place.finite w)) (_hZ : Z.HasMaximalDomain)
    (g h : SAV.GK (SAV.Place.finite w).Completion) :
    s (φE.autCongr (((SAV.Place.finite w).lift E).res (g * h))) =
      s (φE.autCongr (((SAV.Place.finite w).lift E).res g)) *
        s (φE.autCongr (((SAV.Place.finite w).lift E).res h)) := by
  obtain ⟨τ, hτ, hτr⟩ := Z.equivariant g
  obtain ⟨σ, hσ, hσr⟩ := Z.equivariant h
  obtain ⟨ρ, hρ, hρr⟩ := Z.equivariant (g * h)
  have key : (ρ⁻¹ * (τ * σ)).val ∈ inertiaKernel E FE := by
    refine Z.mem_inertiaKernel_of_residue_smul hFE (ρ⁻¹ * (τ * σ)) fun z ↦ ?_
    apply (g * h).injective
    rw [mul_smul, ← hρr (ρ⁻¹ • (τ * σ) • z), smul_inv_smul, mul_smul, hτr, hσr,
      AlgEquiv.mul_apply]
  rw [← hρ, ← hτ, ← hσ]
  change ((ρ.val : Gal(Ω FE / FE)) : Pi1 E FE) =
    ((τ.val * σ.val : Gal(Ω FE / FE)) : Pi1 E FE)
  exact QuotientGroup.eq.mpr key

end SectionConjecture
