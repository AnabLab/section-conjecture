import SectionConjecture.Standard.GeometricKernel
import SectionConjecture.PartI.InertiaLift

/-!
# Characters of the open subgroups of the geometric pro-`p` group

Let `Δ = GeomProP K F p` be the maximal pro-`p` quotient of the geometric fundamental group
`Δ_X`, and `U ≤ Δ` a closed subgroup. Its preimage `geomPreimage U` in `Gal(Ω/F)` contains the
kernel `towerKernel` of `Gal(Ω/F K̄) → Δ`, hence every inertia group, and it is the absolute Galois
group of its fixed field `L_U = levelField U` (`fixingSubgroup_levelField`), a finite extension of
`F K̄` when `U` is open. This file shows that the continuous characters of `U` with values in a
finite `p`-group are the continuous characters of `Gal(Ω/L_U)` that kill the inertia groups
(`exists_comp_geomPreimageProj`): the cofinality of the `p`-covers in draft §5, splitglobal.tex
l.142–144 ("The geometric subgroup fixing the distinguished origin is the pro-`p` group of `C_n`,
by the same cofinality of normal covers").

This is the group-theoretic half of the Kummer description of `H¹(U, μ_{p^m})` used for #1313: by
Kummer theory (TauCeti's `kummerMap`) the characters of `Gal(Ω/L_U)` with values in `μ_{p^m}` are
the classes of `L_Uˣ / (L_Uˣ)^{p^m}`, and those that kill inertia are the unramified ones.
-/

noncomputable section

namespace SectionConjecture.Standard.GeometricTower

open IntermediateField

variable {K F : Type} [Field K] [Field F] [Algebra K F] {p : ℕ}

theorem isClosed_ker_res : IsClosed ((res K F).ker : Set Gal(Ω F/F)) := by
  have : T2Space (GK K F) := krullTopology_t2
  have : T1Space (GK K F) := T2Space.t1Space
  exact isClosed_singleton.preimage (continuous_res K F)

variable (K F p) in
/-- **The preimage of `U ≤ Δ` in `Gal(Ω/F)`**: the elements that fix the constants `K̄` and
project into `U`. -/
def geomPreimage (U : Subgroup (GeomProP K F p)) : Subgroup Gal(Ω F/F) :=
  (U.comap (project K F p)).map (res K F).ker.subtype

variable (U : Subgroup (GeomProP K F p))

theorem mem_geomPreimage {σ : Gal(Ω F/F)} :
    σ ∈ geomPreimage K F p U ↔ ∃ h : σ ∈ (res K F).ker, project K F p ⟨σ, h⟩ ∈ U := by
  constructor
  · rintro ⟨g, hg, rfl⟩
    exact ⟨g.2, hg⟩
  · rintro ⟨h, hU⟩
    exact ⟨⟨σ, h⟩, hU, rfl⟩

theorem geomPreimage_le_ker_res : geomPreimage K F p U ≤ (res K F).ker := by
  rintro _ ⟨g, _, rfl⟩
  exact g.2

theorem towerKernel_le_geomPreimage : towerKernel K F p ≤ geomPreimage K F p U := by
  rintro _ ⟨g, hg, rfl⟩
  refine ⟨g, ?_, rfl⟩
  change project K F p g ∈ U
  rw [show project K F p g = 1 from hg]
  exact U.one_mem

theorem inertiaKernel_le_geomPreimage : inertiaKernel K F ≤ geomPreimage K F p U :=
  (inertia_le_towerKernel p).trans (towerKernel_le_geomPreimage U)

theorem isClosed_geomPreimage (hU : IsClosed (U : Set (GeomProP K F p))) :
    IsClosed (geomPreimage K F p U : Set Gal(Ω F/F)) :=
  isClosed_ker_res.isClosedMap_subtype_val _ (hU.preimage (continuous_project K F p))

/-- **The fixed field `L_U` of `U`**: the cover of `X_{K̄}` with geometric pro-`p` group `U`. -/
def levelField : IntermediateField F (Ω F) :=
  fixedField (geomPreimage K F p U)

/-- `L_U` contains the algebraic constants. -/
theorem constants_mem_levelField (c : Kbar K F) : c.val ∈ levelField U := by
  apply (mem_fixedField_iff _ _).mpr
  intro σ hσ
  rw [← res_apply_coe, show res K F σ = 1 from geomPreimage_le_ker_res U hσ]
  rfl

/-- **`Gal(Ω/L_U)` is the preimage of `U`** for closed `U` (infinite Galois theory). -/
theorem fixingSubgroup_levelField [CharZero F] (hU : IsClosed (U : Set (GeomProP K F p))) :
    (levelField U).fixingSubgroup = geomPreimage K F p U :=
  InfiniteGalois.fixingSubgroup_fixedField ⟨_, isClosed_geomPreimage U hU⟩

theorem project_mem_of_mem_geomPreimage {σ : Gal(Ω F/F)} (hσ : σ ∈ geomPreimage K F p U) :
    project K F p ⟨σ, geomPreimage_le_ker_res U hσ⟩ ∈ U := by
  obtain ⟨h, hU⟩ := (mem_geomPreimage U).mp hσ
  exact hU

/-- **The projection `Gal(Ω/L_U) → U`**, the restriction of `Gal(Ω/F K̄) → Δ`. -/
def geomPreimageProj : geomPreimage K F p U →* U where
  toFun σ := ⟨project K F p ⟨σ.1, geomPreimage_le_ker_res U σ.2⟩,
    project_mem_of_mem_geomPreimage U σ.2⟩
  map_one' := Subtype.ext (map_one (project K F p))
  map_mul' σ τ := Subtype.ext (map_mul (project K F p) ⟨σ.1, _⟩ ⟨τ.1, _⟩)

@[simp]
theorem coe_geomPreimageProj (σ : geomPreimage K F p U) :
    (geomPreimageProj U σ : GeomProP K F p) =
      project K F p ⟨σ.1, geomPreimage_le_ker_res U σ.2⟩ :=
  rfl

theorem geomPreimageProj_surjective : Function.Surjective (geomPreimageProj U) := by
  rintro ⟨u, hu⟩
  obtain ⟨g, hg⟩ := project_surjective K F p u
  refine ⟨⟨g.1, (mem_geomPreimage U).mpr ⟨g.2, hg ▸ hu⟩⟩, Subtype.ext ?_⟩
  exact hg

theorem continuous_geomPreimageProj : Continuous (geomPreimageProj U) := by
  apply Continuous.subtype_mk
  exact (continuous_project K F p).comp (continuous_subtype_val.subtype_mk _)

theorem mem_ker_geomPreimageProj (σ : geomPreimage K F p U) :
    σ ∈ (geomPreimageProj U).ker ↔ σ.1 ∈ towerKernel K F p := by
  rw [MonoidHom.mem_ker, mem_towerKernel K F p ⟨σ.1, geomPreimage_le_ker_res U σ.2⟩]
  exact ⟨fun h ↦ congrArg Subtype.val h, fun h ↦ Subtype.ext h⟩

/-- **A continuous character of `Gal(Ω/L_U)` that kills the inertia elements kills
`inertiaKernel`.** The inertia elements are stable under conjugation (`inertiaSet_conj_mem`), so
`inertiaKernel` is the closed subgroup they generate. -/
theorem character_eq_one_of_mem_inertiaKernel {R : Type} [Group R] [TopologicalSpace R]
    [DiscreteTopology R] (hU : IsClosed (U : Set (GeomProP K F p)))
    (χ : geomPreimage K F p U →* R) (hc : Continuous χ)
    (hkill : ∀ (σ : Gal(Ω F/F)) (hσ : σ ∈ geomPreimage K F p U), σ ∈ inertiaSet K F →
      χ ⟨σ, hσ⟩ = 1)
    {σ : Gal(Ω F/F)} (hσ : σ ∈ inertiaKernel K F) :
    χ ⟨σ, inertiaKernel_le_geomPreimage U hσ⟩ = 1 := by
  have hker : IsClosed (χ.ker.map (geomPreimage K F p U).subtype : Set Gal(Ω F/F)) := by
    have hopen : IsClosed (χ.ker : Set (geomPreimage K F p U)) :=
      (isClosed_discrete ({1} : Set R)).preimage hc
    exact (isClosed_geomPreimage U hU).isClosedMap_subtype_val _ hopen
  have hle : inertiaKernel K F ≤ χ.ker.map (geomPreimage K F p U).subtype := by
    refine Subgroup.topologicalClosure_minimal _ ?_ hker
    rw [Subgroup.normalClosure, Subgroup.closure_le]
    intro x hx
    obtain ⟨τ, hτ, hconj⟩ := Group.mem_conjugatesOfSet_iff.mp hx
    obtain ⟨γ, rfl⟩ := isConj_iff.mp hconj
    have hmem := inertiaSet_conj_mem γ hτ
    have hx' : γ * τ * γ⁻¹ ∈ geomPreimage K F p U :=
      inertiaKernel_le_geomPreimage U (Subgroup.le_topologicalClosure _
        (Subgroup.subset_normalClosure hmem))
    exact ⟨⟨_, hx'⟩, hkill _ hx' hmem, rfl⟩
  obtain ⟨τ, hτ, he⟩ := hle hσ
  have : τ = ⟨σ, inertiaKernel_le_geomPreimage U hσ⟩ := Subtype.ext he
  rw [← this]
  exact hτ

/-- **Cofinality of the `p`-covers** (splitglobal.tex l.142–144). For a closed `U ≤ Δ`, a
continuous character of `Gal(Ω/L_U)` with values in a finite `p`-group which kills the inertia
elements factors through the projection to `U`. -/
theorem exists_comp_geomPreimageProj [CharZero F] {R : Type} [Group R] [TopologicalSpace R]
    [DiscreteTopology R] [Finite R] (hR : IsPGroup p R)
    (hU : IsClosed (U : Set (GeomProP K F p)))
    (χ : geomPreimage K F p U →* R) (hc : Continuous χ)
    (hkill : ∀ (σ : Gal(Ω F/F)) (hσ : σ ∈ geomPreimage K F p U), σ ∈ inertiaSet K F →
      χ ⟨σ, hσ⟩ = 1) :
    ∃ χ' : U →* R, Continuous χ' ∧ χ'.comp (geomPreimageProj U) = χ := by
  -- `χ` is trivial on `towerKernel`.
  let ψ : towerKernel K F p →* R :=
    χ.comp (Subgroup.inclusion (towerKernel_le_geomPreimage U))
  have hψc : Continuous ψ :=
    hc.comp ((continuous_subtype_val).subtype_mk _)
  have hψ := towerKernel_character_eq_one K F p hR ψ hψc fun g hg ↦
    character_eq_one_of_mem_inertiaKernel U hU χ hc hkill hg
  have hker : (geomPreimageProj U).ker ≤ χ.ker := by
    intro σ hσ
    have := DFunLike.congr_fun hψ ⟨σ.1, (mem_ker_geomPreimageProj U σ).mp hσ⟩
    exact this
  -- Factor through the quotient by the kernel of the projection.
  let e := QuotientGroup.quotientKerEquivOfSurjective _ (geomPreimageProj_surjective U)
  let χ' : U →* R := (QuotientGroup.lift _ χ hker).comp e.symm.toMonoidHom
  have hχ' (σ : geomPreimage K F p U) : χ' (geomPreimageProj U σ) = χ σ := by
    change QuotientGroup.lift _ χ hker (e.symm (e (QuotientGroup.mk σ))) = _
    rw [e.symm_apply_apply]
    rfl
  have : CompactSpace Gal(Ω F/F) := inferInstance
  have : CompactSpace (geomPreimage K F p U) :=
    isCompact_iff_compactSpace.mp (isClosed_geomPreimage U hU).isCompact
  have : T2Space Gal(Ω F/F) := krullTopology_t2
  have : T2Space (GeomProP K F p) := inferInstance
  have hq : Topology.IsQuotientMap (geomPreimageProj U) :=
    .of_surjective_continuous (geomPreimageProj_surjective U) (continuous_geomPreimageProj U)
  refine ⟨χ', hq.continuous_iff.mpr ?_, MonoidHom.ext hχ'⟩
  rw [show (χ' ∘ geomPreimageProj U) = χ from funext hχ']
  exact hc

end SectionConjecture.Standard.GeometricTower
