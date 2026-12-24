import SectionConjecture.Standard.GeometricTower

/-!
# The Kummer characters of the geometric tower

After quotienting by inertia, the group fixing the tower is the kernel
of the maximal pro-`p` quotient. That kernel has no nontrivial continuous
characters into finite `p`-groups.
-/

namespace SectionConjecture.Standard.GeometricTower

open TauCeti

noncomputable section

variable (K F : Type) [Field K] [Field F] [Algebra K F] (p : ℕ)

private def toGeom : towerKernel K F p →* (pi1Res K F).ker :=
  ((QuotientGroup.mk' (inertiaKernel K F)).comp (towerKernel K F p).subtype).codRestrict
    (pi1Res K F).ker fun g ↦ by
      rcases g with ⟨a, ha⟩
      obtain ⟨σ, _, rfl⟩ := ha
      exact σ.property

private def toKernel : towerKernel K F p →* proPKernel p (pi1Res K F).ker :=
  (toGeom K F p).codRestrict _ fun g ↦ by
    rcases g with ⟨x, hx⟩
    obtain ⟨σ, hσ, rfl⟩ := hx
    apply (QuotientGroup.eq_one_iff _).mp
    exact hσ

private theorem ontoKernel : Function.Surjective (toKernel K F p) := by
  rintro ⟨g, hg⟩
  obtain ⟨σ, hσ⟩ := QuotientGroup.mk'_surjective (inertiaKernel K F) g.val
  have hm : σ ∈ (res K F).ker := by
    change QuotientGroup.mk' (inertiaKernel K F) σ ∈ (pi1Res K F).ker
    rw [hσ]
    exact g.property
  have hs : σ ∈ towerKernel K F p := by
    apply (mem_towerKernel K F p ⟨σ, hm⟩).mpr
    exact (congrArg (geomProPMk K F p) (Subtype.ext hσ)).trans
      ((QuotientGroup.eq_one_iff _).mpr hg)
  exact ⟨⟨σ, hs⟩, Subtype.ext (Subtype.ext hσ)⟩

/-- A continuous finite `p`-group character on the group fixing the tower,
trivial on inertia, is trivial. -/
theorem towerKernel_character_eq_one [CharZero F] {R : Type} [Group R] [TopologicalSpace R]
    [DiscreteTopology R] [Finite R] (hR : IsPGroup p R)
    (χ : towerKernel K F p →* R) (hc : Continuous χ)
    (hkill : ∀ g : towerKernel K F p, g.val ∈ inertiaKernel K F → χ g = 1) : χ = 1 := by
  let q := toKernel K F p
  have hker : q.ker ≤ χ.ker := by
    intro g hg
    apply hkill
    apply (QuotientGroup.eq_one_iff _).mp
    exact congrArg (fun x : proPKernel p (pi1Res K F).ker ↦ x.val.val)
      (show q g = 1 from hg)
  let e := QuotientGroup.quotientKerEquivOfSurjective q (ontoKernel K F p)
  let f := (QuotientGroup.lift q.ker χ hker).comp e.symm.toMonoidHom
  have hf (g : towerKernel K F p) : f (q g) = χ g := by
    change QuotientGroup.lift q.ker χ hker (e.symm (e (QuotientGroup.mk g))) = _
    rw [e.symm_apply_apply]
    rfl
  have : CompactSpace (towerKernel K F p) := isCompact_iff_compactSpace.mp
    (closed_towerKernel K F p).isCompact
  have := t2Space_pi1 K F
  have hq₀ : Continuous (toGeom K F p) :=
    (continuous_quot_mk.comp continuous_subtype_val).subtype_mk _
  have hq : Topology.IsQuotientMap q := .of_surjective_continuous (ontoKernel K F p)
    (hq₀.subtype_mk _)
  have hcf : Continuous f := hq.continuous_iff.mpr (by rw [show f ∘ q = χ from funext hf]; exact hc)
  have := compactSpace_ker_pi1Res K F
  have := totallyDisconnectedSpace_ker_pi1Res K F
  have h1 := eq_one_of_proPKernel_eq_top proPKernel_proPKernel_eq_top hR.isProP f hcf
  exact MonoidHom.ext fun g ↦ by rw [← hf, h1]; rfl

end

end SectionConjecture.Standard.GeometricTower
