import OAI.NumberTheory.Transcendence.Geo.Point.SFT
import OAI.NumberTheory.Transcendence.Fields.Automorphism
import OAI.NumberTheory.Transcendence.Geo.Point.AChart
import OAI.NumberTheory.Transcendence.Geo.Proj.AmpleAvoid
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic

/-! # One field of definition for a finite invariant set of geometric points

This proves the simultaneous field-of-definition step in C2.1 and C2.17 of the plan on
issue #2721, as formulated in issue #3593.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor

open AlgebraicGeometry

/-- A finite set of points stable under all automorphisms over the ground field
acquires simultaneous rational lifts over one finite extension. -/
theorem split_finite_orbit {K : Type} [Field K]
    {Ω : Type} [Field Ω] [IsAlgClosed Ω] [Uncountable Ω] [Algebra K Ω]
    (X : SchFT K) [IsProjective X.π]
    (Z : Set (X.pt (Sp.pt (algebraMap K Ω)))) (hf : Z.Finite)
    (stable : ∀ (τ : Ω ≃ₐ[K] Ω) (x : X.pt (Sp.pt (algebraMap K Ω))), x ∈ Z →
      ∃ y ∈ Z, y.val = x.val.map τ.toAlgHom.toRingHom) :
    ∃ E : IntermediateField K Ω, FiniteDimensional K E ∧
      ∀ x ∈ Z, ∃ y : X.pt (Sp.pt (algebraMap K E)), y.val.map E.val.toRingHom = x.val := by
  classical
  obtain ⟨U, hU, hZU, _⟩ := IsProjective.exists_affine_finite X.π
    (U := ⊤) (hf.image fun x ↦ x.val.support) (Set.subset_univ _)
  obtain ⟨c, hc⟩ := AChart.exists_chart X.π hU
  have hmem (x : X.pt (Sp.pt (algebraMap K Ω))) (hx : x ∈ Z) :
      x.val.support ∈ c.U := by
    rw [hc]
    exact hZU ⟨x, hx, rfl⟩
  have halg (x : X.pt (Sp.pt (algebraMap K Ω))) (hx : x ∈ Z) (i : c.I) :
      IsAlgebraic K (c.ev x.val i) := by
    apply OAI.NumberTheory.Transcendence.Fields.isAlgebraic_of_countable_orbit
    apply ((hf.image fun y ↦ c.ev y.val i).countable).mono
    rintro _ ⟨τ, rfl⟩
    obtain ⟨y, hy, he⟩ := stable τ x hx
    refine ⟨y, hy, ?_⟩
    change c.ev y.val i = τ (c.ev x.val i)
    rw [he, c.ev_map]
    rfl
  have : Finite Z := hf.to_subtype
  let S : Set Ω := Set.range fun p : Z × c.I ↦ c.ev p.1.val.val p.2
  have hS : S.Finite := Set.finite_range _
  have : Finite S := hS.to_subtype
  have hint : ∀ a ∈ S, IsIntegral K a := by
    rintro _ ⟨⟨x, i⟩, rfl⟩
    exact (halg x.val x.property i).isIntegral
  let E := IntermediateField.adjoin K S
  refine ⟨E, IntermediateField.finiteDimensional_adjoin hint, ?_⟩
  intro x hx
  let a : c.I → E := fun i ↦
    ⟨c.ev x.val i, IntermediateField.subset_adjoin K S ⟨(⟨x, hx⟩, i), rfl⟩⟩
  obtain ⟨y, hy, he⟩ := c.lift E.val.toRingHom E.val.toRingHom.injective
    (algebraMap K E) a x.val
    { mem := fun t ↦
        (x.val.specializes_support t).mem_open c.U.isOpen (hmem x hx)
      base := by rw [x.property, Sp.toRingHom_pt]; exact IsScalarTower.algebraMap_eq K E Ω
      reads := fun i ↦ x.val.reads_of_reg (c.reg i _ (hmem x hx)) }
  refine ⟨⟨y, ?_⟩, he⟩
  apply Sp.ptEquiv.injective
  exact hy.base.trans (Sp.toRingHom_pt _).symm

end SectionConjecture.LogBound.PlaneAnchor
