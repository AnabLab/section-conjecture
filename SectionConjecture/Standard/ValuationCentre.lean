import Mathlib.AlgebraicGeometry.ValuativeCriterion
import Mathlib.RingTheory.Valuation.ValuationSubring
import OAI.AlgebraicGeometry.FunctionFieldBSD.WeilDivisors.Fiber

/-!
# Centres on the generic fibre

For the vertical divisor construction of §4, `lem:stable-edge-root`, of
*The p-adic section conjecture* (6 October 2026). We use the valuative
criterion with a valuation on an overfield of the function field. This
keeps the valuation in the same group throughout a tower of covers.
-/

namespace SectionConjecture.Standard.PicardDivisibility

open AlgebraicGeometry CategoryTheory

variable {R K : Type} [CommRing R] [Field K] {X : Scheme.{0}} [IsIntegral X]

/-- A valuation on an overfield of the function field that contains the base
ring has a centre on a proper model. The image of the centre lies over the
contraction of the maximal ideal of the valuation ring. -/
theorem exists_centre (f : X ⟶ Spec (.of R)) [IsProper f]
    (φ : X.functionField →+* K) (c : R →+* K)
    (hc : Spec.map (CommRingCat.ofHom φ) ≫ X.fromSpecStalk (genericPoint X) ≫ f =
      Spec.map (CommRingCat.ofHom c))
    (V : ValuationSubring K) (hV : ∀ a, c a ∈ V) :
    ∃ z : X, (∀ a, φ (Scheme.toFrac z a) ∈ V) ∧
      ∀ a : R, a ∈ (f z).asIdeal ↔ c a ∈ V.nonunits := by
  let i := CommRingCat.ofHom (algebraMap V K)
  let j := CommRingCat.ofHom (c.codRestrict V hV)
  let g := Spec.map (CommRingCat.ofHom φ) ≫ X.fromSpecStalk (genericPoint X)
  have he : g ≫ f = Spec.map i ≫ Spec.map j := by
    rw [← Spec.map_comp]
    exact (Category.assoc _ _ _).trans hc
  have hex : ValuativeCriterion.Existence f :=
    (UniversallyClosed.eq_valuativeCriterion ▸ (inferInstance : UniversallyClosed f)).1
  obtain ⟨l, hl, hl'⟩ : ∃ l : Spec (.of V) ⟶ X, Spec.map i ≫ l = g ∧
      l ≫ f = Spec.map j := by
    obtain ⟨⟨l, hl, hl'⟩⟩ := (hex
      { R := V
        K := K
        i₁ := g
        i₂ := Spec.map j
        commSq := ⟨he⟩ }).exists_lift
    exact ⟨l, hl, hl'⟩
  let z := l (IsLocalRing.closedPoint V)
  refine ⟨z, ?_, ?_⟩
  · let ψ := Scheme.stalkClosedPointTo l
    have h : (algebraMap V K).comp ψ.hom = φ.comp (Scheme.toFrac z) := by
      apply Scheme.ptOs_map_injective z
      rw [← Scheme.pt.map_map]
      refine (Scheme.pt.map_map (X.ptOs z) ψ.hom (algebraMap V K)).symm.trans ?_
      have e : (X.ptOs z).map (Scheme.toFrac z) = X.ptOs (genericPoint X) :=
        X.ptOs_map_generizationOs (genericPoint_specializes z)
      rw [e]
      apply Scheme.pt.ext
      change Spec.map i ≫ Spec.map (Scheme.stalkClosedPointTo l) ≫
        X.fromSpecStalk (l (IsLocalRing.closedPoint V)) = g
      rw [Scheme.Spec_stalkClosedPointTo_fromSpecStalk, hl]
    intro a
    have ha : (ψ.hom a : K) = φ (Scheme.toFrac z a) := RingHom.congr_fun h a
    exact ha ▸ (ψ.hom a).2
  · intro a
    have e : f z = Spec.map j (IsLocalRing.closedPoint V) :=
      congrArg (fun b : Spec (.of V) ⟶ Spec (.of R) ↦ b (IsLocalRing.closedPoint V)) hl'
    rw [e]
    exact ValuationSubring.coe_mem_nonunits_iff.symm

end SectionConjecture.Standard.PicardDivisibility
