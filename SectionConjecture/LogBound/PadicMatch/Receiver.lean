import SectionConjecture.LogBound.PadicMatch.Equivariance
import SectionConjecture.LogBound.PadicMatch.Compare

/-!
# The two moving gates at a receiver

trmark l.256–267 and 321–334, trradius l.377–396. At a receiver the common and the arc
calculation of a moving leaf gate use vertex markings with values in two rings `R₁`, `R₂` (after
the substitutions of #1442). Both are mapped into one integral domain `R` of series: the arc one
after specialization at `p`, the common one after the coefficient map. If at each vertex the two
images agree on the base and on the line coordinate, they differ by one deck element per vertex
(`existsUnique_push_eq`; the product of the matchings at the vertices, not one element moved
along the route). The images of the two gates are then conjugate by the block-diagonal label
permutations of the two end vertices (`gate_push`), provided the label permutations of the route
correspond under the same deck elements. The two end vertices are independent; at a receiver the
full marking sets are reindexed first, so that the transported frame entries, shears and cyclic
lifts are chosen by the same rule on both sides, and the final changes have a fixed ratio
(trmark l.321–334).

* `gate_map_eq_of_push`: the gate identity for given deck elements.
* `exists_gate_map_eq`: the deck elements exist, from agreement on the base and the line.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.PadicMatch

noncomputable section

open OAI.NumberTheory.Transcendence
open PeriodBounds MarkedSystems HodgeBounds MarkedCharts

variable {S : Bottom} {M : MarkedChart S} {L : Type} [Fintype L] [DecidableEq L]
  {R₁ R₂ R : Type} [CommRing R₁] [CommRing R₂] [CommRing R]
  (C₁ : qbar →+* R₁) (C₂ : qbar →+* R₂) (Φ₁ : R₁ →+* R) (Φ₂ : R₂ →+* R) (D m : ℕ)
  {ρ : M.G → Equiv.Perm L} (hρ : ∀ g h, ρ (g * h) = ρ g * ρ h)
  {n : ℕ} (γ₁ : Fin (n + 1) → (M.F.A →+* R₁)) (γ₂ : Fin (n + 1) → (M.F.A →+* R₂))

include hρ in
/-- **The two gates at a receiver, for given deck elements.** If the images of the vertex
markings differ by the deck elements `g i`, and the label permutations correspond under them,
the images of the two gates are conjugate by the block-diagonal label permutations of the end
vertices. -/
theorem gate_map_eq_of_push (hC : Φ₁.comp C₁ = Φ₂.comp C₂) (g : Fin (n + 1) → M.G)
    (hg : ∀ i, Φ₁.comp (γ₁ i) = Torsor.push M.F (g i) (Φ₂.comp (γ₂ i)))
    (shear₁ shear₂ : Fin (n + 1) → Equiv.Perm L)
    (hs : ∀ i, shear₁ i = ρ (g i) * shear₂ i * (ρ (g i))⁻¹) :
    (MovingGates.gate C₁ ρ D m shear₁ γ₁).val.map Φ₁ =
      turn D (ρ (g (Fin.last n)))⁻¹ (ρ (g 0))⁻¹ *
          (MovingGates.gate C₂ ρ D m shear₂ γ₂).val.map Φ₂ *
        turn D (ρ (g 0)) (ρ (g (Fin.last n))) := by
  rw [MovingGates.gate_map, MovingGates.gate_map, funext hg, funext hs, hC]
  exact gate_push (Φ₂.comp C₂) D m hρ shear₂ (fun i => Φ₂.comp (γ₂ i)) g

include hρ in
/-- **The two gates at a receiver.** If `R` is an integral domain and at each vertex the images
of the two markings agree on the base and on the line coordinate, there are deck elements `g i`,
one per vertex, relating the images of the markings; for label permutations that correspond under
them, the images of the two gates are conjugate by the block-diagonal label permutations of the
end vertices. -/
theorem exists_gate_map_eq [IsDomain R] (hC : Φ₁.comp C₁ = Φ₂.comp C₂)
    (hb : ∀ i (x : S.A), Φ₁ (γ₁ i (algebraMap S.C.B M.F.A (algebraMap S.A S.C.B x))) =
      Φ₂ (γ₂ i (algebraMap S.C.B M.F.A (algebraMap S.A S.C.B x))))
    (hw : ∀ i, Φ₁ (γ₁ i (algebraMap S.C.B M.F.A S.C.w)) =
      Φ₂ (γ₂ i (algebraMap S.C.B M.F.A S.C.w))) :
    ∃ g : Fin (n + 1) → M.G,
      (∀ i, Φ₁.comp (γ₁ i) = Torsor.push M.F (g i) (Φ₂.comp (γ₂ i))) ∧
      ∀ shear₁ shear₂ : Fin (n + 1) → Equiv.Perm L,
        (∀ i, shear₁ i = ρ (g i) * shear₂ i * (ρ (g i))⁻¹) →
        (MovingGates.gate C₁ ρ D m shear₁ γ₁).val.map Φ₁ =
          turn D (ρ (g (Fin.last n)))⁻¹ (ρ (g 0))⁻¹ *
              (MovingGates.gate C₂ ρ D m shear₂ γ₂).val.map Φ₂ *
            turn D (ρ (g 0)) (ρ (g (Fin.last n))) := by
  have h i := (existsUnique_push_eq M (y := Φ₂.comp (γ₂ i)) (z := Φ₁.comp (γ₁ i))
    (fun x => (hb i x).symm) (hw i).symm).exists
  choose g hg using h
  exact ⟨g, fun i => (hg i).symm, fun shear₁ shear₂ hs =>
    gate_map_eq_of_push C₁ C₂ Φ₁ Φ₂ D m hρ γ₁ γ₂ hC g (fun i => (hg i).symm) shear₁ shear₂ hs⟩

end

end SectionConjecture.LogBound.PadicMatch
