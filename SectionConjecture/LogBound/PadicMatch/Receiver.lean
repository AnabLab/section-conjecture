import SectionConjecture.LogBound.PadicMatch.Equivariance
import SectionConjecture.LogBound.PadicMatch.Compare

/-!
# The two moving gates at a receiver

trmark l.256–267 and 321–334, trradius l.377–396, basischange l.25–31 and 109–131. At a receiver
the common and the arc calculation of a moving leaf gate use vertex markings with values in two
rings `R₁`, `R₂` (after the substitutions of #1442). Both are mapped into one integral domain `R`
of series: the arc one after specialization at `p`, the common one after the coefficient map. If
at each vertex the two images agree on the base and on the line coordinate, they differ by one
deck element per vertex (`existsUnique_push_eq`; the product of the matchings at the vertices, not
one element moved along the route).

At a receiver the full marking sets are reindexed (basischange Lemma 20.1(3)): vertex markings
are closed under the deck group (`isVertex_push`), so the arc markings can be re-marked by these
deck elements. The images then agree exactly at every vertex, and the images of the two gates
are equal for the same label permutations (`exists_remark_gate_map_eq`). No change of marking
is left over, so no invariance of the test under port permutations is needed.

Re-marking within one calculation (basischange Lemma 20.1(1)) conjugates the gate by the
block-diagonal label permutations of the two end vertices (`gate_map_eq_of_push`). The two end
vertices are independent, and cyclic lifts chosen by a rule in coordinates need not correspond
under nontrivial deck elements, so this is not used to compare a receiver's two calculations.

* `isVertex_push`: vertex markings are closed under the deck group.
* `exists_remark_gate_map_eq`: re-marked arc markings with exactly the common images, and equal
  gate images.
* `gate_map_eq_of_push`: the gate identity for given deck elements.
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

omit [Fintype L] [DecidableEq L] in
/-- Vertex markings are closed under the deck group: a translate of a vertex marking is a vertex
marking with the same centre and arc. -/
theorem isVertex_push {U : Coords S} {c : S.A} {u : Polynomial qbar}
    {χ : M.F.A →+* VolumeComparison.Puiseux U.Var qbar} (h : MovingGates.IsVertex M U c u χ)
    (g : M.G) :
    MovingGates.IsVertex M U c u (Torsor.push M.F g χ) where
  base x := by rw [Torsor.push_apply, AlgEquiv.commutes, h.base]
  line := by rw [Torsor.push_apply, AlgEquiv.commutes, h.line]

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

/-- **The two gates at a receiver.** If `R` is an integral domain and at each vertex the images
of the two markings agree on the base and on the line coordinate, the first markings can be
re-marked, one deck element per vertex, so that the images agree exactly at every vertex. The
images of the two gates are then equal for the same label permutations. -/
theorem exists_remark_gate_map_eq [IsDomain R] (hC : Φ₁.comp C₁ = Φ₂.comp C₂)
    (hb : ∀ i (x : S.A), Φ₁ (γ₁ i (algebraMap S.C.B M.F.A (algebraMap S.A S.C.B x))) =
      Φ₂ (γ₂ i (algebraMap S.C.B M.F.A (algebraMap S.A S.C.B x))))
    (hw : ∀ i, Φ₁ (γ₁ i (algebraMap S.C.B M.F.A S.C.w)) =
      Φ₂ (γ₂ i (algebraMap S.C.B M.F.A S.C.w))) :
    ∃ g : Fin (n + 1) → M.G,
      (∀ i, Φ₁.comp (Torsor.push M.F (g i) (γ₁ i)) = Φ₂.comp (γ₂ i)) ∧
      ∀ (ρ : M.G → Equiv.Perm L) (shear : Fin (n + 1) → Equiv.Perm L),
        (MovingGates.gate C₁ ρ D m shear fun i => Torsor.push M.F (g i) (γ₁ i)).val.map Φ₁ =
          (MovingGates.gate C₂ ρ D m shear γ₂).val.map Φ₂ := by
  have h i := (existsUnique_push_eq M (y := Φ₂.comp (γ₂ i)) (z := Φ₁.comp (γ₁ i))
    (fun x => (hb i x).symm) (hw i).symm).exists
  choose g hg using h
  have hg' i : Φ₁.comp (Torsor.push M.F (g i)⁻¹ (γ₁ i)) = Φ₂.comp (γ₂ i) := by
    rw [← push_comp_ringHom, ← hg, ← Torsor.push_mul, inv_mul_cancel, Torsor.push_one]
  refine ⟨fun i => (g i)⁻¹, hg', fun ρ shear => ?_⟩
  rw [MovingGates.gate_map, MovingGates.gate_map, funext hg', hC]

end

end SectionConjecture.LogBound.PadicMatch
