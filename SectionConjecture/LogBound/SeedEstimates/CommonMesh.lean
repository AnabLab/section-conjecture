import SectionConjecture.LogBound.SeedEstimates.Mesh

/-!
# One coefficient field and depth for a finite family

The format bounds the depth before the time is chosen. The
remaining data, including a finite list of coefficients to
descend, may vary over the wires. Enlarge them simultaneously
without changing the arithmetic gates or the analytic signals.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.SeedEstimates.MarkedMesh

noncomputable section

open OAI.Analysis.Harmonic OAI.AlgebraicGeometry.ZilberPink
open OAI.NumberTheory.Transcendence PeriodBounds Schanuel Filter
open Presentation CAT Circuit VolumeComparison HodgeBounds
open HodgeBounds.DiagramBounds HodgeBounds.FourierGates
open Seating Transport Adapter CompositeHeights
open scoped Grid Alphabet

variable {P : Pool} {o o' : Extras} {D d m : ℕ}

private theorem enlarge {X : Type} [Fintype X] [DecidableEq X]
    {A : Matrix X X PuiseuxField} (h : P.MeshSubfield o d m A)
    (ho : o ≤ o') : P.MeshSubfield o' d m A := by
  induction h with
  | seed h => exact .seed (Fresh.mono h ho)
  | perm e => exact .perm e
  | single i j => exact .single i j
  | zero => exact .zero
  | neg _ a => exact .neg a
  | add _ _ a b => exact .add a b
  | mul _ _ a b => exact .mul a b
  | kron _ _ a b => exact .kron a b
  | reindex e _ a => exact .reindex e a

/-- Enlarge only the bounds on the recipes. -/
def extend {L : TensorBand} (v : MeshData P o d L) (ho : o ≤ o') (hd : d ≤ D) :
    MeshData P o' D L where
  g := v.g
  chord l i n := by
    obtain ⟨h, det⟩ := v.chord l i n
    exact ⟨Splice.mono ⟨enlarge h.1 ho, enlarge h.2 ho⟩ hd, det⟩

/-- A separate finite supply of coefficients on each wire
suffices. One may increase the supply afterwards, for instance
to include the wires of a second preparation. -/
theorem common {B : Type} [Fintype B] {ι : B → Type} [∀ z, Finite (ι z)]
    {N : ℕ} {R : B → ℕ → Type} {p : Plan R N}
    {height : B × Fin N → ℕ} {supplies : B × Fin N → Extras}
    (v : ∀ z, MeshData P (supplies z) (height z) (band ι p z))
    (hd : ∀ z, height z ≤ D) :
    ∃ bound : Extras, ∀ E ≥ bound, ∃ u : MarkedMesh ι p P E D,
      (∀ z, supplies z ≤ E) ∧ (∀ z, (u z).g = (v z).g) ∧
      (∀ {K : Type} [Field K] (φ : K →+* qbar) (k η : ℝ) (n : ℕ) z,
        u.gates φ k η n z = (v z).fleet φ k η n) ∧
      ∀ z σ S, (u z).signalAt σ S = (v z).signalAt σ S := by
  have : IsDirectedOrder Extras := ⟨by
    intro i j
    obtain ⟨a,h,h'⟩ := exists_ge_ge i.1 j.1
    obtain ⟨b,r,r'⟩ := exists_ge_ge i.2.1 j.2.1
    obtain ⟨c,t,t'⟩ := exists_ge_ge i.2.2 j.2.2
    exact ⟨(a,b,c),⟨h,r,t⟩,h',r',t'⟩⟩
  obtain ⟨b, hb⟩ := (Set.finite_range supplies).bddAbove
  refine ⟨b, fun E he => ?_⟩
  have h z : supplies z ≤ E := (hb (Set.mem_range_self z)).trans he
  exact ⟨fun z => extend (v z) (h z) (hd z), h, fun _ => rfl,
    fun _ _ _ _ _ => rfl, fun _ _ _ => rfl⟩

end
end SectionConjecture.LogBound.SeedEstimates.MarkedMesh
