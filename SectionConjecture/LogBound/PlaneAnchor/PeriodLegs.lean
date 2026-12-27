import SectionConjecture.LogBound.PlaneAnchor.LocalBlocks

/-!
# Exterior chains in the family of period rows

The endpoints belong to the affine fibre. The readings refer to the
original leg in the complete fibre. A leg can be used in either graph
row without choosing a new representative for the given cocycle.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.PeriodBlock

open AlgebraicGeometry
open OAI.NumberTheory.Transcendence Betti

variable {X Z : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    {x : X} {w : X → ℂ} {x₀ : Z} {J : Type} {y : X} {τ : ℂ}
    {Y : SchFT ℂ} {T : Type} [TopologicalSpace T]
    {U V P Q : Γ(Y.X, ⊤)} {A : J → Γ(Y.X, ⊤)}
    {f : C(Y.pt (Sp.pt (RingHom.id ℂ)), T)}
    {a b c d : Y.pt (Sp.pt (RingHom.id ℂ))} {s t : T} {l : Path s t}

/-- An exterior subdivision with the prescribed family of integrands. -/
structure Leg (D : PeriodBlock J x w x₀) (y : X) (τ : ℂ)
    (U V P Q : Γ(Y.X, ⊤)) (A : J → Γ(Y.X, ⊤))
    (f : C(Y.pt (Sp.pt (RingHom.id ℂ)), T))
    (a b : Y.pt (Sp.pt (RingHom.id ℂ))) {s t : T} (l : Path s t) where
  chain : Clock.Chain (Y := Y) U V P Q A (D.forms y τ)
  start : chain.vertex 0 = a
  stop : chain.vertex (Fin.last D.size) = b
  read : ∀ h : (cochain ℚ T).E 1, (cochain ℚ T).Cycle h →
    chain.reading f h = pathEval l h

namespace Leg

variable {D F E R : PeriodBlock J x w x₀}

/-- Retain the length and density list of the given family. -/
def block (L : D.Leg (Y := Y) y τ U V P Q A f a b l) :
    Clock.Block (Y := Y) U V P Q A :=
  ⟨D.size, D.forms y τ, L.chain⟩

theorem matches_block (L : D.Leg (Y := Y) y τ U V P Q A f a b l) :
    D.Matches y τ L.block := ⟨L.chain, rfl⟩

/-- A component row consists of just one closed exterior chain.
For regular arcs the positivity hypothesis is Arc.Chain.periodBlock_pos. -/
theorem component (L : D.Leg (Y := Y) y τ U V P Q A f a b l)
    (hn : 0 < D.size) (hab : a = b) :
    Clock.RealizesRow (Y := Y) U V P Q A f (D.forms y τ) (fun h => pathEval l h) :=
  ⟨hn, L.chain, L.start.trans (hab.trans L.stop.symm), L.read⟩

variable {q : Path a b} {z : ℝ → ℂ × ℂ} {g : J → ℝ → ℂ}

/-- The return leg of a self-edge runs from the end of q back to its start. -/
theorem self_row (L : D.Leg (Y := Y) y τ U V P Q A f b a l)
    (H : Node.NeckPiece (Y := Y) U V P Q A q z g)
    (hf : F.Matches y τ H.forward) :
    Clock.RealizesRow (Y := Y) U V P Q A f ((pack ![F, D]).forms y τ)
      (fun h => ∑ i : Fin 2, ![pathEval (q.map f.continuous) h, pathEval l h] i) := by
  refine realizes_pack ![F, D] y τ (B := ![H.forward, L.block]) ?_
    (H.self_row (f := f) L.block L.start L.stop l L.read)
  intro i
  fin_cases i
  · exact hf
  · exact L.matches_block

/-- Both tests on the crossings come from Node.Reading.crossing_matches.
For q from a to b and the forward tree r from c to d, the two exterior
legs must run from b to d and from c to a. -/
theorem joining_row {s' t' : T} {k : Path s' t'} {r : Path c d}
    {z' : ℝ → ℂ × ℂ} {g' : J → ℝ → ℂ}
    (curve : D.Leg (Y := Y) y τ U V P Q A f b d l)
    (line : E.Leg (Y := Y) y τ U V P Q A f c a k)
    (H : Node.NeckPiece (Y := Y) U V P Q A q z g)
    (N : Node.NeckPiece (Y := Y) U V P Q A r z' g')
    (hf : F.Matches y τ H.forward) (hr : R.reverse.Matches y τ N.backward) :
    Clock.RealizesRow (Y := Y) U V P Q A f ((pack ![F, D, R.reverse, E]).forms y τ)
      (fun h => ∑ i : Fin 4, ![pathEval (q.map f.continuous) h, pathEval l h,
        -pathEval (r.map f.continuous) h, pathEval k h] i) := by
  refine realizes_pack ![F, D, R.reverse, E] y τ
    (B := ![H.forward, curve.block, N.backward, line.block]) ?_
    (H.joining_row (f := f) N curve.block line.block
      curve.start curve.stop line.start line.stop l k curve.read line.read)
  intro i
  fin_cases i
  · exact hf
  · exact curve.matches_block
  · exact hr
  · exact line.matches_block

end Leg

end SectionConjecture.LogBound.PlaneAnchor.PeriodBlock
