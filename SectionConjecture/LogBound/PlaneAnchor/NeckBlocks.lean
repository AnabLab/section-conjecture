import SectionConjecture.LogBound.PlaneAnchor.CycleBlocks
import SectionConjecture.LogBound.PlaneAnchor.LocalBlocks
import SectionConjecture.LogBound.PlaneAnchor.PairedReadings

/-!
# A single pair of readings for all rows

The graph rows and waist rows use identical readings, even when several
graph cycles run over the same tree cylinder. The reference densities
therefore determine the whole waist block.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.Node

variable {S G E B : Type} [NormedAddCommGroup S] [NormedSpace ℂ S]
    [NormedAddCommGroup G] [NormedSpace ℂ G]
    {p : S} {g : G} {A A₀ : Option E → Chart S G} {u v c : Option E → ℂ}
    {N : (E ⊕ B ⊕ E) → (S × G × ℂ) × ℂ × ℂ → ℂ} {join : E → Prop}

/-- The two central equalities come from Charts.paired_readings. -/
structure NeckBlocks (A A₀ : Option E → Chart S G) (p : S) (g : G)
    (N : (E ⊕ B ⊕ E) → (S × G × ℂ) × ℂ × ℂ → ℂ)
    (u v c : Option E → ℂ) where
  moving : ∀ e, Reading (A e) p g N (u e) (v e) (c e)
  reference : ∀ e, Reading (A₀ e) p 0 N (u e) (v e) (c e)
  agree : ∀ e j, (moving e).finitePart j (p, g, 0) = (reference e).finitePart j (p, 0, 0) ∧
    (moving e).slope j (p, g, 0) = (reference e).slope j (p, 0, 0)

namespace NeckBlocks

variable (D : NeckBlocks A A₀ p g N u v c)

/-- All the exterior periods are obtained from regular arc chains. -/
abbrev ArcBlock (E B : Type) (p : S) (g : G) :=
  PeriodBlock (E ⊕ B ⊕ E) (p, g, (0 : ℂ)) (fun y => y.2.2) (p, (0 : G), (0 : ℂ))

variable (comp : B → ArcBlock E B p g) (curve : E → ArcBlock E B p g)
    (line : ∀ i, join i → ArcBlock E B p g)

/-- Use the same non-tree reading for the waist and for the forward crossing. -/
def cycles : CycleBlocks B join (p, g, (0 : ℂ)) (fun y => y.2.2) (p, (0 : G), (0 : ℂ)) where
  waist i := (D.moving (some i)).waistBlock (D.reference (some i)) (fun j => (D.agree _ j).2)
  component := comp
  crossing e := (D.moving e).crossingBlock (D.reference e) (fun j => (D.agree _ j).1)
  curve := curve
  line := line

/-- The first test in CycleBlocks.strip uses the density on the first branch. -/
theorem waist {F : Pencil S G} {r : ℝ} [FiniteDimensional ℂ S] [FiniteDimensional ℂ G]
    (W : ReadingWindow F A₀ p 0 N r)
    (hu : ∀ e, ‖u e‖ < r) (hv : ∀ e, ‖v e‖ < r) (i : E) (j : E ⊕ B ⊕ E) :
    ((D.cycles comp curve line).waist i).total j (p, 0, 0) =
      spin * (A₀ (some i)).density (N j) ((p, 0, 0), 0) := by
  obtain ⟨h₁, h₂⟩ := W.split_bounds hu hv (some i) j
  exact ((D.moving (some i)).waist_total (D.reference (some i))
    (fun j => (D.agree _ j).2) j _).trans
      ((D.reference (some i)).waist_origin (W.analytic _) j (W.split _ j) h₁ h₂)

theorem crossing (e : Option E) (j : E ⊕ B ⊕ E) :
    ((D.cycles comp curve line).crossing e).total j (p, 0, 0) =
      (D.reference e).finitePart j (p, 0, 0) :=
  (D.moving e).crossing_total (D.reference e) (fun j => (D.agree _ j).1) j _

end NeckBlocks
end SectionConjecture.LogBound.PlaneAnchor.Node
