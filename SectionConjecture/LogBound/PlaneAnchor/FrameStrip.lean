import SectionConjecture.LogBound.PlaneAnchor.IncidenceBlocks
import SectionConjecture.LogBound.PlaneAnchor.PeriodFrame
import SectionConjecture.LogBound.PlaneAnchor.MarkedStrip

/-!
# A marked strip from the three types of rows

The reference slice and the original marks determine the same regular
factor at the face. Only the component and the corrected jump blocks
require separate invertibility tests. The waist block is evaluated on
the individual non-tree seams with the signed incidence convention.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneTest.MarkedPlane

open Filter Topology Matrix
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems GeometricFamilies Geo
open PlaneAnchor Smoothing Necks

variable {H : Hall} {G B : Type} [Fintype G] [DecidableEq G] [Fintype B] [DecidableEq B]
    (P : MarkedPlane H (G ⊕ B ⊕ G)) (join : G → Prop) [DecidablePred join]
    {k : G ⊕ B ⊕ G → ℕ} {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    {x : X} {w : X → ℂ} {s : X → ℂ → H.Mark}
    {F : ∀ i, (G ⊕ B ⊕ G) → Fin (k i) → X → ℂ → ℝ → ℂ}
    {U D : ∀ i, (G ⊕ B ⊕ G) → Fin (k i) → X → ℂ}
    {Y : Type*} {x₀ : Y} {V : ∀ i, (G ⊕ B ⊕ G) → Fin (k i) → Y → ℂ}

/-- The sheetwise input is the conclusion of subdivides_and_turn. Keep
the strip's marks and the analytic period entries for chart comparison. -/
theorem strip_of_rows [Comparison] {Q : Panel 2 H (G ⊕ B ⊕ G)}
    (real : Realizes (Cell.singleMap P.j) P.m P.a P.readings Q)
    (sheets : ∀ᶠ y in 𝓝 x, ∀ τ, Complex.exp (Node.spin * τ) = w y →
      P.Subdivides (s y τ) (fun i j r => F i j r y τ) ∧
      P.OneTurn (logRows B (Loops.incidence join)) (s y τ) (s y (τ + 1)))
    (expansions : ∀ i j r, Expansion x w (F i j r) (U i j r) (D i j r))
    (agree : ∀ i j r, U i j r x = V i j r x₀)
    (c : Module.Basis G ℚ (LinearMap.ker (Loops.incidenceQ join).mulVecLin))
    (e : (G ⊕ B ⊕ G) ≃ G ⊕ B ⊕ G)
    (ρ : G → (G ⊕ B ⊕ G) → ℂ)
    (waist : ∀ i j, PlaneAnchor.assemble V x₀ (.inl i) j = Node.spin * ρ i j)
    (residue : ∀ i j, ρ i (e.symm (.inl j)) = -algebraMap ℚ ℂ ((c j).val (some i)))
    (zero : ∀ i j, ρ i (e.symm (.inr j)) = 0)
    (component : IsUnit (reindex (Equiv.refl _) e (PlaneAnchor.assemble V x₀)).toBlocks₂₂.toBlocks₁₁)
    (jump : IsUnit (reindex (Equiv.refl _) e (PlaneAnchor.assemble V x₀)).toBlocks₂₂.toBlocks₂₂)
    (exact_on_components : ∀ j l,
      PlaneAnchor.assemble V x₀ (.inr (.inl j)) (e.symm (.inr (.inr l))) = 0) :
    ∃ L : MarkedStrip Q x w, L.mark = s ∧ L.N = logRows B (Loops.incidence join) ∧
      L.U = PlaneAnchor.assemble U ∧ L.U x = PlaneAnchor.assemble V x₀ ∧
      ∀ i j, AnalyticAt ℂ (fun y => L.U y i j) x := by
  have sq := (logRows_spec (J := B) (Loops.incidence join)).1
  have blocks := Loops.blocks_of_incidence join c _ e ρ waist residue zero component jump
    exact_on_components
  obtain ⟨eq, unit, reg, per⟩ := P.periods_at_face (F := F) (s := s) real sq
    (sheets.mono fun _ h z hz => (h z hz).1) expansions
    (sheets.mono fun _ h z hz => (h z hz).2) agree blocks
  refine ⟨MarkedStrip.ofExpansion s _ sq _ unit reg ?_ ?_, rfl, rfl, rfl, eq, reg⟩
  · exact sheets.mono fun _ h z hz => (h z hz).2.choose
  · exact per.mono fun _ h => h.2

end SectionConjecture.LogBound.PlaneTest.MarkedPlane
