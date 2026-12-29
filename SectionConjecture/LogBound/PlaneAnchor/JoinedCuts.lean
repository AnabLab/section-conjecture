import SectionConjecture.LogBound.PlaneAnchor.NormalizedPaths
import SectionConjecture.LogBound.PlaneAnchor.MatchedCuts

/-!
# One choice of cuts for the two marked exteriors

For trperiod, Lemma `lem:gen`, C2.12–16. Choose a common positive
radius after the axes, first variations, numerator functions and basis
of the component loops are fixed. The two systems use one set of
normalized paths and the same endpoints on both sides of each neck.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.Relative.PlaneSpread.Source.AxisDomains

open AlgebraicGeometry CategoryTheory Filter Topology Metric Set Smoothing PlaneEquation
open OAI.NumberTheory.Transcendence Analytic PeriodBounds MarkedSystems

variable {H J : Hall} {s₀ : H.Mark} {S : PlaneSpread H.A (H.loc s₀).toRingHom}
    {d : ℕ} {W : S.Source d} {r : W.Restriction J} {x : J.Pt}
    {B : Type} [NormedAddCommGroup B] [NormedSpace ℂ B]
    {e : B → J.A →+* ℂ} {p : B} {b : Terms d → J.A}
    {D : FamilyAxes r x e p b} (A : AxisDomains D)
    {N : Type} [DecidableEq N] (M : ComponentBasis N (branchEnds r x ∪ atInfinity r x))

local notation "G" => ((S.o ⊕ S.a) ⊕ Unit)
local notation "pt" => J.seat x
local notation "F" => analyticPencil e (r.p.ψ ∘ W.a) b
local notation "par" => (B × (Terms d → ℂ) × ℂ)

/-- The two cut readings retain their own free coefficients but share
the radius, the logarithm at each crossing and every normalized path. -/
structure JoinedCuts (g : Terms d → ℂ)
    (f : (G ⊕ N ⊕ G) → par × ℂ × ℂ → ℂ) where
  u : ℝ
  paths : A.NormalizedPaths M u
  moving : ∀ z ∈ closedBall (0 : ℂ) u, A.Reads g z
  fixed : ∀ z ∈ closedBall (0 : ℂ) u, A.Reads 0 z
  ρ : ℝ
  U : Node.Chart.SeamWindow F (fun i : Option G => (D.chart i).chart g) p g
  V : Node.Chart.SeamWindow F (fun i : Option G => (D.chart i).chart 0) p 0
  cuts : Node.MatchedCuts D.chart f U V ρ (fun _ => u) (fun _ => u)

/-- All simultaneous smallness conditions are eventual for positive radii. -/
theorem joined_cuts [Fintype N] [FiniteDimensional ℂ B]
    [T2Space (r.I.C.pt pt)] [PathConnectedSpace (r.I.C.pt pt)]
    [T2Space (r.I.J.pt pt)] [PathConnectedSpace (r.I.J.pt pt)]
    (g : Terms d → ℂ)
    (f : (G ⊕ N ⊕ G) → par × ℂ × ℂ → ℂ)
    (dim : PureDim (r.I.C.pt pt) 1) (dimJ : PureDim (r.I.J.pt pt) 1)
    (hol : ∀ j k z, AnalyticAt ℂ (f j) ((p, k, 0), z))
    (face : ∀ j y k z, f j ((y, k, 0), z) = f j ((y, 0, 0), z)) :
    Nonempty (JoinedCuts A M g f) := by
  obtain ⟨ρ, -, U, V, -, -, δ, hδ, -, pick⟩ :=
    Node.matched_cuts D.chart D.nodal D.inj g hol face
  have small : ∀ᶠ u : ℝ in 𝓝[>] 0, u < δ := mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hδ)
  obtain ⟨u, ⟨paths⟩, left, right, lt⟩ := ((A.normalized_paths M dim dimJ).and
    ((A.reads g).and ((A.reads 0).and small))).exists
  have ne : (u : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr paths.positive.ne'
  have below : ‖(u : ℂ)‖ < δ := by
    simpa only [Complex.norm_real, Real.norm_eq_abs, abs_of_pos paths.positive] using lt
  exact ⟨⟨u, paths, left, right, ρ, U, V, (pick (fun _ => u) (fun _ => u)
    (fun _ => ne) (fun _ => ne) (fun _ => below) (fun _ => below)).some⟩⟩

end SectionConjecture.LogBound.PlaneAnchor.Relative.PlaneSpread.Source.AxisDomains
