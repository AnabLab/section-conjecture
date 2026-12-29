import SectionConjecture.LogBound.PlaneAnchor.OrderedEnds
import SectionConjecture.LogBound.PlaneAnchor.SourceAxis
import SectionConjecture.LogBound.PlaneAnchor.ComponentDimension

/-!
# The two normalized axis parameters for every marked attachment

C2.12–16 of trperiod, Lemma `lem:gen`. The chosen axes work at every
free coefficient. The lower component is the original curve at a
self-node and the joining line at every other attachment, including P.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.Relative.PlaneSpread.Source

open AlgebraicGeometry CategoryTheory Filter Topology Smoothing
open OAI.NumberTheory.Transcendence Analytic PeriodBounds MarkedSystems GeometricFamilies Betti
open PlaneEquation

variable {H J : Hall} {s₀ : H.Mark} {S : PlaneSpread H.A (H.loc s₀).toRingHom}
    {d : ℕ} {W : S.Source d} (r : W.Restriction J) (x : J.Pt)

local notation "G" => ((S.o ⊕ S.a) ⊕ Unit)
local notation "pt" => J.seat x

variable {B : Type} [NormedAddCommGroup B] [NormedSpace ℂ B]
    (e : B → J.A →+* ℂ) (p : B) (b : Terms d → J.A)

/-- The same centres in each base chart, retaining the two branch labels. -/
def cutCentre (i : Option G) (t : B) : ℂ × ℂ :=
  (e t (r.p.ψ (W.ν (treeIndex G i) 2)), e t (r.p.ψ (W.ν (treeIndex G i) 0)))

local notation "eqn" => analyticPencil e (r.p.ψ ∘ W.a) b

/-- Both branches in a single analytic node chart. -/
structure CutAxes (i : Option G) {T : SchFT J.A} (l : T ⟶ r.I.N) (v : T.pt pt) where
  charts : Node.Charts eqn p (cutCentre r e i)
  lower : BranchParam v
  upper : BranchParam (upperEnd r x i)
  axes : ∀ g : Terms d → ℂ, ∀ᶠ z in 𝓝 (0 : ℂ),
    let h := (charts.chart g).xy ((p, g, 0), z, 0)
    let k := (charts.chart g).xy ((p, g, 0), 0, z)
    PSpace.Rep (r.planeView x (r.I.π.an pt (l.an pt (lower.map z)))) ![h.2, 1, h.1] ∧
    PSpace.Rep (r.planeView x (r.I.π.an pt (r.I.c.an pt (upper.map z)))) ![k.2, 1, k.1]

variable [BettiMarkingLaws] [TracePurity] [Cell.HBFinite]
    (F : CutLabels r x) (he : e p = x.toRingHom)

include F he in
set_option maxHeartbeats 400000 in
omit [TracePurity] [Cell.HBFinite] in
/-- The lower branch of a self-node is the false preimage on the curve. -/
theorem self_axes [T2Space (r.I.N.pt pt)] (i : {i // pencilSigns S i ≠ 1})
    (A : Node.Charts eqn p (cutCentre r e (some i.val))) :
    Nonempty (CutAxes r x e p b (some i.val) r.I.c (selfEnd r x i)) := by
  let : Finite (r.I.E.pt pt) := Finite.of_equiv (Option G) F.nodes
  have dim := (r.component_dimension x).2
  obtain ⟨C, a, f, axes⟩ := r.ordered_node x e p he b A r.I.c
    (fun _ _ h => Sum.inl_injective ((r.I.hN pt).injective h)) (F.nodes (some i.val))
    (upperEnd r x (some i.val)) (selfEnd r x i) (dim _) (dim _)
    (F.upper r x (some i.val)) (F.lower_self r x i)
    (by rw [cutCentre, he]; exact F.reps _)
  exact ⟨C, a, f, axes⟩

include F he in
set_option maxHeartbeats 400000 in
/-- Every line attachment, including the tree, uses the lower line branch. -/
theorem line_axes [T2Space (r.I.N.pt pt)] (i : Option {i // pencilSigns S i = 1})
    (A : Node.Charts eqn p (cutCentre r e (i.map Subtype.val))) :
    Nonempty (CutAxes r x e p b (i.map Subtype.val) r.I.l (lineEnd r x i)) := by
  let : Finite (r.I.E.pt pt) := Finite.of_equiv (Option G) F.nodes
  obtain ⟨C, a, f, axes⟩ := r.ordered_node x e p he b A r.I.l
    (fun _ _ h => Sum.inr_injective ((r.I.hN pt).injective h)) (F.nodes (i.map Subtype.val))
    (upperEnd r x (i.map Subtype.val)) (lineEnd r x i) ((r.component_dimension x).2 _)
    ((r.joining_dimension x).2.1 _) (F.upper r x (i.map Subtype.val)) (F.lower_line r x i)
    (by rw [cutCentre, he]; exact F.reps _)
  exact ⟨C, a, f, axes⟩

end SectionConjecture.LogBound.PlaneAnchor.Relative.PlaneSpread.Source
