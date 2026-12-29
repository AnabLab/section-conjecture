import SectionConjecture.LogBound.PlaneAnchor.CutAxes

/-!
# One family of labelled nodes for the two pencils

For trperiod, Lemma `lem:gen`, C2.12–16, choose the two axes before
choosing any radii. Every upper branch is on the curve. For the other
branch keep separate the self-intersections and the points of the line.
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

local notation "eqn" => analyticPencil e (r.p.ψ ∘ W.a) b
local notation "ord" => cutCentre r e

/-- The two sorts of ordered axes, including both branches of the tree. -/
structure FamilyAxes where
  nodal : ∀ i, (eqn).Nodal p (ord i)
  inj : Function.Injective fun i => ord i p
  self : ∀ i : {i // pencilSigns S i ≠ 1},
    CutAxes r x e p b (some i.val) r.I.c (selfEnd r x i)
  line : ∀ i : Option {i // pencilSigns S i = 1},
    CutAxes r x e p b (i.map Subtype.val) r.I.l (lineEnd r x i)

/-- The labelled normalization determines the order of the axes. -/
theorem family_axes [BettiMarkingLaws] [TracePurity] [Cell.HBFinite]
    [T2Space (r.I.N.pt pt)] [FiniteDimensional ℂ B]
    (he : e p = x.toRingHom) (hol : ∀ r, AnalyticAt ℂ (fun t => e t r) p)
    (hb : ∀ i, IsUnit (MvPolynomial.eval (r.p.ψ ∘ W.ν i) (form b))) :
    Nonempty (FamilyAxes r x e p b) := by
  obtain ⟨F⟩ := cut_labels r x
  have h (i : Option G) : (eqn).Nodal p (ord i) ∧ Nonempty (Node.Charts eqn p (ord i)) :=
    analytic_nodes e hol (r.p.ψ ∘ W.a) b (fun j => r.p.ψ ∘ W.ν j) r.nodal hb (treeIndex G i)
  refine ⟨fun i => (h i).1, ?_, fun i => ?_, fun i => ?_⟩
  · simp only [cutCentre, he]
    exact F.distinct r x
  · exact (self_axes r x e p b F he i (h _).2.some).some
  · exact (line_axes r x e p b F he i (h _).2.some).some

namespace FamilyAxes

variable {r x e p b} (D : FamilyAxes r x e p b)

/-- The analytic charts used in both calls to the product construction. -/
def chart : ∀ i : Option G, Node.Charts eqn p (ord i)
  | none => (D.line none).charts
  | some i => if h : pencilSigns S i = 1 then (D.line (some ⟨i, h⟩)).charts
    else (D.self ⟨i, h⟩).charts

/-- Upper parameters on the curve, including P. -/
def high : ∀ i : Option G, BranchParam (upperEnd r x i)
  | none => (D.line none).upper
  | some i => if h : pencilSigns S i = 1 then (D.line (some ⟨i, h⟩)).upper
    else (D.self ⟨i, h⟩).upper

theorem upper (i : Option G) (g : Terms d → ℂ) :
    ∀ᶠ z in 𝓝 (0 : ℂ),
      let k := ((D.chart i).chart g).xy ((p, g, 0), 0, z)
      PSpace.Rep (r.planeView x (r.I.π.an pt (r.I.c.an pt ((D.high i).map z)))) ![k.2, 1, k.1] := by
  cases i with
  | none => exact ((D.line none).axes g).mono fun _ h => h.2
  | some i =>
    by_cases h : pencilSigns S i = 1
    · simp only [chart, high, dite_eq_left h]
      exact ((D.line (some ⟨i, h⟩)).axes g).mono fun _ v => v.2
    · simp only [chart, high, dite_eq_right h]
      exact ((D.self ⟨i, h⟩).axes g).mono fun _ v => v.2

theorem low_curve (i : {i // pencilSigns S i ≠ 1}) (g : Terms d → ℂ) :
    ∀ᶠ z in 𝓝 (0 : ℂ),
      let k := ((D.chart (some i.val)).chart g).xy ((p, g, 0), z, 0)
      PSpace.Rep (r.planeView x (r.I.π.an pt (r.I.c.an pt ((D.self i).lower.map z))))
        ![k.2, 1, k.1] := by
  simp only [chart, dite_eq_right i.property]
  exact ((D.self i).axes g).mono fun _ v => v.1

theorem low_line (i : Option {i // pencilSigns S i = 1}) (g : Terms d → ℂ) :
    ∀ᶠ z in 𝓝 (0 : ℂ),
      let k := ((D.chart (i.map Subtype.val)).chart g).xy ((p, g, 0), z, 0)
      PSpace.Rep (r.planeView x (r.I.π.an pt (r.I.l.an pt ((D.line i).lower.map z))))
        ![k.2, 1, k.1] := by
  cases i with
  | none => exact ((D.line none).axes g).mono fun _ v => v.1
  | some i =>
    simp only [Option.map_some, chart, dite_eq_left i.property]
    exact ((D.line (some i)).axes g).mono fun _ v => v.1

end FamilyAxes
end SectionConjecture.LogBound.PlaneAnchor.Relative.PlaneSpread.Source
