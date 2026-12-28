import SectionConjecture.LogBound.MarkedCharts.LineModel
import SectionConjecture.LogBound.TorusSelection.SeedPrefix

/-!
# Adding one horizontal frame factor to the sampling diagram

A lattice on the base can use an extra vertex of its own, at the auxiliary
section of a punctured line. This factor has no moving path. It is included
before simultaneous translation, so that its sheets are counted by the same
product as the path vertices. The identification of the horizontal system
with a pullback from the base is separate.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.TorusSelection.Coverage

open SAV AV Vertical TorusCharts TorusCharts.Centre
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems
open Counterexample Counterexample.Coordinates Counterexample.Coordinates.Prepared
open TorusLevels OAI.NumberTheory.Transcendence.Groups JointPlan.Centres
open scoped Polynomial
open Filter Topology Set

attribute [local instance] Counterexample.Coordinates.completedAlgebra

noncomputable section

variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [CharZero k] [IsAlgClosed k]
  [Algebra.IsAlgebraic ℚ k] [Algebra k (PadicAlgCl p)]
  {G : AbVar k} {X : Set G.sch.left} {m : ℕ} {y : G.Point (PadicAlgCl p)}
  {c₀ : Counterexample G X m y} {c : c₀.Coordinates} {o : c₀.Original}
  {b : c.Prepared o.I.u} {f : b.Fixed} {l : o.Charts f.π.toProjector}
  {U : ScalarOpen l.φ.W.family} {e : Setup l}
  {N : ℕ} {K L' : Type} [Field K] [Field L']
  [Algebra (MvPolynomial (Fin f.π.a) U.C.R) K] [Algebra K L']

variable {B : Centre U N K L'} {ε : ℝ}

/-- A choice of line and cusp for the frame factor pulled back from the base. -/
structure Horizontal (B : Centre U N K L') where
  emb : k →+* ℂ
  T : Type
  [ring : CommRing T]
  [domain : IsDomain T]
  lift : B.ring[X] →+* T
  spec : T →+* B.ring
  etale : lift.Etale
  spec_lift : spec.comp lift = Polynomial.evalRingHom 0
  Q : PuncturedLineData T
  c₀ : T
  puncture : c₀ ∈ Q.holes

attribute [instance] Horizontal.ring Horizontal.domain

namespace Horizontal

variable (H : Horizontal B)

/-- Restrict the desk's auxiliary line to the face. -/
abbrev line := H.Q.map H.spec

abbrev cusp := H.spec H.c₀

omit [CharZero k] [IsAlgClosed k] [Algebra.IsAlgebraic ℚ k] in
theorem hole : H.cusp ∈ H.line.holes :=
  H.Q.mem_map_iff.mpr ⟨_, H.puncture, rfl⟩

/-- No edge and just one prescribed endpoint, away from all punctures. -/
def routes : B.Routes Unit Empty H.line.holes where
  start := Empty.elim
  finish := Empty.elim
  fixed _ := H.line.aux
  puncture q := q.val
  avoid _ _ := True
  separate x _ q _ := by
    apply sub_ne_zero.mp
    rw [← map_sub]
    exact ((H.line.clear q.val q.property).map x).ne_zero
  atC x _ := H.emb (x H.line.aux)
  path _ a := nomatch a
  cont _ a := nomatch a
  source _ a := nomatch a
  target _ a := nomatch a
  patches _ a := nomatch a
  cover _ a := nomatch a

/-- The empty path family needs no subdivision, for any chosen mesh. -/
def boxes (ε : ℝ) : PathBoxes H.routes.path H.routes.patches ε (0 + 2) where
  t i := if i = 0 then 0 else 1
  first := by simp
  last := by simp [Fin.ext_iff]
  mono := by
    intro i j hij
    by_cases hi : i = 0
    · simp [hi]
    · have hj : j ≠ 0 := by
        intro h
        subst j
        exact hi (le_antisymm hij (Fin.zero_le _))
      simp [hi, hj]
  z _ a := nomatch a
  r _ a := nomatch a
  positive _ a := nomatch a
  small _ a := nomatch a
  patch _ a := nomatch a
  arc _ a := nomatch a

/-- The extra factor occurs exactly once. -/
def vertex : Routes.Vertex Unit Empty 0 ≃ Unit where
  toFun _ := ()
  invFun := Sum.inl
  left_inv := by
    rintro (⟨⟩ | ⟨a, _⟩)
    · rfl
    · exact a.elim
  right_inv _ := rfl

omit [CharZero k] [Algebra.IsAlgebraic ℚ k] in
theorem fixed (ε : ℝ) : ∀ x : B.Fibre, ∀ j ∉ (H.routes.diagram (H.boxes ε)).move,
    x H.line.aux = (H.routes.diagram (H.boxes ε)).fixed x j := by
  rintro x (_ | ⟨a, _⟩) _
  · rfl
  · exact a.elim

omit [CharZero k] [Algebra.IsAlgebraic ℚ k] in
theorem clear (ε : ℝ) : (H.routes.diagram (H.boxes ε)).FixedClear H.line H.cusp
    (fun _ => H.line.aux) :=
  Paths.fixedClear_of_units _ _ _ _ H.hole (H.fixed ε) (fun _ _ => Or.inr H.line.clear)

omit [CharZero k] [IsAlgClosed k] [Algebra.IsAlgebraic ℚ k] in
theorem central : H.spec '' (H.Q.holes : Set H.T) = H.line.holes := by
  ext x
  exact (H.Q.mem_map_iff (f := H.spec) (j := x)).symm

end Horizontal

namespace SeedInput

variable (S : SeedInput B ε) (H : Horizontal B)

/-- Add the base lattice factor before choosing a translated cover.
Every old seed keeps its line chart, routes and subdivision literally. -/
def addHorizontal : SeedInput B ε where
  Seed := Option S.Seed
  E := fun | none => Unit | some t => S.E t
  A := fun | none => Empty | some t => S.A t
  Qh := fun | none => ↥H.line.holes | some t => S.Qh t
  finE := fun | none => inferInstanceAs (Finite Unit) | some t => S.finE t
  finA := fun | none => inferInstanceAs (Finite Empty) | some t => S.finA t
  finQ := fun | none => inferInstanceAs (Finite ↥H.line.holes) | some t => S.finQ t
  routes := fun | none => H.routes | some t => S.routes t
  depth := fun | none => 0 | some t => S.depth t
  boxes := fun | none => H.boxes ε | some t => S.boxes t
  line := fun | none => H.line | some t => S.line t
  cusp := fun | none => H.cusp | some t => S.cusp t
  w₀ := fun | none => fun _ => H.line.aux | some t => S.w₀ t
  clear := fun | none => H.clear ε | some t => S.clear t
  fixed := fun | none => H.fixed ε | some t => S.fixed t
  T := fun | none => H.T | some t => S.T t
  ring := fun | none => H.ring | some t => S.ring t
  domain := fun | none => H.domain | some t => S.domain t
  lift := fun | none => H.lift | some t => S.lift t
  spec := fun | none => H.spec | some t => S.spec t
  etale := fun | none => H.etale | some t => S.etale t
  spec_lift := fun | none => H.spec_lift | some t => S.spec_lift t
  Q := fun | none => H.Q | some t => S.Q t
  c₀ := fun | none => H.c₀ | some t => S.c₀ t
  hole := fun | none => H.puncture | some t => S.hole t
  central := fun | none => H.central | some t => S.central t
  cusp_eq := fun | none => rfl | some t => S.cusp_eq t

omit [Algebra.IsAlgebraic ℚ k] in
/-- The added vertex is still the ordinary auxiliary section after translation. -/
theorem horizontal_aux
    {i : Fin (f.π.a + (model (Projection.Geometry.target f.π.toProjector)).dim)}
    {r : (S.addHorizontal H).joint.OnCover l.sectionAtZero (fun g : e.Y => g.val) H.emb}
    (hr : (S.addHorizontal H).Translated H.emb i r) (j : Routes.Vertex Unit Empty 0) :
    (r.atSeed none).w j = H.line.aux := by
  apply hr.1 none j
  rintro ⟨⟨a, _⟩, _⟩
  exact a.elim

end SeedInput

namespace Horizontal

/-- An endpoint as in `SeedInput.horizontal_aux` remains away from all
punctures in any descended model, even if its chart is only étale. -/
theorem regular {k₁ E T J : Type} [Field k₁] [CharZero k₁] [CommRing E] [Nontrivial E]
    [CommRing T]
    {g : ℕ} {φ : MvPolynomial (Fin g) k₁ →+* E} {p₁ : E[X] →+* T} {q : T →+* E}
    {Q : PuncturedLineData T} {a : T} {w : J → E}
    (M : MarkedCharts.LineModel φ p₁ q Q a w) (j : J) (hw : w j = q Q.aux) :
    M.centre j ∉ M.line.holes := by
  intro hj
  have hx : M.D.toSpread (M.centre j) ∈ M.D.toSpread '' (M.line.holes : Set M.D.R) :=
    ⟨_, hj, rfl⟩
  rw [M.holes_specialize, M.centre_eq, hw] at hx
  obtain ⟨u, hu, he⟩ := hx
  have h := ((Q.clear u hu).map q).ne_zero
  exact h (by rw [map_sub, he, sub_self])

end Horizontal
end
end SectionConjecture.LogBound.TorusSelection.Coverage
