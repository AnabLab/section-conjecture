import SectionConjecture.LogBound.RationalRows.Tower
import SectionConjecture.LogBound.RationalRows.Matrices
import SectionConjecture.LogBound.MarkedJets.Matrix

/-!
# The enlarged list at the actual marked centre

Lemma 12.2 (`lem:equations`). Start with the algebraic division
chosen on the marked sheet. The graph needs only its value on
that point.
-/

namespace SectionConjecture.LogBound.RationalRows

noncomputable section

open SAV Filter Topology OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Transcendence.PeriodBounds.ReturnBounds
open AV SmallDivision Vertical Division Complexity Equations JetHeight
open Counterexample Counterexample.Coordinates Counterexample.Coordinates.Prepared
open Projection.Geometry
attribute [local instance] Counterexample.Coordinates.completedAlgebra

variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [CharZero k] [IsAlgClosed k]
  [Algebra k (PadicAlgCl p)]
  {G : AbVar k} {U : Set G.sch.left} {m : ℕ} {y : G.Point (PadicAlgCl p)}
  {x : Counterexample G U m y} {c : x.Coordinates} {o : x.Original}
  {b : c.Prepared o.I.u} {f : b.Fixed} {C₁ : ℕ} {r : Stages f C₁}
  {E : IntermediateField f.π.F ℂ_[p]} {l : o.Charts f.π.toProjector}
  {s : l.Multiple} {D : s.Ring c}
  {σ ρ : Type} {u : σ → l.T.R} {z : ρ → l.T.R} {T : Tower l.sectionAtZero u}
  {α : Rate T.forms} {K : IntermediateField ℚ k} {e : ℕ}
  {H : D.ListOnOpen z α K e}
  {B : Disk l.T ℂ_[p]} {W : Set (D.S → ℂ_[p])} {t i : ℕ}
  {S : r.Selected E D B W t i} {j : S.C.sample.R.reps}

open RationalJets MarkedJets

variable {τ : Type} {P : Data k (Slots σ ρ f.π.a) τ}

/-- Bounds for precisely the system selected on the model. -/
abbrev ListBound (H : D.ListOnOpen z α K e) (P : Data k (Slots σ ρ f.π.a) τ) :=
  Bound (weight lie) α.exponent (P.graph ∘ core T H.forms)

omit [IsAlgClosed k] in
/-- Fix the new field even though the model equations depend
on the chosen multiple. -/
theorem prepare_list [Algebra.IsAlgebraic ℚ k] (A : Extra P) (H : D.ListOnOpen z α K e) :
    ∃ L : ListBound H P, L.ground.field = K ⊔ A.ground.field := by
  obtain ⟨L, hl⟩ := extended A H.list
  exact ⟨L, hl.trans (congrArg (· ⊔ A.ground.field) H.ground)⟩

variable [Finite σ] [Finite ρ] [Finite τ]
  {v : Point H S j} (g : Roots v) (n : ℕ) (y' : τ → k)
  (hx : P.Defined (MarkedJets.entries g n)) (hy : P.Solves (MarkedJets.entries g n) y')

include hx hy

omit [IsAlgClosed k] in
/-- The combined equations hold before clearing and have the
required codimension for every order and embedding. -/
theorem at_centre :
    Valid (2 * f.π.a) (Sum.elim (MarkedJets.entries g n) y') ((P.graph ∘ core T H.forms) n) :=
  graph (H.valid v.g v.avoid) (AlgHom.id k k) n (g.q n) (g.divides n)
    (g.allowed n n) y' hx hy

omit [IsAlgClosed k] in
/-- No change of point or of denominators in passing to the
integral list. -/
theorem vanish (L : ListBound H P) (R : ℕ) (b) :
    MvPolynomial.aeval (Sum.elim (MarkedJets.entries g n) y') (L.rows n R b) = 0 :=
  L.vanish (at_centre g n y' hx hy) R b

omit [IsAlgClosed k] in
/-- One maximal minor of the extended Taylor matrix for every
embedding of this centre. -/
theorem pivot [Algebra.IsAlgebraic ℚ k] (L : ListBound H P) (a R : ℕ) (ha : a + 1 ≤ R) :
    let q := Sum.elim (MarkedJets.entries g n) y'
    ∃ J : Pivot (matrix (a + 1) (algebraMap k k) q (L.rows n R)),
      Nat.card (Column (Slots σ ρ f.π.a ⊕ τ) (a + 1)) - J.index.1.val ≤
        (a + 1) ^ (2 * f.π.a - 1) ∧
      ∀ w : k →+* ℂ, J.index.1.val =
        Module.finrank ℂ (Jet.images (a + 1) w q (L.rows n R)) := by
  exact L.common (at_centre g n y' hx hy) a R ha

end
end SectionConjecture.LogBound.RationalRows
