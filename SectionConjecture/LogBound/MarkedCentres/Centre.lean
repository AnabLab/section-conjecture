import SectionConjecture.LogBound.MarkedCentres.Branch

/-!
# The ordinary centre at every alternative

Equation (12.5). Keep the dyadic coordinates and the
embedding of the marked field together at the intermediate
division point.
-/

namespace SectionConjecture.LogBound.MarkedCentres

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
  {q : ℕ}

open OAI.NumberTheory.Transcendence PeriodBounds PeriodBounds.ExactCosts
open MarkedDraws
attribute [local instance] Packet.ground Packet.tower

variable (P : Packet r E D B W t i q) (a : P.Label)

/-- A marked lift and its full tower, parametrized by the
point construction and the matching condition. -/
structure Located {F L M : Type} [Field F] [Field L] [Field M]
    [CharZero L] [CharZero M] [Algebra.IsAlgebraic ℚ L] [Algebra F L] [Algebra F M]
    (k : Type) [Field k] [Algebra k M] {J : Type}
    (holds : J → (L →ₐ[F] M) → Prop) (Y : J → Type) (R : ∀ j, Y j → Type) where
  j : J
  φ : L →ₐ[F] M
  agrees : holds j φ
  ext : Extension k φ.toRingHom
  v : Y j
  g : R j v

/-- Data for the ordinary comparison at one fixed alternative.
The ground field embedding is relative to the chosen marked
sample, and the same representative controls all the roots. -/
abbrev Centre (H : D.ListOnOpen z α K e) :=
  Located k (Matches P a) (MarkedJets.Point H P.point) (fun _ v => MarkedJets.Roots v)

/-- This choice is made simultaneously for all alternatives
before taking the ordinary row on the draw. -/
theorem centres [Algebra.IsAlgebraic ℚ k] (H : D.ListOnOpen z α K e)
    (A : Patch T ℂ_[p]) (hs : A.ball.s ⊆ B.s) (hr : B.r ≤ A.ball.r)
    (hw : W ⊆ MarkedJets.domain H) : Nonempty (∀ a : P.Label, Centre P a H) := by
  refine ⟨fun a => Classical.choice ?_⟩
  obtain ⟨j, φ, -, hm⟩ := branch P a
  obtain ⟨x⟩ := extend k φ.toRingHom
  obtain ⟨v⟩ := MarkedJets.point H P.point j hw
  obtain ⟨g⟩ := MarkedJets.roots v A hs hr
  exact ⟨j, φ, hm, x, v, g⟩

end
end SectionConjecture.LogBound.MarkedCentres
