import SectionConjecture.LogBound.TorusSelection.HorizontalSeed
import SectionConjecture.LogBound.TorusSelection.SeedRealization

/-!
# The horizontal frame on the joint cover

Adjoin the original lattice on a desk to the family being realized. Its
auxiliary line enters the joint translation once, at a single ordinary
vertex. The two passes involved in realizing the line give a composite
pass to the original desk. The resulting frame test uses exactly the
torsor of the graph at the chosen level.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.TorusSelection.Coverage

open SAV AV Vertical TorusCharts TorusCharts.Centre
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems
open Counterexample Counterexample.Coordinates Counterexample.Coordinates.Prepared
open TorusLevels OAI.NumberTheory.Transcendence.Groups JointPlan.Centres
open TraceCharts MarkedCharts
open scoped Polynomial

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
  {B : Centre U N K L'} {ε : ℝ}

open LevelTorsors

private theorem frames_of_eq {A : Hall} {I : Type} [Fintype I] [DecidableEq I]
    {X Y : ArithmeticSystem 2 A I} (hX : X.Integral) (hY : Y.Integral)
    (eq : X = Y) (j : ℕ) (T : Torsor A.A (GL I (ZMod (2 ^ j))))
    (h : IsFrameTorsor hX.onAnchorZ j T) : IsFrameTorsor hY.onAnchorZ j T := by
  subst Y
  exact h

/-- Use the actual frame of the iterated pullback to read transport along
the composite pass. This keeps the issued torsor, including its marking. -/
theorem composite_frames {A J D : Hall} (F : SeedFrames D) (h : Pass J D)
    (f : Pass A J) (j : ℕ) :
    IsFrameTorsor (F.integral.pull (h.comp f)).onAnchorZ j (((F.pull h).pull f).level j) :=
  frames_of_eq ((F.integral.pull h).pull f) (F.integral.pull (h.comp f))
    (F.system.pull_comp h f).symm j _ (((F.pull h).pull f).frames j)

/-- The geometric comparison required on the additional chart. The lifted
projection is chosen once, before any level or pair of tickets. -/
structure Horizontal.Desk (H : Horizontal B) where
  D : Hall
  C : Cage D
  ψ : D.A →+* H.T
  line_eq : C.map ψ = H.Q
  const : ∀ x : D.E, ∃ a : k, H.emb a = x ∧
    ψ (algebraMap D.E D.A x) = H.lift (Polynomial.C (B.spreadChart (MvPolynomial.C a)))
  h : Pass C.W D
  projection : h.toHom = C.baseHom
  F : SeedFrames D

namespace Horizontal.Desk

variable {H : Horizontal B} (P : H.Desk) {S : SeedInput B ε} (Y : SeedSystems S H.emb)

/-- Extend the family at the same time as the path diagram. -/
def adjoin : SeedSystems (S.addHorizontal H) H.emb where
  J₀ := fun | none => P.D | some t => Y.J₀ t
  C₀ := fun | none => P.C | some t => Y.C₀ t
  frames := fun | none => P.F.pull P.h | some t => Y.frames t
  ψ := fun | none => P.ψ | some t => Y.ψ t
  line_eq := fun | none => P.line_eq | some t => Y.line_eq t
  aux_eq := fun | none => rfl | some t => Y.aux_eq t
  const := fun | none => P.const | some t => Y.const t

private abbrev deskIndex (S : SeedInput B ε) (H : Horizontal B) : (S.addHorizontal H).Seed := none

local notation "extra" => deskIndex S H

local instance deskRing : CommRing ((S.addHorizontal H).T extra) := H.ring
local instance deskDomain : IsDomain ((S.addHorizontal H).T extra) := H.domain

variable {r : (S.addHorizontal H).joint.OnCover l.sectionAtZero (fun g : e.Y => g.val) H.emb}
    (R : (P.adjoin Y).Realization r)

/-- The actual pass of the horizontal frame. -/
def toDesk : Pass (R.line extra).cage.W P.D := P.h.comp (R.pass extra)

omit [Algebra.IsAlgebraic ℚ k] in
theorem toDesk_base : (P.toDesk Y R).toHom =
    (R.base extra).comp (R.line extra).cage.baseHom := by
  change P.h.toHom.comp (R.pass extra).toHom = _
  rw [P.projection]
  exact R.pass_base extra

omit [Algebra.IsAlgebraic ℚ k] in
/-- The horizontal ticket of this very joint graph can be used as the
input of the quotient comparison on the original lattice. -/
theorem atLevel (j : ℕ) :
    IsFrameTorsor (P.F.integral.pull (P.toDesk Y R)).onAnchorZ j ((R.frames extra).level j) :=
  composite_frames P.F P.h (R.pass extra) j

omit [Algebra.IsAlgebraic ℚ k] in
/-- All the added rooms are ordinary at the realized centre. -/
theorem ordinary {i : Fin (f.π.a + (model (Projection.Geometry.target f.π.toProjector)).dim)}
    (hr : (S.addHorizontal H).Translated H.emb i r)
    (j : Routes.Vertex Unit Empty 0) :
    (R.line extra).M.centre j ∉ (R.line extra).M.line.holes := by
  have := (R.line extra).fibre.some.toRingHom.domain_nontrivial
  exact Horizontal.regular (R.line extra).M j (S.horizontal_aux H hr j)

end Horizontal.Desk
end
end SectionConjecture.LogBound.TorusSelection.Coverage
