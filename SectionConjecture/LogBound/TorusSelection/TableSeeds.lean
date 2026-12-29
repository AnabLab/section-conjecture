import SectionConjecture.LogBound.TorusCharts.PinnedPaths
import SectionConjecture.LogBound.TorusSelection.SeedSource
import SectionConjecture.LogBound.TorusSelection.IndexedDesks

/-!
# Attach the ordered composite seeds to the slot diagram

Trmark 95–119, 163–220. At one order, take one component for each
display and code, including those with no detector slots. The slots
are a separate summand, as are the horizontal systems. Each composite
brings its own full tower and all the functions marking its old tour.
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


namespace SeedBase

/-- Apply to `CodeSeed.base` and the preliminary tours produced on
each ordered hall. The map and pass are the ones along which the full
tuple has already been pulled back. -/
structure Tables {σ : k →+* ℂ} (S : SeedBase B σ) (e : Setup l) where
  J : S.Seed → Type
  I : S.Seed → Type
  H : S.Seed → Type
  [fj : ∀ t, Finite (J t)]
  [fi : ∀ t, Finite (I t)]
  [fh : ∀ t, Finite (H t)]
  D : ∀ t, B.Paths (J t) (I t) (H t)
  tour : ∀ t, (D t).OnCover l.sectionAtZero (fun g : e.Y => g.val) σ
  listed : ∀ t, (tour t).Listed (S.line t) (S.cusp t)
  line : ∀ t, SeedLine (tour t) (S.lift t) (S.spec t) (S.line t) (S.Q t) (S.lifted t)
  base : ∀ t, Hom (line t).hall (S.J₀ t)
  base_eq : ∀ t, (line t).M.D.incl.comp (base t).ψ = S.ψ t
  cage_eq : ∀ t, (line t).cage = (S.C₀ t).pull (base t)
  pass : ∀ t, Pass (line t).cage.W (S.C₀ t).W
  pass_base : ∀ t, (S.C₀ t).baseHom.comp (pass t).toHom = (base t).comp (line t).cage.baseHom
  pass_w : ∀ t, (pass t).ψ (S.C₀ t).w = (line t).cage.w

attribute [instance] Tables.fj Tables.fi Tables.fh

namespace Tables

variable {σ : k →+* ℂ} {S : SeedBase B σ} (A : S.Tables e)

/-- The prescribed system, not just its degree. -/
def ledger (t : S.Seed) : Σ J, SeedFrames J :=
  ⟨(A.line t).cage.W, (S.frames t).pull (A.pass t)⟩

/-- Coordinates of the preliminary tour, including the cusp. -/
abbrev coord (t : S.Seed) := (A.line t).M.centre

/-- All preliminary tours are installed with their actual vertex functions. -/
def pinned (ε : ℝ) : SeedInput B ε where
  Seed := S.Seed
  E := A.J
  A _ := Empty
  Qh t := A.I t ⊕ A.H t
  routes t := (A.tour t).pinned
  depth _ := 0
  boxes t := (A.tour t).pinnedBoxes ε
  line := S.line
  cusp := S.cusp
  w₀ t := (A.tour t).pinnedValue
  clear t := ((A.tour t).pinned_clear ε (A.listed t)).1
  fixed t := ((A.tour t).pinned_clear ε (A.listed t)).2
  T := S.T
  ring := S.ring
  domain := S.domain
  lift := S.lift
  spec := S.spec
  etale := S.etale
  spec_lift := S.spec_lift
  Q := S.Q
  c₀ := S.lifted
  hole := S.hole
  central := S.central
  cusp_eq := S.cusp_eq

def systems (ε : ℝ) : SeedSystems (A.pinned ε) σ where
  J₀ := S.J₀
  C₀ := S.C₀
  frames := S.frames
  ψ := S.ψ
  line_eq := S.line_eq
  aux_eq := S.aux_eq
  const := S.const

end Tables
end SeedBase

/-- Use distinct names for the slot and composite lines. -/
def SeedInput.join (S T : SeedInput B ε) : SeedInput B ε where
  Seed := S.Seed ⊕ T.Seed
  E := fun | .inl i => S.E i | .inr t => T.E t
  A := fun | .inl i => S.A i | .inr t => T.A t
  Qh := fun | .inl i => S.Qh i | .inr t => T.Qh t
  finE := fun | .inl i => S.finE i | .inr t => T.finE t
  finA := fun | .inl i => S.finA i | .inr t => T.finA t
  finQ := fun | .inl i => S.finQ i | .inr t => T.finQ t
  routes := fun | .inl i => S.routes i | .inr t => T.routes t
  depth := fun | .inl i => S.depth i | .inr t => T.depth t
  boxes := fun | .inl i => S.boxes i | .inr t => T.boxes t
  line := fun | .inl i => S.line i | .inr t => T.line t
  cusp := fun | .inl i => S.cusp i | .inr t => T.cusp t
  w₀ := fun | .inl i => S.w₀ i | .inr t => T.w₀ t
  clear := fun | .inl i => S.clear i | .inr t => T.clear t
  fixed := fun | .inl i => S.fixed i | .inr t => T.fixed t
  T := fun | .inl i => S.T i | .inr t => T.T t
  ring := fun | .inl i => S.ring i | .inr t => T.ring t
  domain := fun | .inl i => S.domain i | .inr t => T.domain t
  lift := fun | .inl i => S.lift i | .inr t => T.lift t
  spec := fun | .inl i => S.spec i | .inr t => T.spec t
  etale := fun | .inl i => S.etale i | .inr t => T.etale t
  spec_lift := fun | .inl i => S.spec_lift i | .inr t => T.spec_lift t
  Q := fun | .inl i => S.Q i | .inr t => T.Q t
  c₀ := fun | .inl i => S.c₀ i | .inr t => T.c₀ t
  hole := fun | .inl i => S.hole i | .inr t => T.hole t
  central := fun | .inl i => S.central i | .inr t => T.central t
  cusp_eq := fun | .inl i => S.cusp_eq i | .inr t => T.cusp_eq t

def SeedSystems.join {S T : SeedInput B ε} {σ : k →+* ℂ} (Y : SeedSystems S σ)
    (Z : SeedSystems T σ) : SeedSystems (S.join T) σ where
  J₀ := fun | .inl i => Y.J₀ i | .inr t => Z.J₀ t
  C₀ := fun | .inl i => Y.C₀ i | .inr t => Z.C₀ t
  frames := fun | .inl i => Y.frames i | .inr t => Z.frames t
  ψ := fun | .inl i => Y.ψ i | .inr t => Z.ψ t
  line_eq := fun | .inl i => Y.line_eq i | .inr t => Z.line_eq t
  aux_eq := fun | .inl i => Y.aux_eq i | .inr t => Z.aux_eq t
  const := fun | .inl i => Y.const i | .inr t => Z.const t

end
end SectionConjecture.LogBound.TorusSelection.Coverage
