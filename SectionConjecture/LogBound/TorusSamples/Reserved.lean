import SectionConjecture.LogBound.JointPlan.Centres.FixedColumns
import SectionConjecture.LogBound.TorusSamples.Test

/-!
# The reserved rows on the torus model

Proof-Bands §4. Before the multiple and the system on the open,
reserve one generator for every slot of the point presentation.
The torus test then maps its actual cleared rows into these columns.
The unused rows are zero, without increasing the clearing exponent.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.TorusSamples

noncomputable section

open SAV Filter Topology OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Transcendence.PeriodBounds.ReturnBounds
open AV SmallDivision Vertical Division Complexity Equations JetHeight
open Counterexample Counterexample.Coordinates Counterexample.Coordinates.Prepared
open Projection.Geometry
attribute [local instance] Counterexample.Coordinates.completedAlgebra

variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [CharZero k]
  [Algebra k (PadicAlgCl p)]
  {G : AbVar k} {U : Set G.sch.left} {m : ℕ} {y : G.Point (PadicAlgCl p)}
  {x : Counterexample G U m y} {c : x.Coordinates} {o : x.Original}
  {b : c.Prepared o.I.u} {f : b.Fixed} {C₁ : ℕ} {r : Stages f C₁}
  {E : IntermediateField f.π.F ℂ_[p]} {l : o.Charts f.π.toProjector}
  {s : l.Multiple} {D : s.Ring c}
  {σ ρ : Type} {u : σ → l.T.R} {z : ρ → l.T.R} {T : Tower l.sectionAtZero u}
  {α : Rate T.forms} {K : IntermediateField ℚ k} {e : ℕ}
  {H : D.ListOnOpen z α K e}

open OAI.NumberTheory.Transcendence.Groups JointPlan.Centres
open RationalJets
open scoped Classical

namespace Reserved

variable (V τ : Type) [Finite V] [Finite τ] (b : ℕ)

/-- Point coordinates with the torus variables. -/
def points : FI := by
  let _ := Fintype.ofFinite (V ⊕ τ)
  exact FI.of (V ⊕ τ)

/-- Original chart equations, all possible system equations and
the torus graph equations. -/
def generators : FI := by
  let _ := Fintype.ofFinite ((Fin b ⊕ V) ⊕ τ)
  exact FI.of ((Fin b ⊕ V) ⊕ τ)

/-- A format independent of the particular set of free coordinates. -/
abbrev systems (W : FI) (h d R : ℕ) :=
  FixedColumns.systems (points V τ) (generators V τ b) W h d R

variable {V τ b}

/-- An equation for a non-free coordinate uses its own original
index, even if the set of free coordinates varies. -/
def slots (free : Set V) :
    ((Fin b ⊕ ↥(freeᶜ)) ⊕ τ) ↪ ((Fin b ⊕ V) ⊕ τ) :=
  ((Function.Embedding.refl _).sumMap (Function.Embedding.subtype _)).sumMap
    (Function.Embedding.refl _)

end Reserved

variable {τ : Type} {P : Data k (Slots σ ρ f.π.a) τ}

/-- The padded row list of the given torus presentation, with the
same common clearing denominator as the original list. -/
def reservedRows (L : RationalRows.ListBound H P) (r R : ℕ) :=
  L.ground.clear (L.order r R) ∘ Jet.equations R
    (Jet.pad (Reserved.slots H.system.free) (P.graph (RationalRows.core T H.forms r)))

/-- The map into the equation block of the fixed marked register. -/
def position (H : D.ListOnOpen z α K e) (τ : Type) [Finite σ] [Finite ρ] [Finite τ]
    (W : FI) (h d R : ℕ) :
    Rows H τ R ↪
      (Reserved.systems (Slots σ ρ f.π.a) τ T.chart.count W h d R).shape.equations.α :=
  Jet.includeRows _ (Reserved.slots H.system.free) _

variable [Finite σ] [Finite ρ] [Finite τ] (L : RationalRows.ListBound H P)
  (W : FI) (h d r₀ R : ℕ)

/-- Each original cleared monomial multiple is the actual polynomial
at its reserved position. -/
theorem reserved_at (j : Rows H τ R) :
    reservedRows L r₀ R (position H τ W h d R j) = L.rows r₀ R j := by
  unfold reservedRows position RationalRows.Bound.rows
  exact congrArg (L.ground.clear (L.order r₀ R))
    (Jet.equations_pad (Reserved.slots H.system.free) (P.graph (RationalRows.core T H.forms r₀)) j)

/-- All the other positions contain the zero polynomial at every
division level. -/
theorem reserved_zero {j} (hj : j ∉ Set.range (position H τ W h d R)) :
    reservedRows L r₀ R j = 0 := by
  have hzero := Jet.equations_pad_zero (Reserved.slots H.system.free)
    (P.graph (RationalRows.core T H.forms r₀)) (R := R) hj
  refine (congrArg (L.ground.clear (L.order r₀ R)) hzero).trans ?_
  rw [Ground.clear, mul_zero]

omit [Finite σ] [Finite ρ] [Finite τ] in

/-- The cleared torus rows give the same span at each Taylor centre
and order. No new nonzero row enters the minor test. -/
theorem reserved_span (n : ℕ) (x : Slots σ ρ f.π.a ⊕ τ → k) :
    Submodule.span k (Set.range (Jet.Ambient.taylor n x ∘ reservedRows L r₀ R)) =
    Submodule.span k (Set.range (Jet.Ambient.taylor n x ∘ L.rows r₀ R)) := by
  apply Jet.span_pad (Reserved.slots H.system.free) (P.graph (RationalRows.core T H.forms r₀))
    R (Jet.Ambient.taylor n x ∘ L.ground.clear (L.order r₀ R))
  rw [Function.comp_apply, Ground.clear, mul_zero, map_zero]

end
end SectionConjecture.LogBound.TorusSamples
