import SectionConjecture.LogBound.JointPlan.Centres.MarkedChange
import SectionConjecture.LogBound.TorusSamples.Reserved
import SectionConjecture.LogBound.RationalJets.Embeddings
import SectionConjecture.LogBound.RationalJets.Equivalence

/-!
# The smooth target of the padded torus equations

Lemma 12.2 and trperiod 628–643. Starting with a smooth change for
rational graphs, keep the target at the original undivided point.
The additional positions of the fixed format carry zero equations.
The generators use the same clearing factor as the priced rows.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.RationalJets

open MvPolynomial Equations Equations.Jet

/-- The target of the original change stays fixed. No nonvanishing
hypothesis on the numerator or dependence on the order is required. -/
def ExtendsChange : Prop :=
  ∀ {σ τ κ ι : Type} {h n : ℕ}
    (P : Data ℂ σ τ) (x : σ → ℂ) (y : τ → ℂ) (f : κ → MvPolynomial σ ℂ)
    (E : Relations.System ℂ ι h) (a : ι → ℂ),
    (∀ j, aeval x (f j) = 0) → P.Defined x → P.Solves x y →
    Ambient.Change (n + 1) x f E a →
    Nonempty (Ambient.Change (n + 1) (Sum.elim x y) (P.graph f) E a)

end SectionConjecture.LogBound.RationalJets

namespace SectionConjecture.LogBound

noncomputable section

open MvPolynomial Equations Equations.Jet

namespace Equations.Jet.Ambient

variable {σ ι τ υ : Type} {h i : ℕ} {E : Relations.System ℂ ι h}
    {c : σ → ℂ} {a : ι → ℂ} {g : τ → MvPolynomial σ ℂ}

/-- Extra slots in the equation register contribute only zero to
the ideal of the Taylor expansions. -/
theorem ideal_pad (i : ℕ) (c : σ → ℂ) (f : τ ↪ υ) :
    Ideal.span (Set.range (taylor i c ∘ pad f g)) = Ideal.span (Set.range (taylor i c ∘ g)) := by
  apply le_antisymm
  · apply Ideal.span_le.mpr
    rintro _ ⟨j, rfl⟩
    by_cases hj : j ∈ Set.range f
    · obtain ⟨j, rfl⟩ := hj
      rw [Function.comp_apply, pad_at]
      exact Ideal.subset_span ⟨j, rfl⟩
    rw [Function.comp_apply, pad_zero _ _ hj, map_zero]
    exact Ideal.zero_mem _
  apply Ideal.span_mono
  rintro _ ⟨j, rfl⟩
  exact ⟨f j, by simp⟩

/-- Keep the change of coordinates when reserving extra equations. -/
def padChange (F : Change i c g E a) (f : τ ↪ υ) : Change i c (pad f g) E a where
  value := F.value
  at_centre := F.at_centre
  vanish j := by rw [ideal_pad]; exact F.vanish j
  recover j := by rw [ideal_pad]; exact F.recover j

/-- Padding followed by a common clearing in the coefficient field,
viewed under the same complex embedding as the original generators. -/
def padClearChange {k : Type} [Field k] [CharZero k] {A : Set k} {G : τ → MvPolynomial σ k}
    {v : k →+* ℂ} (F : Change i c (MvPolynomial.map v ∘ G) E a) (f : τ ↪ υ)
    (d : Complexity.Ground A) (m : ℕ) :
    Change i c (MvPolynomial.map v ∘ (d.clear m ∘ pad f G)) E a := by
  refine clearChange (padChange F f) ?_
  intro j
  refine ⟨v ((d.den : k) ^ m), (map_ne_zero v).mpr (d.nonzero _), ?_⟩
  rw [← map_pad]
  simp only [Function.comp_apply, Complexity.Ground.clear, map_mul, MvPolynomial.map_C]

end Equations.Jet.Ambient

namespace RationalJets.Data

variable {k σ τ κ ι : Type} [Field k] {h n : ℕ} {P : Data k σ τ}
    {x : σ → k} {y : τ → k} {f : κ → MvPolynomial σ k}
    {E : Relations.System ℂ ι h} {a : ι → ℂ} {v : k →+* ℂ}

/-- The graph theorem over the complex numbers applies to the
actual coefficient embedding of the graph over the ground field. -/
theorem graph_change (graph : ExtendsChange) (hf : ∀ j, aeval x (f j) = 0)
    (hx : P.Defined x) (hy : P.Solves x y)
    (F : Ambient.Change (n + 1) (v ∘ x) (MvPolynomial.map v ∘ f) E a) :
    Nonempty (Ambient.Change (n + 1) (v ∘ Sum.elim x y)
      (MvPolynomial.map v ∘ P.graph f) E a) := by
  have hc : v ∘ Sum.elim x y = Sum.elim (v ∘ x) (v ∘ y) := by
    funext j
    cases j <;> rfl
  have he (p : MvPolynomial σ k) :
      aeval (v ∘ x) (MvPolynomial.map v p) = v (aeval x p) :=
    Relations.System.evaluate v x p
  rw [P.over_graph, hc]
  refine graph _ _ _ _ _ _ ?_ ?_ ?_ F
  · intro j
    rw [Function.comp_apply, he, hf, map_zero]
  · intro j
    simp only [transport, Function.comp_apply, he]
    exact (hx j).map v
  · intro j
    simp only [transport, Function.comp_apply, he]
    rw [← map_mul, hy j]

end RationalJets.Data

namespace TorusSamples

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

open OAI.NumberTheory.Transcendence.Groups RationalJets

/-- Cleared generators of the torus graph in the fixed equation
register, before taking the monomial multiples for the test. -/
def reservedGenerators {τ : Type} {P : Data k (Slots σ ρ f.π.a) τ}
    (L : RationalRows.ListBound H P) (r R : ℕ) :=
  L.ground.clear (L.order r R) ∘
    pad (Reserved.slots H.system.free) (P.graph (RationalRows.core T H.forms r))

open OAI.NumberTheory.Transcendence PeriodBounds PeriodBounds.ExactCosts
open MarkedDraws MarkedCentres TorusCharts
attribute [local instance] Packet.ground Packet.tower

variable {B : Disk l.T ℂ_[p]} {W : Set (D.S → ℂ_[p])} {t i q R : ℕ}
    {P : Packet r E D B W t i q} {a : P.Label}
    {τ : Type} {V : Values l.T τ} {F : V.Presentation u}
    (L : RationalRows.ListBound H (F.slots ρ f.π.a)) (hv : V.Fits B)

/-- Vanishing of the original equations on the divided tuple,
before adjoining the new entries or clearing coefficients. -/
theorem core_vanish (C : Centre P a H) (n : ℕ) (j) :
    aeval (MarkedJets.entries C.g n) (RationalRows.core T H.forms n j) = 0 :=
  (RationalJets.valid (H.valid C.v.g C.v.avoid) (AlgHom.id k k) n (C.g.q n)
    (C.g.divides n) (C.g.allowed n n)).vanish j

/-- The enlarged, padded and cleared generators vanish at the
actual torus centre for every cutoff. -/
theorem reservedGenerators_vanish (C : Centre P a H) (R : ℕ) (j) :
    aeval (TorusCharts.entries hv C.g (r.level i))
      (reservedGenerators L (r.level i) R j) = 0 := by
  have hs := marked_solution hv F C.g (r.level i)
  exact (L.ground.vanish_iff _).mpr
    (pad_vanish (Reserved.slots H.system.free) _ (hs.2.extend (core_vanish C (r.level i))) j)

/-- The smooth target from the original division pullback, before
adjoining coordinates or clearing denominators. -/
theorem core_change (smooth : H.Smooth) (C : Centre P a H)
    (n : ℕ) (v : k →+* ℂ) (j : ℕ) :
    Nonempty (Ambient.Change (j + 1)
      (v ∘ MarkedJets.entries C.g n)
      (MvPolynomial.map v ∘ RationalRows.core T H.forms n)
      (H.system.baseChange v) (v ∘ (D.evaluate C.v.g z).entries u)) := by
  exact T.complex_change (r := n) (E := H.system) (Y := D.evaluate C.v.g z) H.forms
    ((D.evaluate C.v.g z).maps_divide l.sectionAtZero (C.g.q n)
      (Nat.cast_ne_zero.mpr (by positivity)) (C.g.divides n))
    (C.g.allowed n n) (smooth C.v.g C.v.avoid) v j

/-- The smooth target at the original point works simultaneously for
the graph, the fixed register and the common scalar clearing, at
every order below the cutoff and every embedding of the lift. -/
theorem reserved_change (graph : ExtendsChange) (smooth : H.Smooth) (C : Centre P a H)
    (w : qbar →+* ℂ) (j : Fin R) :
    Nonempty (Ambient.Change (j.val + 1)
      ((w.comp C.ext.toQ) ∘ TorusCharts.entries hv C.g (r.level i))
      (MvPolynomial.map (w.comp C.ext.toQ) ∘ reservedGenerators L (r.level i) R)
      (H.system.baseChange (w.comp C.ext.toQ))
      ((w.comp C.ext.toQ) ∘ (D.evaluate C.v.g z).entries u)) := by
  let n := r.level i
  have hs := marked_solution hv F C.g n
  let M := Classical.choice (core_change smooth C n (w.comp C.ext.toQ) j.val)
  exact (Data.graph_change graph (core_vanish C n) hs.1 hs.2 M).map
    fun M' => Ambient.padClearChange M' (Reserved.slots H.system.free) L.ground (L.order n R)

end TorusSamples
end
end SectionConjecture.LogBound
