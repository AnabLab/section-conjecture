import SectionConjecture.LogBound.MarkedCentres.Conjugate

/-!
# Changing a labelled centre to one scalar embedding

Proof-GroundFields §§2–4. The correction on k fixes the finite
coefficients selected before drawing the sample. Only algebraic
points use the correction. The complex embedding is unchanged.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.MarkedCentres

open IntermediateField OAI.NumberTheory.Transcendence PeriodBounds.ExactCosts

private theorem scalar_bijective {k : Type} [Field k] [CharZero k] [IsAlgClosed k]
    (χ : k →+* qbar) : Function.Bijective χ := by
  let : Algebra k qbar := χ.toAlgebra
  have : IsScalarTower ℚ k qbar := .of_algebraMap_eq' (RingHom.ext_rat _ _)
  have := Algebra.IsAlgebraic.tower_top (K := ℚ) (A := qbar) k
  exact IsAlgClosed.algebraMap_bijective_of_isIntegral (k := k) (K := qbar)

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

variable {P : Packet r E D B W t i q} (C : ∀ a : P.Label, Centre P a H)
  {K₀ : IntermediateField ℚ k} (hK : TorusCharts.Contains E K₀)

include hK in
/-- Any two labels admit a change on the algebraic closure fixing
the whole included field. The same change works for all embeddings
of the algebraic numbers into an archimedean or receiver field. -/
theorem change_constants (a a₀ : P.Label) :
    ∃ g : k ≃+* k, (∀ x ∈ K₀, g x = x) ∧ (C a₀).ext.toQ.comp g.toRingHom = (C a).ext.toQ := by
  let j := RingEquiv.ofBijective (C a₀).ext.toQ (scalar_bijective _)
  let g := (RingEquiv.ofBijective (C a).ext.toQ (scalar_bijective _)).trans j.symm
  have hg (x : k) : (C a₀).ext.toQ (g x) = (C a).ext.toQ x :=
    j.apply_symm_apply _
  refine ⟨g, fun x hx => (C a₀).ext.toQ.injective ?_, RingHom.ext hg⟩
  exact (hg x).trans (common_image C a a₀ ⟨x, hx⟩ hK)

end SectionConjecture.LogBound.MarkedCentres
