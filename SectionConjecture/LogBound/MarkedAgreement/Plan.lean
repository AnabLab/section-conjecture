import SectionConjecture.LogBound.MarkedCentres.Receivers
import SectionConjecture.LogBound.MarkedTransfer.Transport
import SectionConjecture.LogBound.MarkedJets.Preparation

/-!
# The one finite extension before all marked samples

Section 12. Fix the field on the smallest ring before the selection argument supplies a larger one.
-/

namespace SectionConjecture.LogBound.MarkedAgreement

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

open MarkedCentres MarkedTransfer
variable {A : MarkedJets.Preparation T z}

/-- Choices made on the original model before asking for the
extension and the enlarged model of Proposition 12.1. -/
structure Plan (s : l.Multiple) (c : x.Coordinates) (A : MarkedJets.Preparation T z) where
  base : s.Ring c
  minimal : ∀ D : s.Ring c, base.S ≤ D.S
  list : base.ListOnOpen z A.rate A.field A.exponent
  coefficients : Finset k
  works : Controls list coefficients

omit [IsAlgClosed k] in
/-- A plan exists for the chosen multiple, with no dependence
on the auxiliary extension or the selected stages. -/
theorem plan [Finite σ] [Finite ρ] (s : l.Multiple) (c : x.Coordinates)
    (A : MarkedJets.Preparation T z) : Nonempty (Plan s c A) := by
  obtain ⟨D, hd⟩ := smallest s c
  obtain ⟨H⟩ := A.model c s D
  obtain ⟨W, hW⟩ := transport H
  exact ⟨D, hd, H, W, hW⟩

variable (X : Plan s c A)

/-- The whole equation field and all the finite chart tests
are retained in the same ground extension. -/
def Plan.Included (E : IntermediateField f.π.F ℂ_[p]) : Prop :=
  (∀ a ∈ X.coefficients, algebraMap k ℂ_[p] a ∈ E) ∧
  (∀ a ∈ A.field, algebraMap k ℂ_[p] a ∈ E)

omit [IsAlgClosed k] in
/-- A single finite enlargement suffices, even with prescribed
prior ground data. Every later extension keeps the tests. -/
theorem Plan.enlarge [Algebra.IsAlgebraic ℚ k]
    (E : IntermediateField f.π.F ℂ_[p]) [FiniteDimensional f.π.F E] :
    ∃ E₀ : IntermediateField f.π.F ℂ_[p], FiniteDimensional f.π.F E₀ ∧ E ≤ E₀ ∧
      ∀ E' : IntermediateField f.π.F ℂ_[p], E₀ ≤ E' → X.Included E' := by
  let L := IntermediateField.adjoin ℚ (X.coefficients : Set k)
  have : FiniteDimensional ℚ L := IntermediateField.finiteDimensional_adjoin
    (fun x _ => Algebra.IsIntegral.isIntegral x)
  have : FiniteDimensional ℚ A.field := A.finite
  obtain ⟨E₀, hf, he, hh⟩ := include_field (L ⊔ A.field) E
  refine ⟨E₀, hf, he, fun E' h => ⟨?_, ?_⟩⟩
  · intro a ha
    exact h (hh a ((show L ≤ L ⊔ A.field from le_sup_left)
      (IntermediateField.subset_adjoin ℚ _ ha)))
  · exact fun a ha => h (hh a ((show A.field ≤ L ⊔ A.field from le_sup_right) ha))

/-- Impose the principal open of the original presentation even
when the marked sample uses a larger ring. -/
def Plan.guard (D : s.Ring c) : Set (D.S → ℂ_[p]) :=
  {φ | φ (Subalgebra.inclusion D.input X.list.avoid) ≠ 0}

omit [IsAlgClosed k] in
/-- The original denominator stays nonzero in a neighborhood
of the local centre on every enlarged model. -/
theorem Plan.neighborhood (D : s.Ring c) :
    X.guard D ∈ 𝓝 (D.localPoint : D.S → ℂ_[p]) := by
  let v := Subalgebra.inclusion D.input X.list.avoid
  have hn : D.S.val v ≠ 0 := fun h => X.list.nz (Subtype.ext h)
  filter_upwards [D.nonzero (fun _ : Unit => v) (fun _ => hn)] with φ h
  exact h ()

end
end SectionConjecture.LogBound.MarkedAgreement
