import SectionConjecture.LogBound.Equations.Padding
import SectionConjecture.LogBound.JointPlan.Centres.Hodge
import SectionConjecture.LogBound.JointPlan.Centres.ReducedGraph

/-!
# One column format for both systems

Proof-Bands §§4, 7 and Lemmas 12.2 and 17.1. The point variables and
a bound on the generators are fixed before the free coordinates in
the system on the open. The output includes time, the coefficient
and digit variables, and the three final coordinates on both sides.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.JointPlan.Centres

noncomputable section

open OAI.NumberTheory.Transcendence PeriodBounds Groups DigitWindows
open OAI.AlgebraicGeometry.ZilberPink Nonstandard Grid ValuedLattice
open scoped Alphabet
open MarkedWires Equations.Jet
open scoped Classical

namespace FixedColumns

variable (V T W : FI) (h d R : ℕ)

/-- The equation block contains a monomial multiple at every reserved slot. -/
def equations : FI :=
  let _ : Finite (Labels V.α T.α R) := labels_finite R
  let _ := Fintype.ofFinite (Labels V.α T.α R)
  FI.of (Labels V.α T.α R)

/-- Two copies of these inputs will occur in the shared register. -/
def inputs : FI :=
  let _ : Finite {m : V.α →₀ ℕ // 0 < m.degree ∧ m.degree < R} :=
    ((Finsupp.finite_of_degree_lt (σ := V.α) R).subset (fun _ hx => hx.2)).to_subtype
  let _ := Fintype.ofFinite (ScalarInputs V.α R)
  FI.of (ScalarInputs V.α R)

/-- Keep the six extra variables even on the short side. -/
abbrev outputVars : FI := FI.of (V.α ⊕ Fin 6)

def output : FI :=
  let _ : Finite {m : (outputVars V).α →₀ ℕ // m.degree < 2 * R - 1} :=
    (Finsupp.finite_of_degree_lt _).to_subtype
  let _ := Fintype.ofFinite {m : (outputVars V).α →₀ ℕ // m.degree < 2 * R - 1}
  FI.of {m : (outputVars V).α →₀ ℕ // m.degree < 2 * R - 1}

/-- This choice sees the ambient moving lattice and the number of
generator slots, independently of the later packet, arcs or lifts. -/
abbrev systems : Systems :=
  Restriction.systems W h d R (equations V T R) (inputs V R) (output V R)

/-- Realize the moving family on the declared column types and supply
the same diagram for every subsequence. -/
theorem integral (a : Restriction W h d R) (band : ℕ → Region)
    (frame : ∀ i, ShortTranslations.Frame h (band i).len) :
    ∃ f : Family (systems V T W h d R).shape h d, f.band = band ∧
      ∀ w, Nonempty (f.Integral w a.forgotten R) := by
  obtain ⟨b⟩ := a.basis
  exact ⟨b.family (equations V T R) (inputs V R) (output V R) band frame, rfl,
    fun w => ⟨b.integral _ _ _ band frame w⟩⟩

end FixedColumns

open FixedColumns

variable {S : Shape} {h d R : ℕ} {H : Ranks.Hodge h d R} (W T : FI)

/-- Extend a jet realization from its own equations to the fixed
generator slots. The common and arc jet coordinates are unchanged. -/
def JetData.onColumns (a : JetData S H) (ι : a.equationGenerators.α ↪ T.α) :
    JetData (systems a.pointVariables T W h d R).shape H where
  field := a.field
  embedding := a.embedding
  pointVariables := a.pointVariables
  equationGenerators := T
  torusAndLie := a.torusAndLie
  ordinary := a.ordinary
  generators := pad ι a.generators
  vanish := pad_vanish ι a.generators a.vanish
  equationColumns := Equiv.refl _
  inputColumns := Equiv.refl _
  displacement := a.displacement
  displacement_zero := a.displacement_zero
  commonCoordinates := a.commonCoordinates
  commonPoint := a.commonPoint
  commonTime := a.commonTime
  equations i := by rw [a.equations, complex_span_pad]
  arcCoordinates := a.arcCoordinates
  arcPoint := a.arcPoint
  arcTime := a.arcTime
  substitute := a.substitute

/-- Carry the Hodge record of the two nominated centres to the new
lists. The time coordinate occupies the first of the extra slots. -/
def HodgeData.onColumns (a : HodgeData S H) (ι : a.jets.equationGenerators.α ↪ T.α) :
    HodgeData (systems a.jets.pointVariables T W h d R).shape H where
  jets := a.jets.onColumns W T ι
  absolute_even := a.absolute_even
  order_pos := a.order_pos
  coefficient := a.coefficient
  weight := a.weight
  types := a.types
  symmetricTypes := a.symmetricTypes
  constant_hodge := a.constant_hodge
  omitted_step := a.omitted_step
  omitted_next := a.omitted_next
  outputVariables := outputVars a.jets.pointVariables
  outputCoordinates := (Function.Embedding.refl _).sumMap
    ⟨fun _ => 0, fun _ _ _ => Subsingleton.elim _ _⟩
  outputColumns := Equiv.refl _

end
end SectionConjecture.LogBound.JointPlan.Centres
