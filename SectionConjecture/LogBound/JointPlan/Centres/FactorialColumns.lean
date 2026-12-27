import SectionConjecture.LogBound.JointPlan.Centres.FixedColumns

/-!
# Reserving the factorial coordinate on both lists

Proof-Bands §4 and pocode 148–201 and 365–373. In the finite
polynomial identity from openai/math, J is an extra coordinate.
Include the fixed algebraic basis variable with the point variables
in the output only. The other six slots are time, binary base, ramp,
denominator, shutter and factorial. The point equations and the two
copies of the scalar inputs retain their original variables.
-/

namespace SectionConjecture.LogBound.JointPlan.Centres

noncomputable section

open OAI.NumberTheory.Transcendence PeriodBounds Groups DigitWindows
open MarkedWires Equations.Jet FixedColumns
open scoped Classical

namespace FactorialColumns

variable (V T W : FI) (h d R : ℕ)

/-- Include the basis variable in the output jets only. -/
abbrev withBasis : FI := FI.of (V.α ⊕ Unit)

abbrev outputSpace : FI := outputVars (withBasis V)

/-- Same moving, coefficient, equation and scalar input blocks as
before, with all output monomials of degree less than 2R−1 in the
enlarged variable list. -/
abbrev systems : Systems :=
  Restriction.systems W h d R (equations V T R) (inputs V R) (output (withBasis V) R)

/-- The projective family uses the enlarged O block on every subsequence. -/
theorem integral (a : Restriction W h d R) (band : ℕ → Region)
    (frame : ∀ i, ShortTranslations.Frame h (band i).len) :
    ∃ f : Family (systems V T W h d R).shape h d, f.band = band ∧
      ∀ w, Nonempty (f.Integral w a.forgotten R) := by
  obtain ⟨b⟩ := a.basis
  exact ⟨b.family (equations V T R) (inputs V R) (output (withBasis V) R) band frame, rfl,
    fun w => ⟨b.integral _ _ _ band frame w⟩⟩

/-- Point displacements retain their indices and time is the first slot. -/
def coordinates : (V.α ⊕ Unit) ↪ (outputSpace V).α :=
  (Function.Embedding.inl).sumMap ⟨fun _ => 0, fun _ _ _ => Subsingleton.elim _ _⟩

variable {S : Shape} {h d R : ℕ} {H : Ranks.Hodge h d R} {V}

/-- The output enlargement preserves the padded equation jets. -/
def jets (a : JetData S H) (ι : a.equationGenerators.α ↪ T.α) :
    JetData (systems a.pointVariables T W h d R).shape H :=
  { a.onColumns W T ι with
    equationColumns := Equiv.refl _
    inputColumns := Equiv.refl _ }

/-- The same two Hodge structures can use all seven output variables
on both lists. This changes no point or time displacement. -/
def onColumns (a : HodgeData S H) (ι : a.jets.equationGenerators.α ↪ T.α) :
    HodgeData (systems a.jets.pointVariables T W h d R).shape H :=
  { a with
    jets := jets T W a.jets ι
    outputVariables := outputSpace a.jets.pointVariables
    outputCoordinates := coordinates a.jets.pointVariables
    outputColumns := Equiv.refl _ }

end FactorialColumns
end
end SectionConjecture.LogBound.JointPlan.Centres
