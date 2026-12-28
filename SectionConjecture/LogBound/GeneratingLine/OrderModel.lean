import SectionConjecture.LogBound.GeneratingLine.OrderFamily
import SectionConjecture.LogBound.TorusCharts.GenericData
import SectionConjecture.LogBound.TorusCharts.SpreadModel

/-!
# The marking field including all the ordered extensions

Trmark 95–119 and 155–186. Adjoin the finitely many requested
values before making the principal shrink and choosing the
torsion point. Any model of that extension containing those
values will do, including one selected with further tests.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.TorusCharts.Spread.Model

variable {R K Ω : Type} [CommRing R] [Field K] [Field Ω] [Algebra R K]
    [Algebra K Ω] {L : IntermediateField K Ω} {b : R}

variable (M : Model b K L)

/-- Scalar map, including the principal shrink. -/
def scalar : R →+* M.ring :=
  (algebraMap (Localization.Away (b * M.b)) M.ring).comp
    (algebraMap R (Localization.Away (b * M.b)))

theorem scalar_etale : M.scalar.Etale :=
  RingHom.Etale.stableUnderComposition _ _
    (RingHom.etale_algebraMap.mpr (Algebra.Etale.of_isLocalizationAway (b * M.b)))
    (RingHom.etale_algebraMap.mpr M.etale)

/-- The generic point seen in the original ambient field. -/
def genericPoint : M.ring →+* Ω := L.val.toRingHom.comp M.e

theorem generic_injective : Function.Injective M.genericPoint :=
  L.val.injective.comp M.injective

theorem generic_scalar : M.genericPoint.comp M.scalar = (algebraMap K Ω).comp (algebraMap R K) :=
  RingHom.ext fun r => congrArg L.val (M.base r)

end SectionConjecture.LogBound.TorusCharts.Spread.Model

namespace SectionConjecture.LogBound.SeedEstimates.GeneratingLine

open TorusCharts GenericData

variable {R E K Ω J : Type} [CommRing R] [CommRing E] [Field K] [Field Ω]
    [Algebra R K] [Algebra K Ω] {T : J → Type} [∀ j, CommRing (T j)]
    (i : R →+* E) (z : E →+* Ω) (a : ∀ j, E →+* T j) (x : ∀ j, T j →+* Ω)

/-- The final field is a single finite extension. In particular the
chosen point at every ordering is the image of the same generic
point of the spread. -/
theorem order_model [Finite J] (hi : i.Etale)
    (hz : z.comp i = (algebraMap K Ω).comp (algebraMap R K))
    (ha : ∀ j, (a j).Etale) (hx : ∀ j, (x j).comp (a j) = z) :
    ∃ L : IntermediateField K Ω, FiniteDimensional K L ∧
      ∃ t : Set L, t.Finite ∧ ∀ {b : R} (M : Spread.Model b K L), t ⊆ Set.range M.e →
        Nonempty (OrderMaps i z a x M.scalar M.genericPoint) := by
  obtain ⟨s, hs, alg, get⟩ := order_family i z a x hi hz ha hx
  let y : s → Ω := Subtype.val
  have : Finite s := hs.to_subtype
  refine ⟨markingField K y, GenericData.finite K y (fun w => alg w w.property),
    Set.range (entry K y), Set.finite_range _, ?_⟩
  intro b M reg
  apply get M.scalar M.genericPoint M.scalar_etale M.generic_injective M.generic_scalar
  intro w hw
  obtain ⟨r, hr⟩ := reg (Set.mem_range_self (f := entry K y) ⟨w, hw⟩)
  exact ⟨r, congrArg (markingField K y).val hr⟩

end SectionConjecture.LogBound.SeedEstimates.GeneratingLine
