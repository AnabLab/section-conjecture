import SectionConjecture.LogBound.SeedGrid.Reflection
import OAI.NumberTheory.Transcendence.PeriodBounds.CuspComparison.QueryOperations
import OAI.NumberTheory.Transcendence.PeriodBounds.CuspComparison.PlaneOptima
import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Helpers.Address
import OAI.NumberTheory.Transcendence.PeriodBounds.LimitStates.Relabel
import OAI.NumberTheory.Transcendence.PeriodBounds.FullBand.BandProducts

/-!
# Upward transport of a phase test

[A, §F.8] for Appendix A and §23.8. Use a single refinement of
the radial filter throughout. The order inequality makes the
shear an exact equality of macroscopic objects. On representatives
this is only a negligible displacement, which suffices for
the phase transfer with the fractional carries.
-/

namespace SectionConjecture.LogBound.ActivationPlane

noncomputable section

open OAI.NumberTheory.Transcendence
open PeriodBounds CuspComparison LimitStates Schanuel.MovingFlags
open Schanuel.Circuit Schanuel.CAT
open Filter Topology Arena
open scoped Alphabet

local instance : FullBandLaws := FullBandLaws.holds
local instance : FullBand.Core := FullBand.Core.holds

variable [Digit] {α : Type} {B : Batch α} [B.VanishingBatch] {K : LogScale B.U}
variable {t : Therm} {I : Type} [Fintype I]
variable {m : ∀ i, Meter (B.arena i)}

omit [Digit] in
/-- The shear used to transfer the phase test, as an additive
equivalence on the labels of the product. -/
def slide (X : Type) [AddCommGroup X] : X × X ≃+ X × X where
  toEquiv := shear id
  map_add' x y := by
    ext <;> simp [Schanuel.shear_apply]
    abel

/-- Reading on the default inner ultrafilter is legitimate for
each radial estimate with the iterated quantifiers. -/
theorem deeper (B : Batch α) : B.deep.U.toFilter ≤ full B.U := by
  intro s h
  exact (default : LimitStates.Inner α).via_limit B.U (eventually_curry_iff.mp h)

variable {x y : BandFamily B t I} {X Y : FullBand B t I}

/-- The shear from the upper object into the lower one costs
zero on the macroscopic scale. -/
theorem shear_cost (hK : B.Trace K) (hx : x.Shows X) (hy : y.Shows Y) (hle : Y ≤ X) :
    Faint B.deep.U (fun p => K.height p.1)
      (fun p => displacement id (x.full p) (y.full p)) := by
  have h := hx.full.pack hy.full
  have s := h.run (fun p => slide (FullLabels I p))
  have e := (Obj.map_of_le (FullBand.full_le_full.mpr hle)).shear
  have zero := (s.sq_eq h).trans (by
    change (Obj.relabel (fun _ => shear id) _).sq _ = 0
    rw [e, Obj.sq_self])
  have z : B.deep.Negligible (fun p => displacement id (x.full p) (y.full p)) := zero
  refine (OAI.Analysis.Scale.negligible_iff.mp z).congr' (.of_forall fun p => ?_)
  change √(B.weight p.1) * _ = _
  dsimp only
  rw [hK.weight, Real.sqrt_inv, div_eq_inv_mul]

/-- The phase condition on one representative in the full
band. Keep all test lists, even those depending on both
the outer index and the radial index. -/
def Reads (K : LogScale B.U) (m : ∀ i, Meter (B.arena i))
    (x : BandFamily B t I) (q : Query I) : Prop :=
  QueryBound (B := fun p : α × ℕ => radial p.2) B.deep.U (fun p => K.height p.1)
    id (fun p => m p.1) t.u x.full q

/-- Monotonicity of the actual readings. -/
theorem transfer (hK : B.Trace K) (hm : AsymptoticMeasurements B.U K.height m)
    (hx : x.Shows X) (hy : y.Shows Y) (hle : Y ≤ X)
    {q : Query I} (hq : Reads K m y q) : Reads K m x q := by
  exact QueryBound.pull hq (hm.season.pull ((default : LimitStates.Inner α).rk B.U).tendsto)
    t.le (.of_forall fun _ => (StateSpace.caps_restrict ..).lower)
    (.of_forall fun _ => (StateSpace.caps_restrict ..).lower)
    (.of_forall fun _ => Straddles.radial' (Nat.zero_le _)) (shear_cost hK hx hy hle)

omit [B.VanishingBatch] in
/-- Restrict an original phase test to the full band. -/
theorem reads {q : Query I} (h : radialPass B.U K.height m t
    (fun i n => (x i).rho n) (fun _ _ => q)) : Reads K m x q :=
  fun Q _ w hw hb => (h Q w hw hb).mono_left (deeper B)

end
end SectionConjecture.LogBound.ActivationPlane
