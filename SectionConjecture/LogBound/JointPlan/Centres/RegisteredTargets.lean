import SectionConjecture.LogBound.JointPlan.Centres.OriginalOrdinal

/-!
# From the chosen marking to the two issued alphabets

Trcal 114–189. The moving and scalar charts each consist of the
change from the nominated coordinates followed by the assignment
to the corresponding prepared alphabet. Both act on one shifted
product and both cancel when that product is reset.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.JointPlan.Centres

open OAI.AlgebraicGeometry.ZilberPink
open OAI.NumberTheory.Transcendence PeriodBounds Groups DigitWindows
open Nonstandard Grid ValuedLattice MarkedWires
open Active Realization MeasuredFlags ProbeProducts ActiveRegister
open scoped Alphabet Schanuel.Circuit

attribute [local instance] Arena.Facts.holds StateSpace.CoreLaw.holds
  MarkedWires.Family.first MarkedWires.Family.second

variable {Z : Systems} {K : Region} {h d : ℕ} {Ω : Type}
    {U V : Type} [AddCommGroup U] [AddCommGroup V]

/-- The two entries of `BandCharts` determined by a marking and
the assignments from the marked coordinates. -/
def MarkedFibre.charts {R : Ingress Z K h d} (m : MarkedFibre R Ω) (ω : Ω)
    (eM : CTag Z.moving.α K ≃+ U) (eA : CTag (scalar Z).α K ≃+ V) :
    (CTag Z.moving.α K ≃+ U) × (CTag (scalar Z).α K ≃+ V) :=
  ⟨(m.moving ω).trans eM, (m.scalarChange ω).trans eA⟩

namespace FullLift.Original

variable {S : Flags.Survey} {sch : S.Schedule} {Q : GridInputs.Input sch} {N : ℕ}
    {vr : Grid.Rates} {G : GridInputs.Layer Q N vr}
    {a : Family Z.shape h d} {s p : ℕ} {u : ℕ → ℕ} {σ : ℕ → ℝ}
    {i : ℕ} {D : Display Z.shape} {B : LongBlocks Z}
    {R : Ingress Z (a.band (sch.scale i)) h d}
    {m : MarkedFibre R Ω} {ω : Ω} {z : (Q.engine i).arena (wireAt a s sch.scale i).X}

/-- The assignment to prepared alphabets preserves the full
unrestricted input. It acts on precisely the two marked factors,
so the reset uses the same ordinal and no second shift. -/
theorem registered (h₀ : Original G a s p u σ i D B m ω z)
    (eM : CTag Z.moving.α (a.band (sch.scale i)) ≃+ U)
    (eA : CTag (scalar Z).α (a.band (sch.scale i)) ≃+ V) :
    let e := m.charts ω eM eA
    let t := targets a s Q p G.sheet u σ i D B (m.moving ω) (m.scalarChange ω)
    let r := targets a s Q p G.sheet u σ i D B e.1 e.2
    r.moving = Schanuel.Circuit.run eM.toEquiv t.moving ∧
    r.scalar = Schanuel.Circuit.run eA.toEquiv t.scalar ∧
    Schanuel.Circuit.run r.e.toEquiv ((Q.engine i).arena.shift z (-ScaleCap.l)) =
      r.moving ⊠ r.scalar ∧
    Schanuel.Circuit.run (Schanuel.Circuit.invG r.e.toEquiv) (r.moving ⊠ r.scalar) =
      (Q.engine i).arena.shift z (-ScaleCap.l) := by
  intro e t r
  have hm : r.moving = Schanuel.Circuit.run eM.toEquiv t.moving :=
    Schanuel.Circuit.run_seq (X := (Q.engine i).arena) (m.moving ω).toEquiv eM.toEquiv _
  have ha : r.scalar = Schanuel.Circuit.run eA.toEquiv t.scalar :=
    Schanuel.Circuit.run_seq (X := (Q.engine i).arena) (m.scalarChange ω).toEquiv eA.toEquiv _
  have hp : Schanuel.Circuit.run r.e.toEquiv ((Q.engine i).arena.shift z (-ScaleCap.l)) =
      r.moving ⊠ r.scalar := by
    change Schanuel.Circuit.run (t.e.toEquiv ⨟ (eM.toEquiv ⨷ eA.toEquiv))
      ((Q.engine i).arena.shift z (-ScaleCap.l)) = _
    rw [Schanuel.Circuit.run_seq, h₀.product.2.1, Schanuel.Circuit.run_par, hm, ha]
  exact ⟨hm, ha, hp, by rw [← hp, Schanuel.Circuit.run_inv]⟩

end FullLift.Original
end SectionConjecture.LogBound.JointPlan.Centres
