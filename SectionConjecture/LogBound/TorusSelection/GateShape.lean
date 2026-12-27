import SectionConjecture.LogBound.TorusSelection.Setup
import SectionConjecture.LogBound.TorusSamples.Reserved
import SectionConjecture.LogBound.JointPlan.Centres.FactorialLayout
import SectionConjecture.LogBound.JointPlan.Centres.PairedDisplays
import SectionConjecture.LogBound.JointPlan.Centres.DistanceCap

/-!
# A fixed register for the gate lists

Proof-Bands §§3–7, trperiod 1238–1256, trrank 66–99 and pocode 148–176.
Reserve one slot per possible generator, the translated torus coordinates,
one algebraic basis letter and all six remaining output variables. The
registers and width precede the reading time and tolerance in `gate_lists`.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.TorusSelection.Setup

noncomputable section

open SAV AV Filter Division TorusSamples
open OAI.NumberTheory.Transcendence PeriodBounds Groups
open JointPlan Centres MarkedWires MarkedWindows
open scoped Classical

attribute [local instance] Counterexample.Coordinates.completedAlgebra

variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [CharZero k] [Algebra k (PadicAlgCl p)]
  {G : AbVar k} {U : Set G.sch.left} {m : ℕ} {y : G.Point (PadicAlgCl p)}
  {x : Counterexample G U m y} {c : x.Coordinates} {o : x.Original}
  {b : c.Prepared o.I.u} {f : b.Fixed} {l : o.Charts f.π.toProjector}
  (e : Setup l) (W : FI) (d R : ℕ)


/-- The tower generators occur twice, then the projected Lie variables
and the torus entries of the translated centre. -/
abbrev gatePoints : FI := Reserved.points (Slots e.Y e.Y f.π.a) (Fin (2 * f.π.a))

/-- The number of equation slots is fixed before choosing the free
coordinates of the model on the open. -/
abbrev gateGenerators : FI :=
  Reserved.generators (Slots e.Y e.Y f.π.a) (Fin (2 * f.π.a)) e.T.chart.count

/-- The systems used by the retained rows and both sides of the frame.
In particular the output reserves the basis letter from the start. -/
abbrev gateSystems : Systems :=
  FactorialColumns.systems e.gatePoints e.gateGenerators W (2 * f.π.a) d R

section Tape

variable {R} (hR : 1 < R) (anchor : Fin (2 * f.π.a))

/-- The selected entries are in the final, torus, block of the point list. -/
abbrev gateParameters :=
  FactorialColumns.parameters e.gatePoints e.gateGenerators W hR Sum.inr anchor

/-- Identify the duplicate columns and output monomials of the installed
wire list with those used to calculate the two scalar changes. -/
abbrev gateLayout : RegisterMatch.Layout (e.gateSystems W d R)
    (e.gateParameters W hR anchor).model (Request (2 * f.π.a) d) (2 * R - 2) :=
  FactorialColumns.layout e.gatePoints e.gateGenerators W d hR Sum.inr anchor

/-- The two steps use the physical tape on this very layout. All the
selected logarithms, including the repeated copies, are the designated
torus entries under the physical equivalence. -/
theorem gate_tape
    (T : PhysicalTape e.gatePoints (e.gateParameters W hR anchor) (Request (2 * f.π.a) d))
    (hc : T.coord = Equiv.refl (Coding.OutputJets.output e.gatePoints)) :
    let L := e.gateLayout W d hR anchor
    (∀ s, FinalReturns.tape L (T.base s) T.w T.r = T.step s) ∧
      ∀ j : Fin (2 * f.π.a) ⊕ Request (2 * f.π.a) d, L.shape.sel j =
        T.coord (.inl (.inl (.inr (PolynomialCopies.fold anchor (Request (2 * f.π.a) d) j)))) := by
  intro L
  refine ⟨fun _ => rfl, fun j => ?_⟩
  rw [hc]
  rfl

end Tape

variable {W d R} {b₀ : CentralBand} {w u : ℕ → ℕ} {U₀ : Filter ℕ}
  (F : JointPlan.Frame (e.gateSystems W d R).shape (2 * f.π.a) d)

/-- The same width pays for the preimage and the displayed pair. The
two family equalities are reflexive for `LiftPairing.pairedFrame` and
still hold after installing the measured distances. -/
theorem gate_wires (common arc : WireSide W (2 * f.π.a) d R b₀)
    (hr : Module.finrank ℤ common.source.read.ker = Module.finrank ℤ arc.source.read.ker)
    (hw : Tendsto w U₀ atTop) (sq : ∀ i, u i = w i ^ 2) {ε : ℝ} (hε : 0 < ε) :
    let Z := e.gateSystems W d R
    F.common = common.family Z.equations Z.inputs Z.output →
    F.arc = arc.family Z.equations Z.inputs Z.output →
    ScalarCopy.Fits (b₀.preimage ∘ w) u U₀ b₀.width ∧
      (F.wires w b₀.width ε).Fits u U₀ ∧ (F.wires w b₀.width ε).Short u U₀ ∧
      F.common.Room w u b₀.radius U₀ ∧ F.arc.Room w u b₀.radius U₀ ∧
      F.ArcOrders w b₀.width ε U₀ := by
  intro Z hc ha
  have hu : Tendsto u U₀ atTop := tendsto_atTop_mono
    (fun i => (Nat.le_self_pow (by decide : 2 ≠ 0) (w i)).trans_eq (sq i).symm) hw
  obtain ⟨fit, h₁, h₂, _, orders⟩ :=
    common.basis.wire_bounds arc.basis Z.equations Z.inputs Z.output b₀
      common.polynomial arc.polynomial F hc ha hr hu (Eventually.of_forall sq) ε
  obtain ⟨_, _, _, _, short⟩ := (F.wires w b₀.width ε).bounds hε fit sq hw
  exact ⟨b₀.fits_preimage hu (Eventually.of_forall sq), fit, short, h₁, h₂, orders⟩

/-- The register levels in the distance cap can be read directly from
the arithmetic presentation used by the installed native comparisons. -/
theorem gate_cap (band : CentralBand) (w : ℕ → ℕ) (ε : ℝ) (t i : ℕ) :
    let S := (e.gateSystems W d R).shape
    let B : Realization.Bands := ⟨S.format band.width, S.format band.width⟩
    let s := (F.presentation w band.width ε i).s
    JointPlan.Frame.distanceCap S band.width ε t ^ 2 =
      ((t : ℝ) ^ 2 + 1) * (((↑(s + 4) : ℝ) ^ 2 + 1) * ((B.exponent : ℝ) + 1)) + 1 := by
  intro S B s
  exact Real.sq_sqrt (by positivity)

end
end SectionConjecture.LogBound.TorusSelection.Setup
