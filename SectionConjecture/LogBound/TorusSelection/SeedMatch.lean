import SectionConjecture.LogBound.TorusExpansion.SeedReceipt
import SectionConjecture.LogBound.TorusSelection.MatchEvents

/-!
# From registered packets to physical matching

Part of #2098 and #2120. The geometric witnesses refer to the
original sequence. Additional conditions on its use of the prescribed
banks pass unchanged to the acceptance test through `keep`.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.TorusSelection

noncomputable section

open SAV IntermediateField Filter Topology
open OAI.NumberTheory.Transcendence.PeriodBounds.ReturnBounds
open AV Marking AffinePackets Fibres SmallDivision
open Counterexample.Coordinates.Prepared

attribute [local instance] Counterexample.Coordinates.completedAlgebra

variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [CharZero k]
  [Algebra.IsAlgebraic ℚ k] [Algebra k (PadicAlgCl p)]
  {G : AbVar k} {U : Set G.sch.left} {m : ℕ} {y : G.Point (PadicAlgCl p)}
  {x : Counterexample G U m y} {c : x.Coordinates} {o : x.Original}
  {b : c.Prepared o.I.u} {f : b.Fixed} {l : o.Charts f.π.toProjector}

open OAI.NumberTheory.Transcendence PeriodBounds PeriodBounds.ExactCosts
open Counterexample.Original.Charts
open AV.Local Vertical.Coefficients RowAssembly
open Counterexample Counterexample.Coordinates
open MarkedSelection TorusCharts MarkedTransfer Vertical Division

namespace Coverage

open TorusLevels OAI.NumberTheory.Transcendence.Groups
open scoped Classical

variable {e : Setup l}
variable {a : StageAt e} {u : RegisterAt a}
variable [NumberField f.π.F] [Algebra f.π.F ℂ] {z : LocalAt u}
open MarkedTransfer TorusCharts TraceCharts TorusExpansion TorusExpansion.Interpolation
open MovingGates MarkedCharts Projection.Geometry MarkedSystems InverseChart
open OAI.NumberTheory.Transcendence.Arith Puiseux TorusLevels LocalSplitting
open LocalSplitting.Receiver LocalSplitting.Receiver.Pullback TorusSamples
attribute [local instance] PairPatch.ring PairPatch.alg

variable [IsAlgClosed k]
  {q : WorkingAt z} {v : BudgetAt z}

set_option maxHeartbeats 400000 in
/-- Keep the seed registration on the actual tower and the two actual
copies of its coordinates. The extra predicate in `seedTests` is where
the comparison with the issued banks is retained. -/
inductive Registration (b : SequenceAt q v) : Type 1 where
  | seeds
      {nᵣ N : ℕ} {Vᵣ : Universal (target f.π.toProjector) nᵣ} {Uᵣ : ScalarOpen Vᵣ.family}
      {Kᵣ Lᵣ : Type} [Field Kᵣ] [Field Lᵣ] [Algebra (MvPolynomial (Fin nᵣ) Uᵣ.C.R) Kᵣ]
      [Algebra Kᵣ Lᵣ] {Bᵣ : TorusCharts.Centre Uᵣ N Kᵣ Lᵣ}
      {Sd : Type} {Jᵣ Iᵣ Hᵣ : Sd → Type} {D : ∀ t, Bᵣ.Paths (Jᵣ t) (Iᵣ t) (Hᵣ t)}
      {σᵣ : k →+* ℂ} {sᵣ : Vᵣ.family.Normalized l.T} {ι : Type} {zᵣ : ι → l.T.R}
      {C : (Centre.Paths.jointPaths D).OnCover sᵣ zᵣ σᵣ}
      [Module.Finite (Localization.Away C.P.d) (C.P.Cover Bᵣ.ring)]
      {lines : SeedLines C} [∀ t, Fintype (Jᵣ t)] [∀ t, DecidableEq (Jᵣ t)]
      [IsDomain Bᵣ.ring] [Nontrivial (C.P.Cover Bᵣ.ring)]
      [Module.Free (Localization.Away C.P.d) (C.P.Cover Bᵣ.ring)]
      [Algebra.Etale (Localization.Away C.P.d) (C.P.Cover Bᵣ.ring)]
      [Fintype Sd] {K₀ : IntermediateField ℚ k} {ν : Parameters l.T.origin (fun y : e.Y => y.val)}
      {m₀ c₀ : ℕ}
      {Q : ArcInput (Reserved.points (Slots e.Y e.Y f.π.a) (Fin (2 * f.π.a))) K₀ z.J a.R₀}
      {A : OnTower Q.ground z.hv z.hw (fun y : e.Y => y.val) ν m₀}
      {B : PairPatch l.T C.P.d ((fun y : e.Y => y.val) ∘ ν.index) ν.coord}
      {H₀ : B.RightData} {Y : Interpolation A c₀ z.data}
      {R₀ ε δ : ℝ} {F : ∀ t, SeedFrames (lines.line t).cage.W}
      {b₀ : Sd → ℕ} {h₀ : ∀ t, 1 ≤ b₀ t} {C₀ : ℕ} {lifts : ℕ+}
      (reg : SeedRegister lines B H₀ Y a.r R₀ ε δ F b₀ h₀ C₀ lifts b)

variable {b : SequenceAt q v}

/-- The test used for acceptance refers to the original positions and
their actual lifts and roots. -/
def Registration.tests (R : Registration b) : b.EventTests := by
  cases R
  rename_i reg
  exact reg.tests

omit [Algebra.IsAlgebraic ℚ k] [NumberField ↥f.π.F] in
theorem Registration.supplied (R : Registration b) : R.tests.Supplied := by
  cases R
  rename_i reg
  exact reg.tests_supplied

variable (keep : ∀ {a : StageAt e} {u : RegisterAt a} {z : LocalAt u}
  {q : WorkingAt z} {v : BudgetAt z} (b : SequenceAt q v), Registration b → Prop)

/-- All additional evidence travels with the chosen geometric tests. -/
def seedTests (b : SequenceAt q v) (T : b.EventTests) : Prop :=
  ∃ R : Registration b, keep b R ∧ R.tests = T

/-- A packet registration supplies the physical matching, including
a single family of lists for all subsequent inspections. -/
theorem Certificates.match_of_seeds (K : Certificates e)
    (blocks : ∀ {a : StageAt e} {u : RegisterAt a} {z : LocalAt u}
      {q : WorkingAt z} {v : BudgetAt z} (b : SequenceAt q v),
      K.Issued b → ∃ R : Registration b, keep b R)
    (accept : ∀ {a : StageAt e} {u : RegisterAt a} {z : LocalAt u}
      {q : WorkingAt z} {v : BudgetAt z} (b : SequenceAt q v) (φ : Rule b) R,
      onEvents (e := e) (seedTests keep) b φ R → K.accepted b φ R) :
    K.matchTask := by
  refine K.match_of_events (seedTests keep) accept ?_
  intro a u z q v b h
  obtain ⟨R, hR⟩ := blocks b h
  exact ⟨R.tests, ⟨R, hR, rfl⟩, R.supplied⟩

end Coverage
end
end SectionConjecture.LogBound.TorusSelection
