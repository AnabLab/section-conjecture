import SectionConjecture.LogBound.SeedEstimates.Window
import SectionConjecture.LogBound.SeedEstimates.LivePlan
import SectionConjecture.LogBound.SeedEstimates.PacketEvaluation
import SectionConjecture.LogBound.SeedEstimates.WindowSpins

/-!
# Test A at the original register

One live ordered expression before the final restriction. Choose the
regular open, the precision, the degree bounds and the reference lift
test before any secondary window and before issuing the page.
-/

set_option autoImplicit false
noncomputable section
namespace SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree.Ordinary

open OAI.AlgebraicGeometry.ZilberPink Availability FlagGeneration GeometricDetection
open OAI.NumberTheory.Transcendence Groups PeriodBounds MarkedSystems FormalFlags
open Matrix HodgeBounds HodgeBounds.DiagramBounds HodgeBounds.FourierGates
open Transport Period Nonstandard Grid PadCalculus OrdinaryTree SeedCategory FlagRealization
open FlagInterpolation hiding ht Maps
open Wire Wire.Register ValuedLattice Schanuel Circuit MarkedWires Arena DigitWindows LeafSeat
open CircleSeed M5 Active ScalarCopy.Labels JointPlan.DiskCentre ArchSlice
open Presentation CAT VolumeComparison Seating SeedCompilation Adapter LimitStates
open JointPlan.ProbeProducts JointPlan.Centres Transport.PeriodCalibration
open JointPlan.Centres.WireSide Active.Stage Requests
open scoped LaurentSeries Alphabet Grid

universe z v v'

variable {K : IntermediateField ℚ ℂ} {Z : SystemData} [Tangent.Current]
    {D₀ : Desk K} {d E : Subtype (principal D₀)} {N : Generators d} {B : Tests N}
    {j : Pass d.1 Z.X.H}

variable {ι : Type} [Finite ι]

namespace LivePlan

variable (s : LivePlan (admissible d B.selection) E)
    {π : MvPolynomial ι ℚ →+* E.1.A} {onto : Function.Surjective π}

local notation "J" => Ix.E (columns s.root.n)

/-- The issued pattern and field for a fixed compact set. All phases and
return labels use one nominated value at the centre. -/
def IssuedOn (W : Set E.1.Mark) (win : (s.table π onto).Window s.plan)
    (wt : s.root.n.α → ℤ) (cap mref : ℕ) (f : Pass E.1 Z.X.H)
    (r : Z.X.H.A) (T : Set E.1.A) : Prop :=
  let p := s.plan
  let req := requests.{z,v} (B := B) p s.allowed
  ∀ (ρ : ℕ → EmbeddingReturn E.1) (retained : Set ℕ)
    {I X O : FI} {h t r₀ : ℕ} {M₀ : ℕ → Matrices s.root.n I X O h t r₀}
    (raw : ∀ i, RawBlocks (M₀ i)), (∀ i ∈ retained, win.Source (ρ i) (M₀ i)) →
  ∀ (P : ℕ) (b : CentralBand) (len : ℕ → ℕ),
    (OrientationData.margin cap : ℝ) ≤ b.reach → (OrientationData.margin P : ℝ) ≤ b.reach →
  ∀ {A : ℕ → Type} {R : p.tree.Code → ℕ → Type} (ℓ : ℕ → PrescribedBranch ℂ)
    (w : ∀ i, A i → ∀ c (K : Region), R c K.len → EmbeddingReturn E.1)
    (pick : ∀ c i, R c (b.preimage (len i)).len)
    {O₀ : ℕ → Arena} (marks : ∀ i, ℤ → ComplexState (O₀ i) GridInputs.cap Unit)
    (C' : ℕ → ℝ) (ε κ : ℝ) (Pt : ∀ i, O₀ i (Band.regionWire (b.band (len i)) s.root.n).X),
  0 < ε → 0 < κ →
  let band := fun i => b.preimage (len i)
  let seats := allocation p (band := band) pick
  let land := fun i (ν : A i) a K j => atLanding (w i ν a K j)
  let g := Requests.table (B := B) p s.allowed ℓ land (fun a => (at_code.{z,v} (B := B) p s.allowed a).1)
  letI : Nonempty (EmbeddingReturn E.1) := ⟨ρ 0⟩
  ∀ᵂ M, ∀ [IndexWorld M] [BaseArith M] [BandRules M] [AutWorld M] [TwoAdic M]
    [Fintype J] (a : Head ☆Z), ☆(Z.X.H.loc a r ≠ 0) →
  ∃ x₀ : ★E.1.Mark, ☆(f.lift ⬡x₀ = a) ∧
  ∀ {S : Transport.Scale} {v₀ : S.Pick → Jump ☆Z}, Availability.Stage S ☆Z a v₀ →
  ∃ (mark : S.Pick → ★(EmbeddingReturn E.1)) (ψ : E.1.A →+* S.K),
    (∀ q, ☆((⬡(mark q)).x = ⬡x₀)) ∧ (∀ q, ☆((⬡(mark q)).pass f = ⬡(v₀ q))) ∧
    (∀ r ∈ T, S.K.subtype (ψ r) = ☆(E.1.eval ⬡x₀ r)) ∧
    (∀ q, ∀ r ∈ T, S.twist q (ψ r) = ☆(E.1.eval (⬡(mark q)).y r)) ∧
    (GeometricTree.Stage.mk ψ mark).entries p ∧
  ∀ (measured : Set S.Pick), (∀ q ∈ measured, LowJump ☆Z S.k (v₀ q)) →
  ∃ (jump : ∀ c l, S.Pick → Jump ☆((req c).ask l).X)
    (ref : ∀ c l, ((req c).ask l).Reference (GeometricTree.Stage.mk ψ mark) measured (jump c l)),
    (∀ c l p, ☆((((req c).ask l).chain.back ⬡(mark p)).pass ((req c).ask l).f = ⬡(jump c l p))) ∧
    RealizedAt p (GeometricTree.Stage.mk ψ mark) mref
      (fun c => (req c).run (fun l => (ref c l).atReference)) ∧
  ∀ {C : Type v'} (y : C → ★(EmbeddingReturn E.1)), (∀ c, ☆((⬡(y c)).y ∈ W)) →
  ∀ pk : C → S.Pick, (∀ c, pk c ∈ measured) → ∀ c : C,
  ∀ (i : ★ℕ), test retained i → y c = ☆(ρ i) →
  ∀ {a₀ : ℕ} {β : ★ℝ} (m : GridSystem S.k ☆(O₀ i) a₀) (_hβ : m.Generic β),
  β ∈ Set.Icc S.b₀ S.b₁ →
  S.k = ☆((len i ^ 2 : ℕ) : ℝ) → OnSheet marks i m.W →
  ☆((ℓ i).S true) = S.k ^ β → ☆((ℓ i).S false) = S.C * S.k →
  2 * ((a₀ + 3 : ℕ) : ★ℝ) ≤ S.C → OrientationData.ComesFromEngine ☆(O₀ i) →
  (∀ x (ν : ★(A i)), ☆((w i ν x (band i) (pick x i)).y = (⬡(y c)).y)) →
  ∀ (j₀ : s.root.n.α ≃ J), Coordinates s.root.n j₀ →
  ∀ (reset : GL J (★ℤ_[2])) (ω : iVec ℝ J) (sheet : Sheet ☆(O₀ i)),
  let k := S.k
  let b₀ : ★CentralBand := ☆b
  let j := ☆(len i)
  let B₀ : Band := ☆(b₀.band j)
  let F₀ : iFlt ℂ J := ✧((raw i).activeMoving)
  let G₀ : iFlt ℂ J := ✧((raw i).dormantMoving)
  ∀ a : Relabel (B₀.line J) (B₀.line J),
  a.Mirrors (B₀.pMap reset⁻¹.val) →
  (∀ j, Grid.In P j → m.Sound (I := Unit) (cellAt sheet j) (m.node j)) →
  ☆(Fits P F₀) → ☆(Fits P G₀) → (∀ j, |asVec ℝ J ω j| ≤ P) →
  (∀ l, st (asVec ℝ J ω l) =
    (wt (j₀.symm l) : ℝ) / 2 + st (☆(b.twist) : ★ℝ)) →
  1 ≤ a₀ → ((a₀ + 3 : ℕ) : ★ℝ) ≤ ☆(C' i) →
  ((☆(Pt i) : (CircleSeed.after (☆b) ☆(len i) (☆s.root.n)).Register ☆(O₀ i)) =
    (a.play ((JointPlan.ProbeState.probeAt sheet P k β F₀ G₀ ω).band B₀)).shift
      (diskCap.lo - rig.lo)) →
  test (admits p.tree.recipe (fun i x => (seats x).page i) b len s.root.n marks g ℓ C' ε κ Pt) i

end LivePlan
end SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree.Ordinary
