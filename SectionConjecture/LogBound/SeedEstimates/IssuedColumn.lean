import SectionConjecture.LogBound.SeedEstimates.LeafColumn
import SectionConjecture.LogBound.SeedEstimates.ResetOrder
import SectionConjecture.LogBound.SeedEstimates.InputMirror
import SectionConjecture.LogBound.SeedEstimates.GraphNames
import SectionConjecture.LogBound.SeedEstimates.FiniteDiagram

/-!
# Measured notes for the nominated leaf

Trmark 298–318 and 372–378. With the expansion turn p and issued
column f, the change on this seat is p f⁻¹. The same change acts on
all notes of the seat. Retain its wire map for the input comparison.
-/

set_option autoImplicit false

noncomputable section
namespace SectionConjecture.LogBound.SeedEstimates.CircleSeed.OrdinaryTree

open OAI.AlgebraicGeometry.ZilberPink Availability
open OAI.NumberTheory.Transcendence Groups Matrix PeriodBounds MarkedSystems FormalFlags
open Nonstandard Grid PadCalculus Transport Wire Wire.Register ValuedLattice
open FlagInterpolation hiding ht Maps
open Schanuel Circuit HodgeBounds MarkedWires Arena
open scoped LaurentSeries Alphabet
open GeometricTree MatrixApprox
open DigitWindows (copP)
open scoped Grid

universe z

set_option maxHeartbeats 400000 in
/-- Take the reset of the specified occurrence, including its hot anchor,
and the observed change on the same band. -/
theorem NoteAt.issued_column (i : FI) : ∀ᵂ M, ∀ [BandRules M] [AutWorld M] {S : Transport.Scale},
    ∀ {Ctr : Type z} {Tag : Type} {pk : Ctr → S.Pick} {ν : FuelNode S Tag}
      {Φ : NodeFrames S Ctr} {Z : CentreMatrix S Ctr} {d q m : ℕ},
      q ≤ m → centreCosts pk Φ Z ν.Y ν.G ν.E m →
      ∀ {a : ★ Arena} {t : Temp} {β : ★ℝ} (o : OrientationData S.k β a d)
        (width : rig.width = t.width) {K : Band}, t.lo = 0 → OrientationData.ComesFromEngine a →
      Wide S.k (OrientationData.margin m) K →
      ∀ (c : Ctr) (w : β ∈ Set.Icc S.b₀ S.b₁) {L : Type} (ph : L → S.Phase β)
        (x : L → Scale.Sm (ixOf ν.J)),
      BettiNode ν.Y (pk c) →
      (∀ j, ∃ A, NoteAt pk (diagonalNode ν (Z c ν.Y)) (fun y => Φ y ν.Y ν.G ν.E)
        d q c w (ph j) (x j) A) →
      ∀ (u : iGL ℤ_[2] ν.J) (p d₀ : ★(GL i.α ℤ_[2])) (f : ★(Matrix i i ℤ_[2])),
      ☆((⟨⬡(ixOf ν.J), u⟩ : Σ n : FI, GL n.α ℤ_[2]) = ⟨i,p⟩) →
      ☆(d₀.val * f = p.val) →
      ∃ D : GL ν.J (★ℤ_[2]),
        SameHom ((Hom.id (K.line ν.J)).prodMap (K.pMap D.val))
          (A := ☆((Band.regionWire K i).prod (Band.regionWire K i)))
          (B := ☆((Band.regionWire K i).prod (Band.regionWire K i)))
          ☆((AddMonoidHom.id (Band.regionWire K i).W).prodMap (copP K d₀.val)) ∧
        ReadsGraph (b := o.toRegisterModel.recast t width) o.meter K
          ((Hom.id (K.line ν.J)).prodMap (K.pMap D.val)) (asGL ℤ_[2] ν.J u) 1
          (X := ☆((Band.regionWire K i).prod (Band.regionWire K i))) (Y := ☆(Band.regionWire K i))
          ☆(((M5.FiniteDiagram.single (Band.regionWire K i)).col
            (C := Band.regionWire K i) (copP K f)).holds)
          (fun j => (hot a t (K.line ν.J)).pack (readout o.W K (x j)))
          (fun j => bettiCase (atCentre ν.Y (Z c ν.Y)) (Φ c ν.Y ν.G ν.E (ph j).s)
            ν.E ⟨pk c, β, w, ph j⟩)
          (fun j => ν.Y.across (pk c) (ph j).turn (pk c) 0) := by
  eventually M =>
  intro _ _ S Ctr Tag pk ν Φ Z d q m hm co a t β o width K lo warm wide c w L ph x h notes
    u p d₀ f hu hf
  let W : Wire := ☆(Band.regionWire K i)
  have := ‡GraphKit.event
  obtain ⟨D, F, eq, hd, label⟩ := ‡(Coordinates.reset_action i) K u p d₀ f hu hf
  have out : K.line ν.J = W := by
    unfold Band.line Band.wire W
    transfer +merge [hu]
    cases hu
    rfl
  have read := ‡NoteAt.centre_column hm co o width lo warm wide c w ph x h notes D _ F eq
  refine ⟨D, ?_, ?_⟩
  · have id : SameHom (Hom.id (K.line ν.J)) (Hom.id W) := by
      rw [out]
      unfold SameHom
      transfer
      rfl
    have same := ‡SameHom.join out out id hd
    unfold SameHom Grid.Hom.prodMap Grid.Hom.id W at same
    unfold SameHom Grid.Hom.prodMap Grid.Hom.id
    transfer +merge [same]
    exact same
  let f₀ : Hom W W := (show Hom ☆(Band.regionWire K i) ☆(Band.regionWire K i) from ☆(copP K f))
  have r := ReadsGraph.reset (U := fun j => bettiCase (atCentre ν.Y (Z c ν.Y))
    (Φ c ν.Y ν.G ν.E (ph j).s) ν.E ⟨pk c, β, w, ph j⟩)
    (G := fun j => ν.Y.across (pk c) (ph j).turn (pk c) 0) (P := asGL ℤ_[2] ν.J u)
    (d := o.meter) (b := o.toRegisterModel.recast t width) (K := K)
    (Y := W) f₀ F D out label _ read
  refine ‡ReadsGraph.identify r ?_
  unfold f₀ W
  transfer +merge
  rfl

end SectionConjecture.LogBound.SeedEstimates.CircleSeed.OrdinaryTree
