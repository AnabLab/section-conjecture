import SectionConjecture.LogBound.SeedEstimates.StageSquare
import SectionConjecture.LogBound.SeedEstimates.OrderedStage

/-!
# Read the fixed numerator at a measured vertex

Trmark 306–318. Combine the Betti equality of the actual evaluated arrow,
the fixed clearing in the two bases and the two integral transports at
the same return. The measurement has one numerator for all phases.
-/

set_option autoImplicit false
noncomputable section
namespace SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree

open OAI.AlgebraicGeometry.ZilberPink Availability
open OAI.NumberTheory.Transcendence Groups Matrix PeriodBounds
open Nonstandard Grid MatrixApprox DigitWindows Transport ValuedLattice
open scoped Grid Alphabet

variable {R P : Type} [CommRing R] {φ : P → R →+* ℂ} {i j : FI}
    {U : P → PointComparison i} {V : P → PointComparison j}


/-- Read an integral turn in the specified order of the vertex. -/
theorem Coordinates.turn (i : FI) :
    ∀ᵂ M, ∀ {I : Type} [FrameIx I] (e : i.α ≃ I), Coordinates i e →
      ∀ p : ★(GL i.α ℤ_[2]), ∃ x : iGL ℤ_[2] I,
        ☆((⟨⬡(ixOf I), x⟩ : Σ n : FI, GL n.α ℤ_[2]) = ⟨i,p⟩) := by
  eventually M =>
  intro I _ e he p
  transfer +merge [he.1]
  rename_i h
  cases h
  exact ⟨_, rfl⟩

open Motion in
/-- The numerator and the change of coordinates used by the row and
column readings. Use the actual rational matrix from the supplied stage. -/
theorem Arrow.stage_numerator (f : Arrow R i j) (agree : f.agrees φ U V)
    (g : GL i.α ℚ) (h : GL j.α ℚ) :
    ∀ᵂ M, ∀ [IndexWorld M] [BandRules M] [AutWorld M]
      {S : Transport.Scale} {u : Stage R P S} (b : StageArrow S)
      [Fintype b.I] [Fintype b.J] [DecidableEq b.I] [DecidableEq b.J]
      (e : i.α ≃ b.I) (q : j.α ≃ b.J), Coordinates i e → Coordinates j q →
      u.sameArrow ⟨i,j,f⟩ b → ∀ (c : S.Pick) (K : Band)
      (x : iGL ℤ_[2] b.I) (y : iGL ℤ_[2] b.J)
      (p : ★(GL i.α ℤ_[2])) (t : ★(GL j.α ℤ_[2])) (z : ★P),
      ☆((⟨⬡(ixOf b.I), x⟩ : Σ n : FI, GL n.α ℤ_[2]) = ⟨i,p⟩) →
      ☆((⟨⬡(ixOf b.J), y⟩ : Σ n : FI, GL n.α ℤ_[2]) = ⟨j,t⟩) →
      ☆(liftTurn p = Motion.read (Motion.frame g) ((U z).move 0)) →
      ☆(liftTurn t = Motion.read (Motion.frame h) ((V z).move 0)) →
      let r := ((inOrder q h).val * b.betti c * (inOrder e g)⁻¹.val).map
        (Rat.castHom (★ℚ_[2]))
      ∃ F, Numer r F ∧ ☆(HEq ⬡(K.pMap F) (copZ K (f.framed g h).cleared.val)) ∧
        (asGL ℤ_[2] b.J y).val.map dyMap * r = r * (asGL ℤ_[2] b.I x).val.map dyMap := by
  eventually M =>
  intro _ _ _ S u b _ _ _ _ e q he hq hf c K x y p t z hx hy hp ht
  have hb : (b.betti c).submatrix q e = f.betti := by
    rw [‡(Stage.sameArrow.betti_eq (P := P) f) hf he hq c]
    ext a d
    simp
  have mat := f.framed_at g h e q _ hb
  obtain ⟨F, num, label⟩ := ‡((f.framed g h).issued_betti) e q he hq _ mat K
  refine ⟨F, num, label, ‡((f.framed g h).stage_square) e q he hq _ mat x y p t hx hy ?_⟩
  transfer +merge [hp,ht]
  exact Arrow.framed_turn (U := U) (V := V) g h _ 0 hp ht agree

end SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree
