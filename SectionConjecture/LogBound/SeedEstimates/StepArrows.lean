import SectionConjecture.LogBound.SeedEstimates.PlanStep

/-!
# The two orientations of a cleared arrow

Trmark 298–318. Keep the action on the measured child and extend
it by the identity on the additional, unshifted register. Apply the
numerator in the prescribed order at both of its ends.
-/

set_option autoImplicit false
noncomputable section
namespace SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree

open OAI.AlgebraicGeometry.ZilberPink Availability
open OAI.NumberTheory.Transcendence Groups Matrix PeriodBounds
open Nonstandard Grid Wire Wire.Register ValuedLattice MatrixApprox
open DigitWindows (copZ copP)
open scoped Grid

namespace PlanStep

private theorem anchor (i : FI) :
    ∀ᵂ M, ∀ {I : Type} [FrameIx I] (K : Band) (u : iGL ℤ_[2] I) (p : ★(GL i.α ℤ_[2])),
      ☆((⟨⬡(ixOf I), u⟩ : Σ n : FI, GL n.α ℤ_[2]) = ⟨i,p⟩) →
      K.line I = ☆(Band.regionWire K i) ∧
      SameHom (Hom.id (K.line I)) (Hom.id ☆(Band.regionWire K i)) := by
  eventually M =>
  intro I _ K u p hu
  have out : K.line I = ☆(Band.regionWire K i) := by
    unfold Band.line Band.wire
    transfer +merge [hu]
    cases hu
    rfl
  refine ⟨out, ?_⟩
  rw [out]
  unfold SameHom
  transfer
  rfl

local notation "rat" => Rat.castHom (★ℚ_[2])

set_option maxHeartbeats 400000 in
/-- A quotient adds a cold register on the right of the measured inputs. -/
theorem row (i j : FI) (z : Matrix j i ℤ) :
    ∀ᵂ M, ∀ [IndexWorld M] [BandRules M] {a : ★ Arena} {t : Temp}
      {k β : ★ℝ} {m v : ℕ} {N : ℕ → ℕ} {b : RegisterModel (sLog k) a t}
      {d : Measure k β v N b.toValuedLattice} {K : Band}
      {I J L : Type} [Fintype I] [DecidableEq I] [FrameIx I]
      [Fintype J] [DecidableEq J] [FrameIx J]
      {e : i.α ≃ I} {q : j.α ≃ J} {g : GL i.α ℚ} {h : GL j.α ℚ}
      {p : ★(GL i.α ℤ_[2])} {p' : ★(GL j.α ℤ_[2])}
      {G : L → GL I (★ℚ_[2])} {H : L → GL J (★ℚ_[2])}
      {T : L → Case I} {U : L → Case J}
      {r : Matrix J I ℚ} {A X : Wire} {x : L → A.Register a} {f : Hom X X}
      {code : ★(X.W → (Band.regionWire K i).W → Prop)},
      (∃ v' : iGL ℤ_[2] J,
        ☆((⟨⬡(ixOf J), v'⟩ : Σ n : FI, GL n.α ℤ_[2]) = ⟨j,p'⟩)) →
      Wide k (N m) K → (∀ l, (T l).Costs k m) → (∀ l, (U l).Costs k m) →
      (∀ l, Both Limited (G l)) → (∀ l, Both Limited (H l)) →
      (∀ l, r.map rat * (G l).val = (H l).val * r.map rat) →
      (∀ l, (T l).Onto k β (U l) (r.map (Rat.castHom _))) →
      (∀ (u : iGL ℤ_[2] I) (v' : iGL ℤ_[2] J),
        ☆((⟨⬡(ixOf I), u⟩ : Σ n : FI, GL n.α ℤ_[2]) = ⟨i,p⟩) →
        ☆((⟨⬡(ixOf J), v'⟩ : Σ n : FI, GL n.α ℤ_[2]) = ⟨j,p'⟩) →
        let R := ((inOrder q h).val * r * (inOrder e g)⁻¹.val).map rat
        ∃ F, Numer R F ∧ ☆(HEq ⬡(K.pMap F) (copZ K z)) ∧
          (asGL ℤ_[2] J v').val.map dyMap * R = R * (asGL ℤ_[2] I u).val.map dyMap) →
      PlanStep d K e g p f code x T G →
      PlanStep d K q h p' (f.prodMap (.id ☆(Band.regionWire K j)))
        ☆(fun (w : X.W × (Band.regionWire K j).W) y => ∃ x, code w.1 x ∧ copZ K z x + w.2 = y)
        (fun l => (x l).pack (cold a t (K.line J))) U H := by
  eventually M =>
  intro _ _ a t k β m v N b d K I J L _ _ _ _ _ _ e q g h p p' G H T U r A X x f code
    turn wide ht hw hg hh sq sub arrow child
  obtain ⟨ax, s, u, hs, hu, read⟩ := child
  obtain ⟨v', hv⟩ := turn
  obtain ⟨F, num, lab, eq⟩ := arrow u v' hu hv
  obtain ⟨out, hid⟩ := ‡(anchor j) K v' p' hv
  have := ‡GraphKit.event
  refine ⟨congrArg₂ Wire.prod ax out, s.prodMap (.id _), v', ‡SameHom.join ax out hs hid, hv, ?_⟩
  have label := ‡(Coordinates.label i j z) K _ lab
  have r₀ := ReadsGraph.row (r := r) (g := inOrder e g) (h := inOrder q h)
    wide ht hw hg hh num eq sq _ out label sub read
  refine ‡ReadsGraph.identify r₀ ?_
  transfer +merge
  rfl

set_option maxHeartbeats 400000 in
/-- A pullback adds a hot register on the left of the measured inputs. -/
theorem col (i j : FI) (z : Matrix j i ℤ) :
    ∀ᵂ M, ∀ [IndexWorld M] [BandRules M] {a : ★ Arena} {t : Temp}
      {k β : ★ℝ} {m v : ℕ} {N : ℕ → ℕ} {b : RegisterModel (sLog k) a t}
      {d : Measure k β v N b.toValuedLattice} {K : Band}
      {I J L : Type} [Fintype I] [DecidableEq I] [FrameIx I]
      [Fintype J] [DecidableEq J] [FrameIx J]
      {e : i.α ≃ I} {q : j.α ≃ J} {g : GL i.α ℚ} {h : GL j.α ℚ}
      {p : ★(GL i.α ℤ_[2])} {p' : ★(GL j.α ℤ_[2])}
      {G : L → GL I (★ℚ_[2])} {H : L → GL J (★ℚ_[2])}
      {T : L → Case I} {U : L → Case J}
      {r : Matrix J I ℚ} {A X : Wire} {x : L → A.Register a} {f : Hom X X}
      {code : ★(X.W → (Band.regionWire K j).W → Prop)},
      (∃ v' : iGL ℤ_[2] I,
        ☆((⟨⬡(ixOf I), v'⟩ : Σ n : FI, GL n.α ℤ_[2]) = ⟨i,p⟩)) →
      Wide k (N m) K → (∀ l, (T l).Costs k m) → (∀ l, (U l).Costs k m) →
      (∀ l, Both Limited (G l)) → (∀ l, Both Limited (H l)) →
      (∀ l, r.map rat * (G l).val = (H l).val * r.map rat) →
      (∀ l, (T l).Into k β (U l) (r.map (Rat.castHom _))) →
      (∀ (u : iGL ℤ_[2] I) (v' : iGL ℤ_[2] J),
        ☆((⟨⬡(ixOf I), u⟩ : Σ n : FI, GL n.α ℤ_[2]) = ⟨i,p⟩) →
        ☆((⟨⬡(ixOf J), v'⟩ : Σ n : FI, GL n.α ℤ_[2]) = ⟨j,p'⟩) →
        let R := ((inOrder q h).val * r * (inOrder e g)⁻¹.val).map rat
        ∃ F, Numer R F ∧ ☆(HEq ⬡(K.pMap F) (copZ K z)) ∧
          (asGL ℤ_[2] J v').val.map dyMap * R = R * (asGL ℤ_[2] I u).val.map dyMap) →
      PlanStep d K q h p' f code x U H →
      PlanStep d K e g p ((Hom.id ☆(Band.regionWire K i)).prodMap f)
        ☆(fun (w : (Band.regionWire K i).W × X.W) y => w.1 = y ∧ code w.2 (copZ K z y))
        (fun l => (hot a t (K.line I)).pack (x l)) T G := by
  eventually M =>
  intro _ _ a t k β m v N b d K I J L _ _ _ _ _ _ e q g h p p' G H T U r A X x f code
    turn wide ht hw hg hh sq sub arrow child
  obtain ⟨ax, s, u, hs, hu, read⟩ := child
  obtain ⟨v', hv⟩ := turn
  obtain ⟨F, num, lab, eq⟩ := arrow v' u hv hu
  obtain ⟨out, hid⟩ := ‡(anchor i) K v' p hv
  have := ‡GraphKit.event
  refine ⟨congrArg₂ Wire.prod out ax, (Hom.id _).prodMap s, v', ‡SameHom.join out ax hid hs, hv, ?_⟩
  have label := ‡(Coordinates.label i j z) K _ lab
  have r₀ := ReadsGraph.col (r := r) (g := inOrder e g) (h := inOrder q h)
    wide ht hw hg hh num eq sq _ out label sub read
  refine ‡ReadsGraph.identify r₀ ?_
  transfer +merge
  rfl

end PlanStep
end SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree
