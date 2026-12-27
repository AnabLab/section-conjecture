import SectionConjecture.LogBound.SeedEstimates.ReadStage
import SectionConjecture.LogBound.SeedEstimates.OrderedStage
import SectionConjecture.LogBound.SeedEstimates.FrameMove
import SectionConjecture.LogBound.SeedCategory.MatchedTable

/-!
# Sampled arrows in the realized ordered frames

The matching of the arrow in the stage determines its matrix in each
specified frame. Both endpoint tapes are the actual readings at the
chosen internal mark. No uniform period bound outside the given window
is needed.
-/

set_option autoImplicit false
noncomputable section
namespace SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree

open OAI.AlgebraicGeometry.ZilberPink Availability FlagGeneration Nonstandard Grid Transport
open OAI.NumberTheory.Transcendence Groups Matrix MatrixApprox PeriodBounds MarkedSystems FormalFlags
open FlagInterpolation (Tape push)
open ScalarCopy (Labels)
open NodeFrame
open scoped LaurentSeries

variable {R P : Type} [CommRing R] [Tangent.Current] {φ : P → R →+* ℂ}
    {m n : FI} {B : P → PointComparison m} {C : P → PointComparison n}
    {F : ∀ (K : Type) [Field K], (R →+* K) → ModuleFlag K⸨X⸩ m}
    {G : ∀ (K : Type) [Field K], (R →+* K) → ModuleFlag K⸨X⸩ n}
    {f : Arrow R m n} {ag : f.agrees φ B C} {W : Set P}

theorem Plan.isRead.move (d : Plan φ m B F) (l : d.Charts) (u : d.Curves) :
    ∀ᵂ M, ∀ [IndexWorld M] {I : Type} [FrameIx I] [Fintype I] [Fintype (Labels.columns m).E]
      (i : m.α ≃ (Labels.columns m).E) (e : m.α ≃ I), Coordinates m i → Coordinates m e →
      ∀ (y : ★P) (z : ★ℂ) (A : iFlt ℂ I), d.isRead l u y z A →
        asFlt ℂ I A = push (basisMap (★ℂ) (i.symm.trans e))
          (asFlt ℂ (Labels.columns m).E ✧(d.read l u y z)) := by
  eventually M =>
  intro _ I _ _ _ i e hi he y z A h
  apply ‡(Coordinates.move_flag m) i e hi he
  unfold isRead at h
  lin_transfer [h]
  intros
  assumption

set_option maxHeartbeats 400000 in
/-- The measured quotient uses the Betti matrix of this stage at every pick. -/
theorem Plan.atImage.stage {d : Plan φ m B F} {epi : Function.Surjective f.betti.mulVec}
    {l : d.Charts} {u : d.Curves} {t : MinorData m n}
    (est : d.atImage f ag epi l t u W) (hB : PeriodBound B W) (hC : PeriodBound C W) :
    ∀ᵂ M, ∀ [IndexWorld M] [BaseArith M] [BandRules M] [AutWorld M]
      {S : Transport.Scale} (s : Stage R P S) (b : StageArrow S)
      [Fintype b.I] [Fintype b.J] [DecidableEq b.J]
      (e : m.α ≃ b.I) (q : n.α ≃ b.J),
      s.sameArrow ⟨m, n, f⟩ b → Coordinates m e → Coordinates n q →
      ∀ (y : ★P) (p : S.Pick) {T : ★ℝ} (z : ★ℂ) (A : iFlt ℂ b.I) (D : iFlt ℂ b.J),
        ☆(y ∈ W) → Huge T → cnorm z = sExp (-T) →
        d.isRead l u y z A → (d.map f ag epi).isRead l u y z D →
        SplitEpi (Poly (sExp T)) (asFlt ℂ b.I A) (asFlt ℂ b.J D)
          ((b.betti p).map (Rat.castHom (★ℂ))) := by
  eventually M =>
  intro _ _ _ _ S s b _ _ _ e q arrow he hq y p T z A D hy big hz hA hD
  have hm : Finite (Labels.columns m).E := ‡(Ix.finite_fixed m)
  have hn : Finite (Labels.columns n).E := ‡(Ix.finite_fixed n)
  obtain ⟨i, hi⟩ := ‡(Coordinates.fixed m)
  obtain ⟨j, hj⟩ := ‡(Coordinates.fixed n)
  have h := ‡(est.sample hB hC) i j (‡(Coordinates.labels m) i hi)
    (‡(Coordinates.labels n) j hj) y z hy big hz
  rw [‡(Plan.isRead.move d l u) i e hi he y z A hA,
    ‡(Plan.isRead.move (d.map f ag epi) l u) j q hj hq y z D hD,
    ‡(Stage.sameArrow.betti_eq (P := P) f) arrow he hq p]
  apply splitEpi_renumber
  have square : ((f.betti.submatrix q.symm e.symm).map (Rat.castHom (★ℂ))).submatrix
      (j.symm.trans q) (i.symm.trans e) =
      (f.betti.submatrix j.symm i.symm).map (Rat.castHom (★ℂ)) := by
    ext v w
    simp
  rw [square]
  exact h

set_option maxHeartbeats 400000 in
/-- The measured subobject uses the Betti matrix of this stage at every pick. -/
theorem Plan.atInverse.stage {d : Plan φ n C G} {mono : Function.Injective f.betti.mulVec}
    {l : d.Charts} {u : d.Curves} {t : MinorData n m}
    (est : d.atInverse f ag mono l t u W) (hB : PeriodBound B W) (hC : PeriodBound C W) :
    ∀ᵂ M, ∀ [IndexWorld M] [BaseArith M] [BandRules M] [AutWorld M]
      {S : Transport.Scale} (s : Stage R P S) (b : StageArrow S)
      [Fintype b.I] [Fintype b.J] [DecidableEq b.I]
      (e : m.α ≃ b.I) (q : n.α ≃ b.J),
      s.sameArrow ⟨m, n, f⟩ b → Coordinates m e → Coordinates n q →
      ∀ (y : ★P) (p : S.Pick) {T : ★ℝ} (z : ★ℂ) (A : iFlt ℂ b.I) (D : iFlt ℂ b.J),
        ☆(y ∈ W) → Huge T → cnorm z = sExp (-T) →
        (d.comap f ag mono).isRead l u y z A → d.isRead l u y z D →
        SplitMono (Poly (sExp T)) (asFlt ℂ b.I A) (asFlt ℂ b.J D)
          ((b.betti p).map (Rat.castHom (★ℂ))) := by
  eventually M =>
  intro _ _ _ _ S s b _ _ _ e q arrow he hq y p T z A D hy big hz hA hD
  have hm : Finite (Labels.columns m).E := ‡(Ix.finite_fixed m)
  have hn : Finite (Labels.columns n).E := ‡(Ix.finite_fixed n)
  obtain ⟨i, hi⟩ := ‡(Coordinates.fixed m)
  obtain ⟨j, hj⟩ := ‡(Coordinates.fixed n)
  have h := ‡(est.sample hB hC) i j (‡(Coordinates.labels m) i hi)
    (‡(Coordinates.labels n) j hj) y z hy big hz
  rw [‡(Plan.isRead.move (d.comap f ag mono) l u) i e hi he y z A hA,
    ‡(Plan.isRead.move d l u) j q hj hq y z D hD,
    ‡(Stage.sameArrow.betti_eq (P := P) f) arrow he hq p]
  apply splitMono_renumber
  have square : ((f.betti.submatrix q.symm e.symm).map (Rat.castHom (★ℂ))).submatrix
      (j.symm.trans q) (i.symm.trans e) =
      (f.betti.submatrix j.symm i.symm).map (Rat.castHom (★ℂ)) := by
    ext v w
    simp
  rw [square]
  exact h

end SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree
