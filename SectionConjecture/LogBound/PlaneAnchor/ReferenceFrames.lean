import SectionConjecture.LogBound.PlaneAnchor.ReferenceMark
import SectionConjecture.LogBound.PlaneAnchor.StripFrame

/-!
# The continued logarithm in the frames of the marked strips
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.LinkFrame

open Matrix CurveAnchor
open OAI.AlgebraicGeometry.ZilberPink Tangent FlagGeneration.CurveDetection Coefficients
open OAI.NumberTheory.Transcendence PeriodBounds.MarkedSystems
open scoped Matrix.Norms.Elementwise Kronecker

variable [Current] {S D W U : Hall} {n : Type} [DecidableEq n] [Fintype n]
    {E : Edge D.A U.A} {E₀ : Edge S.A W.A} {ι : Pass S D} {k : Pass W U}
    {X : Coeff U n} {L : Coeff U (Fin 2)} {F : D.Mark → LinkFrame n}

local notation "ψ" => algebraMap ℚ ℚ_[2]
local notation "φ" => algebraMap ℚ ℂ

open Filter Topology

variable {J : Hall} {V : Panel 2 J n}
    (T : ∀ x : D.Pt, MarkedStrip V (x, (0 : ℂ)) Prod.snd)

open Coefficients LegendreFamily LimitColumns

variable {K : IntermediateField ℚ ℂ} [FiniteDimensional ℚ K]
    {L' : Panel 2 (line K).H Ix} (A : Legendre.Frame L')
    (j k : Ix → ℚ) (a : ℚ) (hbasis : IsUnit (frame j k))
    (ha : a ≠ 0) (hfix : A.N *ᵥ j = 0) (hstep : A.N *ᵥ k = a • j)

/-- The frames used for the ray corrections and the continuation.
At one location only the change of quotient basis depends on the mark. -/
def frames (g : D.Mark → GL n ℚ) (u : D.Mark) : LinkFrame n :=
  of_strip (T (D.loc u)) A (g u) j k a hbasis ha hfix hstep

omit [Current] in
theorem frames_local (g : D.Mark → GL n ℚ) :
    LocalFrames (frames T A j k a hbasis ha hfix hstep g) := by
  constructor
  · intro s t e
    exact Units.ext (congrArg (fun x => 1 + (T x).N) e)
  · intro s t e
    exact Units.ext (congrArg (fun x => (T x).U (x, 0)) e)
  all_goals intros; rfl

/-- The rational logarithm becomes constant in a continuous marking
when it intertwines with a continuous de Rham residue. -/
def ResidueLaw (D : Hall) (n : Type) [Fintype n] [DecidableEq n] : Prop :=
  ∀ (g : D.Mark → GL n ℚ) (U : D.Mark → GL n ℂ)
    (A : D.Mark → Matrix n n ℚ) (R : D.Mark → Matrix n n ℂ) (c : ℂ),
    Continuous (fun x => (g x).val.map φ * (U x).val) → Continuous R →
    (∀ x, (A x).map φ * (U x).val = c • ((U x).val * R x)) →
    ∃ N : Matrix n n ℚ, ∀ x, (g x).val * A x * (g x).inv = N

omit [Current] in
/-- Use the same rational changes for the periods, the logarithm and
the return from a free coefficient to its point on the section. -/
theorem Reference.continue_frames (π : Pass D S) (ι : Pass S D) (hi : π.comp ι = Pass.id S)
    (ref : Reference T π ι) (nearby : Nearby T) (marking : MarkingLaw S n)
    (constant : ResidueLaw D n)
    (R : Matrix n n D.A) (c : ℂ)
    (res : ∀ u, let x := D.loc u
      (T x).N.map φ * (T x).U (x, 0) = c • ((T x).U (x, 0) * R.map (D.eval u))) :
    ∃ g : D.Mark → GL n ℚ, let F := frames T A j k a hbasis ha hfix hstep g
      Nonempty (Continuation F) ∧ ∀ u, (F (ι.lift (π.lift u))).continued = (F u).continued := by
  obtain ⟨g, period, on_section⟩ := ref.extend T π ι hi nearby marking
  have hr : Continuous (fun u => R.map (D.eval u)) :=
    continuous_matrix fun i j => (Sol.continuous_apply (R i j)).comp D.loc.continuous
  obtain ⟨N, hn⟩ := constant g (fun u => (T (D.loc u)).unit.unit)
    (fun u => (T (D.loc u)).N) _ c period hr res
  refine ⟨g, ⟨⟨N, ?_, period, j, k, a, A.A.C, fun _ => ⟨rfl, rfl, rfl, rfl⟩⟩⟩, on_section⟩
  intro u
  change (g u).val * (1 + (T (D.loc u)).N - 1) * (g u).inv = N
  rw [add_sub_cancel_left, hn]

open OAI.NumberTheory.Transcendence.PeriodBounds

omit [Current] in
/-- Read the two residues in the chosen frame before extracting the square
matrix on the section or checking the link over the entire face. -/
theorem frames_residues (g : D.Mark → GL n ℚ) (R : Matrix n n D.A)
    (res : ∀ u, let x := D.loc u
      (T x).N.map φ * (T x).U (x, 0) = tatePeriod • ((T x).U (x, 0) * R.map (D.eval u))) (u) :
    (frames T A j k a hbasis ha hfix hstep g u).Residues
      (R.map (D.eval u)) (D.eval u (algebraMap ℚ D.A (1/3))) tatePeriod := by
  refine ⟨tatePeriod_ne_zero, ?_,
    of_strip_legendre (T (D.loc u)) A (g u) j k a hbasis ha hfix hstep u⟩
  change (1 + (T (D.loc u)).N - 1).map φ * (T (D.loc u)).U (D.loc u, 0) = _
  rw [add_sub_cancel_left]
  exact res u

end SectionConjecture.LogBound.PlaneAnchor.LinkFrame
