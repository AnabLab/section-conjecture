import SectionConjecture.LogBound.PlaneAnchor.ContinuedFrame
import SectionConjecture.LogBound.PlaneAnchor.StripFace

/-!
# Continue the regular term from the section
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

/-- The local condition for continuing the regular term on a marking
space. Only the rows of the matrix are changed. -/
def MarkingLaw (S : Hall) (n : Type) [Fintype n] [DecidableEq n] : Prop :=
  ∀ U : S.Mark → GL n ℂ, (∀ x : S.Mark, ∃ V : S.Mark → Matrix n n ℂ,
    ∀ᶠ y in 𝓝 x, ContinuousAt V y ∧ ∃ g : GL n ℚ, V y = g.val.map φ * (U y).val) →
    ∃ g : S.Mark → GL n ℚ, Continuous (fun y => (g y).val.map φ * (U y).val)

/-- Each chart keeps its regular value on the whole nearby face,
up to the rational change into the chart chosen at the new point. -/
def Nearby : Prop :=
  ∀ x : D.Pt, ∀ᶠ y in 𝓝 x, ∃ B : GL n ℚ,
    (T x).U (y, 0) = B.val.map φ * (T y).U (y, 0) ∧ B.val * (T y).N = (T x).N * B.val

/-- Compare the centre of each expansion with the one at the reference
section above the same base point. No continuous choice is required. -/
def Reference (π : Pass D S) (ι : Pass S D) : Prop :=
  ∀ y : D.Pt, ∃ B : GL n ℚ,
    (T (ι.pt (π.pt y))).U (ι.pt (π.pt y), 0) = B.val.map φ * (T y).U (y, 0)

omit [Current] in
/-- Continue the plane period on the section alone. Regularity of one
local expansion applies in an entire neighbourhood of each marking. -/
theorem Nearby.section_period (h : Nearby T) (ι : Pass S D) (law : MarkingLaw S n) :
    ∃ g : S.Mark → GL n ℚ,
      Continuous (fun s => (g s).val.map φ *
        (T (ι.pt (S.loc s))).U (ι.pt (S.loc s), 0)) := by
  let p : S.Mark → D.Pt := ι.pt ∘ S.loc
  have hp : Continuous p := ι.pt.continuous.comp S.loc.continuous
  apply law (fun s => (T (p s)).unit.unit)
  intro s
  let y : S.Mark → D.Pt × ℂ := fun t => (p t, 0)
  have hy : Continuous y := hp.prodMk continuous_const
  refine ⟨(T (p s)).U ∘ y, ?_⟩
  filter_upwards [(hy.tendsto s).eventually (T (p s)).regular,
    (hp.tendsto s).eventually (h (p s))] with t ht hb
  obtain ⟨B, hB, -⟩ := hb
  exact ⟨ht.comp hy.continuousAt, B, hB⟩

omit [Current] in
/-- Using the same reference row totals and columns above one base point
is sufficient, even when the deformations differ away from time zero. -/
theorem Reference.of_common (π : Pass D S) (ι : Pass S D) (hi : π.comp ι = Pass.id S)
    (U : S.Pt → Matrix n n ℂ) (rows : ∀ x, (T x).U (x, 0) = U (π.pt x)) :
    Reference T π ι := by
  intro x
  have h : π.pt (ι.pt (π.pt x)) = π.pt x :=
    congrArg (fun k : Pass S S => k.pt (π.pt x)) hi
  refine ⟨1, ?_⟩
  rw [rows, rows x, h]
  change _ = (1 : Matrix n n ℚ).map φ * _
  rw [Matrix.map_one _ (map_zero _) (map_one _), Matrix.one_mul]

omit [Current] in
/-- Extend the continued period over the free coefficients by rational
changes of rows. Restriction along the section then agrees exactly. -/
theorem Reference.extend (π : Pass D S) (ι : Pass S D) (hi : π.comp ι = Pass.id S)
    (ref : Reference T π ι) (nearby : Nearby T) (law : MarkingLaw S n) :
    ∃ g : D.Mark → GL n ℚ,
      let U := fun u => (g u).val.map φ * (T (D.loc u)).U (D.loc u, 0)
      Continuous U ∧ ∀ u, U (ι.lift (π.lift u)) = U u := by
  obtain ⟨g, hg⟩ := nearby.section_period T ι law
  choose B hB using ref
  let U := fun u => (g (π.lift u)).val.map φ * (T (ι.pt (S.loc (π.lift u)))).U
    (ι.pt (S.loc (π.lift u)), 0)
  let G := fun u => g (π.lift u) * B (D.loc u)
  have hG (u) : (G u).val.map φ * (T (D.loc u)).U (D.loc u, 0) = U u := by
    dsimp only [G, U, Units.val_mul]
    rw [π.loc_lift, hB, Matrix.map_mul, Matrix.mul_assoc]
  refine ⟨G, ?_⟩
  dsimp only
  simp_rw [hG]
  refine ⟨hg.comp π.lift.continuous, fun u => ?_⟩
  have ht : π.lift (ι.lift (π.lift u)) = π.lift u :=
    congrArg (fun k : Pass S S => k.lift (π.lift u)) hi
  dsimp only [U]
  rw [ht]

end SectionConjecture.LogBound.PlaneAnchor.LinkFrame
