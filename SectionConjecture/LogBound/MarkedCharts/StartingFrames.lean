import SectionConjecture.LogBound.MarkedCharts.Transported
import SectionConjecture.LogBound.MarkedCharts.NamedSails
import SectionConjecture.LogBound.JointPlan.Centres.MovingReset

/-!
# Integral transport in the ordered moving wires

Trmark 338–371 and basischange. Read the two sections of each level
torsor first. The character calculation uses their duals. Return to
the primal transport in the original summand order before doubling,
then make the change to any issued entry of that same fibre.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.MarkedCharts.Sources

open AlgebraicGeometry OAI.AlgebraicGeometry.ZilberPink
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems
open Nonstandard Grid ValuedLattice DigitWindows Groups Matrix
open scoped Alphabet
open PadicSchanuel MarkedWires TorusCharts.LevelMarkings
open JointPlan.ProbeProducts Transport NominatedFrames LevelTorsors

attribute [local instance] SystemNames.finite SystemNames.decidable

variable {U J : Type} [CommRing U] [ConnectedSpace (PrimeSpectrum U)]
    {A : J → Type} [∀ j, CommRing (A j)] [∀ j, Algebra U (A j)]
    {x y : U →+* ℂ} {l : ℕ} {K : Region} {Z : Systems}
    {S : Polylogarithm.Shape} {z : S.Q → ℂˣ}
    (s : Sources A x y Z S z l) (hl : K.len ≤ l) (f g : Frames A y)

/-- Keep every index, scalar cover and geometric point, using the
dual system on the label columns. -/
def labels : Sources A x y Z S z l where
  names := s.names
  raw := s.raw.dual
  positions := s.positions
  useAt := s.useAt
  order := s.order
  path := s.path
  torus := s.torus

variable [DecidableEq s.positions] (X : Smooth Z.moving.α)
    (T : ∀ n, GL (s.raw.size n) ℤ_[2])

/-- It is enough to identify the direct sum over the fraction field.
The integral lifts used at the band then agree entry by entry. -/
theorem ordered (hx : X.Regular)
    (blocks : X.m.val = (blockDiagonal' (fun d =>
      ((T (s.useAt d)).val.map (algebraMap ℤ_[2] ℚ_[2])))).submatrix s.order s.order) :
    X.moveZ.val = (blockDiagonal' (fun d => (T (s.useAt d)).val)).submatrix s.order s.order := by
  have he := congrArg Units.val hx.move
  change X.moveZ.val.map (algebraMap ℤ_[2] ℚ_[2]) = X.m.val at he
  rw [blocks, ← blockDiagonal'_map _ _ (map_zero (algebraMap ℤ_[2] ℚ_[2]))] at he
  ext i j
  exact Subtype.ext (congrFun (congrFun he i) j)

variable (carried : ∀ n, (s.raw.cover n).pushSol
    (GeneralLinearGroup.map (PadicInt.toZModPow l) (T n))
    ((g (s.raw.index n)).comp (s.raw.identify n).toAlgHom) =
    (f (s.raw.index n)).comp (s.raw.identify n).toAlgHom)
  (hx : X.Regular)
  (blocks : X.m.val = (blockDiagonal' (fun d =>
    ((T (s.useAt d)).val.map (algebraMap ℤ_[2] ℚ_[2])))).submatrix s.order s.order)

private theorem dual_ratio {I : Type} [Fintype I] [DecidableEq I] {m : ℕ}
    (P Q : GL I (ZMod m)) :
    glDual ((glDual P)⁻¹ * glDual Q) = P⁻¹ * Q := by
  rw [← map_inv, ← map_mul, glDual_glDual]

include carried hx blocks

/-- The point transport law of the original torsors gives the
comparison needed by the moving reset. No reduction of a dual
frame has to be identified separately. -/
theorem starting :
    (primalFrame K (s.labels.moving hl f))⁻¹ * primalFrame K (s.labels.moving hl g) =
      reduceP K X.moveZ := by
  let : DecidableEq s.labels.positions := inferInstanceAs (DecidableEq s.positions)
  refine s.labels.relative_sail hl f g X T ?_ (s.ordered X T hx blocks)
  intro n
  change s.names at n
  change glDual ((s.raw.dual.value s.path f hl n : GL (s.raw.size n) (ZMod (2 ^ K.len)))⁻¹ *
    s.raw.dual.value s.path g hl n) = _
  rw [s.raw.dual_value, s.raw.dual_value]
  refine (dual_ratio (s.raw.value s.path f hl n) (s.raw.value s.path g hl n)).trans ?_
  have eq := (s.raw.full n).relative s.path hl (carried n)
  refine eq.trans ?_
  ext i j
  simp [reduce, reduceP, GeneralLinearGroup.map_apply, PadicInt.cast_toZModPow _ _ hl]
  rfl

open JointPlan.Centres
attribute [local instance] MarkedFibre.group

variable {G : Type} [AddCommGroup G] {Y : G} {h d : ℕ} {I : Type} {d₀ : ℕ}
    (b : RegisterMatch.Layout Z S I d₀) (D : Ingress Z K h d)
    (r : NominatedFrames.Chart Z K h S Y z)
    (p : Frames A y → PathCoordinates.Mark h (2 ^ l) Y)

/-- Only one starting entry is needed. Every other marking uses
the actual reset on both copies, preserving its other coordinates. -/
theorem starting_reset {n : ℕ} (e : S.Y ≃ Fin n) (hr : r.moving = s.labels.moving hl f) :
    let m := s.labels.fibre hl b D r p e
    m.moving g = renameP K X.moveZ⁻¹ ∧
      ∀ ω, m.reset ω X = MarkedFibre.both ((m.mark g).raw (m.mark ω)) := by
  intro m
  have he : (primalFrame K m.base.moving)⁻¹ * primalFrame K (m.mark g).moving =
      reduceP K X.moveZ := by
    change (primalFrame K r.moving)⁻¹ * primalFrame K (s.labels.moving hl g) = _
    rw [hr]
    exact s.starting hl f g X T carried hx blocks
  exact ⟨m.moving_of_level g X he, fun ω => m.reset_of_level ω X g he⟩

end SectionConjecture.LogBound.MarkedCharts.Sources
