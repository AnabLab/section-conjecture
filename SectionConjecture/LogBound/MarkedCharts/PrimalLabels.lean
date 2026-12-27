import SectionConjecture.LogBound.MarkedCharts.StartingFrames
import SectionConjecture.LogBound.SeedEstimates.NominatedJet
import OAI.NumberTheory.Transcendence.Groups.RSys.TateDefs

/-!
# The two relative frames on the same named torsors

For #2720, trmark 338–371. Let f be the local frame and g the carried
frame. On the original system the jet reads g to f. The moving reset
reads the dual labels f to g. Both statements use the same sections.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.MarkedCharts.Sources

open AlgebraicGeometry OAI.AlgebraicGeometry.ZilberPink
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems
open Nonstandard Grid ValuedLattice DigitWindows Groups Matrix
open scoped Alphabet
open PadicSchanuel MarkedWires TorusCharts.LevelMarkings
open JointPlan.ProbeProducts Transport LevelTorsors

attribute [local instance] SystemNames.finite SystemNames.decidable

variable {U J : Type} [CommRing U] [ConnectedSpace (PrimeSpectrum U)]
    {A : J → Type} [∀ j, CommRing (A j)] [∀ j, Algebra U (A j)]
    {x y : U →+* ℂ} {l : ℕ} {K : Region} {Z : Systems}
    {S : Polylogarithm.Shape} {z : S.Q → ℂˣ}
    (s : Sources A x y Z S z l) (hl : K.len ≤ l) (f g : Frames A y)
    [DecidableEq s.positions] (T : ∀ n, GL (s.raw.size n) ℤ_[2])
    (carried : ∀ n, (s.raw.cover n).pushSol
      (GeneralLinearGroup.map (PadicInt.toZModPow l) (T n))
      ((g (s.raw.index n)).comp (s.raw.identify n).toAlgHom) =
      (f (s.raw.index n)).comp (s.raw.identify n).toAlgHom)

include carried

/-- Taking the entries in the reverse order cancels the inverse in
the contragredient. All copies of a given name use the same transport. -/
theorem carried_entry (i j : Z.moving.α) :
    ((primalFrame K (s.moving hl g))⁻¹ * primalFrame K (s.moving hl f)).val i j =
      PadicInt.toZModPow K.len
        ((blockDiagonal' (fun d => (T (s.useAt d)).val)).submatrix s.order s.order j i) := by
  let σ := PadicInt.toZModPow (p := 2) K.len
  have reduced (n : s.names) :
      (s.raw.value s.path f hl n)⁻¹ * s.raw.value s.path g hl n = reduceP K (T n) := by
    refine ((s.raw.full n).relative s.path hl (carried n)).trans ?_
    ext i j
    simp [reduce, reduceP, GeneralLinearGroup.map_apply, PadicInt.cast_toZModPow _ _ hl]
    rfl
  have pair (n : s.names) :
      (glDual ((s.raw.value s.path g hl n)⁻¹ * s.raw.value s.path f hl n)).val =
        ((T n).val.map σ)ᵀ := by
    rw [glDual_val, _root_.mul_inv_rev, inv_inv, reduced]
    rfl
  rw [s.relative hl g f]
  simp only [pair]
  rw [← blockDiagonal'_transpose (fun d => (T (s.useAt d)).val.map σ),
    ← blockDiagonal'_map (fun d => (T (s.useAt d)).val) σ σ.map_zero]
  rfl

variable (X : Smooth Z.moving.α) (hx : X.Regular)
    (blocks : X.m.val = (blockDiagonal' (fun d =>
      ((T (s.useAt d)).val.map (algebraMap ℤ_[2] ℚ_[2])))).submatrix s.order s.order)

include hx blocks

/-- Compute the starting comparison of the moving reset and the
transpose needed for the jet on the original columns simultaneously.
The second conjunct with the identity twist is the entry test of
`relative_band_iff` for M = X.moveZ. -/
theorem starting_both :
    (primalFrame K (s.labels.moving hl f))⁻¹ * primalFrame K (s.labels.moving hl g) =
      reduceP K X.moveZ ∧
    ∀ i j, ((primalFrame K (s.moving hl g))⁻¹ * primalFrame K (s.moving hl f)).val i j =
      PadicInt.toZModPow K.len (X.moveZ.val j i) := by
  refine ⟨s.starting hl f g X T carried hx blocks, fun i j => ?_⟩
  rw [s.carried_entry hl f g T carried i j, s.ordered X T hx blocks]

variable (M : GL Z.moving.α ℤ_[2]) (τ : ℤ_[2]ˣ) (c : (Word K)ˣ)
    (unit : PadicInt.toZModPow K.len τ.val = c.val)

include unit

/-- When the named systems carry the twisted jet, it is enough to
identify their ordered sum over the fraction field. The conclusion
is the primal entry hypothesis for the original fibre at f, based at g. -/
theorem starting_jet
    (jet : X.m = GeneralLinearGroup.map (algebraMap ℤ_[2] ℚ_[2]) (τ • M)) :
    ∀ i j, ((primalFrame K (s.moving hl g))⁻¹ * primalFrame K (s.moving hl f)).val i j =
      c.val * PadicInt.toZModPow K.len (M.val j i) := by
  have lift : X.moveZ = τ • M := ArithmeticSystem.Integral.up_injective (hx.move.trans jet)
  intro i j
  rw [(s.starting_both hl f g T carried X hx blocks).2 i j, lift, gl_smul_val,
    Matrix.smul_apply, smul_eq_mul, _root_.map_mul, unit]

/-- If the jet is read on the dual labels themselves, in the same
carried-to-local direction, the ordered transport must instead be
the contragredient of the twisted jet. -/
theorem starting_labels_jet
    (jet : X.m = GeneralLinearGroup.map (algebraMap ℤ_[2] ℚ_[2]) (glDual (τ • M))) :
    ∀ i j, ((primalFrame K (s.labels.moving hl g))⁻¹ *
        primalFrame K (s.labels.moving hl f)).val i j =
      c.val * PadicInt.toZModPow K.len (M.val j i) := by
  have lift : X.moveZ = glDual (τ • M) :=
    ArithmeticSystem.Integral.up_injective (hx.move.trans jet)
  have back : (primalFrame K (s.labels.moving hl g))⁻¹ *
      primalFrame K (s.labels.moving hl f) = (reduceP K X.moveZ)⁻¹ := by
    rw [← s.starting hl f g X T carried hx blocks, _root_.mul_inv_rev, inv_inv]
  rw [lift, ← map_inv] at back
  intro i j
  rw [back]
  change PadicInt.toZModPow K.len (((glDual (τ • M))⁻¹).val i j) = _
  rw [glDual_inv_val, transpose_apply, gl_smul_val, Matrix.smul_apply, smul_eq_mul,
    _root_.map_mul, unit]

end SectionConjecture.LogBound.MarkedCharts.Sources

namespace SectionConjecture.LogBound.TorusActions.Endpoint

/-- The generator equation from `PeriodFlags.forward_roots` gives the
twist for the carried-to-local comparison, including the exponent. -/
theorem reverse_twist {l : ℕ} {Q : Type} {z : Q → ℂˣ} (a b : Endpoint (2 ^ l) z)
    (u : ℤ_[2]ˣ) (d : ℕ)
    (h : b.ratio a = Units.map (PadicInt.toZModPow (p := 2) l).toMonoidHom u) :
    PadicInt.toZModPow l (u⁻¹ ^ d).val = (a.ratio b ^ d).val := by
  change (Units.map (PadicInt.toZModPow (p := 2) l).toMonoidHom (u⁻¹ ^ d)).val = _
  rw [map_pow, map_inv, ← h, reverse_ratio a b]

end SectionConjecture.LogBound.TorusActions.Endpoint
