import SectionConjecture.LogBound.MarkedCharts.NamedRoute
import SectionConjecture.LogBound.MarkedCharts.PrimalJet
import SectionConjecture.LogBound.MarkedCharts.PrimalLabels

/-!
# A single named system on the full moving lattice

For #2720, trmark 338–371. Use one occurrence of the system in the
original order. The two tuples can have different scalar roots. Only
their system entries enter the comparison on the moving columns.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.MarkedCharts.LevelFactors

open AlgebraicGeometry OAI.AlgebraicGeometry.ZilberPink
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems
open Nonstandard Grid ValuedLattice DigitWindows Groups Matrix
open scoped Alphabet
open PadicSchanuel MarkedWires TorusCharts.LevelMarkings LevelTorsors
open JointPlan.ProbeProducts JointPlan.Centres.Restriction

attribute [local instance] SystemNames.finite SystemNames.decidable

variable {H : Hall} {Z : Systems} {S : Polylogarithm.Shape} {b : ℕ}
    {X : ArithmeticSystem 2 H Z.moving.α} {h : X.Integral}
    {F : Torsor H.A (GL Z.moving.α (ZMod (2 ^ (b + 1))))}
    (full : IsFrameTorsor h.onAnchorZ (b + 1) F) (u : S.Q → H.Aˣ)
    {s t : H.Mark}
    (p : EtalePathAction.Line (H.loc H.zero).toRingHom (H.loc t).toRingHom)

/-- The one named occurrence is indexed by the original moving columns. -/
def singleSource :
    Sources (family (ι := fun _ : Unit => Z.moving.α) (fun _ => F) u)
      (H.loc H.zero).toRingHom (H.loc t).toRingHom Z S
      (fun i => Units.map (H.loc t).toRingHom.toMonoidHom (u i)) (b + 1) :=
  orderedSources (Z := Z) (S := S) (ι := fun _ : Unit => Z.moving.α)
    (X := fun _ => X) (h := fun _ => h) (F := fun _ => F)
    (fun _ => full) u (fun _ : Unit => ()) (Equiv.uniqueSigma (fun _ : Unit => Z.moving.α)).symm p

/-- Read the carried entry `g` against the local entry `k`. The Tate
factor is reduced on the same band as the untwisted matrix. -/
theorem single_jet (q : H.Route (H.loc s) (H.loc t)) {K : Region} (hl : K.len ≤ b + 1)
    (g k : Frames (family (ι := fun _ : Unit => Z.moving.α) (fun _ => F) u)
      (H.loc t).toRingHom)
    (carried : F.pushSol (GeneralLinearGroup.map (PadicInt.toZModPow (b + 1)) (h.trZ s t q))
      (g (.inl ())) = k (.inl ()))
    (M : GL Z.moving.α ℤ_[2]) (τ : ℤ_[2]ˣ) (c : (Word K)ˣ)
    (jet : h.trZ s t q = τ • M) (unit : PadicInt.toZModPow K.len τ.val = c.val) :
    let src := singleSource (Z := Z) (S := S) (X := X) (h := h) (t := t) full u p
    (src.moving hl g).symm.trans (src.moving hl k) = bandMatrix K c M := by
  intro src
  letI : DecidableEq (singleSource (Z := Z) (S := S) (X := X) (h := h) (t := t)
      full u p).positions := (inferInstance : DecidableEq Unit)
  let T : ∀ n, GL (src.raw.size n) ℤ_[2] := fun _ => h.trZ s t q
  apply (relative_band_iff K _ _ c M).mpr
  intro i j
  refine (src.carried_entry hl k g T ?_ i j).trans ?_
  · intro n
    change Unit at n
    cases n
    exact carried
  · change PadicInt.toZModPow K.len
      (blockDiagonal' (fun _ : Unit => (h.trZ s t q).val) ⟨(), j⟩ ⟨(), i⟩) = _
    rw [blockDiagonal'_apply_eq, jet, gl_smul_val, Matrix.smul_apply, smul_eq_mul,
      _root_.map_mul, unit]

end SectionConjecture.LogBound.MarkedCharts.LevelFactors
