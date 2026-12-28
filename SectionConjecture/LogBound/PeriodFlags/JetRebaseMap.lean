import SectionConjecture.LogBound.PeriodFlags.Tilt

/-!
# A change of Betti origin through the marked jet construction

The multiplication matrices agree in de Rham coordinates. Descend
the comparison through these epimorphisms, including the final
permutation removing the singleton index from the Tate tensor.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PeriodFlags

open OAI.NumberTheory.Transcendence Groups PeriodBounds MarkedSystems
open OAI.AlgebraicGeometry.ZilberPink.FlagGeneration
open Matrix
open scoped Kronecker

attribute [local instance] Clarity.holds

variable {H : Hall} {I J : Type} [DecidableEq I] [Fintype I] [DecidableEq J] [Fintype J]

/-- Descend at the fraction field, then recover the matrix on the whole chart. -/
private theorem descend_identity {P Q : Panel 2 H I} {X Y : Panel 2 H J}
    (g : P.Map X) (epi : g.Epi) (f : Q.Map Y) (same : g.dR = f.dR)
    (v : P.Map Q) (hv : v.dR = 1) :
    ∃ w : X.Map Y, w.dR = 1 := by
  let ρ := algebraMap H.A (FractionRing H.A)
  obtain ⟨w, hw⟩ := g.desc_dR ρ epi (f.comp v) 1 (by
    rw [Matrix.one_mul, Panel.Map.comp_dR, hv, Matrix.mul_one, same])
  refine ⟨w, ?_⟩
  apply Matrix.map_injective (IsFractionRing.injective H.A (FractionRing H.A))
  exact hw.trans (Matrix.map_one ρ (_root_.map_zero ρ) (_root_.map_one ρ)).symm

variable {h d R : ℕ} {A B : Panel 2 H (Unit ⊕ Fin h)}
    {U U' : Panel 2 H (Request h d)}

set_option maxHeartbeats 400000 in
/-- The same identity on de Rham coordinates for any choices of the two powers. -/
theorem PolynomialPower.rebase_map (pow : PolynomialPower A d U)
    (u : A.Map B) (hu : u.dR = 1) :
    ∀ {V : Panel 2 H (Request h d)}, PolynomialPower B d V →
      ∃ v : U.Map V, v.dR = 1 := by
  induction pow with
  | zero =>
    intro V b
    cases b
    exact ⟨.id _, rfl⟩
  | succ _ g epi _ gd ih =>
    intro V b
    cases b with
    | succ prev f _ _ fd =>
      obtain ⟨v, hv⟩ := ih prev
      exact descend_identity g epi f (gd.trans fd.symm) (v.tensor u) (by
        rw [Panel.Map.tensor_dR, hv, hu, one_kronecker_one])

set_option maxHeartbeats 400000 in
theorem tilt_rebase_map {X Y : Panel 2 H I} (v : X.Map Y) (hv : v.dR = 1) (R : ℕ) :
    ∃ w : (tilt X R).Map (tilt Y R), w.dR = 1 := by
  let a := tilt_comparison X R
  let b := tilt_comparison Y R
  exact descend_identity a.map a.epi b.map rfl
    ((Panel.Map.id (Panel.tate 2 H (-(R : ℤ)))).tensor v) (by
      rw [Panel.Map.tensor_dR, Panel.Map.id_dR, hv, one_kronecker_one])

set_option maxHeartbeats 400000 in
/-- Apply to the map from the shifted standard panel to the raw one.
The torus power and the pass are identical on the two sides. -/
theorem PolynomialPower.tilted_rebase_map (pow : PolynomialPower A d U)
    (raw : PolynomialPower B d U') (u : A.Map B) (hu : u.dR = 1)
    (W : Panel 2 H (Request h (R - 1))) {D : Hall} (r : Pass D H) :
    ∃ f : ((tilt (jetSum (R := R) U W) R).pull r).Map
      ((tilt (jetSum (R := R) U' W) R).pull r), f.dR = 1 := by
  obtain ⟨v, hv⟩ := pow.rebase_map u hu raw
  let Q := (Panel.powers 2 H (Request h d) 0).tensor W
  obtain ⟨w, hw⟩ := tilt_rebase_map (v.sum (Panel.Map.id Q)) (by
    rw [Panel.Map.sum_dR, hv, Panel.Map.id_dR, fromBlocks_one]) R
  refine ⟨w.pull r, ?_⟩
  rw [Panel.Map.pull_dR, hw, Matrix.map_one _ (_root_.map_zero _) (_root_.map_one _)]

end SectionConjecture.LogBound.PeriodFlags
