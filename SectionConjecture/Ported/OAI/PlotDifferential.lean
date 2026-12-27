/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import OAI.NumberTheory.Transcendence.Geo.Log.SecBC
import OAI.NumberTheory.Transcendence.Geo.Analytic.PlotEval

/-!
# Pullback of a ring differential along a real plot

Adapted from the private density lemmas in OpenAI/math, commit
25d68c071b4859f800ddbe07a3d51f37830104d2, Apache 2.0,
`lean/OAI/NumberTheory/Transcendence/IteratedPeriods/EllipticCohomologyComparison.lean`.
Here we work directly with `toNΓ` on a complex fibre, without the elliptic
model or the dependency on its period theory. The two evaluation rules
are public so they can also be applied on complementary plane charts.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.PlotDifferential

open AlgebraicGeometry
open OAI.NumberTheory.Transcendence Analytic Geo LogFam

variable {X : SchFT ℂ} {f : ℝ → X.pt (Sp.pt (RingHom.id ℂ))} {t : ℝ}

abbrev density (f : ℝ → X.pt (Sp.pt (RingHom.id ℂ))) (t : ℝ)
    (w : (rd (Sp.adj X.π)).cdga.Piece 1) : ℂ :=
  Ext.eval (fun _ : Fin 1 => (1 : ℝ))
    ((asForm (RingHom.id ℂ) ((toNΓ X).f 1 w)).eval f t)

private theorem scalar_germ (r : Γ(X.X, ⊤)) (w : (rd (Sp.adj X.π)).cdga.Piece 1)
    (z : X.X) : algFormGerm ((toNΓ X).f 1 (r • w)) z =
      X.X.germOs ⊤ z trivial r • algFormGerm ((toNΓ X).f 1 w) z := by
  let Z := (ofSFT _).obj X
  have h : Z.globalCoord.stalk z ⟨trivial⟩ r = X.X.germOs ⊤ z trivial r :=
    Z.globalCoord_coords r z
  erw [← h]
  exact congrArg (fun a : (Z.diff.stalk z).cdga.Piece 1 => a.val)
    (((Z.globalCoord.allows z ⟨trivial⟩).pieceMap 1).map_smulₛₗ r w)

theorem density_smul (hf : SmoothAt f t) (r : Γ(X.X, ⊤))
    (w : (rd (Sp.adj X.π)).cdga.Piece 1) :
    density f t (r • w) = (f t).val.evalΓ r * density f t w := by
  unfold density
  rw [eval_asForm _ hf rfl, scalar_germ, plotEval_smul, Scheme.pt.evalOs_germOs_top,
    ← eval_asForm, map_smul]
  rfl

theorem density_diff (hf : SmoothAt f t) (r : Γ(X.X, ⊤)) :
    density f t ((rd (Sp.adj X.π)).dx₁ r) =
      deriv (fun u => (f u).val.evalΓ r) t := by
  have hg (z : X.X) : algFormGerm ((toNΓ X).f 1 ((rd (Sp.adj X.π)).dx₁ r)) z =
      (algDiffStalk z).Dx (X.X.germOs ⊤ z trivial r) := by
    let Z := (ofSFT _).obj X
    have h : Z.globalCoord.stalk z ⟨trivial⟩ r = X.X.germOs ⊤ z trivial r :=
      Z.globalCoord_coords r z
    erw [← h]
    exact (Z.globalCoord.allows z ⟨trivial⟩).map_Dx r
  have mem : (f t).val.support ∈ (⊤ : X.X.Opens) := trivial
  rw [density, eval_asForm _ hf rfl, hg, ← X.X.rawOf_apply r mem,
    plotEval_Dx _ hf rfl (X.X.regOn_rawOf ⊤ r _ trivial), Ext.eval_ι, fderiv_apply_one_eq_deriv]
  simp only [Scheme.pt.eval_rawOf_top]

end SectionConjecture.PlotDifferential
