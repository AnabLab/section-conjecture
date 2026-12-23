import SectionConjecture.LogBound.ValuedScan.Flag
import OAI.NumberTheory.Transcendence.PadicSchanuel.LatticeGeometry.PresentationEstimates

/-!
# Valued action of the last gates

Lemma 22.1 (`lem:compile5`) and equation (22.1).
For the auxiliary gates at the finite place [S] bounds the displacement
of the origin by two scaled log norms. Once this puts the image of
the origin in the right component, the directed calls are preserved
exactly for every pair of points.
-/

open Matrix

namespace SectionConjecture.LogBound.ValuedAction

noncomputable section

open OAI.NumberTheory.Transcendence
open Schanuel Schanuel.Presentation Schanuel.ShiftedLattice Filter
open PadicSchanuel.LocalWeights PadicSchanuel.LocalWeights.UltrametricAbsoluteValue
open PadicSchanuel.LatticeGeometry
open OAI.Analysis
open scoped Classical Kronecker ValuedScan

variable [HasFullValueGroup] {ι : Type} {W : ValuedEnvironment ι} {R : Reg ι}
  [ValuedLatticeLaws]

/-- Scaled log bounds on a family of gates and their inverses.
These bounds at a fixed cloud need only be finite. -/
structure Gate (W : ValuedEnvironment ι) (R : Reg ι) where
  /-- The literal matrix units of the arithmetic program. -/
  matrix : ∀ i, (Matrix (R i) (R i) ℂ)ˣ
  /-- A common bound, allowed to depend on the fixed test. -/
  bounds : ∃ c : ℝ,
    (∀ᶠ i in W.U, MatrixHeight.LocalBound (.fin valuationPlace) (c / W.t i) (matrix i).val) ∧
     ∀ᶠ i in W.U, MatrixHeight.LocalBound (.fin valuationPlace) (c / W.t i) (matrix i).inv

namespace Gate

variable (D : Gate W R)

/-- The forward matrix on the full register. -/
def mat : Mats R.toFrame R := fun i => (D.matrix i).val

omit [ValuedLatticeLaws] in
/-- Each row map is surjective. -/
theorem onto (i : ι) : Surj (D.mat i) :=
  Matrix.mulVec_surjective_iff_isUnit.mpr (D.matrix i).isUnit

/-- The image of the origin belongs to the component. -/
theorem origin :
    Same (originₚ W R) ((originₚ W R).push R.toFrame D.mat D.onto) := by
  obtain ⟨c, h, k⟩ := D.bounds
  refine (Strip.same (s := 0 + c) (originₚ W R) ?_).symm
  exact PhP.strip D.onto (fun i => (D.matrix i).val_inv) h k
    (Strip.refl (originₚ W R) le_rfl)

/-- All integrable majorants for directed calls remain valid. -/
theorem thin {x y : ValuedRegisterLattice W R} (h : Thin x y) :
    Thin (x.push R.toFrame D.mat D.onto) (y.push R.toFrame D.mat D.onto) := by
  obtain ⟨f, hf, b⟩ := h
  refine ⟨f, hf, fun s hs => ?_⟩
  rw [PhP.calls]
  exact b s hs

/-- Action on the whole component, even outside the order interval
of the clipped terms. -/
def act (x : ValuedOriginComponent W R) : ValuedOriginComponent W R :=
  ⟨x.val.push R.toFrame D.mat D.onto, D.origin.trans ⟨D.thin x.same.1, D.thin x.same.2⟩⟩

/-- The representative is the genuine image under the gate. -/
theorem value (x : ValuedOriginComponent W R) :
    (D.act x).val = x.val.push R.toFrame D.mat D.onto := rfl

/-- The determinant change cancels in each directed call. -/
theorem calls (x y : ValuedOriginComponent W R) (s : ℝ) :
    call (D.act x) (D.act y) s = call x y s := by
  rw [← liftH_inj (H := RealGerm W.U), Component.liftH_call, Component.liftH_call]
  exact PhP.calls x.val y.val D.onto s

/-- The last gate preserves distance exactly. -/
theorem dist_eq (x y : ValuedOriginComponent W R) :
    dist (D.act x) (D.act y) = dist x y := by
  rw [← sq_eq_sq₀ dist_nonneg dist_nonneg, Priced.dist_sq, Priced.dist_sq]
  simp only [calls]

end Gate

end
end SectionConjecture.LogBound.ValuedAction
