import OAI.NumberTheory.Transcendence.PeriodBounds.SchwarzBounds.IntegralFlags
import OAI.NumberTheory.Transcendence.PeriodBounds.FlagInterpolation.FlagCalculus
import SectionConjecture.LogBound.SeedEstimates.LivePlan
import SectionConjecture.LogBound.SeedEstimates.TensorArrows

/-!
# The integral display of an ordinary weight filtration

For #2721 and #3672, trmark 7–31. Apply the lattice splitting of
the pinned library to the increasing filtration k ↦ W (-k).
Only the measured display changes. The original digit wires stay
in their given marking (trperiod 1330–1334).
-/

set_option autoImplicit false
noncomputable section
namespace SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree.Ordinary
open OAI.AlgebraicGeometry.ZilberPink Availability FlagGeneration
open OAI.NumberTheory.Transcendence Groups Matrix PeriodBounds MarkedSystems FormalFlags
open FlagInterpolation SchwarzBounds.LatticeSplittings

variable {I : Type} [Fintype I] [DecidableEq I]

/-- Choose a unimodular change on the original lattice. Its direction is
from the given Betti coordinates to the graded display coordinates. -/
theorem integral_display {W : ModuleFlag ℚ I} (h : W.Good) :
    ∃ (g : GL I ℤ) (wt : I → ℤ),
      W.map (g.val.map (Int.castRingHom ℚ)) = std (-wt) := by
  obtain ⟨a, ha⟩ := h.bot
  obtain ⟨z, hz⟩ := h.top
  let b := Pi.basisFun ℚ I
  have hb : RespectsLattice (Submodule.span ℤ (Set.range b)) b := rfl
  have inc : Monotone (fun k => W (-k)) := fun _ _ e => h.anti (neg_le_neg e)
  obtain ⟨c, w, hc, cut⟩ := Patch.adapted _ hb.isLattice inc
    (a := -a) (b := -z) (by simpa using ha) (by simpa using hz) b
  obtain ⟨S, hS⟩ := hb.changeBasis hc
  let T := GeneralLinearGroup.map (algebraMap ℤ ℚ) S
  have col (i : I) : c i = T.val *ᵥ Pi.single i 1 := by
    rw [mulVec_single_one]
    funext j
    have col := congrArg (fun A => A j i) hS
    change c i j = S.val.map (algebraMap ℤ ℚ) j i
    simpa [b, Module.Basis.toMatrix_apply] using col.symm
  have eq : T⁻¹.val.mulVecLin ∘ c = Pi.basisFun ℚ I := by
    funext i
    rw [Function.comp_apply, col, mulVecLin_apply, gl_inv_mulVec_cancel]
    simp
  refine ⟨S⁻¹, w, ?_⟩
  ext k x
  change x ∈ (W k).map T⁻¹.val.mulVecLin ↔ _
  have hw := cut (-k)
  rw [neg_neg] at hw
  rw [hw, Submodule.map_span, ← Set.image_comp, eq, Module.Basis.mem_span_image, mem_std]
  simp [Set.subset_def]
  exact forall_congr' fun i => not_imp_comm.trans (by simp; rw [show -k < w i ↔ -w i < k from neg_lt])

variable [Tangent.Current] {K : IntermediateField ℚ ℂ} {P : Desk K → Prop}
    {E : Subtype P} {ok : Inputs P}

/-- The weight-adapted basis and its complex realization can both be
fixed from the live plan before choosing the compact landing set. -/
theorem LivePlan.integral_display (s : LivePlan ok E) :
    ∃ (g : GL s.root.n.α ℤ) (b : GL s.root.n.α ℂ),
      g.val.map (Int.castRingHom ℂ) = b.val ∧
      ∃ wt : s.root.n.α → ℤ,
        s.root.weight.map (g.val.map (Int.castRingHom ℚ)) = std (-wt) := by
  obtain ⟨p⟩ := (inferInstance : Nonempty (EmbeddingReturn E.1))
  obtain ⟨g, wt, eq⟩ := Ordinary.integral_display ((root_weight s.strict).good p)
  exact ⟨g, GeneralLinearGroup.map (Int.castRingHom ℂ) g, rfl, wt, eq⟩

end SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree.Ordinary
