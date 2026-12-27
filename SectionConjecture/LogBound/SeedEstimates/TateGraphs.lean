import SectionConjecture.LogBound.SeedEstimates.PowerMaps
import SectionConjecture.LogBound.SeedEstimates.ShiftedPair
import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.Forcing.Logarithms
import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.Basic.Specialization

/-!
# Shifted graphs from the two ordinary Tate columns

Trperiod 1129–1155, #2721 and #3672. The constant flag is identified
at one complex mark extending the chosen field specialization. First
descend strictness there, then compute the effect of translating the
first factor by the residue while the second factor is constant.
-/


set_option autoImplicit false

namespace SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree.Detector.Tate

noncomputable section

open OAI.AlgebraicGeometry.ZilberPink Availability FlagGeneration FlagRealization
open OAI.NumberTheory.Transcendence Groups Matrix PeriodBounds MarkedSystems FormalFlags
open HodgeMetric Transport MatrixApprox ResidueLines Function IsNilpotent
open OAI.NumberTheory.Transcendence.Schanuel.Osculation (logLine)
open scoped LaurentSeries PowerSeries

variable [Tangent.Current] {H : Hall} {I : Type} [Fintype I] [DecidableEq I]
  (Y : HodgeEstimate I) (j : Pass H Y.B.D) {K : Type} [Field K]
  (ψ : H.A →+* K) (σ : K →+* ℂ) (s : H.Mark) (F : ModuleFlag K I) (n : ℕ)

omit [Tangent.Current] in
private lemma tateFlag (a : ℤ) :
    (Panel.tate 2 H a).drape s = ModuleFlag.jump (-a) := by
  funext p
  change glSub ((Panel.tate 2 H a).P s)⁻¹ (if p ≤ -a then ⊤ else ⊥) =
    if p ≤ -a then ⊤ else ⊥
  split
  · exact OrderIso.map_top _
  · exact OrderIso.map_bot _

omit [Tangent.Current] in
private lemma sourceFlag :
    (source H n).panelFlag s =
      (ModuleFlag.jump (-(n : ℤ))).plus (ModuleFlag.jump (-(n+1))) := by
  funext p
  change ((Panel.tate 2 H n).sum (Panel.tate 2 H (n+1))).drape s p = _
  rw [Panel.sum_drape, tateFlag, tateFlag]
  ext v
  rw [mem_sumSub, ModuleFlag.mem_plus]

omit [Tangent.Current] in
private lemma endFlag (Z : LogPanel H I) :
    (endomorphisms Z).panelFlag s = ModuleFlag.tensor (Z.panelFlag s) (dualF (Z.panelFlag s)) := by
  funext p
  change (Z.V.tensor Z.V.dual).drape s p = _
  rw [Panel.tensor_drape, show Z.V.dual.drape s = dualF (Z.panelFlag s) from
    funext (Z.V.dual_drape s)]
  rfl

/-- The ordinary pair cuts the prescribed two jumps in the constant flag. -/
theorem jumps
    (ext : σ.comp ψ = H.eval s) (paint : F.vecScale σ = (boundary Y j).panelFlag s)
    (nz : Y.c.N ^ (n+1) ≠ 0) (z : Y.c.N ^ (n+1+1) = 0) :
  (F.tensor (dualF F)).comap ((columns (pulledResidue j Y.V) n).map ψ) =
    (ModuleFlag.jump (-(n : ℤ))).plus (ModuleFlag.jump (-(n+1))) := by
  have d := ((paired Y j n).mono (pair_injective nz z) s).1
  rw [← ext, endFlag, sourceFlag] at d
  apply ModuleFlag.scale_injective σ
  rw [ModuleFlag.scale_comap, scale_tensor, scale_dual, paint,
    ModuleFlag.scale_plus, scale_jump, scale_jump]
  exact d

variable [CharZero K]

/-- The first factor moves by the speed exponential. -/
def translated (Y : HodgeEstimate I) (j : Pass H Y.B.D) (ψ : H.A →+* K)
    (F : ModuleFlag K I) (t : K⟦X⟧) : ModuleFlag K⸨X⸩ (I × I) :=
  let L := F.vecScale (algebraMap K K⸨X⸩)
  let C := (pulledResidue j Y.V).map ψ
  (L.map (exp ((t : K⸨X⸩) • castL C))).tensor (dualF L)

/-- The pullback uses the same two columns as the arrow of log panels. -/
theorem shifted
    (ext : σ.comp ψ = H.eval s) (paint : F.vecScale σ = (boundary Y j).panelFlag s)
    (nz : Y.c.N ^ (n+1) ≠ 0) (z : Y.c.N ^ (n+1+1) = 0) (t : K⟦X⟧) :
    (translated Y j ψ F t).comap (castL ((columns (pulledResidue j Y.V) n).map ψ)) =
      (ModuleFlag.graph t).shift (-(n+1)) := by
  have e := jumps Y j ψ σ s F n ext paint nz z
  have a : (columns (pulledResidue j Y.V) n).map ψ =
      pair ((pulledResidue j Y.V).map ψ) n := by
    simp only [columns, pair, Matrix.map_add _ (_root_.map_add ψ), Matrix.map_mul,
      map_line, Matrix.map_pow, map_matFst, map_matSnd]
  rw [a] at e ⊢
  exact shiftedPair ((power_zero_iff Y j ψ _).mpr z) e t

/-- Use with objects A and B the two ordinary Tate lines. Only their sum
needs to be in the category. The intermediate log object is in the plan. -/
theorem richFromPair (C : FlagCategory K) (A B : C.Obj Unit)
    (ext : σ.comp ψ = H.eval s) (paint : F.vecScale σ = (boundary Y j).panelFlag s)
    (nz : Y.c.N ^ (n+1) ≠ 0) (z : Y.c.N ^ (n+1+1) = 0)
    (lr : ∀ b : K, C.LR (C.sum A B)
    ((translated Y j ψ F (logLine b)).comap
      (castL ((columns (pulledResidue j Y.V) n).map ψ)))) :
    C.Rich := by
  apply FlagCategory.rich_of_log (A := A) (B := B) (d := -(n+1))
  intro b
  rw [← shifted Y j ψ σ s F n ext paint nz z]
  exact lr b

end

end SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree.Detector.Tate
