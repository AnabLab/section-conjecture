import SectionConjecture.LogBound.SeedEstimates.SpeedPlan
import SectionConjecture.LogBound.SeedEstimates.OrdinaryCategory
import SectionConjecture.LogBound.SeedEstimates.PrincipalDesks
import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.Forcing.Logarithms
import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.CommonSpread
import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.FormalFlags.Basic

/-!
# Scalar graphs in the ordinary model

For #2721 and #3672, trperiod 1129–1155. Fix a detector, its marking
and a starting desk. The Betti residue supplies the same two Tate lines
for all slopes. Each slope can use its own pointed refinement carrying
one admitted ray. The input predicate and the ordinary model are supplied
separately.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree.Detector

noncomputable section

open OAI.AlgebraicGeometry.ZilberPink Availability FlagGeneration GeometricDetection
open OAI.NumberTheory.Transcendence Groups Matrix PeriodBounds MarkedSystems FormalFlags
open Transport Period Ordinary
open OAI.NumberTheory.Transcendence.Schanuel.Osculation (logLine)
open scoped LaurentSeries

variable [Tangent.Current] {K : IntermediateField ℚ ℂ} {P : Desk K → Prop}
  {ok : Inputs P} {X : SystemData} {n : FI} {Y : HodgeEstimate n}
  (w : DetectorData X Y) (D : Subtype P) (f : Pass D.1 X.X.H)
  {m d k p : ℕ}

/-- One chosen slope is represented on some pointed refinement of D.
Its ray must itself supply a permitted occurrence. -/
def SpeedRay (ok : Inputs P) (w : DetectorData X Y) (D : Subtype P)
    (f : Pass D.1 X.X.H) (b : K) : Prop :=
  ∃ (E : Subtype P) (i : D ≤ E) (c : E.1.A)
    (r : Ray w (f.comp (Desk.arrow (show D.1 ≤ E.1 from i))) w.u c),
    E.1.val c = b ∧ r.Regular ∧ ok E r.input

/-- The single admitted speed pair witnesses the graph on the fixed
ordinary sum. The refined marking specializes to the original marking. -/
theorem speedRealizes
    (h : w.SatisfiesBounds m d k (f.lift D.1.zero))
    (nz : Y.c.N ^ (p+1) ≠ 0) (z : Y.c.N ^ (p+1+1) = 0)
    {b : K} (ray : SpeedRay ok w D f b) :
    Realizes ok (⟨D, (Tate.source D.1 p).V⟩ : Object P (Unit ⊕ Unit))
      ((ModuleFlag.graph (logLine b)).shift (-(p+1))) := by
  obtain ⟨E,i,c,r,eq,reg,allowed⟩ := ray
  let g := Desk.arrow (show D.1 ≤ E.1 from i)
  have same : (f.comp g).lift E.1.zero = f.lift D.1.zero := by
    change f.lift (g.lift E.1.zero) = _
    rw [show g.lift E.1.zero = D.1.zero from Desk.pointed _]
  have h' : w.SatisfiesBounds m d k ((f.comp g).lift E.1.zero) := same.symm ▸ h
  obtain ⟨a,inputs,⟨W,strict⟩,graph⟩ := r.speedPlan_correct p h' reg nz z
  have spec := graph K E.1.val (algebraMap K ℂ) E.1.zero E.1.embed_comp
  rw [eq] at spec
  refine ⟨shiftedGraph_good _ _, E, i, r.speedFlag p, ?_⟩
  have root : (Object.mk D (Tate.source D.1 p).V).atDesk i = (Tate.source E.1 p).V := by
    simp only [Object.atDesk, Tate.source, FlagRealization.LogPanel.plain, Panel.tate,
      Panel.pull_sum, Panel.pull_powers]
  rw [root]
  refine ⟨r.speedPlan p a nz z, W, spec, strict, ?_⟩
  intro s hs
  rw [inputs, List.mem_singleton] at hs
  exact hs.symm ▸ allowed

variable [IsDirectedOrder (Subtype P)] (M : Model ok)

/-- Use the comparison with the sum in the ordinary category. The
identity matrix preserves the ordered pair of Tate coordinates. -/
theorem speedLR
    (h : w.SatisfiesBounds m d k (f.lift D.1.zero))
    (nz : Y.c.N ^ (p+1) ≠ 0) (z : Y.c.N ^ (p+1+1) = 0)
    {b : K} (ray : SpeedRay ok w D f b) :
    M.C.LR (M.C.sum (M.obj ⟨D, Panel.tate 2 D.1 p⟩)
      (M.obj ⟨D, Panel.tate 2 D.1 (p+1)⟩))
      ((ModuleFlag.graph (logLine b)).shift (-(p+1))) := by
  have lr := (M.laurent _ _).mpr (speedRealizes w D f h nz z ray)
  have e := M.C.lr_comap (M.sum D (Panel.tate 2 D.1 p) (Panel.tate 2 D.1 (p+1)))
    minj_one lr
  rwa [castL, Matrix.map_one _ (_root_.map_zero _) (_root_.map_one _), ModuleFlag.comap_one] at e

/-- Fix the Tate pair using the rational residue before choosing the
refinement needed to realize any particular logarithm. -/
theorem modelRich
    (h : w.SatisfiesBounds m d k (f.lift D.1.zero))
    (rays : ∀ b : K, SpeedRay ok w D f b) : M.C.Rich := by
  let := w.dec
  obtain ⟨p,nz,z⟩ := speedExponent w h.boundedDetector.finds.nonzero
  apply FlagCategory.rich_of_log (A := M.obj ⟨D, Panel.tate 2 D.1 p⟩)
    (B := M.obj ⟨D, Panel.tate 2 D.1 (p+1)⟩) (d := -(p+1))
  intro b
  exact speedLR w D f M h nz z (rays b)

section Principal

variable {D₀ : Desk K} {ok₀ : Inputs (principal D₀)}
  (U : Subtype (principal D₀)) (g : Pass U.1 X.X.H)

/-- Admission by the input predicate is independent of the construction
of the two formal arms. It is only required on the gauge open. -/
def AdmitsSpeed (ok₀ : Inputs (principal D₀)) (w : DetectorData X Y)
    (U : Subtype (principal D₀)) (g : Pass U.1 X.X.H) : Prop :=
  ∀ (V : Subtype (principal D₀)) (i : U ≤ V) (c : V.1.A)
    (r : Ray w (g.comp (Desk.arrow (show U.1 ≤ V.1 from i))) w.u c),
    IsUnit ((Desk.arrow (show U.1 ≤ V.1 from i)).ψ (g.ψ (denominator w))) →
      r.Regular → ok₀ V r.input

/-- First invert the gauge determinant. On a further principal open
represent this single slope, retaining the same embedding at the mark. -/
theorem principalSpeedRay
    (hK : letI := D₀.val.toAlgebra; IsFractionRing D₀.A K)
    (unit : X.X.H.eval (g.lift U.1.zero) (denominator w) ≠ 0)
    (pair : Paired w) (accept : AdmitsSpeed ok₀ w U g) (b : K) :
    SpeedRay ok₀ w U g b := by
  have nz : g.ψ (denominator w) ≠ 0 := by
    intro e
    apply unit
    rw [Pass.eval_lift, RingHom.comp_apply, e, map_zero]
  obtain ⟨A,j,hA,u⟩ := principal.inlet U.property _ nz
  obtain ⟨B,l,hB,_,c,e⟩ := principal.value hK hA b
  have valid : IsUnit ((Desk.arrow (j.trans l)).ψ (g.ψ (denominator w))) := by
    rw [Desk.arrow_trans]
    exact u.unit.map (Desk.arrow l).ψ
  obtain ⟨_,r,_,hr⟩ := pair B (g.comp (Desk.arrow (j.trans l))) valid c
  exact ⟨⟨B,hB⟩, j.trans l, c, r, e, hr, accept ⟨B,hB⟩ (j.trans l) c r valid hr⟩

/-- Apply the generic result using the determinant and paired arms of
the selected detector. No common open for all slopes is required. -/
theorem principalRich (M : Model ok₀)
    (hK : letI := D₀.val.toAlgebra; IsFractionRing D₀.A K)
    (h : w.SatisfiesBounds m d k (g.lift U.1.zero))
    (unit : X.X.H.eval (g.lift U.1.zero) (denominator w) ≠ 0)
    (pair : Paired w) (accept : AdmitsSpeed ok₀ w U g) : M.C.Rich :=
  modelRich w U g M h (principalSpeedRay w U g hK unit pair accept)

end Principal

end

end SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree.Detector
