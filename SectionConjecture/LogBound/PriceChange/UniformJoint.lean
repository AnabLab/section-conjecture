import SectionConjecture.LogBound.PriceChange.ChartTest
import SectionConjecture.LogBound.PriceChange.UniformExpression
import SectionConjecture.LogBound.PriceChange.SeedReference

/-!
# Arithmetic coordinates of a prescribed joint reference

Trcal 153–189 and Proof-PrescribedRows §§1–2. Split the joint ray
page, attach the two prescribed ancillary expressions, then restore
the page and mode order of the two tables. Each permutation acts on
arithmetic indices. The price system is needed only for evaluation.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.PriceChange

noncomputable section

open OAI.NumberTheory.Transcendence PeriodBounds
open Schanuel Circuit Presentation HodgeBounds
open LeafTemplates PassiveWindows AdmissibleGate.PermTrace
open scoped Alphabet

section Digits

variable [OperatorBounds]

section Weave

variable {ι : Type} {X Y Z T : Reg ι}

/-- Interleave two pairs of arithmetic registers at every price. -/
abbrev UniformPoint.weave (x : UniformPoint ((X.prod Y).prod (Z.prod T))) :
    UniformPoint ((X.prod Z).prod (Y.prod T)) :=
  fun C => run (weaveG (A := X.safe C.mood) (B := Y.safe C.mood)
    (C := Z.safe C.mood) (D := T.safe C.mood)) (x C)

/-- Interleaving preserves the original list order. -/
theorem UniformPrefixes.weave {x : UniformPoint ((X.prod Y).prod (Z.prod T))} {u : List ℝ}
    (h : UniformPrefixes x u) : UniformPrefixes x.weave u := by
  refine (h.permute (Y := (X.prod Z).prod (Y.prod T))
    (fun _ => Equiv.prodProdProdComm ..)).of_eq fun C => ?_
  simp only [UniformPoint.weave, UniformPoint.permute, weaveG, wakeG, perm_idG,
    perm_assocG, perm_swapG, perm_par, perm_seq, perm_invG]
  rfl

end Weave

variable [Digit] {X Y : Type} [PeriodBounds.Alphabet X] [PeriodBounds.Alphabet Y]
    {P Q : SeedTable}

section Arithmetic

variable {ι : Type} (k : ℝ) (l : ι → ℕ) (M M' : Reg ι)
    (d : SeedPreparation P X) (e : SeedPreparation Q Y) (b : SeedExpr (X × Y))

local notation "K₀" => ArithmeticPlans.mk k l M
local notation "K₁" => ArithmeticPlans.mk k l M'
local notation "bundle" => Reg.prod (rowReg l (X × d.W)) (rowReg l (Y × e.W))

/-- The input data are an arithmetic scale, page and mode schedules,
the two preparations, and the prescribed reference expression.
The expression may mix both pages. -/
def jointReference :
    UniformPoint (((K₀).table (X × d.W) d.pile).prod ((K₁).table (Y × e.W) e.pile)) :=
  let ray : UniformPoint ((K₀).row (X × Y)) := fun C => (K₀).warm C b
  let z := ray.permute (Y := ((K₀).row X).prod ((K₁).row Y)) fun i => (rowZip l X Y i).symm
  let a : UniformPoint ((K₀).row d.W) := fun C => (K₀).warm C d.anc
  let a' : UniformPoint ((K₁).row e.W) := fun C => (K₁).warm C e.anc
  let p := (z.pair (a.pair a')).weave
  let w := p.permute (Y := bundle) fun i => (rowZip l X d.W i).prodCongr (rowZip l Y e.W i)
  (w.pair ((UniformPoint.origin ((K₀).modes d.pile)).pair
    (UniformPoint.origin ((K₁).modes e.pile)))).weave

/-- All three lists use the same scale. Both mode piles belong
to the trailing origin. -/
theorem uniform_joint_display (j : Unit) :
    UniformDisplay (jointReference k l M M' d e b)
      ((jointWidths b.form d.anc.form e.anc.form j).map (k * ·)) := by
  rw [← jointWidths_scale]
  have hz := (uniform_warm (K₀) b).permute (Y := ((K₀).row X).prod ((K₁).row Y))
    fun i => (rowZip l X Y i).symm
  have ha := (uniform_warm (K₀) d.anc).prod (uniform_warm (K₁) e.anc)
  have hw := (hz.prod ha).weave.permute (Y := bundle)
    fun i => (rowZip l X d.W i).prodCongr (rowZip l Y e.W i)
  have hr := (UniformPrefixes.origin ((K₀).modes d.pile)).prod
    (UniformPrefixes.origin ((K₁).modes e.pile))
  have h := (hw.prod hr).weave.finish
  rw [List.nil_append, List.append_nil] at h
  exact h

end Arithmetic

open RecoveryOrders

/-- Evaluating the predetermined arithmetic reference at the
recovery prices gives the exact joint cast, before taking cells. -/
theorem jointReference_warm [Stabilize.{1,1}]
    {A : Arena} {G : Glow A} {F : ThermalInput} {S : Mask (Safe F.C.mood)}
    (r s : RecoveryOrders G F S)
    (d : SeedPreparation P X) (e : SeedPreparation Q Y) (n : ℕ) (b : SeedExpr (X × Y)) :
    jointReference F.k (pageLen F.B n) (r.mode n) (s.mode n) d e b F.C =
      JointCast.warm r s d e n b := by
  simp only [jointReference, UniformPoint.weave, UniformPoint.pair, UniformPoint.permute,
    UniformPoint.origin, JointCast.warm, ThermalInput.zipG, perm_invG, perm_par]

end Digits

open OAI.AlgebraicGeometry.ZilberPink
open OAI.AlgebraicGeometry.ZilberPink.Grid (ScaleCap)
open scoped Grid

section Ray

variable [OperatorBounds] {X Y : Type} [PeriodBounds.Alphabet X] [PeriodBounds.Alphabet Y]
    {P Q : SeedTable} {ι : Type} (k : ℝ) (l : ι → ℕ) (M M' : Reg ι)
    (d : SeedPreparation P X) (e : SeedPreparation Q Y)
    {Z : Type} [PeriodBounds.Alphabet Z] [AddCommGroup Z] (E : Z ≃ X × Y)
    (q : FlagMetric.RayCharts Z) (J : ℝ) (t : ℕ)

/-- Use exactly the given restriction charts and active identification.
The definition needs no arena, thermal sample or price system. -/
abbrev rayReference :=
  jointReference k l M M' d e (.perm E (q.expr J (t * ScaleCap.width)))

/-- The permutation of the ray expression changes no width. Only
the depth and the two ancillary forms enter the common list. -/
theorem uniform_ray_display {n : ℕ} {left right : ResidueForm}
    (hd : q.depth = n) (hl : d.anc.form = left) (hr : e.anc.form = right) (j : Unit) :
    UniformDisplay (rayReference k l M M' d e E q J t)
      ((jointWidths (FlagMetric.RayCharts.form J (t * ScaleCap.width) n) left right j).map
        (k * ·)) := by
  have h := uniform_joint_display k l M M' d e (.perm E (q.expr J (t * ScaleCap.width))) j
  rw [SeedExpr.form, FlagMetric.RayCharts.expr_form, hd, hl, hr] at h
  exact h

end Ray

open HodgeBounds.DiagramBounds HodgeBounds.FourierGates
open Construction BoundaryCosts JointPlan ProductDisks
open SurfaceEnergy.JetCost

local instance uniformRaySky : InterpolationSystem := recovery.sky
local instance uniformRayLaws : OriginalSpaceLaws := OriginalSpaceLaws.holds

variable {k α ε : ℝ} {w : Regime} {c : GateScale k} [c.fuel.Policy]
    [Fact (FlagTests.FlagTemplateLaws c.fuel.C)]
    {I : c.fuel.SynchronizedShift c.fuel.A} {M : ℕ → Reg ℕ} {s : Seeds I M w α}
    {Z : Type} [PeriodBounds.Alphabet Z] [AddCommGroup Z]
    {x z : c.fuel.A Z} (l : Link s x ε) {t : ℕ}
    (q : FlagMetric.RayCharts Z) (hq : q.ray c.fuel.A ScaleCap.l (t * ScaleCap.width) = z)

/-- At the prices of the actual link, recover the prescribed reference
of the physical centre test on the two original mode schedules. -/
theorem rayReference_testAt (n : ℕ) :
    rayReference k (pageLen c.fuel.B n) (M n) (s.M' n) s.d s.d' l.e.toEquiv q s.J t c.fuel.C =
      JointCast.warm (fest I M) (fest I s.M') s.d s.d' n (l.testAt q hq).expr := by
  rw [link_testAt_expr, zero_add]
  exact jointReference_warm (fest I M) (fest I s.M') s.d s.d' n _

end
end SectionConjecture.LogBound.PriceChange
