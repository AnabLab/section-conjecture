import SectionConjecture.LogBound.PeriodFlags.ConstantPanelQuotient
import SectionConjecture.LogBound.SeedEstimates.CentralAtMark
import SectionConjecture.LogBound.SeedEstimates.PlanCharts
import SectionConjecture.LogBound.SeedEstimates.RouteRead
import SectionConjecture.LogBound.SeedEstimates.SpChange

/-!
# The cold image in the adjusted rational coordinates

For #2720, before the integral display. The columns C write the adjusted
basis in the original ordered sum. Push the entire Laurent plan along
the inverse matrix. Its source occurrences do not change. Only after
specialization do we apply the original central restriction and quotient.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree.Ordinary

open OAI.AlgebraicGeometry.ZilberPink Availability FlagGeneration FlagRealization
open OAI.NumberTheory.Transcendence Groups Matrix PeriodBounds MarkedSystems FormalFlags
open FlagInterpolation (push push_mul push_one)
open Transport Function JointPlan.Centres
open scoped LaurentSeries

attribute [local instance] Clarity.holds

variable [Tangent.Current] {K : IntermediateField ℚ ℂ} {P : Desk K → Prop}
    {ok : Inputs P} {D : Subtype P} {I J : Type} [DecidableEq I] [Fintype I]
    [DecidableEq J] [Fintype J] {X : Panel 2 D.1 I} {F : ModuleFlag K I} {s : LivePlan ok D}

/-- The same rational isomorphism in both realizations on the original desk. -/
structure ColdCoordinates (p : CentralPlan ok D X F s) (C : Matrix s.root.n J ℚ) where
  target : Panel 2 D.1 J
  q : p.source.Map target
  left : q.β * C = 1
  right : C * q.β = 1
  constant : q.dR = q.β.map (algebraMap ℚ D.1.A)

/-- Quotient by the zero subobject in the prescribed rational coordinates. -/
theorem CentralPlan.cold_coordinates (p : CentralPlan ok D X F s) (C : Matrix s.root.n J ℚ)
    (hC : Bijective C.mulVec) : Nonempty (ColdCoordinates p C) := by
  obtain ⟨B, hBC, hCB⟩ := exists_mat_inverse hC
  have ker : B.mulVecLin.ker = (0 : p.source.Map p.source).β.mulVecLin.range := by
    rw [Panel.Map.zero_β, Matrix.mulVecLin_zero, LinearMap.range_zero]
    exact LinearMap.ker_eq_bot.mpr (minj_of_leftInverse hCB)
  obtain ⟨Y, q, hb, hd, _⟩ := PeriodFlags.constant_panel_quotient
    (0 : p.source.Map p.source) (by simp) B (msurj_of_rightInverse hBC) ker
  exact ⟨⟨Y, q, by rw [hb, hBC], by rw [hb, hCB], by rw [hb, hd]⟩⟩

namespace ColdCoordinates

variable {p : CentralPlan ok D X F s} {C : Matrix s.root.n J ℚ} (c : ColdCoordinates p C)

/-- Use the chosen map in both realizations. -/
def arrow : Arrow D.1.A s.root.n (FI.of J) := ⟨c.q.dR, c.q.β⟩

/-- The rational and de Rham changes commute with every shot. -/
theorem agrees : c.arrow.agrees (fun z : EmbeddingReturn D.1 => D.1.eval z.y)
    s.root.shot (fun z => z.shot c.target) := by
  rw [funext p.shot]
  exact Arrow.OverAgrees (i := s.root.n) (j := FI.of J)
    (U := .plain p.source) (V := .plain c.target)
    (φ := fun z : EmbeddingReturn D.1 => D.1.eval z.y) c.arrow (RingHom.id _) id
    (plain_map c.q) (fun _ => rfl)

/-- The added arrow is an image arrow. -/
theorem onto : Surjective c.q.β.mulVec := msurj_of_rightInverse c.left

/-- The weight in the new coordinates is the pullback by the columns. -/
theorem weight : s.root.weight.map c.q.β = s.root.weight.comap C := by
  ext k y
  rw [ModuleFlag.mem_map, ModuleFlag.mem_comap]
  constructor
  · rintro ⟨x, hx, rfl⟩
    rwa [mulVec_mulVec, c.right, one_mulVec]
  · intro hy
    exact ⟨_, hy, by rw [mulVec_mulVec, c.left, one_mulVec]⟩

/-- One image vertex above the whole sum. -/
def plan : Plan (fun z : EmbeddingReturn D.1 => D.1.eval z.y) (FI.of J)
    (fun z => z.shot c.target) (fun L _ ψ => (s.root.flag L ψ).map (castL (c.q.dR.map ψ))) :=
  s.plan.map c.arrow c.agrees c.onto

/-- The image vertex is strict for this inherited weight filtration. -/
theorem strict : c.plan.Strict (s.root.weight.comap C) := by
  have hw := root_weight s.strict
  rw [funext p.shot] at hw
  obtain ⟨_, h⟩ := Arrow.StrictEpi (i := s.root.n) (j := FI.of J)
    (U := .plain p.source) (V := .plain c.target)
    c.arrow D.1.val id s.root.weight (plain_map c.q) ((c.q.dR_surj D.1.val).mp c.onto) hw
  rw [← c.weight]
  exact ⟨h, _, s.strict, rfl⟩

/-- The new cut has one block. The entire old tree is its child. -/
def live : LivePlan ok D :=
  LivePlan.leaf c.target c.plan (s.root.weight.comap C) c.strict s.allowed

/-- The list of input occurrences does not change. -/
theorem inputs : c.live.plan.inputs = s.plan.inputs := rfl

/-- Exactly one cold step is appended to the original recipe. -/
theorem recipe : c.live.plan.tree.recipe = .cold s.plan.tree.recipe (FI.of J) := rfl

/-- The original charts and curves can be used without any new choice. -/
theorem read (l : s.plan.Charts) (u : s.plan.Curves) (z : EmbeddingReturn D.1) (t : ℂ) :
    c.live.plan.read l u z t = push (c.q.β.map (algebraMap ℚ ℂ)) (s.plan.read l u z t) := rfl

/-- The constant change commutes with specialization of the Laurent flag. -/
theorem sp {L : Type} [Field L] (ψ : D.1.A →+* L) :
    (c.live.root.flag L ψ).sp = push (c.q.dR.map ψ) (s.root.flag L ψ).sp :=
  NodeFrame.sp_change (c.q.dR.map ψ) ⟨(c.q.dR_inj ψ).mp (minj_of_leftInverse c.right),
    (c.q.dR_surj ψ).mp c.onto⟩ (s.root.flag L ψ)

/-- Read the active flag after the same Betti change. -/
theorem active (z : EmbeddingReturn D.1) :
    push (c.live.root.shot z).P.val (c.live.root.flag ℂ (D.1.eval z.y)).sp =
      push (c.q.β.map (algebraMap ℚ ℂ))
        (push (s.root.shot z).P.val (s.root.flag ℂ (D.1.eval z.y)).sp) := by
  rw [c.sp]
  let V := (s.root.flag ℂ (D.1.eval z.y)).sp
  exact (push_mul (z.shot c.target).P.val (c.q.dR.map (D.1.eval z.y)) V).symm.trans
    ((congrArg (fun M : Matrix J s.root.n ℂ => push M V) (c.agrees z).P).trans
      (push_mul (c.q.β.map (algebraMap ℚ ℂ)) (s.root.shot z).P.val V))

/-- The dormant flag uses that very Betti change. -/
theorem dormant (z : EmbeddingReturn D.1) :
    quiescent (c.live.root.shot z).H =
      push (c.q.β.map (algebraMap ℚ ℂ)) (quiescent (s.root.shot z).H) := by
  rw [PointComparison.H, PointComparison.H, quiescent_mu, quiescent_mu, p.shot z]
  symm
  exact funext fun j =>
    (c.q.morph z.y).triple.strictF_surj (p.source.fiber z.y).opposed
      (c.target.fiber z.y).opposed ((surjective_mulVec_map_iff ..).mpr c.onto) j

/-- Transport in the new panel acts on the original graph via the same
rational columns as the two complex tapes. -/
theorem route (v w : D.1.Mark) (r : D.1.Route (D.1.loc v) (D.1.loc w))
    (x : J → ℚ_[2]) (y : I → ℚ_[2]) :
    p.read.Reads (C.map (algebraMap ℚ ℚ_[2]) *ᵥ ((c.target.tr v w r).val *ᵥ x))
        ((X.tr v w r).val *ᵥ y) ↔
      p.read.Reads (C.map (algebraMap ℚ ℚ_[2]) *ᵥ x) y := by
  let φ := algebraMap ℚ ℚ_[2]
  have eq : C.map φ * c.q.β.map φ = 1 := by
    rw [← Matrix.map_mul, c.right, Matrix.map_one _ (map_zero _) (map_one _)]
  have onto : Surjective (c.q.β.map φ).mulVec := (surjective_mulVec_map_iff ..).mpr c.onto
  have sq : C.map φ * (c.target.tr v w r).val = (p.source.tr v w r).val * C.map φ := by
    apply Groups.mat_cancel_right onto
    rw [Matrix.mul_assoc, c.q.ar, ← Matrix.mul_assoc, eq, Matrix.one_mul,
      Matrix.mul_assoc, eq, Matrix.mul_one]
  rw [mulVec_mulVec, sq, ← mulVec_mulVec]
  exact p.route v w r _ _

private theorem undo (g : GL J ℂ) (E : ModuleFlag ℂ J) (V : ModuleFlag ℂ s.root.n)
    (e : E = push g.val (push (c.q.β.map (algebraMap ℚ ℂ)) V)) :
    push (C.map (algebraMap ℚ ℂ)) (push (g⁻¹).val E) = V := by
  rw [e, ← push_mul (g⁻¹).val g.val, Units.inv_mul, push_one, ← push_mul,
    ← Matrix.map_mul, c.right, Matrix.map_one _ (map_zero _) (map_one _), push_one]

/-- Undo the display and the rational change in that order. Both flags
then use the same central readout in the original ordered sum. -/
theorem at_window {ι : Type} [Finite ι]
    (π : MvPolynomial ι ℚ →+* D.1.A) (onto : Surjective π)
    (w : (c.live.table π onto).Window c.live.plan) (src : w.SourceGoal)
    {U V O : FI} {u t r : ℕ} (z : EmbeddingReturn D.1)
    (M : WireSide.Matrices (FI.of J) U V O u t r)
    (hm : w.Source z M) (b : WireSide.RawBlocks M) :
    p.read.Carries (push (C.map (algebraMap ℚ ℂ)) (push (w.b⁻¹).val b.activeMoving))
      (push (X.P z.y).val (p.evaluate (D.1.eval z.y))) ∧
    p.read.Carries (push (C.map (algebraMap ℚ ℂ)) (push (w.b⁻¹).val b.dormantMoving))
      (quiescent (z.shot X).H) := by
  obtain ⟨_, _, a, d, _⟩ := (src (c.live.exhibits π onto)).2.2 z M hm b
  have ha := c.undo w.b b.activeMoving _
    ((a.trans (push_mul _ _ _)).trans (congrArg (push w.b.val) (c.active z)))
  have hd := c.undo w.b b.dormantMoving _ (d.trans (congrArg (push w.b.val) (c.dormant z)))
  have fin : p.read.Carries (quiescent (s.root.shot z).H) (quiescent (z.shot X).H) := by
    rw [PointComparison.H, PointComparison.H, quiescent_mu, quiescent_mu]
    exact p.dormant z
  exact ⟨(congrArg (fun V => p.read.Carries V
    (push (X.P z.y).val (p.evaluate (D.1.eval z.y)))) ha).mpr (p.active z),
    (congrArg (fun V => p.read.Carries V (quiescent (z.shot X).H)) hd).mpr fin⟩

end ColdCoordinates
end SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree.Ordinary
