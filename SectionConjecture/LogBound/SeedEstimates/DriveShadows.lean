import SectionConjecture.LogBound.SeedEstimates.DriveLoops
import SectionConjecture.LogBound.SeedEstimates.PairedFamily

/-!
# Simultaneous projection of the driving loops

Trmark 155–174. Use the product of all the pointed targets in the
motion of a punctured fibre. One vertical loop then gives the required
based homotopy on every projected occurrence, also on repeated factors.
-/

set_option autoImplicit false
noncomputable section
open scoped unitInterval

namespace SectionConjecture.LogBound.SeedEstimates.RootedSweep

open OAI.AlgebraicGeometry.ZilberPink Transport
open OAI.NumberTheory.Transcendence PeriodBounds HodgeBounds MarkedSystems
open SectionConjecture.LogBound.LegendreBlock
open MarkedCharts.HallFrames GeneratingLine GeneratingLine.OrderedLoops Polynomial

/-- Affine coordinates indexed by occurrence and then by chart coordinate. -/
abbrev TupleIndex (O : VariationTuple) := Σ j : O.J, Option (O.t j).ι

/-- Coordinates of the marked auxiliary point. -/
def tupleCenter (O : VariationTuple) : TupleIndex O → ℂ :=
  fun a => (O.B a.1).z (O.cp a.1) a.2

variable {O : VariationTuple} {L : Type} {δ : ℝ} {F : Type} [Field F] [Algebra F ℂ]
    {c v : TupleIndex O → F} {K : Set (TupleIndex O → ℂ)}
    (hc : algebraMap F ℂ ∘ c = tupleCenter O) (γ : L → TuplePaths O O.cp O.cp)

/-- The single affine loop to prescribe for each column. -/
def tupleLoops (i : L) : Path (algebraMap F ℂ ∘ c) (algebraMap F ℂ ∘ c) where
  toFun t a := (O.B a.1).open.coord (γ i a.1 t) a.2
  continuous_toFun := continuous_pi fun a =>
    (continuous_apply a.2).comp ((O.B a.1).open.continuous_coord.comp (γ i a.1).continuous)
  source' := by
    rw [hc]
    funext a
    rw [(γ i a.1).source]
    rfl
  target' := by
    rw [hc]
    funext a
    rw [(γ i a.1).target]
    rfl

/-- The approximation is simultaneous in the columns, the occurrences
and the compact set of horizontal inputs. -/
theorem prescribe_tuple [Finite L] (dense : DenseRange (algebraMap F ℂ))
    (v : TupleIndex O → F) (hK : IsCompact K) :
    ∃ (δ : ℝ) (Q : Formula c v), 0 < δ ∧
      (∀ j, ClearLoops (O.B j) (fun i => γ i j) δ) ∧ Shadows Q K (tupleLoops hc γ) δ := by
  obtain ⟨δ, pos, clear⟩ := tuple_clearance γ
  obtain ⟨Q, shadow⟩ := exists_formula dense c v K hK (tupleLoops hc γ) δ pos
  exact ⟨δ, Q, pos, clear, shadow⟩

variable {Q : Formula c v}

/-- Read the shadow in each original open. The same parameter loop
works for every horizontal input and every factor. -/
theorem tuple_shadow_paths (clear : ∀ j, ClearLoops (O.B j) (fun i => γ i j) δ)
    (shadow : Shadows Q K (tupleLoops hc γ) δ) (i : L) :
    ∃ w : Path (1 : ℂ) 1, (∀ t, 1 ≤ ‖w t‖ ∧ aeval (w t) Q.D ≠ 0) ∧
      ∀ b ∈ K, ∃ p : TuplePaths O O.cp O.cp,
        (∀ j t, (O.B j).open.coord (p j t) = Q.atPoint b (w t) ∘ Sigma.mk j) ∧
        ∀ j, (p j).Homotopic (γ i j) := by
  obtain ⟨w, u, h₀, h₁, h⟩ := shadow i
  refine ⟨w, fun t => ⟨(h t).1, (h t).2.1⟩, ?_⟩
  intro b hb
  let z (j : O.J) (t : I) := Q.atPoint b (w t) ∘ (Sigma.mk j : _ → TupleIndex O)
  have near (j : O.J) (t : I) :
      ‖z j t - (O.B j).open.coord (γ i j (u t))‖ < δ := by
    let Δ := Q.atPoint b (w t) - tupleLoops hc γ i (u t)
    exact lt_of_le_of_lt (pi_norm_comp_le Δ (Sigma.mk j)) ((h t).2.2 b hb)
  have good (j : O.J) (t : I) : z j t ∈ (O.B j).open.good := by
    apply clear j i (u t)
    rw [Metric.mem_ball, dist_eq_norm]
    exact near j t
  have endpt (j : O.J) (t : I) (ht : w t = 1) :
      (O.B j).open.point _ (good j t) = (O.U j).loc (O.cp j) := by
    apply (O.B j).open.injective_coord
    rw [Plain.coord_point]
    unfold z
    rw [ht, Q.atPoint_one, hc]
    rfl
  let p : TuplePaths O O.cp O.cp := fun j =>
    { toFun := fun t => (O.B j).open.point _ (good j t)
      continuous_toFun := by
        apply (O.B j).open.continuous_of_coord
        simp_rw [Plain.coord_point]
        refine continuous_pi fun a => continuous_iff_continuousAt.mpr fun t => ?_
        exact (Q.analytic_coord b ⟨j,a⟩ (h t).2.1).continuousAt.comp w.continuous.continuousAt
      source' := endpt j 0 w.source
      target' := endpt j 1 w.target }
  have read (j : O.J) (t : I) : (O.B j).open.coord (p j t) = z j t :=
    (O.B j).open.coord_point _ (good j t)
  refine ⟨p, read, fun j => close_loop (O.B j) _ _ u h₀ h₁ (clear j i) ?_⟩
  intro t
  rw [read]
  exact near j t

/-- Based homotopy of all the projections preserves the integral action. -/
theorem tupleBetti_homotopic {n : Type} [Fintype n] [DecidableEq n]
    (V : TensorPresentation O n) {x y : O.Mark} {p q : TuplePaths O x y}
    (h : ∀ j, (p j).Homotopic (q j)) : tupleBetti V p = tupleBetti V q := by
  apply TensorPresentation.inj_integer ℤ_[2]
  have eq : p.route = q.route :=
    funext fun j => congrArg (O.U j).sail (Path.Homotopic.Quotient.eq.mpr (h j))
  rw [← tr_tuplePaths, ← tr_tuplePaths, eq]

variable {J : Hall} {C : Cage J} {T : Type} [TopologicalSpace T] {P : MarkedLines T}
    {π : T → J.Pt} (p : Placement C P (fun t => (π t).toRingHom))
    (b : TupleIndex O → J.A) (f : ∀ j, Pass C.W (O.U j))

set_option maxHeartbeats 400000 in
/-- Carry the prescribed loops from the reference fibre to any landing.
Projection after transport is homotopic to the original loop as a based path. -/
theorem tuple_loops_on_chart (aux : C.aux = 1)
    (coords : ∀ s : C.W.Pt, ∀ j,
      (O.B j).open.coord ((f j).pt s) = Q.atPoint (C.baseHom.pt s ∘ b) (s C.w) ∘ Sigma.mk j)
    (clear : ∀ j, ClearLoops (O.B j) (fun i => γ i j) δ)
    (shadow : Shadows Q K (tupleLoops hc γ) δ) (r : J.Pt) (hr : (r ∘ b) ∈ K)
    (inside : ∀ w : ℂ, w ≠ 0 → aeval w Q.D ≠ 0 →
      (∀ j, Q.atPoint (r ∘ b) w ∘ Sigma.mk j ∈ (O.B j).open.good) →
      ∀ i ∈ C.holes, w ≠ r i)
    (x : P.Y) (hx : x ∈ P.landing) :
    ∃ ef : ∀ j, (f j).pt (C.W.loc ((placed p).mark x)) = (O.U j).loc (O.cp j),
      ∀ i, ∃ q : Path (P.loc x) (P.loc x), Marking.Vertical x q ∧
        ∀ j, (((placed p).path q).map (f j).pt.continuous).Homotopic
          ((γ i j).cast (ef j) (ef j)) := by
  have hx1 : P.z x = 1 := by
    change P.z x = P.aux (P.base x) at hx
    rw [hx, ← p.aux, aux, map_one]
  have one : C.W.loc ((placed p).mark x) C.w = 1 := (p.val _).trans hx1
  have ef (j : O.J) : (f j).pt (C.W.loc ((placed p).mark x)) = (O.U j).loc (O.cp j) := by
    apply (O.B j).open.injective_coord
    rw [coords, one, Q.atPoint_one, hc]
    rfl
  refine ⟨ef, fun i => ?_⟩
  obtain ⟨w, ok, shadows⟩ := tuple_shadow_paths hc γ clear shadow i
  obtain ⟨s, read, hom⟩ := shadows _ hr
  have hw (t : I) (a) : w t ≠ holes C r a := by
    have nz : w t ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le zero_lt_one (ok t).1)
    refine inside _ nz (ok t).2 (fun j => ?_) a.val a.property
    rw [← read]
    exact (O.B j).open.good_coord _
  let o : ∀ j, (O.U j).Pt := fun j => (O.U j).loc (O.cp j)
  let A : C(↥(HoleMotion.Region (holes C)), ∀ j, (O.U j).Pt) :=
    ⟨fun z j => (f j).pt (back C z),
      continuous_pi fun j => (f j).pt.continuous.comp (back C).continuous⟩
  have value (y : J.Pt) (z : ℂ) (h : (y,z) ∈ HoleMotion.Region (holes C)) (j : O.J) :
      (O.B j).open.coord (A ⟨(y,z),h⟩ j) = Q.atPoint (y ∘ b) z ∘ Sigma.mk j := by
    have avoid : ∀ a ∈ C.holes, z ≠ y a := fun a ha => h ⟨a, ha⟩
    change (O.B j).open.coord ((f j).pt (C.pt y z avoid)) = _
    rw [coords, C.ptBase, C.ptW]
  have base : ∀ y, ∀ h, A ⟨(y,1),h⟩ = o := by
    intro y h
    funext j
    apply (O.B j).open.injective_coord
    rw [value, Q.atPoint_one, hc]
    rfl
  obtain ⟨v, hv, move⟩ := OrderedLoops.transport C aux o r (π (P.base x)) w hw
  obtain ⟨q, hq, qv⟩ := vertical_loop x hx1 v (fun t => (p.mem _ _).mpr (hv t))
  refine ⟨q, hq, fun j => ?_⟩
  let proj : C((∀ j, (O.U j).Pt), (O.U j).Pt) := ⟨fun z => z j, continuous_apply j⟩
  have hmove := (move A base).map proj
  have first : (HoleMotion.read (holes C) A base r w hw).map proj.continuous = s j := by
    apply Path.ext
    funext t
    apply (O.B j).open.injective_coord
    exact (value _ _ (hw t) j).trans (read j t).symm
  have last : ((placed p).path q).map (f j).pt.continuous =
      ((HoleMotion.read (holes C) A base (π (P.base x)) v hv).map proj.continuous).cast
        (ef j) (ef j) := by
    apply Path.ext
    funext t
    have ht : (π (q t).val.1, (q t).val.2) ∈ HoleMotion.Region (holes C) :=
      (p.mem _ _).mp (q t).property
    have e : (⟨(π (q t).val.1, (q t).val.2), ht⟩ : ↥(HoleMotion.Region (holes C))) =
        ⟨(π (P.base x), v t), hv t⟩ :=
      Subtype.ext (Prod.ext (congrArg π (hq t)) (qv t))
    change A ⟨(π (q t).val.1, (q t).val.2), ht⟩ j = A ⟨(π (P.base x), v t), hv t⟩ j
    rw [e]
  rw [first] at hmove
  rw [last]
  exact (hmove.symm.trans (hom j)).pathCast _ _

end SectionConjecture.LogBound.SeedEstimates.RootedSweep
