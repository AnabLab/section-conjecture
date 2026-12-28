import OAI.AlgebraicGeometry.ZilberPink.Transport.TensorVariation.TupleVariation
import SectionConjecture.LogBound.SeedEstimates.ProjectedLoops

/-!
# The loops of a centered tensor presentation

Trmark 155–174. Realize the drives of all columns at the auxiliary
point. Lift paths separately for each occurrence of a factor, then
compare the marked endpoint with the prescribed target mark.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.SeedEstimates.RootedSweep

open OAI.AlgebraicGeometry.ZilberPink Tangent Transport
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems Matrix Filter
open scoped unitInterval Topology

/-- Complex paths in the underlying opens, with specified endpoint markings. -/
abbrev TuplePaths (O : VariationTuple) (x y : O.Mark) :=
  ∀ j, Path ((O.U j).loc (x j)) ((O.U j).loc (y j))

variable {O : VariationTuple} {x y : O.Mark}
    {n : Type} [Fintype n] [DecidableEq n] {d : ℕ} {g : GL n ℤ}

/-- The étale routes induced by all the paths. -/
def TuplePaths.route (p : TuplePaths O x y) : O.Route x y :=
  fun j => (O.U j).sail (.mk (p j))

/-- Endpoint of the lift from the source mark. -/
def TuplePaths.finish (p : TuplePaths O x y) : O.Mark :=
  fun j => ((O.U j).covering.monodromy (.mk (p j)) ⟨x j, rfl⟩).val

/-- The lift ends over the prescribed point. -/
theorem TuplePaths.back (p : TuplePaths O x y) : O.Same p.finish y :=
  fun j => congrArg Sol.toRingHom
    ((O.U j).covering.monodromy (.mk (p j)) ⟨x j, rfl⟩).property

variable (V : TensorPresentation O n)

/-- Integral Betti action in the given markings. -/
def tupleBetti (p : TuplePaths O x y) : GL n ℤ := V.shift p.back

private theorem sail_end (U : Hall) {a b c : U.Pt}
    (p : Path.Homotopic.Quotient a c) (h : b = c) :
    U.sail p = (U.sail (p.cast rfl h)).trans
      (via (.id ℂ) (x := b.toRingHom) (y := c.toRingHom) (congrArg Sol.toRingHom h)) := by
  subst b
  rw [Path.Homotopic.Quotient.cast_rfl_rfl, via_id]
  exact (Site.FPath.trans_refl (U.sail p)).symm

/-- The same action computed directly from the complex paths. -/
theorem tr_tuplePaths (p : TuplePaths O x y) :
    V.tr p.route = VariationTuple.integer ℤ_[2] (tupleBetti V p) := by
  let q (j : O.J) : Path.Homotopic.Quotient (x j) (p.finish j) :=
    (O.U j).covering.liftPathQuotient (.mk (p j)) ⟨x j, rfl⟩
  let r : O.Route x p.finish := fun j => (O.U j).sail ((q j).map (O.U j).loc)
  have e : p.route = r.then p.back.route := by
    funext j
    have h : (O.U j).loc (p.finish j) = (O.U j).loc (y j) :=
      ((O.U j).covering.monodromy (.mk (p j)) ⟨x j, rfl⟩).property
    have m : (q j).map (O.U j).loc = (Path.Homotopic.Quotient.mk (p j)).cast rfl h :=
      (O.U j).covering.map_liftPathQuotient (.mk (p j)) ⟨x j, rfl⟩
    dsimp only [TuplePaths.route, VariationTuple.Route.then, r]
    rw [m]
    exact sail_end _ _ h
  rw [e, V.tr_then, V.tr_sail r (fun j => ⟨q j, rfl⟩), V.tr_shift, mul_one]
  rfl

private theorem constant_path (U : Hall) {a b : U.Pt} (h : a = b) :
    U.sail (.mk ((Path.refl a).cast rfl h.symm)) =
      via (.id ℂ) (x := a.toRingHom) (y := b.toRingHom) (congrArg Sol.toRingHom h) := by
  subst b
  rw [via_id]
  exact U.sail_refl

private theorem step_path (h : O.Step x y) (j : O.J) :
    Nonempty (Path (x j) (y j)) := by
  obtain ⟨f, hf, h₀, h₁, -⟩ := h j
  refine ⟨{ toFun := fun t => f (t : ℝ)
            continuous_toFun := hf.comp_continuous
              (Complex.continuous_ofReal.comp continuous_subtype_val) ?_
            source' := by simpa using h₀
            target' := by simpa using h₁ }⟩
  intro t
  rw [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_of_nonneg t.prop.1]
  exact t.prop.2.trans_lt (by norm_num)

private theorem travel_paths (h : V.Travel x y d g) :
    ∃ p : TuplePaths O x y, V.tr p.route = VariationTuple.integer ℤ_[2] g := by
  induction h with
  | @step x y _ _ _ h =>
    let q (j) := Classical.choice (step_path h j)
    refine ⟨fun j => (q j).map (O.U j).loc.continuous, ?_⟩
    rw [map_one]
    exact V.tr_sail _ fun j => ⟨.mk (q j), rfl⟩
  | @shift x y _ e _ _ =>
    have eq (j) : (O.U j).loc (x j) = (O.U j).loc (y j) :=
      Sol.ext (RingHom.congr_fun (e j))
    let p : TuplePaths O x y := fun j => (Path.refl _).cast rfl (eq j).symm
    have ep : p.route = e.route := funext fun j => constant_path _ (eq j)
    exact ⟨p, by rw [ep, V.tr_shift]⟩
  | @trans x y z _ _ _ _ _ _ hp hq =>
    obtain ⟨p, hp⟩ := hp
    obtain ⟨q, hq⟩ := hq
    let r : TuplePaths O x z := fun j => (p j).trans (q j)
    have e : r.route = p.route.then q.route :=
      funext fun j => (O.U j).sail_trans (.mk (p j)) (.mk (q j))
    exact ⟨r, by rw [e, V.tr_then, hp, hq, map_mul]⟩

/-- Every drive is realized by a tuple of genuine based loops. -/
theorem drive_loops (h : V.Drive d g) :
    ∃ p : TuplePaths O O.cp O.cp, tupleBetti V p = g := by
  obtain ⟨_, _, t⟩ := h
  obtain ⟨p, hp⟩ := travel_paths V t
  exact ⟨p, TensorPresentation.inj_integer ℤ_[2] ((tr_tuplePaths V p).symm.trans hp)⟩

/-- A single clearance works for all factors and all the given loops. -/
theorem tuple_clearance {J : Type} [Finite J] (γ : J → TuplePaths O O.cp O.cp) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ j, GeneratingLine.ClearLoops (O.B j) (fun i => γ i j) δ := by
  have h : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ j,
      GeneratingLine.ClearLoops (O.B j) (fun i => γ i j) δ := by
    refine eventually_all.mpr fun j => ?_
    let B := O.B j
    let K := ⋃ i, Set.range (fun t => B.open.coord (γ i j t))
    have hK : IsCompact K := isCompact_iUnion fun i =>
      isCompact_range (B.open.continuous_coord.comp (γ i j).continuous)
    have hU : K ⊆ B.open.good := by
      intro x hx
      obtain ⟨i, t, rfl⟩ := Set.mem_iUnion.mp hx
      exact B.open.good_coord _
    obtain ⟨r, hr, hD⟩ := hK.exists_thickening_subset_open B.open.isOpen_good hU
    filter_upwards [(eventually_lt_nhds hr).filter_mono nhdsWithin_le_nhds] with δ hd i t x hx
    apply hD
    exact Metric.mem_thickening_iff.mpr
      ⟨_, Set.mem_iUnion.mpr ⟨i, t, rfl⟩, Metric.ball_subset_ball hd.le hx⟩
  exact ((show ∀ᶠ δ in 𝓝[>] (0 : ℝ), 0 < δ from self_mem_nhdsWithin).and h).exists

/-- All the columns of a centered variation, using one prescribed list
of loops and a common positive tolerance for the generating line. -/
theorem centered_loops (ready : V.CenteredVariation d) :
    ∃ (M : Matrix n n ℤ) (v : n → n → ℤ) (γ : n → TuplePaths O O.cp O.cp) (δ : ℝ),
      0 < δ ∧ M.det ≠ 0 ∧ (∀ i j, (M i j).natAbs ≤ d) ∧
      (∀ i, V.InvariantVector (v i) ∧ V.Drive d (tupleBetti V (γ i)) ∧
        M.col i = (tupleBetti V (γ i)).val *ᵥ v i) ∧
      ∀ j, GeneratingLine.ClearLoops (O.B j) (fun i => γ i j) δ := by
  obtain ⟨M, det, bound, columns⟩ := ready.matrix
  have realize (i) : ∃ (v : n → ℤ) (p : TuplePaths O O.cp O.cp),
      V.InvariantVector v ∧ V.Drive d (tupleBetti V p) ∧ M.col i = (tupleBetti V p).val *ᵥ v := by
    obtain ⟨v, g, hv, hg, h⟩ := columns i
    obtain ⟨p, rfl⟩ := drive_loops V hg
    exact ⟨v, p, hv, hg, h⟩
  choose v γ h using realize
  obtain ⟨δ, pos, clear⟩ := tuple_clearance γ
  exact ⟨M, v, γ, δ, pos, det, bound, h, clear⟩

end SectionConjecture.LogBound.SeedEstimates.RootedSweep
