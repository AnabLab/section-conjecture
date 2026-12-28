import SectionConjecture.LogBound.SeedEstimates.RootedSweep

/-!
# Rays on the rooted comparison disk

Trmark 187–218 and [M] 6265–6293. Keep the original tangential
base and the logarithm including its integral turn. The correction
to this logarithm is the principal log of a unit near one. Compare
OAI Transport/BoundaryRays and Transport/Continuation/Paths.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.SeedEstimates.RootedSweep

open OAI.AlgebraicGeometry.ZilberPink Tangent Transport
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems Grid
open Transport.PeriodCalibration Transport.Transit Matrix
open scoped unitInterval Real

variable {O : VariationTuple} {φ : Move} {s τ : ℂ}
    {f : O.RayLift φ s τ} {H : Correction O} {r : ℝ}

namespace Clear

variable (h : Clear f H r) {z : ℂ}

def ray (hz : ‖z‖ ≤ r) (j : O.J) : Ray (O.B j).A where
  point u := ((O.B j).point _ (h.good z hz j u)).toRingHom
  z := logCoord H τ z j

theorem ray_X (hz : ‖z‖ ≤ r) (j : O.J) (u : I) (a) :
    (h.ray hz j).point u ((O.B j).X a) = point f H z j u a :=
  congrFun ((O.B j).coord_point _ (h.good z hz j u)) a

theorem vertical (hz : ‖z‖ ≤ r) (j : O.J) (u : I) :
    (h.ray hz j).point u (O.B j).edge.t =
      (u : ℝ) * Puiseux.q τ * (1 + (u : ℝ) * z * H j u none) := by
  rw [show (O.B j).edge.t = (O.B j).X none from rfl, h.ray_X]
  simp only [point, Pi.add_apply, splice, Pi.smul_apply, smul_eq_mul]
  ring

include h in
theorem slit (hz : ‖z‖ ≤ r) (j : O.J) (u : I) :
    1 + (u : ℝ) * z * H j u none ∈ Complex.slitPlane :=
  Complex.mem_slitPlane_of_norm_lt_one ((h.small z hz j u).trans (by norm_num))

include h in
theorem tip_good (hz : ‖z‖ ≤ r) (j : O.J) : point f H z j 1 ∈ (O.B j).open.good := by
  refine ((O.B j).good_open _).mpr ⟨h.good _ hz _ _, ?_⟩
  rw [← h.ray_X hz, show (O.B j).X none = (O.B j).edge.t from rfl, h.vertical]
  exact mul_ne_zero (by simp [Puiseux.q]) (Complex.slitPlane_ne_zero (h.slit hz j _))

variable {S : Type} [TopologicalSpace S] {v : S → ℂ} {u : S → I}

include h in
theorem cont_point (cv : Continuous v) (cu : Continuous u) (j : O.J) :
    Continuous fun a => point f H (v a) j (u a) := by
  have c := (h.cont j).comp cu
  exact (continuous_splice (((O.a j).line_cont φ s).comp cu)
    ((Complex.continuous_ofReal.comp cu.subtype_val).mul continuous_const)).add
    ((((Complex.continuous_ofReal.comp cu.subtype_val).pow 2).mul
      continuous_const).mul cv |>.smul c)

theorem cont_ray (hv : ∀ a, ‖v a‖ ≤ r) (cv : Continuous v) (cu : Continuous u) (j : O.J) :
    Continuous fun a => (h.ray (hv a) j).point (u a) := by
  refine (forget (O.B j).H).continuous.comp
    (show Continuous (fun a => (O.B j).point _ (h.good _ (hv a) j (u a))) from ?_)
  apply (O.B j).continuous_of_coord
  simp_rw [Plain.coord_point]
  exact h.cont_point cv cu j

theorem cont_log (hv : ∀ a, ‖v a‖ ≤ r) (cv : Continuous v) (cu : Continuous u) (j : O.J) :
    ContinuousOn (fun a => (h.ray (hv a) j).z (u a))
      {a | (h.ray (hv a) j).point (u a) (O.B j).edge.t ≠ 0} := by
  have aux : Continuous fun a => 1 + (u a : ℝ) * v a * H j (u a) none :=
    continuous_const.add (((Complex.continuous_ofReal.comp cu.subtype_val).mul cv).mul
      ((continuous_apply none).comp ((h.cont j).comp cu)))
  refine ContinuousOn.add (continuousOn_const.add ((Complex.continuous_ofReal.comp_continuousOn
    (cu.subtype_val.continuousOn.log ?_)).div_const _))
    ((aux.clog (fun a => h.slit (hv a) j (u a))).div_const _).continuousOn
  intro a ha e
  apply ha
  rw [h.vertical, e, Complex.ofReal_zero, zero_mul, zero_mul]

theorem family (hv : ∀ a, ‖v a‖ ≤ r) (cv : Continuous v) (j : O.J) :
    (O.B j).edge.Family (fun a => h.ray (hv a) j) :=
  ⟨h.cont_ray (fun a : S × I => hv a.1) (cv.comp continuous_fst) continuous_snd j,
   h.cont_log (fun a : S × I => hv a.1) (cv.comp continuous_fst) continuous_snd j⟩

theorem runs (hz : ‖z‖ ≤ r) (j : O.J) (y : (O.U j).Mark)
    (hy : (O.B j).open.coord ((O.U j).loc y) = point f H z j 1) :
    (O.B j).edge.Runs (h.ray hz j) (f j).x.toRingHom ((O.U j).loc y).toRingHom where
  start := by
    have eq : (O.B j).point _ (h.good _ hz j 0) =
        (O.B j).point _ ((f j).clear 0) := by
      apply (O.B j).injective_coord
      rw [Plain.coord_point, Plain.coord_point]
      simp [point]
    exact (congrArg (forget (O.B j).H) eq).trans (f j).runs.start
  finish := by
    have eq : (O.B j).point _ (h.good _ hz j 1) = (O.B j).loc.pt ((O.U j).loc y) := by
      apply (O.B j).injective_coord
      rw [Plain.coord_point, BoundaryPair.coord_loc, hy]
    exact congrArg (forget (O.B j).H) eq
  cont := h.cont_ray (fun _ => hz) continuous_const continuous_id j
  arg := h.cont_log (fun _ => hz) continuous_const continuous_id j
  exp u hu := by
    rw [h.vertical] at hu ⊢
    have pos : 0 < (u : ℝ) := lt_of_le_of_ne u.prop.1
      (Ne.symm (fun e => hu (by simp [e])))
    have ne : (2 * π * Complex.I : ℂ) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (by norm_num) (by exact_mod_cast Real.pi_ne_zero))
        Complex.I_ne_zero
    change Puiseux.q (logCoord H τ z j u) = _
    have lg (x : ℂ) (hx : x ≠ 0) : Puiseux.q (Complex.log x / (2 * π * Complex.I)) = x := by
      rw [Puiseux.q, mul_div_cancel₀ _ ne, Complex.exp_log hx]
    rw [logCoord, Puiseux.q_add, q_rayLog τ u pos,
      lg _ (Complex.slitPlane_ne_zero (h.slit hz j _))]

theorem start_ray (hr : ‖(0 : ℂ)‖ ≤ r) (j : O.J) :
    h.ray hr j = (f j).ray := by
  apply Ray.ext
  · funext u
    have eq : (O.B j).point _ (h.good _ hr j u) = (O.B j).point _ ((f j).clear u) := by
      apply (O.B j).injective_coord
      simp [point]
    exact congrArg (forget (O.B j).H) eq
  · funext u
    change logCoord H τ 0 j u = rayLog τ u
    simp [logCoord]

def endpoint (hz : ‖z‖ ≤ r) (x : O.Mark)
    (e : ∀ j, (O.B j).open.coord ((O.U j).loc (x j)) = point f H z j 1) :
    End f H z where
  mark := x
  ray j := h.ray hz j
  point_X := h.ray_X hz
  root _ _ := rfl
  runs j := h.runs hz j _ (e j)

/-- Lift the endpoints of an entire comparison, starting at exactly
the given marked straight endpoint, even on repeated occurrences. -/
theorem lift_marks {S : Type} [TopologicalSpace S] [SimplyConnectedSpace S]
    [LocallyPathConnectedSpace S] {v : S → ℂ} (hv : ∀ a, ‖v a‖ ≤ r) (cv : Continuous v)
    (i : S) (hi : v i = 0) (h : Clear f H r) :
    ∃ x : S → O.Mark, Continuous x ∧ x i = f.mark ∧
      ∀ a j, (O.B j).open.coord ((O.U j).loc (x a j)) = point f H (v a) j 1 := by
  let g (j : O.J) : C(S, (O.U j).Pt) :=
    ⟨fun a => (O.B j).open.point _ (h.tip_good (hv a) j), by
      apply (O.B j).open.continuous_of_coord
      simp_rw [Plain.coord_point]
      exact h.cont_point cv continuous_const j⟩
  have start (j : O.J) : (O.U j).loc (f.mark j) = g j i := by
    apply (O.B j).open.injective_coord
    change (O.B j).open.coord ((O.U j).loc (f j).mark) =
      (O.B j).open.coord ((O.B j).open.point _ (h.tip_good (hv i) j))
    rw [(f j).coord, Plain.coord_point]
    simp [point, hi]
  choose x e d using fun j =>
    ((O.U j).mark_properties.1.existsUnique_continuousMap_lifts (g j) i _ (start j)).exists
  exact ⟨fun a j => x j a, continuous_pi fun j => (x j).continuous, funext e, fun a j =>
    (congrArg (O.B j).open.coord (congrFun (d j) a)).trans
      ((O.B j).open.coord_point _ (h.tip_good (hv a) j))⟩

end Clear

variable [Tangent.Current] {L : TensorBand} (V : TensorPresentation O L.n)

open Site.FPath

/-- Compute the entire path, before applying any finite action. -/
theorem carry_path {v : I → ℂ} (hv : ∀ a, ‖v a‖ ≤ r) (cv : Continuous v)
    (h0 : v 0 = 0) (h : Clear f H r)
    (x : I → O.Mark)
    (e : ∀ a j, (O.B j).open.coord ((O.U j).loc (x a j)) = point f H (v a) j 1)
    (q : ∀ j, Path (f.mark j) (x 1 j)) (hq : ∀ j i, q j i = x i j) :
    (h.endpoint (hv 1) (x 1) (e 1)).route = f.route.then (fun j => (O.U j).sail
      ((Path.Homotopic.Quotient.mk (q j)).map (O.U j).loc)) := by
  funext j
  let y := h.endpoint (hv 1) (x 1) (e 1)
  have path : (O.B j).edge.up (f j).runs (y.runs j) (.refl _) =
      (O.U j).sail ((Path.Homotopic.Quotient.mk (q j)).map (O.U j).loc) := by
    refine Eq.trans ?_ (sail_forget _ ((q j).map (O.U j).loc.continuous))
    rw [← sail_refl]
    refine (O.B j).edge.up_sail _ _ _ _ (fun a => h.ray (hv a) j)
      ?_ rfl ?_ (h.family hv cv j)
    · have aux (z : ℂ) (hz : ‖z‖ ≤ r) (az : z = 0) : h.ray hz j = (f j).ray := by
        subst z
        exact h.start_ray hz j
      exact aux _ _ h0
    · intro i
      exact h.runs (hv i) j (q j i) (by rw [hq]; exact e i j)
  refine Eq.trans ?_ (congrArg (fun g => ((f j).route).trans g) path)
  refine Eq.trans ?_ ((O.B j).edge.up_trans (O.a j).runs (f j).runs (y.runs j)
    (via φ (f j).via) (.refl _))
  rw [trans_refl]
  rfl

theorem tr_carried {z : ℂ} (p : End f H z) (q : ∀ j, Path (f.mark j) (p.mark j))
    (eq : p.route = f.route.then (fun j => (O.U j).sail
      ((Path.Homotopic.Quotient.mk (q j)).map (O.U j).loc))) :
    V.tr p.route = V.tr f.route := by
  let g : O.Route f.mark p.mark :=
    fun j => (O.U j).sail ((Path.Homotopic.Quotient.mk (q j)).map (O.U j).loc)
  have d : p.route = f.route.then g := eq
  rw [d, V.tr_then, V.tr_sail g (fun j => ⟨⟦q j⟧, rfl⟩), one_mul]

/-- The endpoint is the continuation of the supplied mark. The route
identity on the product of the two covers gives all finite actions
at once. The marked path is the segment 0 to w in the sweep disk. -/
theorem exists_carried (h : Clear f H r) (hw : ‖Puiseux.q τ‖ ≤ r) :
    ∃ (p : End f H (Puiseux.q τ)) (q : ∀ j, Path (f.mark j) (p.mark j)),
      (∀ j u, (O.B j).open.coord ((O.U j).loc (q j u)) =
        point f H ((u : ℝ) * Puiseux.q τ) j 1) ∧
      p.route = f.route.then (fun j => (O.U j).sail
        ((Path.Homotopic.Quotient.mk (q j)).map (O.U j).loc)) ∧
      V.tr p.route = V.tr f.route ∧
      ∀ R : Region, reduceP R (V.tr p.route) = reduceP R (V.tr f.route) := by
  let v (u : I) := (u : ℝ) * Puiseux.q τ
  have hv (u : I) : ‖v u‖ ≤ r := by
    rw [show ‖v u‖ = _ from norm_mul .., Complex.norm_real, Real.norm_of_nonneg u.2.1]
    exact (mul_le_of_le_one_left (norm_nonneg _) u.2.2).trans hw
  have cv : Continuous v := (Complex.continuous_ofReal.comp continuous_subtype_val).mul
    continuous_const
  have h0 : v 0 = 0 := by simp [v]
  have h1 : v 1 = Puiseux.q τ := by simp [v]
  have : ContractibleSpace I :=
    (convex_Icc _ _).contractibleSpace (Set.nonempty_Icc.mpr zero_le_one)
  have : LocallyPathConnectedSpace I := (convex_Icc _ _).locallyPathConnectedSpace
  obtain ⟨x, cx, hx, e⟩ := h.lift_marks hv cv 0 h0
  let q (j : O.J) : Path (f.mark j) (x 1 j) :=
    ⟨⟨fun a => x a j, (continuous_apply j).comp cx⟩, congrFun hx j, rfl⟩
  let p := h.endpoint hw (x 1) (by rw [← h1]; exact e 1)
  have eq : p.route = f.route.then (fun j => (O.U j).sail
      ((Path.Homotopic.Quotient.mk (q j)).map (O.U j).loc)) := by
    have d : (h.endpoint (hv 1) (x 1) (e 1)).route = p.route := by
      have aux (z : ℂ) (hz : ‖z‖ ≤ r)
          (d : ∀ j, (O.B j).open.coord ((O.U j).loc (x 1 j)) = point f H z j 1)
          (az : z = Puiseux.q τ) : (h.endpoint hz (x 1) d).route = p.route := by
        subst z
        rfl
      exact aux _ _ _ h1
    exact d.symm.trans (carry_path hv cv h0 h x e q (fun _ _ => rfl))
  have move := tr_carried V p q eq
  exact ⟨p, q, fun j u => e u j, eq, move, fun R => congrArg (reduceP R) move⟩

end SectionConjecture.LogBound.SeedEstimates.RootedSweep
