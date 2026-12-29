import SectionConjecture.LogBound.PlaneAnchor.CrossingRealization
import SectionConjecture.LogBound.PlaneAnchor.RadialCylinder

/-!
# Continuous families of passages through a nodal box

For trperiod, Lemma `lem:gen`, C2.14–16 of #2721. A radius starting at
the singular fibre and a turn on nearby smooth fibres use the same
analytic crossings. Along the radius only the geometric parametrization
is changed. At any common lift, both paths are homotopic relative to their
endpoints to the same sequence of crossings in the original clock.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.Node.CrossingChain

open AlgebraicGeometry Filter Topology Set
open OAI.NumberTheory.Transcendence Betti
open scoped unitInterval

variable {S G J : Type} [NormedAddCommGroup S] [NormedSpace ℂ S]
    [NormedAddCommGroup G] [NormedSpace ℂ G]
    {C : Chart S G} {F : Pencil S G} {p : S} {r : ℝ}
    {B : J → (S × G × ℂ) × ℂ × ℂ → ℂ} {V : Set (ℂ × ℂ)}
    {y : S × G × ℂ} {τ : ℂ}

local notation "Piece" => PeriodBlock J (0 : ℂ) id (0 : ℂ)

/-- Reparametrize the geometric track without changing the original density
clock. Evaluation of cocycles only sees its homotopy class relative to the ends. -/
theorem Passage.reparam {x z : ℂ × ℂ} {D : Piece} {a b : F.fibre y} {q : Path a b}
    (L : Passage C F B V y τ x z D q)
    (u : I → I) (hu : Continuous u) (h₀ : u 0 = 0) (h₁ : u 1 = 1) :
    Passage C F B V y τ x z D (q.reparam u hu h₀ h₁) := by
  refine ⟨L.start, L.stop, fun t => L.inside (u t), ?_⟩
  intro Y X Y' P Q A k H T _ f
  obtain ⟨R⟩ := L.leg Y X Y' P Q A k H T f
  refine ⟨⟨R.chain, R.start, R.stop, ?_⟩⟩
  intro h hh
  let l := (q.map k.continuous).map f.continuous
  have e : pathEval l h = pathEval (l.reparam u hu h₀ h₁) h :=
    pathEval_homotopic hh ⟨Path.Homotopy.reparam l u hu h₀ h₁⟩
  exact (R.read h hh).trans e

/-- A turn on smooth fibres or a radius with a single pinched end. Only
the imaginary part of logarithmic time needs a finite radial limit. -/
structure Parameters (time logTime : I → ℂ) : Prop where
  cont : Continuous time
  exp : ∀ i, time i ≠ 0 → Complex.exp (spin * logTime i) = time i
  sheets : ((∀ i, time i ≠ 0) ∧ Continuous logTime) ∨
    (time 0 = 0 ∧ (∀ i, 0 < i → time i ≠ 0) ∧ ContinuousOn logTime (Ioi 0) ∧
      Tendsto (fun i => (spin * logTime i).re) (𝓝[>] 0) atBot ∧
      ∃ d : ℝ, Tendsto (fun i => (spin * logTime i).im) (𝓝[>] 0) (𝓝 d))

variable {time logTime : I → ℂ}

/-- Concatenation in the original clock, also for parameters for which
there is no fibre interpretation of the individual pieces. -/
def paste (f g : I → ℂ × ℂ) (s : I) : ℂ × ℂ :=
  if h : (s : ℝ) ≤ 1 / 2 then
    f ⟨2 * s, (unitInterval.mul_pos_mem_iff zero_lt_two).2 ⟨s.2.1, h⟩⟩
  else
    g ⟨2 * s - 1, unitInterval.two_mul_sub_one_mem_iff.2 ⟨(not_le.1 h).le, s.2.2⟩⟩

/-- The continuous geometric track. On a smooth fibre it is homotopic,
with endpoints fixed, to a path determined by time and sheet alone. -/
structure Motion (C : Chart S G) (F : Pencil S G) (p : S)
    (B : J → (S × G × ℂ) × ℂ × ℂ → ℂ) (V : Set (ℂ × ℂ))
    (r : ℝ) (time logTime : I → ℂ) (x z : ℂ × ℂ) (D : Piece)
    (raw : ℂ → ℂ → I → ℂ × ℂ) where
  path : ∀ i, Path (C.moveCut x (p, 0, time i)) (C.moveCut z (p, 0, time i))
  cont : Continuous (fun q : I × I => path q.1 q.2)
  patch : ∀ i s, let y := (p, (0 : G), time i)
    let b := C.uv (y, path i s)
    path i s ∈ F.fibre y ∧ path i s ∈ V ∧ C.xy (y, b) = path i s ∧ ‖b‖ ≤ r
  reads : ∀ i, time i ≠ 0 →
    ∃ (a b : F.fibre (p, 0, time i)) (q : Path a b),
      Passage C F B V (p, 0, time i) (logTime i) x z D q ∧
      (∀ s, (q s).val = path i s) ∧ ∃ q₀ : Path a b, q.Homotopic q₀ ∧
        ∀ s, (q₀ s).val = raw (time i) (logTime i) s

namespace Motion

variable {x z d : ℂ × ℂ} {D E : PeriodBlock J (0 : ℂ) id (0 : ℂ)}
    {raw raw' : ℂ → ℂ → I → ℂ × ℂ}
    (L : Motion C F p B V r time logTime x z D raw)

/-- Reflection is continuous through the pinched end as well. -/
def back : Motion C F p B V r time logTime z x D.reverse
    (fun t τ s => raw t τ (unitInterval.symm s)) where
  path i := (L.path i).symm
  cont := Path.symm_continuous_family L.path L.cont
  patch i s := L.patch i (unitInterval.symm s)
  reads i hi := by
    obtain ⟨a, b, q, R, he, q₀, h₀, e₀⟩ := L.reads i hi
    exact ⟨b, a, q.symm, R.back, fun s => he (unitInterval.symm s), q₀.symm, h₀.symm₂,
      fun s => e₀ (unitInterval.symm s)⟩

/-- A shared seam gives a continuous family of concatenations. -/
def pair (K : Motion C F p B V r time logTime z d E raw') :
    Motion C F p B V r time logTime x d (PeriodBlock.pack ![D, E]) (fun t τ => paste (raw t τ) (raw' t τ)) where
  path i := (L.path i).trans (K.path i)
  cont := Path.trans_continuous_family L.path L.cont K.path K.cont
  patch i s := by
    have h : ((L.path i).trans (K.path i)) s ∈ range (L.path i) ∪ range (K.path i) := by
      rw [← Path.trans_range]
      exact mem_range_self s
    dsimp only
    rcases h with ⟨t, ht⟩ | ⟨t, ht⟩
    · rw [← ht]
      exact L.patch i t
    · rw [← ht]
      exact K.patch i t
  reads i hi := by
    obtain ⟨a, b, q, R, hq, q₀, hq₀, eq⟩ := L.reads i hi
    obtain ⟨e, c, l, S, hl, l₀, hl₀, el⟩ := K.reads i hi
    have same : e = b := Subtype.ext (S.start.trans R.stop.symm)
    subst e
    refine ⟨a, c, q.trans l, R.pair S, ?_, q₀.trans l₀, hq₀.hcomp hl₀, ?_⟩
    · have eq₁ : q.map continuous_subtype_val = (L.path i).cast R.start R.stop :=
        Path.ext (funext hq)
      have eq₂ : l.map continuous_subtype_val = (K.path i).cast S.start S.stop :=
        Path.ext (funext hl)
      intro s
      change ((q.trans l).map continuous_subtype_val) s = _
      rw [Path.map_trans, eq₁, eq₂]
      rfl
    · intro s
      rw [Path.trans_apply]
      unfold paste
      split_ifs
      · exact eq _
      · exact el _

private theorem at_sheet (i : I) {t τ : ℂ} (ht : time i = t) (hτ : logTime i = τ)
    (hne : t ≠ 0) :
    ∃ (a b : F.fibre (p, 0, t)) (q : Path a b),
      Passage C F B V (p, 0, t) τ x z D q ∧
      (∀ s, (q s).val = L.path i s) ∧ ∃ q₀ : Path a b, q.Homotopic q₀ ∧
        ∀ s, (q₀ s).val = raw t τ s := by
  subst t τ
  exact L.reads i hne

/-- On a common logarithmic lift the radius and the turn are related
by a homotopy fixing the actual affine seam points. -/
theorem same_sheet {t' τ' : I → ℂ} (K : Motion C F p B V r t' τ' x z D raw)
    (i j : I) (hi : time i ≠ 0) (ht : t' j = time i) (hτ : τ' j = logTime i) :
    ∃ (a b : F.fibre (p, 0, time i)) (q l : Path a b),
      Passage C F B V (p, 0, time i) (logTime i) x z D q ∧
      Passage C F B V (p, 0, time i) (logTime i) x z D l ∧
      (∀ s, (q s).val = L.path i s) ∧ (∀ s, (l s).val = K.path j s) ∧ q.Homotopic l := by
  obtain ⟨a, b, q, R, hq, q₀, hq₀, eq⟩ := L.reads i hi
  obtain ⟨c, d, l, S, hl, l₀, hl₀, el⟩ := K.at_sheet j ht hτ hi
  have ha : c = a := Subtype.ext (S.start.trans R.start.symm)
  have hb : d = b := Subtype.ext (S.stop.trans R.stop.symm)
  subst c d
  have e : q₀ = l₀ := Path.ext (funext fun s => Subtype.ext ((eq s).trans (el s).symm))
  rw [← e] at hl₀
  exact ⟨a, b, q, l, R, S, hq, hl, hq₀.trans hl₀.symm⟩

end Motion

private theorem Parameters.collar (h : Parameters time logTime) (u v : ℂ)
    {l : I → ℂ} (hl : Continuous l)
    (neg : ∀ i, time i ≠ 0 → (spin * logTime i + l i).re < 0) :
    ∃ g : C(I × I, ℂ × ℂ),
      (∀ i, time i = 0 → ∀ s, g (i, s) = cone u v (s, 1)) ∧
      ∀ i, time i ≠ 0 → ∃ φ : I → I, Continuous φ ∧ φ 0 = 0 ∧ φ 1 = 1 ∧
        ∀ s, g (i, s) = neck u v (spin * logTime i + l i) (φ s, 1) := by
  let L := fun i => spin * logTime i + l i
  rcases h.sheets with ⟨hn, hc⟩ | ⟨zero, hn, hc, hr, d, hd⟩
  · have hL : Continuous L := (continuous_const.mul hc).add hl
    have h₁ : Continuous (fun q : I × I => ((q.2 : ℝ) : ℂ)) :=
      Complex.continuous_ofReal.comp (continuous_subtype_val.comp continuous_snd)
    have h₂ : Continuous (fun q : I × I => L q.1) := hL.comp continuous_fst
    let g : C(I × I, ℂ × ℂ) :=
      ⟨fun q => traverse u v (L q.1) q.2,
        (continuous_const.mul (h₁.mul h₂).cexp).prodMk
          (continuous_const.mul ((continuous_const.sub h₁).mul h₂).cexp)⟩
    refine ⟨g, fun i hi => (hn i hi).elim, fun i _ => ⟨id, continuous_id, rfl, rfl, ?_⟩⟩
    intro s
    rw [neck_rotated]
    simp [g, L]
    rfl
  · have hL : ContinuousOn L (Ioi 0) := (continuousOn_const.mul hc).add hl.continuousOn
    have ht : Tendsto l (𝓝[>] 0) (𝓝 (l 0)) := hl.continuousWithinAt.tendsto
    have hr' : Tendsto (fun i => (L i).re) (𝓝[>] 0) atBot := by
      simp only [L, Complex.add_re]
      exact hr.atBot_add (Complex.continuous_re.continuousAt.tendsto.comp ht)
    have hi' : Tendsto (fun i => (L i).im) (𝓝[>] 0) (𝓝 (d + (l 0).im)) := by
      simp only [L, Complex.add_im]
      exact hd.add (Complex.continuous_im.continuousAt.tendsto.comp ht)
    obtain ⟨φ, F, hφ, ends, _, live, face⟩ :=
      radial_cylinder u v L hL (fun i hi => neg i (hn i hi)) hr' ⟨_, hi'⟩
    refine ⟨⟨fun q => F (q.1, q.2, 1), F.continuous.comp
      (continuous_fst.prodMk (continuous_snd.prodMk continuous_const))⟩, ?_, ?_⟩
    · intro i hi s
      have e : i = 0 := by
        by_contra ne
        exact hn i (unitInterval.pos_iff_ne_zero.mpr ne) hi
      subst i
      exact face s 1
    · intro i hi
      have pos : 0 < i := unitInterval.pos_iff_ne_zero.mpr (fun e => hi ((congrArg time e).trans zero))
      exact ⟨φ i, hφ.comp_continuous (f := fun s : I => (i, s))
        (continuous_const.prodMk continuous_id) (fun _ => pos), (ends i).1,
        (ends i).2.1, fun s => live i pos s 1⟩

set_option maxHeartbeats 400000 in
private theorem through_motion {u v c : ℂ} (R : Reading C p 0 B u v c)
    (hu : ‖u‖ < r) (hv : ‖v‖ < r) (h : Parameters time logTime)
    (box : ∀ i, C.Box F (p, 0, time i) V r)
    (hl : Continuous (fun i => R.log (p, 0, time i)))
    (live : ∀ i, time i ≠ 0 → Nonempty (R.Realization F (p, 0, time i) (logTime i))) :
    Nonempty (Motion C F p B V r time logTime (u, 0) (0, v)
      (R.crossingBlock R (fun _ => rfl)).timeSlice
      (fun t τ s => C.xy ((p, 0, t), neck u v (spin * τ + R.log (p, 0, t)) (s, 1)))) := by
  let y := fun i => (p, (0 : G), time i)
  let D := (R.crossingBlock R (fun _ => rfl)).timeSlice
  obtain ⟨g, h₀, hs⟩ := h.collar u v hl (fun i hi => (Classical.choice (live i hi)).negative)
  let e := fun i s : I => C.xy (y i, g (i, s))
  have reads (i : I) (hi : time i ≠ 0) :
      ∃ (a b : F.fibre (y i)) (q : Path a b),
        Passage C F B V (y i) (logTime i) (u, 0) (0, v) D q ∧
        (∀ s, (q s).val = e i s) ∧ ∃ q₀ : Path a b, q.Homotopic q₀ ∧
          ∀ s, (q₀ s).val = C.xy (y i, neck u v (spin * logTime i + R.log (y i)) (s, 1)) := by
    obtain ⟨L⟩ := live i hi
    obtain ⟨φ, hφ, hφ₀, hφ₁, eq⟩ := hs i hi
    refine ⟨_, _, _, (Passage.through R L (box i) hu hv).reparam φ hφ hφ₀ hφ₁, ?_,
      L.cylinder.through, ⟨(Path.Homotopy.reparam _ φ hφ hφ₀ hφ₁).symm⟩,
      fun s => L.cylinder.apply (s, 1)⟩
    intro s
    change L.cylinder.map (φ s, 1) = _
    rw [L.cylinder.apply]
    exact congrArg (fun z => C.xy (y i, z)) (eq s).symm
  have ends (i : I) :
      e i 0 = C.moveCut (u, 0) (y i) ∧ e i 1 = C.moveCut (0, v) (y i) := by
    rcases eq_or_ne (time i) 0 with hi | hi
    · simp only [e, h₀ i hi, y, hi, Chart.moveCut_zero]
      simp
    · obtain ⟨a, b, q, L, eq, _⟩ := reads i hi
      rw [← eq, ← eq, Path.source, Path.target]
      exact ⟨L.start, L.stop⟩
  have mem (i s : I) :
      e i s ∈ C.patch F (y i) u v ∧ C.uv (y i, e i s) = g (i, s) := by
    rcases eq_or_ne (time i) 0 with hi | hi
    · obtain ⟨m⟩ := (box i).toWindow.central hu.le hv.le hi
      have he : e i s = m.map (s, 1) := by
        rw [m.apply]
        exact congrArg (fun z => C.xy (y i, z)) (h₀ i hi s)
      rw [he]
      exact ⟨m.mem _, (m.coord _).trans (h₀ i hi s).symm⟩
    · obtain ⟨m⟩ := live i hi
      obtain ⟨φ, _, _, _, eq⟩ := hs i hi
      have he : e i s = m.cylinder.map (φ s, 1) := by
        rw [m.cylinder.apply]
        exact congrArg (fun z => C.xy (y i, z)) (eq s)
      rw [he]
      exact ⟨m.cylinder.mem _, (m.cylinder.coord _).trans (eq s).symm⟩
  have bound (i s : I) : ‖C.uv (y i, e i s)‖ ≤ r :=
    max_le ((mem i s).1.2.2.1.trans hu.le) ((mem i s).1.2.2.2.trans hv.le)
  have cy : Continuous y := continuous_const.prodMk (continuous_const.prodMk h.cont)
  have ce : Continuous (fun z : I × I => e z.1 z.2) := by
    apply continuous_iff_continuousAt.mpr
    intro z
    have hg : ‖g z‖ ≤ r := by
      rw [← show C.uv (y z.1, e z.1 z.2) = g z from (mem z.1 z.2).2]
      exact bound _ _
    exact ((box z.1).inverse _ hg).continuousAt.comp
      (f := fun t : I × I => (y t.1, g t)) ((cy.comp continuous_fst).prodMk g.continuous).continuousAt
  let path (i : I) : Path (C.moveCut (u, 0) (y i)) (C.moveCut (0, v) (y i)) :=
    ⟨⟨e i, ce.comp (continuous_const.prodMk continuous_id)⟩, (ends i).1, (ends i).2⟩
  refine ⟨⟨path, ce, ?_, reads⟩⟩
  intro i s
  have hm := (mem i s).1
  exact ⟨hm.1, (box i).subset hu.le hv.le hm, hm.2.1, bound i s⟩

/-- One neighbourhood works both for a short radius ending at the node
and for a turn through any of its positive times. The affine clock is
unchanged by the reparametrization used for continuity at zero. -/
theorem motion [Fintype J] {x z : ℂ × ℂ} {D : Piece} (H : CrossingChain C p B r x z D)
    (box : ∀ᶠ y in 𝓝 (p, (0 : G), (0 : ℂ)), C.Box F y V r) :
    ∃ (U : Set ℂ) (raw : ℂ → ℂ → I → ℂ × ℂ), U ∈ 𝓝 (0 : ℂ) ∧
      ∀ {time logTime : I → ℂ}, Parameters time logTime →
        (∀ i, time i ∈ U) → Nonempty (Motion C F p B V r time logTime x z D raw) := by
  induction H with
  | @cross u v c R hu hv =>
    have ht : Tendsto (fun t : ℂ => (p, (0 : G), t)) (𝓝 0) (𝓝 (p, 0, 0)) :=
      tendsto_const_nhds.prodMk_nhds (tendsto_const_nhds.prodMk_nhds tendsto_id)
    let U := {t : ℂ | C.Box F (p, 0, t) V r ∧ AnalyticAt ℂ R.log (p, 0, t) ∧
      ∀ τ, Complex.exp (spin * τ) = t → Nonempty (R.Realization F (p, 0, t) τ)}
    have good : U ∈ 𝓝 (0 : ℂ) := by
      filter_upwards [ht.eventually box, ht.eventually R.regular.eventually_analyticAt,
        ht.eventually (R.realize box hu.le hv.le)] with t hb ha hr
      exact ⟨hb, ha, hr.2.2⟩
    refine ⟨U, fun t τ s => C.xy ((p, 0, t), neck u v (spin * τ + R.log (p, 0, t)) (s, 1)),
      good, ?_⟩
    intro time logTime h small
    refine through_motion R hu hv h (fun i => (small i).1) ?_
      (fun i hi => (small i).2.2 _ (h.exp i hi))
    apply continuous_iff_continuousAt.mpr
    intro i
    exact (small i).2.1.continuousAt.comp (f := fun t => (p, (0 : G), time t))
      (continuous_const.prodMk (continuous_const.prodMk h.cont)).continuousAt
  | back _ ih =>
    obtain ⟨U, raw, hu, ok⟩ := ih
    refine ⟨U, fun t τ s => raw t τ (unitInterval.symm s), hu, ?_⟩
    intro time logTime h small
    obtain ⟨L⟩ := ok h small
    exact ⟨L.back⟩
  | via _ _ ih ik =>
    obtain ⟨U, raw, hu, ok⟩ := ih
    obtain ⟨W, raw', hw, ok'⟩ := ik
    refine ⟨U ∩ W, fun t τ => paste (raw t τ) (fun s => raw' t τ (unitInterval.symm s)),
      inter_mem hu hw, ?_⟩
    intro time logTime h small
    obtain ⟨L⟩ := ok h (fun i => (small i).1)
    obtain ⟨K⟩ := ok' h (fun i => (small i).2)
    exact ⟨L.pair K.back⟩

end SectionConjecture.LogBound.PlaneAnchor.Node.CrossingChain
