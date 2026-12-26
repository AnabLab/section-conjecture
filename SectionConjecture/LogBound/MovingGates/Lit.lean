import SectionConjecture.LogBound.MovingGates.Price
import SectionConjecture.LogBound.MovingGates.Thread
import SectionConjecture.LogBound.MarkedCharts.MixedChart
import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.CompositeHeights.ArcCost
import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.CompositeHeights.Palette
import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.PuiseuxBounds.Stock
import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.PuiseuxBounds.LowerBounds
import OAI.NumberTheory.Transcendence.LocalEstimates.EmbeddingRates.Rates

/-!
# The prices of the markings at the vertices of a path

`trchoice.tex` §23.1 item 1: the coefficient budget of a moving leaf gate needs the prices of
the markings at all the vertices of its path. They come from the series (20.1)
(`trmark.tex` §20.1, l.222–256, `eq:series5`) expanded at each vertex
(`trmark.tex` §20.2 "Choice of paths", l.269–304; [M] "Transport of jets around a loop",
l.7224–7268). This is the multi-variable version of openai/math's
`CompositeHeights.ScalarCosts` (`spot_palette`, `run_palette`, `run_paint`, `pigments`).

* **The line coordinate** (`spot_line`). At a vertex with centre `c` and arc `u` the line
  coordinate is `c + u(w)`. The Taylor expansion of `c` at the centre has coefficients at the
  slope scale (`taylor_bound`: openai/math's motion law `MotionLaws.height` on the lines through
  the centre, and Fourier extraction as in `Coords.mixed_bound`), so it is priced with offset
  and slope at the slope scale and no pole, as openai/math's `motion_tint`. The arc is priced by
  its coefficients (`bill_curveJ`, openai/math's `arcSlope`).
* **The Taylor coefficients** (`vertex_lit`). At an ordinary vertex (root order one) or a cusp
  vertex (root order `e`), a mixed marking of the chart at the vertex (`MarkedChart.atVertex`)
  satisfies (20.1) (`Coords.mixed_bound`), with poles in the root variable only at a cusp
  (`RoomLift.sweep`). Through a thread (`Thread.exists_slide`, openai/math's `raw_reed`) it gives
  a vertex marking with a Taylor slide, whose coefficients are priced by `Thread.rate`: the
  Taylor shift costs the binomial coefficients `2 i log |e|_v^{-1}` (`wild v e`), the
  re-spelling of the root through the arc costs `arcSlope`.
* **All markings** (`Runs.push`). Two vertex markings with the same centre and arc differ by an
  element of the group (`MarkedChart.exists_push_eq_of`), and the prices are transported by
  group translation (openai/math's `run_all`). The price of the line coordinate depends only on
  its value, which is the same for all of them.
* **The route** (`lit_route`). One `Ink` serves all vertices of a route: its main slope is a
  constant times the sum of openai/math's `start` at the centre, the `chord` terms at all
  vertex centres, the `fee` of `|G|⁻¹`, `wild v e` and the `arcSlope` of the arcs. The constant
  and the finite set of functions depend only on the bottom data, the coordinates and the route.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.MovingGates

noncomputable section

open OAI.NumberTheory.Transcendence
open PeriodBounds MarkedSystems HodgeBounds PuiseuxBounds VolumeComparison Puiseux Arith Real
open CompositeHeights (Airy arcSlope arcSlope_nonneg abv_coeff_le light_arcSlope wild_dvd)
open MarkedCharts

variable {S : Bottom}

/-! ## Root orders, exponents and the root variable -/

/-- The root orders of a vertex of root order `e` are those of the mixed variables. -/
theorem rootOrder_none_eq (M : MarkedChart S) (U : Coords S) :
    rootOrder (none : U.Var) M.e = rootOrders M U := by
  funext j
  cases j with
  | none => exact rootOrder_self _ _
  | some k => exact rootOrder_of_ne _ _ (Option.some_ne_none k)

/-- The exponents of the powers of the cusp variable agree. -/
theorem pinJ_none_eq (M : MarkedChart S) (U : Coords S) (k : ℕ) :
    pinJ (none : U.Var) M.e k = pin (rootOrders M U) none k := rfl

/-- A power of the root variable is a single term. -/
theorem zRoot_pow_eq (U : Coords S) (e : ℕ+) :
    U.zRoot ^ (e : ℕ) = HahnSeries.single (pinJ (none : U.Var) e 1) 1 := by
  rw [Coords.zRoot_pow]
  congr 1
  simp [pinJ]

/-- The depth with a constant slope in the root orders of a vertex is the weight of (20.1). -/
theorem depth_rootOrder_const (U : Coords S) (e : ℕ+) (a : ℝ) (i : U.Var → ℤ) :
    Puiseux.depth (rootOrder (none : U.Var) e) (fun _ => a) i = a * U.mixedWeight e i := by
  rw [Puiseux.depth, Fintype.sum_option, rootOrder_self, Coords.mixedWeight]
  have h1 (k : Fin (U.g + 1)) : ((rootOrder (none : U.Var) e (some k) : ℕ) : ℝ) = 1 := by
    rw [rootOrder_of_ne _ _ (Option.some_ne_none k)]
    simp
  simp only [h1, div_one]
  rw [mul_add, Finset.mul_sum]
  ring

/-- The depth with root orders one, for exponents without the root variable. -/
private lemma depth_ones (U : Coords S) (a : ℝ) (i : U.Var → ℤ) (h : i none = 0) :
    Puiseux.depth (fun _ : U.Var => (1 : ℕ+)) (fun _ => a) i = a * ∑ k, (i (some k) : ℝ) := by
  simp [Puiseux.depth, Fintype.sum_option, h, Finset.mul_sum]

/-! ## The Taylor expansion at the centre -/

/-- The Taylor expansion of a function has no negative exponents and does not involve the root
variable. -/
theorem baseSeries_support (U : Coords S) (q : S.A →+* qbar) (x : S.A) :
    ∀ i ∈ (U.baseSeries q x).support, 0 ≤ i ∧ i none = 0 := by
  have hb : U.baseSeries q x = sew U.Var qbar
      (MvPowerSeries.rename (R := qbar) (some : Fin (U.g + 1) → U.Var) (U.taylor q x)) := rfl
  intro i hi
  rw [hb] at hi
  have h0 : 0 ≤ i := by
    by_contra h
    exact hi (coeff_sew_of_not_nonneg _ h)
  refine ⟨h0, ?_⟩
  obtain ⟨m, rfl⟩ := (Sew.mem_range_extend i).mpr h0
  rw [HahnSeries.mem_support, coeff_sew] at hi
  by_contra hm
  refine hi (MvPowerSeries.coeff_rename_eq_zero _ _ ?_)
  rintro ⟨y, rfl⟩
  apply hm
  change ((Finsupp.mapDomain some y none : ℕ) : ℤ) = 0
  rw [Finsupp.mapDomain_of_notMem_range]
  · rfl
  · rintro ⟨k, hk⟩
    exact Option.some_ne_none k hk

/-- **Taylor bound.** The coefficient of `u^I` in the Taylor expansion of a function `c` at the
centre is at most `exp (N · start T q · (1 + |I|))`: offset and slope at the slope scale, with
`N`, `T` depending only on `c` and the coordinates (openai/math's motion law on the lines
through the centre, and Fourier extraction). -/
theorem taylor_bound [DecidableEq S.A] (U : Coords S) (c : S.A) :
    ∃ (N : ℝ) (T : Finset S.A), 0 ≤ N ∧ ∀ (M : MarkedChart S) (v : Emb qbar) (j : U.Var → ℤ),
      v.abv ((U.baseSeries M.q c).coeff j) ≤
        exp (N * start T M.q v * (1 + ∑ i, (j (some i) : ℝ))) := by
  obtain ⟨N₀, T₀, h₀⟩ :=
    ((Principle.of_prerequisites rootLaw).motion (some U.sheet)).height (U.ι c)
  have hK := U.one_le_startFactor T₀
  refine ⟨N₀ * U.startFactor T₀, U.coefficients T₀, by positivity, fun M v j => ?_⟩
  set f : MvPowerSeries U.Var qbar :=
    MvPowerSeries.rename (R := qbar) (some : Fin (U.g + 1) → U.Var) (U.taylor M.q c) with hf
  have hb : U.baseSeries M.q c = sew U.Var qbar f := rfl
  rw [hb]
  by_cases hj : 0 ≤ j
  swap
  · rw [coeff_sew_of_not_nonneg _ hj, map_zero]
    exact (exp_pos _).le
  obtain ⟨m₀, rfl⟩ := (Sew.mem_range_extend _).mpr hj
  rw [coeff_sew, ← coeff_linePoly f (rfl : Finsupp.mapDomain Option.isSome m₀ = _)]
  set nb := Finsupp.mapDomain Option.isSome m₀ with hnb
  obtain ⟨mm, hmm, -, hall⟩ := coefficient_bound (ι := Fin U.g) v (nb true)
  obtain ⟨x, hx1, -, hx⟩ := hall (linePoly f nb) fun b hb i => linePoly_le f nb hb i
  refine (hx _).trans ?_
  have hmm0 : mm ≠ 0 := by omega
  have hxv (i : Fin U.g) : v.abv (x i) ≤ 1 := by
    have h1 : v.abv (x i) ^ mm = 1 := by rw [← map_pow, hx1 i, map_one]
    exact ((pow_left_inj₀ (v.abv.nonneg _) zero_le_one hmm0).mp (h1.trans (one_pow mm).symm)).le
  have hline : MvPolynomial.eval x (linePoly f nb) =
      (gx (some U.sheet) (U.centre M.q x) (U.ι c)).coeff (Sew.extend Bool nb) := by
    rw [eval_linePoly, M.gx_lineBase U x, M.lineBase_ι]
    change _ = (sew Bool qbar (rest x f)).coeff (Sew.extend Bool nb)
    rw [coeff_sew]
  rw [hline]
  refine (h₀ _ v _).trans (exp_le_exp.mpr ?_)
  have hk : ((Sew.extend Bool nb true : ℤ) : ℝ) =
      ∑ i, ((Sew.extend U.Var m₀ (some i) : ℤ) : ℝ) := by
    have e : nb true = ∑ i, m₀ (some i) := mapDomain_isSome_true m₀
    change (((nb true : ℕ) : ℤ) : ℝ) = ∑ i, (((m₀ (some i) : ℕ) : ℤ) : ℝ)
    rw [e]
    push_cast
    rfl
  rw [hk]
  have hst := U.start_centre_le T₀ M.q v hxv
  have hs : 0 ≤ 1 + ∑ i, ((Sew.extend U.Var m₀ (some i) : ℤ) : ℝ) :=
    add_nonneg zero_le_one (Finset.sum_nonneg fun i _ => by exact_mod_cast hj (some i))
  have hN : (0 : ℝ) ≤ N₀ := Nat.cast_nonneg _
  calc (N₀ : ℝ) * start T₀ (U.centre M.q x) v * (1 + ∑ i, ((Sew.extend U.Var m₀ (some i) : ℤ) : ℝ))
      ≤ N₀ * (U.startFactor T₀ * start (U.coefficients T₀) M.q v) *
          (1 + ∑ i, ((Sew.extend U.Var m₀ (some i) : ℤ) : ℝ)) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hst hN) hs
    _ = _ := by ring

/-! ## Bills from coefficient bounds -/

/-- A coefficient bound gives a `Bill`, with unit archimedean loss in the slopes (openai/math's
`from_coeff`, in several variables). -/
lemma bill_of_coeff {J : Type} [Fintype J] {e : J → ℕ+} (f : Puiseux J qbar) (v : Emb qbar)
    (m : J → ℤ) {a d b : ℝ} (ha : 0 ≤ a) (hd : a + infinity v.base ≤ d)
    (pole : ∀ i ∈ f.support, 0 ≤ i + m)
    (cost : ∀ i ∈ f.support, v.abv (f.coeff i) ≤ exp (b + Puiseux.depth e (fun _ => a) (i + m))) :
    Bill e v.base v.cHom (fun _ => d) m (b + v.arch (geo e fun _ => 1)) f := by
  have hp : Pole m (box f) := fun i hi => pole i (fun hf => hi (Matrix.ext fun _ _ => hf))
  have guard : Guard e m v.base v.cHom b (fun _ => a) (box f) := by
    intro i
    rw [unit_op]
    change ‖v.cHom (f.coeff i)‖ ≤ _
    by_cases hi : f.coeff i = 0
    · simpa [hi] using (exp_pos _).le
    rw [Emb.norm_cHom]
    exact cost i hi
  have ad := (le_add_of_nonneg_right (infinity_nonneg _)).trans hd
  by_cases hv : v.base = none
  · rw [show v.arch (geo e fun _ => 1) = geo e fun _ => 1 by simp [Emb.arch, hv]]
    rw [hv, infinity_none] at hd
    exact ⟨hp, (guard.bulk hp (d := fun _ => 1) (fun _ => zero_lt_one)).mono hp le_rfl le_rfl
      (fun _ => hd) (fun _ => ha.trans ad)⟩
  · rw [show v.arch (geo e fun _ => 1) = 0 by simp [Emb.arch, hv], add_zero]
    exact ⟨hp, (guard.bulk_nonarch hv).mono hp le_rfl le_rfl (fun _ => ad)
      (fun _ => ha.trans ad)⟩

/-- Root orders matter only for the variables that occur (openai/math's `mesh_change`). -/
private lemma bill_reorder {J : Type} [Fintype J] {e e' : J → ℕ+} {v : Option Nat.Primes}
    {σ : qbar →+* completedAt v} {h : J → ℝ} {b : ℝ} {f : Puiseux J qbar}
    (H : Bill e v σ h 0 b f) (he : ∀ i ∈ f.support, ∀ j, e j ≠ e' j → i j = 0) :
    Bill e' v σ h 0 b f := by
  have eq : fiberCost e' 0 v σ h (box f) = fiberCost e 0 v σ h (box f) := by
    ext i
    rw [fiberCost_box, fiberCost_box]
    by_cases hi : f.coeff i = 0
    · simp [hi]
    congr 3
    simp only [add_zero, Puiseux.depth]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hj : e j = e' j
    · rw [hj]
    · rw [he i hi j hj]
      simp
  exact ⟨H.quote.pole, by rw [eq]; exact H.quote.bulk.single,
    by rw [eq]; exact H.quote.bulk.range⟩

/-- A series given by a power series after a shift has the corresponding poles. -/
private lemma pole_of_sweep {J : Type} [Finite J] {g : Puiseux J qbar} {f : MvPowerSeries J qbar}
    {m : J → ℤ} (h : ∀ j, g.coeff j = (sew J qbar f).coeff (j + m)) :
    ∀ i ∈ g.support, 0 ≤ i + m := by
  intro i hi
  by_contra hneg
  exact hi ((h i).trans (coeff_sew_of_not_nonneg f hneg))

/-! ## Transport by the group -/

/-- The prices of the Taylor coefficients are transported by the group (openai/math's
`run_all`). -/
theorem Runs.push {J : Type} [Fintype J] [DecidableEq J] {A G : Type} [CommRing A] [Group G]
    {C : PuncturedLineData A} {F : Torsor C.B G} {w : Ink J} {e : J → ℕ+} {j₀ : J}
    {χ : F →+* Puiseux J qbar} (h : Runs w e j₀ χ) (g : G) : Runs w e j₀ (F.push g χ) := by
  obtain ⟨t, k, z⟩ := h
  refine ⟨F.push g t, ⟨fun y => k.center _, fun a => ?_, ?_⟩, fun y => z (F.act g⁻¹ y)⟩
  · have hc : F.act g⁻¹ (Jet.origin C F a) = Jet.origin C F a := (F.act g⁻¹).commutes _
    simp only [Torsor.push_apply, hc]
    exact k.base a
  · have hc : F.act g⁻¹ (Jet.coord C F) = Jet.coord C F := (F.act g⁻¹).commutes _
    simp only [Torsor.push_apply, hc]
    exact k.w

/-! ## The line coordinate -/

/-- **The price of the line coordinate** at a vertex with centre `c` and arc `u`: offset and
slopes at the slope scale, no pole (openai/math's `spot_palette`). -/
theorem spot_line [DecidableEq S.A] (U : Coords S) (c : S.A) :
    ∃ (N : ℝ) (T : Finset S.A), 0 ≤ N ∧ ∀ (M : MarkedChart S) (u : Polynomial qbar)
      (v : Emb qbar) (α s : ℝ), 0 ≤ α → u.coeff 0 = 0 →
      (∀ n, n ≠ 0 → v.abv (u.coeff n) ≤ exp (n * α)) →
      N * (start T M.q v + wild v.base M.e + α) ≤ s →
      Bill (rootOrders M U) v.base v.cHom (fun _ => s) 0 s (vertexLine M U c u) := by
  obtain ⟨N₂, T₂, hN₂, htb⟩ := taylor_bound U c
  set G₀ : ℝ := geo (fun _ : U.Var => (1 : ℕ+)) (fun _ => 1) with hG₀_def
  have hG₀ : 0 ≤ G₀ := geo_nonneg _ fun _ => zero_lt_one
  refine ⟨N₂ + G₀ + 21, T₂, by positivity, fun M u v α s hα h0 hu hs => ?_⟩
  have st : 0 ≤ start T₂ M.q v := start_nn
  have wi := infinity_le_wild v.base M.e
  have wn := wild_nonneg v.base M.e
  have inn := infinity_nonneg v.base
  set X := start T₂ M.q v + wild v.base M.e + α with hX
  have hX0 : 0 ≤ X := by linarith
  have e1 : N₂ * start T₂ M.q v ≤ N₂ * X := mul_le_mul_of_nonneg_left (by linarith) hN₂
  have e2 : G₀ * infinity v.base ≤ G₀ * X := mul_le_mul_of_nonneg_left (by linarith) hG₀
  have e3 : (N₂ + G₀ + 21) * X = N₂ * X + G₀ * X + 21 * X := by ring
  have e5 : 0 ≤ G₀ * X := mul_nonneg hG₀ hX0
  have e6 : 0 ≤ N₂ * X := mul_nonneg hN₂ hX0
  have harch : v.arch G₀ = G₀ * infinity v.base := by
    unfold Emb.arch infinity
    split <;> simp
  set a := N₂ * start T₂ M.q v with ha_def
  have ha : 0 ≤ a := mul_nonneg hN₂ st
  -- the Taylor expansion of the centre
  have B1 : Bill (rootOrders M U) v.base v.cHom (fun _ => s) 0 (a + v.arch G₀)
      (U.baseSeries M.q c) := by
    refine bill_reorder (bill_of_coeff (e := fun _ => 1) _ v 0 ha (by linarith) ?_ ?_) ?_
    · intro i hi
      simpa using (baseSeries_support U M.q c i hi).1
    · intro i hi
      refine (htb M v i).trans (exp_le_exp.mpr (le_of_eq ?_))
      rw [add_zero, depth_ones U a i (baseSeries_support U M.q c i hi).2]
      ring
    · intro i hi j hj
      cases j with
      | none => exact (baseSeries_support U M.q c i hi).2
      | some k => exact absurd rfl hj
  -- the arc
  have B2 : Bill (rootOrders M U) v.base v.cHom (fun _ => s) 0 (α + wild v.base M.e)
      (u.eval₂ HahnSeries.C (U.zRoot ^ (M.e : ℕ))) := by
    have k := bill_curveJ (none : U.Var) M.e (v := v.base) (σ := v.cHom) (u := u) (b := 0)
      (a := α + wild v.base M.e) (by linarith) (fun n => ?_)
    · rw [zero_add, rootOrder_none_eq] at k
      rw [zRoot_pow_eq]
      exact k.mono (fun _ => show 20 * (α + wild v.base M.e) ≤ s by linarith)
        (fun _ => show (0 : ℝ) ≤ s by linarith) le_rfl le_rfl
    · by_cases hn : n = 0
      · subst hn
        rw [h0, map_zero, norm_zero]
        exact (exp_pos _).le
      · rw [Emb.norm_cHom, zero_add]
        refine (hu n hn).trans (exp_le_exp.mpr ?_)
        have : 0 ≤ (n : ℝ) * wild v.base M.e := mul_nonneg (Nat.cast_nonneg _) wn
        linarith
  rw [vertexLine]
  refine B1.add B2 (fun hv => ?_) (fun _ => max_le (by linarith) (by linarith))
  have i1 : infinity v.base = 1 := by rw [hv, infinity_none]
  have e4 : (2 : ℝ) ≤ exp 1 := by linarith [add_one_le_exp (1 : ℝ)]
  calc exp (a + v.arch G₀) + exp (α + wild v.base M.e)
      ≤ exp (s - 1) + exp (s - 1) :=
        add_le_add (exp_le_exp.mpr (by linarith)) (exp_le_exp.mpr (by linarith))
    _ = 2 * exp (s - 1) := by ring
    _ ≤ exp 1 * exp (s - 1) := mul_le_mul_of_nonneg_right e4 (exp_pos _).le
    _ = exp s := by rw [← exp_add]; ring_nf

/-! ## One vertex -/

/-- **The prices at one vertex.** Every marking of the level at a vertex with centre `c` and arc
`u` has its line coordinate and its Taylor coefficients priced, as soon as the main slope
dominates `N` times the slope of the vertex. `N`, `T` depend only on `c` and the coordinates. -/
theorem vertex_lit [DecidableEq S.A] (U : Coords S) (c : S.A) :
    ∃ (N : ℝ) (T : Finset S.A), 0 ≤ N ∧ ∀ (M : MarkedChart S) (u : Polynomial qbar)
      (α : Airy qbar), Clear S.C c M.q → Pitch S.C c M.G M.e → u.coeff 0 = 0 →
      (c ∈ S.C.holes → u.coeff 1 = 1) →
      (∀ (v : Emb qbar) n, n ≠ 0 → v.abv (u.coeff n) ≤ exp (n * α v)) →
      ∀ w : Ink U.Var, (∀ v j, w.h v j = w.s v) →
      (∀ v, N * (start T M.q v + chord S.C c M.q v + fee v ((Nat.card M.G : qbar)⁻¹) +
        wild v.base M.e + α v) ≤ w.s v) →
      ∀ χ : M.F.A →+* Puiseux U.Var qbar, IsVertex M U c u χ →
        Spot w (rootOrders M U) χ ∧ Runs w (rootOrders M U) none χ := by
  let _ : DecidableEq (S.withVertex c).A := ‹DecidableEq S.A›
  obtain ⟨N₁, T₁, hN₁, hmb⟩ := (U.withVertex c).mixed_bound
  change Finset S.A at T₁
  obtain ⟨N₃, T₃, hN₃, hsp⟩ := spot_line U c
  refine ⟨25 * (N₁ + 1) + N₃, T₁ ∪ T₃, by positivity, ?_⟩
  intro M u α clear pitch h0 h1 hα w hw hs χ hχ
  have hwv (v : Emb qbar) : w.h v = fun _ => w.s v := funext (hw v)
  -- the slope of the vertex is dominated by the main slope
  have dom (v : Emb qbar) :
      25 * (N₁ * (start T₁ M.q v + chord S.C c M.q v + fee v ((Nat.card M.G : qbar)⁻¹)) +
        wild v.base M.e + α v) ≤ w.s v ∧
      N₃ * (start T₃ M.q v + wild v.base M.e + α v) ≤ w.s v := by
    have hY := hs v
    have s1 : start T₁ M.q v ≤ start (T₁ ∪ T₃) M.q v := start_mono Finset.subset_union_left
    have s3 : start T₃ M.q v ≤ start (T₁ ∪ T₃) M.q v := start_mono Finset.subset_union_right
    have s0 : 0 ≤ start T₁ M.q v := start_nn
    have s0' : 0 ≤ start T₃ M.q v := start_nn
    have c0 : 0 ≤ chord S.C c M.q v := chord_nn
    have f0 : 0 ≤ fee v ((Nat.card M.G : qbar)⁻¹) := PuiseuxBounds.toll ..
    have w0 := wild_nonneg v.base M.e
    have α0 := α.nonneg v
    set Y := start (T₁ ∪ T₃) M.q v + chord S.C c M.q v + fee v ((Nat.card M.G : qbar)⁻¹) +
      wild v.base M.e + α v with hYdef
    have Y0 : 0 ≤ Y := by linarith
    have i1 : N₁ * (start T₁ M.q v + chord S.C c M.q v + fee v ((Nat.card M.G : qbar)⁻¹)) ≤
        N₁ * Y := mul_le_mul_of_nonneg_left (by linarith) hN₁
    have i2 : 0 ≤ N₃ * Y := mul_nonneg hN₃ Y0
    have i3 : N₃ * (start T₃ M.q v + wild v.base M.e + α v) ≤ N₃ * Y :=
      mul_le_mul_of_nonneg_left (by linarith) hN₃
    have i4 : 0 ≤ N₁ * Y := mul_nonneg hN₁ Y0
    have e : (25 * (N₁ + 1) + N₃) * Y = 25 * (N₁ * Y) + 25 * Y + N₃ * Y := by ring
    constructor <;> linarith
  constructor
  · -- the line coordinate
    intro v
    rw [hwv v, show Jet.coord S.C M.F = algebraMap S.C.B M.F.A S.C.w from rfl, hχ.line]
    exact hsp M u v (α v) (w.s v) (α.nonneg v) h0 (hα v) (dom v).2
  · -- the chart at the vertex, with the root order of the vertex
    let e' : ℕ+ := if c ∈ S.C.holes then M.e else 1
    have pitch' : Pitch S.C c M.G e' := fun hc => by simpa [e', hc] using pitch hc
    let Mc := M.atVertex c clear e' pitch'
    obtain ⟨L⟩ := Mc.nonempty_roomLift (U.withVertex c)
    let χ₀ : M.F.A →+* Puiseux U.Var qbar := L.marking
    have hmix := (isMixed_atVertex_iff M U c clear e' pitch' χ₀).mp L.isMixed
    have dvd : (e' : ℕ) ∣ (M.e : ℕ) := by
      by_cases hc : c ∈ S.C.holes
      · simp [e', hc]
      · simp [e', hc]
    obtain ⟨P⟩ := thread_exists (none : U.Var) M.e (cusp := c ∈ S.C.holes) (r := e') (u := u)
      (fun hc => by simp [e', hc]) (fun hc => by simp [e', hc]) h0 h1
    -- no pole in the root variable at an ordinary vertex
    have reg (y : M.F.A) : Regular (c ∈ S.C.holes) none (χ₀ y) := by
      intro nc i hi
      obtain ⟨f, n, hn, hcoef, -⟩ := L.sweep y
      have h : (0 : ℤ) ≤ i none + (Pi.single none (n : ℤ) : U.Var → ℤ) none :=
        pole_of_sweep hcoef i hi none
      rw [Pi.single_eq_same, hn nc, Nat.cast_zero, add_zero] at h
      exact h
    -- a vertex marking with a Taylor slide, through the thread
    obtain ⟨χ', t, hb', hl', ht, hst⟩ := Thread.exists_slide (β := ⇑(U.baseSeries M.q)) (c := c)
      (fun x i hi => (baseSeries_support U M.q x i hi).2) hmix.1
      (by rw [hmix.2, zRoot_pow_eq]) reg P
    have hv' : IsVertex M U c u χ' := ⟨hb', by rw [hl', vertexLine, zRoot_pow_eq]⟩
    -- every vertex marking is a translate of it
    obtain ⟨g, rfl⟩ := MarkedChart.exists_push_eq_of M U (y := χ') (z := χ)
      (fun x => by rw [hv'.base, hχ.base]) (by rw [hv'.line, hχ.line])
    refine Runs.push ⟨t, ht, fun y => ?_⟩ g
    obtain ⟨f, n, -, hcoef, -⟩ := L.sweep y
    obtain ⟨B, V, hB, hbound⟩ := hmb Mc y
    -- the slope of the vertex
    let ρ : Emb qbar → ℝ := fun v => Mc.mixedRate N₁ T₁ v
    have ρ0 (v : Emb qbar) : 0 ≤ ρ v := Mc.mixedRate_nonneg hN₁ T₁ v
    let a : Airy qbar := ⟨fun v => ρ v + wild v.base M.e + α v,
      fun v => add_nonneg (add_nonneg (ρ0 v) (wild_nonneg ..)) (α.nonneg v),
      ((Mc.budget_mixedRate hN₁ T₁).light.add
        (Emb.light.comp_base (LocalEstimates.Facet.hasSum_wild M.e).summable)).add α.light⟩
    -- the offset of (20.1)
    let b : Emb qbar → ℝ := fun v =>
      B * (start V M.q v + chord S.C c M.q v + ρ v / ((e' : ℕ) : ℝ))
    have b0 (v : Emb qbar) : 0 ≤ b v := mul_nonneg hB (add_nonneg (add_nonneg start_nn chord_nn)
      (div_nonneg (ρ0 v) (Nat.cast_nonneg _)))
    have bl : Emb.light b := by
      refine Emb.light.const_mul ?_ B
      refine (budget_basic S.C c V M.q).light.add ?_
      have := (Mc.budget_mixedRate hN₁ T₁).light.const_mul (((e' : ℕ) : ℝ)⁻¹)
      simpa only [div_eq_inv_mul] using this
    let G : ℝ := geo (rootOrder (none : U.Var) e') fun _ => 1
    have G0 : 0 ≤ G := geo_nonneg _ fun _ => zero_lt_one
    let o : Airy qbar := ⟨fun v => b v + v.arch G + 25 * n * a v,
      fun v => add_nonneg (add_nonneg (b0 v) (v.arch_nonneg G0))
        (mul_nonneg (by positivity) (a.nonneg v)),
      (bl.add (Emb.light_arch G)).add (a.light.const_mul (25 * n))⟩
    refine ⟨n, o, fun v k => ?_⟩
    rw [hst y, hwv v, ← pinJ_none_eq M U, ← rootOrder_none_eq M U]
    -- the coefficients of the mixed marking at the vertex
    have H : Bill (rootOrder (none : U.Var) e') v.base v.cHom (fun _ => a v) (pinJ none e' n)
        (b v + v.arch G) (χ₀ y) := by
      refine bill_of_coeff (χ₀ y) v (pinJ none e' n) (ρ0 v) ?_ ?_ ?_
      · show ρ v + infinity v.base ≤ ρ v + wild v.base M.e + α v
        linarith [infinity_le_wild v.base M.e, α.nonneg v]
      · intro i hi j
        have h : (0 : ℤ) ≤ i j + (Pi.single none (n : ℤ) : U.Var → ℤ) j :=
          pole_of_sweep hcoef i hi j
        show (0 : ℤ) ≤ i j + (Pi.single none ((e' : ℤ) * n) : U.Var → ℤ) j
        cases j with
        | none =>
          rw [Pi.single_eq_same] at h ⊢
          have : (n : ℤ) ≤ (e' : ℤ) * n :=
            le_mul_of_one_le_left (Nat.cast_nonneg _) (by have := e'.pos; omega)
          linarith
        | some k =>
          rw [Pi.single_eq_of_ne (Option.some_ne_none k)] at h ⊢
          exact h
      · intro i _
        refine (hbound L v i).trans (exp_le_exp.mpr ?_)
        simp only [depth_add_right, depth_pinJ, depth_rootOrder_const]
        have : 0 ≤ ρ v * n := mul_nonneg (ρ0 v) (Nat.cast_nonneg _)
        change b v + ρ v * U.mixedWeight e' i ≤ b v + (ρ v * U.mixedWeight e' i + ρ v * n)
        linarith
    -- the Taylor shift and the re-spelling through the arc
    have hr : wild v.base e' ≤ a v := (wild_dvd M.e.ne_zero dvd v.base).trans
      (show wild v.base M.e ≤ ρ v + wild v.base M.e + α v by linarith [ρ0 v, α.nonneg v])
    have he : wild v.base M.e ≤ a v :=
      show wild v.base M.e ≤ ρ v + wild v.base M.e + α v by linarith [ρ0 v, α.nonneg v]
    have hu : ∀ m, ‖v.cHom (u.coeff m)‖ ≤ exp (a v * m) := by
      intro m
      by_cases hm : m = 0
      · subst hm
        rw [h0, map_zero, norm_zero]
        exact (exp_pos _).le
      · rw [Emb.norm_cHom]
        refine (hα v m hm).trans (exp_le_exp.mpr ?_)
        show (m : ℝ) * α v ≤ (ρ v + wild v.base M.e + α v) * m
        have := mul_nonneg (add_nonneg (ρ0 v) (wild_nonneg v.base M.e)) (Nat.cast_nonneg m)
        linarith
    have h25 : 25 * a v ≤ w.s v := (dom v).1
    have h20 : 20 * a v ≤ w.s v := by linarith [a.nonneg v]
    have R := P.rate (reg y) H hr he hu k h20 (w.s.nonneg v) (Or.inl h20)
    have hupd : Function.update (fun _ : U.Var => w.s v) none (w.s v) = fun _ => w.s v := by
      funext j
      by_cases hj : j = none
      · subst hj
        simp
      · simp [Function.update_of_ne hj]
    rw [hupd] at R
    refine R.mono_b ?_
    show b v + v.arch G + 25 * a v * n + 25 * a v * k ≤ b v + v.arch G + 25 * n * a v + w.s v * k
    have := mul_le_mul_of_nonneg_right h25 (Nat.cast_nonneg k : (0 : ℝ) ≤ k)
    linarith

/-! ## The route -/

variable {L : Type}

/-- The vertices of a route fit the chart `M`: every centre is clear of the other punctures at
the centre of `M`, the order of the group divides `e` at a cusp vertex (needed for the room of
the chart at that vertex, openai/math's `Pitch`; automatic when the vertex `S.c` of the chart is
a cusp), the arcs have no constant term, and at a cusp vertex the arc has linear term one. -/
structure Route.Fit (M : MarkedChart S) (r : Route S L) : Prop where
  /-- Every centre avoids the other punctures at the centre of the chart. -/
  clear (i : Fin (r.n + 1)) : Clear S.C (r.centre i) M.q
  /-- At a cusp vertex the order of the group divides the root order `e`. -/
  pitch (i : Fin (r.n + 1)) : Pitch S.C (r.centre i) M.G M.e
  /-- The arcs have no constant term. -/
  zero (i : Fin (r.n + 1)) : (r.arc i).coeff 0 = 0
  /-- At a cusp vertex the arc has linear term one. -/
  one (i : Fin (r.n + 1)) : r.centre i ∈ S.C.holes → (r.arc i).coeff 1 = 1

/-- **The prices of the vertex markings of a route** (`trchoice.tex` §23.1 item 1). There are a
constant `K` and a finite set `T` of functions, depending only on the bottom data, the
coordinates and the route, such that for every marked chart `M` that the route fits, one `Ink`
prices every tuple of vertex markings (`Lit`). Its main slope is `K` times the sum of
openai/math's `start` at the centre, the `chord` terms at all vertex centres, the `fee` of
`|G|⁻¹`, the binomial cost `wild v e` and the `arcSlope` of the arcs; all variables have the
main slope. -/
theorem lit_route [DecidableEq S.A] (U : Coords S) (r : Route S L) :
    ∃ (K : ℝ) (T : Finset S.A), 1 ≤ K ∧ ∀ M : MarkedChart S, r.Fit M →
      ∃ w : Ink U.Var,
        (∀ v, w.s v = K * (start T M.q v + ∑ i, chord S.C (r.centre i) M.q v +
          fee v ((Nat.card M.G : qbar)⁻¹) + wild v.base M.e + arcSlope r.arc v)) ∧
        (∀ v j, w.h v j = w.s v) ∧ ∀ γ : r.Markings M U, Lit w r γ := by
  choose N T hN H using fun i => vertex_lit U (r.centre i)
  have hK : 1 ≤ 1 + ∑ i, N i := le_add_of_nonneg_right (Finset.sum_nonneg fun i _ => hN i)
  refine ⟨1 + ∑ i, N i, Finset.univ.biUnion T, hK, fun M hr => ?_⟩
  set K := 1 + ∑ i, N i with hKdef
  let R : Emb qbar → ℝ := fun v => start (Finset.univ.biUnion T) M.q v +
    ∑ i, chord S.C (r.centre i) M.q v + fee v ((Nat.card M.G : qbar)⁻¹) + wild v.base M.e +
    arcSlope r.arc v
  have R0 (v : Emb qbar) : 0 ≤ R v :=
    add_nonneg (add_nonneg (add_nonneg (add_nonneg start_nn
      (Finset.sum_nonneg fun _ _ => chord_nn)) (PuiseuxBounds.toll ..)) (wild_nonneg ..))
      (arcSlope_nonneg ..)
  have Rl : Emb.light R := by
    have hst : Emb.light fun v : Emb qbar => start (Finset.univ.biUnion T) M.q v :=
      (Emb.light_arch 1).add (Emb.light_sum fun x _ => (budget_toll (M.q x)).light)
    have hch : Emb.light fun v : Emb qbar => ∑ i, chord S.C (r.centre i) M.q v :=
      Emb.light_sum fun i _ => Emb.light_sum fun d _ => (budget_toll _).light
    exact (((hst.add hch).add (budget_toll _).light).add
      (Emb.light.comp_base (LocalEstimates.Facet.hasSum_wild M.e).summable)).add
      (light_arcSlope r.arc)
  have wR (v : Emb qbar) : infinity v.base ≤ R v := by
    have := infinity_le_wild v.base M.e
    have : 0 ≤ start (Finset.univ.biUnion T) M.q v + ∑ i, chord S.C (r.centre i) M.q v +
        fee v ((Nat.card M.G : qbar)⁻¹) :=
      add_nonneg (add_nonneg start_nn (Finset.sum_nonneg fun _ _ => chord_nn))
        (PuiseuxBounds.toll ..)
    have := arcSlope_nonneg r.arc v
    show _ ≤ start (Finset.univ.biUnion T) M.q v + ∑ i, chord S.C (r.centre i) M.q v +
      fee v ((Nat.card M.G : qbar)⁻¹) + wild v.base M.e + arcSlope r.arc v
    linarith
  let α : Airy qbar := ⟨arcSlope r.arc, arcSlope_nonneg r.arc, light_arcSlope r.arc⟩
  let s : Airy qbar := ⟨fun v => K * R v, fun v => mul_nonneg (by linarith) (R0 v),
    Rl.const_mul K⟩
  let w : Ink U.Var :=
    { s := s
      h := fun v _ => s v
      h_nonneg := fun v _ => s.nonneg v
      hs := fun _ _ => le_rfl
      lamp := fun v => (wR v).trans (le_mul_of_one_le_left (R0 v) hK) }
  refine ⟨w, fun v => rfl, fun v j => rfl, fun γ i => ?_⟩
  refine H i M (r.arc i) α (hr.clear i) (hr.pitch i) (hr.zero i) (hr.one i)
    (fun v n hn => abv_coeff_le r.arc v i n hn) w (fun v j => rfl) (fun v => ?_) (γ i).1 (γ i).2
  -- the slope of each vertex is dominated by the slope of the route
  have s1 : start (T i) M.q v ≤ start (Finset.univ.biUnion T) M.q v :=
    start_mono (Finset.subset_biUnion_of_mem T (Finset.mem_univ i))
  have c1 : chord S.C (r.centre i) M.q v ≤ ∑ j, chord S.C (r.centre j) M.q v :=
    Finset.single_le_sum (f := fun j => chord S.C (r.centre j) M.q v) (fun _ _ => chord_nn)
      (Finset.mem_univ i)
  have hle : start (T i) M.q v + chord S.C (r.centre i) M.q v +
      fee v ((Nat.card M.G : qbar)⁻¹) + wild v.base M.e + α v ≤ R v := by
    show _ ≤ start (Finset.univ.biUnion T) M.q v + ∑ i, chord S.C (r.centre i) M.q v +
      fee v ((Nat.card M.G : qbar)⁻¹) + wild v.base M.e + arcSlope r.arc v
    change _ + arcSlope r.arc v ≤ _
    linarith
  have hNK : N i ≤ K :=
    (Finset.single_le_sum (fun j _ => hN j) (Finset.mem_univ i)).trans (le_add_of_nonneg_left
      zero_le_one)
  have h0 : 0 ≤ start (T i) M.q v + chord S.C (r.centre i) M.q v +
      fee v ((Nat.card M.G : qbar)⁻¹) + wild v.base M.e + α v :=
    add_nonneg (add_nonneg (add_nonneg (add_nonneg start_nn chord_nn) (PuiseuxBounds.toll ..))
      (wild_nonneg ..)) (α.nonneg v)
  exact (mul_le_mul_of_nonneg_left hle (hN i)).trans
    (mul_le_mul_of_nonneg_right hNK (R0 v))

end

end SectionConjecture.LogBound.MovingGates
