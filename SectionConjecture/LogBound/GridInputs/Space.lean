import SectionConjecture.LogBound.GridInputs.Assembly
import OAI.NumberTheory.Transcendence.PeriodBounds.SweepEstimates.PathRepresentatives
import OAI.NumberTheory.Transcendence.PeriodBounds.SweepEstimates.SlowClassProofs

/-!
# The space `𝒫` of slow nodes

[A, §G.6, lines 12923–12947]. On slow nodes the shifted defects in
macroscopic units define an extended pseudodistance `ρ`. Keeping the
nodes at finite distance from the clamped marker and identifying
points at distance zero gives a metric space `𝒫`. The operation `ℛ`
of §G.5 preserves the kept nodes and does not increase the sum of the
two distances, so it descends to `𝒫`.

The construction of `𝒫` from these laws is `cabin`; it is exact in
the sense of `Cabin.Exact` (`cabin_exact`).
-/

namespace SectionConjecture.LogBound.GridInputs

noncomputable section

open Filter Topology OAI.NumberTheory.Transcendence
open PeriodBounds LimitStates Schanuel.MovingFlags
open CuspComparison SurfaceMetric SweepEstimates
open scoped ENNReal

private local instance : OriginalSpaceLaws := OriginalSpaceLaws.holds
private local instance : Arena.Facts := Arena.Facts.holds
private local instance : Digit := ⟨2, Nat.prime_two⟩
private local instance : StateLaws := StateLaws.holds
private local instance : FullBandLaws := FullBandLaws.holds
private local instance : Compass := Compass.holds
private local instance : Aura := Aura.holds
private local instance : Vec.Meter := Vec.Meter.holds
private local instance (Z : ThermalSequence ℕ) (i : ℕ) : (Z.B.arena i).Spry :=
  inferInstanceAs (Z.fuel i).A.Spry

/-! ## The space `𝒫` from its laws -/

section Construction

variable {α : Type} {B : Batch α} [B.VanishingBatch]

/-- The laws of [A, §G.6, lines 12933–12947] and of the proof of
Lemma G.7 (`lem:heat-paths`) that the construction of `𝒫` and of the
map induced by `ℛ` uses: self-defects of slow nodes vanish, `δ` obeys
the triangle inequality, the clamped marker is kept, `ℛ` keeps kept
nodes, and `ℛ` does not increase the sum of the two `ρ` distances. -/
structure Laws (o : Oven B) : Prop where
  self {x : Stick B} : o.Slow x → o.gap x x = 0
  triangle {x y z : Stick B} : o.Slow x → o.Slow y → o.Slow z →
    o.gap x z ≤ o.gap x y + o.gap y z
  marker : o.Kept (o.pinch (wick B))
  kept {x y : Stick B} : o.Kept x → o.Kept y → o.Kept (o.R (x, y)).1 ∧ o.Kept (o.R (x, y)).2
  contract {x y x' y' : Stick B} : o.Kept x → o.Kept y → o.Kept x' → o.Kept y' →
    o.gapDist (o.R (x, y)).1 (o.R (x', y')).1 + o.gapDist (o.R (x, y)).2 (o.R (x', y')).2 ≤
      o.gapDist x x' + o.gapDist y y'

namespace Laws

variable {o : Oven B} (hl : Laws o)
include hl

theorem gapDist_self {x : Stick B} (hx : o.Slow x) : o.gapDist x x = 0 := by
  simp [Oven.gapDist, hl.self hx]

omit hl [B.VanishingBatch] in
theorem gapDist_comm (x y : Stick B) : o.gapDist x y = o.gapDist y x := add_comm _ _

theorem gapDist_triangle {x y z : Stick B} (hx : o.Slow x) (hy : o.Slow y) (hz : o.Slow z) :
    o.gapDist x z ≤ o.gapDist x y + o.gapDist y z := by
  unfold Oven.gapDist
  calc o.gap x z + o.gap z x ≤ (o.gap x y + o.gap y z) + (o.gap z y + o.gap y x) :=
        add_le_add (hl.triangle hx hy hz) (hl.triangle hz hy hx)
    _ = o.gap x y + o.gap y x + (o.gap y z + o.gap z y) := by ring

theorem gapDist_ne_top {x y : Stick B} (hx : o.Kept x) (hy : o.Kept y) :
    o.gapDist x y ≠ ⊤ := by
  refine ne_top_of_le_ne_top ?_ (hl.gapDist_triangle hx.toSlow hl.marker.toSlow hy.toSlow)
  rw [gapDist_comm _ y]
  exact ENNReal.add_ne_top.mpr ⟨hx.near.ne, hy.near.ne⟩

/-- The two outputs of `ℛ` at distance zero for inputs at distance zero. -/
theorem descends {x y x' y' : Stick B} (hx : o.Kept x) (hy : o.Kept y) (hx' : o.Kept x')
    (hy' : o.Kept y') (ex : o.gapDist x x' = 0) (ey : o.gapDist y y' = 0) :
    o.gapDist (o.R (x, y)).1 (o.R (x', y')).1 = 0 ∧
      o.gapDist (o.R (x, y)).2 (o.R (x', y')).2 = 0 := by
  have h := hl.contract hx hy hx' hy'
  rw [ex, ey, add_zero, nonpos_iff_eq_zero, add_eq_zero] at h
  exact h

end Laws

/-- Kept representatives, with the pseudodistance `ρ`. -/
structure Node (o : Oven B) (_ : Laws o) : Type 1 where
  /-- The representative. -/
  val : Stick B
  kept : o.Kept val

namespace Node

variable {o : Oven B} {hl : Laws o}

/-- `ρ` as an extended pseudodistance on kept representatives. -/
@[instance_reducible]
def emetric (hl : Laws o) : PseudoEMetricSpace (Node o hl) where
  edist x y := o.gapDist x.val y.val
  edist_self x := hl.gapDist_self x.kept.toSlow
  edist_comm x y := Laws.gapDist_comm _ _
  edist_triangle x y z := hl.gapDist_triangle x.kept.toSlow y.kept.toSlow z.kept.toSlow

instance : PseudoMetricSpace (Node o hl) :=
  @PseudoEMetricSpace.toPseudoMetricSpace _ (emetric hl) fun x y =>
    hl.gapDist_ne_top x.kept y.kept

theorem edist_eq (x y : Node o hl) : edist x y = o.gapDist x.val y.val := rfl

end Node

/-- The space `𝒫`: kept representatives up to distance zero. -/
abbrev Space (o : Oven B) (hl : Laws o) : Type 1 := SeparationQuotient (Node o hl)

namespace Space

variable {o : Oven B} (hl : Laws o)

/-- The projection to `𝒫`, sending nonrepresentatives to the marker. -/
def send (x : Stick B) : Space o hl := by
  classical exact if hx : o.Kept x then SeparationQuotient.mk (Node.mk x hx : Node o hl)
  else SeparationQuotient.mk (Node.mk _ hl.marker : Node o hl)

/-- A representative of a point of `𝒫`. -/
def out (v : Space o hl) : Node o hl :=
  Function.surjInv SeparationQuotient.surjective_mk v

theorem send_kept {x : Stick B} (hx : o.Kept x) :
    send hl x = SeparationQuotient.mk (Node.mk x hx : Node o hl) := by
  simp [send, hx]

theorem send_out (v : Space o hl) : send hl (out hl v).val = v := by
  rw [send_kept hl (out hl v).kept]
  exact Function.surjInv_eq SeparationQuotient.surjective_mk v

theorem edist_send {x y : Stick B} (hx : o.Kept x) (hy : o.Kept y) :
    edist (send hl x) (send hl y) = o.gapDist x y := by
  rw [send_kept hl hx, send_kept hl hy, SeparationQuotient.edist_mk]
  rfl

theorem send_eq_iff {x y : Stick B} (hx : o.Kept x) (hy : o.Kept y) :
    send hl x = send hl y ↔ o.gapDist x y = 0 := by
  rw [← edist_send hl hx hy, edist_eq_zero]

/-- The map induced by `ℛ` on pairs of points of `𝒫`. -/
def step (v : Space o hl × Space o hl) : Space o hl × Space o hl :=
  let z := o.R ((out hl v.1).val, (out hl v.2).val)
  (send hl z.1, send hl z.2)

end Space

/-- The space `𝒫` with its projection and the map induced by `ℛ`. -/
def cabin (o : Oven B) (hl : Laws o) : Cabin o where
  P := Space o hl
  send := Space.send hl
  step := Space.step hl

/-- [A, §G.6, lines 12933–12947]. The construction is exactly `𝒫`. -/
theorem cabin_exact (o : Oven B) (hl : Laws o) : (cabin o hl).Exact where
  dist hx hy := Space.edist_send hl hx hy
  onto v := ⟨_, (Space.out hl v).kept, Space.send_out hl v⟩
  map {x y} hx hy := by
    refine ⟨(hl.kept hx hy).1, (hl.kept hx hy).2, ?_⟩
    have ex : o.gapDist (Space.out hl (Space.send hl x)).val x = 0 :=
      (Space.send_eq_iff hl (Space.out hl _).kept hx).mp (Space.send_out hl _)
    have ey : o.gapDist (Space.out hl (Space.send hl y)).val y = 0 :=
      (Space.send_eq_iff hl (Space.out hl _).kept hy).mp (Space.send_out hl _)
    have d := hl.descends (Space.out hl _).kept (Space.out hl _).kept hx hy ex ey
    have k := hl.kept (Space.out hl (Space.send hl x)).kept (Space.out hl (Space.send hl y)).kept
    exact Prod.ext ((Space.send_eq_iff hl k.1 (hl.kept hx hy).1).mpr d.1)
      ((Space.send_eq_iff hl k.2 (hl.kept hx hy).2).mpr d.2)

end Construction

/-! ## Ultralimits of shifted defects -/

section Limits

variable {α : Type} {U : Ultrafilter α}

theorem tendsto_limUnder (f : α → ℝ≥0∞) : Tendsto f U (𝓝 (limUnder (U : Filter α) f)) := by
  obtain ⟨x, -, hx⟩ := isCompact_univ.ultrafilter_le_nhds (U.map f) (by simp)
  rw [Ultrafilter.coe_map] at hx
  exact tendsto_nhds_limUnder ⟨x, hx⟩

theorem limUnder_mono {f g : α → ℝ≥0∞} (h : ∀ᶠ i in U, f i ≤ g i) :
    limUnder (U : Filter α) f ≤ limUnder (U : Filter α) g :=
  le_of_tendsto_of_tendsto (tendsto_limUnder f) (tendsto_limUnder g) h

theorem limUnder_add (f g : α → ℝ≥0∞) :
    limUnder (U : Filter α) (fun i => f i + g i) =
      limUnder (U : Filter α) f + limUnder (U : Filter α) g :=
  tendsto_nhds_unique (tendsto_limUnder _) ((tendsto_limUnder f).add (tendsto_limUnder g))

theorem limUnder_eq {f : α → ℝ≥0∞} {c : ℝ≥0∞} (h : Tendsto f U (𝓝 c)) :
    limUnder (U : Filter α) f = c :=
  tendsto_nhds_unique (tendsto_limUnder f) h

end Limits

/-- The ultralimit of the shifted defect at shift `s` in macroscopic
units, as in the definition of `Oven.gap`. -/
def shiftLim {α : Type} {B : Batch α} (o : Oven B) (s : ℝ) (x y : Stick B) : ℝ≥0∞ :=
  limUnder (B.U : Filter α) fun i => (x i).Ds s (y i) / ENNReal.ofReal (o.r i)

theorem gap_eq {α : Type} {B : Batch α} (o : Oven B) (x y : Stick B) :
    o.gap x y = ⨆ s : ℝ, ⨆ _ : 0 < s, shiftLim o s x y := rfl

theorem shiftLim_anti {α : Type} {B : Batch α} [B.VanishingBatch] (o : Oven B) {r s : ℝ}
    (hr : 0 ≤ r) (hrs : r ≤ s) (x y : Stick B) : shiftLim o s x y ≤ shiftLim o r x y :=
  limUnder_mono (.of_forall fun _ =>
    ENNReal.div_le_div_right (StateSpace.Ds_anti hr hrs _ _) _)

theorem shiftLim_le_gap {α : Type} {B : Batch α} (o : Oven B) {s : ℝ} (hs : 0 < s)
    (x y : Stick B) : shiftLim o s x y ≤ o.gap x y :=
  le_iSup₂ (f := fun s (_ : 0 < s) => shiftLim o s x y) s hs

/-- Two antitone families of shifted limits: the suprema over positive
shifts can be taken together. -/
theorem gap_add_le {α : Type} {B : Batch α} [B.VanishingBatch] (o o' : Oven B)
    {x y x' y' : Stick B} {c : ℝ≥0∞}
    (h : ∀ s, 0 < s → shiftLim o s x y + shiftLim o' s x' y' ≤ c) :
    o.gap x y + o'.gap x' y' ≤ c := by
  rw [gap_eq, gap_eq]
  refine ENNReal.iSup_add_iSup_le fun s t => ?_
  by_cases hs : 0 < s <;> by_cases ht : 0 < t
  · rw [iSup_pos hs, iSup_pos ht]
    refine le_trans (add_le_add (shiftLim_anti o (lt_min hs ht).le (min_le_left s t) x y)
      (shiftLim_anti o' (lt_min hs ht).le (min_le_right s t) x' y')) (h _ (lt_min hs ht))
  · rw [iSup_pos hs, iSup_neg ht, bot_eq_zero, add_zero]
    exact le_self_add.trans (h s hs)
  · rw [iSup_neg hs, iSup_pos ht, bot_eq_zero, zero_add]
    exact le_add_self.trans (h t ht)
  · simp [iSup_neg hs, iSup_neg ht]

/-! ## The setting of §G.6 -/

/-- The hypotheses of [A, §G.6] on a thermal sequence and an
activation, at the stop parameter `C`, with the successful choice of
stops of §G.5. -/
structure Setting (C : ℝ) (Z : ThermalSequence ℕ) (a : Activation Z.B) : Prop where
  actual : Z.Actual a
  traced : a.TracedActivation Z.K CuspComparison.bound
  theta : ∃ R : LevelThreeModel, a.Theta Z.K R.p
  ready : (Oven.mk Z.K C).Ready a

/-- [A, §G.5]. Every large stop parameter is a successful choice. -/
theorem setting : ∀ᶠ C in atTop, ∀ (Z : ThermalSequence ℕ) (a : Activation Z.B), Z.Actual a →
    a.TracedActivation Z.K CuspComparison.bound →
    (∃ R : LevelThreeModel, a.Theta Z.K R.p) → Setting C Z a := by
  filter_upwards [Oven.threshold (CuspComparison.bound Therm.unit)] with C hC
  exact fun Z a h₁ h₂ h₃ => ⟨h₁, h₂, h₃, hC rfl Z.B Z.K a h₂⟩

namespace Setting

variable {C : ℝ} {Z : ThermalSequence ℕ} {a : Activation Z.B} (h : Setting C Z a)

/-- The oven `(K, C)`. -/
abbrev o (_ : Setting C Z a) : Oven Z.B := Oven.mk Z.K C

/-- The data of §G.5 for the canonical gauge. -/
def pilot : Pilot h.o Vec.gauge a :=
  ⟨Vec.Meter.canonical, _, h.traced, h.theta.choose, h.theta.choose_spec, h.ready.1⟩

/-- Slow nodes are good. -/
theorem good {x : Stick Z.B} (hx : h.o.Slow x) : x.Good :=
  ⟨.of_forall fun i => (hx.clamped i).localized (h.pilot.high i),
    .of_forall fun i => (hx.clamped i).maxwell⟩

/-- The ultralimit of a shifted defect in macroscopic units is the
macroscopic shifted defect, when the latter is a real number. -/
theorem shiftLim_iff {x y : Stick Z.B} (hx : h.o.Slow x) (hy : h.o.Slow y) {s : ℝ}
    (hs : 0 ≤ s) {c : ℝ} (hc : 0 ≤ c) :
    shiftLim h.o s x y = ENNReal.ofReal c ↔ x.obj.Dshift s y.obj = algebraMap ℝ _ c := by
  have gx := h.good hx
  have gy := h.good hy
  rw [← gx.shows.Dshift gy.shows hs, BandFamily.Dshift, h.pilot.scale]
  have eq : (fun i => (x i).Ds s (y i) / ENNReal.ofReal (h.o.r i)) =
      fun i => ENNReal.ofReal (((x i).Ds s (y i)).toReal / h.o.r i) := by
    funext i
    rw [ENNReal.ofReal_div_of_pos (h.pilot.rp i), ENNReal.ofReal_toReal
      (StateSpace.Ds_lt_top hs ((hx.clamped i).localized (h.pilot.high i))
        ((hy.clamped i).localized (h.pilot.high i))).ne]
  unfold shiftLim
  rw [eq]
  constructor
  · intro e
    have t := tendsto_limUnder (U := Z.B.U)
      (fun i => ENNReal.ofReal (((x i).Ds s (y i)).toReal / h.o.r i))
    rw [e] at t
    have t' := (ENNReal.tendsto_toReal ENNReal.ofReal_ne_top).comp t
    rw [ENNReal.toReal_ofReal hc] at t'
    refine t'.congr fun i => ?_
    exact ENNReal.toReal_ofReal (div_nonneg ENNReal.toReal_nonneg (h.pilot.rp i).le)
  · intro t
    exact limUnder_eq (by simpa using ENNReal.tendsto_ofReal t)

/-- `δ` is at most the macroscopic defect. -/
theorem gap_le {x y : Stick Z.B} (hx : h.o.Slow x) (hy : h.o.Slow y) {c : ℝ} (hc : 0 ≤ c)
    (e : x.obj.D y.obj = algebraMap ℝ _ c) : h.o.gap x y ≤ ENNReal.ofReal c :=
  iSup₂_le fun _ hs => (shiftLim_anti h.o le_rfl hs.le x y).trans
    ((h.shiftLim_iff hx hy le_rfl hc).mpr ((FullBand.Dshift_zero ..).trans e)).le

/-- Vanishing `δ` means vanishing shifted defects at every positive
shift. -/
theorem Dshift_of_gap {x y : Stick Z.B} (hx : h.o.Slow x) (hy : h.o.Slow y)
    (e : h.o.gap x y = 0) {s : ℝ} (hs : 0 < s) : x.obj.Dshift s y.obj = 0 := by
  have := (h.shiftLim_iff hx hy hs.le le_rfl).mp (by
    rw [ENNReal.ofReal_zero]
    exact le_antisymm ((shiftLim_le_gap h.o hs x y).trans e.le) bot_le)
  rwa [map_zero] at this

/-- **Needs further decomposition.** [A, §G.6, lines 12933–12938],
with §E.6 (`sec:E6`). Self-defects of slow nodes vanish in
macroscopic units. -/
theorem gap_self {x : Stick Z.B} (hx : h.o.Slow x) : h.o.gap x x = 0 := by
  rw [gap_eq]
  refine le_antisymm (iSup₂_le fun s hs => ?_) bot_le
  have t : Tendsto (fun i => ENNReal.ofReal (1 / h.o.r i)) Z.B.U (𝓝 0) := by
    rw [← ENNReal.ofReal_zero]
    exact ENNReal.tendsto_ofReal (tendsto_const_nhds.div_atTop h.o.tends)
  refine (limUnder_mono (.of_forall fun i => ?_)).trans (limUnder_eq t).le
  rw [ENNReal.ofReal_div_of_pos (h.pilot.rp i), ENNReal.ofReal_one]
  exact ENNReal.div_le_div_right (defect_self (hx.clamped i).maxwell ((hx.clamped i).localized (h.pilot.high i)) hs.le) _

/-- The clamped marker is kept. -/
theorem marker : h.o.Kept (h.o.pinch (wick Z.B)) := by
  have hm : h.o.Slow (h.o.pinch (wick Z.B)) := by
    refine ⟨fun i => ⟨_, lantern_maxwell, rfl⟩, ?_⟩
    exact (h.pilot.together_of_eq (h.o.pinch_good Oven.wick_good) Oven.wick_good
      h.pilot.wick_eq).close
  refine ⟨hm, ?_⟩
  simp [Oven.gapDist, h.gap_self hm]

/-- **Needs further decomposition.** [A, §G.6, lines 12935–12937],
with §E.6 (`sec:E6`). The triangle inequality for `δ` on slow nodes,
by splitting a positive shift into two halves. -/
theorem gap_triangle (x y z : Stick Z.B) : h.o.gap x z ≤ h.o.gap x y + h.o.gap y z := by
  rw [gap_eq]
  refine iSup₂_le fun s hs => ?_
  refine le_trans ?_ (add_le_add (shiftLim_le_gap h.o (half_pos hs) x y)
    (shiftLim_le_gap h.o (half_pos hs) y z))
  unfold shiftLim
  rw [← limUnder_add]
  refine limUnder_mono (.of_forall fun i => ?_)
  rw [← ENNReal.add_div]
  refine ENNReal.div_le_div_right ?_ _
  have := StateSpace.Ds_triangle (half_pos hs).le (half_pos hs).le (x i) (y i) (z i)
  rwa [add_halves] at this

/-- **Needs further decomposition.** [A, §G.6, lines 12943–12944],
with (D8) (`eq:D8`). Slow nodes at vanishing macroscopic distance are
at `ρ` distance zero. -/
theorem gap_together {x y : Stick Z.B} (hx : h.o.Slow x) (hy : h.o.Slow y)
    (hxy : h.o.Together x y) : h.o.gapDist x y = 0 := by
  have one {x y : Stick Z.B} (hx : h.o.Slow x) (hy : h.o.Slow y) (hxy : h.o.Together x y) :
      h.o.gap x y = 0 := by
    have sq : x.obj.full.sq y.obj.full = 0 := by
      rw [FullBand.full_sq, (h.pilot.together (h.good hx) (h.good hy)).mp hxy, map_zero]
    rw [gap_eq]
    refine le_antisymm (iSup₂_le fun s hs => ?_) bot_le
    have d := Obj.le_def.mp (Obj.shift_le_of_sq_eq_zero sq hs)
    rw [FullBand.full_Dshift _ _ hs.le, Batch.below_zero] at d
    refine ((h.shiftLim_iff hx hy hs.le le_rfl).mpr ?_).le.trans ENNReal.ofReal_zero.le
    rw [d, map_zero]
  rw [Oven.gapDist, one hx hy hxy, one hy hx hxy.symm, add_zero]

/-- **Needs further decomposition.** [A, §G.6, lines 12945–12946],
with §F.8 (`sec:F8`, line 11139). Both entries of `S` are at finite
`ρ` distance from the clamped marker. -/
theorem seed_near : h.o.gapDist (h.o.seed a).1 (h.o.pinch (wick Z.B)) < ⊤ ∧
    h.o.gapDist (h.o.seed a).2 (h.o.pinch (wick Z.B)) < ⊤ := by
  have dim := h.pilot.dim
  have wm : (h.o.pinch (wick Z.B)).obj = Z.B.MC Therm.unit :=
    h.pilot.wick_eq.trans Pilot.wick_obj
  have w1 : (1 : ℝ) = Therm.unit.width := by simp [Therm.width_unit]
  have fin {x : Stick Z.B} (hx : h.o.Slow x) (hm : h.o.Slow (h.o.pinch (wick Z.B)))
      (e : Activation.Edge (Z.B.MC Therm.unit) x.obj) :
      h.o.gapDist x (h.o.pinch (wick Z.B)) < ⊤ := by
    refine (add_le_add (h.gap_le hx hm zero_le_one ?_) (h.gap_le hm hx le_rfl ?_)).trans_lt
      (by simp)
    · rw [wm, FullBand.D_of_le e.le, e.length, w1]
    · rw [wm, map_zero]
      exact FullBand.le_iff.mp e.le
  exact ⟨fin h.pilot.slow₁ h.marker.toSlow (h.pilot.seed1_eq ▸ dim.minus_edge),
    fin h.pilot.slow₂ h.marker.toSlow (h.pilot.seed2_eq ▸ dim.plus_edge)⟩

/-- **Needs further decomposition.** [A, proof of Lemma G.7
(`lem:heat-paths`), lines 12976–12978], with Lemma G.6
(`lem:parallel-energy`). On slow nodes `ℛ` does not increase the sum
of the two `ρ` distances; the suprema over the shifts are taken
together as the shift decreases to zero. -/
theorem contraction {x y x' y' : Stick Z.B} (hx : h.o.Slow x) (hy : h.o.Slow y)
    (hx' : h.o.Slow x') (hy' : h.o.Slow y') :
    h.o.gapDist (h.o.R (x, y)).1 (h.o.R (x', y')).1 +
        h.o.gapDist (h.o.R (x, y)).2 (h.o.R (x', y')).2 ≤
      h.o.gapDist x x' + h.o.gapDist y y' := by
  have t : Tendsto (fun i => ENNReal.ofReal error / ENNReal.ofReal (h.o.r i)) Z.B.U (𝓝 0) := by
    rw [← ENNReal.ofReal_zero]
    refine (ENNReal.tendsto_ofReal ((tendsto_const_nhds (x := (error : ℝ))).div_atTop
      h.o.tends)).congr fun i => ?_
    rw [ENNReal.ofReal_div_of_pos (h.pilot.rp i)]
  have half {x y x' y' : Stick Z.B} (hx : h.o.Slow x) (hy : h.o.Slow y)
      (hx' : h.o.Slow x') (hy' : h.o.Slow y') :
      h.o.gap (h.o.R (x, y)).1 (h.o.R (x', y')).1 +
          h.o.gap (h.o.R (x, y)).2 (h.o.R (x', y')).2 ≤ h.o.gap x x' + h.o.gap y y' := by
    refine gap_add_le h.o h.o fun s hs => ?_
    refine le_trans ?_ (add_le_add (shiftLim_le_gap h.o hs x x') (shiftLim_le_gap h.o hs y y'))
    unfold shiftLim
    rw [← limUnder_add]
    refine le_trans (limUnder_mono (g := fun i => ((x i).Ds s (x' i) / ENNReal.ofReal (h.o.r i) +
        (y i).Ds s (y' i) / ENNReal.ofReal (h.o.r i)) +
        ENNReal.ofReal error / ENNReal.ofReal (h.o.r i)) (.of_forall fun i => ?_))
      (le_of_eq (by rw [limUnder_add, limUnder_eq t, add_zero, limUnder_add]))
    simp only [← ENNReal.add_div]
    exact ENNReal.div_le_div_right
      ((h.pilot.compares (X := (x, y)) (Y := (x', y')) hx hy hx' hy' i).defect hs.le) _
  have a := half hx hy hx' hy'
  have b := half hx' hy' hx hy
  unfold Oven.gapDist
  calc _ = (h.o.gap (h.o.R (x, y)).1 (h.o.R (x', y')).1 +
          h.o.gap (h.o.R (x, y)).2 (h.o.R (x', y')).2) +
        (h.o.gap (h.o.R (x', y')).1 (h.o.R (x, y)).1 +
          h.o.gap (h.o.R (x', y')).2 (h.o.R (x, y)).2) := by ring
    _ ≤ (h.o.gap x x' + h.o.gap y y') + (h.o.gap x' x + h.o.gap y' y) := add_le_add a b
    _ = _ := by ring

/-- `ρ` satisfies the triangle inequality. -/
theorem dist_triangle (x y z : Stick Z.B) :
    h.o.gapDist x z ≤ h.o.gapDist x y + h.o.gapDist y z := by
  unfold Oven.gapDist
  calc h.o.gap x z + h.o.gap z x ≤
        (h.o.gap x y + h.o.gap y z) + (h.o.gap z y + h.o.gap y x) :=
        add_le_add (h.gap_triangle x y z) (h.gap_triangle z y x)
    _ = h.o.gap x y + h.o.gap y x + (h.o.gap y z + h.o.gap z y) := by ring

/-- [A, §G.6, lines 12945–12946]. Both entries of `S` are kept. -/
theorem seed_kept : h.o.Kept (h.o.seed a).1 ∧ h.o.Kept (h.o.seed a).2 :=
  ⟨⟨h.pilot.slow₁, h.seed_near.1⟩, ⟨h.pilot.slow₂, h.seed_near.2⟩⟩

/-- Kept nodes are at finite distance. -/
theorem near {x y : Stick Z.B} (hx : h.o.Kept x) (hy : h.o.Kept y) : h.o.gapDist x y < ⊤ := by
  refine (h.dist_triangle _ (h.o.pinch (wick Z.B)) _).trans_lt ?_
  rw [Laws.gapDist_comm _ y]
  exact ENNReal.add_lt_top.mpr ⟨hx.near, hy.near⟩

/-- [A, proof of Lemma G.7, lines 12978–12980]. `ℛ` keeps kept nodes:
its outputs are slow by §G.5, and at finite distance from the marker by
comparison with `S`, which `ℛ` fixes in macroscopic order. -/
theorem kept_R {x y : Stick Z.B} (hx : h.o.Kept x) (hy : h.o.Kept y) :
    h.o.Kept (h.o.R (x, y)).1 ∧ h.o.Kept (h.o.R (x, y)).2 := by
  obtain ⟨s₁, s₂⟩ := h.seed_kept
  have sl := h.pilot.preserves hx.toSlow hy.toSlow
  have ss := h.pilot.preserves s₁.toSlow s₂.toSlow
  have c := h.contraction hx.toSlow hy.toSlow s₁.toSlow s₂.toSlow
  have z₁ := h.gap_together ss.1 s₁.toSlow h.pilot.stable.1
  have z₂ := h.gap_together ss.2 s₂.toSlow h.pilot.stable.2
  have fin : h.o.gapDist x (h.o.seed a).1 + h.o.gapDist y (h.o.seed a).2 < ⊤ :=
    ENNReal.add_lt_top.mpr ⟨h.near hx s₁, h.near hy s₂⟩
  refine ⟨⟨sl.1, ?_⟩, ⟨sl.2, ?_⟩⟩
  · refine (h.dist_triangle _ (h.o.R (h.o.seed a)).1 _).trans_lt (ENNReal.add_lt_top.mpr
      ⟨(le_self_add.trans c).trans_lt fin, ?_⟩)
    refine (h.dist_triangle _ (h.o.seed a).1 _).trans_lt ?_
    rw [z₁, zero_add]
    exact s₁.near
  · refine (h.dist_triangle _ (h.o.R (h.o.seed a)).2 _).trans_lt (ENNReal.add_lt_top.mpr
      ⟨(le_add_self.trans c).trans_lt fin, ?_⟩)
    refine (h.dist_triangle _ (h.o.seed a).2 _).trans_lt ?_
    rw [z₂, zero_add]
    exact s₂.near

/-- The laws of the construction of `𝒫` hold in the setting of §G.6. -/
theorem laws : Laws h.o where
  self := h.gap_self
  triangle _ _ _ := h.gap_triangle _ _ _
  marker := h.marker
  kept := h.kept_R
  contract hx hy hx' hy' := h.contraction hx.toSlow hy.toSlow hx'.toSlow hy'.toSlow

end Setting

end

end SectionConjecture.LogBound.GridInputs
