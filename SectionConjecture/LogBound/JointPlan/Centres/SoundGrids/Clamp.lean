import SectionConjecture.LogBound.Active.Vanishing
import SectionConjecture.LogBound.GridInputs.Assembly
import SectionConjecture.LogBound.JointPlan.Centres.SoundGrids.Endpoint
import SectionConjecture.LogBound.JointPlan.Centres.SoundGrids.WavePropagation
import OAI.NumberTheory.Transcendence.PeriodBounds.SweepEstimates.SlowClassProofs
import OAI.NumberTheory.Transcendence.PeriodBounds.SweepEstimates.ClampedSpeedsProofs

/-!
# The second raw sheet of the rate argument

`Proof-ProbeRate` §§1–4 (blueprint, #2349), for the Hodge grids of §23.8, `trsync.tex` 112–116.
Let `x_i` be certified paths (`Tuning.Ellipse`) at depths `n_i` on engines `e_i` whose heights
`k_i` tend to infinity along an ultrafilter. For a clamp parameter `D` and a constant `C`, put
`h_i = max(1, k_i / C)`, clamp every state of `x_i` at the height `h_i` with parameter `D`, and
take the wave of the clamped path:

* `SoundGrids.clampHeight`, `SoundGrids.clampPath`, `SoundGrids.clampSheet`: `h_i`, `x'_i` and
  `W'_i = wave(x'_i)` (`Proof-ProbeRate` §3);
* `SoundGrids.BoundsAt`: the ordinary bounds of `Proof-ProbeRate` §4 for a sheet, uniformly in
  the sites;
* `SoundGrids.bounds`: the clamped wave satisfies them at almost every index as soon as
  `C > 2 max(load D, 50)`;
* `SoundGrids.exists_clamp_endpoint`: for a suitable `D` and every `C > 2 max(load D, 50)` the
  two waves represent the same limiting object at the site `(1, 0)` (§§1–2 and the endpoint in §3);
* `SoundGrids.tendsto_clamp_of_endpoint`: then they represent the same limiting objects at every
  fixed site (§3);
* `SoundGrids.exists_clamp_same`: both together.
-/

namespace SectionConjecture.LogBound.GridInputs.SoundGrids

noncomputable section

open OAI.AlgebraicGeometry.ZilberPink
open OAI.NumberTheory.Transcendence PeriodBounds
open Nonstandard Grid
open Filter Topology

/-- `Proof-ProbeRate` §1: the second height `h = max(1, k / C)` of an engine. -/
def clampHeight (e : Engine) (C : ℝ) : ℝ :=
  max 1 (e.k / C)

/-- `Proof-ProbeRate` §3: the path `x'(j) = clamp(h, D, x(j))`, clamped at the second height
`h = max(1, k / C)` with clamp parameter `D`. -/
def clampPath {e : Engine} (D C : ℝ) (x : Tuning.Path e) : Tuning.Path e :=
  fun j => SweepEstimates.clamp (clampHeight e C) D (x j)

/-- `Proof-ProbeRate` §3: the second raw sheet `W' = wave(x')`, the wave of the clamped path. -/
def clampSheet {e : Engine} (D C : ℝ) (x : Tuning.Path e) : LocalScale e.arena :=
  Tuning.wave (clampPath D C x)

/-- `Proof-ProbeRate` §4: the ordinary bounds on a sheet `W` on the arena of an engine `e` of height
`k`, uniformly in the sites, which give the fields of the grid frame at every rate after transfer.
`K` is the additive constant in the diagonal energy (`5000 C` in the note), and `n` the depth of
the certificate. They are those of a certified wave (`Tuning.Ellipse.good`, `diagonal`, `X0`,
`signs`, `Xlow`, `Tuning.orbit`), up to the constant `K` and the exponent `1 / 2` in the orbit
bound.

* the cells are localized and Maxwell;
* the diagonal energy `k H(W(p,q), W(p+1,q-1))` is nonnegative, and at most
  `2^d (log k / (n + 1) + K)` for `d = |p + q - 1|` and `|p| + d ≤ n`;
* `X ≥ 0`; the rightward `X` from `(p, q)` is at most `1000 (1 + 50²)` when the diagonal energies
  `H` from `(p, q + 1)` and from `(p, q)` are at most one; `X ≤ 2 (100 · 2^s)²` from `(u, v)`
  down to `(p, q)` when
  `u + v ≤ 1`, with `s = u + v - p - q`;
* every finite family of cells of depth at most `d` has orbit bound `m² 16^d exp(k / 2)`, with
  `m` the number of cells. -/
structure BoundsAt (e : Engine) (n : ℕ) (W : LocalScale e.arena) (K : ℝ) : Prop where
  good : ∀ j, (W j).Localized ∧ (W j).Maxwell
  nonneg : ∀ p q : ℤ, 0 ≤ Vec.gauge.H (W (p, q)) (W (p + 1, q - 1))
  diagonal : ∀ p q : ℤ, p.natAbs + Tuning.depth p q ≤ n →
    e.k * Vec.gauge.H (W (p, q)) (W (p + 1, q - 1)) ≤
      2 ^ Tuning.depth p q * (Tuning.rho e / (n + 1) + K)
  X0 : ∀ j j', 0 ≤ Vec.gauge.X (W j) (W j')
  signs : ∀ p q : ℤ,
    Vec.gauge.H (W (p, q + 1)) (W (p + 1, q)) ≤ 1 →
    Vec.gauge.H (W (p, q)) (W (p + 1, q - 1)) ≤ 1 →
      Vec.gauge.X (W (p, q)) (W (p + 1, q)) ≤ 1000 * (1 + 50 ^ 2)
  Xlow : ∀ {p q u v : ℤ}, u + v ≤ 1 → p ≤ u → q ≤ v →
    Vec.gauge.X (W (u, v)) (W (p, q)) ≤ 2 * (2 ^ ((u + v) - (p + q)).toNat * 100) ^ 2
  orbit : ∀ (I : Type) [Fintype I] [DecidableEq I] (js : I → ℤ × ℤ) (d : ℕ),
    (∀ a, Tuning.depth (js a).1 (js a).2 ≤ d) →
      OrbitBound (StateSpace.cfamily fun a => W (js a))
        ((Fintype.card I : ℝ) ^ 2 * 16 ^ d * Real.exp (e.k / 2))

section ClampedPath

open Vec Tuning
open scoped SweepEstimates.Aura SweepEstimates.Compass SweepEstimates.Kinetic

attribute [local instance] SweepEstimates.Aura.holds Vec.Diamonds.holds SweepEstimates.Kinetic.holds

variable {e : Grid.Engine} {D C : ℝ}

theorem one_le_clampHeight (e : Grid.Engine) (C : ℝ) : 1 ≤ clampHeight e C :=
  le_max_left _ _

private theorem mem_rounds {S : Set (Tile e)} {y : Tile e} (h : y ∈ S) (d : ℕ) :
    y ∈ rounds S d := by
  induction d with
  | zero => rw [rounds]; exact h
  | succ d ih => rw [rounds]; exact Or.inl ih

private theorem tile_mem_rounds (y : Path e) (p q : ℤ) :
    ∀ d, depth p q ≤ d → tile y p q ∈ rounds (baseline y) d := by
  induction p, q using tile.induct with
  | case1 p q h a b =>
    rw [tile_low y h]
    rintro (_|d) hd
    · unfold depth at hd; omega
    rw [rounds]
    exact Or.inr ⟨true, _, a d (by unfold depth at *; omega),
      _, b d (by unfold depth at *; omega), Or.inl rfl⟩
  | case2 p q _ h a b =>
    rw [tile_high y h]
    rintro (_|d) hd
    · unfold depth at hd; omega
    rw [rounds]
    exact Or.inr ⟨true, _, a d (by unfold depth at *; omega),
      _, b d (by unfold depth at *; omega), Or.inr rfl⟩
  | case3 p q h k =>
    rw [tile_mid y (by omega : p + q = 1)]
    exact fun d _ => mem_rounds (S := baseline y) (y := Rig.clip (y p)) ⟨p, rfl⟩ d

private theorem arc_nonneg' {t : Therm} {a b : ComplexState e.arena t Unit} (h : Arc a b) :
    0 ≤ gauge.H a b :=
  (Meter.atA Meter.canonical).nonneg h

private theorem costs' {a b c d : Tile e} (h : Edge a b) (k : Edge c d) :
    gauge.H (a.normalizedLow c) (b.normalizedLow d) ≤ gauge.H a b + gauge.H c d ∧
    gauge.H (a.normalizedHigh c) (b.normalizedHigh d) ≤ gauge.H a b + gauge.H c d :=
  let A := Meter.formulas.arc_of h
  let C := Meter.formulas.arc_of k
  let s := Laws.domains.arc.compare A C true
  let f := (Laws.atA Meter.canonical).compare A C true
  ⟨(le_add_of_nonneg_right (arc_nonneg' s.2)).trans f,
    (le_add_of_nonneg_left (arc_nonneg' s.1)).trans f⟩

/-- The clip at the antidiagonal does not increase the energy between two clamped states
(as `Tuning.clip_cost`). -/
private theorem clip_cost' {k : ℝ} (hk : 1 ≤ k) {y z : Pod' e}
    (hy : SweepEstimates.Clamped k D y) (hz : SweepEstimates.Clamped k D z) :
    gauge.H (Rig.clip y) (Rig.clip z) ≤ gauge.H y z := by
  have h := Meter.formulas.arc_of (hy.edge hz hk)
  have s := Laws.domains.arc.slice h Rig.lower
  have f := Laws.domains.arc.slice s.2 Rig.higher
  refine le_trans ?_ ((Laws.atA Meter.canonical).slice h Rig.lower)
  refine (le_add_of_nonneg_right (arc_nonneg' f.2)).trans
    (((Laws.atA Meter.canonical).slice s.2 Rig.higher).trans
      (le_add_of_nonneg_left (arc_nonneg' s.1)))

variable {n : ℕ} {x : Path e} (h : Ellipse e n x)
include h

/-- `Proof-ProbeRate` §3: the states of the clamped path are clamped at the second height. -/
theorem clamped_clampPath (j : ℤ) :
    SweepEstimates.Clamped (clampHeight e C) D (clampPath D C x j) :=
  ⟨x j, (ready_good (h.ready j)).2, rfl⟩

private theorem tile_good (p q : ℤ) :
    (tile (clampPath D C x) p q).Localized ∧ (tile (clampPath D C x) p q).Maxwell := by
  induction p, q using tile.induct with
  | case1 p q lo a b =>
    rw [tile_low _ lo]
    exact ⟨StateSpace.localized_dial _ (StateSpace.localized_lowOut a.1 b.1),
      StateSpace.Maxwell_normalizedLow a.2 b.2⟩
  | case2 p q _ hi a b =>
    rw [tile_high _ hi]
    exact ⟨StateSpace.localized_dial _ (StateSpace.localized_highOut a.1 b.1),
      StateSpace.Maxwell_normalizedHigh a.2 b.2⟩
  | case3 p q _ _ =>
    rw [tile_mid _ (by omega : p + q = 1)]
    have a : (clampPath D C x p).Localized :=
      (clamped_clampPath (D := D) (C := C) h p).localized (one_le_clampHeight e C)
    have b : (clampPath D C x p).Maxwell := (clamped_clampPath (D := D) (C := C) h p).maxwell
    exact ⟨StateSpace.localized_sliceLow _ (StateSpace.localized_sliceHigh _ a),
      StateSpace.Maxwell_sliceLow (StateSpace.Maxwell_sliceHigh b _) _⟩

private theorem tile_dial (p q : ℤ) : DilationSpeedBound (tile (clampPath D C x) p q) 50 := by
  have g := tile_good (D := D) (C := C) h p q
  have d := Speed.atA.local_dial g.2 g.1
  rwa [rig_width, show (100 : ℝ) * (1 / 2) = 50 by norm_num] at d

private theorem tile_shear {d : ℕ} {p q u v : ℤ} (a : depth p q ≤ d) (b : depth u v ≤ d) :
    ShearBound (tile (clampPath D C x) p q) (tile (clampPath D C x) u v)
      (16 ^ d * Real.exp (SweepEstimates.load D * clampHeight e C)) := by
  have seed : Together (baseline (clampPath D C x))
      (Real.exp (SweepEstimates.load D * clampHeight e C)) := by
    refine ⟨by positivity, ?_, ?_⟩
    · rintro _ ⟨i, rfl⟩
      exact StateSpace.Maxwell_sliceLow
        (StateSpace.Maxwell_sliceHigh (clamped_clampPath (D := D) (C := C) h i).maxwell _) _
    · rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩
      have s := SweepEstimates.Clamped.shear (clamped_clampPath (D := D) (C := C) h i)
        (clamped_clampPath (D := D) (C := C) h j)
        (one_le_clampHeight e C)
      exact (MoreSpeed.atA.shear_slice (MoreSpeed.atA.shear_slice s _).2 _).1
  exact (Speed.atA.finite seed d).2.2 _ (tile_mem_rounds _ _ _ _ a) _
    (tile_mem_rounds _ _ _ _ b)

variable (hl : SweepEstimates.load D * clampHeight e C ≤ e.k / 2) (h50 : 50 ≤ Real.exp (e.k / 2))
include hl h50

private theorem tile_orbit {I : Type} [Fintype I] [DecidableEq I] (js : I → ℤ × ℤ) (d : ℕ)
    (hd : ∀ i, depth (js i).1 (js i).2 ≤ d) :
    OrbitBound (StateSpace.cfamily (fun i => clampSheet D C x (js i)))
      ((Fintype.card I : ℝ) ^ 2 * 16 ^ d * Real.exp (e.k / 2)) := by
  rw [mul_assoc]
  have dial0 : 50 ≤ 16 ^ d * Real.exp (e.k / 2) :=
    h50.trans (le_mul_of_one_le_left (Real.exp_pos _).le (one_le_pow₀ (by norm_num)))
  refine Speed.atA.family_of _ (by positivity) (fun _ => (tile_good (D := D) (C := C) h ..).2)
    (fun i => ⟨by positivity, fun s => ((tile_dial (D := D) (C := C) h _ _).2 s).trans
      (mul_le_mul_of_nonneg_right dial0 (abs_nonneg _))⟩) ?_
  intro i j _
  refine MoreSpeed.atA.shear_mono (tile_shear (D := D) (C := C) h (hd i) (hd j)) ?_
  gcongr

private theorem tile_edge (p q u v : ℤ) :
    Edge (tile (clampPath D C x) p q) (tile (clampPath D C x) u v) := by
  let js : Bool → ℤ × ℤ := fun i => cond i (u, v) (p, q)
  refine ⟨(tile_good (D := D) (C := C) h p q).2, (tile_good (D := D) (C := C) h u v).2, ?_⟩
  rw [pair, show pick (tile (clampPath D C x) p q) (tile (clampPath D C x) u v) =
    (fun i => clampSheet D C x (js i)) by funext i; cases i <;> rfl]
  refine ⟨_, tile_orbit h hl h50 js (max (depth p q) (depth u v)) ?_⟩
  rintro (_|_)
  · exact le_max_left ..
  exact le_max_right ..

private theorem cost_nonneg (p q : ℤ) : 0 ≤ edgeCost (clampPath D C x) p q :=
  arc_nonneg' (Meter.formulas.arc_of (tile_edge h hl h50 ..))

private theorem cost_low' {p q : ℤ} (a : p + q < 1) :
    edgeCost (clampPath D C x) p q ≤
      edgeCost (clampPath D C x) p (q + 1) + edgeCost (clampPath D C x) (p + 1) q := by
  unfold edgeCost
  rw [tile_low _ a, tile_low _ (by omega : p + 1 + (q - 1) < 1), sub_add_cancel,
    add_sub_cancel_right]
  exact (costs' (tile_edge h hl h50 ..) (tile_edge h hl h50 ..)).1

private theorem cost_high' {p q : ℤ} (a : p + q > 1) :
    edgeCost (clampPath D C x) p q ≤
      edgeCost (clampPath D C x) (p - 1) q + edgeCost (clampPath D C x) p (q - 1) := by
  unfold edgeCost
  rw [tile_high _ a, tile_high _ (by omega : p + 1 + (q - 1) > 1), add_sub_cancel_right,
    sub_add_cancel]
  exact (costs' (tile_edge h hl h50 ..) (tile_edge h hl h50 ..)).2

/-- `Proof-ProbeRate` §3–4: the diagonal energies of the clamped wave (as `Ellipse.diagonal`, with
the additive constant `5000 C` of the clamp, `H_clamp`). -/
private theorem diagonal' (hC : 0 < C) (p q : ℤ) (hp : p.natAbs + depth p q ≤ n) :
    e.k * edgeCost (clampPath D C x) p q ≤ 2 ^ depth p q * (rho e / (n + 1) + 5000 * C) := by
  have hk := zero_le_one.trans e.fuel.k_one
  induction p, q using tile.induct with
  | case1 p q a f g =>
    refine (mul_le_mul_of_nonneg_left (cost_low' h hl h50 a) hk).trans ?_
    rw [mul_add]
    refine (add_le_add (f (by unfold depth at *; omega)) (g (by unfold depth at *; omega))).trans ?_
    rw [show depth p q = depth p (q + 1) + 1 by unfold depth; omega,
      show depth (p + 1) q = depth p (q + 1) by unfold depth; omega, pow_succ', mul_assoc,
      _root_.two_mul]
  | case2 p q _ a f g =>
    refine (mul_le_mul_of_nonneg_left (cost_high' h hl h50 a) hk).trans ?_
    rw [mul_add]
    refine (add_le_add (f (by unfold depth at *; omega)) (g (by unfold depth at *; omega))).trans ?_
    rw [show depth p q = depth (p - 1) q + 1 by unfold depth; omega,
      show depth p (q - 1) = depth (p - 1) q by unfold depth; omega, pow_succ', mul_assoc,
      _root_.two_mul]
  | case3 p q _ _ =>
    rw [edgeCost, tile_mid _ (by omega : p + q = 1), tile_mid _ (by omega : p + 1 + (q - 1) = 1),
      show depth p q = 0 by unfold depth; omega, pow_zero, one_mul]
    have hh := one_le_clampHeight e C
    have c1 := clip_cost' hh (clamped_clampPath (D := D) (C := C) h p)
      (clamped_clampPath (D := D) (C := C) h (p + 1))
    have c2 := SweepEstimates.H_clamp Meter.canonical (C := D) hh
      (Meter.formulas.arc_of (ready_edge (h.ready p) (h.ready (p + 1))))
    have c3 := h.cheap p (by omega) (by omega)
    have c4 : e.k * (SweepEstimates.error / (2 * clampHeight e C)) ≤ 5000 * C := by
      have hkC : e.k ≤ C * clampHeight e C := by
        have := le_max_right 1 (e.k / C)
        rw [div_le_iff₀ hC] at this
        unfold clampHeight
        linarith
      rw [SweepEstimates.error, mul_div_assoc', div_le_iff₀ (by positivity)]
      nlinarith
    unfold flight at c3
    calc e.k * gauge.H (Rig.clip (clampPath D C x p)) (Rig.clip (clampPath D C x (p + 1)))
        ≤ e.k * (gauge.H (x p) (x (p + 1)) + SweepEstimates.error / (2 * clampHeight e C)) :=
          mul_le_mul_of_nonneg_left (c1.trans c2) hk
      _ ≤ rho e / (n + 1) + 5000 * C := by rw [mul_add]; exact add_le_add c3 c4

private theorem X0' (p q u v : ℤ) :
    0 ≤ gauge.X (tile (clampPath D C x) p q) (tile (clampPath D C x) u v) :=
  (Meter.atA Meter.canonical).psd (tile_edge h hl h50 ..) _ _

private theorem Y0' (p q u v : ℤ) :
    0 ≤ gauge.Y (tile (clampPath D C x) p q) (tile (clampPath D C x) u v) :=
  (Meter.atA Meter.canonical).psd (tile_edge h hl h50 ..) _ _

private theorem signs' (p q : ℤ)
    (a : edgeCost (clampPath D C x) p (q + 1) ≤ 1) (b : edgeCost (clampPath D C x) p q ≤ 1) :
    gauge.X (tile (clampPath D C x) p q) (tile (clampPath D C x) (p + 1) q) ≤
      1000 * (1 + 50 ^ 2) := by
  have DD := Diamonds.atA (A := e.arena) (t := ScaleCap) Meter.canonical
  have mono {v : ℝ} (h : v ≤ 1) : 1000 * (v + 50 ^ 2) ≤ 1000 * (1 + 50 ^ 2) := by gcongr
  refine (le_add_of_nonneg_right (Y0' h hl h50 p q (p + 1) q)).trans ?_
  by_cases d : p + q < 1
  · rw [tile_low _ d]
    rw [edgeCost, add_sub_cancel_right] at a
    exact (DD.other (tile_edge h hl h50 ..) (tile_dial (D := D) (C := C) h ..)).lo_XY.trans (mono a)
  · rw [tile_high _ (by omega : p + 1 + q > 1), add_sub_cancel_right]
    exact (DD.diamond' (tile_edge h hl h50 ..) (tile_dial (D := D) (C := C) h ..)).hi_XY.trans
      (mono b)

omit hl h50 in
private theorem down' {u v : ℤ} (uv : u + v ≤ 1) (p q : ℤ) (hp : p ≤ u) (hq : q ≤ v) :
    ShearBound (tile (clampPath D C x) u v) (tile (clampPath D C x) p q)
      (2 ^ ((u + v) - (p + q)).toNat * 100) := by
  induction p, q using tile.induct with
  | case1 p q lt f g =>
    by_cases eq : p + q = u + v
    · obtain ⟨rfl, rfl⟩ : p = u ∧ q = v := by omega
      rw [sub_self, Int.toNat_zero, pow_zero, one_mul]
      have s := MoreSpeed.atA.shear_self (tile_good (D := D) (C := C) h p q).2
        (tile_dial (D := D) (C := C) h ..)
      rwa [show (100 : ℝ) = 2 * 50 by norm_num]
    rw [tile_low _ lt]
    have s := Speed.atA.shear_in
      (tile_good (D := D) (C := C) h p (q + 1)).2 (tile_good (D := D) (C := C) h (p + 1) q).2
      (tile_good (D := D) (C := C) h u v).2 true
    by_cases a : q + 1 ≤ v
    · rw [show ((u + v) - (p + q)).toNat = ((u + v) - (p + (q + 1))).toNat + 1 by omega,
        pow_succ', mul_assoc]
      exact s.left (f hp a)
    · rw [show ((u + v) - (p + q)).toNat = ((u + v) - ((p + 1) + q)).toNat + 1 by omega,
        pow_succ', mul_assoc]
      exact s.right (g (by omega) hq)
  | case2 => omega
  | case3 p q _ _ =>
    obtain ⟨rfl, rfl⟩ : p = u ∧ q = v := by omega
    rw [sub_self, Int.toNat_zero, pow_zero, one_mul]
    have s := MoreSpeed.atA.shear_self (tile_good (D := D) (C := C) h p q).2
      (tile_dial (D := D) (C := C) h ..)
    rwa [show (100 : ℝ) = 2 * 50 by norm_num]

/-- `Proof-ProbeRate` §4: at an index where the path is certified and the height is large enough,
the clamped wave has the ordinary bounds. -/
theorem boundsAt_clampSheet (hC : 0 < C) : BoundsAt e n (clampSheet D C x) (5000 * C) where
  good j := tile_good (D := D) (C := C) h j.1 j.2
  nonneg p q := cost_nonneg h hl h50 p q
  diagonal p q hp := diagonal' h hl h50 hC p q hp
  X0 j j' := X0' h hl h50 j.1 j.2 j'.1 j'.2
  signs p q a b := by
    have a' : edgeCost (clampPath D C x) p (q + 1) ≤ 1 := by
      unfold edgeCost; rw [add_sub_cancel_right]; exact a
    exact signs' h hl h50 p q a' b
  Xlow uv hp hq :=
    ((Diamonds.atA Meter.canonical).shear (tile_edge h hl h50 ..) (down' h uv _ _ hp hq)).1
  orbit I _ _ js d hd := tile_orbit h hl h50 js d hd

end ClampedPath

variable {E : ℕ → Engine} {L : Ultrafilter ℕ} {n : ℕ → ℕ} {x : ∀ i, Tuning.Path (E i)}

private theorem bounds_and_edges (hk : Tendsto (fun i => (E i).k) L atTop)
    (hx : ∀ᶠ i in (L : Filter ℕ), Tuning.Ellipse (E i) (n i) (x i)) {D C : ℝ}
    (hC : 2 * max (SweepEstimates.load D) 50 < C) :
    ∀ᶠ i in (L : Filter ℕ), BoundsAt (E i) (n i) (clampSheet D C (x i)) (5000 * C) ∧
      ∀ p q u v, Vec.Edge (Tuning.tile (clampPath D C (x i)) p q)
        (Tuning.tile (clampPath D C (x i)) u v) := by
  have hl0 := SweepEstimates.load_nonneg D
  have hC0 : 0 < C := by
    have := le_max_right (SweepEstimates.load D) 50
    linarith
  filter_upwards [hx, hk.eventually_ge_atTop (max (2 * SweepEstimates.load D) 98)] with i hi hki
  have hk1 : 2 * SweepEstimates.load D ≤ (E i).k := (le_max_left _ _).trans hki
  have hk2 : 98 ≤ (E i).k := (le_max_right _ _).trans hki
  suffices hh : SweepEstimates.load D * clampHeight (E i) C ≤ (E i).k / 2 ∧
      50 ≤ Real.exp ((E i).k / 2) from
    ⟨boundsAt_clampSheet hi hh.1 hh.2 hC0, tile_edge hi hh.1 hh.2⟩
  constructor
  · unfold clampHeight
    rcases le_total 1 ((E i).k / C) with h | h
    · rw [max_eq_right h, mul_div_assoc', div_le_iff₀ hC0]
      have := le_max_left (SweepEstimates.load D) 50
      nlinarith
    · rw [max_eq_left h]
      linarith
  · linarith [Real.add_one_le_exp ((E i).k / 2)]

/-- `Proof-ProbeRate` §4 ("Bounds uniform in the site variables"): for `C > 2 max(load D, 50)`
the clamped wave satisfies the ordinary bounds, with `K = 5000 C`. The clamped states are
Maxwell and localized at the height `h_i ≥ 1`, the clip and the normalized operations preserve
this (dilation bound `50`, `local_dial` at width `1/2`); every pair of clamped states has shear
bound `exp(load(D) h_i)` (`Clamped.shear`), which the normalized rounds multiply by `16` per
depth, and `load(D) h_i ≤ k_i / 2` once `h_i = k_i / C`. The diagonal energy is the clamp
estimate `k H(x'(j), x'(j+1)) ≤ k H(x(j), x(j+1)) + 5000 k / h` (`H_clamp`) at depth zero, and
doubles at each depth; the two `X` bounds are the diamond inequalities. -/
theorem bounds (hk : Tendsto (fun i => (E i).k) L atTop)
    (hx : ∀ᶠ i in (L : Filter ℕ), Tuning.Ellipse (E i) (n i) (x i)) {D C : ℝ}
    (hC : 2 * max (SweepEstimates.load D) 50 < C) :
    ∀ᶠ i in (L : Filter ℕ), BoundsAt (E i) (n i) (clampSheet D C (x i)) (5000 * C) := by
  exact (bounds_and_edges hk hx hC).mono fun _ h => h.1

/-- `Proof-ProbeRate` §§1–2 and the first paragraph of §3, for the Hodge grids of §23.8,
`trsync.tex` 112–116 (the clamped meter and the endpoint): let `x_i` be certified paths at depths
`n_i` tending to infinity on engines whose heights `k_i` tend to infinity. There is a clamp
parameter `D` such that for every constant `C > 2 max(load D, 50)` the clipped endpoints at the
site `(1, 0)` of the clamped wave `W'_i = wave(clamp(h_i, D, x_i))`, `h_i = max(1, k_i / C)`, and
of the original wave `W_i = wave(x_i)` represent the same limiting object: both directional
defects, divided by `log k_i`, tend to zero.

On paper: `D = girth(g)` for a bond `g` dominating the visibility bond and the central pole
budget at `-1/2`. The phase meter rescaled by `λ_i = max(C⁻¹, k_i⁻¹)` obeys the meter laws at the
heights `h_i` (§1, with `Paths.tiny` at `b = 1/C` for the `tiny` field). The positive beacon
`b_i` and the auxiliary positive activation at `h_i` both have the physical optimum, hence the
object of the unit positive object of an actual activation; by `brackets` and `repeatable.fixed`
the clamped beacon `clamp(h_i, D, b_i)` has the same object (§2). The endpoint bounds of the
ellipse and `Gate.defect` bound both shifted defects between `x'_i(1)` and the clamped beacon by
`16 log k_i / (n_i + 1) + 2`, so the endpoint test puts both clipped endpoints between the same two
rebased halves of the beacon, which have equal length (§3).

Proof: `exists_tendsto_clip_clamp`, on the state `x_i(1)`. -/
theorem exists_clamp_endpoint (hk : Tendsto (fun i => (E i).k) L atTop)
    (hn : Tendsto n L atTop) (hx : ∀ᶠ i in (L : Filter ℕ), Tuning.Ellipse (E i) (n i) (x i)) :
    ∃ D : ℝ, ∀ C : ℝ, 2 * max (SweepEstimates.load D) 50 < C →
      Tendsto (fun i => ((Tuning.wave (x i) (1, 0)).D (clampSheet D C (x i) (1, 0))).toReal /
        Real.log (E i).k) L (𝓝 0) ∧
      Tendsto (fun i => ((clampSheet D C (x i) (1, 0)).D (Tuning.wave (x i) (1, 0))).toReal /
        Real.log (E i).k) L (𝓝 0) := by
  obtain ⟨D, hD⟩ := exists_tendsto_clip_clamp
  refine ⟨D, fun C hC => ?_⟩
  have h1 : 1 ≤ C := by linarith [le_max_right (SweepEstimates.load D) 50]
  have mid (i : ℕ) (y : Tuning.Path (E i)) : Tuning.wave y (1, 0) = Rig.clip (y 1) :=
    Tuning.tile_mid y (by norm_num)
  simpa only [clampSheet, clampPath, clampHeight, mid] using hD C h1 hk hn hx

/-- `Proof-ProbeRate` §3 (the second sheet), for the Hodge grids of §23.8, `trsync.tex` 112–116:
let `x_i` be certified paths at depths `n_i` tending to infinity on engines whose heights `k_i`
tend to infinity, `D` a clamp parameter and `C > 2 max(load D, 50)`. If the original wave
`W_i = wave(x_i)` and the clamped wave `W'_i = wave(clamp(h_i, D, x_i))` represent the same limiting
object at the site `(1, 0)` (both directional defects, divided by `log k_i`, tend to zero), then
they do so at every fixed site. The defects are finite wherever the certificate holds, since all
the cells are localized (`StateSpace.Ds_lt_top`), so nothing is lost by taking `toReal`.

Proof. At a fixed position `j` of the antidiagonal both consecutive pairs `(x_i(j), x_i(j+1))`
and their clamps are sweepable at `k_i`: the states are localized by one bond (uniform
localization of the clipped states, amplified from `h_i` to `k_i`), the pairs have orbit bounds,
and the normalized costs are at most `1 / (n_i + 1)` and `1 / (n_i + 1) + 5000 C / log k_i`
(`H_clamp`). Conservation of defect at shift zero along the two antidiagonal paths, in both orders
(`GridInputs.Dshift_along`), carries the equality from `(1, 0)` to the whole antidiagonal, and the
normalized state laws carry it to every site by induction on the depth `|p + q - 1|`
(`tendsto_wave_of_endpoint`). -/
theorem tendsto_clamp_of_endpoint (hk : Tendsto (fun i => (E i).k) L atTop)
    (hn : Tendsto n L atTop) (hx : ∀ᶠ i in (L : Filter ℕ), Tuning.Ellipse (E i) (n i) (x i))
    {D C : ℝ} (hC : 2 * max (SweepEstimates.load D) 50 < C)
    (h₁ : Tendsto (fun i => ((Tuning.wave (x i) (1, 0)).D (clampSheet D C (x i) (1, 0))).toReal /
      Real.log (E i).k) L (𝓝 0))
    (h₂ : Tendsto (fun i => ((clampSheet D C (x i) (1, 0)).D (Tuning.wave (x i) (1, 0))).toReal /
      Real.log (E i).k) L (𝓝 0)) (j : ℤ × ℤ) :
    Tendsto (fun i => ((Tuning.wave (x i) j).D (clampSheet D C (x i) j)).toReal /
      Real.log (E i).k) L (𝓝 0) ∧
    Tendsto (fun i => ((clampSheet D C (x i) j).D (Tuning.wave (x i) j)).toReal /
      Real.log (E i).k) L (𝓝 0) := by
  obtain ⟨a, ha⟩ := Tuning.ready_close
  have sx : SweepableWave L x := by
    refine sweepableWave_of_bounds (K := 0) hk hn
      ⟨a, hx.mono fun i h p => ha _ _ (h.ready p)⟩ (hx.mono fun i h => h.edge) ?_
    filter_upwards [hx] with i h
    intro p hp
    have hd : Tuning.depth p (1 - p) = 0 := by simp [Tuning.depth]
    have hdiag := h.diagonal p (1 - p) (by rwa [hd, add_zero])
    rw [hd, pow_zero, one_mul] at hdiag
    exact ⟨h.edgeCost_nonneg p (1 - p), by rwa [add_zero]⟩
  have hb := bounds_and_edges hk hx hC
  have sy : SweepableWave L (fun i => clampPath D C (x i)) := by
    refine sweepableWave_of_bounds (K := 5000 * C) hk hn ?_ (hb.mono fun _ h => h.2) ?_
    · let : StateLaws := StateLaws.holds
      obtain ⟨b, h⟩ := SweepEstimates.clamp_close D
      refine ⟨b, .of_forall fun i p => ?_⟩
      have hC1 : 1 ≤ C := by linarith [le_max_right (SweepEstimates.load D) 50]
      have hk1 := (E i).fuel.k_one
      have hs : clampHeight (E i) C ≤ (E i).k :=
        max_le hk1 (div_le_self (zero_le_one.trans hk1) hC1)
      exact SweepEstimates.amplify (h (one_le_clampHeight (E i) C) (x i p)) hs
    · filter_upwards [hb] with i h
      intro p hp
      have hd : Tuning.depth p (1 - p) = 0 := by simp [Tuning.depth]
      have hdiag := h.1.diagonal p (1 - p) (by rwa [hd, add_zero])
      rw [hd, pow_zero, one_mul] at hdiag
      exact ⟨h.1.nonneg p (1 - p), hdiag⟩
  exact tendsto_wave_of_endpoint hk (hx.mono fun _ h => h.good)
    (hb.mono fun _ h p q => h.1.good (p, q)) sx sy h₁ h₂ j

/-- `Proof-ProbeRate` §§1–3: for a suitable clamp parameter `D` and a constant
`C > 2 max(load D, 50)`, the clamped wave and the original wave represent the same limiting objects
at every fixed site. -/
theorem exists_clamp_same (hk : Tendsto (fun i => (E i).k) L atTop)
    (hn : Tendsto n L atTop) (hx : ∀ᶠ i in (L : Filter ℕ), Tuning.Ellipse (E i) (n i) (x i)) :
    ∃ D C : ℝ, 2 * max (SweepEstimates.load D) 50 < C ∧ ∀ j : ℤ × ℤ,
      Tendsto (fun i => ((Tuning.wave (x i) j).D (clampSheet D C (x i) j)).toReal /
        Real.log (E i).k) L (𝓝 0) ∧
      Tendsto (fun i => ((clampSheet D C (x i) j).D (Tuning.wave (x i) j)).toReal /
        Real.log (E i).k) L (𝓝 0) := by
  obtain ⟨D, hD⟩ := exists_clamp_endpoint hk hn hx
  have hC : 2 * max (SweepEstimates.load D) 50 < 2 * max (SweepEstimates.load D) 50 + 1 :=
    lt_add_one _
  obtain ⟨h₁, h₂⟩ := hD _ hC
  exact ⟨D, _, hC, tendsto_clamp_of_endpoint hk hn hx hC h₁ h₂⟩

end

end SectionConjecture.LogBound.GridInputs.SoundGrids
