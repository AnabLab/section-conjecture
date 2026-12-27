import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.DiskEnergy.BoundaryFlux
import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.DiskEnergy.Capacity
import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.DiskEnergy.Pullback
import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.CardProofs
import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.DepositProofs

/-!
# The scalar capacity bound for twin holes

`exists_unit_capacity_bound` is `Anchor.UnitCapacity` of #2933 with `capacity` unfolded:
one constant `C > 0` with `1 ≤ C (log D - l) tab` for the data one and zero on the two
families of lifted holes of every roof, where `R = exp l` and `D = |b - a|` for the base
centres `a` and `b`. We follow oai-miner's argument on #2941 and get `C = 16/π`.

* The globe map of the roof exhibits the lifted holes as a pullback (`Reads`) of the two
  disks of radius `R` about `a` and `b` on the Riemann sphere (`reads_duo`). By `Reads.pull`
  the normalized fee `Roof.tab` is the fee of these two disks; the number of sheets cancels.
* On the sphere let `c = a + (R/D)^2 (b - a)`, `L = log (D/R)` and
  `H = log |(w-b)/(w-c)| - L`. Then `H = 0` on the first rim and `H ≥ -3L` on the second,
  so the maximum principle on the closed ocean bounds the filling by `1 + H/(3L)`
  (`filled_le_gauge`).
* On the circle of radius `R e^h` about `a`, with `e^h ≤ 3/2`, we have `H ≤ -3h/16`. The rim
  influx formula then bounds the influx into the first disk by `-π/(8L)`, so the fee is at
  least `π/(16L)` (`le_fee_pair`).
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.SeedEstimates.UnitCapacityBound

noncomputable section

open OAI.NumberTheory.Transcendence PeriodBounds
open SurfaceMetric SurfaceEnergy Set Metric Filter Topology InnerProductSpace

/-- The closed disk of log-radius `l` about `c` on the Riemann sphere,
read in the affine chart. -/
def spot (c : ℂ) (l : ℝ) : Port (OnePoint ℂ) :=
  ⟨Sail.land.affine 1 c one_ne_zero, l⟩

/-- The tile of `spot c l` is the translation by `c`. -/
theorem spot_tile (c : ℂ) (l : ℝ) (z : ℂ) :
    (spot c l).tile z = ((z + c : ℂ) : OnePoint ℂ) := by
  simp [spot]

/-- The tile of `spot c l` is defined on the whole plane. -/
@[simp] theorem spot_source (c : ℂ) (l : ℝ) : (spot c l).tile.source = univ := by
  simp [spot]

/-- The closed disk of `spot c l` is the closed disk of radius `exp l` about `c`. -/
theorem mem_spot_disk {c : ℂ} {l : ℝ} {x : OnePoint ℂ} :
    x ∈ (spot c l).disk ↔ ∃ w : ℂ, dist w c ≤ Real.exp l ∧ x = w := by
  constructor
  · rintro ⟨z, hz, rfl⟩
    refine ⟨z + c, ?_, spot_tile c l z⟩
    simpa [Port.radius, spot, dist_eq_norm] using hz
  · rintro ⟨w, hw, rfl⟩
    refine ⟨w - c, ?_, by rw [spot_tile, sub_add_cancel]⟩
    simpa [Port.radius, spot, dist_eq_norm] using hw

/-- The open disk of `spot c l` is the open disk of radius `exp l` about `c`. -/
theorem mem_spot_core {c : ℂ} {l : ℝ} {x : OnePoint ℂ} :
    x ∈ (spot c l).core ↔ ∃ w : ℂ, dist w c < Real.exp l ∧ x = w := by
  constructor
  · rintro ⟨z, hz, rfl⟩
    refine ⟨z + c, ?_, spot_tile c l z⟩
    simpa [Port.radius, spot, dist_eq_norm] using hz
  · rintro ⟨w, hw, rfl⟩
    refine ⟨w - c, ?_, by rw [spot_tile, sub_add_cancel]⟩
    simpa [Port.radius, spot, dist_eq_norm] using hw

/-- The circles read from `spot c l` are the circles about `c`. -/
theorem spot_read (c : ℂ) (l s : ℝ) (z : Circle) :
    (spot c l).read s z = ((Real.exp (l + s) * z + c : ℂ) : OnePoint ℂ) := by
  rw [Port.read, spot_tile]
  rfl

/-- The two disks about `a` and `b` on the sphere; `true` marks the first. -/
def pair (a b : ℂ) (l : ℝ) (i : Bool) : Port (OnePoint ℂ) :=
  cond i (spot a l) (spot b l)

/-- Two disks of radius `R` whose centres are more than `2R` apart are legal ports. -/
theorem legal_pair {a b : ℂ} {l : ℝ} (h : 2 * Real.exp l < dist a b) :
    Legal (pair a b l) := by
  have key : Disjoint (spot a l).disk (spot b l).disk := by
    refine Set.disjoint_left.mpr fun x hx hy => ?_
    obtain ⟨w, hw, rfl⟩ := mem_spot_disk.mp hx
    obtain ⟨w', hw', he⟩ := mem_spot_disk.mp hy
    have := OnePoint.coe_injective he
    subst this
    linarith [dist_triangle_left a b w]
  refine ⟨fun i => ?_, fun i j hij => ?_⟩
  · cases i <;> simp [pair, Port.sound]
  · cases i <;> cases j
    · exact (hij rfl).elim
    · exact key.symm
    · exact key
    · exact (hij rfl).elim

/-- `A + B log |f/g|` is harmonic where `f` and `g` are analytic and nonzero. -/
theorem harmonicAt_logRatio {f g : ℂ → ℂ} {z : ℂ} (hf : AnalyticAt ℂ f z)
    (hg : AnalyticAt ℂ g z) (hf0 : f z ≠ 0) (hg0 : g z ≠ 0) (A B : ℝ) :
    HarmonicAt (fun w => A + B * (Real.log ‖f w‖ - Real.log ‖g w‖)) z := by
  have h := (harmonicAt_const A).add
    (((hf.harmonicAt_log_norm hf0).sub (hg.harmonicAt_log_norm hg0)).const_smul (c := B))
  convert h using 1

/-- A function harmonic at every point of an open set of the plane is
weakly harmonic there. -/
theorem weakHarmonic_of_harmonicAt {u : ℂ → ℝ} {W : Set ℂ} (hW : IsOpen W)
    (h : ∀ z ∈ W, HarmonicAt u z) : WeakHarmonic u W :=
  weakHarmonic_iff_wHolo.mpr (real_wHolo_iff.mpr
    ⟨fun z hz => (h z hz).1.continuousAt.continuousWithinAt, by rwa [hW.interior_eq]⟩)

/-- The function `A + B log |(w-b)/(w-c)|` on the Riemann sphere, with its
limit `A` at infinity. -/
def potential (b c : ℂ) (A B : ℝ) (x : OnePoint ℂ) : ℝ :=
  OnePoint.elim x A fun w => A + B * (Real.log ‖w - b‖ - Real.log ‖w - c‖)

/-- The potential at a finite point. -/
@[simp] theorem potential_coe (b c : ℂ) (A B : ℝ) (w : ℂ) :
    potential b c A B w = A + B * (Real.log ‖w - b‖ - Real.log ‖w - c‖) := rfl

/-- The potential in the coordinate at infinity. -/
theorem potential_sea {b c : ℂ} {A B : ℝ} {ζ : ℂ} (hb : 1 - b * ζ ≠ 0)
    (hc : 1 - c * ζ ≠ 0) :
    potential b c A B (Sail.sea ζ) =
      A + B * (Real.log ‖1 - b * ζ‖ - Real.log ‖1 - c * ζ‖) := by
  rcases eq_or_ne ζ 0 with rfl | hζ
  · simp [potential]
  rw [Sail.sea_apply, Sail.invert_coe hζ, potential_coe]
  have e (v : ℂ) (hv : 1 - v * ζ ≠ 0) :
      Real.log ‖ζ⁻¹ - v‖ = Real.log ‖1 - v * ζ‖ - Real.log ‖ζ‖ := by
    rw [show ζ⁻¹ - v = (1 - v * ζ) * ζ⁻¹ by field_simp, norm_mul, norm_inv,
      Real.log_mul (norm_ne_zero_iff.mpr hv) (inv_ne_zero (norm_ne_zero_iff.mpr hζ)),
      Real.log_inv]
    ring
  rw [e b hb, e c hc]
  ring

/-- The potential is weakly harmonic off the two points `b` and `c`. -/
theorem weakHarmonic_potential (b c : ℂ) (A B : ℝ) :
    WeakHarmonic (potential b c A B)
      {x : OnePoint ℂ | x ≠ (b : OnePoint ℂ) ∧ x ≠ (c : OnePoint ℂ)} := by
  set V := {x : OnePoint ℂ | x ≠ (b : OnePoint ℂ) ∧ x ≠ (c : OnePoint ℂ)}
  have loc : ∀ x ∈ V, ∃ t ∈ 𝓝 x, WeakHarmonic (potential b c A B) t := by
    intro x hx
    cases x with
    | infty =>
      set ρ : ℝ := 1 / (‖b‖ + ‖c‖ + 1)
      have hρ : 0 < ρ := by positivity
      have small (v : ℂ) (hv : ‖v‖ ≤ ‖b‖ + ‖c‖) (ζ : ℂ) (hζ : ζ ∈ ball (0 : ℂ) ρ) :
          1 - v * ζ ≠ 0 := by
        rw [mem_ball, dist_zero_right] at hζ
        have h1 : ‖v * ζ‖ < 1 := by
          rw [norm_mul]
          calc ‖v‖ * ‖ζ‖ ≤ (‖b‖ + ‖c‖) * ρ := by gcongr
            _ < (‖b‖ + ‖c‖ + 1) * ρ := mul_lt_mul_of_pos_right (by linarith) hρ
            _ = 1 := by simp only [ρ]; field_simp
        intro h0
        rw [sub_eq_zero] at h0
        rw [← h0, norm_one] at h1
        exact lt_irrefl _ h1
      have hb' := small b (by linarith [norm_nonneg c])
      have hc' := small c (by linarith [norm_nonneg b])
      refine ⟨Sail.sea '' ball 0 ρ, (Sail.sea.isOpen_image_of_subset_source isOpen_ball
        (subset_univ _)).mem_nhds ⟨0, mem_ball_self hρ, Sail.sea_zero⟩, ?_⟩
      have hW : WeakHarmonic
          (fun ζ : ℂ => A + B * (Real.log ‖1 - b * ζ‖ - Real.log ‖1 - c * ζ‖)) (ball 0 ρ) :=
        weakHarmonic_of_harmonicAt isOpen_ball fun ζ hζ =>
          harmonicAt_logRatio (f := fun ζ => 1 - b * ζ) (g := fun ζ => 1 - c * ζ)
            (by fun_prop) (by fun_prop) (hb' ζ hζ) (hc' ζ hζ) A B
      refine (hW.comp_hol (p := Sail.sea.symm) ?_ ?_).congr ?_
      · rintro _ ⟨ζ, -, rfl⟩
        exact Sail.sea.hol_symm (Sail.sea.map_source (mem_univ ζ))
      · rintro _ ⟨ζ, hζ, rfl⟩
        rwa [Sail.sea.left_inv (mem_univ ζ)]
      · rintro _ ⟨ζ, hζ, rfl⟩
        rw [Function.comp_apply, Sail.sea.left_inv (mem_univ ζ)]
        exact potential_sea (hb' ζ hζ) (hc' ζ hζ)
    | coe w =>
      have hwb : w ≠ b := fun e => hx.1 (by rw [e])
      have hwc : w ≠ c := fun e => hx.2 (by rw [e])
      set W := {v : ℂ | v ≠ b} ∩ {v : ℂ | v ≠ c}
      have hWo : IsOpen W := isOpen_ne.inter isOpen_ne
      refine ⟨Sail.land '' W, (Sail.land.isOpen_image_of_subset_source hWo
        (subset_univ _)).mem_nhds ⟨w, ⟨hwb, hwc⟩, rfl⟩, ?_⟩
      have hW : WeakHarmonic
          (fun v : ℂ => A + B * (Real.log ‖v - b‖ - Real.log ‖v - c‖)) W :=
        weakHarmonic_of_harmonicAt hWo fun v hv =>
          harmonicAt_logRatio (f := fun v => v - b) (g := fun v => v - c)
            (by fun_prop) (by fun_prop) (sub_ne_zero.mpr hv.1) (sub_ne_zero.mpr hv.2) A B
      refine (hW.comp_hol (p := Sail.land.symm) ?_ ?_).congr ?_
      · rintro _ ⟨v, -, rfl⟩
        exact Sail.land.hol_symm (Sail.land.map_source (mem_univ v))
      · rintro _ ⟨v, hv, rfl⟩
        rwa [Sail.land.left_inv (mem_univ v)]
      · rintro _ ⟨v, hv, rfl⟩
        rw [Function.comp_apply, Sail.land.left_inv (mem_univ v)]
        rfl
  have hc : ContinuousOn (potential b c A B) V := fun x hx => by
    obtain ⟨t, ht, h⟩ := loc x hx
    exact (h.continuousOn.continuousAt ht).continuousWithinAt
  exact WeakHarmonic.of_locally hc fun x hx => loc x (interior_subset hx)

/-- The point `c = a + (R/D)^2 (b - a)` with `R = exp l` and `D = |b - a|`. The
circle of radius `R` about `a` is an Apollonius circle for `b` and `c`. -/
def mirror (a b : ℂ) (l : ℝ) : ℂ :=
  a + (((Real.exp l / dist a b) ^ 2 : ℝ) : ℂ) * (b - a)

/-- The identity `|w-c|^2 - k|w-b|^2 = (1-k)(|w-a|^2 - k|b-a|^2)` for
`c = a + k (b - a)`. -/
theorem norm_mirror_sq (a b w : ℂ) (k : ℝ) :
    ‖w - (a + (k : ℂ) * (b - a))‖ ^ 2 - k * ‖w - b‖ ^ 2 =
      (1 - k) * (‖w - a‖ ^ 2 - k * ‖b - a‖ ^ 2) := by
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.add_re,
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.sub_im, Complex.add_im,
    Complex.mul_im]
  ring

section Mirror

variable {a b : ℂ} {l : ℝ}

/-- Separated centres are distinct. -/
theorem dist_pos_of_sep (h : 2 * Real.exp l < dist a b) : 0 < dist a b :=
  lt_trans (by positivity) h

/-- For separated centres, `L = log (D/R)` is positive. -/
theorem log_dist_sub_pos (h : 2 * Real.exp l < dist a b) : 0 < Real.log (dist a b) - l := by
  have : Real.exp l < dist a b := by linarith [Real.exp_pos l]
  have := Real.log_lt_log (Real.exp_pos l) this
  rw [Real.log_exp] at this
  linarith

/-- The displacement of `c` from `a`. -/
theorem mirror_sub (a b : ℂ) (l : ℝ) :
    mirror a b l - a = (((Real.exp l / dist a b) ^ 2 : ℝ) : ℂ) * (b - a) := by
  rw [mirror, add_sub_cancel_left]

/-- The distance from `a` to `c` is `R^2/D`. -/
theorem norm_mirror_sub (h : 2 * Real.exp l < dist a b) :
    ‖mirror a b l - a‖ = Real.exp l ^ 2 / dist a b := by
  have hD := dist_pos_of_sep h
  rw [mirror_sub, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity),
    ← dist_eq_norm, dist_comm]
  field_simp

/-- The distance from `c` to `b` is `(1 - (R/D)^2) D`. -/
theorem norm_sub_mirror (h : 2 * Real.exp l < dist a b) :
    ‖b - mirror a b l‖ = (1 - (Real.exp l / dist a b) ^ 2) * dist a b := by
  have hD := dist_pos_of_sep h
  have hk : (Real.exp l / dist a b) ^ 2 ≤ 1 := by
    rw [div_pow]
    exact (div_le_one (by positivity)).mpr (by nlinarith [Real.exp_pos l])
  rw [show b - mirror a b l = (((1 - (Real.exp l / dist a b) ^ 2 : ℝ)) : ℂ) * (b - a) by
      rw [mirror]; push_cast; ring,
    norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith), ← dist_eq_norm,
    dist_comm]

/-- The point `c` lies in the open disk of radius `R` about `a`. -/
theorem dist_mirror_lt (h : 2 * Real.exp l < dist a b) : dist (mirror a b l) a < Real.exp l := by
  have hD := dist_pos_of_sep h
  rw [dist_eq_norm, norm_mirror_sub h, div_lt_iff₀ hD]
  nlinarith [Real.exp_pos l]

/-- On the circle of radius `R` about `a`, the log ratio for `b` and `c` is `log (D/R)`. -/
theorem logRatio_first (h : 2 * Real.exp l < dist a b) {w : ℂ} (hw : dist w a = Real.exp l) :
    Real.log ‖w - b‖ - Real.log ‖w - mirror a b l‖ = Real.log (dist a b) - l := by
  have hD := dist_pos_of_sep h
  have hR := Real.exp_pos l
  have hwb : w ≠ b := by
    rintro rfl
    rw [dist_comm] at hw
    linarith
  have hw' : ‖w - a‖ = Real.exp l := by rw [← dist_eq_norm, hw]
  have hba : ‖b - a‖ = dist a b := by rw [dist_comm, dist_eq_norm]
  have e := norm_mirror_sq a b w ((Real.exp l / dist a b) ^ 2)
  rw [← mirror, hw', hba, div_pow, div_mul_cancel₀ _ (by positivity), sub_self, mul_zero,
    sub_eq_zero] at e
  have e' : ‖w - mirror a b l‖ = Real.exp l / dist a b * ‖w - b‖ :=
    (pow_left_inj₀ (norm_nonneg _) (by positivity) two_ne_zero).mp (by rw [e]; ring)
  rw [e', Real.log_mul (by positivity) (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hwb)),
    Real.log_div hR.ne' hD.ne', Real.log_exp]
  ring

/-- Off the open disk of radius `R` about `b`, the log ratio is at least `-2 log (D/R)`. -/
theorem logRatio_second (h : 2 * Real.exp l < dist a b) {w : ℂ} (hw : dist w b = Real.exp l) :
    -2 * (Real.log (dist a b) - l) ≤ Real.log ‖w - b‖ - Real.log ‖w - mirror a b l‖ := by
  have hD := dist_pos_of_sep h
  have hR := Real.exp_pos l
  have hk0 : 0 ≤ (Real.exp l / dist a b) ^ 2 := by positivity
  have hk : (Real.exp l / dist a b) ^ 2 ≤ 1 / 4 := by
    rw [div_pow, div_le_iff₀ (by positivity)]
    nlinarith
  have hbc := norm_sub_mirror h
  have hw' : ‖w - b‖ = Real.exp l := by rw [← dist_eq_norm, hw]
  have up : ‖w - mirror a b l‖ ≤ Real.exp l + dist a b := by
    calc ‖w - mirror a b l‖ ≤ ‖w - b‖ + ‖b - mirror a b l‖ :=
          norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ Real.exp l + dist a b := by
        rw [hw', hbc]
        nlinarith
  have lo : 0 < ‖w - mirror a b l‖ := by
    have := norm_sub_norm_le (b - mirror a b l) (b - w)
    rw [show b - mirror a b l - (b - w) = w - mirror a b l by ring, norm_sub_rev b w,
      hw', hbc] at this
    nlinarith
  have big : Real.exp l + dist a b ≤ dist a b ^ 2 / Real.exp l := by
    rw [le_div_iff₀ hR]
    nlinarith
  have := Real.log_le_log lo (up.trans big)
  rw [Real.log_div (by positivity) hR.ne', Real.log_pow, Real.log_exp] at this
  rw [hw', Real.log_exp]
  push_cast at this
  linarith

/-- On the circle of radius `R e^h` about `a`, with `e^h ≤ 3/2`, the log ratio is at most
`log (D/R) - 3h/16`. -/
theorem logRatio_read (h : 2 * Real.exp l < dist a b) {s : ℝ} (hs : 0 ≤ s)
    (hs' : Real.exp s ≤ 3 / 2) {w : ℂ} (hw : dist w a = Real.exp (l + s)) :
    Real.log ‖w - b‖ - Real.log ‖w - mirror a b l‖ ≤
      Real.log (dist a b) - l - 3 * s / 16 := by
  have hD := dist_pos_of_sep h
  have hR := Real.exp_pos l
  have hca := norm_mirror_sub h
  set R := Real.exp l with hRdef
  set D := dist a b with hDdef
  set k := (R / D) ^ 2 with hkdef
  have hk0 : 0 ≤ k := by positivity
  have hk : k ≤ 1 / 4 := by
    rw [hkdef, div_pow, div_le_iff₀ (by positivity)]
    nlinarith [mul_self_lt_mul_self (by positivity : 0 ≤ 2 * R) h]
  have hkD : k * D ^ 2 = R ^ 2 := by
    rw [hkdef, div_pow, div_mul_cancel₀ _ (by positivity)]
  have hρ : Real.exp (l + s) = R * Real.exp s := by rw [Real.exp_add]
  have hs1 : 1 ≤ Real.exp s := Real.one_le_exp hs
  have hRs1 : R ≤ R * Real.exp s := by
    simpa using mul_le_mul_of_nonneg_left hs1 hR.le
  have hRs2 : R * Real.exp s ≤ R * (3 / 2) := mul_le_mul_of_nonneg_left hs' hR.le
  have hw' : ‖w - a‖ = R * Real.exp s := by rw [← dist_eq_norm, hw, hρ]
  have hba : ‖b - a‖ = D := by rw [hDdef, dist_comm, dist_eq_norm]
  -- the identity at `w`
  have e := norm_mirror_sq a b w k
  rw [← mirror, hw', hba, hkD] at e
  -- bounds on `|w - c|` and `|w - b|`
  have small : R ^ 2 / D < R / 2 := by
    rw [div_lt_iff₀ hD]
    nlinarith [mul_lt_mul_of_pos_left h hR]
  have up : ‖w - mirror a b l‖ ≤ 2 * R := by
    calc ‖w - mirror a b l‖ ≤ ‖w - a‖ + ‖mirror a b l - a‖ := by
          simpa using norm_sub_le (w - a) (mirror a b l - a)
      _ ≤ 2 * R := by
        rw [hw', hca]
        linarith
  have lo : 0 < ‖w - mirror a b l‖ := by
    have := norm_sub_norm_le (w - a) (mirror a b l - a)
    rw [show w - a - (mirror a b l - a) = w - mirror a b l by ring, hw', hca] at this
    linarith
  have hwb : 0 < ‖w - b‖ := by
    have := norm_sub_norm_le (b - a) (w - a)
    rw [show b - a - (w - a) = -(w - b) by ring, norm_neg, hba, hw'] at this
    linarith
  -- the quotient `q = k |w-b|^2 / |w-c|^2`
  have hk' : 0 < k := by positivity
  have hnum : 0 < k * ‖w - b‖ ^ 2 := mul_pos hk' (pow_pos hwb 2)
  have hden : 0 < ‖w - mirror a b l‖ ^ 2 := pow_pos lo 2
  have hexp : 2 * s ≤ Real.exp s ^ 2 - 1 := by
    have := Real.add_one_le_exp (2 * s)
    rw [show 2 * s = s + s by ring, Real.exp_add] at this
    rw [sq]
    linarith
  have hq1 : k * ‖w - b‖ ^ 2 / ‖w - mirror a b l‖ ^ 2 - 1 ≤ -(3 * s / 8) := by
    rw [div_sub_one hden.ne', div_le_iff₀ hden]
    have h2 : R ^ 2 * (2 * s) ≤ R ^ 2 * (Real.exp s ^ 2 - 1) :=
      mul_le_mul_of_nonneg_left hexp (sq_nonneg R)
    have h3 : 0 ≤ R ^ 2 * (Real.exp s ^ 2 - 1) :=
      mul_nonneg (sq_nonneg R) (by linarith)
    have h4 := mul_le_mul_of_nonneg_right (show 3 / 4 ≤ 1 - k by linarith) h3
    have e2 : (R * Real.exp s) ^ 2 - R ^ 2 = R ^ 2 * (Real.exp s ^ 2 - 1) := by ring
    have hw2 : ‖w - mirror a b l‖ ^ 2 ≤ 4 * R ^ 2 := by
      calc ‖w - mirror a b l‖ ^ 2 ≤ (2 * R) ^ 2 := pow_le_pow_left₀ lo.le up 2
        _ = 4 * R ^ 2 := by ring
    have h5 := mul_le_mul_of_nonneg_left hw2 hs
    rw [e2] at e
    linarith
  have hlog := (Real.log_le_sub_one_of_pos (div_pos hnum hden)).trans hq1
  rw [Real.log_div hnum.ne' hden.ne', Real.log_mul hk'.ne' (pow_pos hwb 2).ne', Real.log_pow,
    Real.log_pow, Real.log_pow, Real.log_div hR.ne' hD.ne', hRdef, Real.log_exp] at hlog
  push_cast at hlog
  linarith

/-- The comparison function `1 + H/(3L)` on the sphere, with `L = log (D/R)` and
`H = log |(w-b)/(w-c)| - L`. It is `2/3` at infinity. -/
def gauge (a b : ℂ) (l : ℝ) : OnePoint ℂ → ℝ :=
  potential b (mirror a b l) (2 / 3) (1 / (3 * (Real.log (dist a b) - l)))

/-- The gauge is one on the first rim. -/
theorem gauge_first (h : 2 * Real.exp l < dist a b) {w : ℂ} (hw : dist w a = Real.exp l) :
    gauge a b l w = 1 := by
  have hL := log_dist_sub_pos h
  rw [gauge, potential_coe, logRatio_first h hw]
  field_simp
  ring

/-- The gauge is nonnegative on the second rim. -/
theorem gauge_second (h : 2 * Real.exp l < dist a b) {w : ℂ} (hw : dist w b = Real.exp l) :
    0 ≤ gauge a b l w := by
  have hL := log_dist_sub_pos h
  have k := logRatio_second h hw
  rw [gauge, potential_coe]
  have : 1 / (3 * (Real.log (dist a b) - l)) * (-2 * (Real.log (dist a b) - l)) ≤
      1 / (3 * (Real.log (dist a b) - l)) *
        (Real.log ‖w - b‖ - Real.log ‖w - mirror a b l‖) :=
    mul_le_mul_of_nonneg_left k (by positivity)
  have e : 1 / (3 * (Real.log (dist a b) - l)) * (-2 * (Real.log (dist a b) - l)) = -(2 / 3) := by
    field_simp
  linarith

/-- The gauge is at most `1 - h/(16L)` on the circle of radius `R e^h` about `a`. -/
theorem gauge_read (h : 2 * Real.exp l < dist a b) {s : ℝ} (hs : 0 ≤ s)
    (hs' : Real.exp s ≤ 3 / 2) {w : ℂ} (hw : dist w a = Real.exp (l + s)) :
    gauge a b l w ≤ 1 - s / (16 * (Real.log (dist a b) - l)) := by
  have hL := log_dist_sub_pos h
  have k := logRatio_read h hs hs' hw
  rw [gauge, potential_coe]
  have : 1 / (3 * (Real.log (dist a b) - l)) *
        (Real.log ‖w - b‖ - Real.log ‖w - mirror a b l‖) ≤
      1 / (3 * (Real.log (dist a b) - l)) * (Real.log (dist a b) - l - 3 * s / 16) :=
    mul_le_mul_of_nonneg_left k (by positivity)
  have e : 1 / (3 * (Real.log (dist a b) - l)) * (Real.log (dist a b) - l - 3 * s / 16) =
      1 / 3 - s / (16 * (Real.log (dist a b) - l)) := by
    field_simp
  linarith

end Mirror

/-- Maximum principle on the closed ocean: a real filling lies below every function that
is continuous on the closed ocean, weakly harmonic on the ocean and at least the data where
the closed ocean meets each disk. -/
theorem filled_le_of_sea {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [IsSurface S]
    [CompactSpace S] [ConnectedSpace S] {ι : Type} [Finite ι] [Nonempty ι]
    {P : ι → Port S} {d : ι → ℝ} {f g : S → ℝ} (hf : Filled P d f) (hp : Legal P)
    (hgc : ContinuousOn g (sea P)) (hgh : WeakHarmonic g (ocean P))
    (hb : ∀ i, ∀ x ∈ (P i).disk, x ∈ sea P → d i ≤ g x) {x : S} (hx : x ∈ sea P) :
    f x ≤ g x := by
  have hint : interior (sea P) ⊆ ocean P := by
    intro y hy
    rw [mem_ocean]
    intro i hi
    rw [← (hp.sound i).closure_core] at hi
    obtain ⟨z, hz1, hz2⟩ := mem_closure_iff.mp hi _ isOpen_interior hy
    exact mem_sea.mp (interior_subset hz1) i hz2
  have hsh : SH (fun y => f y - g y) (sea P) :=
    SH.of_interior (hf.continuous.continuousOn.sub hgc)
      ((hf.weakHarmonic.sh.sub hgh).mono hint)
  have key : ∀ y ∈ sea P, y ∉ ocean P → f y - g y ≤ 0 := by
    intro y hy hy'
    obtain ⟨i, hi⟩ : ∃ i, y ∈ (P i).disk := by
      simpa [mem_ocean] using hy'
    have e : f y = d i := hf.eq i hi
    linarith [hb i y hi hy]
  have hopen : ocean P ⊆ interior (sea P) := interior_maximal ocean_subset_sea hp.isOpen_ocean
  obtain ⟨i⟩ := ‹Nonempty ι›
  refine sub_nonpos.mp (hsh.le_const hp.isClosed_sea.isCompact hx
    (fun y _ hy => key y (hp.isClosed_sea.frontier_subset hy) fun ho => hy.2 (hopen ho))
    ⟨(P i).center, by rw [PreconnectedSpace.connectedComponent_eq_univ]; trivial,
      fun hc => key _ hc fun ho => mem_ocean.mp ho i (P i).center_mem_disk⟩)

/-- The data one on the first disk and zero on the second. -/
def unitData (i : Bool) : ℝ := cond i 1 0

/-- The filling of `unitData` lies below the gauge on the closed ocean. -/
theorem filled_le_gauge {a b : ℂ} {l : ℝ} (h : 2 * Real.exp l < dist a b)
    {f : OnePoint ℂ → ℝ} (hf : Filled (pair a b l) unitData f) {x : OnePoint ℂ}
    (hx : x ∈ sea (pair a b l)) : f x ≤ gauge a b l x := by
  have hsub : sea (pair a b l) ⊆
      {x : OnePoint ℂ | x ≠ (b : OnePoint ℂ) ∧ x ≠ (mirror a b l : OnePoint ℂ)} := by
    intro y hy
    rw [mem_sea] at hy
    refine ⟨fun e => hy false ?_, fun e => hy true ?_⟩
    · exact mem_spot_core.mpr ⟨b, by simp [Real.exp_pos], e⟩
    · exact mem_spot_core.mpr ⟨mirror a b l, dist_mirror_lt h, e⟩
  have hw := weakHarmonic_potential b (mirror a b l) (2 / 3)
    (1 / (3 * (Real.log (dist a b) - l)))
  refine filled_le_of_sea hf (legal_pair h) (hw.continuousOn.mono hsub)
    (hw.mono (ocean_subset_sea.trans hsub)) (fun i y hy hs => ?_) hx
  rw [mem_sea] at hs
  cases i with
  | true =>
    obtain ⟨w, hw1, rfl⟩ := mem_spot_disk.mp hy
    have hw2 : Real.exp l ≤ dist w a :=
      le_of_not_gt fun hlt => hs true (mem_spot_core.mpr ⟨w, hlt, rfl⟩)
    show unitData true ≤ gauge a b l w
    rw [gauge_first h (le_antisymm hw1 hw2)]
    rfl
  | false =>
    obtain ⟨w, hw1, rfl⟩ := mem_spot_disk.mp hy
    have hw2 : Real.exp l ≤ dist w b :=
      le_of_not_gt fun hlt => hs false (mem_spot_core.mpr ⟨w, hlt, rfl⟩)
    exact gauge_second h (le_antisymm hw1 hw2)

/-- The fee of the two disks with data one and zero is at least `π / (16 log (D/R))`. -/
theorem le_fee_pair {a b : ℂ} {l : ℝ} (h : 2 * Real.exp l < dist a b) :
    Real.pi / (16 * (Real.log (dist a b) - l)) ≤ fee (pair a b l) unitData := by
  have := Fresh.holds
  have := MeromorphicJets.ImmersionExistence.holds
  have hp := legal_pair h
  have hL := log_dist_sub_pos h
  have hf := hp.filled unitData
  obtain ⟨w₀, hw₀, hpw⟩ := hp.buffer
  set s := min w₀ (Real.log (3 / 2)) with hsdef
  have hs : 0 < s := lt_min hw₀ (Real.log_pos (by norm_num))
  have hW : Width (pair a b l) true s := (hpw.width hw₀ true).mono hs (min_le_left _ _)
  have hexp : Real.exp s ≤ 3 / 2 := by
    calc Real.exp s ≤ Real.exp (Real.log (3 / 2)) := Real.exp_le_exp.mpr (min_le_right _ _)
      _ = 3 / 2 := Real.exp_log (by norm_num)
  have hpt : ∀ z : Circle,
      fill (pair a b l) unitData ((pair a b l true).read s z) - unitData true ≤
        -(s / (16 * (Real.log (dist a b) - l))) := by
    intro z
    have h1 := filled_le_gauge h hf (hW.read_sea hp ⟨hs.le, le_rfl⟩ z)
    have e : (pair a b l true).read s z = ((Real.exp (l + s) * z + a : ℂ) : OnePoint ℂ) :=
      spot_read a l s z
    rw [e] at h1 ⊢
    have h2 := gauge_read h hs.le hexp (w := Real.exp (l + s) * z + a)
      (by rw [dist_eq_norm, add_sub_cancel_right, norm_mul, Complex.norm_real, Circle.norm_coe,
        mul_one, Real.norm_of_nonneg (Real.exp_pos _).le])
    have e1 : unitData true = 1 := rfl
    linarith
  have hint : ∫ z, (fill (pair a b l) unitData ((pair a b l true).read s z) - unitData true)
      ∂OAI.Analysis.Harmonic.circleMeasure ≤ -(s / (16 * (Real.log (dist a b) - l))) := by
    calc _ ≤ ∫ _z, -(s / (16 * (Real.log (dist a b) - l)))
          ∂OAI.Analysis.Harmonic.circleMeasure :=
          MeasureTheory.integral_mono (Schanuel.CAT.loop_integrable
            ((hf.continuous.comp (hW.continuous_rim le_rfl)).sub continuous_const))
            (MeasureTheory.integrable_const _) hpt
      _ = -(s / (16 * (Real.log (dist a b) - l))) := by simp
  have hinflux := rim_influx hp hf hW
  have e1 : unitData true = 1 := rfl
  have e0 : unitData false = 0 := rfl
  rw [(Fresh.scalar hp).eqn unitData, dotProduct, Fintype.sum_bool, hinflux, e0, zero_mul,
    add_zero]
  rw [e1] at hint ⊢
  rw [one_mul]
  have : 2 * Real.pi / s * ∫ z, (fill (pair a b l) unitData ((pair a b l true).read s z) - 1)
      ∂OAI.Analysis.Harmonic.circleMeasure ≤
      2 * Real.pi / s * -(s / (16 * (Real.log (dist a b) - l))) :=
    mul_le_mul_of_nonneg_left hint (by positivity)
  have e2 : 2 * Real.pi / s * -(s / (16 * (Real.log (dist a b) - l))) =
      -(Real.pi / (8 * (Real.log (dist a b) - l))) := by
    field_simp
    ring
  have e3 : Real.pi / (16 * (Real.log (dist a b) - l)) =
      Real.pi / (8 * (Real.log (dist a b) - l)) / 2 := by
    field_simp
    ring
  linarith

section Roof

variable {U : TopologicalSpace.Opens ℂ} {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S]
  {p : S → U}

/-- First sheets go to the first disk and second sheets to the second. -/
def side {G : Type} : G ⊕ G → Bool := Sum.elim (fun _ => true) (fun _ => false)

/-- Each value of `side` is taken `Nat.card G` times. -/
theorem ncard_side {G : Type} (i : Bool) :
    {j : G ⊕ G | side j = i}.ncard = Nat.card G := by
  cases i
  · rw [show {j : G ⊕ G | side j = false} = range Sum.inr by
      ext j; cases j <;> simp [side]]
    exact Set.ncard_range_of_injective Sum.inr_injective
  · rw [show {j : G ⊕ G | side j = true} = range Sum.inl by
      ext j; cases j <;> simp [side]]
    exact Set.ncard_range_of_injective Sum.inl_injective

/-- The globe map at a point of the roof is the value of the cover. -/
theorem globe_iota {r : Roof p} (hW : r.World) (x : r.T) :
    r.globe (r.cap.ι x) = ((r.b x : ℂ) : OnePoint ℂ) :=
  (hW.fiber x _).mpr ⟨1, rfl⟩

/-- The globe map on a window is a translation. -/
theorem globe_win {r : Roof p} (hC : r.Clean) (hW : r.World) (x : r.T) {z : ℂ}
    (hz : z ∈ (window r.b x).source) :
    r.globe (r.win x z) = (((r.b x : ℂ) + z : ℂ) : OnePoint ℂ) := by
  rw [hC.apply, globe_iota hW, hC.clear.add x hz]

/-- The globe map exhibits the lifted pair of holes as a pullback of the two disks on the
sphere: each base disk has exactly the lifted disks over it, with matching rims. -/
theorem reads_duo (r : Roof p) (hU : (U : Set ℂ)ᶜ.Finite) {x y : r.T} {l : ℝ}
    (h : Twins U (r.b x) (r.b y) l) :
    Reads (r.duo x y l) (pair (r.b x) (r.b y) l) r.globe side := by
  have := Portage.holds
  have hC := Portage.clean r
  have hW := Portage.world r hU
  have hQ := hC.duo_legal h
  -- each lifted disk is a window over one of the two base disks
  have hfam : ∀ j, ∃ x' : r.T, r.duo x y l j = r.bin x' l ∧
      closedBall (r.b x' : ℂ) (Real.exp l) ⊆ U ∧
      pair (r.b x) (r.b y) l (side j) = spot (r.b x') l := by
    rintro (γ | γ)
    · exact ⟨γ.val x, rfl, by rw [deck_act γ x]; exact h.left, by rw [deck_act γ x]; rfl⟩
    · exact ⟨γ.val y, rfl, by rw [deck_act γ y]; exact h.right, by rw [deck_act γ y]; rfl⟩
  -- each base disk has all its lifts among the lifted disks
  have hbase : ∀ i : Bool, ∃ x₀ : r.T, pair (r.b x) (r.b y) l i = spot (r.b x₀) l ∧
      closedBall (r.b x₀ : ℂ) (Real.exp l) ⊆ U ∧
      ∀ γ : deck r.b, ∃ j, r.duo x y l j = r.bin (γ.val x₀) l := by
    rintro (_ | _)
    · exact ⟨y, rfl, h.right, fun γ => ⟨Sum.inr γ, rfl⟩⟩
    · exact ⟨x, rfl, h.left, fun γ => ⟨Sum.inl γ, rfl⟩⟩
  refine ⟨hW.hol, ?_, ?_, ?_⟩
  · intro y' hy'
    rw [mem_ocean] at hy' ⊢
    intro i hi
    obtain ⟨x₀, hP, hball, hlift⟩ := hbase i
    rw [hP] at hi
    obtain ⟨w, hw, he⟩ := mem_spot_disk.mp hi
    have hz : w - r.b x₀ ∈ (window r.b x₀).source :=
      hC.clear.ball x₀ hball (by simpa [dist_eq_norm] using hw)
    have hb := hC.clear.add x₀ hz
    rw [add_sub_cancel] at hb
    obtain ⟨γ, hγ⟩ := (hW.fiber (window r.b x₀ (w - r.b x₀)) y').mp (by rw [he, hb])
    obtain ⟨j, hj⟩ := hlift γ
    refine hy' j ?_
    rw [hj, hγ, ← hC.clear.deck_eq γ x₀ hz, ← hC.apply]
    exact ⟨w - r.b x₀, by simpa [dist_eq_norm, Port.radius, Roof.bin] using hw, rfl⟩
  · intro j y' hy'
    obtain ⟨x', hQj, hball, hP⟩ := hfam j
    rw [hQj] at hy'
    rw [hP]
    obtain ⟨z, hz, rfl⟩ := hy'
    have hz' : z ∈ (window r.b x').source :=
      hC.clear.ball x' hball (by simpa [Port.radius, Roof.bin] using hz)
    rw [show (r.bin x' l).tile = r.win x' from rfl, globe_win hC hW x' hz']
    exact mem_spot_disk.mpr ⟨_, by simpa [dist_eq_norm, Port.radius, Roof.bin] using hz,
      rfl⟩
  · intro j z
    obtain ⟨x', hQj, -, hP⟩ := hfam j
    have hs := (hQ.sound j).buffer_sound
    rw [hQj] at hs ⊢
    rw [hP]
    filter_upwards [hs.filter_mono nhdsWithin_le_nhds] with s hs'
    have hz : ((r.bin x' l).add s).radius * (z : ℂ) ∈ (window r.b x').source := by
      rw [← hC.source x']
      exact hs' (by simp [Port.radius_pos, abs_of_pos])
    rw [Port.read, show (r.bin x' l).tile = r.win x' from rfl, globe_win hC hW x' hz, spot_read]
    congr 1
    simp only [Port.radius, Port.level_add, Roof.bin]
    ring

/-- A uniform resistance estimate for the scalar problem: `Anchor.UnitCapacity` of #2933 with
`capacity` unfolded, with the constant `16/π`.
Proof: from `le_fee_pair` and `reads_duo`. -/
theorem exists_unit_capacity_bound :
    ∃ C > (0 : ℝ), ∀ {U : TopologicalSpace.Opens ℂ}, (U : Set ℂ)ᶜ.Finite →
      ∀ {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] {p : S → U}
        (r : Roof p) {x y : r.T} {l : ℝ}, Twins U (r.b x) (r.b y) l →
        1 ≤ C * (Real.log (dist (r.b x : ℂ) (r.b y : ℂ)) - l) *
          r.tab x y l (fun _ => (1 : ℝ)) (fun _ => 0) := by
  refine ⟨16 / Real.pi, by positivity, ?_⟩
  intro U hU S _ _ p r x y l h
  have := Portage.holds
  have := Fresh.holds
  have := MeromorphicJets.ImmersionExistence.holds
  have := Fresh.pure
  have pull := (reads_duo r hU h).pull (legal_pair h.sep) ((Portage.clean r).duo_legal h)
    (ncard_side (G := deck r.b)) unitData
  have e : unitData ∘ side = Sum.elim (fun _ : deck r.b => (1 : ℝ)) (fun _ => 0) := by
    funext j
    cases j <;> rfl
  rw [e] at pull
  have hcard : (0 : ℝ) < Nat.card (deck r.b) := Nat.cast_pos.mpr Nat.card_pos
  rw [Roof.tab, pull, mul_div_cancel_left₀ _ hcard.ne']
  have hL := log_dist_sub_pos h.sep
  have hπ := Real.pi_pos
  calc (1 : ℝ) = 16 / Real.pi * (Real.log (dist (r.b x : ℂ) (r.b y : ℂ)) - l) *
        (Real.pi / (16 * (Real.log (dist (r.b x : ℂ) (r.b y : ℂ)) - l))) := by
        field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left (le_fee_pair h.sep) (mul_pos (by positivity) hL).le

end Roof

end

end SectionConjecture.LogBound.SeedEstimates.UnitCapacityBound
