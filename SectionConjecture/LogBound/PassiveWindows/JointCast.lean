import OAI.NumberTheory.Transcendence.PeriodBounds.DiagramBounds.DiskComparison
import OAI.NumberTheory.Transcendence.PeriodBounds.DiagramBounds.ThermalRealization
import OAI.AlgebraicGeometry.ZilberPink.Grid.Scales

/-!
# The two centres at a common cast

The finite comparison of trcal 153–189 uses a reference on the whole
register. Attach the very same two ancillary states and modes to it
as to the two seeds. Only the centres are assumed to be a tensor.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.PassiveWindows.JointCast

noncomputable section

open OAI.NumberTheory.Transcendence PeriodBounds
open Schanuel Circuit CAT Presentation Filter
open HodgeBounds RecoveryOrders
open scoped Alphabet Topology

variable [Digit] [OperatorBounds] [Stabilize.{1,1}]
  {A : Arena} {G : Glow A} {F : ThermalInput} {S : Mask (Safe F.C.mood)}
  (r s : RecoveryOrders G F S)
  {X Y : Type} [PeriodBounds.Alphabet X] [PeriodBounds.Alphabet Y] {P Q : SeedTable}
  (d : SeedPreparation P X) (e : SeedPreparation Q Y)

/-- Add each preparation's ancillary state and modes in its own
output layout. The input can mix the moving and scalar pages. -/
def install (n : ℕ) (x : AuxiliaryCompletion F.C S (F.page n (X × Y))) :
    AuxiliaryCompletion F.C S (r.table n (X × d.W) d.pile ◇ s.table n (Y × e.W) e.pile) :=
  let z := run (invG (F.zipG n X Y)) x
  let p := run weaveG (z ⊠ ((r.dress n d.anc).val ⊠ (s.dress n e.anc).val))
  let w := run (F.zipG n X d.W ⨷ F.zipG n Y e.W) p
  run weaveG (w ⊠ (r.restful n d.pile ⊠ s.restful n e.pile))

theorem install_dist (n : ℕ) (x y : AuxiliaryCompletion F.C S (F.page n (X × Y))) :
    dist (install r s d e n x) (install r s d e n y) = dist x y := by
  unfold install
  simp only [dist_run, dist_pack_right]

omit [Digit] [OperatorBounds] [Stabilize] in
private theorem weave_pair {R : Type*} [GateSystem R] {Z : R → Type*} [Wires Z]
    {A B C D : R} (x : Z A) (y : Z B) (p : Z C) (q : Z D) :
    run weaveG ((x ⊠ y) ⊠ p ⊠ q) = (x ⊠ p) ⊠ y ⊠ q := by
  simp [weaveG, wakeG, run_seq]

theorem install_zip (n : ℕ) (x : AuxiliaryCompletion F.C S (F.page n X))
    (y : AuxiliaryCompletion F.C S (F.page n Y)) :
    install r s d e n (run (F.zipG n X Y) (x ⊠ y)) =
      pack (X := AuxiliaryCompletion F.C S) (r.adorn d n x) (s.adorn e n y) := by
  unfold install adorn
  dsimp only
  erw [run_inv, weave_pair, run_par, weave_pair]

variable [AddCommGroup X] [AddCommGroup Y]

/-- Pair the actual moving and scalar outputs before finite approximation.
The two orders here share the season, but the ancillary lists need not
have the same size. -/
def outputs (J : ℝ) (x : A X) (y : A Y) (c : r.Cast) :=
  pack (X := AuxiliaryCompletion F.C S) (r.target d J c x) (s.target e J c y)

variable [∀ R, WSpace (Dome F.C S R)]

/-- Only the first play is a product. The comparison is on the same
cast at both targets and the prescribed joint reference. -/
theorem dist_lim (h : r.Hot) (J : ℝ) (x : A X) (y : A Y) {z : G (X × Y)}
    {a : ∀ c : r.Cast, Dome F.C S (F.page c.n (X × Y))} (ha : r.season.Plays z a) :
    Tendsto (fun c : r.Cast =>
      dist (outputs r s d e J x y c) (install r s d e c.n (a c).val) / uMac F.k c.n)
      r.season.L (𝓝 (dist (thaw G J x ⊠ thaw G J y) z / √(Real.log F.k))) := by
  have hxy := h.promises.prod (r.season.plays_act (thaw G J x))
    (r.season.plays_act (thaw G J y))
  have hh := (h.promises.dist_lim hxy ha).div_const (√(Real.log F.k))
  refine hh.congr' (Eventually.of_forall fun c => ?_)
  dsimp only [outputs, target]
  erw [← install_zip, install_dist]
  rw [mac, div_mul_eq_div_div]
  rfl

open OAI.AlgebraicGeometry.ZilberPink.Grid

omit [Digit] [OperatorBounds] [Stabilize] in
/-- The cast index is three higher than the exponent of the source
signal. The factor two cancels the cap width of the original distance. -/
theorem native_scale (k : ℝ) (m : ℕ) :
    uMac k (m + 3) = 2 * signal k m := by
  rw [uMac, signal_succ, signal_succ, signal_succ, mul_div_cancel_left₀ _ (by positivity),
    ← mul_assoc, Real.mul_self_sqrt (by norm_num)]

omit [Digit] [OperatorBounds] [Stabilize] in
theorem native_error {k d B ε : ℝ} {m n : ℕ} (hk : 1 < k) (hn : n = m + 3)
    (h : |d / uMac k n - B / √(Real.log k)| < ε / 2) :
    |d - B / (ScaleCap.width * √(Real.log k)) * signal k m| < ε * signal k m := by
  have hs := signal_pos hk m
  rw [hn, native_scale] at h
  rw [rig_width]
  calc
    _ = |d / (2 * signal k m) - B / √(Real.log k)| * (2 * signal k m) := by
      conv_rhs => rhs; rw [← abs_of_pos (by positivity : 0 < 2 * signal k m)]
      rw [← abs_mul]
      congr 1
      rw [sub_mul, div_mul_cancel₀ _ (by positivity)]
      simp only [div_eq_mul_inv, mul_inv, inv_inv]
      ring
    _ < ε / 2 * (2 * signal k m) := mul_lt_mul_of_pos_right h (by positivity)
    _ = _ := by ring

variable [Arena.Facts]

omit [OperatorBounds] [Stabilize] in
/-- The common recentering may start below zero. Include a long ray
by choosing the interval wide enough for that ray as well as the
capped products. -/
theorem recentered {l u J : ℝ} {x : A X} {y : A Y} {z : A (X × Y)}
    (hJ : 0 ≤ l + J) (hx : Arena.Caps l u x) (hy : Arena.Caps l u y)
    (hz : Arena.Caps l u z) :
    dist (thaw G J x ⊠ thaw G J y) (thaw G J z) = dist (x ⊠ y) z := by
  have px : Arena.Caps 0 (u + J) (A.shift x J) := (hx.shift J).mono hJ le_rfl
  have py : Arena.Caps 0 (u + J) (A.shift y J) := (hy.shift J).mono hJ le_rfl
  have pz : Arena.Caps 0 (u + J) (A.shift z J) := (hz.shift J).mono hJ le_rfl
  unfold thaw
  rw [← G.record_pack px py, G.dist_record (px.pack py) pz, ← A.shift_pack]
  exact A.dist_shift_shift ..

/-- The comparison on the original product at each sufficiently late
cast, for the actual source scale. The reference is only required to
realize the prescribed joint state in the same season. -/
theorem comparison (h : r.Hot) (hk : 1 < F.k) {l u J ε : ℝ} (he : 0 < ε)
    {x : A X} {y : A Y} {z : A (X × Y)}
    (hJ : 0 ≤ l + J) (hx : Arena.Caps l u x) (hy : Arena.Caps l u y)
    (hz : Arena.Caps l u z)
    {a : ∀ c : r.Cast, Dome F.C S (F.page c.n (X × Y))}
    (ha : r.season.Plays (thaw G J z) a) :
    ∀ᶠ c : r.Cast in r.season.L, ∀ m, c.n = m + 3 →
      |dist (outputs r s d e J x y c) (install r s d e c.n (a c).val) -
        dist (x ⊠ y) z / (ScaleCap.width * √(Real.log F.k)) * signal F.k m| <
          ε * signal F.k m := by
  have hlim := dist_lim r s d e h J x y ha
  rw [recentered (G := G) hJ hx hy hz] at hlim
  filter_upwards [Metric.tendsto_nhds.mp hlim _ (half_pos he)] with c hc m hm
  rw [Real.dist_eq] at hc
  exact native_error hk hm hc

/-- The joint expression in the old finite register. Attach the two
prescribed ancillary expressions and two resting mode registers. -/
def warm (n : ℕ) (b : SeedExpr (X × Y)) :
    Hall F.C (r.table n (X × d.W) d.pile ◇ s.table n (Y × e.W) e.pile) :=
  let z := run (invG (F.zipG n X Y)) ((r.K n).warm F.C b)
  let p := run weaveG (z ⊠ (((r.K n).warm F.C d.anc) ⊠ ((s.K n).warm F.C e.anc)))
  let w := run (F.zipG n X d.W ⨷ F.zipG n Y e.W) p
  run weaveG (w ⊠ (hallO F.C (((r.K n).modes d.pile).safe F.C.mood) ⊠
    hallO F.C (((s.K n).modes e.pile).safe F.C.mood)))

omit [AddCommGroup X] [AddCommGroup Y] [Arena.Facts] in
/-- The installation of the exact finite model is the one used in
the convergence statement. There is no approximation in this step. -/
theorem put_warm (h : r.Hot) (hs : s.Hot) (n : ℕ) (b : SeedExpr (X × Y)) :
    AuxiliaryCompletion.put S (warm r s d e n b) =
      install r s d e n (r.dress n b).val := by
  simp only [warm, install, h.dress_val, hs.dress_val, AuxiliaryCompletion.put_run,
    AuxiliaryCompletion.put_pack]
  rfl

/-- The actual reference with the original passive slots. The two
centres and the reference use one recentering depth and one cast.
The reference expression need not be a product. -/
theorem warm_comparison (h : r.Hot) (hs : s.Hot) (hk : 1 < F.k)
    {l u J ε : ℝ} (he : 0 < ε) {x : A X} {y : A Y} {z : A (X × Y)}
    (hJ : 0 ≤ l + J) (hx : Arena.Caps l u x) (hy : Arena.Caps l u y)
    (hz : Arena.Caps l u z) (b : SeedExpr (X × Y)) (hb : b.eval G = thaw G J z) :
    ∀ᶠ c : r.Cast in r.season.L, ∀ m, c.n = m + 3 →
      |dist (outputs r s d e J x y c) (AuxiliaryCompletion.put S (warm r s d e c.n b)) -
        dist (x ⊠ y) z / (ScaleCap.width * √(Real.log F.k)) * signal F.k m| <
          ε * signal F.k m := by
  have hp := h.plays_dress b
  rw [hb] at hp
  filter_upwards [comparison r s d e h hk he hJ hx hy hz hp] with c hc m hm
  rw [put_warm r s d e h hs]
  exact hc m hm

/-- On a tray with extra slots, use the very same warm expression
with fresh origins. This is the unnormalized distance of the finite
comparison on the old slots, before choosing phase approximations. -/
theorem padded_comparison (h : r.Hot) (hs : s.Hot) (hk : 1 < F.k)
    {l u J ε : ℝ} (he : 0 < ε) {x : A X} {y : A Y} {z : A (X × Y)}
    (hJ : 0 ≤ l + J) (hx : Arena.Caps l u x) (hy : Arena.Caps l u y)
    (hz : Arena.Caps l u z) (b : SeedExpr (X × Y)) (hb : b.eval G = thaw G J z) :
    ∀ᶠ c : r.Cast in r.season.L, ∀ m, c.n = m + 3 → ∀ T : Safe F.C.mood,
      |dist (outputs r s d e J x y c ⊠ AuxiliaryCompletion.o F.C S T)
        (AuxiliaryCompletion.put S (warm r s d e c.n b ⊠ hallO F.C T)) -
        dist (x ⊠ y) z / (ScaleCap.width * √(Real.log F.k)) * signal F.k m| <
          ε * signal F.k m := by
  filter_upwards [warm_comparison r s d e h hs hk he hJ hx hy hz b hb] with c hc m hm T
  rw [AuxiliaryCompletion.put_pack, AuxiliaryCompletion.put_hallO, dist_pack_right]
  exact hc m hm

/-- Compare the split and transported scalar centres in their common
output register. Both see the same ancillary states, even when their
macroscopic distance is positive. -/
theorem scalar_comparison (h : r.Hot) (hk : 1 < F.k) {l u J ε : ℝ} (he : 0 < ε)
    {x y : A X} (hJ : 0 ≤ l + J) (hx : Arena.Caps l u x) (hy : Arena.Caps l u y) :
    ∀ᶠ c : r.Cast in r.season.L, ∀ m, c.n = m + 3 →
      |dist (r.target d J c x) (r.target d J c y) -
        dist x y / (ScaleCap.width * √(Real.log F.k)) * signal F.k m| <
          ε * signal F.k m := by
  have hp : dist (thaw G J x) (thaw G J y) = dist x y :=
    (G.dist_record ((hx.shift J).mono hJ le_rfl) ((hy.shift J).mono hJ le_rfl)).trans
      (A.dist_shift_shift ..)
  have ht := (h.promises.dist_act (thaw G J x) (thaw G J y)).div_const (√(Real.log F.k))
  rw [hp] at ht
  filter_upwards [Metric.tendsto_nhds.mp ht _ (half_pos he)] with c hc m hm
  apply native_error hk hm
  rw [Real.dist_eq] at hc
  rw [target, target, dist_adorn, mac, div_mul_eq_div_div]
  exact hc

/-- Spend the macroscopic transport error and the cast error in
source units. No absolute error is repeated once per window. -/
theorem scalar_small (h : r.Hot) (hk : 1 < F.k) {l u J ε : ℝ} (he : 0 < ε)
    {x y : A X} (hJ : 0 ≤ l + J) (hx : Arena.Caps l u x) (hy : Arena.Caps l u y)
    (hb : dist x y / (ScaleCap.width * √(Real.log F.k)) ≤ ε / 32) :
    ∀ᶠ c : r.Cast in r.season.L, ∀ m, c.n = m + 3 →
      dist (r.target d J c x) (r.target d J c y) ≤ ε / 16 * signal F.k m := by
  filter_upwards [scalar_comparison r d h hk (show 0 < ε / 32 by positivity) hJ hx hy]
    with c hc m hm
  have hh := (abs_lt.mp (hc m hm)).2
  have hle := mul_le_mul_of_nonneg_right hb (signal_pos hk m).le
  linarith

/-- Use half of the geometric budget in `exists_references` for the
cast. The other half allows a change of representative at the original
centre. A single event works for every choice of additional slots and
every original full reading within this tolerance. The scalar estimate
uses the very same cast, preparation and recentering. -/
theorem calibrated (h : r.Hot) (hs : s.Hot) (hk : 1 < F.k)
    {l u J ε : ℝ} (he : 0 < ε) {x : A X} {y y₀ : A Y} {z : A (X × Y)}
    (hJ : 0 ≤ l + J) (hx : Arena.Caps l u x) (hy : Arena.Caps l u y)
    (hy₀ : Arena.Caps l u y₀) (hz : Arena.Caps l u z)
    (b : SeedExpr (X × Y)) (hb : b.eval G = thaw G J z)
    (hc : dist y₀ y / (ScaleCap.width * √(Real.log F.k)) ≤ ε / 32) :
    ∀ᶠ c : r.Cast in r.season.L, ∀ m, c.n = m + 3 →
      dist (s.target e J c y₀) (s.target e J c y) ≤ ε / 16 * signal F.k m ∧
      ∀ (T : Safe F.C.mood) (D : ℝ),
        |dist (x ⊠ y) z / (ScaleCap.width * √(Real.log F.k)) - D| ≤ ε / 128 →
        |dist (outputs r s d e J x y c ⊠ AuxiliaryCompletion.o F.C S T)
          (AuxiliaryCompletion.put S (warm r s d e c.n b ⊠ hallO F.C T)) -
          D * signal F.k m| ≤ ε / 64 * signal F.k m := by
  have hg := padded_comparison r s d e h hs hk (show 0 < ε / 128 by positivity)
    hJ hx hy hz b hb
  have ht : ∀ᶠ c : r.Cast in r.season.L, ∀ m, c.n = m + 3 →
      dist (s.target e J c y₀) (s.target e J c y) ≤ ε / 16 * signal F.k m := by
    filter_upwards [scalar_small r e h hk he hJ hy₀ hy hc] with c hi m hm
    simpa only [target, dist_adorn] using hi m hm
  filter_upwards [hg, ht] with c cg ct m hm
  refine ⟨ct m hm, fun T D hD => ?_⟩
  refine (abs_sub_le _ _ _).trans ((add_le_add (cg m hm T).le ?_).trans
    (show ε / 128 * signal F.k m + ε / 128 * signal F.k m ≤ _ from le_of_eq (by ring)))
  rw [← sub_mul, abs_mul, abs_of_pos (signal_pos hk m)]
  exact mul_le_mul_of_nonneg_right hD (signal_pos hk m).le

end
end SectionConjecture.LogBound.PassiveWindows.JointCast
