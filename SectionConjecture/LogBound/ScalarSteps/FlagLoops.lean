import SectionConjecture.LogBound.PassiveWindows.JointCast
import SectionConjecture.LogBound.ScalarSteps.SourceStep

/-!
# From a horizontal flag disk to the recentered scalar loop

Use the full endpoint flags in trcal 449–475 and pojunction 163–201.
At a good boundary point the integral lift can depend on that point.
Its reduction is the specified jump. This is the finite-error version
of the start and exit argument in `FlagConstruction.Hop.Rated.disk`.
Here the scale is fixed and the output is a loop in the recentered space.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.ScalarSteps

noncomputable section

open OAI.NumberTheory.Transcendence PeriodBounds
open Schanuel Circuit CAT Presentation Filter Matrix
open HodgeBounds Arena PadicSchanuel Polylogarithm Polylogarithm.Shape
open scoped Alphabet Topology

variable [Digit] [Arena.Facts] {A : Arena} (G : Glow A)
  {X : Type} [PeriodBounds.Alphabet X] [AddCommGroup X]
  {s : Shape} {N : ℕ} [NeZero N] {w : s.Code} {i : s.Q}
  {D L H J k τ B : ℝ} {K : ℕ}

/-- Recenter the full loop and its centre with the same shift. No
pointwise choice of new representatives is needed. -/
theorem thaw_loop (hJ : 0 ≤ J) (f : C(Circle, A X)) (hf : ∀ z, Caps 0 L (f z)) :
    ∃ v : C(Circle, G X), wCenter v = thaw G J (wCenter f) ∧
      ∀ z, v z = thaw G J (f z) := by
  let w : C(Circle, A X) := ⟨_, (A.wMap_shift J).continuous.comp f.continuous⟩
  have cap (z) : Caps 0 (L + J) (w z) := thaw_input hJ (hf z)
  let v : C(Circle, G X) :=
    ⟨_, (G.continuousOn_record _).comp_continuous w.continuous cap⟩
  refine ⟨v, ?_, fun _ => rfl⟩
  rw [← G.record_wCenter w cap v (fun _ => rfl), ← (A.wMap_shift J).map f w (fun _ => rfl)]
  rfl

/-- For a fixed cap and logarithmic width bound, the radius can be
chosen before the disk tolerance and the height. -/
theorem cap_radius (hk : 1 < k) (hw : width X ≤ D * Real.log k)
    {x y : A X} (hx : Caps 0 L x) (hy : Caps 0 L y) :
    dist x y ≤ 2 * L * √D * √(Real.log k) := by
  let t : Therm := ⟨0, L, hx.ordered⟩
  let a : t.Span := ⟨0, le_rfl, hx.ordered⟩
  have bound {u : A X} (hu : Caps 0 L u) : dist u (A.anchor X 0) ≤ L * √(width X) := by
    simpa [t, a, Therm.width] using DigitBand.BandLemmas.dist_anchor t hu a
  have hd : 0 ≤ D := nonneg_of_mul_nonneg_left ((width_nonneg X).trans hw) (Real.log_pos hk)
  calc
    _ ≤ L * √(width X) + L * √(width X) :=
      (dist_triangle_right _ _ _).trans (add_le_add (bound hx) (bound hy))
    _ = 2 * L * √(width X) := by ring
    _ ≤ 2 * L * √(D * Real.log k) :=
      mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hw) (mul_nonneg (by norm_num) hx.ordered)
    _ = _ := by rw [Real.sqrt_mul hd, ← mul_assoc]

variable {α β δ : ℝ} {a b : s.Q → ℂ} {l : s.Label w i N}
  {p : GL s.Wire (ZMod N) →* Equiv.Perm X} {x y : A X}

omit [Arena.Facts] [PeriodBounds.Alphabet X] [AddCommGroup X] in
/-- A lift at one good point suffices. Apply the integral change on
the full flag and only then use closeness to the starting endpoint. -/
theorem flag_exit {g : ℂ → GL s.Wire ℂ} (hg : HorizontalFlagDisk H K a b l g)
    (read : GL s.Wire ℂ → A X)
    (left : ∀ Z, s.GradedGLBounds H K Z → s.Close H Z (s.flag w a) → dist (read Z) x ≤ α)
    (change : ∀ (M : GL s.Wire ℤ) Z, s.GradedGLBounds H K Z →
      s.GradedGLBounds H K (GeneralLinearGroup.map (Int.castRingHom ℂ) M * Z) →
      dist (read (GeneralLinearGroup.map (Int.castRingHom ℂ) M * Z))
        (run (p (GeneralLinearGroup.map (Int.castRingHom (ZMod N)) M)) (read Z)) ≤ β)
    {z : Circle} (hz : z ∈ l.good) :
    dist (read (g z)) (run (p (l.jump z)) x) ≤ β + α := by
  obtain ⟨Z, hZ, close, M, jump, lift⟩ := hg.exit z hz
  have trim := hg.trims z (by simp)
  rw [lift] at trim
  have bound := change M Z hZ trim
  rw [jump, ← lift] at bound
  exact (dist_triangle ..).trans (add_le_add bound
    ((dist_run _ _ _).trans_le (left Z hZ close)))

/-- The good-set permutations must respect addition only where used.
No assumption on their values on the exceptional set is needed. -/
theorem thaw_jump (hJ : 0 ≤ J) (e : Equiv.Perm X)
    (he : ∀ x y, e (x + y) = e x + e y) (hx : Caps 0 L x) (hy : Caps 0 L y) :
    dist (thaw G J y) (run e (thaw G J x)) = dist y (run e x) := by
  let r : X ≃+ X := { e with map_add' := he }
  change dist (thaw G J y) (run r.toEquiv (thaw G J x)) = _
  rw [← thaw_run G r hJ hx, dist_thaw G hJ hy (hx.run r)]

/-- The two estimates on a flag realization used for every horizontal
disk of the same height and order. The approximation is to the full
matrix reading, independently of the endpoints or jump labels. -/
structure FlagReading (p : GL s.Wire (ZMod N) →* Equiv.Perm X)
    (read : GL s.Wire ℂ → A X) (H : ℝ) (K : ℕ) (L δ β : ℝ) : Prop where
  disk (g : ℂ → GL s.Wire ℂ)
      (h : Interpolation.Horizontal (fun j => (s.grade j : ℤ)) (fun t => (g t).val))
      (bound : ∀ z ∈ Metric.closedBall (0 : ℂ) 1, s.GradedGLBounds H K (g z)) :
    ∃ d : ℂ → A X, WHolo d (Metric.closedBall 0 1) ∧
      ∀ z ∈ Metric.closedBall (0 : ℂ) 1, Caps 0 L (d z) ∧ dist (d z) (read (g z)) ≤ δ
  change (M : GL s.Wire ℤ) (Z : GL s.Wire ℂ) :
    s.GradedGLBounds H K Z →
    s.GradedGLBounds H K (GeneralLinearGroup.map (Int.castRingHom ℂ) M * Z) →
    dist (read (GeneralLinearGroup.map (Int.castRingHom ℂ) M * Z))
      (run (p (GeneralLinearGroup.map (Int.castRingHom (ZMod N)) M)) (read Z)) ≤ β

variable {read : GL s.Wire ℂ → A X}

omit [Arena.Facts] [PeriodBounds.Alphabet X] in
/-- Read the horizontal disk on the full flags, using the start test at
zero and the exit test at each good boundary point. The exceptional set
and all of the jumps are those of the original label. -/
theorem FlagReading.loop (q : FlagReading p read H K L δ β)
    (disk : HasHorizontalDisk τ H K a b l)
    (left : ∀ Z, s.GradedGLBounds H K Z → s.Close H Z (s.flag w a) → dist (read Z) x ≤ α)
    (right : ∀ Z, s.GradedGLBounds H K Z → s.Close H Z (s.flag w b) → dist (read Z) y ≤ α) :
    ∃ f : C(Circle, A X), (∀ z, Caps 0 L (f z)) ∧ dist (wCenter f) y ≤ δ + α ∧
      ∀ z ∈ l.good, dist (f z) (run (p (l.jump z)) x) ≤ δ + (β + α) := by
  obtain ⟨g, hg⟩ := disk.runs
  obtain ⟨d, hd, bound⟩ := q.disk g hg.horiz hg.trims
  let f : C(Circle, A X) := ⟨_, hd.continuousOn.comp_continuous continuous_subtype_val
    (fun _ => by simp)⟩
  refine ⟨f, fun z => (bound z (by simp)).1, ?_, ?_⟩
  · have eq : d 0 = fill f 0 := hd.eq_fill f (fun _ => rfl) (by simp)
    rw [fill_zero] at eq
    rw [← eq]
    exact (dist_triangle ..).trans (add_le_add (bound 0 (by simp)).2
      (right _ (hg.trims 0 (by simp)) hg.start))
  · intro z hz
    exact (dist_triangle ..).trans (add_le_add (bound z (by simp)).2
      (flag_exit hg read left q.change hz))

/-- The radius allowance depends only on the cap and the logarithmic
width coefficient. It is fixed before the loop tolerance. -/
theorem FlagReading.recenter (q : FlagReading p read H K L δ β)
    (hk : 1 < k) (hw : width X ≤ D * Real.log k) (hJ : 0 ≤ J)
    (room : 2 * L * √D < √2 * B) (hb : 0 ≤ β)
    (small : δ + (β + α) < √2 * √(Real.log k) * (τ / 2))
    (disk : HasHorizontalDisk τ H K a b l)
    (add : ∀ z ∈ l.good, ∀ u v, p (l.jump z) (u + v) = p (l.jump z) u + p (l.jump z) v)
    (hx : Caps 0 L x) (hy : Caps 0 L y)
    (left : ∀ Z, s.GradedGLBounds H K Z → s.Close H Z (s.flag w a) → dist (read Z) x ≤ α)
    (right : ∀ Z, s.GradedGLBounds H K Z → s.Close H Z (s.flag w b) → dist (read Z) y ≤ α) :
    ∃ (η R : ℝ) (f : C(Circle, G X)),
      η < √2 * √(Real.log k) * (τ / 2) ∧ R < √2 * √(Real.log k) * B ∧
      dist (wCenter f) (thaw G J y) ≤ η ∧ (∀ z, dist (f z) (thaw G J x) ≤ R) ∧
      ∀ z ∈ l.good, dist (f z) (run (p (l.jump z)) (thaw G J x)) ≤ η := by
  obtain ⟨f, cap, centre, exit⟩ := q.loop disk left right
  obtain ⟨v, hv, values⟩ := thaw_loop G hJ f cap
  refine ⟨_, 2 * L * √D * √(Real.log k), v, small, ?_, ?_, ?_, ?_⟩
  · exact (mul_lt_mul_of_pos_right room (Real.sqrt_pos.mpr (Real.log_pos hk))).trans_eq (by ring)
  · rw [hv, dist_thaw G hJ (caps_wCenter f cap) hy]
    exact centre.trans (by linarith only [hb])
  · intro z
    rw [values, dist_thaw G hJ (cap z) hx]
    exact cap_radius hk hw (cap z) hx
  · intro z hz
    rw [values, thaw_jump G hJ _ (add z hz) hx (cap z)]
    exact exit z hz

/-- Choose the log disks for the perturbed data and the recentered
loops for the limiting endpoints together. Additivity is needed only
on the subgroup of returns, even if the full permutation action does
not preserve addition. -/
theorem FlagReading.menus (q : FlagReading p read H K L δ β)
    {ι : Type} {scale : ThermalScale ι} {C : ℕ} (hk : 1 < k)
    (hw : width X ≤ D * Real.log k) (hJ : 0 ≤ J) (room : 2 * L * √D < √2 * B) (hb : 0 ≤ β)
    (small : δ + (β + α) < √2 * √(Real.log k) * (τ / 2))
    (supply : DiskEstimates s C K τ H) (order : H ^ K ≤ (N : ℝ))
    (code : s.CodeBounds w (H ^ C))
    {u : Bool → s.Q → ℂ} {v : Bool → ι → s.Q → ℂ}
    (ends : ∀ a, s.AdmissibleEndpoint w H (u a))
    (off : ∀ a b, EqOutside i (u a) (u b))
    (drift : ∀ a, Tendsto (v a) scale.U (𝓝 (u a)))
    (fixed : ∀ a b, ∀ᶠ j in scale.U, EqOutside i (v a j) (v b j))
    (add : ∀ e ∈ s.returns w i (ZMod N), ∀ x y, p e (x + y) = p e x + p e y)
    (x : Bool → A X) (cap : ∀ a, Caps 0 L (x a))
    (near : ∀ a Z, s.GradedGLBounds H K Z → s.Close H Z (s.flag w (u a)) →
      dist (read Z) (x a) ≤ α) :
    ∃ m : Bool → Bool → Finset (s.Label w i N),
      (∀ a b, ∀ l ∈ m a b, HasHorizontalDisk τ H K (u a) (u b) l) ∧
      (∀ a b, ∃ B', ∀ᶠ j in scale.U, HasLogDisks H B' (m a b) (v a j) (v b j)) ∧
      ∀ a b, ∀ l ∈ m a b, ∃ (η R : ℝ) (f : C(Circle, G X)),
        η < √2 * √(Real.log k) * (τ / 2) ∧ R < √2 * √(Real.log k) * B ∧
        dist (wCenter f) (thaw G J (x b)) ≤ η ∧ (∀ z, dist (f z) (thaw G J (x a)) ≤ R) ∧
        ∀ z ∈ l.good, dist (f z) (run (p (l.jump z)) (thaw G J (x a))) ≤ η := by
  obtain ⟨m, tests, fetch⟩ := ScalarSteps.menus supply order code ends off drift fixed
  refine ⟨m, tests, fetch, fun a b l hl => ?_⟩
  exact q.recenter G hk hw hJ room hb small (tests a b l hl)
    (fun z _ => add _ (l.mem_returns z)) (cap a) (cap b) (near a) (near b)

end

end SectionConjecture.LogBound.ScalarSteps
