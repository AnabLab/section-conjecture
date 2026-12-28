import SectionConjecture.LogBound.PassiveWindows.JointCast
import SectionConjecture.LogBound.ScalarSteps.SourceStep

/-!
# Scalar loops on a single cast

For the horizontal disks of trcal 449–495, transfer the centre and the
whole boundary to the same played endpoints. The permutation at the
boundary may jump. Only the set of possible permutations has to be finite.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.ScalarSteps

noncomputable section

open OAI.NumberTheory.Transcendence PeriodBounds
open Schanuel Circuit CAT Presentation Filter
open HodgeBounds RecoveryOrders
open scoped Alphabet Topology

section

/-- The gate on a replicated page acts by the given alphabet permutation at every
site, with the same labels as the limiting scalar step. -/
def pageAction (F : ThermalInput) (n : ℕ) {H : Type*} [Monoid H]
    {X : Type} [Finite X] [Nonempty X] (pc : H →* Equiv.Perm X) (j : F.ι) :
    H →* Equiv.Perm ((F.page n X).post j) where
  toFun g := rowMap _ (pc g) j
  map_one' := by
    rw [map_one]
    ext x
    rfl
  map_mul' g h := by
    rw [map_mul]
    ext x
    rfl

variable [OperatorBounds] [Stabilize.{1,1}]

/-- The dome error against a jump in the alphabet action is the cell error
against its replicated permutation. Use it before selecting a finite representative. -/
theorem dist_cell_pageAction (F : ThermalInput) {S : Mask (Safe F.C.mood)} (n : ℕ)
    {H : Type*} [Monoid H] {X : Type} [Finite X] [Nonempty X]
    (pc : H →* Equiv.Perm X) (g : H) (x y : Dome F.C S (F.page n X)) :
    dist y.val.cell (run (MatrixIso.perm fun j => pageAction F n pc j g) x.val.cell) =
      dist y (run (F.mapG n (pc g)) x) := rfl


end

variable [Digit] [OperatorBounds] [Stabilize.{1,1}]
  {A : Arena} {G : Glow A} {F : ThermalInput} {S : Mask (Safe F.C.mood)}
  {r : RecoveryOrders G F S} [∀ R, WSpace (Dome F.C S R)]
  {X : Type} [PeriodBounds.Alphabet X] {x y : G X}
  {a b : ∀ c : r.Cast, Dome F.C S (F.page c.n X)}

private theorem cast_radius (h : r.Hot) (ha : r.season.Plays x a)
    (f : C(Circle, G X)) {δ : ℝ} (hd : 0 < δ) :
    ∀ᶠ c : r.Cast in r.season.L, ∀ z, dist (c.act (f z)) (a c) / F.unit c.n ≤
      dist (f z) x + δ := by
  have ks := (isCompact_range f.continuous).union (isCompact_singleton (x := x))
  filter_upwards [(h.promises.picture X).compact ks (half_pos hd),
    ha.eventually _ (half_pos hd)] with c hc hx
  intro z
  have hf := (abs_lt.mp (hc (f z) (Or.inl (Set.mem_range_self z)) x (Or.inr rfl))).2
  rw [dist_comm] at hx
  apply (div_le_div_of_nonneg_right (dist_triangle _ (c.act x) _) (F.unit_pos c.n).le).trans
  rw [add_div]
  linarith

private theorem cast_centre (h : r.Hot) (hb : r.season.Plays y b)
    (f : C(Circle, G X)) {δ : ℝ} (hd : 0 < δ) :
    ∀ᶠ c : r.Cast in r.season.L, dist (wCenter (c.act.comp f)) (b c) / F.unit c.n ≤
      dist (wCenter f) y + δ := by
  have lim := h.promises.dist_lim (r.season.plays_act (wCenter f)) hb
  filter_upwards [(h.promises.picture X).disk f (half_pos hd),
    lim.eventually (gt_mem_nhds (lt_add_of_pos_right _ (half_pos hd)))] with c disk hc
  have hf := disk 0 (by simp)
  rw [fill_zero, fill_zero] at hf
  apply (div_le_div_of_nonneg_right (dist_triangle _ (c.act (wCenter f)) _)
    (F.unit_pos c.n).le).trans
  rw [add_div]
  exact (add_le_add hf.le hc.le).trans_eq (by ring)

/-- The good set uses its given jumps. The cast is uniform over the
circle even when the map to permutations is discontinuous. -/
theorem cast_loop (h : r.Hot) (ha : r.season.Plays x a) (hb : r.season.Plays y b)
    (f : C(Circle, G X)) (jump : Circle → X ≃ X) (good : Set Circle)
    {η L ε B : ℝ} (he : η < ε) (hL : L < B)
    (centre : dist (wCenter f) y ≤ η) (radius : ∀ z, dist (f z) x ≤ L)
    (boundary : ∀ z ∈ good, dist (f z) (run (jump z) x) ≤ η) :
    ∀ᶠ c : r.Cast in r.season.L, dist (wCenter (c.act.comp f)) (b c) ≤ F.unit c.n * ε ∧
      (∀ z, dist (c.act (f z)) (a c) ≤ F.unit c.n * B) ∧ ∀ z ∈ good,
        dist (c.act (f z)) (run (F.mapG c.n (jump z)) (a c)) ≤ F.unit c.n * ε := by
  have moves := Filter.eventually_all.mpr fun e : X ≃ X =>
    cast_radius h (h.promises.gate e ha) f (sub_pos.mpr he)
  filter_upwards [cast_centre h hb f (sub_pos.mpr he), cast_radius h ha f (sub_pos.mpr hL),
    moves] with c hc hr hm
  have pos := F.unit_pos c.n
  refine ⟨(div_le_iff₀' pos).mp (hc.trans ?_), fun z =>
    (div_le_iff₀' pos).mp ((hr z).trans ?_), fun z hz =>
    (div_le_iff₀' pos).mp ((hm (jump z) z).trans ?_)⟩
  · linarith only [centre]
  · linarith only [radius z]
  · linarith only [boundary z hz]

open PadicSchanuel Polylogarithm Polylogarithm.Shape FourierFrames Matrix

variable {s : Shape} {N : ℕ} [NeZero N] {w : s.Code} {i : s.Q}
  {τ B : ℝ}

/-- All four menus at once, with the signal and the two factors used
by `source_leg_of_menu`. Each limiting loop can have its own slack. -/
theorem cast_menu (h : r.Hot) (u : Bool → G X)
    (v : Bool → ∀ c : r.Cast, Dome F.C S (F.page c.n X))
    (hv : ∀ i, r.season.Plays (u i) (v i))
    (p : GL s.Wire (ZMod N) →* Equiv.Perm X)
    (menu : Bool → Bool → Finset (s.Label w i N))
    (loops : ∀ a b, ∀ l ∈ menu a b, ∃ (η L : ℝ) (f : C(Circle, G X)),
      η < √2 * √(Real.log F.k) * (τ / 2) ∧ L < √2 * √(Real.log F.k) * B ∧
      dist (wCenter f) (u b) ≤ η ∧ (∀ z, dist (f z) (u a) ≤ L) ∧
      ∀ z ∈ l.good, dist (f z) (run (p (l.jump z)) (u a)) ≤ η) :
    ∀ᶠ c : r.Cast in r.season.L, ∀ a b, ∀ l ∈ menu a b,
      ∃ f : C(Circle, Dome F.C S (F.page c.n X)),
        dist (wCenter f) (v b c) ≤ signal F.k c.n * τ / 2 ∧
        (∀ z, dist (f z) (v a c) ≤ signal F.k c.n * B) ∧ ∀ z ∈ l.good,
          dist (f z).val.cell
            (run (MatrixIso.perm fun j => pageAction F c.n p j (l.jump z)) (v a c).val.cell) ≤
              signal F.k c.n * τ / 2 := by
  refine Filter.eventually_all.mpr fun a => Filter.eventually_all.mpr fun b =>
    (Filter.eventually_all_finset (menu a b)).mpr fun l hl => ?_
  obtain ⟨η, L, f, he, hL, hc, hr, hb⟩ := loops a b l hl
  filter_upwards [cast_loop h (hv a) (hv b) f (fun z => p (l.jump z)) l.good he hL hc hr hb]
    with c hloop
  have scale : F.unit c.n * (√2 * √(Real.log F.k)) = signal F.k c.n := by
    rw [mul_comm (√2), ← mul_assoc, ← mac, uMac, div_mul_cancel₀ _ (by positivity)]
  refine ⟨c.act.comp f, ?_⟩
  rw [← scale, mul_assoc (F.unit c.n) _ B, mul_div_assoc, mul_assoc (F.unit c.n)]
  refine ⟨hloop.1, hloop.2.1, fun z hz => ?_⟩
  rw [dist_cell_pageAction]
  exact hloop.2.2 z hz

end

end SectionConjecture.LogBound.ScalarSteps
