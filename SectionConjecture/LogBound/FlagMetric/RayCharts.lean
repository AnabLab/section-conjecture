import SectionConjecture.LogBound.FlagMetric.Attach
import OAI.NumberTheory.Transcendence.PeriodBounds.DiagramBounds.Recentering
import OAI.NumberTheory.Transcendence.PeriodBounds.ResidueLength.QuotientShift

/-!
# Recording a nested restriction ray

At an ordinary index of the flag construction, keep the quotient charts
used in the successive shifts. Only their first projections have to be
additive. The resulting joint reference is realized by the same nested
tiles after recentering (trcal 153–189).
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.FlagMetric

noncomputable section

open OAI.NumberTheory.Transcendence PeriodBounds HodgeBounds
open Schanuel.Circuit Schanuel.CAT Arena
open OAI.AlgebraicGeometry.ZilberPink.Grid SurfaceEnergy
open scoped Alphabet

attribute [local instance] Arena.Facts.holds

/-- A finite list of ordinary restriction charts, with the outer chart
first. The section need not be a homomorphism. -/
inductive RayCharts : (X : Type) → [Alphabet X] → [AddCommGroup X] → Type 1
  | cold (X : Type) [Alphabet X] [AddCommGroup X] : RayCharts X
  | step {X Q K : Type} [Alphabet X] [Alphabet Q] [Alphabet K]
      [AddCommGroup X] [AddCommGroup Q] (e : X ≃ Q × K)
      (add : ∀ x y, (e (x + y)).1 = (e x).1 + (e y).1) (q : RayCharts Q) : RayCharts X

namespace RayCharts

variable {X Q K : Type} [Alphabet X] [Alphabet Q] [Alphabet K]
  [AddCommGroup X] [AddCommGroup Q] {A : Arena} (G : Glow A)

/-- One shift of the inner restrictions per chart. -/
def ray (A : Arena) (b s : ℝ) : {X : Type} → [Alphabet X] → [AddCommGroup X] → RayCharts X → A X
  | _, _, _, @cold X _ _ => A.anchor X b
  | _, _, _, @step _ _ _ _ _ _ _ _ e _ q =>
    attach e b (q.ray A (b + s) s)

/-- The corresponding tile expression, using the very same charts. -/
def expr (b s : ℝ) : {X : Type} → [Alphabet X] → [AddCommGroup X] → RayCharts X → SeedExpr X
  | _, _, _, @cold X _ _ => .tile X b
  | _, _, _, @step _ _ K _ _ _ _ _ e _ q =>
    .perm e.symm (.tensor (q.expr (b + s) s) (.tile K b))

/-- The number of successive restrictions, before choosing a ray time. -/
def depth : {X : Type} → [Alphabet X] → [AddCommGroup X] → RayCharts X → ℕ
  | _, _, _, @cold _ _ _ => 0
  | _, _, _, @step _ _ _ _ _ _ _ _ _ _ q => q.depth + 1

/-- The form depends on the depth and temperatures alone. -/
def form (b s : ℝ) : ℕ → ResidueForm
  | 0 => .tile b
  | n + 1 => .perm (.tensor (form (b + s) s n) (.tile b))

theorem expr_form (q : RayCharts X) (b s : ℝ) :
    (q.expr b s).form = form b s q.depth := by
  induction q generalizing b with
  | cold => rfl
  | step e h q ih => simp only [expr, SeedExpr.form, depth, form, ih]

theorem shift_ray (q : RayCharts X) (A : Arena) (b s t : ℝ) :
    A.shift (q.ray A b s) t = q.ray A (b + t) s := by
  induction q generalizing b with
  | cold => rw [ray, A.shift_anchor, ray]
  | step e h q ih =>
    rw [ray, ray, attach, ← A.run_shift, A.shift_pack, ih, A.shift_anchor,
      add_right_comm b s t]
    rfl

theorem ray_step (e : X ≃ Q × K) (h : ∀ x y, (e (x + y)).1 = (e x).1 + (e y).1)
    (q : RayCharts Q) (A : Arena) (b s : ℝ) :
    (step e h q).ray A b s = attach e b (A.shift (q.ray A b s) s) := by
  rw [shift_ray, ray]

theorem ray_zero (q : RayCharts X) (A : Arena) (b : ℝ) :
    q.ray A b 0 = A.anchor X b := by
  induction q with
  | cold => rfl
  | step e h q ih => rw [ray, add_zero, ih, attach_cold]

theorem eval_zero (q : RayCharts X) {b : ℝ} (hb : 0 ≤ b) :
    (q.expr b 0).eval G = G.tile X b := by
  induction q with
  | cold => simp [expr, max_eq_left hb]
  | step e h q ih =>
    rw [expr, SeedExpr.eval, SeedExpr.eval, add_zero, ih, SeedExpr.eval, max_eq_left hb,
      ← G.tile_prod _ _ hb, G.run_tile e.symm hb]

private theorem anchor_mid (A : Arena) (X : Type) [Alphabet X] (b c : ℝ) :
    chord (A.anchor X b) (A.anchor X c) halfTime = A.anchor X ((b + c) / 2) := by
  have h : chord b c halfTime = (b + c) / 2 := by
    rw [real_chord, coe_halfTime]
    ring
  rw [← h]
  symm
  apply eq_chord <;> simp [dist_anchor, mul_assoc]

private theorem tile_mid (X : Type) [Alphabet X] [AddCommGroup X] {b c : ℝ}
    (hb : 0 ≤ b) (hc : 0 ≤ c) :
    chord (G.tile X b) (G.tile X c) halfTime = G.tile X ((b + c) / 2) := by
  rw [← G.record_anchor _ hb, ← G.record_anchor _ hc,
    ← G.record_chord (A.caps_anchor hb (le_max_left b c)) (A.caps_anchor hc (le_max_right b c)),
    anchor_mid, G.record_anchor _ (by positivity)]

private theorem ray_mid (q : RayCharts X) (A : Arena) (b c s t : ℝ) :
    chord (q.ray A b s) (q.ray A c t) halfTime = q.ray A ((b + c) / 2) ((s + t) / 2) := by
  induction q generalizing b c with
  | cold => exact anchor_mid A _ b c
  | @step X Q K _ _ _ _ _ e h q ih =>
    rw [ray, ray, ray, attach, attach, ← run_chord]
    erw [chord_pack (q.ray A (b+s) s) (q.ray A (c+t) t) (A.anchor K b) (A.anchor K c), ih,
      show (b + s + (c + t)) / 2 = (b + c) / 2 + (s + t) / 2 by ring, anchor_mid]
    rfl

private theorem eval_mid (q : RayCharts X) {b c s t : ℝ} (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hs : 0 ≤ s) (ht : 0 ≤ t) :
    chord ((q.expr b s).eval G) ((q.expr c t).eval G) halfTime =
      (q.expr ((b + c) / 2) ((s + t) / 2)).eval G := by
  have hm : 0 ≤ (b + c) / 2 := by positivity
  induction q generalizing b c with
  | cold X =>
    simpa only [expr, SeedExpr.eval, max_eq_left hb, max_eq_left hc, max_eq_left hm]
      using tile_mid G X hb hc
  | @step X Q K _ _ _ _ _ e h q ih =>
    let := groupFor K
    simp only [expr, SeedExpr.eval, max_eq_left hb, max_eq_left hc, max_eq_left hm,
      ← run_chord]
    erw [chord_pack ((q.expr (b+s) s).eval G) ((q.expr (c+t) t).eval G) (G.tile K b) (G.tile K c),
      ih (add_nonneg hb hs) (add_nonneg hc ht) (by positivity), tile_mid G K hb hc]
    rw [show (b + s + (c + t)) / 2 = (b + c) / 2 + (s + t) / 2 by ring]

omit [AddCommGroup X] [AddCommGroup Q] [Alphabet X] [Alphabet Q] in
private theorem tile_attach_attach {R L : Type} [Alphabet L] (e : X ≃ Q × K) (f : Q ≃ R × L)
    {b : ℝ} (hb : 0 ≤ b) (y : G R) :
    run e.symm (run f.symm (y ⊠ G.tile L b) ⊠ G.tile K b) =
      run (refineChart e f).symm (y ⊠ G.tile (L × K) b) := by
  apply run_injective (refineChart e f)
  rw [G.tile_prod _ _ hb, show (refineChart e f).symm = (invG (refineChart e f) : _ ⇝ X)
    from rfl, run_inv']
  change run ((e : X ⇝ Q × K) ⨟ ((f : Q ⇝ R × L) ⨷ (idG : K ⇝ K)) ⨟
    (assocG : (R × L) × K ⇝ R × (L × K))) _ = _
  rw [run_seq, show e.symm = (invG e : _ ⇝ X) from rfl, run_inv', run_seq,
    run_par, show f.symm = (invG f : _ ⇝ Q) from rfl, run_inv', run_id, run_assoc]

omit [AddCommGroup X] [AddCommGroup Q] [Alphabet X] [Alphabet Q] [Alphabet K] in
private theorem append_mid {V : Type → Type 1} [Wires V] [∀ X, MetricSpace (V X)]
    [∀ X, Space (V X)] [IsometricGates V] [Nice V] (e : X ≃ Q × K)
    (x y : V Q) (z : V K) :
    chord (run e.symm (x ⊠ z)) (run e.symm (y ⊠ z)) halfTime =
      run e.symm (chord x y halfTime ⊠ z) := by
  rw [← run_chord, chord_pack x y z z]
  simp

/-- The middle of the outer two-level ray and the ray with the outer
increment set to zero. Work at twice the prescribed time on both. -/
private theorem record_mid (e : X ≃ Q × K)
    (add : ∀ x y, (e (x + y)).1 = (e x).1 + (e y).1)
    (q : RayCharts Q) {b s u : ℝ} (hb : 0 ≤ b) (hs : 0 ≤ s)
    (cp : Caps 0 u (attach e b (q.ray A b (2 * s))))
    (eq : G.record (attach e b (q.ray A b (2 * s))) =
      run e.symm ((q.expr b (2 * s)).eval G ⊠ G.tile K b)) :
    ∃ v, Caps 0 v (attach e b (q.ray A (b + s) s)) ∧
      G.record (attach e b (q.ray A (b + s) s)) =
        run e.symm ((q.expr (b + s) s).eval G ⊠ G.tile K b) := by
  have hbs : b ≤ b + 2 * s := by linarith
  have ht := hb.trans hbs
  have ht' : 0 ≤ 2 * s := by positivity
  obtain ⟨cx, ex⟩ := G.record_bilevel_spec e add hb hbs
  have r := q.ray_mid A (b + 2 * s) b 0 (2 * s)
  have w := q.eval_mid G ht hb le_rfl ht'
  rw [ray_zero, show (b + 2 * s + b) / 2 = b + s by ring, show (0 + 2 * s) / 2 = s by ring] at r
  rw [eval_zero G q ht, show (b + 2 * s + b) / 2 = b + s by ring,
    show (0 + 2 * s) / 2 = s by ring] at w
  let v := 2 * (b + 2 * s) - b
  have cx' := cx.mono le_rfl (le_max_left v u)
  have cy' := cp.mono le_rfl (le_max_right v u)
  unfold attach at cy' eq ⊢
  rw [← r, ← append_mid]
  refine ⟨_, cx'.chord cy' halfTime, ?_⟩
  rw [G.record_chord cx' cy', ex, eq, Glow.bilevel, append_mid, w]

private theorem record_outer (e : X ≃ Q × K)
    (add : ∀ x y, (e (x + y)).1 = (e x).1 + (e y).1)
    (q : RayCharts Q) {b s : ℝ} (hb : 0 ≤ b) (hs : 0 ≤ s) :
    ∃ v, Caps 0 v (attach e b (q.ray A (b + s) s)) ∧
      G.record (attach e b (q.ray A (b + s) s)) =
        run e.symm ((q.expr (b + s) s).eval G ⊠ G.tile K b) := by
  induction q generalizing X K s with
  | cold =>
    obtain ⟨cp, eq⟩ := G.record_bilevel_spec e add hb (le_add_of_nonneg_right hs)
    rw [ray, expr, SeedExpr.eval, max_eq_left (add_nonneg hb hs)]
    exact ⟨_, cp, eq⟩
  | step f hf q ih =>
    have h : ∀ x y, (refineChart e f (x + y)).1 =
        (refineChart e f x).1 + (refineChart e f y).1 := by
      intro x y
      change (f (e (x + y)).1).1 = (f (e x).1).1 + (f (e y).1).1
      rw [add, hf]
    obtain ⟨u, cp, eq⟩ := ih (refineChart e f) h (show 0 ≤ 2 * s by positivity)
    apply record_mid G e add _ hb hs (u := u)
    · rw [ray, attach_attach]
      exact cp
    · rw [ray, attach_attach, eq, expr, SeedExpr.eval, SeedExpr.eval, SeedExpr.eval,
        max_eq_left hb, tile_attach_attach G e f hb]

/-- Recoding the original ray in the shifted chart needs no carry
estimate, regardless of the number of restrictions. -/
theorem record_ray (q : RayCharts X) {b s : ℝ} (hb : 0 ≤ b) (hs : 0 ≤ s) :
    ∃ v, Caps 0 v (q.ray A b s) ∧ G.record (q.ray A b s) = (q.expr b s).eval G := by
  cases q with
  | cold =>
    rw [ray, expr, SeedExpr.eval, max_eq_left hb]
    exact ⟨b, A.caps_anchor hb le_rfl, G.record_anchor _ hb⟩
  | step e h q =>
    rw [ray, expr, SeedExpr.eval, SeedExpr.eval, SeedExpr.eval, max_eq_left hb]
    exact record_outer G e h q hb hs

/-- The common recentering used for the two source centres realizes
the actual joint reference by the nested tile expression. -/
theorem eval_thaw (q : RayCharts X) {l J s : ℝ} (hJ : 0 ≤ l + J) (hs : 0 ≤ s) :
    (q.expr (l + J) s).eval G = thaw G J (q.ray A l s) := by
  rw [thaw, shift_ray]
  obtain ⟨_, _, eq⟩ := q.record_ray G hJ hs
  exact eq.symm

/-- Enlarge the caps of both centres to include the full ray. This
works also for rays longer than the original temperature interval. -/
theorem caps_ray (G : Glow A) (q : RayCharts X) (l : ℝ) {s : ℝ} (hs : 0 ≤ s) :
    ∃ u, Caps l u (q.ray A l s) := by
  obtain ⟨t, ht, _⟩ := q.record_ray G (le_refl 0) hs
  have := ht.shift l
  rw [shift_ray, zero_add] at this
  exact ⟨_, this⟩

end RayCharts
end

end SectionConjecture.LogBound.FlagMetric
