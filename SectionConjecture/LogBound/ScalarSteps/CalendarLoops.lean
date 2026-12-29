import SectionConjecture.LogBound.ScalarSteps.CalendarFlags

/-!
# Measured boundary loops for the shared scalar calendar

For the two full endpoint flags in trcal 449–475 and pojunction 146–201,
choose the same representatives for all four ordered pairs. A good point
on a horizontal disk has its own integral lift of the prescribed jump.
Uniformity over the point and then over the label avoids a bound on the
size of a return menu.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.ScalarSteps

open OAI.NumberTheory.Transcendence Schanuel MovingFlags Growth
open PadicSchanuel Polylogarithm Matrix Filter Metric Topology
open Circuit CAT
open Polylogarithm.Shape

variable {ι : Type} {s : Shape} {D N : ℕ} {ρ : ℝ}
    [StateSpace.Facts] {B : ScaledFamily ι} {K S : LogScale B.U} {R : ℕ} {η : ℝ}
    (F : Measurement B K S N R η)

/-- The measured loop for a prescribed scalar label. The centre is compared
with the target. On the good set the full source register is acted on by
the dual of the prescribed jump (trcal 449–475 and pojunction 163–201). -/
def CalendarLoop {A : StateSpace} {c : s.Code} {j : s.Q} {b : ℕ}
    (w ε : ℝ) (x y : A (ComplexDigits b s.Wire)) (l : s.Label c j (2 ^ b)) : Prop :=
  ∃ f : C(Circle, A (ComplexDigits b s.Wire)),
    (∀ t, StateSpace.Caps 0 1 (f t)) ∧ √w * dist (wCenter f) y < ε ∧
      ∀ t ∈ l.good, √w * dist (f t) (run (ComplexDigits.dual (l.jump t)) x) < ε

private theorem calendar_same (hρ : 0 < ρ) (hk : ∀ i, 0 < K.height i)
    (room : 10 * D + 10 * s.R ≤ N) {x y : ι → GL s.Wire ℂ}
    (hx : ∀ᶠ i in B.U, s.GradedGLBounds (2 * ρ * K.height i ^ 9) D (x i))
    (hy : ∀ᶠ i in B.U, s.GradedGLBounds (2 * ρ * K.height i ^ 9) D (y i))
    (close : ∀ᶠ i in B.U, s.Close (2 * ρ * K.height i ^ 9) (x i) (y i)) :
    F.x (s.series (10 * D) B.U y) = F.x (s.series (10 * D) B.U x) := by
  have eq := calendar_relabel F hρ hk room hx hy (fun _ => 1)
    (by simpa only [map_one, one_mul] using close)
  simp only [map_one] at eq
  exact eq.trans (LimitState.relabel_refl _)

variable {c : ι → s.Code} {j : ι → s.Q} {a b : ι → s.Q → ℂ}
    {x y : StateFamily B (fun i => ComplexDigits (screen K R i) s.Wire)}

private theorem loop_on_disk (hρ : 0 < ρ) (hk : ∀ i, 0 < K.height i)
    (room : 10 * D + 10 * s.R ≤ N)
    (ha : ∀ᶠ i in B.U, s.GradedGLBounds (2 * ρ * K.height i ^ 9) D (s.flag (c i) (a i)))
    (hb : ∀ᶠ i in B.U, s.GradedGLBounds (2 * ρ * K.height i ^ 9) D (s.flag (c i) (b i)))
    (hx : x.Represents (F.x (s.series (10 * D) B.U (fun i => s.flag (c i) (a i)))))
    (hy : y.Represents (F.x (s.series (10 * D) B.U (fun i => s.flag (c i) (b i)))))
    {ε : ℝ} (he : 0 < ε)
    (l : ∀ i, s.Label (c i) (j i) (2 ^ screen K R i)) (g : ι → ℂ → GL s.Wire ℂ)
    (disk : ∀ᶠ i in B.U, HorizontalFlagDisk (2 * ρ * K.height i ^ 9) D (a i) (b i) (l i) (g i)) :
    ∀ᶠ i in B.U, CalendarLoop (B.weight i) ε (x i) (y i) (l i) := by
  obtain ⟨p, hol, cap, _, approx⟩ :=
    calendar_disk F hρ hk room (g := g) (disk.mono fun _ h => h.horiz)
      (disk.mono fun _ h => h.trims)
  have center := approx _ hb y hy ε he
  have boundary : ∀ᶠ i in B.U, ∀ t ∈ (l i).good,
      √(B.weight i) * dist (p i t) (run (ComplexDigits.dual ((l i).jump t)) (x i)) < ε := by
    apply MeasurementData.uniform_map
    intro t ht
    have exit (i) (hi : HorizontalFlagDisk (2 * ρ * K.height i ^ 9) D (a i) (b i) (l i) (g i))
        (h : t i ∈ (l i).good) := hi.exit (t i) h
    choose! Z hZ close M jump lift using exit
    have hz := (disk.and ht).mono fun i h => hZ i h.1 h.2
    -- Compare the endpoint with the bounded preimage before applying the
    -- lift. No operator norm bound on the integer matrix is needed.
    have eq := calendar_same F hρ hk room hz ha
      ((disk.and ht).mono fun i h => close i h.1 h.2)
    have bound := approx Z hz x (eq ▸ hx) ε he
    filter_upwards [disk, ht, bound] with i hi hit h
    have v := h (t i) (by simp) (M i) (by
      rw [lift i hi hit]
      intro u v
      rw [dist_self]
      exact (Real.exp_pos _).le)
    rw [dist_comm, ← jump i hi hit]
    exact v
  filter_upwards [disk, center, boundary] with i hi cen bd
  let f : C(Circle, B.arena i (ComplexDigits (screen K R i) s.Wire)) :=
    ⟨fun z => p i z, (hol i).continuousOn.comp_continuous continuous_subtype_val
      (fun _ => by simp)⟩
  refine ⟨f, fun t => cap i t (by simp), ?_, bd⟩
  have h := cen 0 (by simp) 1 (by
    rw [map_one, one_mul]
    intro u v
    rw [dist_comm]
    exact hi.start u v)
  rw [map_one] at h
  have hf : p i 0 = fill f 0 := (hol i).eq_fill f (fun _ => rfl) (by simp)
  rw [fill_zero] at hf
  rw [← hf, dist_comm]
  have hid : run (1 : Equiv.Perm (ComplexDigits (screen K R i) s.Wire)) (y i) = y i :=
    run_id _
  rwa [hid] at h

/-- Uniform at the calendar height over all labels admitting a horizontal
disk, with the two endpoint representatives fixed first. In particular
the number of labels in a return menu may grow with the height.
See trcal 449–475 and pojunction 163–201. -/
theorem calendar_loops (hρ : 0 < ρ) (hk : ∀ i, 0 < K.height i)
    (room : 10 * D + 10 * s.R ≤ N)
    (ha : ∀ᶠ i in B.U, s.GradedGLBounds (2 * ρ * K.height i ^ 9) D (s.flag (c i) (a i)))
    (hb : ∀ᶠ i in B.U, s.GradedGLBounds (2 * ρ * K.height i ^ 9) D (s.flag (c i) (b i)))
    (hx : x.Represents (F.x (s.series (10 * D) B.U (fun i => s.flag (c i) (a i)))))
    (hy : y.Represents (F.x (s.series (10 * D) B.U (fun i => s.flag (c i) (b i)))))
    (j : ι → s.Q) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ i in B.U, ∀ l : s.Label (c i) (j i) (2 ^ screen K R i),
      (∃ g, HorizontalFlagDisk (2 * ρ * K.height i ^ 9) D (a i) (b i) l g) →
      CalendarLoop (B.weight i) ε (x i) (y i) l := by
  let : ∀ i, Nonempty (s.Label (c i) (j i) (2 ^ screen K R i)) :=
    fun _ => ⟨⟨∅, 0, 0, fun _ h => (Set.notMem_empty _ h).elim⟩⟩
  apply MeasurementData.uniform_map
  intro l hl
  have disks (i) (h : ∃ g, HorizontalFlagDisk (2 * ρ * K.height i ^ 9) D (a i) (b i) (l i) g) := h
  choose! g hg using disks
  exact loop_on_disk F hρ hk room ha hb hx hy he l g (hl.mono hg)

omit [StateSpace.Facts] in
/-- A band of radius at least five times the disk exponent eventually
contains the required dyadic order, on the same calendar as the endpoints. -/
theorem calendar_order (wide : 5 * D ≤ R) :
    ∀ᶠ i in B.U, K.height i ^ (10 * D) ≤ ((2 ^ screen K R i : ℕ) : ℝ) := by
  filter_upwards [K.grows.eventually (WeightCut.power_lower 1),
    K.grows.eventually (eventually_ge_atTop 1)] with i hi hk
  rw [one_mul] at hi
  rw [Nat.cast_pow, Nat.cast_ofNat, screen, WeightCut.band, ← WeightCut.radius_add,
    WeightCut.radius, pow_mul (2 : ℝ)]
  exact (pow_le_pow_right₀ hk (show 10 * D ≤ R + R by omega)).trans
    (pow_le_pow_left₀ (zero_le_one.trans hk) hi _)

/-- Four return menus using the very same two endpoint representatives
throughout. The labels retain their exceptional sets and the neighbourhood
for fetching the log disks, including when both endpoints agree.
This uses the exponent chosen in `eventual_disks` before the error budget
(trcal 449–475 and pojunction 146–201). -/
theorem calendar_menus (hρ : 0 < ρ) (hk : ∀ i, 0 < K.height i)
    (room : 10 * D + 10 * s.R ≤ N) (wide : 5 * D ≤ R)
    {C : ℕ} {τ L ε : ℝ}
    (supply : ∀ᶠ i in B.U, DiskEstimates s C D τ (2 * ρ * K.height i ^ 9))
    (code : ∀ᶠ i in B.U, s.CodeBounds (c i) (K.height i ^ C))
    {u : ι → Bool → s.Q → ℂ} (j : ι → s.Q)
    (size : ∀ᶠ i in B.U, ∀ t q, ‖u i t q‖ ≤ L * K.height i ^ 4)
    (letters : ∀ᶠ i in B.U, ∀ t, ∀ d ∈ s.support (c i), ‖spin (dot d (u i t))‖ ≤ 1 / 2)
    (off : ∀ᶠ i in B.U, ∀ a b, EqOutside (j i) (u i a) (u i b))
    (v : Bool → StateFamily B (fun i => ComplexDigits (screen K R i) s.Wire))
    (hv : ∀ t, (v t).Represents
      (F.x (s.series (10 * D) B.U (fun i => s.flag (c i) (u i t)))))
    (he : 0 < ε) :
    ∀ᶠ i in B.U, ∃ menu : Bool → Bool → Finset (s.Label (c i) (j i) (2 ^ screen K R i)),
      ∀ a b, ReturnLabels τ (2 * ρ * K.height i ^ 9) D (menu a b) (u i a) (u i b) ∧
        ∀ l ∈ menu a b, CalendarLoop (B.weight i) ε (v a i) (v b i) l := by
  have inputs : ∀ᶠ i in B.U, ∀ t,
      s.CodeBounds (c i) ((2 * ρ * K.height i ^ 9) ^ C) ∧
      s.AdmissibleEndpoint (c i) (2 * ρ * K.height i ^ 9) (u i t) ∧
      (2 * ρ * K.height i ^ 9) ^ D ≤ ((2 ^ screen K R i : ℕ) : ℝ) := by
    filter_upwards [K.grows.eventually (height_range hρ L), code, size, letters,
      calendar_order (K := K) wide] with i hi hc hs hl ho
    exact fun t => height_inputs (hk i).le hi hc (hs t) (hl t) ho
  have port (t : Bool) : ∀ᶠ i in B.U,
      s.GradedGLBounds (2 * ρ * K.height i ^ 9) D (s.flag (c i) (u i t)) :=
    (supply.and inputs).mono fun _ h => h.1.port (h.2 t).1 (h.2 t).2.1
  have all := eventually_all.mpr fun a => eventually_all.mpr fun b =>
    calendar_loops F hρ hk room (port a) (port b) (hv a) (hv b) j he
  filter_upwards [supply, inputs, off, all] with i hs hi ho hl
  have offer (a b : Bool) := hs.menu (j i) (2 ^ screen K R i)
    (hi a).2.2 (hi a).1 (hi a).2.1 (hi b).2.1 (ho a b)
  choose menu hm using offer
  exact ⟨menu, fun a b => ⟨hm a b, fun l h => hl a b l ((hm a b).test l h).runs⟩⟩

end SectionConjecture.LogBound.ScalarSteps
