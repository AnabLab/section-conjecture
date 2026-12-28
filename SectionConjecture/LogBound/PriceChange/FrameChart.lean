import SectionConjecture.LogBound.JointPlan.Centres.ProbeRays

/-!
# Kernel charts chosen on each ordinary group

Proof-ProbeGrids §5 item 5, Proof-PrescribedRows §§1–2. Form the
successive quotient charts from the inclusions alone. Evaluating
the resulting list in an arbitrary engine later gives the cold
distance bound and the ray of the lifted restriction chain.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.JointPlan.ProbeReadings

noncomputable section

open OAI.AlgebraicGeometry.ZilberPink
open OAI.NumberTheory.Transcendence PeriodBounds
open Nonstandard Grid ValuedLattice
open scoped Alphabet
open FlagLimits FlagMetric Ranks Wire Wire.Register

attribute [local instance] Arena.Facts.holds

/-- Any list of ordinary charts has the same bound in terms of its
depth. The inner alphabet has width at most that of the outer one. -/
theorem dist_ray_le {X : Type} [Alphabet X] [AddCommGroup X] (q : RayCharts X)
    (a : Arena) (l σ : ℝ) :
    dist (q.ray a l σ) (a.anchor X l) ≤ q.depth * |σ| * √(width X) := by
  induction q with
  | cold => simp [RayCharts.ray, RayCharts.depth]
  | @step X Q K _ _ _ _ _ e h q ih =>
    have hw : width Q ≤ width X := by
      have he : width X = width (Q × K) := by unfold width; rw [Nat.card_congr e]
      rw [he, width_prod]
      exact le_add_of_nonneg_right (Real.log_natCast_nonneg _)
    rw [RayCharts.ray_step, RayCharts.depth, Nat.cast_succ, add_mul, one_mul, add_mul]
    exact (dist_attach_shift_le e l σ (q.ray a l σ)).trans
      ((add_le_add_left ih _).trans
        (add_le_add (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hw) (by positivity))
          (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hw) (abs_nonneg _))))

private def extendChart {D D' : DigitWindows.PairedData} (f : D.W →+ D'.W)
    (hf : Function.Injective f) (q : RayCharts D.X) : RayCharts D'.X :=
  .step (exists_compat f hf).choose (exists_compat f hf).choose_spec.choose.add q

section Ordinary

variable {W : Type} [AddCommGroup W] [Alphabet W]

private def innerChart (Y : ℕ → AddSubgroup W) (down : Antitone Y) :
    ℕ → RayCharts (DigitWindows.PairedData.ofW (Y 0)).X
  | 0 => .cold _
  | n + 1 =>
    extendChart (D := .ofW (Y 1)) (D' := .ofW (Y 0))
      (AddSubgroup.inclusion (down (show 0 ≤ 1 by decide))) (AddSubgroup.inclusion_injective _)
      (innerChart (fun j => Y (j+1)) (fun _ _ h => down (Nat.succ_le_succ h)) n)

/-- Successive charts for a fixed finite flag in one ordinary group.
The time, engine, prices and other days are absent from the data. -/
def frameChart (Y : ℕ → AddSubgroup W) (down : Antitone Y) :
    ℕ → RayCharts (DigitWindows.PairedData.ofW W).X
  | 0 => .cold _
  | n + 1 =>
    extendChart (D := .ofW (Y 0)) (D' := .ofW W)
      (Y 0).subtype Subtype.val_injective (innerChart Y down n)

private theorem innerChart_depth (Y : ℕ → AddSubgroup W) (down : Antitone Y) (n : ℕ) :
    (innerChart Y down n).depth = n := by
  induction n generalizing Y with
  | zero => rfl
  | succ n ih =>
    exact congrArg Nat.succ (ih (fun j => Y (j+1)) (fun _ _ h => down (Nat.succ_le_succ h)))

theorem frameChart_depth (Y : ℕ → AddSubgroup W) (down : Antitone Y) (n : ℕ) :
    (frameChart Y down n).depth = n := by
  cases n with
  | zero => rfl
  | succ n => exact congrArg Nat.succ (innerChart_depth Y down n)

end Ordinary

private theorem extendChart_transfer {D D' : ℕ → DigitWindows.PairedData}
    (f : ∀ j, (D j).W →+ (D' j).W) (hf : ∀ j, Function.Injective (f j))
    (q : ∀ j, RayCharts (D j).X) (E : ℕ → Engine) (T : Therm) (σ : ℝ) :
    ∀ᵂ M, ∀ i : ★ ℕ, ∃ e : Chart ☆(D i) ☆(D' i) (homAt f i).cokernel,
      e.Honest (homAt f i) (homAt f i).cout ∧
      append (☆T) e ((pointOn E D (fun j => (q j).ray (E j).arena T.l σ) i).shift ☆σ) =
        pointOn E D' (fun j => (extendChart (f j) (hf j) (q j)).ray (E j).arena T.l σ) i := by
  eventually M =>
  intro i
  unfold append Wire.Register.shift pointOn Chart.Honest Hom.cokernel Hom.cout homAt engineAt
    engineArena
  transfer +merge
  exact ⟨_, (exists_compat (f i) (hf i)).choose_spec,
    (RayCharts.ray_step _ _ (q i) (E i).arena T.l σ).symm⟩

variable {A : ℕ → Type} [∀ j, AddCommGroup (A j)] [∀ j, Alphabet (A j)]

private theorem innerChart_transfer (Y : ℕ → Restrictions A) (down : Antitone Y)
    (n : ℕ) (E : ℕ → Engine) (T : Therm) (σ : ℝ) :
    ∀ᵂ M, ∀ [Arith M] [DistanceKit M] (i : ★ ℕ),
      ∃ f : Chain (Register.sub (Y 0) i), f.count = n ∧
        (∀ {ρ : ★ ℝ} {a : ★ Arena} {t : Temp} {b : RegisterModel ρ a t}
          (X : b.Obj (Register.wire A i)) (j : ℕ), j < n →
          f.term (pull (Register.inc (Y 0) i) X) j = Register.amount X (Y (j+1))) ∧
        f.ray (engineAt E i) (☆T) ☆σ =
          pointOn E (fun j => DigitWindows.PairedData.ofW (Y 0 j))
            (fun j => (innerChart (fun k => Y k j) (fun _ _ h => down h j) n).ray
              (E j).arena T.l σ) i := by
  induction n generalizing Y with
  | zero =>
    have hc := cold_pointOn E (fun j => DigitWindows.PairedData.ofW (Y 0 j)) T
    eventually M =>
    intro _ _ i
    exact ⟨.stop _, rfl, fun _ _ hj => (Nat.not_lt_zero _ hj).elim, ‡hc i⟩
  | succ n ih =>
    have h01 : Y 1 ≤ Y 0 := down (show 0 ≤ 1 by decide)
    have r := ih (fun k => Y (k+1)) (fun _ _ h => down (Nat.succ_le_succ h))
    have s := extendChart_transfer (D := fun j => DigitWindows.PairedData.ofW (Y 1 j))
      (D' := fun j => DigitWindows.PairedData.ofW (Y 0 j))
      (fun j => AddSubgroup.inclusion (h01 j)) (fun _ => AddSubgroup.inclusion_injective _)
      (fun j => innerChart (fun k => Y (k+1) j) (fun _ _ h => down (Nat.succ_le_succ h) j) n)
      E T σ
    have factor := Register.factor h01
    eventually M =>
    intro _ _ i
    have he := ‡factor i
    have hi := ‡(Register.injection (Y 1)) i
    let j := Register.incl h01 i
    have hj : j.Inj := by
      intro x y eq
      apply hi
      rw [← he, Hom.comp_apply, Hom.comp_apply, eq]
    obtain ⟨g, hc, hg, hr⟩ := ‡r i
    obtain ⟨e, h, hray⟩ := ‡s i
    refine ⟨.step j j.cout hj.ses e h g, congrArg Nat.succ hc, ?_, ?_⟩
    · intro ρ a t b X k hk
      cases k with
      | zero =>
        rw [FlagMetric.Chain.term, ← pull_comp, he]
        rfl
      | succ k =>
        rw [FlagMetric.Chain.term, ← pull_comp, he]
        exact hg X k (Nat.lt_of_succ_lt_succ hk)
    · rw [FlagMetric.Chain.ray, hr]
      exact hray

/-- The ordinary list on the entire group. The order of the terms
is the same at all engines and all times. -/
abbrev frameCharts (Y : ℕ → Restrictions A) (down : Antitone Y) (n j : ℕ) :=
  frameChart (fun k => Y k j) (fun _ _ h => down h j) n

theorem frameCharts_depth (Y : ℕ → Restrictions A) (down : Antitone Y) (n j : ℕ) :
    (frameCharts Y down n j).depth = n :=
  frameChart_depth (fun k => Y k j) (fun _ _ h => down h j) n

open Filter in
/-- The prescribed charts give the original bound and all the
transferred restriction readings, with the same physical ray. -/
theorem frameChart_rays (Y : ℕ → Restrictions A) (down : Antitone Y) {n : ℕ} (hn : 0 < n)
    (E : ℕ → Engine) (t : ℕ) :
    let x := fun j => (frameCharts Y down n j).ray (E j).arena ScaleCap.l (t * ScaleCap.width)
    (∀ j, dist (x j) (baseAnchor (E j).arena (DigitWindows.PairedData.ofW (A j)) ScaleCap.l) ≤
      n * (t * ScaleCap.width) * √(width (DigitWindows.PairedData.ofW (A j)).X)) ∧
    ∀ {u v : ℕ → ℕ} {c : ℕ} {U : Ultrafilter (Active.Stage u v c)},
      Tendsto Active.Stage.world U.toFilter World.good →
      ∀ᶠ q in U.toFilter, let : World := q.world
        ∃ F : FlagLimits.Charts Y n q,
          F.chain.ray (engineAt E q.i) rig (FlagMetric.tick rig t) =
            pointOn E (fun j => DigitWindows.PairedData.ofW (A j)) x q.i := by
  intro x
  constructor
  · intro j
    have hd := dist_ray_le (frameCharts Y down n j) (E j).arena ScaleCap.l (t * ScaleCap.width)
    have hσ : 0 ≤ (t : ℝ) * ScaleCap.width := by rw [rig_width]; positivity
    rw [abs_of_nonneg hσ, frameCharts_depth] at hd
    exact hd
  · intro u v c U hU
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
    have r := innerChart_transfer Y down m E ScaleCap (t * ScaleCap.width)
    have s := extendChart_transfer (D := fun j => DigitWindows.PairedData.ofW (Y 0 j))
      (D' := fun j => DigitWindows.PairedData.ofW (A j))
      (fun j => (Y 0 j).subtype) (fun _ => Subtype.val_injective)
      (fun j => innerChart (fun k => Y k j) (fun _ _ h => down h j) m)
      E ScaleCap (t * ScaleCap.width)
    filter_upwards [hU.eventually r, hU.eventually s, hU.eventually (Register.injection (Y 0)),
      hU.eventually (tick_rig t)] with q hr hs hi ht
    let : World := q.world
    obtain ⟨g, hc, hg, hg'⟩ := hr q.i
    obtain ⟨e, h, hray⟩ := hs q.i
    refine ⟨⟨.step _ _ (hi q.i).ses e h g, congrArg Nat.succ hc, ?_⟩, ?_⟩
    · intro ρ a t b X j hj
      cases j with
      | zero => rfl
      | succ j => exact hg X j (Nat.lt_of_succ_lt_succ hj)
    · rw [ht]
      dsimp only
      rw [FlagMetric.Chain.ray, hg']
      exact hray

end
end SectionConjecture.LogBound.JointPlan.ProbeReadings
