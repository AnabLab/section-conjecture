import SectionConjecture.LogBound.JointPlan.Centres.ProbeRays

/-!
# Restriction charts fixed at the original integer labels

Proof-ProbeGrids §5 and trrank 293–360. First choose the compatible
kernel chart of each inclusion of restrictions on a single finite
register. Use those very choices under an arbitrary reindexing, with
the engines, the time and the sample chosen later.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.JointPlan.ProbeReadings

noncomputable section

open OAI.AlgebraicGeometry.ZilberPink
open OAI.NumberTheory.Transcendence PeriodBounds
open OAI.NumberTheory.Transcendence.Schanuel.Circuit
open Nonstandard Grid ValuedLattice
open scoped Alphabet
open FlagLimits FlagMetric Ranks Wire Wire.Register

attribute [local instance] Arena.Facts.holds

namespace FixedCharts

open DigitWindows (PairedData)

/-- Extend one list of charts along an inclusion. The choice uses
only this map of finite groups. -/
def extend {D D' : PairedData} (f : D.W →+ D'.W) (hf : Function.Injective f)
    (q : RayCharts D.X) : RayCharts D'.X :=
  .step (exists_compat f hf).choose (exists_compat f hf).choose_spec.1.add q

section Label

variable {W : Type} [AddCommGroup W] [Alphabet W]

/-- The inner restrictions at a single label, beginning on the first
subgroup and ending with the cold factor. -/
def inside (Y : ℕ → AddSubgroup W) (down : Antitone Y) :
    ℕ → RayCharts (PairedData.ofW (Y 0)).X
  | 0 => .cold _
  | n + 1 =>
    extend (D := PairedData.ofW (Y 1)) (D' := PairedData.ofW (Y 0))
      (AddSubgroup.inclusion (down (show 0 ≤ 1 by decide))) (AddSubgroup.inclusion_injective _)
      (inside (fun k => Y (k + 1)) (fun _ _ h => down (Nat.succ_le_succ h)) n)

/-- The same charts extended to the whole doubled register. -/
def charts (Y : ℕ → AddSubgroup W) (down : Antitone Y) (n : ℕ) :
    RayCharts (PairedData.ofW W).X :=
  extend (D := PairedData.ofW (Y 0)) (D' := PairedData.ofW W)
    (Y 0).subtype Subtype.val_injective (inside Y down (n - 1))

private theorem inside_depth (Y : ℕ → AddSubgroup W) (down : Antitone Y) (n : ℕ) :
    (inside Y down n).depth = n := by
  induction n generalizing Y with
  | zero => rfl
  | succ n ih =>
    rw [inside]
    exact congrArg Nat.succ (ih (fun k => Y (k + 1)) (fun _ _ h => down (Nat.succ_le_succ h)))

/-- The length is paid for before choosing the sample. -/
theorem depth (Y : ℕ → AddSubgroup W) (down : Antitone Y) {n : ℕ} (hn : 0 < n) :
    (charts Y down n).depth = n :=
  (congrArg Nat.succ (inside_depth Y down (n - 1))).trans (Nat.sub_add_cancel hn)

end Label

private theorem step {D D' : ℕ → PairedData} (f : ∀ j, (D j).W →+ (D' j).W)
    (hf : ∀ j, Function.Injective (f j)) (E : ℕ → Engine) (T : Therm) (σ : ℝ)
    (q : ∀ j, RayCharts (D j).X) :
    let x := fun j => (q j).ray (E j).arena T.l σ
    let y := fun j => (extend (f j) (hf j) (q j)).ray (E j).arena T.l σ
    (∀ j, dist (y j) (baseAnchor (E j).arena (D' j) T.l) ≤
      dist (x j) (baseAnchor (E j).arena (D j) T.l) + |σ| * √(width (D j).X)) ∧
    ∀ᵂ M, ∀ i : ★ ℕ, ∃ e : Chart ☆(D i) ☆(D' i) (homAt f i).cokernel,
      e.Honest (homAt f i) (homAt f i).cout ∧
      append (☆T) e ((pointOn E D x i).shift ☆σ) = pointOn E D' y i := by
  intro x y
  let e := fun j => (exists_compat (f j) (hf j)).choose
  have he (j : ℕ) := (exists_compat (f j) (hf j)).choose_spec
  have hy : y = fun j => attach (e j) T.l ((E j).arena.shift (x j) σ) :=
    funext fun j => RayCharts.ray_step _ _ _ _ _ _
  rw [hy]
  refine ⟨fun j => dist_attach_shift_le (e j) T.l σ (x j), ?_⟩
  eventually M =>
  intro i
  unfold append Wire.Register.shift pointOn Chart.Honest Hom.cokernel Hom.cout homAt engineAt
    engineArena
  transfer +merge
  exact ⟨e i, he i, rfl⟩

variable {A : ℕ → Type} [∀ k, AddCommGroup (A k)] [∀ k, Alphabet (A k)]

private theorem inner (Y : ℕ → Restrictions A) (down : Antitone Y) (n : ℕ)
    (E : ℕ → Engine) (T : Therm) (σ : ℝ) :
    let x := fun j => (inside (fun k => Y k j) (fun _ _ h => down h j) n).ray (E j).arena T.l σ
    (∀ j, dist (x j) (baseAnchor (E j).arena (PairedData.ofW (Y 0 j)) T.l) ≤
        n * |σ| * √(width (PairedData.ofW (Y 0 j)).X)) ∧
      ∀ᵂ M, ∀ [Arith M] [DistanceKit M] (i : ★ ℕ),
        ∃ f : Chain (Register.sub (Y 0) i), f.count = n ∧
          (∀ {ρ : ★ ℝ} {a : ★ Arena} {t : Temp} {b : RegisterModel ρ a t}
            (X : b.Obj (Register.wire A i)) (j : ℕ), j < n →
            f.term (pull (Register.inc (Y 0) i) X) j = Register.amount X (Y (j+1))) ∧
          f.ray (engineAt E i) (☆T) ☆σ =
            pointOn E (fun j => DigitWindows.PairedData.ofW (Y 0 j)) x i := by
  induction n generalizing Y with
  | zero =>
    refine ⟨fun j => ?_, ?_⟩
    · change dist (baseAnchor (E j).arena (PairedData.ofW (Y 0 j)) T.l)
        (baseAnchor (E j).arena (PairedData.ofW (Y 0 j)) T.l) ≤ _
      simp
    have hc := cold_pointOn E (fun j => DigitWindows.PairedData.ofW (Y 0 j)) T
    eventually M =>
    intro _ _ i
    refine ⟨.stop _, rfl, ?_, ?_⟩
    · intro _ _ _ _ X j hj
      exact (Nat.not_lt_zero j hj).elim
    · exact ‡hc i
  | succ n ih =>
    obtain ⟨hx', r⟩ := ih (fun j => Y (j+1)) (fun _ _ h => down (Nat.succ_le_succ h))
    have h01 : Y 1 ≤ Y 0 := down (show 0 ≤ 1 by decide)
    obtain ⟨hy, s⟩ := step (D := fun j => DigitWindows.PairedData.ofW (Y 1 j))
      (D' := fun j => DigitWindows.PairedData.ofW (Y 0 j))
      (fun j => AddSubgroup.inclusion (h01 j)) (fun j => AddSubgroup.inclusion_injective _)
      E T σ (fun j => inside (fun k => Y (k + 1) j)
        (fun _ _ h => down (Nat.succ_le_succ h) j) n)
    refine ⟨fun j => ?_, ?_⟩
    · refine (hy j).trans ?_
      have hw := width_sub_mono (h01 j)
      have hs : √(width (DigitWindows.PairedData.ofW (Y 1 j)).X) ≤
          √(width (DigitWindows.PairedData.ofW (Y 0 j)).X) := Real.sqrt_le_sqrt hw
      have h1 := hx' j
      push_cast
      nlinarith [abs_nonneg σ, Real.sqrt_nonneg (width (DigitWindows.PairedData.ofW (Y 1 j)).X),
        mul_le_mul_of_nonneg_left hs (mul_nonneg (Nat.cast_nonneg n) (abs_nonneg σ)),
        mul_le_mul_of_nonneg_left hs (abs_nonneg σ)]
    · have f := Register.factor h01
      eventually M =>
      intro _ _ i
      have he := ‡f i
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

open Filter in
/-- The literal raw chart at each label gives both the distance bound
and the transferred chain. No new chart is chosen on the sample. -/
theorem read (Y : ℕ → Restrictions A) (down : Antitone Y) {n : ℕ} (hn : 0 < n)
    (E : ℕ → Engine) (t : ℕ) :
    let x := fun j => (charts (fun k => Y k j) (fun _ _ h => down h j) n).ray
      (E j).arena ScaleCap.l (t * ScaleCap.width)
    (∀ j, dist (x j) (baseAnchor (E j).arena (PairedData.ofW (A j)) ScaleCap.l) ≤
      n * (t * ScaleCap.width) * √(width (PairedData.ofW (A j)).X)) ∧
      ∀ {u v : ℕ → ℕ} {c : ℕ} {U : Ultrafilter (Active.Stage u v c)},
        Tendsto Active.Stage.world U.toFilter World.good →
        ∀ᶠ q in U.toFilter, let : World := q.world
          ∃ F : FlagLimits.Charts Y n q,
            F.chain.ray (engineAt E q.i) rig (FlagMetric.tick rig t) =
              pointOn E (fun j => DigitWindows.PairedData.ofW (A j)) x q.i := by
  let σ : ℝ := t * ScaleCap.width
  have hσ : 0 ≤ σ := mul_nonneg (Nat.cast_nonneg t) (by rw [rig_width]; norm_num)
  obtain ⟨hx, r⟩ := inner Y down (n - 1) E ScaleCap σ
  obtain ⟨hy, s⟩ := step (D := fun j => PairedData.ofW (Y 0 j))
    (D' := fun j => PairedData.ofW (A j)) (fun j => (Y 0 j).subtype)
    (fun _ => Subtype.val_injective) E ScaleCap σ
    (fun j => inside (fun k => Y k j) (fun _ _ h => down h j) (n - 1))
  refine ⟨fun j => ?_, fun {u v c U} hU => ?_⟩
  · refine (hy j).trans ?_
    have hw := Real.sqrt_le_sqrt (width_sub_le (Y 0 j))
    refine (add_le_add (hx j) le_rfl).trans ?_
    rw [abs_of_nonneg hσ, ← add_mul, ← add_one_mul, ← Nat.cast_succ, show (n - 1).succ = n by omega]
    exact mul_le_mul_of_nonneg_left hw (mul_nonneg (Nat.cast_nonneg _) hσ)
  · filter_upwards [hU.eventually r, hU.eventually s, hU.eventually (tick_rig t),
      hU.eventually (Register.injection (Y 0))] with q h₁ h₂ ht h₃
    let : World := q.world
    have hi := h₃ q.i
    obtain ⟨g, hc, hg, hr⟩ := h₁ q.i
    obtain ⟨e, h, hray⟩ := h₂ q.i
    refine ⟨⟨.step _ _ hi.ses e h g, (congrArg Nat.succ hc).trans (Nat.sub_add_cancel hn),
      ?_⟩, ?_⟩
    · intro ρ a t b X j hj
      cases j with
      | zero => rfl
      | succ j => exact hg X j (by omega)
    · rw [ht, FlagMetric.Chain.ray, hr]
      exact hray

end FixedCharts
end
end SectionConjecture.LogBound.JointPlan.ProbeReadings
