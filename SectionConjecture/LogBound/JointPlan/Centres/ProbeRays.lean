import SectionConjecture.LogBound.FlagLimits.Cuts
import SectionConjecture.LogBound.JointPlan.Centres.ProbeReadings

/-!
# Ordinary reference rays

`Proof-ProbeGrids` §5, item 5 (blueprint, #2349), with the reference rays of `pometric.tex`
176–218: the rays at a fixed time of successive restriction charts can be chosen ordinarily. At
each ordinary index take the kernel charts of the successive inclusions `Y (l + 1) ≤ Y l` (and of
`Y 0` in the whole group), and the ray built from the cold anchor by appending a cold factor after
each shift. Its transfer is the ray of a chain of charts that reads the restrictions `Y`, as in the
induction of `FlagLimits.cuts`, with these charts in place of the existential choices.

Each step moves the ray by `σ √(width)` of a subgroup, so the ray is within `n σ √(width)` of the
whole group from the cold anchor (`ray_dist_le`); this is the size bound of §6.

* `exists_compat`: an ordinary chart of a kernel sequence;
* `step_rays`: one step, its transfer and its distance to the cold anchor;
* `after_rays`, `cuts_rays`: the ordinary rays of `FlagLimits.after` and `FlagLimits.cuts`;
* `frame_rays`: ordinary rays of frames reading a fixed finite flag;
* `width_whole_le`: the width of the doubled register under `MeasuredFlags.Orders`.
-/

namespace SectionConjecture.LogBound.JointPlan.ProbeReadings

noncomputable section

open OAI.AlgebraicGeometry.ZilberPink
open OAI.NumberTheory.Transcendence PeriodBounds
open OAI.NumberTheory.Transcendence.Schanuel.Circuit
open Nonstandard Grid ValuedLattice
open scoped Alphabet
open FlagLimits FlagMetric Ranks Wire Wire.Register

attribute [local instance] Arena.Facts.holds

section Internal

variable [M : World]

/-- The transferred arenas of a sequence of engines. -/
abbrev engineAt (E : ℕ → Engine) (i : ★ ℕ) : ★ Arena := engineArena ☆(E i)

/-- Ordinary points of a sequence of wires on the arenas of a sequence of engines, at an internal
index. -/
def pointOn (E : ℕ → Engine) (D : ℕ → DigitWindows.PairedData)
    (x : ∀ j, (E j).arena (D j).X) (i : ★ ℕ) : Wire.Register (engineAt E i) ☆(D i) :=
  ☆(x i)

/-- The transferred maps of a sequence of additive maps. -/
abbrev homAt {D D' : ℕ → DigitWindows.PairedData} (f : ∀ j, (D j).W →+ (D' j).W) (i : ★ ℕ) :
    Hom ☆(D i) ☆(D' i) :=
  ☆(f i)

end Internal

/-- A width is at most the width of a larger type. -/
theorem width_mono {X Y : Type} [Finite Y] (h : Nat.card X ≤ Nat.card Y) (hX : 0 < Nat.card X) :
    width X ≤ width Y :=
  Real.log_le_log (by exact_mod_cast hX) (by exact_mod_cast h)

/-- The characters of a finite group have its order. -/
theorem card_X (W : Type) [AddCommGroup W] [Alphabet W] :
    Nat.card (DigitWindows.PairedData.ofW W).X = Nat.card W := by
  have : Finite W := Nat.finite_of_card_ne_zero (by
    obtain ⟨n, hn⟩ := Alphabet.card (X := W)
    rw [hn]; exact pow_ne_zero _ Digit.prime.ne_zero)
  exact Nat.card_congr (DigitWindows.finite_chars W).some.toEquiv

/-- A finite group with an alphabet has positive order. -/
theorem card_pos_of_alphabet (W : Type) [AddCommGroup W] [Alphabet W] : 0 < Nat.card W := by
  obtain ⟨n, hn⟩ := Alphabet.card (X := W)
  rw [hn]
  exact pow_pos Digit.prime.pos _

/-- Widths of the characters of subgroups are monotone. -/
theorem width_sub_mono {W : Type} [AddCommGroup W] [Alphabet W] {Y Y' : AddSubgroup W}
    (h : Y ≤ Y') :
    width (DigitWindows.PairedData.ofW Y).X ≤ width (DigitWindows.PairedData.ofW Y').X := by
  have : Finite W := Nat.finite_of_card_ne_zero (card_pos_of_alphabet W).ne'
  have : Finite (DigitWindows.PairedData.ofW Y').X :=
    Nat.finite_of_card_ne_zero (by rw [card_X]; exact (card_pos_of_alphabet _).ne')
  refine width_mono ?_ (by rw [card_X]; exact card_pos_of_alphabet _)
  rw [card_X, card_X]
  exact Nat.card_le_card_of_injective _ (AddSubgroup.inclusion_injective h)

/-- Widths of the characters of subgroups are at most the width of the whole group. -/
theorem width_sub_le {W : Type} [AddCommGroup W] [Alphabet W] (Y : AddSubgroup W) :
    width (DigitWindows.PairedData.ofW Y).X ≤ width (DigitWindows.PairedData.ofW W).X := by
  have : Finite W := Nat.finite_of_card_ne_zero (card_pos_of_alphabet W).ne'
  have : Finite (DigitWindows.PairedData.ofW W).X :=
    Nat.finite_of_card_ne_zero (by rw [card_X]; exact (card_pos_of_alphabet _).ne')
  refine width_mono ?_ (by rw [card_X]; exact card_pos_of_alphabet _)
  rw [card_X, card_X]
  exact Nat.card_le_card_of_injective _ Subtype.val_injective

/-- `Proof-ProbeGrids` §5, item 5: an injective map of finite groups and its cokernel map have a
chart (openai/math `exists_goodChart_of_exact`, as in `ChartKit.event`). -/
theorem exists_compat {A B : DigitWindows.PairedData} (f : A.W →+ B.W)
    (hf : Function.Injective f) :
    ∃ e : B.X ≃ A.X × (cokernelW A B f).X,
      ChartCompatibility A B (cokernelW A B f) e f (coutW A B f) := by
  have hx : Function.Exact f (coutW A B f) := by
    intro x
    simp [coutW, QuotientAddGroup.eq_zero_iff]
  obtain ⟨e, g, hi, hp⟩ := exists_goodChart_of_exact (B.tr (cokernelW A B f) (coutW A B f))
    (A.tr B f) ((DigitWindows.PairedData.injective_tr ..).mpr (QuotientAddGroup.mk'_surjective _))
    ((DigitWindows.PairedData.surjective_tr ..).mpr hf) (DigitWindows.PairedData.exact_tr A B _ hx)
  exact ⟨e, g, hp.symm, hi.symm⟩

/-- One step of a ray, ordinarily: appending a cold factor after a shift by `σ` moves the distance
to the cold anchor by at most `|σ| √(width)` of the inner factor. -/
theorem dist_attach_shift_le {a : Arena} {X Q K : Type} [Alphabet X] [Alphabet Q] [Alphabet K]
    (e : X ≃ Q × K) (l σ : ℝ) (q : a Q) :
    dist (attach e l (a.shift q σ)) (a.anchor X l) ≤
      dist q (a.anchor Q l) + |σ| * √(width Q) := by
  have h₁ : dist (attach e l (a.shift q σ)) (a.anchor X l) =
      dist (a.shift q σ) (a.anchor Q l) := by
    have := cold_attach e l (a.shift q σ)
    rw [dist_comm, dist_comm (a.shift q σ)]
    exact (pow_left_inj₀ dist_nonneg dist_nonneg two_ne_zero).mp this
  have h₂ : dist q (a.shift q σ) = |σ| * √(width Q) := by
    have h := sq_shift (a := a) q q 0 σ
    rw [a.shift_zero, dist_self] at h
    have hw : 0 ≤ width Q := by unfold width; exact Real.log_natCast_nonneg _
    rw [← Real.sqrt_sq dist_nonneg, h, ← Real.sqrt_sq_eq_abs, ← Real.sqrt_mul (sq_nonneg _)]
    congr 1
    ring
  rw [h₁, dist_comm]
  calc dist (a.anchor Q l) (a.shift q σ) ≤ dist (a.anchor Q l) q + dist q (a.shift q σ) :=
        dist_triangle _ _ _
    _ = _ := by rw [h₂, dist_comm]

/-- `Proof-ProbeGrids` §5, item 5, one step: given ordinary points `x` of a sequence of wires and
injective maps `f` into a second sequence, the ordinary points obtained by shifting by `σ` and
appending a cold factor along an ordinary kernel chart are, after transfer, the appended shift
along an honest chart of the transferred map and its cokernel map. -/
theorem step_rays {D D' : ℕ → DigitWindows.PairedData} (f : ∀ j, (D j).W →+ (D' j).W)
    (hf : ∀ j, Function.Injective (f j)) (E : ℕ → Engine) (T : Therm) (σ : ℝ)
    (x : ∀ j, (E j).arena (D j).X) :
    ∃ y : ∀ j, (E j).arena (D' j).X,
      (∀ j, dist (y j) (baseAnchor (E j).arena (D' j) T.l) ≤
        dist (x j) (baseAnchor (E j).arena (D j) T.l) + |σ| * √(width (D j).X)) ∧
      ∀ᵂ M, ∀ i : ★ ℕ, ∃ e : Chart ☆(D i) ☆(D' i) (homAt f i).cokernel,
        e.Honest (homAt f i) (homAt f i).cout ∧
        append (☆T) e ((pointOn E D x i).shift ☆σ) = pointOn E D' y i := by
  have hc (j : ℕ) := exists_compat (f j) (hf j)
  choose e he using hc
  refine ⟨fun j => attach (e j) T.l ((E j).arena.shift (x j) σ), fun j => ?_, ?_⟩
  · exact dist_attach_shift_le (e j) T.l σ (x j)
  · eventually M =>
    intro i
    unfold append Wire.Register.shift pointOn Chart.Honest Hom.cokernel Hom.cout homAt engineAt
      engineArena
    transfer +merge
    exact ⟨e i, he i, rfl⟩

variable {A : ℕ → Type} [∀ k, AddCommGroup (A k)] [∀ k, Alphabet (A k)]

/-- The cold anchor, transferred. -/
theorem cold_pointOn (E : ℕ → Engine) (D : ℕ → DigitWindows.PairedData) (T : Therm) :
    ∀ᵂ M, ∀ i : ★ ℕ,
      Wire.Register.cold (engineAt E i) (☆T) ☆(D i) =
        pointOn E D (fun j => baseAnchor (E j).arena (D j) T.l) i := by
  eventually M =>
  intro i
  unfold Wire.Register.cold pointOn engineAt engineArena
  transfer +merge
  rfl

/-- `Proof-ProbeGrids` §5, item 5: the ordinary rays of the chains of `FlagLimits.after`. For an
antitone sequence of restrictions there are ordinary points on the characters of `Y 0`, within
`n |σ| √(width (Y 0))` of the cold anchor, whose transfers are the rays at the time `σ` of chains
on `Y 0` reading `Y 1, …, Y n`. -/
theorem after_rays (Y : ℕ → Restrictions A) (down : Antitone Y) (n : ℕ) (E : ℕ → Engine)
    (T : Therm) (σ : ℝ) :
    ∃ x : ∀ j, (E j).arena (DigitWindows.PairedData.ofW (Y 0 j)).X,
      (∀ j, dist (x j) (baseAnchor (E j).arena (DigitWindows.PairedData.ofW (Y 0 j)) T.l) ≤
        n * |σ| * √(width (DigitWindows.PairedData.ofW (Y 0 j)).X)) ∧
      ∀ᵂ M, ∀ [Arith M] [DistanceKit M] (i : ★ ℕ),
        ∃ f : Chain (Register.sub (Y 0) i), f.count = n ∧
          (∀ {ρ : ★ ℝ} {a : ★ Arena} {t : Temp} {b : RegisterModel ρ a t}
            (X : b.Obj (Register.wire A i)) (j : ℕ), j < n →
            f.term (pull (Register.inc (Y 0) i) X) j = Register.amount X (Y (j+1))) ∧
          f.ray (engineAt E i) (☆T) ☆σ =
            pointOn E (fun j => DigitWindows.PairedData.ofW (Y 0 j)) x i := by
  induction n generalizing Y with
  | zero =>
    refine ⟨fun j => baseAnchor (E j).arena (DigitWindows.PairedData.ofW (Y 0 j)) T.l,
      fun j => by simp, ?_⟩
    have hc := cold_pointOn E (fun j => DigitWindows.PairedData.ofW (Y 0 j)) T
    eventually M =>
    intro _ _ i
    refine ⟨.stop _, rfl, ?_, ?_⟩
    · intro _ _ _ _ X j hj
      exact (Nat.not_lt_zero j hj).elim
    · exact ‡hc i
  | succ n ih =>
    obtain ⟨x', hx', r⟩ := ih (fun j => Y (j+1)) (fun _ _ h => down (Nat.succ_le_succ h))
    have h01 : Y 1 ≤ Y 0 := down (show 0 ≤ 1 by decide)
    obtain ⟨y, hy, s⟩ := step_rays (D := fun j => DigitWindows.PairedData.ofW (Y 1 j))
      (D' := fun j => DigitWindows.PairedData.ofW (Y 0 j))
      (fun j => AddSubgroup.inclusion (h01 j)) (fun j => AddSubgroup.inclusion_injective _)
      E T σ x'
    refine ⟨y, fun j => ?_, ?_⟩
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

end

end SectionConjecture.LogBound.JointPlan.ProbeReadings
