import SectionConjecture.LogBound.ScalarSteps.BinaryArena
import SectionConjecture.LogBound.ScalarSteps.DomeStrips

/-!
# Measured scalar flags at the played endpoints

For the common calendar of trcal 449–495 and pojunction 146–201, choose
one capped representative per measured state. Coincident flags then
have identical representatives, even on adjacent steps. Each menu must
work with both strips at the specified plays on the same cast.
-/

set_option autoImplicit false

noncomputable section

namespace SectionConjecture.LogBound.ScalarSteps

open OAI.NumberTheory.Transcendence Schanuel MovingFlags Growth
open Circuit CAT Filter Topology
open PadicSchanuel Polylogarithm Polylogarithm.Shape Matrix

attribute [local instance] binaryDigit registerAlphabet

section

variable [StateSpace.Facts] {ι : Type} {B : ScaledFamily ι} {X : ι → Type}
    [∀ i, AddCommGroup (X i)] [∀ i, Schanuel.Alphabet (X i)]

/-- Use one representative for each measured state. Clipping makes this a
total choice, independent of the disk, the edge and the accuracy. -/
def calendarPoint (a : LimitState B X) : StateFamily B X :=
  (LimitState.band_clip zero_le_one a).exists_everywhere.choose

/-- All indices, including exceptional ones, use capped states. -/
theorem calendarPoint_caps (a : LimitState B X) (i : ι) :
    StateSpace.Caps 0 1 (calendarPoint a i) :=
  (LimitState.band_clip zero_le_one a).exists_everywhere.choose_spec.2 i

/-- For measured flags in the unit band the choice represents the original flag. -/
theorem calendarPoint_represents {a : LimitState B X} (h : a.Band 0 1) :
    (calendarPoint a).Represents a := by
  have rep : (calendarPoint a).Represents (LimitState.clip 0 1 a) :=
    (LimitState.band_clip zero_le_one a).exists_everywhere.choose_spec.1
  rw [h.clip_self] at rep
  exact rep

end

open PeriodBounds HodgeBounds Arena Presentation RecoveryOrders
open scoped Alphabet

section

local instance periodAlphabet (X : Type) [Schanuel.Alphabet X] : PeriodBounds.Alphabet X :=
  ⟨Schanuel.Alphabet.card (X := X)⟩

/-- Regard the binary period arena as a Schanuel state space, preserving
its metric, interpolation and gates. -/
abbrev binaryState (A : PeriodBounds.Arena) : Schanuel.StateSpace where
  S := A.S
  alphabet x := ⟨(A.alphabet x).card⟩
  anchor X _ := A.anchor X
  dist_anchor_sq X _ := A.dist_anchor_sq X
  anchor_prod X Y _ _ := A.anchor_prod X Y
  run_anchor e := A.run_anchor e
  healthy l := A.healthy l
  read f := A.read f
  dist_read_sq f := A.dist_read_sq f
  read_zero f := A.read_zero f
  read_id X _ := A.read_id X
  read_pair f g := A.read_pair f g
  run_read e f := A.run_read e f
  dist_read_of_refines h := A.dist_read_of_refines h
  flipPair := A.flipPair
  isometry_flipPair n := A.isometry_flipPair n
  wMap_flipPair n := A.wMap_flipPair n
  flipPair_pack n x z := A.flipPair_pack n x z
  tendsto_flipPair_iff x := A.tendsto_flipPair_iff x

/-- The round trip preserves the original arena. -/
theorem binaryArena_state (A : PeriodBounds.Arena) : binaryArena (binaryState A) = A := rfl

/-- The round trip preserves the original Schanuel state space. -/
theorem binaryState_arena (A : Schanuel.StateSpace) : binaryState (binaryArena A) = A := rfl

end

/-- The lower cap in either binary interface is the same shear test. -/
theorem binaryState_caps_iff [PeriodBounds.Arena.Facts] [Schanuel.StateSpace.Facts]
    {A : PeriodBounds.Arena} {X : Type} [AddCommGroup X]
    {l u : ℝ} {x : A X} :
    Schanuel.StateSpace.Caps (A := binaryState A) l u x ↔
      PeriodBounds.Arena.Caps (A := A) l u x := by
  refine ⟨binary_caps, fun h => ?_⟩
  let : PeriodBounds.Alphabet X := A.alphabet x
  let : Schanuel.Alphabet X := (binaryState A).alphabet x
  refine ⟨h.ordered, ?_, ?_⟩
  · exact (Schanuel.StateSpace.lower_iff (A := binaryState A) l x).mpr
      ((PeriodBounds.Arena.lower_iff (A := A) l x).mp h.lower)
  · intro Y hY f
    let : PeriodBounds.Alphabet Y := ⟨hY.card⟩
    exact h.upper f

section

variable {A : Schanuel.StateSpace} {s : Shape} {b : ℕ} {c : s.Code} {j : s.Q}

/-- The two strips and the centre, radius and good-set estimates needed at
one recovery level for the measured menus. -/
def PlayedCalendar [OriginalSpaceLaws] (F : ThermalInput) [F.Policy]
    [Fact (FlagTests.FlagTemplateLaws F.C)] (n : ℕ) (D B ρ τ H ζ : ℝ)
    (v : Bool → Dome F.C F.Bin (F.page n (ComplexDigits b s.Wire)))
    (menu : Bool → Bool → Finset (s.Label c j (2 ^ b))) : Prop :=
  StripApprox n v (stripDepth (40 * H * √D) ρ) ρ ∧
  StripApprox n v (stripDepth (40 * H * √D) ζ) ζ ∧
  ∀ a a', ∀ l ∈ menu a a',
    ∃ f : C(Circle, Dome F.C F.Bin (F.page n (ComplexDigits b s.Wire))),
      dist (wCenter f) (v a') ≤ signal F.k n * τ / 2 ∧
      (∀ z, dist (f z) (v a) ≤ signal F.k n * B) ∧ ∀ z ∈ l.good,
        dist (f z).val.cell
          (run (MatrixIso.perm fun i => pageAction F n ComplexDigits.dual i (l.jump z))
            (v a).val.cell) ≤ signal F.k n * τ / 2

/-- Both strips and all four boundary comparisons use the same plays.
The menus are chosen before the synchronized shift, the recentering
height and the second strip accuracy. -/
def CalendarPlays (k D B ρ τ : ℝ) (u : Bool → A (ComplexDigits b s.Wire))
    (menu : Bool → Bool → Finset (s.Label c j (2 ^ b))) : Prop :=
  ∀ [OriginalSpaceLaws] {F : ThermalInput} [F.Policy] [Fact (FlagTests.FlagTemplateLaws F.C)]
    [(binaryArena A).Fold] (p : F.SynchronizedShift (binaryArena A)), F.k = k →
    ∀ {J H ζ : ℝ}, 0 ≤ J → 1 + J ≤ H → 0 < ζ →
    ∀ v : Bool → ∀ q : Visor.Window p, Dome F.C F.Bin (F.page q.n (ComplexDigits b s.Wire)),
    (∀ a, p.season.Plays (thaw p.G J (u a)) (v a)) →
    ∀ᶠ q : Visor.Window p in p.season.L,
      PlayedCalendar F q.n D B ρ τ H ζ (fun a => v a q) menu

/-- Play the measured loops while imposing the two strip tests. -/
theorem calendar_plays {k D B w ρ τ : ℝ}
    (hk : 1 < k) (hd : 0 ≤ D) (hρ : 0 < ρ) (hτ : 0 < τ)
    (width : Schanuel.width (ComplexDigits b s.Wire) ≤ D * Real.log k)
    (room : 2 * √D < √2 * B) (weight : w = (Real.log k)⁻¹)
    (u : Bool → A (ComplexDigits b s.Wire))
    (cap : ∀ a, Schanuel.StateSpace.Caps 0 1 (u a))
    (menu : Bool → Bool → Finset (s.Label c j (2 ^ b)))
    (loops : ∀ a a', ∀ l ∈ menu a a', CalendarLoop w (τ / 2) (u a) (u a') l) :
    CalendarPlays k D B ρ τ u menu := by
  intro _ F _ _ _ p eq J H ζ hJ hH hζ v hv
  subst k
  let := Arena.Facts.holds
  let r : RecoveryOrders p.G F F.Bin := ⟨p.season, fun _ => F.page 0 Unit, F.sheet⟩
  have hot : r.Hot := by
    refine ⟨p.promises, ?_⟩
    intro n X _ t _
    change (F.flask n X 0 t).val = _
    rw [ThermalInput.flask, mul_zero]
    rfl
  have strip := thawed_strips p hk hd (by linarith : 0 ≤ H) width hJ hH
    (fun a => binary_caps (cap a)) hv hρ hζ
  have disks := calendar_cast p.G hot hk hτ width hJ room weight u cap v hv menu loops
  filter_upwards [strip, disks] with q h d
  exact ⟨h.1, h.2, d⟩

end

section

variable [Schanuel.StateSpace.Facts] {ι : Type} {s : Shape} {C E N R : ℕ}
    {ρ D L τ P η : ℝ} {B : ScaledFamily ι} {K S : LogScale B.U}
    (F : Measurement B K S N R η)

/-- The endpoint is a function of its measured full flag alone. In particular
the choice does not involve the other endpoint or the chosen menu. -/
def calendarFlag (E : ℕ) (c : ι → s.Code) (u : ι → s.Q → ℂ) :
    StateFamily B (fun i => ComplexDigits (screen K R i) s.Wire) :=
  calendarPoint (F.x (s.series (10 * E) B.U (fun i => s.flag (c i) (u i))))

/-- The measured choices for the two endpoints work throughout the four
menus. Use the calendar weight and radius from the measurement, so the
same width coefficient and loop radius work for every tolerance. -/
theorem calendar_offers (fit : MatrixModels.Fits B K N R)
    (room : 10 * E + 10 * s.R ≤ N) (hρ : 0 < ρ) (hτ : 0 < τ)
    (hd : 0 ≤ D) (radius : 2 * √D < √2 * P)
    (width : ∀ᶠ k : ℝ in atTop,
      Schanuel.width (ComplexDigits (WeightCut.band R k) s.Wire) ≤ D * Real.log k)
    (supply : ∀ᶠ i in B.U, DiskEstimates s C E τ (2 * ρ * K.height i ^ 9))
    {c : ι → s.Code} (code : ∀ᶠ i in B.U, s.CodeBounds (c i) (K.height i ^ C))
    {u : ι → Bool → s.Q → ℂ} (j : ι → s.Q)
    (size : ∀ᶠ i in B.U, ∀ t q, ‖u i t q‖ ≤ L * K.height i ^ 4)
    (letters : ∀ᶠ i in B.U, ∀ t, ∀ d ∈ s.support (c i), ‖spin (dot d (u i t))‖ ≤ 1 / 2)
    (off : ∀ᶠ i in B.U, ∀ a b, EqOutside (j i) (u i a) (u i b)) :
    ∀ᶠ i in B.U, ∃ menu : Bool → Bool → Finset (s.Label (c i) (j i) (2 ^ screen K R i)),
      (∀ a, s.AdmissibleEndpoint (c i) (2 * ρ * K.height i ^ 9) (u i a)) ∧
      (∀ a b, ReturnLabels τ (2 * ρ * K.height i ^ 9) E (menu a b) (u i a) (u i b)) ∧
      CalendarPlays (K.height i) D P ρ τ
        (fun a => calendarFlag F E c (fun i => u i a) i) menu := by
  have hk (i) : 1 < K.height i := one_lt_two.trans_le (fit.two_le i)
  have pos (i) := zero_lt_one.trans (hk i)
  have wide : 5 * E ≤ R := by
    have := fit.big
    omega
  have input : ∀ᶠ i in B.U, ∀ a, s.CodeBounds (c i) ((2 * ρ * K.height i ^ 9) ^ C) ∧
      s.AdmissibleEndpoint (c i) (2 * ρ * K.height i ^ 9) (u i a) := by
    filter_upwards [K.grows.eventually (height_range hρ L), code, size, letters] with i hi hc hs hl
    exact fun a => ⟨hc.mono (pow_le_pow_left₀ (pos i).le hi.1 _),
      fun q => (hs a q).trans hi.2.1, hl a⟩
  let v (a : Bool) := calendarFlag F E c (fun i => u i a)
  have rep (a) : (v a).Represents
      (F.x (s.series (10 * E) B.U (fun i => s.flag (c i) (u i a)))) := by
    have port : ∀ᶠ i in B.U, s.GradedGLBounds (2 * ρ * K.height i ^ 9) E
        (s.flag (c i) (u i a)) :=
      (supply.and input).mono fun _ h => h.1.port (h.2 a).1 (h.2 a).2
    exact calendarPoint_represents (F.bandDial (calendar_tame hρ pos F.midscale K.dial room port))
  have menus := calendar_menus F hρ pos room wide supply code j size letters off v rep (half_pos hτ)
  filter_upwards [input, menus, K.grows.eventually width] with i hi hm hw
  obtain ⟨menu, tests⟩ := hm
  refine ⟨menu, fun a => (hi a).2, fun a b => (tests a b).1, ?_⟩
  exact calendar_plays (hk i) hd hρ hτ hw radius (fit.weight_eq i) (fun a => v a i)
    (fun a => calendarPoint_caps _ i) menu (fun a b => (tests a b).2)

end

section

variable [OriginalSpaceLaws] {F : ThermalInput} [F.Policy]
    [Fact (FlagTests.FlagTemplateLaws F.C)] {A : Arena} [A.Fold]
    {s : Shape} {b : ℕ} {D B ρ τ J H ζ : ℝ} {E V : Type} [Finite E]

/-- On an existing binary arena and its own synchronized shift, one play
per vertex suffices for every edge of a finite path. Shared vertices use
the same representative, even when the menus and codes change. -/
theorem calendar_common (p : F.SynchronizedShift A)
    (hJ : 0 ≤ J) (hH : 1 + J ≤ H) (hζ : 0 < ζ)
    (u : V → A (ComplexDigits b s.Wire)) (ends : E → Bool → V)
    {c : E → s.Code} {j : E → s.Q}
    (menu : ∀ e, Bool → Bool → Finset (s.Label (c e) (j e) (2 ^ b)))
    (works : ∀ e, CalendarPlays (A := binaryState A) F.k D B ρ τ (u ∘ ends e) (menu e)) :
    ∃ v : V → ∀ q : Visor.Window p, Dome F.C F.Bin (F.page q.n (ComplexDigits b s.Wire)),
      (∀ a, p.season.Plays (thaw p.G J (u a)) (v a)) ∧
      ∀ᶠ q : Visor.Window p in p.season.L, ∀ e,
        PlayedCalendar F q.n D B ρ τ H ζ (fun a => v (ends e a) q) (menu e) := by
  let v (a : V) (q : Visor.Window p) := q.act (thaw p.G J (u a))
  have plays (a) : p.season.Plays (thaw p.G J (u a)) (v a) := p.season.plays_act _
  exact ⟨v, plays, eventually_all.mpr fun e =>
    works e p rfl hJ hH hζ (v ∘ ends e) (fun a => plays (ends e a))⟩

end

end SectionConjecture.LogBound.ScalarSteps
