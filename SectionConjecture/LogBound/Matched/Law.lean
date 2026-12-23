import SectionConjecture.LogBound.Matched.Scores

/-!
# Matching on the finite-place probability space

Section 23.4 and [S], lines 6764–6835, including `eq:recovery-p`.
Use the whole-field law before conditioning on marked lifts.
-/

namespace SectionConjecture.LogBound.Matched

noncomputable section

open OAI.NumberTheory.Transcendence
open Schanuel.Presentation Schanuel.ThermalPrice PeriodBounds Tensor
open VolumeComparison VolumeComparison.GaussNorm VolumeComparison.PriceSelection
open VolumeComparison.Puiseux PadicSchanuel.LocalWeights
open Filter Topology MeasureTheory

open VolumeComparison.ScoreVariables PeriodBounds.ExactCosts Arith
open scoped EmbeddingLaw
attribute [local instance] primes_fact

variable {M : PortLayout} {Y : Finset ℝ} {Q C J K F : Type} [Field K] [Field F]
  [Fintype Q] [Fintype C] [Nonempty C] [Fintype J] [NumberField K]
  {T : Test M Y Q C J K}
  {d : Level} {N A : ℝ} {e : J → ℕ+} {S : J → ℝ} {s : GrowthBudget K e}
  {W : J → ℝ} (i : K →+* F) (hr : T.TestBound d N S s)

variable [HasFullValueGroup] {p : Nat.Primes}

omit [HasFullValueGroup] in
/-- Allocate slots for auxiliary score variables above all the
original slots. Thus the caller can prescribe any injection. -/
theorem extendSlots (C : Type) [Fintype C] {slot : J → ℕ} (hs : Function.Injective slot) :
    ∃ v : Pins J C → ℕ, Function.Injective v ∧ v ∘ Sum.inl = slot := by
  let b := Finset.univ.sup slot
  let e := Fintype.equivFin (Option C)
  let v (c : Option C) := b + 1 + (e c).val
  have h (j : J) (c : Option C) : slot j < v c := by
    have : slot j ≤ b := Finset.le_sup (f := slot) (Finset.mem_univ j)
    unfold v
    omega
  refine ⟨Sum.elim slot v, ?_, rfl⟩
  rintro (j|c) (k|a) he
  · exact congrArg Sum.inl (hs he)
  · exact ((h j a).ne he).elim
  · exact ((h k c).ne he.symm).elim
  · exact congrArg Sum.inr (e.injective (Fin.ext (Nat.add_left_cancel he)))

variable (g : Fountain p.val) {slot : J → ℕ} (wind : J → ℕ+)
  {x : J → ℂ_[p.val]} {w : C → ℂ_[p.val]}

omit [NumberField K] in
/-- Measurability of the volume used for the arithmetic law at p.
Here the scores, radii and slot assignment are fixed. -/
theorem measurable (T : Test M Y Q C J K) {t : ℝ}
    (hs : Function.Injective slot) (hn : ∀ c, w c ≠ 0) :
    Measurable (T.ice i p g.deluge.lift (g.swirl slot wind x) (g.deluge.ι ∘ w) (t := t)) := by
  let _ : MeasurableSpace ℂ_[p.val] := borel _
  have he (k : K) : Measurable fun z : Slip F p t => z.1 (i k) :=
    (show Measurable fun σ : F →+* ℂ_[p.val] => σ (i k) from
      fun s _ => EmbeddingLaw.meas_path (i k) s).comp measurable_fst
  have hm := (seen T (ringlet g slot hs) (fun j => (wind j : ℕ))).joint
    (Ω := Slip F p t) (t := t) (fun z => z.1.comp i) Prod.snd (fun _ => w) (fun _ => x)
    he measurable_snd measurable_const measurable_const
  exact hm.2 fun _ => hn


variable [CharZero F] [Algebra.IsAlgebraic ℚ F] {V : Set RPlace} (r : Roof F V)

omit [HasFullValueGroup] in
/-- Make the probability instance available before specializing
the place. In the specialized type the local price has reduced. -/
theorem probability {t : ℝ} {B : ConicProfile F} (D : Sheet B V t)
    (v : RPlace) (hv : v ∈ V) : IsProbabilityMeasure (D.joint v hv) := by
  infer_instance

include hr in
/-- Both sides of the matched comparison at p. The observation,
common phase pool and score choices are preserved while passing
from hub fees to volumes. The good set can be shared by a list
of tests. The estimate includes no cardinality of that list. -/
theorem finiteMean (hp : some p ∈ V) (ha : 1 ≤ A)
    (hs : Function.Injective slot) (hw : Rounded S A d.k W)
    (hx : ∀ j, ‖x j‖ = rad e W j)
    (hc : T.Scored (.frost .full) (A * d.lam) (A * (d.R / d.k)) (g.deluge.ι ∘ w))
    {m : Set (Slip F p (A * d.lam))} (hm : MeasurableSet m)
    (good : ∀ z ∈ m, s.Good S A p (z.1.comp i)) :
    Tracks ((r.sheet _ (mul_pos (zero_lt_one.trans_le ha) d.lam_pos)).joint p hp) m
      (T.ice i p g.deluge.lift (g.swirl slot wind x) (g.deluge.ι ∘ w))
      (T.target r.bench i e d.lam S) (s.rate d N S A * d.R) := by
  have ha' := zero_lt_one.trans_le ha
  have _ := probability (r.sheet _ (mul_pos ha' d.lam_pos)) p hp
  cases isEmpty_or_nonempty Q with
  | inl =>
    unfold Test.ice
    simp only [vol_zero, Test.target_empty]
    exact Tracks.zero_obs _ (mul_nonneg (s.rate_nonneg (fun j => (hr.depth j).le)
      ha'.le) d.R_pos.le)
  | inr =>
    have hn : ∀ c, w c ≠ 0 := fun c h =>
      hc.nonzero c (show g.deluge.ι (w c) = 0 by rw [h, map_zero])
    have he := measurable (x := x) i g wind T (t := A * d.lam) hs hn
    refine Tracks.by_payment hm (he.indicator hm) (MeasurePreserving.id _)
      (u := chilled T i g slot wind x (g.deluge.ι ∘ w))
      (fun z _ => T.tends _ _ _ hc.nonzero) ?_
    obtain ⟨v, hv, hslot⟩ := extendSlots C hs
    filter_upwards [(gust i hr).eventually_high r ha'] with h hh
    obtain ⟨f, hf, hb⟩ := (gust i hr).receipt (r.bridge _ (mul_pos ha' d.lam_pos)) hp ha' rfl hh
    have h₁ := mul_nonneg ha'.le (div_nonneg d.R_pos.le d.k_pos.le)
    have h₂ := mul_nonneg (by norm_num : (0 : ℝ) ≤ 3) ((gust i hr).bit_pos ha').le
    refine ⟨_, ((Fund.const (add_nonneg h₁ (half_pos d.lam_pos).le)).add
      (hf.add (Fund.const h₂))).raise (rate i hr ha), ?_⟩
    filter_upwards [hb] with z hz
    intro hzm
    have cmp := compare i hr g wind (r := r) ha hv hw hx hc (good z hzm) hz
    rw [hslot] at cmp
    exact cmp


end
end SectionConjecture.LogBound.Matched
