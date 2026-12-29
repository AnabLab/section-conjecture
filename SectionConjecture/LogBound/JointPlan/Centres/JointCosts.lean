import SectionConjecture.LogBound.JointPlan.Centres.FlagCosts
import SectionConjecture.LogBound.JointPlan.Centres.Measured
import SectionConjecture.LogBound.JointPlan.Centres.ReadingTables

/-!
# One radius and both costs at the selected exponents

Trperiod 1192–1209, trrank 180–227 and trsync 112–131. Verify the
matrix inequalities on the full lists at a good lift. The two
orientations may have different column scalings. The actual ramp
conversion has its own active allowance, also before sampling.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.JointPlan

noncomputable section

open OAI.NumberTheory.Transcendence PeriodBounds Groups DigitWindows
open FlagInterpolation MarkedWires Filter Centres

variable {S : Shape} {P k n : ℕ} {C s B : ℝ}

namespace Centres

/-- Estimates on the two ordinary matrices in their moving
coordinates. The column scales need only stay in the fixed range.
The common centre's B includes both directions of conversion. -/
structure FlagMatrix.Estimates (U V : FlagMatrix S) (μ : ListIndex S → ℝ) (B : ℝ)
    (P k : ℕ) (s C : ℝ) (n : ℕ) : Prop where
  marker : ∀ j, |μ j| ≤ P
  active : InScale P U.degree
  dormant : InScale P V.degree
  first : ∃ ν : ListIndex S → ℝ, (∀ j, |ν j| ≤ P) ∧ U.MovingBound k μ ν (Real.exp (C * (k : ℝ) ^ s))
  second : ∃ ν : ListIndex S → ℝ, (∀ j, |ν j| ≤ P) ∧ V.MovingBound k μ ν ((k : ℝ) ^ n)
  conversion : B ≤ Real.exp (C * (k : ℝ) ^ s)

/-- The display is taken at this lift with its measured matrix costs.
No conditions are required on the length functions in the cost step. -/
def Display.Estimated (f : Display S) (P k : ℕ) (s C : ℝ) (n : ℕ) : Prop :=
  ∃ (U V : FlagMatrix S) (B : ℝ),
    f.active = U.tape ∧ f.dormant = V.tape ∧ f.activeBound = max B U.cost ∧
      f.dormantBound = V.cost ∧ U.Estimates V f.marker B P k s C n

/-- Costs on the two centres can be combined by taking a maximum
of the two active constants and of the two dormant exponents. -/
theorem Display.Estimated.mono {f : Display S} (q : f.Estimated P k s C n)
    {C' : ℝ} {n' : ℕ} (hk : 1 ≤ k) (hC : C ≤ C') (hn : n ≤ n') :
    f.Estimated P k s C' n' := by
  obtain ⟨U, V, B, ha, hd, h₁, h₂, h⟩ := q
  have hexp : Real.exp (C * (k : ℝ) ^ s) ≤ Real.exp (C' * (k : ℝ) ^ s) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hC (by positivity))
  have hpow := pow_le_pow_right₀ (show (1 : ℝ) ≤ k by exact_mod_cast hk) hn
  refine ⟨U, V, B, ha, hd, h₁, h₂, h.marker, h.active, h.dormant, ?_, ?_,
    h.conversion.trans hexp⟩
  · obtain ⟨ν, hν, hU⟩ := h.first
    exact ⟨ν, hν, fun i j => ⟨(hU i j).1.trans hexp, (hU i j).2.trans hexp⟩⟩
  · obtain ⟨ν, hν, hV⟩ := h.second
    exact ⟨ν, hν, fun i j => ⟨(hV i j).1.trans hpow, (hV i j).2.trans hpow⟩⟩

/-- Apply the estimates directly to the unperturbed display. -/
theorem Presentation.estimated {K : Region} {h d R : ℕ} {L : FI}
    {a : Central S K h d} {H : Ranks.Hodge h d R} (e : Presentation a L R)
    (A : HodgeData S H) (energy : ℝ) (m : L.α → ℝ) {μ : ListIndex S → ℝ}
    {U V : FlagMatrix S} (q : U.Estimates V μ B P k s C n) :
    (e.display A energy m μ U V B).Estimated P k s C n :=
  ⟨U, V, B, rfl, rfl, rfl, rfl, q⟩

namespace Display

/-- The change in the exponential constant pays for both
normalizations of each matrix. -/
def activeConstant (C : ℝ) (P : ℕ) : ℝ := C + 2 * (↑(2 * (P + 1) : ℕ) : ℝ)

/-- The polynomial exponent of the ordinary dormant frames. -/
def dormantPower (P n : ℕ) : ℕ := 2 * (P + 1) + n

/-- All five required ordinary estimates at a single lift. -/
theorem Estimated.bounds {f : Display S} (q : f.Estimated P k s C n)
    (hk : 2 ≤ k) (hs : 1 / 2 ≤ s) :
    (∀ j, |f.marker j| ≤ P) ∧ Fits P f.active ∧ Fits P f.dormant ∧
    f.activeBound ≤ Real.exp (activeConstant C P * (k : ℝ) ^ s) ∧
    f.dormantBound ≤ (k : ℝ) ^ dormantPower P n := by
  obtain ⟨U, V, B, hU, hV, ha, hd, h⟩ := q
  obtain ⟨ν, hν, h₁⟩ := h.first
  obtain ⟨ξ, hξ, h₂⟩ := h.second
  rw [hU, hV, ha, hd]
  refine ⟨h.marker, (U.fits_iff P).mpr h.active, (V.fits_iff P).mpr h.dormant,
    max_le ?_ (h₁.active hk hs h.marker hν), h₂.dormant hk h.marker hξ⟩
  refine h.conversion.trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right ?_ (by positivity)))
  exact le_add_of_nonneg_right (by positivity)

end Display
end Centres

namespace Frame

variable {h d : ℕ} {l : Filter ℕ} {u : ℕ → ℕ} {σ : ℕ → ℝ} {f : Frame S h d}

/-- One pair of matrix tests before sampling. The four choices of
column normalization may be unrelated. -/
def Estimated (f : Frame S h d) (u : ℕ → ℕ) (σ : ℕ → ℝ) (P : ℕ) (l : Filter ℕ) : Prop :=
  ∃ (C : ℝ) (n : ℕ), ∀ᶠ i in l, ∀ j ∈ f.good i,
    (f.mainFlags i j).Estimated P (u i) (σ i) C n ∧
    (f.arcFlags i j).Estimated P (u i) (σ i) C n

/-- Read all four flags and both ordinary costs on the same good
lifts. A fixed lower bound on s pays for the logarithmic losses,
while the active exponential still uses the index's own exponent. -/
theorem Estimated.bounds (q : f.Estimated u σ P l) (hu : Tendsto u l atTop)
    (hs : ∀ᶠ i in l, 1 / 2 ≤ σ i) :
    f.Ranged P l ∧ f.ActiveCosts u σ l ∧
      ∃ n : ℕ, ∀ᶠ i in l, ∀ j ∈ f.good i,
        (f.mainFlags i j).dormantBound ≤ (u i : ℝ) ^ n ∧
        (f.arcFlags i j).dormantBound ≤ (u i : ℝ) ^ n := by
  obtain ⟨C, n, hq⟩ := q
  have hall := (hq.and ((hu.eventually (eventually_ge_atTop 2)).and hs)).mono
    fun i hi j hj => And.intro ((hi.1 j hj).1.bounds hi.2.1 hi.2.2)
      ((hi.1 j hj).2.bounds hi.2.1 hi.2.2)
  refine ⟨⟨?_, ?_⟩, ⟨Display.activeConstant C P, ?_⟩, ⟨Display.dormantPower P n, ?_⟩⟩
  · filter_upwards [hall] with i hi j hj x
    exact ⟨(hi j hj).1.1 x, (hi j hj).2.1 x⟩
  · filter_upwards [hall] with i hi j hj
    obtain ⟨⟨_, h₁, h₂, _⟩, _, h₃, h₄, _⟩ := hi j hj
    exact ⟨h₁, h₂, h₃, h₄⟩
  · filter_upwards [hall] with i hi j hj
    exact ⟨(hi j hj).1.2.2.2.1, (hi j hj).2.2.2.2.1⟩
  · filter_upwards [hall] with i hi j hj
    exact ⟨(hi j hj).1.2.2.2.2, (hi j hj).2.2.2.2.2⟩

/-- In particular the fixed lower bound follows at every pair
retained in the manuscript's closed ranges. -/
theorem Estimated.admitted (q : f.Estimated u σ P l) (hu : Tendsto u l atTop)
    {b : Scales.Band} {α : ℕ → ℝ} (hs : ∀ᶠ i in l, b.admits (α i) (σ i)) :
    f.Ranged P l ∧ f.ActiveCosts u σ l ∧
      ∃ n : ℕ, ∀ᶠ i in l, ∀ j ∈ f.good i,
        (f.mainFlags i j).dormantBound ≤ (u i : ℝ) ^ n ∧
        (f.arcFlags i j).dormantBound ≤ (u i : ℝ) ^ n := by
  apply q.bounds hu
  filter_upwards [hs] with i hi
  exact le_trans (by norm_num : (1 : ℝ) / 2 ≤ 7 / 10) (b.admitted_common hi).floor.le

/-- At fixed format the required joint estimates follow on a
single set of good lifts. The reading table may vary with each
lift and index. -/
theorem Estimated.displayed (q : f.Estimated u σ P l) (hu : Tendsto u l atTop)
    {b : Scales.Band} {α : ℕ → ℝ} (hs : ∀ᶠ i in l, b.admits (α i) (σ i))
    {L : FI} {R : ℕ} (energy : ℝ) (m : L.α → ℝ)
    (ht : ∀ᶠ i in l, ∀ j ∈ f.good i, ∃ t : ReadingTable S L R P,
      (f.mainFlags i j).lengths = ReadingTable.values h d energy m t ∧
      (f.arcFlags i j).lengths = ReadingTable.values h d energy m t)
    {w : ℕ → ℕ} (hw : ∀ᶠ i in l, (f.common.band (w i)).hi = (f.arc.band (w i)).hi) :
    f.Displayed w u P l ∧ f.ActiveCosts u σ l := by
  obtain ⟨hr, ha, hd⟩ := q.admitted hu hs
  obtain ⟨C, hc⟩ := ReadingTable.bound S L h d R P energy m
  refine ⟨⟨hr, hd, ?_, ?_, ⟨C, ?_⟩, hw⟩, ha⟩
  · filter_upwards [ht] with i hi j hj r η
    obtain ⟨t, he, _⟩ := hi j hj
    rw [he]
    rfl
  · filter_upwards [ht] with i hi j hj r η
    obtain ⟨_, he, he'⟩ := hi j hj
    rw [he, he']
  · filter_upwards [ht] with i hi j hj
    obtain ⟨t, he, _⟩ := hi j hj
    rw [he]
    exact hc t

end Frame

end
end SectionConjecture.LogBound.JointPlan
