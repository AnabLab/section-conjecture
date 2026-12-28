import SectionConjecture.LogBound.WindowPrice.HeatedLimit
import SectionConjecture.LogBound.Reverse.Complex
import SectionConjecture.LogBound.ScanReading.StruckBounds

/-!
# Uniform internal price estimates for a compiled pair

Trmean 239–253 and 277–313. All estimates are on the original
calendar. After fixing this replica and program, take one constant
for the finitely many branch occurrences and both clips, before
looking at the strike. The alphabet need not be finite.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.ScanReading.Compiled

open OAI.NumberTheory.Transcendence PeriodBounds VolumeComparison
open Tensor Schanuel Schanuel.Presentation Schanuel.Pairing Schanuel.Window
open Schanuel.Circuit Schanuel.ShiftedLattice Filter Pivot
open scoped Classical

variable {α : Type} {P : ℕ} [NeZero P] {u v : Term α} {m : ℕ → ℕ} [∀ i, NeZero (m i)]
    {W : Env ℕ} {X : ThermalReg W.thermalScale} [Presentation.Sound]
    (A : Compiled W (beltP P m ◇ X) u v) (pp : Fin P)
    (T : Bool → X ⇝ X) (Q : (rackP m ◇ X) ⇝ (rackP m ◇ X))

open PriceRows MarkedCatalogue

omit [Presentation.Sound] in
private theorem eventual_room {R : ℝ} (hR : 0 < R) (M : ℝ) {I : Type} [Finite I]
    (r : I → ℝ) : ∀ᶠ L : ℝ in atTop, ∀ i, |r i| ≤ R * (L - M) := by
  refine eventually_all.mpr fun i => ?_
  filter_upwards [eventually_ge_atTop (|r i| / R + M)] with L h
  rw [mul_comm, ← div_le_iff₀ hR]
  exact le_sub_iff_add_le.mpr h

variable {k D N K : ℝ} {hk : 2 ≤ k} {j : ℕ}

/-- Clock, bank and gate bounds before selecting a position of
the window or an ordering of the operands. -/
structure OnCalendar (hk : 2 ≤ k) (j : ℕ) (D N K : ℝ) : Prop where
  clock : ∀ i, W.t i = VolumeComparison.tick i
  hot : ∀ᶠ i in W.U, (A.bank i).Heated (units hk i j) N ∧
    BankSize k i j D ((beltP P m ◇ X) i)
  plain : ∀ i, ∃ e, (A.bank i).W.Plain e
  gates : ∀ a, ArchDecay.Within (A.V a) (PeriodBounds.signal k j * K)

variable {A}

/-- Interchanging the operands leaves the calendar unchanged. -/
theorem OnCalendar.flip (h : A.OnCalendar hk j D N K) :
    (Reverse.flipComplex A).OnCalendar hk j D N K :=
  ⟨h.clock, h.hot, h.plain, h.gates⟩

/-- After the installation, one internal bound works on the whole
bounded strike interval. -/
theorem OnCalendar.heated (h : A.OnCalendar hk j D N K) (M : ℝ) :
    ∀ᶠ L : ℝ in atTop, ∀ q : ℝ, |q| ≤ M →
      (A.reading pp T Q).HeatedAt hk j D N L (PeriodBounds.signal k j * q) := by
  have hr := PeriodBounds.signal_pos (one_lt_two.trans_le hk) j
  filter_upwards [eventual_room hr M (fun i => ((Branch.compile u).label i).2),
    eventual_room hr M (fun i => ((Branch.compile v).label i).2),
    eventual_room hr M A.r, eventually_ge_atTop (K + 1), eventually_ge_atTop (0 : ℝ)]
    with L hu hv hc hK hL q hq
  have bounds := A.struck_bounds pp hk j h.clock h.plain h.gates hu hv hc hq hK hL
  exact (h.hot.and bounds).mono fun i hi =>
    ⟨i, h.clock i, hi.1.1, hi.1.2, hi.2⟩

/-- A single bound for both orientations of the same entry. -/
theorem OnCalendar.both (h : A.OnCalendar hk j D N K) (M : ℝ) :
    let b : Reverse.Arch u v P := ⟨ℕ, W, X, m, A, pp, T, Q⟩
    ∀ᶠ L : ℝ in atTop, ∀ q : ℝ, |q| ≤ M →
      b.forward.HeatedAt hk j D N L (PeriodBounds.signal k j * q) ∧
      b.backward.HeatedAt hk j D N L (PeriodBounds.signal k j * q) := by
  intro b
  have left := h.heated pp T Q M
  have right := h.flip.heated pp (fun b => T (!b)) (invG Q) M
  exact (left.and right).mono fun _ d z hz => ⟨d.1 z hz, d.2 z hz⟩

end SectionConjecture.LogBound.ScanReading.Compiled
