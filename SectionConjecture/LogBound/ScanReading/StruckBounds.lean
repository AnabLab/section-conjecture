import SectionConjecture.LogBound.ArchDecay.Gates
import SectionConjecture.LogBound.ScanReading.Compiled
import SectionConjecture.LogBound.TraceCharts.ComplexWindow
import SectionConjecture.LogBound.TraceCharts.RawScores
import SectionConjecture.LogBound.FullRows.WindowFills
import SectionConjecture.LogBound.FullRows.Evaluate
import SectionConjecture.LogBound.MarkedCatalogue.PricedRows

set_option autoImplicit false

namespace SectionConjecture.LogBound.ScanReading.Compiled

open OAI.NumberTheory.Transcendence PeriodBounds VolumeComparison
open Tensor Schanuel Schanuel.Presentation Schanuel.Pairing Schanuel.Window
open Schanuel.Circuit Schanuel.ShiftedLattice Filter Pivot
open Schanuel.ThermalPrice
open scoped Classical

variable {α : Type} {P : ℕ} [NeZero P] {u v : Term α} {m : ℕ → ℕ} [∀ i, NeZero (m i)]
    {W : Env ℕ} {X : ThermalReg W.thermalScale} [Presentation.Sound]
    (A : Compiled W (beltP P m ◇ X) u v) (pp : Fin P)

/-- Bounds on the struck internal window of the actual complex program.
Trmean 239–253, 277–313 and trmark 437–479.
The gates of the leaves and the charges of the columns suffice in either order. -/
theorem struck_bounds {k N M K q : ℝ} (hk : 2 ≤ k) (j : ℕ)
    (clock : ∀ i, W.t i = VolumeComparison.tick i)
    (plain : ∀ i, ∃ e, (A.bank i).W.Plain e)
    (gates : ∀ a, ArchDecay.Within (A.V a) (PeriodBounds.signal k j * K))
    (hu : ∀ l, |((Branch.compile u).label l).2| ≤ PeriodBounds.signal k j * (N - M))
    (hv : ∀ l, |((Branch.compile v).label l).2| ≤ PeriodBounds.signal k j * (N - M))
    (hr : ∀ b, |A.r b| ≤ PeriodBounds.signal k j * (N - M))
    (hq : |q| ≤ M) (hK : K + 1 ≤ N) (hN : 0 ≤ N) :
    ∀ᶠ i in W.U,
      let R := PeriodBounds.signal k j
      let x := N * R / VolumeComparison.tick i
      InternalSheets.Bounds ((WindowPrice.strike (atWindow pp A.family) (R * q)).T i)
        (Real.exp x) (Real.exp x) x := by
  let R := PeriodBounds.signal k j
  let B := Branch.compile u
  let C := Branch.compile (v.bump (-(R * q)))
  have hR : 0 < R := PeriodBounds.signal_pos (one_lt_two.trans_le hk) j
  -- Only the finitely many occurrences of the struck program have to be simultaneous.
  have leaf (l : B.L ⊕ C.L) :=
    let h := gates (Stack.Window.labels B C l).1
    (h.1 R hR).and (h.2 R hR)
  filter_upwards [eventually_all.mpr leaf] with i hi
  let d := PriceRows.units hk i j
  have rate : Real.exp ((R * K + R) / W.t i) ≤ Real.exp (N * R / d.lam) := by
    rw [clock, Real.exp_le_exp]
    apply div_le_div_of_nonneg_right _ d.lam_pos.le
    rw [mul_comm N]
    simpa only [mul_add, mul_one] using mul_le_mul_of_nonneg_left hK hR.le
  have hΓ := Real.one_le_exp (div_nonneg (mul_nonneg hN hR.le) d.lam_pos.le)
  obtain ⟨e, he⟩ := plain i
  refine ⟨(Real.exp_pos _).le, fun l => (op_iff ..).mpr ((hi l).1.trans rate),
    fun l => (op_iff ..).mpr ((hi l).2.trans rate), ?_,
    TraceCharts.raw_wire _ e he d hN, ?_⟩
  · intro b
    cases b
    · change Op ((Frequency.split pp m X).future i) _
      rw [Frequency.future_eq_proj]
      exact (TraceCharts.op_proj _).mono hΓ
    · change Op ((Frequency.split pp m X).nonpast i) _
      rw [Frequency.nonpast_eq_proj]
      exact (TraceCharts.op_proj _).mono hΓ
  · have hs := TraceCharts.raw_scores u v d hu hv (hr false) (hr true) hq (le_refl N)
    rintro (l | b)
    · have hl : ∀ l, |(Stack.Window.labels B C l).2 / W.t i| ≤ N * R / d.lam := by
        unfold C
        rw [clock, FullRows.compile_bump]
        exact hs.1
      exact hl l
    · cases b
      · change |A.r false / W.t i| ≤ _
        rw [clock]
        exact hs.2.1
      · change |(A.r true + -(R * q)) / W.t i| ≤ _
        rw [clock, ← sub_eq_add_neg]
        exact hs.2.2

end SectionConjecture.LogBound.ScanReading.Compiled
