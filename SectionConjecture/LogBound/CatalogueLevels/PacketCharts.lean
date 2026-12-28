import SectionConjecture.LogBound.CatalogueLevels.ScalarDay
import SectionConjecture.LogBound.SeedEstimates.ScalarDemands
import SectionConjecture.LogBound.SeedEstimates.Program

/-!
# Test the original scalar branches of the issued packet

Trchoice 6–28, 89–104, 394–421 and trcal 114–189. The scalar test
may use a common covering field to establish the bounds. The field,
primitive root and offsets of a gate are fixed at issue. Recover
the test on those actual data, for every embedding and every wire
of each joint pool, including a wire using several seed lines.
-/

set_option autoImplicit false
noncomputable section
namespace SectionConjecture.LogBound.CatalogueLevels.PhysicalLayer

open OAI.NumberTheory.Transcendence PeriodBounds HodgeBounds
open OAI.AlgebraicGeometry.ZilberPink Transport Adapter GridEstimates
open Transport.Port (arch)
open Construction SeedEstimates
open scoped Grid

variable {k η J ε β : ℝ} {w : Regime} {Y : ThermalData k}

/-- Read a numerical bound at the issued branch. The unused axis
may be advanced to the full cusp depth. No new primitive root or
coefficient field is assigned to the gate. -/
theorem tested_at_program (v : Program k η J ε)
    {K : Type} [Field K] {φ : K →+* qbar} {p : Pool} {o : Extras}
    (b : BranchData p o φ) {M : ℕ}
    (h : p.TestedData o v.d k η v.σ φ (b.branch (pitch k w.C β)) M)
    (pool : v.P = p) (ord : v.ℓ.d = v.P.e)
    (cover : ↑v.o.2.1 ⊆ Set.range v.φ)
    (lower : k ^ β ≤ v.ℓ.S true) (upper : v.ℓ.S true ≤ v.ℓ.S false)
    (cusp : v.ℓ.S false ≤ w.C * k) :
    v.P.TestedData v.o v.d k η v.σ v.φ v.ℓ M := by
  subst p
  refine ⟨⟨h.fit.two, h.fit.pos, h.fit.one, upper, h.fit.d_pos, cusp.trans h.fit.high⟩,
    h.rate, ord, cover, ?_⟩
  have strict : v.P.w.s (arch v.σ) < v.ℓ.S true := lt_of_lt_of_le (h.air true) lower
  rintro (_|_)
  · exact strict.trans_le upper
  · exact strict

variable {v : TourFormats} {h d : ℕ} {B : Scales.Band} {δ₀ Bc L₀ : ℝ}
    {hδ : 0 < δ₀} {hB : 0 ≤ Bc} {s : ScalarFormats}
    {R : v.Reservation h d B hδ hB L₀} (P : TourFormats.ScalarBills R s)
    (len : s.Z → ℕ) (width : s.Z → ℝ) (jets depth : s.Z → ℕ)
    {L : Type} [Finite L] {D : ℝ} {δ : s.Z → ℝ}

local notation "M₀" => fun z => branchBound w.C (10 * (jets z + 1)) (depth z)

/-- Use the common tax and local price of each packet for every
occurrence, with the same pool across the marks and labels. The
conclusion is the field of `Program.Calibration` on the given gate. -/
theorem ScalarDay.packet_charts (paid : ScalarDay w D (P.cost len width (M₀)) Y η δ)
    (hk : 1 ≤ k) (p : L → Pool) (o : L → Extras) (z : L → s.Z)
    (tax : ∀ l, (p l).tax ≤ 10 * (jets (z l) + 1))
    (localBound : ∀ l σ, (p l).w.s (arch σ) ≤ D) :
    ∀ (l : L) (q : Program k η J ε), q.P = p l → q.o = o l →
      q.d ≤ depth (z l) → q.ℓ.d = q.P.e → ↑(o l).2.1 ⊆ Set.range q.φ →
      ∀ β ∈ Set.Icc η w.βmax, k ^ β ≤ q.ℓ.S true →
        q.ℓ.S true ≤ q.ℓ.S false → q.ℓ.S false ≤ w.C * k →
        q.P.TestedData q.o q.d k η q.σ q.φ q.ℓ ((M₀) (z l)) := by
  obtain ⟨F, _, use⟩ := paid.2 p o ∅
  obtain ⟨_, b, tests⟩ := use F.val.toRingHom (fun x hx => ⟨⟨x, hx⟩, rfl⟩)
  intro l q pool offsets small ord cover β hβ lo order hi
  have fee : branchBound w.C (p l).tax q.d ≤ (M₀) (z l) := by
    exact max_le_max
      (Nat.mul_le_mul_left 2 (Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) small)
        (tax l))) le_rfl
  have air : (p l).w.s (arch q.σ) ≤ D * k ^ (β - η) :=
    (localBound l q.σ).trans (le_mul_of_one_le_right
      (((p l).w.s.nonneg _).trans (localBound l q.σ))
      (Real.one_le_rpow hk (sub_nonneg.mpr hβ.1)))
  have test := tests l (z l) q.d q.σ β fee hβ.2 air
  exact tested_at_program (w := w) q (b l) test pool ord (by rw [offsets]; exact cover) lo order hi

end SectionConjecture.LogBound.CatalogueLevels.PhysicalLayer
