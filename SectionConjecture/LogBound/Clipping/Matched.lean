import SectionConjecture.LogBound.Clipping.Naturality

/-!
# Passing a phase test at matched temperature

[A, §F.8], Appendix A. At a matched endpoint the lower
bound on the state gives a bounded fee. On any representative
of a fixed full-band object the fee changes negligibly.
-/

namespace SectionConjecture.LogBound.Clipping

noncomputable section

open OAI.NumberTheory.Transcendence
open PeriodBounds CuspComparison LimitStates Schanuel.MovingFlags
open Schanuel.Circuit Schanuel.CAT
open Filter Topology Arena
open scoped Alphabet

local instance : FullBandLaws := FullBandLaws.holds
local instance : FullBand.Core := FullBand.Core.holds

variable [Digit] {α : Type} {B : Batch α} [B.VanishingBatch] {K : LogScale B.U}
variable {t : Therm} {I : Type} [Fintype I]

open ActivationPlane
variable {m : ∀ i, Meter (B.arena i)}
variable {x : BandFamily B t I} {X : FullBand B t I} {q : Query I}

/-- Radial tests on arbitrary raw representatives, with the
ghost held at temperature u. -/
abbrev Checks (K : LogScale B.U) (m : ∀ i, Meter (B.arena i))
    (u : ℝ) (x : Raw B.deep (FullLabels I)) (q : Query I) : Prop :=
  QueryBound (B := fun p : α × ℕ => radial p.2) B.deep.U (fun p => K.height p.1)
    id (fun p => m p.1) u x q

/-- At matched temperature the fee is uniformly bounded
for every bounded family of test lists, hence negligible. -/
theorem matched (hm : AsymptoticMeasurements B.U K.height m) (u : ℝ) (q : Query I) :
    Checks K m u (Raw.anchor _ _ u) q := by
  intro Q _ w hw bd
  obtain ⟨D,hD⟩ := bd
  have e := hm.season.pull ((default : LimitStates.Inner α).rk B.U).tendsto
  apply faint_of_bound (faint_const e.grows (4 * (‖q‖ * |D|)))
  filter_upwards [e.laws] with i hi
  obtain ⟨_,h⟩ := hi
  refine ⟨h.nonneg .., h.lower (lower_anchor _ u) (by positivity) (hw _) ?_⟩
  intro x j
  rw [tone, norm_mul]
  exact mul_le_mul (norm_ask q x) ((hD _ j).trans (le_abs_self _))
    (norm_nonneg _) (norm_nonneg _)

/-- Reading a test on a full-band representative suffices.
Its fee on a second representative has the same limit. -/
theorem change (hK : B.Trace K) (hm : AsymptoticMeasurements B.U K.height m)
    {z : Raw B.deep (FullLabels I)} (hx : x.Shows X) (hz : z.Shows X.full)
    (h : Checks K m t.u z q) : Reads K m x q := by
  refine Pass.move h (hm.season.pull ((default : LimitStates.Inner α).rk B.U).tendsto) ?_
  have zero := (hz.sq_eq hx.full).trans (Obj.sq_self X.full)
  have he : B.deep.Negligible (fun p => dist (z p) (x.full p)) := zero
  refine (OAI.Analysis.Scale.negligible_iff.mp he).congr' (.of_forall fun p => ?_)
  change √(B.weight p.1) * _ = _
  dsimp only
  rw [hK.weight, Real.sqrt_inv, div_eq_inv_mul]
  rfl

omit [Digit] [B.VanishingBatch] in
/-- The same parameter interpolates the state and the ghost,
including cuts at either endpoint. -/
theorem fraction (s : t.Span) (w : 0 < t.width) :
    ∃ r : unitInterval, t.l + r * (t.u - t.l) = s.val := by
  have h : 0 < t.u - t.l := w
  refine ⟨⟨(s.val - t.l) / (t.u - t.l),
    div_nonneg (sub_nonneg.mpr s.property.1) h.le,
    (div_le_one h).mpr (sub_le_sub s.property.2 le_rfl)⟩, ?_⟩
  change t.l + (s.val - t.l) / (t.u - t.l) * (t.u - t.l) = s.val
  rw [div_mul_cancel₀ _ h.ne', add_sub_cancel]

end
end SectionConjecture.LogBound.Clipping
