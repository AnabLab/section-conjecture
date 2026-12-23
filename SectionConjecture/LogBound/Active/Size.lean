import OAI.AlgebraicGeometry.ZilberPink.Availability.Measurement.Theorem
import SectionConjecture.LogBound.Active.Floor

/-!
# Real sizes of two-flag measurements

Section 14, (14.6) (`eq:size`), with one active length for both orientations.
-/

open OAI.AlgebraicGeometry.ZilberPink
open OAI.NumberTheory.Transcendence PeriodBounds
open Nonstandard Grid PadCalculus ValuedLattice Availability
open FlagInterpolation hiding ht Maps

namespace SectionConjecture.LogBound.Active

noncomputable section

variable [M : World] [Arith M] [BandRules M]
variable {k β : ★ ℝ} {a : ★ Arena} {c : ℕ} (m : GridSystem k a c)
variable {ι : Type} [DecidableEq ι] [Fintype ι] [FrameIx ι]
variable {J : Band} {X : Case ι} {P : ℕ}

/-- Use the measurement theorem on the very grid that fixes the exponent. -/
def measure (h : m.Generic β) :
    Measure k β (c + 3) OrientationData.margin m.toValuedLattice :=
  (OrientationData.mk m h).meter

/-- The size in (14.6) before resolving the determinant of the gauge
into its individual markers. The finite cost condition gives bounded
logarithmic determinant even for a nondiagonal change of frame. -/
theorem real_size (h : m.Generic β) (w : Wide k (OrientationData.margin P) J)
    (hx : X.Costs k P) :
    st (size ((measure m h).run J X)) =
      2 * (Fintype.card ι * st (J.right (sLog k)) + st (bulkLog k X.D) +
        length m β * FlagInterpolation.ht X.F +
        (1 - length m β) * FlagInterpolation.ht X.G) := by
  have : Giant k := ⟨m.huge_k⟩
  have d := ((Limited.natCast (Fintype.card ι)).mul
    (Limited.map_real realEmbed (P : ℝ))).of_abs_le (bulkLog_abs_le hx.gauge)
  have j := (Limited.natCast (Fintype.card ι)).mul (show Limited _ from w.1.2)
  have a := (limited m h).mul (Limited.intCast (FlagInterpolation.ht X.F))
  have b := (Limited.one.sub (limited m h)).mul (Limited.intCast (FlagInterpolation.ht X.G))
  rw [(measure m h).size w hx, Case.score]
  change st (2 * (_ + (_ + m.eta β * _ + (1 - m.eta β) * _))) = _
  rw [(Limited.ofNat 2).st_mul (j.add ((d.add a).add b)), j.st_add ((d.add a).add b),
    (d.add a).st_add b, d.st_add a, (Limited.natCast _).st_mul w.1.2,
    (limited m h).st_mul (Limited.intCast _),
    (Limited.one.sub (limited m h)).st_mul (Limited.intCast _),
    Limited.one.st_sub (limited m h)]
  simp only [st_ofNat, st_one, st_natCast, st_intCast, length, add_assoc]

/-- The marker is the negative of the level of its moving basis vector.
The exponent can be a half-integer or an arbitrary real number. -/
def Markers (k : ★ ℝ) (X : Case ι) (w : ι → ℝ) : Prop :=
  ∃ n : ι → ★ ℤ, X.D.val = Matrix.diagonal (fun j => (twoRaised (n j)).val) ∧
    ∀ j, level (sLog k) (n j) = realEmbed (-w j)

omit [FrameIx ι] in
theorem Markers.total {w : ι → ℝ} (h : Markers k X w) :
    st (bulkLog k X.D) = -∑ j, w j := by
  obtain ⟨n, eq, hn⟩ := h
  have f (j : ι) : lg k (twoRaised (n j)).val = realEmbed (-w j) := by
    rw [← level_lg, hn]
  rw [bulkLog, eq, Matrix.det_diagonal, lg_prod (fun j _ => (twoRaised (n j)).ne_zero)]
  simp_rw [f]
  rw [← map_sum, st_map_real, Finset.sum_neg_distrib]

/-- The two-flag size formula (14.6) for the assigned object, with
the *same* `length` as in the simultaneous exponent theorem. -/
theorem marked_size {w : ι → ℝ} (h : m.Generic β)
    (hw : Wide k (OrientationData.margin P) J) (hx : X.Costs k P)
    (hd : Markers k X w) :
    st (size ((measure m h).run J X)) =
      2 * ∑ j, (st (J.right (sLog k)) - w j) +
      2 * (length m β * FlagInterpolation.ht X.F +
        (1 - length m β) * FlagInterpolation.ht X.G) := by
  rw [real_size m h hw hx, hd.total, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul]
  ring

end

end SectionConjecture.LogBound.Active
