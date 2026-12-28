import SectionConjecture.LogBound.JointPlan.Centres.DisplayBand
import SectionConjecture.LogBound.JointPlan.Centres.ScalarTransport

/-!
# Degree range of both long scalar flags

The highest possible level of a copied coefficient is R + (R - 1).
Above that level only a pure output could remain, and the correction
vanishes on pure outputs. All bounds refer to the full scalar list.
-/

set_option autoImplicit false
set_option Elab.async false
noncomputable section

namespace SectionConjecture.LogBound.JointPlan.Centres

open OAI.NumberTheory.Transcendence PeriodBounds Groups DigitWindows
open FlagInterpolation MarkedWires Restriction MeasuredFlags
open scoped Alphabet

variable {h d R : ℕ} {H : Ranks.Hodge h d R} {arc : Bool}

section Extremes

variable {S : Shape} {A : HodgeData S H} {b : Location A arc} {E : Extension b}
    {D : Coeff h d R → ℂ} {I : S.equations.α → ℂ} {c : ℂ}
    {x n : S.inputs.α → ℂ} {o : S.output.α → ℂ}

/-- Even the highest copied level has been passed. -/
theorem Extension.scalarDormant_vanish {k : ℤ} (hk : ((2 * R - 1 : ℕ) : ℤ) < k)
    (hs : E.scalarDormant k D I c x n o) :
    D = 0 ∧ I = 0 ∧ c = 0 ∧ x = 0 ∧ n = 0 ∧ o = 0 := by
  have hR := A.order_pos
  obtain ⟨hi, hc, hx, hn⟩ := hs.2.1 (by omega)
  refine ⟨?_, hi, hc, hx, hn, ?_⟩
  · apply centredCoeff_injective E.endpoint
    rw [map_zero]
    funext u
    exact hs.1 u.1 u.2 (by have := u.2.degree_le; omega)
  · apply centredOut_injective A hR E.output
    rw [map_zero]
    funext j
    exact hs.2.2 j (by have := (A.outputColumns j).prop; omega)

end Extremes

namespace WireSide

variable {W I X O : FI} {A : HodgeData (systems W h d R I X O).shape H}
    {b : Location A arc} {E : Extension b}

set_option maxHeartbeats 400000 in
/-- The dormant scalar tape is bounded on the full list. The transport
of that same list is an equivalence, so both extremes transfer. -/
theorem BlockBases.scalar_degrees {band : CentralBand} {c : WireSide W h d R band}
    {Q : BlockBases (systems W h d R I X O)} (read : Q.Readings c E) {j : Fin R}
    (full : ∀ (k : ℤ) (D : Coeff h d R → ℂ) (i : I.α → ℂ) (t : ℂ)
      (x n : X.α → ℂ) (o : O.α → ℂ), scalarVector (W := W) (h := h) (d := d) (R := R)
        (I := I) (X := X) (O := O) D i t x n o ∈ Q.scalar.tape k ↔
      polynomialShear E j (Param.mk 0 D i t x n o) ∈ dormantBox E k) :
    InScale (2 * R - 1) Q.scalar.degree ∧ InScale (2 * R - 1) Q.dormantScalar.degree := by
  have hd : Fits (2 * R - 1) Q.dormantScalar.tape := by
    refine ⟨fun _ _ hij => Submodule.map_mono (anti_std hij), ?_, ?_⟩
    · refine top_unique fun v _ => ?_
      obtain ⟨D, i, t, x, n, o, rfl⟩ := exists_scalarVector v
      rw [read.dormantScalar]
      exact ⟨fun _ _ hl => by omega, fun hl => by omega, fun _ hl => by omega⟩
    · refine bot_unique fun v hv => ?_
      obtain ⟨D, i, t, x, n, o, rfl⟩ := exists_scalarVector v
      rw [read.dormantScalar] at hv
      obtain ⟨hD, hi, ht, hx, hn, ho⟩ := Extension.scalarDormant_vanish (by omega) hv
      rw [Submodule.mem_bot, hD, hi, ht, hx, hn, ho]
      funext l
      rcases l with ((l | l) | ⟨⟩ | l | l | l) <;> rfl
  refine ⟨Q.scalar.shows.fits_iff.mp ?_, Q.dormantScalar.shows.fits_iff.mp hd⟩
  refine ⟨fun _ _ hij => Submodule.map_mono (anti_std hij), ?_, ?_⟩
  · refine top_unique fun v _ => ?_
    rw [read.scalarTransport_iff j full, hd.lo]
    exact Submodule.mem_top
  · refine bot_unique fun v hv => ?_
    rw [read.scalarTransport_iff j full, hd.hi, Submodule.mem_bot] at hv
    rw [Submodule.mem_bot]
    apply (scalarTransport E j).injective
    rw [hv, map_zero]

end WireSide
end SectionConjecture.LogBound.JointPlan.Centres
