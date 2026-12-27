import SectionConjecture.LogBound.MovingGates.Lit
import OAI.NumberTheory.Transcendence.VolumeComparison.Puiseux.Twist

/-!
# The interior vertices have no cusp powers

The path vertices between the two cusps have zero arc. Their markings do not involve the cusp
variable at all, so they stay constant when only the cusp angle varies (`trmark.tex`
l.177–182, `trcal.tex` l.289–312).

The proof rescales the cusp variable by the powers of `2` (openai/math's `Puiseux.twist`). At
zero arc this fixes the base and the line coordinate, so every rescaled marking is a translate
of the marking by an element of the finite group of the chart
(`MarkedChart.exists_push_eq_of`). Two different powers of `2` then give the same marking, and
a nonzero coefficient at an exponent `i` forces `i none = 0`.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.MovingGates

open OAI.NumberTheory.Transcendence
open PeriodBounds MarkedSystems HodgeBounds VolumeComparison MarkedCharts

/-- The scaling of the variables that multiplies the cusp variable by `2 ^ n` and fixes the
others. -/
noncomputable def zeroArcScale {S : Bottom} (U : Coords S) (n : ℕ) : U.Var → qbarˣ :=
  Function.update 1 none (Units.mk0 2 two_ne_zero ^ n)

/-- The monomial at the exponent `i` is scaled by `2 ^ (n * i none)`. -/
theorem mon_zeroArcScale {S : Bottom} (U : Coords S) (n : ℕ) (i : U.Var → ℤ) :
    (Puiseux.mon (zeroArcScale U n) i).val = (2 : qbar) ^ ((n : ℤ) * i none) := by
  rw [Puiseux.mon, Fintype.prod_eq_single none fun j hj => by simp [zeroArcScale, hj]]
  simp [zeroArcScale, zpow_mul]

/-- Rescaling the cusp variable fixes the Taylor expansions at the centre. -/
theorem twist_zeroArcScale_baseSeries {S : Bottom} (U : Coords S) (n : ℕ) (q : S.A →+* qbar)
    (x : S.A) :
    Puiseux.twist (zeroArcScale U n) (U.baseSeries q x) = U.baseSeries q x := by
  refine HahnSeries.ext (funext fun i => ?_)
  rw [Puiseux.coeff_twist, mon_zeroArcScale]
  by_cases hi : (U.baseSeries q x).coeff i = 0
  · rw [hi, mul_zero]
  · rw [(baseSeries_support U q x i hi).2, mul_zero, zpow_zero, one_mul]

/-- At zero arc the entire marking is independent of the cusp variable. -/
theorem IsVertex.zero_arc_support {S : Bottom} {M : MarkedChart S} {U : Coords S}
    {c : S.A} {χ : M.F.A →+* Puiseux U.Var qbar} (h : IsVertex M U c 0 χ)
    (f : M.F.A) (i : U.Var → ℤ) (hi : i ∈ (χ f).support) : i none = 0 := by
  let ψ (n : ℕ) : M.F.A →+* Puiseux U.Var qbar := (Puiseux.twist (zeroArcScale U n)).comp χ
  have hψ (n : ℕ) : ∃ g : M.G, M.F.push g χ = ψ n := by
    refine M.exists_push_eq_of U (fun x => ?_) ?_
    · rw [RingHom.comp_apply, h.base, twist_zeroArcScale_baseSeries]
    · rw [RingHom.comp_apply, h.line, vertexLine, Polynomial.eval₂_zero, add_zero,
        twist_zeroArcScale_baseSeries]
  choose g hg using hψ
  have := M.fintype
  obtain ⟨m, n, hmn, hgmn⟩ := Finite.exists_ne_map_eq_of_infinite g
  have key : ψ m = ψ n := by rw [← hg m, ← hg n, hgmn]
  have hc : (2 : qbar) ^ ((m : ℤ) * i none) * (χ f).coeff i =
      (2 : qbar) ^ ((n : ℤ) * i none) * (χ f).coeff i := by
    rw [← mon_zeroArcScale, ← mon_zeroArcScale]
    exact congrArg (fun φ : M.F.A →+* Puiseux U.Var qbar => (φ f).coeff i) key
  have hz : (m : ℤ) * i none = n * i none := by
    have h2 := mul_right_cancel₀ hi hc
    have h3 : (2 : ℚ) ^ ((m : ℤ) * i none) = 2 ^ ((n : ℤ) * i none) := by
      apply (algebraMap ℚ qbar).injective
      simpa only [map_zpow₀, map_ofNat] using h2
    exact zpow_right_injective₀ two_pos (by norm_num) h3
  by_contra h0
  exact hmn (by exact_mod_cast mul_right_cancel₀ h0 hz)

end SectionConjecture.LogBound.MovingGates
