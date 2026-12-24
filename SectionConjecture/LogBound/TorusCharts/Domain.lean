import SectionConjecture.LogBound.TorusCharts.Values

/-!
# A single disk for the torus functions

Lemma 12.2 (`lem:equations`). The extra denominator and the
allowed radius are fixed before the multiple or the division
level is chosen.
-/

namespace SectionConjecture.LogBound.TorusCharts

noncomputable section

open SAV AV Division SmallDivision MvPolynomial RationalJets

variable {k : Type} [Field k] {G : AbVar k} {O : OriginChart G}
  {σ τ ρ : Type} {n : ℕ} {u : σ → O.R}

namespace Values

variable (V : Values O τ) {L : Type} [NormedField L] [Algebra k L]

/-- Maximum permitted radius coming from this principal open. -/
def limit (L : Type) [NormedField L] [Algebra k L] : ℝ := ‖O.atZero L V.den‖

/-- The restriction on the disk is compatible with every prior
finite list and positive upper bound on its radius. -/
theorem positive (L : Type) [NormedField L] [Algebra k L] : 0 < V.limit L := by
  rw [limit, OriginChart.atZero, AlgHom.comp_apply, norm_pos_iff, ne_eq,
    map_eq_zero_iff (Algebra.ofId k L) (Algebra.ofId k L).injective]
  exact V.regular

/-- Two finite requirements on the normalized domain. -/
structure Fits (B : Disk O L) : Prop where
  mem : V.den ∈ B.s
  small : B.r < V.limit L

variable {V} {B : Disk O L}

/-- All points of the disk are in the principal open on which
the moving torus coordinates can be evaluated. -/
theorem Fits.unit (h : V.Fits B) (x : B.Point) : IsUnit (x.val V.den) := by
  apply isUnit_iff_ne_zero.mpr
  intro hz
  have hn := x.property V.den h.mem
  rw [hz, zero_sub, norm_neg] at hn
  exact h.small.not_ge hn

/-- Detect regularity after embedding the centre into the local
field. No topology on the original field is needed. -/
theorem Fits.descend (h : V.Fits B) {K : Type} [Field K] [Algebra k K]
    (φ : K →ₐ[k] L) (q : O.R →ₐ[k] K) (x : B.Point) (hx : φ.comp q = x.val) :
    IsUnit (q V.den) := by
  have hu := (h.unit x).ne_zero
  rw [← hx, AlgHom.comp_apply] at hu
  exact isUnit_iff_ne_zero.mpr (fun hz => hu ((congrArg φ hz).trans (map_zero φ)))

end Values

end
end SectionConjecture.LogBound.TorusCharts
