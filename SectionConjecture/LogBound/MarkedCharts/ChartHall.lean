import SectionConjecture.LogBound.TraceCharts.ModelOverSpread
import SectionConjecture.LogBound.MarkedCharts.CageTorsors

/-!
# A hall on the moving chart, and the level torsors of the actual block

Gap (G1) of #2120 (comment 8096081620). In `TraceCharts.exists_overSpread` the actual punctured
line is `M.line`, a line over the ring `M.D.R` of a descended moving chart. That ring is étale
over `A.R[X]`, where `A.R` is étale over polynomials over the number field `A.F` of the
rational chart. openai/math's level torsors live over a hall, so `M.D.R` needs a hall.

`MovingChart.hall` puts one on `D.R`. Its field is `A.F`, embedded in `ℂ` by `σ`. Smoothness is
proved here. Two things are hypotheses:
* `geo`: `D.R` is geometrically integral over the field. This follows from the étale
  neighbourhood `T` being geometrically integral over `k`, since `D.R ⊗ k ≅ T` by the two
  base-change fields of `RationalChart` and `MovingChart`;
* `pt`: a complex point of `D.R` that restricts to `σ` on `A.F`.
No field of `LineModel`, `MovingChart` or `RationalChart` has to change.

`LineModel.exists_block` is the assembly. Its inputs are the hall hypotheses, an integral
`2`-adic system over a hall `H₁` and a pass (G2) from the line's hall `M.line.W` to `H₁`.
The pulled-back system then has frame torsors at both levels, related by reduction. The torsor
at the lower level is a bottom torsor of `M`, so it has the `OverSpread` of `modelOverSpread`.
-/

set_option autoImplicit false

noncomputable section

namespace SectionConjecture.LogBound.MarkedCharts

open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems HodgeBounds PuiseuxBounds
open LevelTorsors Polynomial
open scoped TensorProduct

variable {k E T : Type} [Field k] [CharZero k] [CommRing E] [CommRing T] {g : ℕ}
  {f : MvPolynomial (Fin g) k →+* E}

/-- The number field of a rational chart, embedded in `ℂ` by `σ`. -/
def RationalChart.field (A : RationalChart f) (σ : k →+* ℂ) : IntermediateField ℚ ℂ :=
  A.F.map σ.toRatAlgHom

instance (A : RationalChart f) (σ : k →+* ℂ) : FiniteDimensional ℚ (A.field σ) :=
  haveI := A.finite
  (IntermediateField.equivMap A.F σ.toRatAlgHom).toLinearEquiv.finiteDimensional

namespace MovingChart

variable {A : RationalChart f} {p : E[X] →+* T} {q : T →+* E} (D : MovingChart A p q)

/-- The constants `A.F` on the moving chart, through `A.R` and `A.R[X]`. -/
def fieldMap : A.F →+* D.R :=
  letI := A.param
  D.ψ.comp (Polynomial.C.comp ((algebraMap (MvPolynomial (Fin g) A.F) A.R).comp MvPolynomial.C))

theorem smooth_fieldMap : D.fieldMap.Smooth := by
  let := A.param
  have h1 : (MvPolynomial.C : A.F →+* MvPolynomial (Fin g) A.F).Smooth :=
    RingHom.smooth_algebraMap.mpr inferInstance
  have h2 : (algebraMap (MvPolynomial (Fin g) A.F) A.R).Smooth :=
    ((RingHom.etale_iff_formallyUnramified_and_smooth _).mp
      (RingHom.etale_algebraMap.mpr A.param_etale)).2
  have h3 : (Polynomial.C : A.R →+* A.R[X]).Smooth := RingHom.smooth_algebraMap.mpr ⟨inferInstance, inferInstance⟩
  have h4 : D.ψ.Smooth := ((RingHom.etale_iff_formallyUnramified_and_smooth _).mp
    (RingHom.etale_algebraMap.mpr D.etale)).2
  exact RingHom.Smooth.stableUnderComposition _ _
    (RingHom.Smooth.stableUnderComposition _ _
      (RingHom.Smooth.stableUnderComposition _ _ h1 h2) h3) h4

/-- `D.R` as an algebra over the chart field inside `ℂ`. -/
@[instance_reducible]
def hallAlg (σ : k →+* ℂ) : Algebra (A.field σ) D.R :=
  (D.fieldMap.comp
    (IntermediateField.equivMap A.F σ.toRatAlgHom).symm.toAlgHom.toRingHom).toAlgebra

theorem smooth_hall (σ : k →+* ℂ) :
    letI := D.hallAlg σ
    Algebra.Smooth (A.field σ) D.R := by
  let := D.hallAlg σ
  refine RingHom.smooth_algebraMap.mp (RingHom.Smooth.stableUnderComposition _ _ ?_
    D.smooth_fieldMap)
  exact ((RingHom.etale_iff_formallyUnramified_and_smooth _).mp
    (RingHom.Etale.of_bijective
      (IntermediateField.equivMap A.F σ.toRatAlgHom).symm.bijective)).2

/-- (G1) **The hall of the moving chart.** Field `A.F` inside `ℂ` by `σ`, ring `D.R`. The
hypotheses are geometric integrality `geo` and a complex point `pt` over `σ`. -/
def hall (σ : k →+* ℂ)
    (geo : letI := D.hallAlg σ
      ∀ (K : Type) [Field K] [Algebra (A.field σ) K], IsDomain (D.R ⊗[A.field σ] K))
    (pt : D.R →+* ℂ) (hpt : ∀ x : A.F, pt (D.fieldMap x) = σ x) : Hall :=
  letI := D.hallAlg σ
  haveI := D.smooth_hall σ
  { E := A.field σ
    A := D.R
    geometric := geo
    a := ⟨pt, fun r => by
      change pt (D.fieldMap _) = _
      rw [hpt]
      exact congrArg Subtype.val
        ((IntermediateField.equivMap A.F σ.toRatAlgHom).apply_symm_apply r)⟩ }

end MovingChart

end SectionConjecture.LogBound.MarkedCharts

namespace SectionConjecture.LogBound.TraceCharts

open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems HodgeBounds PuiseuxBounds
open TorusCharts SAV AV Vertical MarkedCharts LevelTorsors Polynomial
open scoped TensorProduct

variable {k : Type} [Field k] [CharZero k] {G : AbVar k} {n N : ℕ} {V : Universal G n}
  {U : ScalarOpen V.family} {K L : Type} [Field K] [Field L]
  [Algebra (MvPolynomial (Fin n) U.C.R) K] [Algebra K L]
  {B : Centre U N K L} {J I H : Type} {D : B.Paths J I H}
  {σ : k →+* ℂ} {O : OriginChart G} {s : V.family.Normalized O}
  {ι : Type} {z : ι → O.R} {C : D.OnCover s z σ}
  {T : Type} [CommRing T] {p : B.ring[X] →+* T} {q : T →+* B.ring}
  {P : PuncturedLineData B.ring} {Q : PuncturedLineData T} {c : T}

/-- **The level torsors of the actual block, with (G2) as an input.** Take the hall on the
moving chart of `M` (hypotheses `geo`, `pt` of `MovingChart.hall`), an integral `2`-adic system
`X` over a hall `H₁`, and a pass `G2` from the hall of the actual line `M.line` to `H₁`. The
pulled-back system has frame torsors `F₀`, `F` at levels `b₀ ≤ b`, and `F` reduces to `F₀`.
`F₀` is a torsor on the punctured line `M.line`, so it is a bottom torsor of `M`; its
coordinates are adapted and `modelOverSpread` gives its `OverSpread`. -/
theorem LineModel.exists_block (M : LineModel B.spreadChart p q Q c C.w)
    (hB : Nonempty B.Fibre) (hc : c ∈ Q.holes)
    (hQ : q '' (Q.holes : Set T) = P.holes) (h : C.Listed P (q c))
    (geo : letI := M.D.hallAlg σ
      ∀ (F : Type) [Field F] [Algebra (M.A.field σ) F], IsDomain (M.D.R ⊗[M.A.field σ] F))
    (pt : M.D.R →+* ℂ) (hpt : ∀ x : M.A.F, pt (M.D.fieldMap x) = σ x)
    {m : Type} [Fintype m] [DecidableEq m] {H₁ : Hall} {X : ArithmeticSystem 2 H₁ m}
    (hX : X.Integral) (G2 : Pass (show Cage (M.D.hall σ geo pt hpt) from M.line).W H₁)
    {b₀ b : ℕ} (h0 : 1 ≤ b₀) (hb : b₀ ≤ b) :
    ∃ (F₀ : Torsor M.line.B (GL m (ZMod (2 ^ b₀))))
      (F : Torsor M.line.B (GL m (ZMod (2 ^ b)))),
      IsFrameTorsor (hX.pull G2).onAnchorZ b₀ F₀ ∧ IsFrameTorsor (hX.pull G2).onAnchorZ b F ∧
        Reduces 2 F F₀ ∧ (M.D.coords M.line M.cusp F₀).Adapted ∧
        Nonempty (OverSpread (M.D.bottom M.line M.cusp F₀) (M.D.coords M.line M.cusp F₀) C) := by
  obtain ⟨F₀, F, h₀, h₁, hr⟩ :=
    exists_reduces_pull (show Cage (M.D.hall σ geo pt hpt) from M.line) hX G2 h0 hb
  exact ⟨F₀, F, h₀, h₁, hr, M.D.adapted _ _ _, ⟨modelOverSpread M hB hc hQ h F₀⟩⟩

end SectionConjecture.LogBound.TraceCharts
