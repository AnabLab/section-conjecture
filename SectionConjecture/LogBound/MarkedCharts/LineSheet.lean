import SectionConjecture.LogBound.MarkedCharts.Coords
import SectionConjecture.LogBound.MarkedCharts.Pull
import Mathlib.RingTheory.TensorProduct.MvPolynomial

/-!
# The universal line chart

The mixed estimate (20.1) (`trmark.tex`, "Uniform charts at the places",
l.222–256, `eq:series5`) bounds the coefficients of a frame function in the
étale increments `u` near a centre `q` of `U′` together with the line
increment `z`. The two-slot estimate `MarkedChart.bounded` has only one
movement variable in the base. To reach all directions in `u` at once, the
chart of `U′` is replaced by the universal family of lines through it.

Given étale coordinates `(u_0, …, u_g)` (`Coords`), the base of the new chart
is `A′ = A[ξ_0, …, ξ_{g-1}]`: the directions `(1, ξ_0, …, ξ_{g-1})` are
polynomial variables. Over `A′` the line through a point in direction `ξ` is
the sheet `ℚ[ξ, v][s] → A′` with `s ↦ u_0` and `v_j ↦ u_{j+1} - ξ_j u_0`: the
coordinate on the line is `u_0`, and `ξ`, `v` are constant along it. Moving by
`z` on this sheet moves `u_0` by `z` and `u_{j+1}` by `ξ_j z` (`moves_iff`).

The sheet is étale: up to the triangular change of variables
`u_{j+1} = v_j + ξ_j u_0`, it is the base change of the étale coordinates
`ℚ[u] → A` to the polynomial ring in `ξ` (`ψ_etale`). The bottom data are
pulled back along `ι : A → A′` (`Pull`), which gives `lineBottom`. Its
centres over a centre `q` of `U′` are the choices of a direction
`ξ ∈ \bar{ℚ}^g` (`centre`).
-/

namespace SectionConjecture.LogBound.MarkedCharts

noncomputable section

open OAI.NumberTheory.Transcendence
open PeriodBounds MarkedSystems
open MvPolynomial

/-! ### The triangular change of variables -/

namespace LineSheet

variable (g : ℕ)

/-- The triangular change of variables `ℚ[ξ, v][s] → ℚ[ξ, u]`: `ξ_j ↦ ξ_j`,
`v_j ↦ u_{j+1} - ξ_j u_0` and `s ↦ u_0`. -/
def fwd : Polynomial (MvPolynomial (Fin g ⊕ Fin g) ℚ) →+* MvPolynomial (Fin g ⊕ Fin (g + 1)) ℚ :=
  Polynomial.eval₂RingHom (eval₂Hom (algebraMap ℚ _)
    (Sum.elim (fun j => X (.inl j)) fun j => X (.inr j.succ) - X (.inl j) * X (.inr 0)))
    (X (.inr 0))

/-- The inverse change of variables: `ξ_j ↦ ξ_j`, `u_0 ↦ s` and
`u_{j+1} ↦ v_j + ξ_j s`. -/
def bwd : MvPolynomial (Fin g ⊕ Fin (g + 1)) ℚ →+* Polynomial (MvPolynomial (Fin g ⊕ Fin g) ℚ) :=
  eval₂Hom (Polynomial.C.comp (algebraMap ℚ _))
    (Sum.elim (fun j => Polynomial.C (X (.inl j)))
      (Fin.cases Polynomial.X fun j =>
        Polynomial.C (X (.inr j)) + Polynomial.C (X (.inl j)) * Polynomial.X))

/-- `bwd` is a right inverse of `fwd`. -/
theorem fwd_comp_bwd : (fwd g).comp (bwd g) = RingHom.id _ := by
  refine MvPolynomial.ringHom_ext (fun r => ?_) (fun i => ?_)
  · exact RingHom.congr_fun (RingHom.ext_rat (((fwd g).comp (bwd g)).comp C)
      ((RingHom.id _).comp C)) r
  · rcases i with j | i
    · simp [fwd, bwd]
    · cases i using Fin.cases <;> simp [fwd, bwd]

/-- `bwd` is a left inverse of `fwd`. -/
theorem bwd_comp_fwd : (bwd g).comp (fwd g) = RingHom.id _ := by
  refine Polynomial.ringHom_ext' (MvPolynomial.ringHom_ext (fun r => ?_) (fun i => ?_)) ?_
  · exact RingHom.congr_fun (RingHom.ext_rat ((((bwd g).comp (fwd g)).comp Polynomial.C).comp C)
      (((RingHom.id _).comp Polynomial.C).comp C)) r
  · rcases i with j | j <;> simp [fwd, bwd]
  · simp [fwd, bwd]

/-- The triangular change of variables is an isomorphism, hence étale. -/
theorem fwd_etale : (fwd g).Etale :=
  RingHom.Etale.of_bijective <| Function.bijective_iff_has_inverse.2
    ⟨bwd g, fun x => RingHom.congr_fun (bwd_comp_fwd g) x,
      fun y => RingHom.congr_fun (fwd_comp_bwd g) y⟩

end LineSheet

namespace Coords

variable {S : Bottom} (U : Coords S)

/-! ### The base and the sheet -/

/-- The base `A′ = A[ξ_0, …, ξ_{g-1}]` of the universal line chart: the
variable `X j` is the direction `ξ_j`. -/
abbrev lineBase := MvPolynomial (Fin U.g) S.A

/-- The chart of `U′` inside the base of the line chart. -/
def ι : S.A →+* U.lineBase := C

/-- The chart of `U′` embeds in the base of the line chart. -/
theorem ι_injective : Function.Injective U.ι := C_injective _ _

/-- The coefficient ring of the line: `inl j` is the direction `ξ_j`, and
`inr j` is `v_j = u_{j+1} - ξ_j u_0`. -/
abbrev lineRing := MvPolynomial (Fin U.g ⊕ Fin U.g) ℚ

/-- The structure map of the line chart: the line coordinate goes to `u_0`,
the coefficients to `ξ_j` and `u_{j+1} - ξ_j u_0`. -/
def ψ : Polynomial U.lineRing →+* U.lineBase :=
  Polynomial.eval₂RingHom (eval₂Hom (algebraMap ℚ _)
    (Sum.elim (fun j => X j) fun j => C (U.u j.succ) - X j * C (U.u 0))) (C (U.u 0))

/-- The coordinates `(ξ, u)` in the base of the line chart. -/
def coordMap : MvPolynomial (Fin U.g ⊕ Fin (U.g + 1)) ℚ →+* U.lineBase :=
  (MvPolynomial.map (aeval (R := ℚ) U.u).toRingHom).comp
    (sumRingEquiv ℚ (Fin U.g) (Fin (U.g + 1))).toRingHom

/-- The étale coordinates stay étale over the polynomial ring in the directions. -/
theorem map_aeval_etale :
    (MvPolynomial.map (σ := Fin U.g) (aeval (R := ℚ) U.u).toRingHom).Etale := by
  let _ : Algebra (MvPolynomial (Fin (U.g + 1)) ℚ) S.A := (aeval (R := ℚ) U.u).toRingHom.toAlgebra
  let _ := MvPolynomial.algebraMvPolynomial (σ := Fin U.g) (R := MvPolynomial (Fin (U.g + 1)) ℚ)
    (S := S.A)
  exact RingHom.Etale.isStableUnderBaseChange (MvPolynomial (Fin (U.g + 1)) ℚ) S.A
    (MvPolynomial (Fin U.g) (MvPolynomial (Fin (U.g + 1)) ℚ)) (MvPolynomial (Fin U.g) S.A) U.etale

/-- The coordinates `(ξ, u)` are étale coordinates on the base of the line chart. -/
theorem coordMap_etale : U.coordMap.Etale :=
  RingHom.Etale.stableUnderComposition _ _
    (RingHom.Etale.of_bijective (sumRingEquiv ℚ (Fin U.g) (Fin (U.g + 1))).bijective)
    U.map_aeval_etale

/-- The structure map of the line chart is the triangular change of
variables followed by the coordinates `(ξ, u)`. -/
theorem coordMap_comp_fwd : U.coordMap.comp (LineSheet.fwd U.g) = U.ψ := by
  refine Polynomial.ringHom_ext' (MvPolynomial.ringHom_ext (fun r => ?_) (fun i => ?_)) ?_
  · exact RingHom.congr_fun (RingHom.ext_rat (((U.coordMap.comp (LineSheet.fwd U.g)).comp
      Polynomial.C).comp C) ((U.ψ.comp Polynomial.C).comp C)) r
  · rcases i with j | j <;> simp [coordMap, LineSheet.fwd, ψ]
  · simp [coordMap, LineSheet.fwd, ψ]

/-- The structure map of the universal line chart is étale. -/
theorem ψ_etale : U.ψ.Etale := by
  rw [← U.coordMap_comp_fwd]
  exact RingHom.Etale.stableUnderComposition _ _ (LineSheet.fwd_etale U.g) U.coordMap_etale

/-- The universal line chart: the lines in the directions `(1, ξ)` in the
coordinates `u`, with line coordinate `u_0`. -/
def sheet : Sheet U.lineBase := ⟨U.lineRing, U.ψ, U.ψ_etale⟩

/-- The line coordinate of the universal line chart is `u_0`. -/
theorem sheet_s : U.sheet.s = C (U.u 0) :=
  Polynomial.eval₂_X _ _

/-- Moving by `z` on the universal line chart: the directions are fixed,
`u_0` moves by `z` and `u_{j+1}` by `ξ_j z`. -/
theorem moves_iff {B : Type} [CommRing B] (x y : U.lineBase →+* B) (z : B) :
    Sheet.Moves (some U.sheet) x y z ↔
      (∀ j, y (X j) = x (X j)) ∧ y (C (U.u 0)) = x (C (U.u 0)) + z ∧
        ∀ j, y (C (U.u j.succ)) = x (C (U.u j.succ)) + x (X j) * z := by
  change (∀ c, y (U.ψ (Polynomial.C c)) = x (U.ψ (Polynomial.C c))) ∧
    y U.sheet.s = x U.sheet.s + z ↔ _
  rw [sheet_s]
  constructor
  · rintro ⟨h, hs⟩
    have hξ (j : Fin U.g) : y (X j) = x (X j) := by simpa [ψ] using h (X (.inl j))
    refine ⟨hξ, hs, fun j => ?_⟩
    have hv := h (X (.inr j))
    simp only [ψ, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C, coe_eval₂Hom, eval₂_X,
      Sum.elim_inr, map_sub, map_mul, hξ, hs] at hv
    linear_combination hv
  · rintro ⟨hξ, hs, hu⟩
    refine ⟨fun c => ?_, hs⟩
    have key : y.comp (U.ψ.comp Polynomial.C) = x.comp (U.ψ.comp Polynomial.C) := by
      refine MvPolynomial.ringHom_ext (fun r => ?_) (fun i => ?_)
      · exact RingHom.congr_fun (RingHom.ext_rat ((y.comp (U.ψ.comp Polynomial.C)).comp C)
          ((x.comp (U.ψ.comp Polynomial.C)).comp C)) r
      · rcases i with j | j
        · simpa [ψ] using hξ j
        · simp only [RingHom.coe_comp, Function.comp_apply, ψ, Polynomial.coe_eval₂RingHom,
            Polynomial.eval₂_C, coe_eval₂Hom, eval₂_X, Sum.elim_inr, map_sub, map_mul, hξ, hs,
            hu]
          ring
    exact RingHom.congr_fun key c

/-! ### The bottom data of the line chart -/

/-- The base of the universal line chart is smooth over `ℚ`. -/
instance smooth_lineBase : Algebra.Smooth ℚ U.lineBase := by
  have : Algebra.Smooth S.A U.lineBase := {}
  exact Algebra.Smooth.comp ℚ S.A U.lineBase

/-- The bottom data of the universal line chart: the movement is the line
coordinate `u_0`, and the punctured lines, the vertex and the bottom level are
pulled back from `S`. -/
def lineBottom : Bottom where
  A := U.lineBase
  m := some U.sheet
  C := S.C.map U.ι
  c := U.ι S.c
  G₀ := S.G₀
  F₀ := Torsor.pull U.ι S.C S.F₀

/-! ### Centres -/

/-- The centre of the line chart over a centre `q` of `U′`, in the
direction `(1, ξ)`. -/
def centre (q : S.A →+* qbar) (ξ : Fin U.g → qbar) : U.lineBase →+* qbar :=
  eval₂Hom q ξ

/-- The centre of the line chart lies over the centre `q` of `U′`. -/
theorem centre_comp_ι (q : S.A →+* qbar) (ξ : Fin U.g → qbar) :
    (U.centre q ξ).comp U.ι = q :=
  eval₂Hom_comp_C q ξ

end Coords

end

end SectionConjecture.LogBound.MarkedCharts
