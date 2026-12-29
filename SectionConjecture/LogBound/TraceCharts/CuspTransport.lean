import SectionConjecture.LogBound.TraceCharts.TipFrames
import SectionConjecture.LogBound.TraceCharts.SeedLists

/-!
# Recover the transported cusp marking over the original base

Trmark 194–211, 299–318. The comparison is directed from the
transported point to the fixed opening. Its inverse acts on the
original sheet before the normalization of the ticket.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.TraceCharts

open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems HodgeBounds PuiseuxBounds
open TorusCharts SAV AV Vertical MarkedCharts LevelTorsors AlgebraicGeometry
open VolumeComparison Puiseux MovingGates
open scoped Classical

variable {k : Type} [Field k] [CharZero k] [IsAlgClosed k]
  {G : AbVar k} {n N : ℕ} {V : Universal G n}
  {U : ScalarOpen V.family} {K L : Type} [Field K] [Field L]
  [Algebra (MvPolynomial (Fin n) U.C.R) K] [Algebra K L]
  {B : Centre U N K L} {σ : k →+* ℂ} {O : OriginChart G}
  {s : V.family.Normalized O} {ι : Type} {z : ι → O.R}

namespace SeedLines

variable {S : Type} {J I H : S → Type} {D : ∀ t, B.Paths (J t) (I t) (H t)}
  {C : (Centre.Paths.jointPaths D).OnCover s z σ} {a : SeedLines C}
  {F : ∀ t, SeedFrames (a.line t).cage.W}
  [Fintype S] {levels : S → ℕ}
  {e₀ : ℕ+} {he₀ : ∀ i, Nat.card (GL (F i).I (ZMod (2 ^ levels i))) ∣ e₀.val}
variable [DecidableEq S] [∀ i, Fintype (J i)] [∀ i, DecidableEq (J i)]

variable (v : Σ t, J t) {b : (AtOrder.room a F levels e₀ he₀ v).D →+* ℂ}
  (e s' : Sol b (AtOrder.room a F levels e₀ he₀ v).E)

omit [Fintype S] [DecidableEq S] [∀ i, Fintype (J i)] [∀ i, DecidableEq (J i)] in
/-- Return to the transported point using the inverse comparison. -/
theorem cuspIndex_restore :
    e.comp (a.roomDeck F levels e₀ he₀ v (cuspIndex v e s')⁻¹) = s' := by
  have self : cuspIndex v e e = 1 := by
    have h := cuspIndex_comp v e e (cuspIndex v e e)
    rw [cuspIndex_spec, mul_inv_cancel] at h
    exact h
  have h := cuspIndex_comp v e e (cuspIndex v s' e)
  rw [cuspIndex_spec, self, one_mul] at h
  rw [h, inv_inv, cuspIndex_spec]


set_option maxHeartbeats 400000 in
omit [Fintype S] [DecidableEq S] [∀ i, Fintype (J i)] [∀ i, DecidableEq (J i)] in
/-- The same sheet over the same algebraic point, after transport.
The full frame transformation is determined before any reduction. -/
theorem cusp_sheet_transport {b₀ : ℕ} (h₀ : 1 ≤ b₀) (hb : b₀ ≤ levels v.1)
    (χ : C.P.Cover B.ring →+* qbar) (δ : Sol χ (AtOrder.sheet a F levels e₀ he₀ v))
    (σ₀ : qbar →+* ℂ) (he : ∀ z, σ₀ (δ ((a.line v.1).seedRes (he₀ v.1) v.2 z)) = e z) :
    ∃ y : Sol χ (AtOrder.sheet a F levels e₀ he₀ v),
      (∀ z, σ₀ (y ((a.line v.1).seedRes (he₀ v.1) v.2 z)) = s' z) ∧
      ((a.line v.1).seedSampledVertex (he₀ v.1) v.2 h₀ hb χ y).1 =
        ((a.line v.1).seedLevel (F v.1) (levels v.1)).push (cuspIndex v e s')⁻¹
          ((a.line v.1).seedSampledVertex (he₀ v.1) v.2 h₀ hb χ δ).1 := by
  let g := (cuspIndex v e s')⁻¹
  let φ := a.roomDeck F levels e₀ he₀ v g
  obtain ⟨η, hφ, ht⟩ := roomDeck_spec (a := a) (F := F) (levels := levels) (e₀ := e₀)
    (he₀ := he₀) v g
  refine ((a.line v.1).seedSampledVertex_deck (he₀ v.1) v.2 h₀ hb χ δ g φ η hφ ht).imp ?_
  intro y hy
  refine ⟨fun z => (congrArg σ₀ (hy.1 z)).trans ((he (φ z)).trans ?_), hy.2⟩
  exact DFunLike.congr_fun (cuspIndex_restore v e s') z

end SeedLines
end SectionConjecture.LogBound.TraceCharts
