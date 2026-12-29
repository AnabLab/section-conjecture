import SectionConjecture.LogBound.SeedEstimates.OpeningDesk

/-!
# Read the measured opening at an occupied grade

Trmark 194–211 and 299–318. Recorded frames at a common transport
give the raw incidence. The two changes on the original joint point
give its normalized value. The underlying arrow is the one used by
the hot incidence of the H diagram.
-/

set_option autoImplicit false
noncomputable section
namespace SectionConjecture.LogBound.TraceCharts

open OAI.NumberTheory.Transcendence Groups PeriodBounds MarkedSystems HodgeBounds PuiseuxBounds
open TorusCharts SAV AV Vertical MarkedCharts LevelTorsors AlgebraicGeometry
open OAI.AlgebraicGeometry.ZilberPink Grid Transport DigitWindows
open SeedEstimates.CircleSeed SeedEstimates.CircleSeed.GeometricTree

variable {k : Type} [Field k] [CharZero k] [IsAlgClosed k]
  {G : AbVar k} {n N : ℕ} {V : Universal G n}
  {U : ScalarOpen V.family} {K L : Type} [Field K] [Field L]
  [Algebra (MvPolynomial (Fin n) U.C.R) K] [Algebra K L]
  {B : Centre U N K L} {σ : k →+* ℂ} {O : OriginChart G}
  {s : V.family.Normalized O} {ι : Type} {z : ι → O.R}

namespace SeedLines

variable {S : Type} {J I H : S → Type} {D : ∀ t, B.Paths (J t) (I t) (H t)}
  {C : (Centre.Paths.jointPaths D).OnCover s z σ} (a : SeedLines C)
  (F : ∀ t, SeedFrames (a.line t).cage.W)
  [Fintype S] (levels : S → ℕ)
  (e₀ : ℕ+) (he₀ : ∀ i, Nat.card (GL (F i).I (ZMod (2 ^ levels i))) ∣ e₀.val)
variable [DecidableEq S] [∀ i, Fintype (J i)] [∀ i, DecidableEq (J i)]
  [Nontrivial (C.P.Cover B.ring)]

variable {a F levels e₀ he₀} {v₁ v₂ : Σ t, J t}
  {base : (EtSite (Sp (a.actualDesk F levels e₀ he₀ v₁ v₂).R₀)).pt}

omit [Fintype S] [∀ i, Fintype (J i)] in
/-- The same desk point supplies both frame comparisons after one
loop. The normalized matrix is evaluated at the original point. -/
theorem PairComparison.opening_at_grade
    (P : a.PairComparison F levels e₀ he₀ v₁ v₂ base)
    (L : Region) (l₁ : L.len ≤ levels v₁.1) (l₂ : L.len ≤ levels v₂.1)
    (ix : (F v₂.1).I ≃ (F v₁.1).I) (B₀ G₀ : GL (F v₁.1).I ℤ_[2])
    (law : ∀ γ, (reduceP L B₀).val.submatrix ix id * (reduce l₁ (P.ρ₁ γ)).val =
      (reduce l₂ (P.ρ₂ γ)).val * (reduceP L B₀).val.submatrix ix id)
    (s₀ : Sol base.rv (a.actualDesk F levels e₀ he₀ v₁ v₂).Alg)
    (γ : EtPath base base)
    (g₁ : GL (F v₁.1).I (ZMod (2 ^ levels v₁.1))) (g₂ : GL (F v₂.1).I (ZMod (2 ^ levels v₂.1)))
    (arm : GL (F v₁.1).I ℤ_[2]) (opened : GL (F v₁.1).I (Word L))
    (hot seed₀ T₁ T₂ : GL (F v₁.1).I (Word L)) (v : OpeningFrames L (FI.of (F v₁.1).I))
    (code : GL (F v₁.1).I (Word L))
    (initial : reduceP L (B₀ * arm⁻¹) = opened)
    (arrow : v.arrow = reduceP L B₀) (seed : v.seed = reduceP L G₀)
    (eff₁ : v.hot = hot * T₁⁻¹)
    (eff₂ : v.seed = seed₀ * T₂⁻¹)
    (t₁ : reduce l₁ (P.cmp₁ (γ.trSol s₀)) = T₁)
    (t₂ : (reduce l₂ (P.cmp₂ (γ.trSol s₀))).val = T₂.val.submatrix ix ix)
    (d₁ : reduce l₁ g₁ = hot)
    (d₂ : (reduce l₂ g₂).val = seed₀.val.submatrix ix ix)
    (norm : frameChange l₁ l₂ g₁ g₂
      ((P.arrow l₁ l₂ ((reduceP L B₀).val.submatrix ix id) law).matrix s₀) =
      code.val.submatrix ix id) :
    let ticket : OpeningFrames L (FI.of (F v₁.1).I) := ⟨hot, seed₀, T₂⁻¹ * reduceP L B₀ * T₁⟩
    let x : OpeningReading L (FI.of (F v₁.1).I) := ⟨arm, opened, ticket, T₂, T₁⟩
    (P.arrow l₁ l₂ ((reduceP L B₀).val.submatrix ix id) law).matrix s₀ =
      ticket.arrow.val.submatrix ix id ∧ x.AtGrade v code B₀ G₀ := by
  intro ticket x
  have raw := ((P.arrow l₁ l₂ ((reduceP L B₀).val.submatrix ix id) law).horizontal γ s₀).symm.trans
    (opening_of_comparisons l₁ l₂ ix (reduceP L B₀) T₁ T₂ _ _ t₁ t₂)
  refine ⟨raw, initial, ?_, seed, ?_, eff₂, eff₁, ?_⟩
  · change v.arrow = opened * reduceP L arm
    rw [arrow, ← initial, ← map_mul, inv_mul_cancel_right]
  · change T₂ * (T₂⁻¹ * reduceP L B₀ * T₁) = v.arrow * T₁
    rw [arrow, ← mul_assoc, ← mul_assoc, mul_inv_cancel, one_mul]
  · rw [raw] at norm
    exact opening_of_normalization l₁ l₂ ix _ _ _ _ _ _ d₁ d₂ norm

end SeedLines
end SectionConjecture.LogBound.TraceCharts
