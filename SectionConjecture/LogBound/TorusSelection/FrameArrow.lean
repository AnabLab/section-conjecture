import SectionConjecture.LogBound.TorusSelection.FrameOrigin

/-! # Reading an intertwiner on a framed pair

Trmark 188–211. The same desk path reads both endpoint comparisons.
The two requirements on the docks can be discharged before specializing
the intertwiner to a plan edge.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.TraceCharts

open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems HodgeBounds PuiseuxBounds
open TorusCharts SAV AV Vertical MarkedCharts LevelTorsors AlgebraicGeometry
open OAI.NumberTheory.Transcendence.OverPoint EtalePathAction

noncomputable section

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
  [DecidableEq S] [∀ i, Fintype (J i)] [∀ i, DecidableEq (J i)]
  [Nontrivial (C.P.Cover B.ring)]

local notation "spread" => AtSpread.jointSpread a F levels e₀ he₀

open OAI.AlgebraicGeometry.ZilberPink Transport
local instance : Digit := ⟨2, Nat.prime_two⟩

namespace FrameOrigin

variable (p : a.FrameOrigin F levels e₀ he₀)
    {v₁ v₂ : Σ t, J t}
    (hc : (a.line v₁.1).M.centre v₁.2 ∉ (a.line v₁.1).M.line.holes)
    (hc₂ : (a.line v₂.1).M.centre v₂.2 ∉ (a.line v₂.1).M.line.holes)

local notation "desk₀" => a.referenceSeat F levels e₀ he₀ p.origin
  (v₁ := v₁) (v₂ := v₂) hc hc₂

private theorem replace_value {α : SpreadIncidence (spread)}
    {x y : α.inc.Value}
    (e : x = y) (h : ReadsAtMark a F levels e₀ he₀ p.origin p.vertex α x) :
    ReadsAtMark a F levels e₀ he₀ p.origin p.vertex α y :=
  e ▸ h

set_option maxHeartbeats 400000 in
/-- An integral intertwiner reads its own reduction if the prescribed
changes at the two vertices are transports from the common mark. -/
theorem intertwiner
    {D₀ : Hall} {X₁ : ArithmeticSystem 2 D₀ (F v₁.1).I} {X₂ : ArithmeticSystem 2 D₀ (F v₂.1).I}
    (h₁ : X₁.Integral) (h₂ : X₂.Integral)
    (f₁ : Pass (a.line v₁.1).cage.W D₀) (f₂ : Pass (a.line v₂.1).cage.W D₀)
    (hX₁ : (F v₁.1).system = X₁.pull f₁) (hX₂ : (F v₂.1).system = X₂.pull f₂)
    (common : ((a.actualDesk F levels e₀ he₀ v₁ v₂).tipBase hc).comp f₁.ψ =
      ((a.actualDesk F levels e₀ he₀ v₁ v₂).tipBase₂ hc₂).comp f₂.ψ)
    {K : ℕ} (le₁ : K ≤ levels v₁.1) (le₂ : K ≤ levels v₂.1)
    (M : Matrix (F v₂.1).I (F v₁.1).I ℤ)
    (hC : ∀ s t r, M.map (Int.castRingHom ℤ_[2]) * (h₁.trZ s t r).val =
      (h₂.trZ s t r).val * M.map (Int.castRingHom ℤ_[2]))
    {m₀ : D₀.Mark} (e₁ : D₀.loc m₀ = D₀.loc (f₁.lift (desk₀).s₁))
    (e₂ : D₀.loc m₀ = D₀.loc (f₂.lift (desk₀).s₂))
    (left : p.dock v₁ = h₁.trZ m₀ _ (D₀.dock e₁))
    (right : p.dock v₂ = h₂.trZ m₀ _ (D₀.dock e₂)) :
    ReadsAtMark a F levels e₀ he₀ p.origin p.vertex
      (SpreadIncidence.ofCentralArrow a F levels e₀ he₀
        (PairComparison.arrowOfHall hc hc₂ (desk₀).hs₁ (desk₀).hs₂
          h₁ h₂ f₁ f₂ hX₁ hX₂ common le₁ le₂ (M.map (Int.castRingHom ℤ_[2])) hC))
      (M.map (Int.castRingHom (ZMod (2 ^ K)))) := by
  refine p.replace_value (map_toZModPow_intCast M K) ?_
  intro t ht
  refine arrowOfHall_at_mark (v₁ := v₁) (v₂ := v₂) (u := (desk₀).u)
    hc hc₂ t rfl (desk₀).hs₁ (desk₀).hs₂ h₁ h₂ f₁ f₂ hX₁ hX₂ common le₁ le₂ (M.map (Int.castRingHom ℤ_[2])) hC
    e₁ e₂ ?_ ?_
  · rw [ht, ← left]
    exact p.framed v₁ hc
  · rw [ht, ← right]
    exact p.framed v₂ hc₂

end FrameOrigin
end SeedLines
end
end SectionConjecture.LogBound.TraceCharts
