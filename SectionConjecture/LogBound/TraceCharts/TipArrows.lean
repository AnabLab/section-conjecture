import SectionConjecture.LogBound.TraceCharts.TipFrames
import SectionConjecture.LogBound.TraceCharts.IntertwinedArrows

/-!
# Central arrows between two ordinary vertices

(P1) of the H certificate (#2120). On the actual desk of two vertices that are both ordinary
(their centres are off the holes), section-worker-3's tip comparisons (`TipFrames`) are the two
frame comparisons of `PairComparison`. A matrix over `ℤ_[2]` that intertwines the integral
transports of the two systems along the routes of every desk loop then gives a central arrow
(`PairComparison.arrowOfIntegral`).

* `SeedLines.PairComparison.ofTips`: the two tip comparisons at a complex point `u` of the desk
  base, over marks `s₁`, `s₂` of the two cages.
* `SeedLines.PairComparison.arrowOfTips`: the central arrow of an integral intertwiner, read
  modulo `2 ^ K`. The intertwining is the input: for a cleared arrow of the plan it is
  `Arrow.cleared_route` (#5199) once the routes of the desk loops in the two cages are
  identified.
-/

set_option autoImplicit false

noncomputable section

namespace SectionConjecture.LogBound.TraceCharts

open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems HodgeBounds PuiseuxBounds
open TorusCharts SAV AV Vertical MarkedCharts LevelTorsors AlgebraicGeometry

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
  [Nontrivial (C.P.Cover B.ring)]
variable {v₁ v₂ : Σ t, J t}
  (hc : (a.line v₁.1).M.centre v₁.2 ∉ (a.line v₁.1).M.line.holes)
  (hc₂ : (a.line v₂.1).M.centre v₂.2 ∉ (a.line v₂.1).M.line.holes)
  {u : (a.actualDesk F levels e₀ he₀ v₁ v₂).R₀ →+* ℂ}
  {s₁ : (a.line v₁.1).cage.W.Mark} {s₂ : (a.line v₂.1).cage.W.Mark}
  (hs₁ : u.comp ((a.actualDesk F levels e₀ he₀ v₁ v₂).tipBase hc) =
    ((a.line v₁.1).cage.W.loc s₁).toRingHom)
  (hs₂ : u.comp ((a.actualDesk F levels e₀ he₀ v₁ v₂).tipBase₂ hc₂) =
    ((a.line v₂.1).cage.W.loc s₂).toRingHom)

/-- **The tip comparisons of two ordinary vertices** on their actual desk, at the complex
point `u` of the desk base over the marks `s₁` and `s₂`. -/
def PairComparison.ofTips :
    a.PairComparison F levels e₀ he₀ v₁ v₂ (EtalePathAction.seat u) where
  cmp₁ := ((a.actualDesk F levels e₀ he₀ v₁ v₂).tipComparison hc hs₁).cmp
  cmp₂ := ((a.actualDesk F levels e₀ he₀ v₁ v₂).tipComparison₂ hc₂ hs₂).cmp
  ρ₁ := (a.actualDesk F levels e₀ he₀ v₁ v₂).tipMonodromy hc hs₁
  ρ₂ := (a.actualDesk F levels e₀ he₀ v₁ v₂).tipMonodromy₂ hc₂ hs₂
  equivariant₁ := (a.actualDesk F levels e₀ he₀ v₁ v₂).tipComparison_deck hc hs₁
  equivariant₂ := (a.actualDesk F levels e₀ he₀ v₁ v₂).tipComparison₂_deck hc₂ hs₂
  transport₁ := ((a.actualDesk F levels e₀ he₀ v₁ v₂).tipComparison hc hs₁).transport
  transport₂ := ((a.actualDesk F levels e₀ he₀ v₁ v₂).tipComparison₂ hc₂ hs₂).transport

/-- **The central arrow of an integral intertwiner between two ordinary vertices.** `C` maps
the integral frame of `v₁` to that of `v₂` and intertwines their integral transports along the
routes in the two cages of every loop of the desk. Read at precision `K`. -/
def PairComparison.arrowOfTips {K : ℕ} (le₁ : K ≤ levels v₁.1) (le₂ : K ≤ levels v₂.1)
    (M : Matrix (F v₂.1).I (F v₁.1).I ℤ_[2])
    (hM : ∀ γ, M * ((F v₁.1).integral.trZ s₁ s₁ (SeedEstimates.RootedSweep.deskRoute
        ((a.actualDesk F levels e₀ he₀ v₁ v₂).tipBase hc) hs₁ hs₁ γ)).val =
      ((F v₂.1).integral.trZ s₂ s₂ (SeedEstimates.RootedSweep.deskRoute
        ((a.actualDesk F levels e₀ he₀ v₁ v₂).tipBase₂ hc₂) hs₂ hs₂ γ)).val * M) :
    a.CentralArrow F levels e₀ he₀ v₁ v₂ :=
  (PairComparison.ofTips hc hc₂ hs₁ hs₂).arrowOfIntegral le₁ le₂ _ _ (fun _ => rfl)
    (fun _ => rfl) M hM

end SeedLines
end SectionConjecture.LogBound.TraceCharts
