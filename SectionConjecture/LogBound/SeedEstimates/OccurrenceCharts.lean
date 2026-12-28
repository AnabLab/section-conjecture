import SectionConjecture.LogBound.SeedEstimates.VertexPlays

/-!
# Put the charts of the actual fuel occurrences on one plan

For #2721 and #3672, trperiod 1148–1155. All formal charts are chosen
before the window. Once the window is specified, take the same radius
for the two children of a sum. The labels remain occurrence addresses,
so repeated inputs need not be read with the same horizontal curve.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree

open OAI.AlgebraicGeometry.ZilberPink Availability FlagGeneration
open OAI.NumberTheory.Transcendence Groups Matrix PeriodBounds MarkedSystems FormalFlags
open FlagInterpolation (push std)
open scoped LaurentSeries

variable {R P : Type} [CommRing R] [Tangent.Current] {φ : P → R →+* ℂ}
    {m : FI} {B : P → PointComparison m}
    {F : ∀ (K : Type) [Field K], (R →+* K) → ModuleFlag K⸨X⸩ m}

/-- Realize a specified Betti reading at a single input. The formal
numbering and Taylor matrix precede the window and its radius. -/
def Input.Presents (s : Input R P) (φ : P → R →+* ℂ) (windows : Set P → Prop)
    (H : P → ℂ → ModuleFlag ℂ s.n) : Prop :=
  ∃ l : s.Chart, ∀ W, windows W →
    ∃ (U : P → ℂ → Matrix s.n s.n ℂ) (ρ : ℝ), 0 < ρ ∧ l.Bounds φ U W ∧
      ∀ p ∈ W, ∀ z : ℂ, z ≠ 0 → ‖z‖ < ρ →
        push ((s.shot p).P.val * U p z) (std l.deg) = H p z

/-- Choose one chart per occurrence and one common punctured disc.
Postcomposing by images or taking inverse images does not change the
addresses or the active readings of the input occurrences. -/
theorem Plan.charts_of_occurrences (d : Plan φ m B F) (windows : Set P → Prop)
    (H : ∀ r : d.tree.Code, P → ℂ → ModuleFlag ℂ (d.tree.input r).2.n)
    (h : ∀ r, (d.tree.input r).2.Presents φ windows (H r)) :
    ∃ l : d.Charts, ∀ W, windows W →
      ∃ (u : d.Curves) (ρ : ℝ), 0 < ρ ∧ d.covered l u W ∧
        ∀ (r : d.tree.Code) (p : P), p ∈ W → ∀ z : ℂ, z ≠ 0 → ‖z‖ < ρ →
          d.fuelRead l u r p z = ⟨(d.tree.input r).2.n, H r p z⟩ := by
  induction d with
  | fuel s =>
    obtain ⟨l, hl⟩ := h ()
    refine ⟨l, fun W hw => ?_⟩
    obtain ⟨U, ρ, pos, hb, read⟩ := hl W hw
    refine ⟨U, ρ, pos, hb, ?_⟩
    intro r p hp z hz hr
    cases r
    exact congrArg (fun V : ModuleFlag ℂ s.n => (⟨s.n, V⟩ : Σ k : FI, ModuleFlag ℂ k))
      (read p hp z hz hr)
  | plus a b ha hb =>
    obtain ⟨l, hl⟩ := ha (fun r => H (.inl r)) (fun r => h (.inl r))
    obtain ⟨r, hr⟩ := hb (fun r => H (.inr r)) (fun r => h (.inr r))
    refine ⟨(l, r), fun W hw => ?_⟩
    obtain ⟨u, ρ, hp, hu, left⟩ := hl W hw
    obtain ⟨v, σ, hq, hv, right⟩ := hr W hw
    refine ⟨(u, v), min ρ σ, lt_min hp hq, ⟨hu, hv⟩, ?_⟩
    rintro (i | i) p hy z hz hsmall
    · exact left i p hy z hz (lt_min_iff.mp hsmall).1
    · exact right i p hy z hz (lt_min_iff.mp hsmall).2
  | map _ _ _ _ ih | comap _ _ _ _ ih => exact ih H h

end SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree
