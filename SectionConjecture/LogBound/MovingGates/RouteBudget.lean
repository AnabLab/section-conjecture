import SectionConjecture.LogBound.MovingGates.FixedPrice

/-!
# Global slope of the markings on a fixed route

§23.4 (trchoice 34–55), addendum Proposition 44. Count the base values,
the distances to the punctures at each centre, the frame and ramification
terms and the arcs. The label set of a realization does not occur in the bound.
-/

namespace SectionConjecture.LogBound.MovingGates

noncomputable section

open OAI.NumberTheory.Transcendence
open PeriodBounds MarkedSystems HodgeBounds PuiseuxBounds VolumeComparison Puiseux Arith Real
open CompositeHeights (arcSlope arcCost arcSlope_nonneg light_arcSlope budget_base)
open MarkedCharts

variable {S : Bottom} {L J : Type} {M : MarkedChart S} {r : Route S L}

/-- Height bound before taking the constant for the chosen chart. -/
def routeCost (r : Route S L) (T : Finset S.A) (M : MarkedChart S) : ℝ :=
  1 + ∑ y ∈ T, height (M.q y) +
    ∑ i, ∑ d ∈ S.C.holes, height (M.q (r.centre i - d)) +
    log (Nat.card M.G) + (1 + log M.e) + arcCost r.arc

/-- Global height bound for the local formula used by both `lit_route` and
`FullRows.stored_seed_uniform`. -/
theorem route_budget {K : ℝ} {T : Finset S.A} {w : Ink J} (hK : 1 ≤ K)
    (hs : ∀ v, w.s v = K * (start T M.q v + ∑ i, chord S.C (r.centre i) M.q v +
      fee v ((Nat.card M.G : qbar)⁻¹) + wild v.base M.e + arcSlope r.arc v)) :
    Emb.Budget w.s.val (K * routeCost r T M) := by
  have hb : Emb.Budget (start T M.q) (1 + ∑ y ∈ T, height (M.q y)) :=
    (Emb.budget_arch zero_le_one).add (.sum fun _ _ => budget_toll _)
  have hc (i) : Emb.Budget (chord S.C (r.centre i) M.q)
      (∑ d ∈ S.C.holes, height (M.q (r.centre i - d))) := by
    unfold chord
    refine .sum fun d _ => ?_
    simpa only [height_inv, map_sub] using budget_toll (M.q (r.centre i) - M.q d)⁻¹
  have hf := budget_levy (Nat.card_pos (α := M.G))
  have hw := budget_base (fun v => wild v M.e) (fun _ => wild_nonneg ..)
    (LocalEstimates.Facet.hasSum_wild M.e)
  have ha : Emb.Budget (arcSlope r.arc) (arcCost r.arc) :=
    ⟨light_arcSlope _, arcSlope_nonneg _, le_rfl⟩
  rw [show w.s.val = _ from funext hs]
  exact ((((hb.add (.sum fun i _ => hc i)).add hf).add hw).add ha).mul (zero_le_one.trans hK)

/-- A slope bound for every marking of a route before the displacement is
substituted. Additional slope for the displacement can be added separately. -/
theorem lit_route_budget [DecidableEq S.A] (U : Coords S) (r : Route S L) :
    ∃ (K : ℝ) (T : Finset S.A), 1 ≤ K ∧ ∀ M : MarkedChart S, r.Fit M →
      ∃ w : Ink U.Var, Emb.Budget w.s.val (K * routeCost r T M) ∧
        (∀ v j, w.h v j = w.s v) ∧ ∀ γ : r.Markings M U, Lit w r γ := by
  obtain ⟨K, T, hK, hf⟩ := lit_route U r
  refine ⟨K, T, hK, fun M hM => ?_⟩
  obtain ⟨w, hw, hh, h⟩ := hf M hM
  exact ⟨w, route_budget hK hw, hh, h⟩

open TateSeeds FullRows

/-- The same estimate for the seed term. Its offset and the additive part
of its pole order can depend on the finite family of markings, but are fixed
before the mode count, field, label space and permutations. -/
theorem stored_seed_fixed [DecidableEq S.A] (U : Coords S) (r : Route S Unit) :
    ∃ (K : ℝ) (T : Finset S.A), 1 ≤ K ∧ ∀ M : MarkedChart S, r.Fit M →
      ∀ {ι : Type} [Finite ι] (γ : ι → r.Markings M U) (C₁ : ℕ),
        ∃ (hγ : ∀ t i y, (γ t i).1 y ∈ (fibre U).Rooted) (C : ℝ) (m₀ : ℕ),
          ∀ (D : ℕ) {K' : Type} [Field K'] [NumberField K'] (φ : K' →+* qbar),
            (∀ t i y j, ((γ t i).1 y).coeff j ∈ Set.range φ) →
            ∃ a : GrowthBudget K' (fun _ : Unit => M.e), a.offset = C ∧
              a.slope () ≤ K * routeCost r T M ∧
              a.m = pin (fun _ => M.e) () (2 * (30 * r.n * ((C₁ + 1) * D)) + m₀) ∧
              ∀ {L : Type} [Fintype L] [DecidableEq L] (ρ : M.G → Equiv.Perm L)
                (shear : ι → Fin (r.n + 1) → Equiv.Perm L) (t : ι),
                Stored φ a (seedGate ρ D (C₁ * D) (r.withShear (shear t)) (γ t) (hγ t)) := by
  obtain ⟨K, T, hK, hf⟩ := stored_seed_uniform U r
  refine ⟨K, T, hK, fun M hM {ι} _ γ C₁ => ?_⟩
  obtain ⟨w, hw, _, H⟩ := hf M hM
  obtain ⟨hγ, f, h⟩ := H γ C₁
  obtain ⟨b, nn, sm, top⟩ := f.2.envelope
  refine ⟨hγ, ∑' p, b p, f.1, fun D {K'} _ _ φ hφ => ?_⟩
  let m := 2 * (30 * r.n * ((C₁ + 1) * D)) + f.1
  refine ⟨paid (mint w φ b nn sm) (fun _ => M.e) () m, paid_offset ..,
    (paid_slope w φ b nn sm _ () m ()).trans (route_budget hK hw).cost, rfl, ?_⟩
  exact fun ρ shear => h ρ shear D φ hφ b nn sm top

end
end SectionConjecture.LogBound.MovingGates
