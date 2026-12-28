import SectionConjecture.LogBound.SeedEstimates.GradeBins
import SectionConjecture.LogBound.SeedEstimates.OnWindow
import SectionConjecture.LogBound.SeedEstimates.PlanHits

/-!
# Diagonal comparisons at all the occupied returns

Trcal 114–189. Fix the window before the branch, marking and roster.
Only the marked endpoints of occupied returns must lie in it. In
particular a length-zero occurrence may use its own return.
-/

set_option autoImplicit false
noncomputable section
namespace SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree.Ordinary.Requests

open OAI.AlgebraicGeometry.ZilberPink Availability FlagGeneration GeometricDetection
open OAI.NumberTheory.Transcendence Groups PeriodBounds MarkedSystems FormalFlags
open Transport Period HodgeBounds HodgeBounds.FourierGates ArchSlice Seating
open scoped LaurentSeries Grid Alphabet

universe z v

variable {K : IntermediateField ℚ ℂ} {P : Desk K → Prop} {d E : Subtype P}
    [Tangent.Current] {N : Generators d} {B : Tests N}

/-- Use the original fee bound for all returns. No agreement of their
embeddings, origins or marked endpoints is required. -/
theorem occupied_home {i : FI} {Y : EmbeddingReturn E.1 → PointComparison i}
    {F : ∀ (T : Type) [Field T], (E.1.A →+* T) → ModuleFlag T⸨X⸩ i}
    (p : GeometricTree.Plan (GeometricTree.Plan.evaluations E.1) i Y F)
    (h : ∀ s ∈ p.inputs, admissible d B.selection E s)
    {M : ℕ} (wide : ∀ a, (at_code.{z,v} (B := B) p h a).2.fee < M)
    (W : Set E.1.Mark) (hW : IsCompact W) :
    let req := requests.{z,v} (B := B) p h
    let ass := fun a => at_code.{z,v} (B := B) p h a
    ∃ T : ℝ, ∀ ℓ : PrescribedBranch ℂ, T < ℓ.S true → T ≤ ℓ.S false →
      ∀ {R : p.tree.Code → ℕ → Type} {m : ℕ} (q : Seating.Plan R m)
        (ret : ∀ a (r : Region), R a r.len → EmbeddingReturn E.1),
      (∀ a (l : Bin R a), Occupied q a l → (ret a l.r l.g).y ∈ W) →
      ∀ a (l : Bin R a), Occupied q a l →
        let w := ret a l.r l.g
        let x := (ass a).1.direct ℓ (atLanding w)
        ((ass a).2.atArcs ((req a).arcsAt ℓ w)).Home ℓ x x ∧
          ∀ θ, (x θ).Regular ∧ (x θ).B.L < M := by
  intro req ass
  choose t test using fun a => (ass a).2.on_window W hW
  obtain ⟨T, hT⟩ := (Set.finite_range t).bddAbove
  refine ⟨T, ?_⟩
  intro ℓ hs hd R m q ret inside a l occ w x
  have le : t a ≤ T := hT ⟨a, rfl⟩
  have home := test a ℓ (le.trans_lt hs) (le.trans hd) w (inside a l occ)
  have width := ((ass a).2.bright_at ((req a).arcsAt ℓ w)).1.width.trans_lt (wide a)
  exact ⟨home, fun θ => ⟨home.regular θ, (home.diagonal_angles width).2.1 θ⟩⟩

end SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree.Ordinary.Requests
