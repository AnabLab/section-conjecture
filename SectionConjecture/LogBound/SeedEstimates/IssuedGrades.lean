import SectionConjecture.LogBound.SeedEstimates.WindowGrade

/-!
# One choice of bounds for every issued detector grade

Choose the weight cutoff and the two depth thresholds from the finite
family of windows before choosing the branch, the issued returns, or the
angles. The same estimates apply to every occurrence of a detector.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.SeedEstimates.M5

open OAI.AlgebraicGeometry.ZilberPink Availability FlagGeneration GeometricDetection
open OAI.NumberTheory.Transcendence Groups PeriodBounds MarkedSystems
open Period HodgeBounds.DiagramBounds HodgeBounds.FourierGates CircleSeed.GeometricTree.Detector
open scoped Classical

variable [Tangent.Current] {B : Type} [Finite B] {n : B → FI}
    {X : B → SystemData} {Y : ∀ b, HodgeEstimate (n b)} {H : B → Hall}
    {w : ∀ b, DetectorData (X b) (Y b)} {f : ∀ b, Pass (H b) (X b).X.H}

/-- The thresholds apply simultaneously to all issued grades, including
unselected grades. Neither the family nor the sets of returns need be inhabited. -/
theorem issued_fits (a : ∀ b, (Y b).ι) (c : ∀ b, (H b).A)
    {d : B → ℕ} (h : ∀ b, (Y b).Good (d b))
    (unit : ∀ b, IsUnit ((f b).ψ (denominator (w b))))
    (W : ∀ b, Set (H b).Mark) (hW : ∀ b, IsCompact (W b))
    (hS : ∀ b, ∀ x ∈ W b, ((w b).j.comp (f b)).lift x ∈ (Y b).S) :
    ∃ (N₀ : ℕ) (S₀ : ℝ), ∀ N ≥ N₀, ∀ ℓ : PrescribedBranch ℂ,
      S₀ < ℓ.S true → S₀ ≤ ℓ.S false → ∀ (R : B → ℕ → Type)
        (p : ∀ b (K : Region), R b K.len → EmbeddingReturn (H b)),
        (∀ b K q, (p b K q).y ∈ W b) → ∀ arg : Spin → ℝ,
          let g := fun b K q => grade (w b) (f b) (a b) (c b) ℓ (p b K q)
          (∀ b K q, (g b K q).Fits N (ℓ.S true) arg) ∧
          ∀ θ b K q, let x := (g b K q).mark (swirl (ℓ.S true) θ) (arg θ)
                     x.Regular ∧ x.B.L < N := by
  choose u _ hu using fun b =>
    window_fits (w := w b) (f := f b) (a b) (c b) (h b) (unit b) (W b) (hW b) (hS b)
  obtain ⟨N₀, hn⟩ := (Set.finite_range fun b => d b + d b).bddAbove
  obtain ⟨S₀, hs⟩ := (Set.finite_range fun b => (Y b).K * u b).bddAbove
  refine ⟨N₀ + 1, S₀, ?_⟩
  intro N hN ℓ hl hr R p hp arg g
  have fits (b K q) : (g b K q).Fits N (ℓ.S true) arg := by
    have hsb : (Y b).K * u b ≤ S₀ := hs ⟨b, rfl⟩
    have hnb : d b + d b ≤ N₀ := hn ⟨b, rfl⟩
    exact hu b ℓ (hsb.trans_lt hl) (hsb.trans hr) (p b K q) (hp b K q)
      (hnb.trans_lt (Nat.lt_of_succ_le hN)) arg
  exact ⟨fits, fun θ b K q => (g b K q).regular (fits b K q) θ⟩

end SectionConjecture.LogBound.SeedEstimates.M5
