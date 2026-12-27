import OAI.AlgebraicGeometry.ZilberPink.Transport.Continuation.Interpolation

/-!
A jet-preserving change of the actual line in #2721, #3672, #2098.
The straight return is the one in Good.note, with τ including the turn.
The paid line is d(w) + w² H(w). Its radial restriction at u uses the
horizontal parameter u*s and the vertical parameter u*w.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.SeedEstimates.RootedSweep

open OAI.AlgebraicGeometry.ZilberPink Tangent Transport
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems Grid
open Transport.PeriodCalibration Transport.Transit Matrix
open scoped unitInterval Real

section Clearance

variable {E : IntermediateField ℚ ℂ} [FiniteDimensional ℚ E]
  {ι : Type} [Fintype ι]

/-- The chart after factoring off the vertical parameter must be good
at the *whole* compact set of face points. The bound M can be taken on
the closed cylinder for a fixed rational correction regular at w = 0. -/
theorem clearance (B : BoundaryPair E ι) (K : Set (ι → ℂ))
    (hc : IsCompact K) (hg : K ⊆ B.face.good) (M : ℝ) :
    ∃ r : ℝ, 0 < r ∧ ∀ b ∈ K, ∀ w z : ℂ, ‖w‖ ≤ r → ‖z‖ ≤ r →
      ∀ u : I, ∀ H : Option ι → ℂ, ‖H‖ ≤ M →
        splice b ((u : ℝ) * w) + (((u : ℝ) : ℂ)^2*w*z) • H ∈ B.good ∧
        ‖(u : ℝ) * z * H none‖ < 1/2 := by
  let S := K ×ˢ (Set.univ : Set I) ×ˢ Metric.closedBall (0 : Option ι → ℂ) M
  have hs : IsCompact S :=
    hc.prod (isCompact_univ.prod (isCompact_closedBall _ _))
  let f (p : ((ι → ℂ) × I × (Option ι → ℂ)) × ℂ × ℂ) :=
    splice p.1.1 ((p.1.2.1 : ℝ) * p.2.1) +
      (((p.1.2.1 : ℝ) : ℂ)^2 * p.2.1 * p.2.2) • p.1.2.2
  let g (p : ((ι → ℂ) × I × (Option ι → ℂ)) × ℂ × ℂ) :=
    ‖(p.1.2.1 : ℝ) * p.2.2 * p.1.2.2 none‖
  have hf : Continuous f := by
    apply continuous_pi
    intro i
    cases i <;> simp only [f, Pi.add_apply, Pi.smul_apply, splice] <;> fun_prop
  have hg' : Continuous g := by unfold g; fun_prop
  have ho : IsOpen {p | f p ∈ B.good ∧ g p < 1/2} :=
    (B.isOpen_good.preimage hf).inter (isOpen_lt hg' continuous_const)
  have hin : S ×ˢ {(0 : ℂ × ℂ)} ⊆ {p | f p ∈ B.good ∧ g p < 1/2} := by
    rintro ⟨a, d⟩ ⟨ha, hd⟩
    obtain rfl : d = 0 := hd
    exact ⟨by simpa [f] using (B.good_face a.1).mp (hg ha.1), by norm_num [g]⟩
  obtain ⟨_, V, _, hv, hu, h₀, hbox⟩ :=
    generalized_tube_lemma hs isCompact_singleton ho hin
  obtain ⟨r, hr, hrV⟩ :=
    Metric.nhds_basis_closedBall.mem_iff.mp (hv.mem_nhds (h₀ (Set.mem_singleton _)))
  refine ⟨r, hr, ?_⟩
  intro b hb w z hw hz u H hH
  have ha : (b, u, H) ∈ S := ⟨hb, Set.mem_univ _, by simpa [Metric.mem_closedBall] using hH⟩
  have hd : (w, z) ∈ V := hrV (by simpa [Metric.mem_closedBall] using And.intro hw hz)
  exact hbox (a := ((b, u, H), w, z)) ⟨hu ha, hd⟩

end Clearance

end SectionConjecture.LogBound.SeedEstimates.RootedSweep
