import SectionConjecture.LogBound.SeedEstimates.RetainedGround
import SectionConjecture.LogBound.SeedEstimates.FiniteOriginOffsets
import Mathlib.Basic.Finite.Sigma

/-!
# A finite index for the displays before retaining a place

The first index registers the desk opens before choosing the spread.
The second index may depend on that spread and lie in a different Lie
space for each desk. The retained index is common to all lifts.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree.Ordinary.JetChart

open AlgebraicGeometry OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems Filter

variable {k : Type} [Field k] [CharZero k] [Algebra.IsAlgebraic ℚ k]

set_option maxHeartbeats 400000 in
/-- Apply the second part to the finite sets in `spread_reference_origins`,
with `works` the conjunction there. The finite dependent sum indexes
the plans and their constants before any sampling sequence is given. -/
theorem finite_origin_candidates [IsAlgClosed k]
    (F : (k →+* ℂ) → IntermediateField ℚ ℂ) (D : ∀ σ, Desk (F σ)) :
    ∃ ground : ∀ σ, (D σ).E →+* k, (∀ (σ : k →+* ℂ) (t : (D σ).E), σ (ground σ t) = t.val) ∧
    ∃ C : Finset (k →+* ℂ),
    ∀ {T : C → Type*} (roots : ∀ σ, Set (T σ)), (∀ σ, (roots σ).Finite) →
      Finite (Σ σ : C, ↥(roots σ)) ∧
      ∀ (works : ∀ σ, T σ → (k →+* ℂ) → Prop),
        (∀ (σ : C) (ψ : k →+* ℂ), ψ.comp (ground σ.val) = algebraMap (D σ.val).E ℂ →
          ∃ z ∈ roots σ, works σ z ψ) →
        ∀ (ν : ℕ → k →+* ℂ) (L : Ultrafilter ℕ),
          ∃ a : (Σ σ : C, ↥(roots σ)), ∀ᶠ i in L.toFilter,
            (ν i).comp (ground a.1.val) = algebraMap (D a.1.val).E ℂ ∧
            works a.1 a.2.val (ν i) := by
  letI : ∀ σ, FiniteDimensional ℚ (D σ).E := fun σ => (D σ).toHall.finite
  obtain ⟨ground, val, C, _, select⟩ := finite_ground_copies (fun σ => (D σ).E)
  refine ⟨ground, val, C, ?_⟩
  intro T roots finite
  letI : ∀ σ, Finite ↥(roots σ) := fun σ => (finite σ).to_subtype
  refine ⟨inferInstance, ?_⟩
  intro works cover ν L
  obtain ⟨σ, hs, fixed⟩ := select ν L
  let s : C := ⟨σ, hs⟩
  have good : ∀ᶠ i in L.toFilter, ∃ z ∈ roots s, works s z (ν i) :=
    fixed.mono fun i hi => cover s (ν i) hi
  obtain ⟨z, hz, use⟩ := (Ultrafilter.eventually_exists_mem_iff (finite s)
    (P := fun z i => works s z (ν i))).mp good
  exact ⟨⟨s, ⟨z, hz⟩⟩, fixed.and use⟩

open AGp AbelianPanel

variable {K : IntermediateField ℚ ℂ} {D : Desk K}
    {H : Hall} {G : AGp (Sp H.E)} {h : ℕ} {E : G.VecExt}
    {Z : E.total.pt (Sp.pt (algebraMap H.E H.A))}
    {L : C(H.Mark, E.total.Lie (base H))} [ExpTheory]

/-- Even the compact window may be chosen separately for each panel.
The bound on translations can still use a single finite list. -/
theorem finite_candidate_offsets [StronglyLocallyContractibleSpace D.Pt] [ConnectedSpace D.Pt]
    (m : G.Mark (base H) (Fin h)) (hm : m.Integral)
    (hL : ∀ v, E.total.exp (base H) (L v) = atMark E.total Z v)
    (r : Pass D H) {I : Type} [Finite I] (u : I → D.A →+* k)
    {roots : Set (E.total.Lie (base H))} (finite : roots.Finite)
    (W : roots → Set D.Mark) (comp : ∀ z, IsCompact (W z)) :
    ∃ offsets : Set (Fin h → ℤ), offsets.Finite ∧
      ∀ (z : roots) (o : D.Mark), o ∈ W z → ∀ (i : I) (ψ : k →+* ℂ),
        D.eval o = ψ.comp (u i) → offsetAt m hm hL z.val (r.lift o) ∈ offsets := by
  letI : Finite roots := finite.to_subtype
  refine ⟨⋃ z : roots, originOffsets m hm hL z.val r (originMarks D (W z) u),
    Set.finite_iUnion (fun z => finite_originOffsets m hm hL z.val r
      (finite_originMarks (D := D) (comp z) u)), ?_⟩
  intro z o inside i ψ read
  exact Set.mem_iUnion.mpr ⟨z, o, ⟨inside, i, ψ, read⟩, rfl⟩

end SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree.Ordinary.JetChart
