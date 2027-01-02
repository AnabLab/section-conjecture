import SectionConjecture.LogBound.PlaneAnchor.ClosedSubdivision
import SectionConjecture.LogBound.PlaneAnchor.MatchedCuts
import SectionConjecture.LogBound.PlaneAnchor.PairedTests

/-!
# Common exterior subdivisions tested on both products

For trperiod, Lemma `lem:gen`, C2.12–15. A single projective path on the
central fibre can have different lifts to the two exterior products. For
an open path both products use the same two labels in the same order.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.PlaneEquation

open AlgebraicGeometry Filter Topology
open OAI.NumberTheory.Transcendence.Analytic
open scoped unitInterval

variable {d : ℕ} {R S : Type} [CommRing R] [NormedAddCommGroup S] [NormedSpace ℂ S]
    [FiniteDimensional ℂ S] {E B J : Type} [Finite E] [Finite B]
    {e : S → R →+* ℂ} {a b : Terms d → R} {p : S} {g : Terms d → ℂ}
    {nodes : J → Fin 3 → ℂ}
    {X X₀ O O₀ : Type} [TopologicalSpace X] [TopologicalSpace X₀]
    [TopologicalSpace O] [TopologicalSpace O₀]

local notation "F" => (analyticPencil e a b)
local notation "par" => (S × (Terms d → ℂ) × ℂ)

variable {N : (E ⊕ B ⊕ E) → (S × (Terms d → ℂ) × ℂ) × ℂ × ℂ → ℂ}
    {U K V U₀ K₀ V₀ : Set (S × (Terms d → ℂ) × ℂ)} {r r₀ : ℝ} {u v : Option E → ℂ}
    {π : X → (S × (Terms d → ℂ) × ℂ)} {π₀ : X₀ → (S × (Terms d → ℂ) × ℂ)}
    {j : C((analyticPencil e a b).locus U, X)}
    {j₀ : C((analyticPencil e a b).locus U₀, X₀)}

/-- One analytic section at the base point closes both sets of vertices. -/
theorem paired_closed_tests
    {A A₀ : Option E → Node.Chart S (Terms d → ℂ)}
    {H : Node.Chart.Cuts F A U K r u v} {H₀ : Node.Chart.Cuts F A₀ U₀ K₀ r₀ u v}
    (P : H.Product π j V O) (P₀ : H₀.Product π₀ j₀ V₀ O₀)
    (hj : IsOpenEmbedding j) (base : ∀ z : (F).locus U, π (j z) = z.val.1)
    (hj₀ : IsOpenEmbedding j₀) (base₀ : ∀ z : (F).locus U₀, π₀ (j₀ z) = z.val.1)
    (h : (p, g, (0 : ℂ)) ∈ V) (h₀ : (p, 0, (0 : ℂ)) ∈ V₀)
    (nodal : NodalForm (e p ∘ a) nodes) (he : ∀ x, AnalyticAt ℂ (fun t => e t x) p)
    (hol : ∀ i k z, AnalyticAt ℂ (N i) ((p, k, 0), z))
    (face : ∀ i t k z, N i ((t, k, 0), z) = N i ((t, 0, 0), z))
    (γ : C(I, CP (Fin 3))) (δ : C(I, O)) (δ₀ : C(I, O₀))
    (mem : ∀ t, γ t ∈ (model (e p ∘ a)).image (Sp.pt (RingHom.id ℂ)))
    (aff : ∀ t, PSpace.InChart (γ t) 1)
    (reg : ∀ t i, ¬ PSpace.Rep (γ t) (nodes i))
    (central : ∀ t, P.AtPoint ⟨(p, g, 0), h⟩ (δ t) (exteriorXY (γ t)))
    (central₀ : ∀ t, P₀.AtPoint ⟨(p, 0, 0), h₀⟩ (δ₀ t) (exteriorXY (γ t)))
    (closed : γ 0 = γ 1) (loop : δ 0 = δ 1) (loop₀ : δ₀ 0 = δ₀ 1) :
    ∃ D : Arc.Subdivision F N p g,
      (∀ᶠ s in 𝓝 (⟨(p, g, 0), h⟩ : ↥V), P.ClosedTest N D.paired.block s δ) ∧
      (∀ᶠ s in 𝓝 (⟨(p, 0, 0), h₀⟩ : ↥V₀), P₀.ClosedTest N D.paired.referenceBlock s δ₀) := by
  obtain ⟨l, chain, pair, -, -⟩ :=
    closed_subdivision (b := b) (g := g) nodal he hol face γ closed mem aff reg
  let D : Arc.Subdivision F N p g := ⟨fun t => exteriorXY (γ t), l, l, chain, pair⟩
  exact ⟨D, P.moving_closed hj base D δ h central loop rfl,
    P₀.reference_closed hj₀ base₀ D δ₀ h₀ central₀ loop₀ rfl⟩

/-- A curve leg and a leg on the joining line use the same construction.
The label equalities prescribe both moving sections on the entire products. -/
theorem paired_leg_tests
    {z : Option E → S → ℂ × ℂ} {A : ∀ i, Node.Charts F p (z i)}
    {W : Node.Chart.SeamWindow F (fun i => (A i).chart g) p g}
    {W₀ : Node.Chart.SeamWindow F (fun i => (A i).chart 0) p 0} {ρ : ℝ}
    (cuts : Node.MatchedCuts A N W W₀ ρ u v)
    {H : Node.Chart.Cuts F (fun i => (A i).chart g) U K r u v}
    {H₀ : Node.Chart.Cuts F (fun i => (A i).chart 0) U₀ K₀ r₀ u v}
    (P : H.Product π j V O) (P₀ : H₀.Product π₀ j₀ V₀ O₀)
    (hj : IsOpenEmbedding j) (base : ∀ y : (F).locus U, π (j y) = y.val.1)
    (hj₀ : IsOpenEmbedding j₀) (base₀ : ∀ y : (F).locus U₀, π₀ (j₀ y) = y.val.1)
    (h : (p, g, (0 : ℂ)) ∈ V) (h₀ : (p, 0, (0 : ℂ)) ∈ V₀)
    (nodal : NodalForm (e p ∘ a) nodes) (he : ∀ x, AnalyticAt ℂ (fun t => e t x) p)
    (hol : ∀ i k w, AnalyticAt ℂ (N i) ((p, k, 0), w))
    (face : ∀ i t k w, N i ((t, k, 0), w) = N i ((t, 0, 0), w))
    (γ : C(I, CP (Fin 3))) (δ : C(I, O)) (δ₀ : C(I, O₀))
    (mem : ∀ t, γ t ∈ (model (e p ∘ a)).image (Sp.pt (RingHom.id ℂ)))
    (aff : ∀ t, PSpace.InChart (γ t) 1)
    (reg : ∀ t i, ¬ PSpace.Rep (γ t) (nodes i))
    (central : ∀ t, P.AtPoint ⟨(p, g, 0), h⟩ (δ t) (exteriorXY (γ t)))
    (central₀ : ∀ t, P₀.AtPoint ⟨(p, 0, 0), h₀⟩ (δ₀ t) (exteriorXY (γ t)))
    (src dst : Option E × Bool)
    (start : δ 0 = P.label src 1) (finish : δ 1 = P.label dst 1)
    (start₀ : δ₀ 0 = P₀.label src 1) (finish₀ : δ₀ 1 = P₀.label dst 1) :
    ∃ D : Arc.Subdivision F N p g,
      (∀ᶠ s in 𝓝 (⟨(p, g, 0), h⟩ : ↥V), P.LegTest N D.paired.block s δ) ∧
      (∀ᶠ s in 𝓝 (⟨(p, 0, 0), h₀⟩ : ↥V₀), P₀.LegTest N D.paired.referenceBlock s δ₀) := by
  have endpoint (label : Option E × Bool) (o : O) (o₀ : O₀)
      (ho : o = P.label label 1) (ho₀ : o₀ = P₀.label label 1) :
      ∃ l : Arc.Endpoint F p g, (∀ s : ↥V, P.AtPoint s o (l.moving s.val)) ∧
        (∀ s : ↥V₀, P₀.AtPoint s o₀ (l.reference s.val)) := by
    rw [ho, ho₀]
    rcases label with ⟨i, _ | _⟩
    · refine ⟨cuts.lo i, ?_, ?_⟩
      · rw [cuts.lower]
        exact fun s => P.at_label s (i, false) 1
      · rw [cuts.lower₀]
        exact fun s => P₀.at_label s (i, false) 1
    · refine ⟨cuts.hi i, ?_, ?_⟩
      · rw [cuts.upper]
        exact fun s => P.at_label s (i, true) 1
      · rw [cuts.upper₀]
        exact fun s => P₀.at_label s (i, true) 1
  obtain ⟨l, hl, hl₀⟩ := endpoint src _ _ start start₀
  obtain ⟨m, hm, hm₀⟩ := endpoint dst _ _ finish finish₀
  obtain ⟨chain, pair⟩ := exterior_subdivision nodal he hol face γ mem aff reg l m
    ((hl ⟨(p, g, 0), h⟩).unique (central 0) hj.injective)
    ((hm ⟨(p, g, 0), h⟩).unique (central 1) hj.injective)
  let D : Arc.Subdivision F N p g := ⟨fun t => exteriorXY (γ t), l, m, chain, pair⟩
  exact ⟨D, P.moving_leg hj base D δ h central (Eventually.of_forall fun s => ⟨hl s, hm s⟩),
    P₀.reference_leg hj₀ base₀ D δ₀ h₀ central₀ (Eventually.of_forall fun s => ⟨hl₀ s, hm₀ s⟩)⟩

end SectionConjecture.LogBound.PlaneAnchor.PlaneEquation
