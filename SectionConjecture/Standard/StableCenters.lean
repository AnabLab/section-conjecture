import SectionConjecture.Curves.Pi1
import SectionConjecture.Standard.SectionValuation

/-!
# Components and centers in the Pop–Stix fixed point argument

We record the part of the model used in §5.2 of Pop and Stix,
arXiv:1111.1354v1. All the local rings are viewed inside the function
field of a common cover, hence inside the chosen algebraic closure.
-/

namespace SectionConjecture.Standard

/-- The fiber over a generic point or node of the stable model (Pop–Stix,
Lemma 32). Use the incidence tree, coloring its vertices by whether they
represent components or nodes. A one-point fiber gives a singleton tree.
Each center maps to a projective chart on the special fiber. -/
structure CenterTree {M : Type} [Field M] (A : Set M) (p : ℕ) (D : Finset M) where
  Vertex : Type
  [finite : Finite Vertex]
  graph : SimpleGraph Vertex
  tree : graph.IsTree
  color : Vertex → Bool
  proper : ∀ ⦃v w⦄, graph.Adj v w → color v ≠ color w
  ring : Vertex → LocalSubring M
  constants : ∀ v, A ⊆ (ring v).toSubring
  special : ∀ v, (p : M)⁻¹ ∉ (ring v).toSubring
  chart : ∀ v, ∃ t ∈ D, ∀ d ∈ D, d / t ∈ (ring v).toSubring

/-- An automorphism transports centers along a symmetry of the fiber that
preserves the two kinds of vertices (Pop–Stix, Lemma 32). -/
def CenterTree.Lifts {M : Type} [Field M] {A : Set M} {p : ℕ} {D : Finset M}
    (Y : CenterTree A p D) (σ : M ≃+* M) : Prop :=
  ∃ e : Y.graph ≃g Y.graph, (∀ v, Y.color (e v) = Y.color v) ∧
    ∀ v x, σ x ∈ (Y.ring (e v)).toSubring ↔ x ∈ (Y.ring v).toSubring

/-- Inertia in the specialization kernel after tensoring with ℚ_ℓ (Pop–Stix,
Proposition 4 and §5.2, pp. 19–20). Each translated set of components
supports a nonzero multiple of the same tame inertia vector. -/
def SupportsTameInertia {G C : Type} [Group G] [MulAction G C]
    (p : ℕ) (S : Finset C) : Prop :=
  ∃ (ℓ : ℕ) (_ : Fact ℓ.Prime), ℓ ≠ p ∧
    ∃ (V : Type) (_ : AddCommGroup V) (_ : Module ℚ_[ℓ] V)
      (I : C → Submodule ℚ_[ℓ] V) (f : ℚ_[ℓ] →ₗ[ℚ_[ℓ] ] V),
      iSupIndep I ∧ f ≠ 0 ∧
        ∀ g : G, ∃ z : ℚ_[ℓ], z ≠ 0 ∧ f z ∈ ⨆ i ∈ S, I (g • i)

open ValuationSubring in
/-- The model and inertia data in the proof of Pop–Stix, arXiv:1111.1354v1,
Theorem 27, §5.2, pp. 18–20, from a valuation `w̃` as in Theorem 25. As there,
`W` prolongs `w̃` to `Ω`, `P` is an `ℓ`-Sylow subgroup of `G_k`, and `s` sends
`P` into the decomposition group and `P ∩ I_k` into the inertia group of `W`.

Refine the finite Galois étale cover equivariantly, dominating the graph of
the projective map. Lemmas 11 and 28 give a sturdy stable model whose distinct
components meet at most once. Take the components through the image `y` of
the center of `W`.

In the logarithmic specialization kernel, use one inertia summand for each
positive-genus component, grouping the prolongations of that component. The
proof of Proposition 4, p. 8, gives independence since the relations project
injectively to the rational-component part. The image of `s(P ∩ I_k)` in tame
base inertia and Lemma 30 give a common nonzero line. Corollary 10 and
Proposition 17 put a nonzero multiple in each translated sum.

A singleton selects the generic point of its component. A pair selects the
unique common node. The stabilizer acts on the fiber over that point in the
refinement, as in Lemma 32. The extended projective map gives the local
charts at every center. This needs further decomposition. -/
theorem exists_sturdy_centers_of_detecting_valuation (p : ℕ) [Fact p.Prime] (k : Type)
    [Field k] [Algebra ℚ_[p] k] [FiniteDimensional ℚ_[p] k] (F : Type) [Field F]
    [Algebra k F] (hF : IsCurveFunctionField k F) (hg : 2 ≤ genus k F)
    (s : GaloisSection k F)
    (E : IntermediateField F (Ω F)) [FiniteDimensional F E] [IsGalois F E]
    (het : E ≤ IntermediateField.fixedField (inertiaKernel k F))
    (D : Finset (Ω F)) (hne : D.Nonempty) (h0 : 0 ∉ D) (hD : ∀ d ∈ D, d ∈ E)
    (hgal : ∀ (σ : Gal(Ω F / F)) d, σ d ∈ D ↔ d ∈ D)
    (ℓ : ℕ) [Fact ℓ.Prime] (hℓ : ℓ ≠ p) (W : ValuationSubring (Ω F))
    (hA : ∀ a : ℚ_[p], ‖a‖ ≤ 1 → algebraMap k (Ω F) (algebraMap ℚ_[p] k a) ∈ W)
    (hp : (p : Ω F)⁻¹ ∉ W) (P : Subgroup (GK k F)) (hPc : IsClosed (P : Set (GK k F)))
    (hPs : ∀ U : OpenNormalSubgroup (GK k F), ∃ Q : Sylow ℓ (GK k F ⧸ U.toSubgroup),
      P.map (QuotientGroup.mk' U.toSubgroup) = Q)
    (hPD : ∀ g ∈ P, ∃ τ ∈ decompositionSubgroup F W, (τ : Pi1 k F) = s.toHom g)
    (hPI : ∀ g ∈ P, g ∈ (inertiaSubgroup k (W.comap (algebraMap (Kbar k F) (Ω F)))).map
        (Subgroup.subtype _) →
      ∃ τ ∈ inertiaSubgroup F W, ((τ : Gal(Ω F / F)) : Pi1 k F) = s.toHom g) :
    let A := {x : Ω F | ∃ a : ℚ_[p], ‖a‖ ≤ 1 ∧ x = algebraMap k (Ω F) (algebraMap ℚ_[p] k a)}
    ∃ (C : Type) (_ : Finite C) (_ : MulAction (GK k F) C) (S : Finset C),
      S.card ≤ 2 ∧ SupportsTameInertia (G := GK k F) p S ∧
        ∀ T : Finset C, T.Nonempty → T ⊆ S →
          ∃ Y : CenterTree A p D, ∀ (g : GK k F) (σ : Gal(Ω F / F)),
            (σ : Pi1 k F) = s.toHom g → (∀ i, g • i ∈ T ↔ i ∈ T) → Y.Lifts σ.toRingEquiv := by
  sorry

/-- The model and inertia data in the proof of Pop–Stix, *Arithmetic in the
fundamental group of a p-adic curve*, arXiv:1111.1354v1, Theorem 27, §5.2.
Refine the finite Galois étale cover equivariantly, dominating the graph of
the projective map. Lemmas 11 and 28 give a sturdy stable model whose distinct
components meet at most once. Take the components through the image of the
center from Theorem 25.

In the logarithmic specialization kernel, use one inertia summand for each
positive-genus component, grouping the prolongations of that component. The
proof of Proposition 4, p. 8, gives independence since the relations project
injectively to the rational-component part. Projection to tame base inertia
and Lemma 30 give a common nonzero line. Corollary 10 and Proposition 17
put a nonzero multiple in each translated sum.

A singleton selects the generic point of its component. A pair selects the
unique common node. The stabilizer acts on the fiber over that point in the
refinement, as in Lemma 32. The extended projective map gives the local
charts at every center. This needs further decomposition. -/
theorem exists_sturdy_centers (p : ℕ) [Fact p.Prime] (k : Type) [Field k]
    [Algebra ℚ_[p] k] [FiniteDimensional ℚ_[p] k] (F : Type) [Field F] [Algebra k F]
    (hF : IsCurveFunctionField k F) (hg : 2 ≤ genus k F) (s : GaloisSection k F)
    (E : IntermediateField F (Ω F)) [FiniteDimensional F E] [IsGalois F E]
    (het : E ≤ IntermediateField.fixedField (inertiaKernel k F))
    (D : Finset (Ω F)) (hne : D.Nonempty) (h0 : 0 ∉ D) (hD : ∀ d ∈ D, d ∈ E)
    (hgal : ∀ (σ : Gal(Ω F / F)) d, σ d ∈ D ↔ d ∈ D) :
    let A := {x : Ω F | ∃ a : ℚ_[p], ‖a‖ ≤ 1 ∧ x = algebraMap k (Ω F) (algebraMap ℚ_[p] k a)}
    ∃ (C : Type) (_ : Finite C) (_ : MulAction (GK k F) C) (S : Finset C),
      S.card ≤ 2 ∧ SupportsTameInertia (G := GK k F) p S ∧
        ∀ T : Finset C, T.Nonempty → T ⊆ S →
          ∃ Y : CenterTree A p D, ∀ (g : GK k F) (σ : Gal(Ω F / F)),
            (σ : Pi1 k F) = s.toHom g → (∀ i, g • i ∈ T ↔ i ∈ T) → Y.Lifts σ.toRingEquiv := by
  obtain ⟨ℓ, hℓp, hℓ⟩ := Nat.exists_infinite_primes (p + 1)
  have : Fact ℓ.Prime := ⟨hℓ⟩
  obtain ⟨W, hAW, hpW, P, hPc, hPs, hPD, hPI⟩ :=
    pop_stix_detecting_valuation p k F hF hg s ℓ (by omega)
  exact exists_sturdy_centers_of_detecting_valuation p k F hF hg s E het D hne h0 hD hgal ℓ
    (by omega) W (fun a ha => hAW ⟨a, ha, rfl⟩) hpW P hPc hPs hPD hPI

end SectionConjecture.Standard
