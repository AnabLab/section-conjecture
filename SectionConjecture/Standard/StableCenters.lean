import SectionConjecture.Curves.Pi1
import SectionConjecture.Standard.SectionValuation
import SectionConjecture.Standard.SylowInertia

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

open _root_.ValuationSubring in
/-- The section-free part of the proof of Pop–Stix, arXiv:1111.1354v1, Theorem 27, §5.2,
pp. 18–20: the sturdy stable model of a cover, the fibers over its points, and the inertia in
the kernel of specialisation, for a valuation `W` of `Ω` over `ℤ_p`.

After replacing `E` by a finite Galois extension `E'` inside `K̃`, the curve `X'` of `E'` has a
stable model over the integers of its field of constants which is sturdy (Lemma 28, after
Mochizuki, Lemma 2.9) and whose distinct components meet at most once (Lemma 11). It exists by
the stable reduction theorem (Deligne–Mumford; Q. Liu, *Algebraic Geometry and Arithmetic
Curves*, Theorem 10.4.3), and `Gal(Ω/F)` acts on it by uniqueness. `C` is its set of components
and `S` the set of those through the image `y` of the center of `W`; a point of a stable curve
lies on at most two. A singleton `T` selects the generic point of its component, a pair the
unique common node. `Y` is the fiber over that point in an equivariant regular model dominating
the stable model and the graph of the map given by `D` (Lemma 32); the latter gives the charts.

`N` is the preimage of the kernel `N_{X'|𝒳'}` of specialisation, `V = N_{X'|𝒳'}^{ab} ⊗ ℚ_ℓ`
with `Gal(Ω/F)` acting by conjugation through `ψ`, `ρ` is the natural map, and `I α` is spanned
by the images of the inertia groups of the prolongations of `α`. Independence is the computation
(2.6) behind Proposition 4, since all components have positive genus. The inertia of `W` maps
into the span of the components through `y` by Corollary 10 and Proposition 17. With `m` the
exponent of `Gal(E'/F)`, `τ ^ m` lies in the inertia of `W` over `E'`. The map from `N` to the
tame inertia `ℤ_ℓ(1)` of `k` (p. 19) is injective on pro-`ℓ` elements of `I_k`. By Lemma 30 the
intersection of `N` with the image of `I_k` under a section has procyclic maximal pro-`ℓ`
quotient, so its image in `V` lies on a line. This needs further decomposition. -/
theorem exists_sturdy_model_inertia (p : ℕ) [Fact p.Prime] (k : Type) [Field k]
    [Algebra ℚ_[p] k] [FiniteDimensional ℚ_[p] k] (F : Type) [Field F] [Algebra k F]
    (hF : IsCurveFunctionField k F) (hg : 2 ≤ genus k F)
    (E : IntermediateField F (Ω F)) [FiniteDimensional F E] [IsGalois F E]
    (het : E ≤ IntermediateField.fixedField (inertiaKernel k F))
    (D : Finset (Ω F)) (hne : D.Nonempty) (h0 : 0 ∉ D) (hD : ∀ d ∈ D, d ∈ E)
    (hgal : ∀ (σ : Gal(Ω F / F)) d, σ d ∈ D ↔ d ∈ D)
    (ℓ : ℕ) [Fact ℓ.Prime] (hℓ : ℓ ≠ p) (W : ValuationSubring (Ω F))
    (hA : ∀ a : ℚ_[p], ‖a‖ ≤ 1 → algebraMap k (Ω F) (algebraMap ℚ_[p] k a) ∈ W)
    (hp : (p : Ω F)⁻¹ ∉ W) :
    let A := {x : Ω F | ∃ a : ℚ_[p], ‖a‖ ≤ 1 ∧ x = algebraMap k (Ω F) (algebraMap ℚ_[p] k a)}
    let Ik := (inertiaSubgroup k (W.comap (algebraMap (Kbar k F) (Ω F)))).map
      (Subgroup.subtype _)
    ∃ (C : Type) (_ : Finite C) (_ : MulAction Gal(Ω F / F) C) (S : Finset C)
      (V : Type) (_ : AddCommGroup V) (_ : Module ℚ_[ℓ] V)
      (ψ : Gal(Ω F / F) →* (V ≃ₗ[ℚ_[ℓ]] V)) (I : C → Submodule ℚ_[ℓ] V)
      (N : Subgroup Gal(Ω F / F)) (hN : N.Normal) (ρ : N →* Multiplicative V) (m : ℕ),
      (∀ σ ∈ inertiaKernel k F, ∀ c : C, σ • c = c) ∧ S.card ≤ 2 ∧
      (∀ T : Finset C, T.Nonempty → T ⊆ S → ∃ Y : CenterTree A p D,
        ∀ σ : Gal(Ω F / F), (∀ c, σ • c ∈ T ↔ c ∈ T) → Y.Lifts σ.toRingEquiv) ∧
      iSupIndep I ∧ (∀ σ c, I (σ • c) = (I c).map (ψ σ).toLinearMap) ∧
      (∀ σ (n : N), (ρ ⟨σ * n * σ⁻¹, hN.conj_mem _ n.2 σ⟩).toAdd = ψ σ (ρ n).toAdd) ∧
      0 < m ∧ (∀ τ ∈ inertiaSubgroup F W, (τ : Gal(Ω F / F)) ^ m ∈ N) ∧
      (∀ τ ∈ inertiaSubgroup F W, ∀ h : (τ : Gal(Ω F / F)) ∈ N,
        (ρ ⟨τ, h⟩).toAdd ∈ ⨆ c ∈ S, I c) ∧
      (∀ n : N, res k F n ∈ Ik → res k F n ≠ 1 →
        (∀ U : OpenNormalSubgroup (GK k F), ∃ j : ℕ,
          orderOf (QuotientGroup.mk' U.toSubgroup (res k F n)) = ℓ ^ j) →
        (ρ n).toAdd ≠ 0) ∧
      ∀ t : GaloisSection k F, ∃ v : V, ∀ (n : N) (g h : GK k F), h ∈ Ik →
        ((n : Gal(Ω F / F)) : Pi1 k F) = t.toHom (g * h * g⁻¹) → (ρ n).toAdd ∈ ℚ_[ℓ] ∙ v := by
  sorry

open _root_.ValuationSubring in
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
  intro A
  obtain ⟨C, _, _, S, V, _, _, ψ, I, N, hN, ρ, m, hker, hS, htree, hi, hI, hρ, hm, hmN, hcor,
    htame, hline⟩ := exists_sturdy_model_inertia p k F hF hg E het D hne h0 hD hgal ℓ hℓ W hA hp
  -- `G_k` acts on the components through `s`.
  let φ : Pi1 k F →* Equiv.Perm C := QuotientGroup.lift (inertiaKernel k F)
    (MulAction.toPermHom Gal(Ω F / F) C)
    fun σ hσ => MonoidHom.mem_ker.mpr (Equiv.ext fun c => hker σ hσ c)
  let _ : MulAction (GK k F) C := MulAction.compHom C (φ.comp s.toHom.toMonoidHom)
  have hsmul (g : GK k F) (σ : Gal(Ω F / F)) (hσ : (σ : Pi1 k F) = s.toHom g) (c : C) :
      g • c = σ • c := by
    change φ (s.toHom g) c = σ • c
    rw [← hσ]
    rfl
  refine ⟨C, inferInstance, inferInstance, S, hS, ?_, fun T hT hTS => ?_⟩
  swap
  · obtain ⟨Y, hY⟩ := htree T hT hTS
    exact ⟨Y, fun g σ hσ hgT => hY σ fun c => hsmul g σ hσ c ▸ hgT c⟩
  -- The tame inertia line: `Θ_ℓ ∩ I_W`, raised into the kernel of specialisation.
  let R := W.comap (algebraMap (Kbar k F) (Ω F))
  have hR (a : ℚ_[p]) (ha : ‖a‖ ≤ 1) :
      algebraMap k (Kbar k F) (algebraMap ℚ_[p] k a) ∈ R := hA a ha
  have hpR : (p : Kbar k F)⁻¹ ∉ R := by
    change algebraMap (Kbar k F) (Ω F) (p : Kbar k F)⁻¹ ∉ W
    simpa only [map_inv₀, map_natCast] using hp
  obtain ⟨g₀, hg₀P, hg₀I, hg₀⟩ :=
    exists_mem_sylow_inertia_not_isOfFinOrder p k (Kbar k F) R hR hpR ℓ hℓ P hPc hPs
  obtain ⟨τ, hτ, hτs⟩ := hPI g₀ hg₀P hg₀I
  have hres : res k F τ = g₀ := s.isSection g₀ τ hτs
  let x : N := ⟨(τ : Gal(Ω F / F)) ^ m, hmN τ hτ⟩
  have hxres : res k F x = g₀ ^ m := by
    change res k F ((τ : Gal(Ω F / F)) ^ m) = _
    rw [map_pow, hres]
  have hx0 : (ρ x).toAdd ≠ 0 := by
    refine htame x (hxres ▸ pow_mem hg₀I m) ?_ fun U => ?_
    · rw [hxres]
      exact fun h => hg₀ (isOfFinOrder_iff_pow_eq_one.mpr ⟨m, hm, h⟩)
    · obtain ⟨Q, hQ⟩ := hPs U
      have hmem : QuotientGroup.mk' U.toSubgroup (res k F x) ∈ (Q : Subgroup _) := by
        rw [← hQ, hxres]
        exact Subgroup.mem_map_of_mem _ (pow_mem hg₀P m)
      obtain ⟨j, hj⟩ := IsPGroup.iff_orderOf.mp Q.isPGroup' ⟨_, hmem⟩
      exact ⟨j, by rw [← hj, Subgroup.orderOf_mk]⟩
  have hxS : (ρ x).toAdd ∈ ⨆ c ∈ S, I c := by
    have h := hcor (τ ^ m) (pow_mem hτ m) (by simpa only [SubgroupClass.coe_pow] using x.2)
    have hx : (⟨((τ ^ m : decompositionSubgroup F W) : Gal(Ω F / F)), by
        simpa only [SubgroupClass.coe_pow] using x.2⟩ : N) = x :=
      Subtype.ext (SubgroupClass.coe_pow τ m)
    rwa [hx] at h
  obtain ⟨v, hv⟩ := hline s
  have hxv : (ρ x).toAdd ∈ ℚ_[ℓ] ∙ v := by
    refine hv x 1 (g₀ ^ m) (pow_mem hg₀I m) ?_
    change ((τ : Gal(Ω F / F)) ^ m : Pi1 k F) = _
    rw [hτs, one_mul, inv_one, mul_one, map_pow]
  obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp hxv
  have ha0 : a ≠ 0 := by
    rintro rfl
    exact hx0 (by rw [← ha, zero_smul])
  refine ⟨ℓ, inferInstance, hℓ, V, inferInstance, inferInstance, I,
    LinearMap.toSpanSingleton ℚ_[ℓ] V (ρ x).toAdd, hi, fun h => hx0 ?_, fun g => ?_⟩
  · simpa using LinearMap.congr_fun h 1
  -- Conjugating by a lift of `s(g)` moves the line into the translated sum.
  obtain ⟨σ, hσ⟩ := QuotientGroup.mk_surjective (s.toHom g)
  let y : N := ⟨σ * x * σ⁻¹, hN.conj_mem _ x.2 σ⟩
  have hy : (ρ y).toAdd = ψ σ (ρ x).toAdd := hρ σ x
  have hyv : (ρ y).toAdd ∈ ℚ_[ℓ] ∙ v := by
    refine hv y g (g₀ ^ m) (pow_mem hg₀I m) ?_
    change ((σ * (τ : Gal(Ω F / F)) ^ m * σ⁻¹ : Gal(Ω F / F)) : Pi1 k F) = _
    rw [QuotientGroup.mk_mul, QuotientGroup.mk_mul, QuotientGroup.mk_inv, QuotientGroup.mk_pow,
      hσ, hτs, map_mul, map_mul, map_inv, map_pow]
  obtain ⟨b, hb⟩ := Submodule.mem_span_singleton.mp hyv
  have hb0 : b ≠ 0 := by
    rintro rfl
    rw [zero_smul, hy] at hb
    exact hx0 ((ψ σ).map_eq_zero_iff.mp hb.symm)
  refine ⟨b / a, div_ne_zero hb0 ha0, ?_⟩
  have hf : LinearMap.toSpanSingleton ℚ_[ℓ] V (ρ x).toAdd (b / a) = ψ σ (ρ x).toAdd := by
    rw [LinearMap.toSpanSingleton_apply, ← hy, ← hb, ← ha, smul_smul, div_mul_cancel₀ _ ha0]
  have hmap : (⨆ c ∈ S, I c).map (ψ σ).toLinearMap = ⨆ c ∈ S, I (g • c) := by
    simp only [Submodule.map_iSup, hsmul g σ hσ, hI]
  rw [hf, ← hmap]
  exact Submodule.mem_map_of_mem hxS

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
